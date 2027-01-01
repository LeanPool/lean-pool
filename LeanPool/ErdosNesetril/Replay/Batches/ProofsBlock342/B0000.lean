/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Replay.FlagShapes.ShapePage338345
public import LeanPool.ErdosNesetril.Replay.FlagShapes.Block342
meta import LeanPool.ErdosNesetril.Replay.KernelRfl
public import LeanPool.ErdosNesetril.Certificate.ReplayRepresentativeBuilders
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions.Block342.Actions
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions.Block342.ActionData
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingMaskMoves
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock342MaskMovesPart.B0000
public import LeanPool.ErdosNesetril.Replay.Keys.P006
public import LeanPool.ErdosNesetril.Replay.Keys.P010
public import LeanPool.ErdosNesetril.Replay.Keys.P012
public import LeanPool.ErdosNesetril.Replay.Keys.P014
public import LeanPool.ErdosNesetril.Replay.Keys.P018
public import LeanPool.ErdosNesetril.Replay.Keys.P019
public import LeanPool.ErdosNesetril.Replay.Keys.P023
public import LeanPool.ErdosNesetril.Replay.Keys.P024
public import LeanPool.ErdosNesetril.Replay.Keys.P026
public import LeanPool.ErdosNesetril.Replay.Keys.P029
public import LeanPool.ErdosNesetril.Replay.Keys.P030
public import LeanPool.ErdosNesetril.Replay.Keys.P041
public import LeanPool.ErdosNesetril.Replay.Keys.P042
public import LeanPool.ErdosNesetril.Replay.Keys.P032
public import LeanPool.ErdosNesetril.Replay.Keys.P037
public import LeanPool.ErdosNesetril.Replay.Keys.P038
public import LeanPool.ErdosNesetril.Replay.Keys.P043
public import LeanPool.ErdosNesetril.Replay.Keys.P031
public import LeanPool.ErdosNesetril.Replay.Keys.P033
public import LeanPool.ErdosNesetril.Replay.Keys.P034
public import LeanPool.ErdosNesetril.Replay.Keys.P046
public import LeanPool.ErdosNesetril.Replay.Keys.P047
public import LeanPool.ErdosNesetril.Replay.Keys.P039
public import LeanPool.ErdosNesetril.Replay.Keys.P052
public import LeanPool.ErdosNesetril.Replay.Keys.P040
public import LeanPool.ErdosNesetril.Replay.Keys.P053
public import LeanPool.ErdosNesetril.Replay.Keys.P054
public import LeanPool.ErdosNesetril.Replay.Keys.P044
public import LeanPool.ErdosNesetril.Replay.Keys.P045
public import LeanPool.ErdosNesetril.Replay.Keys.P050
public import LeanPool.ErdosNesetril.Replay.Keys.P051

/-! Check a batch of rooted flag data and its contribution to the gluing sum. -/

@[expose] public section

/- ENReplay.Batches.ProofsBlock342.B0000 -/
section
section
section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives0000


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 0), (blockIndex 0), ByShape.mark0, ByShape.mark0, ByShape.template0, [
      (EN.Certificate.SharedKeys.v02420,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 1), ByShape.mark0, ByShape.mark1, ByShape.template0, [
       (EN.Certificate.SharedKeys.v02436,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 3), ByShape.mark0, ByShape.mark3, ByShape.template0, [
       (EN.Certificate.SharedKeys.v02449,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 4), ByShape.mark0, ByShape.mark4, ByShape.template0, [
       (EN.Certificate.SharedKeys.v02461,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 5), ByShape.mark0, ByShape.mark5, ByShape.template0, [
       (EN.Certificate.SharedKeys.v02477,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 6), ByShape.mark0, ByShape.mark6, ByShape.template1, [
       (EN.Certificate.SharedKeys.v02431,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 7), ByShape.mark0, ByShape.mark7, ByShape.template2, [
       (EN.Certificate.SharedKeys.v04852,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 0), (blockIndex 8), ByShape.mark0, ByShape.mark8, ByShape.template1, [
       (EN.Certificate.SharedKeys.v02445,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 9), ByShape.mark0, ByShape.mark9, ByShape.template2, [
       (EN.Certificate.SharedKeys.v04858,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 0), (blockIndex 12), ByShape.mark0, ByShape.mark12, ByShape.template1, [
       (EN.Certificate.SharedKeys.v02457,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 13), ByShape.mark0, ByShape.mark13, ByShape.template2, [
       (EN.Certificate.SharedKeys.v04863,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 0), (blockIndex 14), ByShape.mark0, ByShape.mark14, ByShape.template2, [
       (EN.Certificate.SharedKeys.v04868,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 0), (blockIndex 15), ByShape.mark0, ByShape.mark15, ByShape.template1, [
       (EN.Certificate.SharedKeys.v02472,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 16), ByShape.mark0, ByShape.mark16, ByShape.template2, [
       (EN.Certificate.SharedKeys.v04874,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 0), (blockIndex 17), ByShape.mark0, ByShape.mark17, ByShape.template1, [
       (EN.Certificate.SharedKeys.v02488,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 18), ByShape.mark0, ByShape.mark18, ByShape.template2, [
       (EN.Certificate.SharedKeys.v04880,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 0), (blockIndex 19), ByShape.mark0, ByShape.mark19, ByShape.template3, [
       (EN.Certificate.SharedKeys.v02427,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 20), ByShape.mark0, ByShape.mark20, ByShape.template4, [
       (EN.Certificate.SharedKeys.v06069,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 0), (blockIndex 21), ByShape.mark0, ByShape.mark21, ByShape.template3, [
       (EN.Certificate.SharedKeys.v02440,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 0), (blockIndex 22), ByShape.mark0, ByShape.mark22, ByShape.template4, [
       (EN.Certificate.SharedKeys.v06087,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 0), (blockIndex 25), ByShape.mark0, ByShape.mark25, ByShape.template3, [
       (EN.Certificate.SharedKeys.v02450,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove6)]⟩,
     ⟨(blockIndex 0), (blockIndex 26), ByShape.mark0, ByShape.mark26, ByShape.template4, [
       (EN.Certificate.SharedKeys.v06094,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 0), (blockIndex 27), ByShape.mark0, ByShape.mark27, ByShape.template3, [
       (EN.Certificate.SharedKeys.v02468,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 28), ByShape.mark0, ByShape.mark28, ByShape.template4, [
       (EN.Certificate.SharedKeys.v06075,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 0), (blockIndex 29), ByShape.mark0, ByShape.mark29, ByShape.template4, [
       (EN.Certificate.SharedKeys.v06081,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 0), (blockIndex 30), ByShape.mark0, ByShape.mark30, ByShape.template3, [
       (EN.Certificate.SharedKeys.v02484,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 31), ByShape.mark0, ByShape.mark31, ByShape.template4, [
       (EN.Certificate.SharedKeys.v06100,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 0), (blockIndex 32), ByShape.mark0, ByShape.mark32, ByShape.template5, [
       (EN.Certificate.SharedKeys.v07297,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 0), (blockIndex 33), ByShape.mark0, ByShape.mark33, ByShape.template5, [
       (EN.Certificate.SharedKeys.v07302,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 0), (blockIndex 35), ByShape.mark0, ByShape.mark35, ByShape.template5, [
       (EN.Certificate.SharedKeys.v07308,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 0), (blockIndex 36), ByShape.mark0, ByShape.mark36, ByShape.template5, [
       (EN.Certificate.SharedKeys.v07308,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove17)]⟩,
     ⟨(blockIndex 0), (blockIndex 37), ByShape.mark0, ByShape.mark37, ByShape.template5, [
       (EN.Certificate.SharedKeys.v07314,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove16)]⟩] (by
       checked_rfl)

/-- The checked representative for flag-pair orbit 0. -/
noncomputable def representative0 : VerifiedFlagAction.Representative block root flagsPresent :=
  representativesPart[0]' (by decide +kernel)

end EN.Certificate.ReplayFlagActions.Block342.Representatives0000
end

section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives0032


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 0), (blockIndex 38), ByShape.mark0, ByShape.mark38, ByShape.template5, [
      (EN.Certificate.SharedKeys.v07314,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove17)]⟩,
     ⟨(blockIndex 0), (blockIndex 39), ByShape.mark0, ByShape.mark39, ByShape.template5, [
       (EN.Certificate.SharedKeys.v07320,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 0), (blockIndex 40), ByShape.mark0, ByShape.mark40, ByShape.template6, [
       (EN.Certificate.SharedKeys.v02423,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 0), (blockIndex 41), ByShape.mark0, ByShape.mark41, ByShape.template7, [
       (EN.Certificate.SharedKeys.v06162,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 0), (blockIndex 42), ByShape.mark0, ByShape.mark42, ByShape.template6, [
       (EN.Certificate.SharedKeys.v02440,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 43), ByShape.mark0, ByShape.mark43, ByShape.template7, [
       (EN.Certificate.SharedKeys.v06087,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 0), (blockIndex 44), ByShape.mark0, ByShape.mark44, ByShape.template6, [
       (EN.Certificate.SharedKeys.v02437,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove3)]⟩,
     ⟨(blockIndex 0), (blockIndex 45), ByShape.mark0, ByShape.mark45, ByShape.template7, [
       (EN.Certificate.SharedKeys.v06175,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 0), (blockIndex 46), ByShape.mark0, ByShape.mark46, ByShape.template6, [
       (EN.Certificate.SharedKeys.v02452,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 0), (blockIndex 47), ByShape.mark0, ByShape.mark47, ByShape.template7, [
       (EN.Certificate.SharedKeys.v06169,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 0), (blockIndex 48), ByShape.mark0, ByShape.mark48, ByShape.template6, [
       (EN.Certificate.SharedKeys.v02464,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 0), (blockIndex 49), ByShape.mark0, ByShape.mark49, ByShape.template7, [
       (EN.Certificate.SharedKeys.v06182,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 0), (blockIndex 50), ByShape.mark0, ByShape.mark50, ByShape.template6, [
       (EN.Certificate.SharedKeys.v02480,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 0), (blockIndex 51), ByShape.mark0, ByShape.mark51, ByShape.template7, [
       (EN.Certificate.SharedKeys.v06118,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 0), (blockIndex 52), ByShape.mark0, ByShape.mark52, ByShape.template7, [
       (EN.Certificate.SharedKeys.v06143,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 0), (blockIndex 53), ByShape.mark0, ByShape.mark53, ByShape.template8, [
       (EN.Certificate.SharedKeys.v07325,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 0), (blockIndex 54), ByShape.mark0, ByShape.mark54, ByShape.template8, [
       (EN.Certificate.SharedKeys.v07302,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 0), (blockIndex 55), ByShape.mark0, ByShape.mark55, ByShape.template8, [
       (EN.Certificate.SharedKeys.v07336,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 0), (blockIndex 56), ByShape.mark0, ByShape.mark56, ByShape.template8, [
       (EN.Certificate.SharedKeys.v07331,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 0), (blockIndex 57), ByShape.mark0, ByShape.mark57, ByShape.template8, [
       (EN.Certificate.SharedKeys.v07336,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 0), (blockIndex 58), ByShape.mark0, ByShape.mark58, ByShape.template8, [
       (EN.Certificate.SharedKeys.v07350,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 0), (blockIndex 59), ByShape.mark0, ByShape.mark59, ByShape.template8, [
       (EN.Certificate.SharedKeys.v07343,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 0), (blockIndex 60), ByShape.mark0, ByShape.mark60, ByShape.template8, [
       (EN.Certificate.SharedKeys.v07343,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 0), (blockIndex 61), ByShape.mark0, ByShape.mark61, ByShape.template9, [
       (EN.Certificate.SharedKeys.v09612,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 0), (blockIndex 62), ByShape.mark0, ByShape.mark62, ByShape.template9, [
       (EN.Certificate.SharedKeys.v09619,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 0), (blockIndex 63), ByShape.mark0, ByShape.mark63, ByShape.template9, [
       (EN.Certificate.SharedKeys.v09624,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 0), (blockIndex 64), ByShape.mark0, ByShape.mark64, ByShape.template9, [
       (EN.Certificate.SharedKeys.v09631,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 0), (blockIndex 65), ByShape.mark0, ByShape.mark65, ByShape.template9, [
       (EN.Certificate.SharedKeys.v09645,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 0), (blockIndex 66), ByShape.mark0, ByShape.mark66, ByShape.template9, [
       (EN.Certificate.SharedKeys.v09638,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 0), (blockIndex 67), ByShape.mark0, ByShape.mark67, ByShape.template9, [
       (EN.Certificate.SharedKeys.v09659,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 0), (blockIndex 68), ByShape.mark0, ByShape.mark68, ByShape.template9, [
       (EN.Certificate.SharedKeys.v09652,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 0), (blockIndex 69), ByShape.mark0, ByShape.mark69, ByShape.template10, [
       (EN.Certificate.SharedKeys.v10051,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove26)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives0032
end

section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives0064


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 0), (blockIndex 70), ByShape.mark0, ByShape.mark70, ByShape.template10, [
      (EN.Certificate.SharedKeys.v10058,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 0), (blockIndex 71), ByShape.mark0, ByShape.mark71, ByShape.template10, [
       (EN.Certificate.SharedKeys.v10070,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 0), (blockIndex 72), ByShape.mark0, ByShape.mark72, ByShape.template10, [
       (EN.Certificate.SharedKeys.v10077,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 0), (blockIndex 73), ByShape.mark0, ByShape.mark73, ByShape.template10, [
       (EN.Certificate.SharedKeys.v10063,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 0), (blockIndex 74), ByShape.mark0, ByShape.mark74, ByShape.template10, [
       (EN.Certificate.SharedKeys.v10091,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 0), (blockIndex 75), ByShape.mark0, ByShape.mark75, ByShape.template10, [
       (EN.Certificate.SharedKeys.v10084,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 0), (blockIndex 76), ByShape.mark0, ByShape.mark76, ByShape.template10, [
       (EN.Certificate.SharedKeys.v10105,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 0), (blockIndex 77), ByShape.mark0, ByShape.mark77, ByShape.template10, [
       (EN.Certificate.SharedKeys.v10098,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 0), (blockIndex 116), ByShape.mark0, ByShape.mark116, ByShape.template11, [
       (EN.Certificate.SharedKeys.v12335,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 0), (blockIndex 117), ByShape.mark0, ByShape.mark117, ByShape.template11, [
       (EN.Certificate.SharedKeys.v12341,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 0), (blockIndex 119), ByShape.mark0, ByShape.mark119, ByShape.template11, [
       (EN.Certificate.SharedKeys.v12348,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 0), (blockIndex 120), ByShape.mark0, ByShape.mark120, ByShape.template11, [
       (EN.Certificate.SharedKeys.v12353,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 0), (blockIndex 121), ByShape.mark0, ByShape.mark121, ByShape.template11, [
       (EN.Certificate.SharedKeys.v12359,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 0), (blockIndex 122), ByShape.mark0, ByShape.mark122, ByShape.template11, [
       (EN.Certificate.SharedKeys.v12365,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 0), (blockIndex 124), ByShape.mark0, ByShape.mark124, ByShape.template12, [
       (EN.Certificate.SharedKeys.v12445,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove38)]⟩,
     ⟨(blockIndex 0), (blockIndex 125), ByShape.mark0, ByShape.mark125, ByShape.template12, [
       (EN.Certificate.SharedKeys.v12450,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove38)]⟩,
     ⟨(blockIndex 0), (blockIndex 127), ByShape.mark0, ByShape.mark127, ByShape.template12, [
       (EN.Certificate.SharedKeys.v12456,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove38)]⟩,
     ⟨(blockIndex 0), (blockIndex 128), ByShape.mark0, ByShape.mark128, ByShape.template12, [
       (EN.Certificate.SharedKeys.v12450,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 0), (blockIndex 129), ByShape.mark0, ByShape.mark129, ByShape.template12, [
       (EN.Certificate.SharedKeys.v12460,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove38)]⟩,
     ⟨(blockIndex 0), (blockIndex 130), ByShape.mark0, ByShape.mark130, ByShape.template12, [
       (EN.Certificate.SharedKeys.v12465,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove38)]⟩,
     ⟨(blockIndex 0), (blockIndex 131), ByShape.mark0, ByShape.mark131, ByShape.template12, [
       (EN.Certificate.SharedKeys.v12465,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 0), (blockIndex 133), ByShape.mark0, ByShape.mark133, ByShape.template13, [
       (EN.Certificate.SharedKeys.v12830,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 0), (blockIndex 134), ByShape.mark0, ByShape.mark134, ByShape.template13, [
       (EN.Certificate.SharedKeys.v12836,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 0), (blockIndex 136), ByShape.mark0, ByShape.mark136, ByShape.template13, [
       (EN.Certificate.SharedKeys.v12843,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 0), (blockIndex 137), ByShape.mark0, ByShape.mark137, ByShape.template13, [
       (EN.Certificate.SharedKeys.v12855,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 0), (blockIndex 138), ByShape.mark0, ByShape.mark138, ByShape.template13, [
       (EN.Certificate.SharedKeys.v12849,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 0), (blockIndex 139), ByShape.mark0, ByShape.mark139, ByShape.template13, [
       (EN.Certificate.SharedKeys.v12868,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 0), (blockIndex 140), ByShape.mark0, ByShape.mark140, ByShape.template13, [
       (EN.Certificate.SharedKeys.v12861,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 0), (blockIndex 142), ByShape.mark0, ByShape.mark142, ByShape.template14, [
       (EN.Certificate.SharedKeys.v13139,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove45)]⟩,
     ⟨(blockIndex 0), (blockIndex 143), ByShape.mark0, ByShape.mark143, ByShape.template14, [
       (EN.Certificate.SharedKeys.v13151,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove45)]⟩,
     ⟨(blockIndex 0), (blockIndex 145), ByShape.mark0, ByShape.mark145, ByShape.template14, [
       (EN.Certificate.SharedKeys.v13158,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove45)]⟩,
     ⟨(blockIndex 0), (blockIndex 146), ByShape.mark0, ByShape.mark146, ByShape.template14, [
       (EN.Certificate.SharedKeys.v13145,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove45)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives0064
end

section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives0096


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 0), (blockIndex 147), ByShape.mark0, ByShape.mark147, ByShape.template14, [
      (EN.Certificate.SharedKeys.v13170,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove45)]⟩,
     ⟨(blockIndex 0), (blockIndex 148), ByShape.mark0, ByShape.mark148, ByShape.template14, [
       (EN.Certificate.SharedKeys.v13164,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove45)]⟩,
     ⟨(blockIndex 0), (blockIndex 149), ByShape.mark0, ByShape.mark149, ByShape.template14, [
       (EN.Certificate.SharedKeys.v13183,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove45)]⟩,
     ⟨(blockIndex 0), (blockIndex 150), ByShape.mark0, ByShape.mark150, ByShape.template14, [
       (EN.Certificate.SharedKeys.v13176,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove45)]⟩,
     ⟨(blockIndex 0), (blockIndex 152), ByShape.mark0, ByShape.mark152, ByShape.template15, [
       (EN.Certificate.SharedKeys.v02421,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 153), ByShape.mark0, ByShape.mark153, ByShape.template16, [
       (EN.Certificate.SharedKeys.v06189,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 0), (blockIndex 154), ByShape.mark0, ByShape.mark154, ByShape.template15, [
       (EN.Certificate.SharedKeys.v02437,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 155), ByShape.mark0, ByShape.mark155, ByShape.template16, [
       (EN.Certificate.SharedKeys.v06175,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 0), (blockIndex 158), ByShape.mark0, ByShape.mark158, ByShape.template15, [
       (EN.Certificate.SharedKeys.v02450,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 159), ByShape.mark0, ByShape.mark159, ByShape.template16, [
       (EN.Certificate.SharedKeys.v06094,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 0), (blockIndex 160), ByShape.mark0, ByShape.mark160, ByShape.template15, [
       (EN.Certificate.SharedKeys.v02462,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 161), ByShape.mark0, ByShape.mark161, ByShape.template16, [
       (EN.Certificate.SharedKeys.v06125,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 0), (blockIndex 162), ByShape.mark0, ByShape.mark162, ByShape.template15, [
       (EN.Certificate.SharedKeys.v02478,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 163), ByShape.mark0, ByShape.mark163, ByShape.template16, [
       (EN.Certificate.SharedKeys.v06195,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 0), (blockIndex 164), ByShape.mark0, ByShape.mark164, ByShape.template16, [
       (EN.Certificate.SharedKeys.v06150,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 0), (blockIndex 165), ByShape.mark0, ByShape.mark165, ByShape.template17, [
       (EN.Certificate.SharedKeys.v07356,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 0), (blockIndex 166), ByShape.mark0, ByShape.mark166, ByShape.template17, [
       (EN.Certificate.SharedKeys.v07336,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 0), (blockIndex 168), ByShape.mark0, ByShape.mark168, ByShape.template17, [
       (EN.Certificate.SharedKeys.v07308,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 0), (blockIndex 169), ByShape.mark0, ByShape.mark169, ByShape.template17, [
       (EN.Certificate.SharedKeys.v07362,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 0), (blockIndex 170), ByShape.mark0, ByShape.mark170, ByShape.template17, [
       (EN.Certificate.SharedKeys.v07367,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 0), (blockIndex 171), ByShape.mark0, ByShape.mark171, ByShape.template17, [
       (EN.Certificate.SharedKeys.v07379,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 0), (blockIndex 172), ByShape.mark0, ByShape.mark172, ByShape.template17, [
       (EN.Certificate.SharedKeys.v07373,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 0), (blockIndex 173), ByShape.mark0, ByShape.mark173, ByShape.template18, [
       (EN.Certificate.SharedKeys.v12372,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove49)]⟩,
     ⟨(blockIndex 0), (blockIndex 174), ByShape.mark0, ByShape.mark174, ByShape.template18, [
       (EN.Certificate.SharedKeys.v12341,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove49)]⟩,
     ⟨(blockIndex 0), (blockIndex 176), ByShape.mark0, ByShape.mark176, ByShape.template18, [
       (EN.Certificate.SharedKeys.v12378,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove49)]⟩,
     ⟨(blockIndex 0), (blockIndex 177), ByShape.mark0, ByShape.mark177, ByShape.template18, [
       (EN.Certificate.SharedKeys.v12389,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove49)]⟩,
     ⟨(blockIndex 0), (blockIndex 178), ByShape.mark0, ByShape.mark178, ByShape.template18, [
       (EN.Certificate.SharedKeys.v12395,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove49)]⟩,
     ⟨(blockIndex 0), (blockIndex 179), ByShape.mark0, ByShape.mark179, ByShape.template18, [
       (EN.Certificate.SharedKeys.v12383,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove49)]⟩,
     ⟨(blockIndex 0), (blockIndex 180), ByShape.mark0, ByShape.mark180, ByShape.template18, [
       (EN.Certificate.SharedKeys.v12401,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove49)]⟩,
     ⟨(blockIndex 0), (blockIndex 181), ByShape.mark0, ByShape.mark181, ByShape.template19, [
       (EN.Certificate.SharedKeys.v12471,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove51)]⟩,
     ⟨(blockIndex 0), (blockIndex 182), ByShape.mark0, ByShape.mark182, ByShape.template19, [
       (EN.Certificate.SharedKeys.v12450,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove51)]⟩,
     ⟨(blockIndex 0), (blockIndex 184), ByShape.mark0, ByShape.mark184, ByShape.template19, [
       (EN.Certificate.SharedKeys.v12476,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove51)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives0096
end

section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives0128


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 0), (blockIndex 185), ByShape.mark0, ByShape.mark185, ByShape.template19, [
      (EN.Certificate.SharedKeys.v12476,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove52)]⟩,
     ⟨(blockIndex 0), (blockIndex 186), ByShape.mark0, ByShape.mark186, ByShape.template19, [
       (EN.Certificate.SharedKeys.v12486,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove51)]⟩,
     ⟨(blockIndex 0), (blockIndex 187), ByShape.mark0, ByShape.mark187, ByShape.template19, [
       (EN.Certificate.SharedKeys.v12486,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove52)]⟩,
     ⟨(blockIndex 0), (blockIndex 188), ByShape.mark0, ByShape.mark188, ByShape.template19, [
       (EN.Certificate.SharedKeys.v12481,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove51)]⟩,
     ⟨(blockIndex 0), (blockIndex 189), ByShape.mark0, ByShape.mark189, ByShape.template19, [
       (EN.Certificate.SharedKeys.v12492,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove51)]⟩,
     ⟨(blockIndex 0), (blockIndex 190), ByShape.mark0, ByShape.mark190, ByShape.template20, [
       (EN.Certificate.SharedKeys.v09666,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove57)]⟩,
     ⟨(blockIndex 0), (blockIndex 191), ByShape.mark0, ByShape.mark191, ByShape.template20, [
       (EN.Certificate.SharedKeys.v09624,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove57)]⟩,
     ⟨(blockIndex 0), (blockIndex 192), ByShape.mark0, ByShape.mark192, ByShape.template20, [
       (EN.Certificate.SharedKeys.v09673,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove57)]⟩,
     ⟨(blockIndex 0), (blockIndex 193), ByShape.mark0, ByShape.mark193, ByShape.template20, [
       (EN.Certificate.SharedKeys.v09631,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove58)]⟩,
     ⟨(blockIndex 0), (blockIndex 194), ByShape.mark0, ByShape.mark194, ByShape.template20, [
       (EN.Certificate.SharedKeys.v09699,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove57)]⟩,
     ⟨(blockIndex 0), (blockIndex 195), ByShape.mark0, ByShape.mark195, ByShape.template20, [
       (EN.Certificate.SharedKeys.v09685,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove57)]⟩,
     ⟨(blockIndex 0), (blockIndex 196), ByShape.mark0, ByShape.mark196, ByShape.template20, [
       (EN.Certificate.SharedKeys.v09678,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove57)]⟩,
     ⟨(blockIndex 0), (blockIndex 197), ByShape.mark0, ByShape.mark197, ByShape.template20, [
       (EN.Certificate.SharedKeys.v09692,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove57)]⟩,
     ⟨(blockIndex 0), (blockIndex 198), ByShape.mark0, ByShape.mark198, ByShape.template21, [
       (EN.Certificate.SharedKeys.v10138,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove59)]⟩,
     ⟨(blockIndex 0), (blockIndex 199), ByShape.mark0, ByShape.mark199, ByShape.template21, [
       (EN.Certificate.SharedKeys.v10070,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove59)]⟩,
     ⟨(blockIndex 0), (blockIndex 200), ByShape.mark0, ByShape.mark200, ByShape.template21, [
       (EN.Certificate.SharedKeys.v10145,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove59)]⟩,
     ⟨(blockIndex 0), (blockIndex 201), ByShape.mark0, ByShape.mark201, ByShape.template21, [
       (EN.Certificate.SharedKeys.v10077,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 0), (blockIndex 202), ByShape.mark0, ByShape.mark202, ByShape.template21, [
       (EN.Certificate.SharedKeys.v10117,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove59)]⟩,
     ⟨(blockIndex 0), (blockIndex 203), ByShape.mark0, ByShape.mark203, ByShape.template21, [
       (EN.Certificate.SharedKeys.v10171,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove59)]⟩,
     ⟨(blockIndex 0), (blockIndex 204), ByShape.mark0, ByShape.mark204, ByShape.template21, [
       (EN.Certificate.SharedKeys.v10157,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove59)]⟩,
     ⟨(blockIndex 0), (blockIndex 205), ByShape.mark0, ByShape.mark205, ByShape.template21, [
       (EN.Certificate.SharedKeys.v10150,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove59)]⟩,
     ⟨(blockIndex 0), (blockIndex 206), ByShape.mark0, ByShape.mark206, ByShape.template21, [
       (EN.Certificate.SharedKeys.v10164,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove59)]⟩,
     ⟨(blockIndex 0), (blockIndex 207), ByShape.mark0, ByShape.mark207, ByShape.template22, [
       (EN.Certificate.SharedKeys.v12874,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove61)]⟩,
     ⟨(blockIndex 0), (blockIndex 208), ByShape.mark0, ByShape.mark208, ByShape.template22, [
       (EN.Certificate.SharedKeys.v12836,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove61)]⟩,
     ⟨(blockIndex 0), (blockIndex 209), ByShape.mark0, ByShape.mark209, ByShape.template22, [
       (EN.Certificate.SharedKeys.v12887,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove61)]⟩,
     ⟨(blockIndex 0), (blockIndex 210), ByShape.mark0, ByShape.mark210, ByShape.template22, [
       (EN.Certificate.SharedKeys.v12881,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove61)]⟩,
     ⟨(blockIndex 0), (blockIndex 211), ByShape.mark0, ByShape.mark211, ByShape.template22, [
       (EN.Certificate.SharedKeys.v12922,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove61)]⟩,
     ⟨(blockIndex 0), (blockIndex 212), ByShape.mark0, ByShape.mark212, ByShape.template22, [
       (EN.Certificate.SharedKeys.v12908,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove61)]⟩,
     ⟨(blockIndex 0), (blockIndex 213), ByShape.mark0, ByShape.mark213, ByShape.template22, [
       (EN.Certificate.SharedKeys.v12901,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove61)]⟩,
     ⟨(blockIndex 0), (blockIndex 214), ByShape.mark0, ByShape.mark214, ByShape.template22, [
       (EN.Certificate.SharedKeys.v12894,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove61)]⟩,
     ⟨(blockIndex 0), (blockIndex 215), ByShape.mark0, ByShape.mark215, ByShape.template22, [
       (EN.Certificate.SharedKeys.v12915,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove61)]⟩,
     ⟨(blockIndex 0), (blockIndex 216), ByShape.mark0, ByShape.mark216, ByShape.template23, [
       (EN.Certificate.SharedKeys.v13233,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove63)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives0128
end

section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives0160


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 0), (blockIndex 217), ByShape.mark0, ByShape.mark217, ByShape.template23, [
      (EN.Certificate.SharedKeys.v13151,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove63)]⟩,
     ⟨(blockIndex 0), (blockIndex 218), ByShape.mark0, ByShape.mark218, ByShape.template23, [
       (EN.Certificate.SharedKeys.v13246,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove63)]⟩,
     ⟨(blockIndex 0), (blockIndex 219), ByShape.mark0, ByShape.mark219, ByShape.template23, [
       (EN.Certificate.SharedKeys.v13240,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove63)]⟩,
     ⟨(blockIndex 0), (blockIndex 220), ByShape.mark0, ByShape.mark220, ByShape.template23, [
       (EN.Certificate.SharedKeys.v13195,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove63)]⟩,
     ⟨(blockIndex 0), (blockIndex 221), ByShape.mark0, ByShape.mark221, ByShape.template23, [
       (EN.Certificate.SharedKeys.v13281,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove63)]⟩,
     ⟨(blockIndex 0), (blockIndex 222), ByShape.mark0, ByShape.mark222, ByShape.template23, [
       (EN.Certificate.SharedKeys.v13267,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove63)]⟩,
     ⟨(blockIndex 0), (blockIndex 223), ByShape.mark0, ByShape.mark223, ByShape.template23, [
       (EN.Certificate.SharedKeys.v13260,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove63)]⟩,
     ⟨(blockIndex 0), (blockIndex 224), ByShape.mark0, ByShape.mark224, ByShape.template23, [
       (EN.Certificate.SharedKeys.v13253,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove63)]⟩,
     ⟨(blockIndex 0), (blockIndex 225), ByShape.mark0, ByShape.mark225, ByShape.template23, [
       (EN.Certificate.SharedKeys.v13274,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove63)]⟩,
     ⟨(blockIndex 0), (blockIndex 262), ByShape.mark0, ByShape.mark262, ByShape.template24, [
       (EN.Certificate.SharedKeys.v12929,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove73)]⟩,
     ⟨(blockIndex 0), (blockIndex 263), ByShape.mark0, ByShape.mark263, ByShape.template24, [
       (EN.Certificate.SharedKeys.v12887,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove73)]⟩,
     ⟨(blockIndex 0), (blockIndex 265), ByShape.mark0, ByShape.mark265, ByShape.template24, [
       (EN.Certificate.SharedKeys.v12843,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove73)]⟩,
     ⟨(blockIndex 0), (blockIndex 266), ByShape.mark0, ByShape.mark266, ByShape.template24, [
       (EN.Certificate.SharedKeys.v12941,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove73)]⟩,
     ⟨(blockIndex 0), (blockIndex 267), ByShape.mark0, ByShape.mark267, ByShape.template24, [
       (EN.Certificate.SharedKeys.v12954,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove73)]⟩,
     ⟨(blockIndex 0), (blockIndex 268), ByShape.mark0, ByShape.mark268, ByShape.template24, [
       (EN.Certificate.SharedKeys.v12947,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove73)]⟩,
     ⟨(blockIndex 0), (blockIndex 270), ByShape.mark0, ByShape.mark270, ByShape.template24, [
       (EN.Certificate.SharedKeys.v12935,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove73)]⟩,
     ⟨(blockIndex 0), (blockIndex 271), ByShape.mark0, ByShape.mark271, ByShape.template25, [
       (EN.Certificate.SharedKeys.v13288,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove74)]⟩,
     ⟨(blockIndex 0), (blockIndex 272), ByShape.mark0, ByShape.mark272, ByShape.template25, [
       (EN.Certificate.SharedKeys.v13246,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove74)]⟩,
     ⟨(blockIndex 0), (blockIndex 274), ByShape.mark0, ByShape.mark274, ByShape.template25, [
       (EN.Certificate.SharedKeys.v13158,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove74)]⟩,
     ⟨(blockIndex 0), (blockIndex 275), ByShape.mark0, ByShape.mark275, ByShape.template25, [
       (EN.Certificate.SharedKeys.v13202,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove74)]⟩,
     ⟨(blockIndex 0), (blockIndex 276), ByShape.mark0, ByShape.mark276, ByShape.template25, [
       (EN.Certificate.SharedKeys.v13300,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove74)]⟩,
     ⟨(blockIndex 0), (blockIndex 277), ByShape.mark0, ByShape.mark277, ByShape.template25, [
       (EN.Certificate.SharedKeys.v13313,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove74)]⟩,
     ⟨(blockIndex 0), (blockIndex 278), ByShape.mark0, ByShape.mark278, ByShape.template25, [
       (EN.Certificate.SharedKeys.v13306,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove74)]⟩,
     ⟨(blockIndex 0), (blockIndex 280), ByShape.mark0, ByShape.mark280, ByShape.template25, [
       (EN.Certificate.SharedKeys.v13294,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove74)]⟩,
     ⟨(blockIndex 0), (blockIndex 281), ByShape.mark0, ByShape.mark281, ByShape.template26, [
       (EN.Certificate.SharedKeys.v14491,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove75)]⟩,
     ⟨(blockIndex 0), (blockIndex 282), ByShape.mark0, ByShape.mark282, ByShape.template26, [
       (EN.Certificate.SharedKeys.v14497,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove75)]⟩,
     ⟨(blockIndex 0), (blockIndex 284), ByShape.mark0, ByShape.mark284, ByShape.template26, [
       (EN.Certificate.SharedKeys.v14502,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove75)]⟩,
     ⟨(blockIndex 0), (blockIndex 285), ByShape.mark0, ByShape.mark285, ByShape.template26, [
       (EN.Certificate.SharedKeys.v14520,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove75)]⟩,
     ⟨(blockIndex 0), (blockIndex 286), ByShape.mark0, ByShape.mark286, ByShape.template26, [
       (EN.Certificate.SharedKeys.v14507,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove75)]⟩,
     ⟨(blockIndex 0), (blockIndex 287), ByShape.mark0, ByShape.mark287, ByShape.template26, [
       (EN.Certificate.SharedKeys.v14526,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove75)]⟩,
     ⟨(blockIndex 0), (blockIndex 288), ByShape.mark0, ByShape.mark288, ByShape.template26, [
       (EN.Certificate.SharedKeys.v14512,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove75)]⟩,
     ⟨(blockIndex 0), (blockIndex 290), ByShape.mark0, ByShape.mark290, ByShape.template26, [
       (EN.Certificate.SharedKeys.v14516,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove75)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives0160
end

section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives0192


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 0), (blockIndex 291), ByShape.mark0, ByShape.mark291, ByShape.template27, [
      (EN.Certificate.SharedKeys.v14552,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove83)]⟩,
     ⟨(blockIndex 0), (blockIndex 292), ByShape.mark0, ByShape.mark292, ByShape.template27, [
       (EN.Certificate.SharedKeys.v14558,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove83)]⟩,
     ⟨(blockIndex 0), (blockIndex 294), ByShape.mark0, ByShape.mark294, ByShape.template27, [
       (EN.Certificate.SharedKeys.v14563,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove83)]⟩,
     ⟨(blockIndex 0), (blockIndex 295), ByShape.mark0, ByShape.mark295, ByShape.template27, [
       (EN.Certificate.SharedKeys.v14542,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove83)]⟩,
     ⟨(blockIndex 0), (blockIndex 296), ByShape.mark0, ByShape.mark296, ByShape.template27, [
       (EN.Certificate.SharedKeys.v14581,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove83)]⟩,
     ⟨(blockIndex 0), (blockIndex 297), ByShape.mark0, ByShape.mark297, ByShape.template27, [
       (EN.Certificate.SharedKeys.v14568,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove83)]⟩,
     ⟨(blockIndex 0), (blockIndex 298), ByShape.mark0, ByShape.mark298, ByShape.template27, [
       (EN.Certificate.SharedKeys.v14587,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove83)]⟩,
     ⟨(blockIndex 0), (blockIndex 299), ByShape.mark0, ByShape.mark299, ByShape.template27, [
       (EN.Certificate.SharedKeys.v14573,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove83)]⟩,
     ⟨(blockIndex 0), (blockIndex 301), ByShape.mark0, ByShape.mark301, ByShape.template27, [
       (EN.Certificate.SharedKeys.v14577,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove83)]⟩,
     ⟨(blockIndex 4), (blockIndex 4), ByShape.mark4, ByShape.mark4, ByShape.template0, [
       (EN.Certificate.SharedKeys.v02493,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 4), (blockIndex 5), ByShape.mark4, ByShape.mark5, ByShape.template0, [
       (EN.Certificate.SharedKeys.v02505,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 4), (blockIndex 6), ByShape.mark4, ByShape.mark6, ByShape.template1, [
       (EN.Certificate.SharedKeys.v02472,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 4), (blockIndex 7), ByShape.mark4, ByShape.mark7, ByShape.template2, [
       (EN.Certificate.SharedKeys.v04874,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 4), (blockIndex 8), ByShape.mark4, ByShape.mark8, ByShape.template1, [
       (EN.Certificate.SharedKeys.v02488,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 4), (blockIndex 9), ByShape.mark4, ByShape.mark9, ByShape.template2, [
       (EN.Certificate.SharedKeys.v04880,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove10)]⟩,
     ⟨(blockIndex 4), (blockIndex 14), ByShape.mark4, ByShape.mark14, ByShape.template2, [
       (EN.Certificate.SharedKeys.v04890,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 4), (blockIndex 15), ByShape.mark4, ByShape.mark15, ByShape.template1, [
       (EN.Certificate.SharedKeys.v02501,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 4), (blockIndex 16), ByShape.mark4, ByShape.mark16, ByShape.template2, [
       (EN.Certificate.SharedKeys.v04895,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 4), (blockIndex 17), ByShape.mark4, ByShape.mark17, ByShape.template1, [
       (EN.Certificate.SharedKeys.v02510,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 4), (blockIndex 18), ByShape.mark4, ByShape.mark18, ByShape.template2, [
       (EN.Certificate.SharedKeys.v04900,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 4), (blockIndex 19), ByShape.mark4, ByShape.mark19, ByShape.template3, [
       (EN.Certificate.SharedKeys.v02468,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 4), (blockIndex 20), ByShape.mark4, ByShape.mark20, ByShape.template4, [
       (EN.Certificate.SharedKeys.v06075,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 4), (blockIndex 21), ByShape.mark4, ByShape.mark21, ByShape.template3, [
       (EN.Certificate.SharedKeys.v02480,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 4), (blockIndex 22), ByShape.mark4, ByShape.mark22, ByShape.template4, [
       (EN.Certificate.SharedKeys.v06118,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 4), (blockIndex 25), ByShape.mark4, ByShape.mark25, ByShape.template3, [
       (EN.Certificate.SharedKeys.v02462,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove6)]⟩,
     ⟨(blockIndex 4), (blockIndex 26), ByShape.mark4, ByShape.mark26, ByShape.template4, [
       (EN.Certificate.SharedKeys.v06125,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 4), (blockIndex 27), ByShape.mark4, ByShape.mark27, ByShape.template3, [
       (EN.Certificate.SharedKeys.v02494,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove6)]⟩,
     ⟨(blockIndex 4), (blockIndex 28), ByShape.mark4, ByShape.mark28, ByShape.template4, [
       (EN.Certificate.SharedKeys.v06106,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 4), (blockIndex 29), ByShape.mark4, ByShape.mark29, ByShape.template4, [
       (EN.Certificate.SharedKeys.v06112,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 4), (blockIndex 30), ByShape.mark4, ByShape.mark30, ByShape.template3, [
       (EN.Certificate.SharedKeys.v02506,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove6)]⟩,
     ⟨(blockIndex 4), (blockIndex 31), ByShape.mark4, ByShape.mark31, ByShape.template4, [
       (EN.Certificate.SharedKeys.v06131,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 4), (blockIndex 32), ByShape.mark4, ByShape.mark32, ByShape.template5, [
       (EN.Certificate.SharedKeys.v07314,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove16)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives0192
end

section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives0224


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 4), (blockIndex 33), ByShape.mark4, ByShape.mark33, ByShape.template5, [
      (EN.Certificate.SharedKeys.v07343,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 4), (blockIndex 35), ByShape.mark4, ByShape.mark35, ByShape.template5, [
       (EN.Certificate.SharedKeys.v07367,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 4), (blockIndex 36), ByShape.mark4, ByShape.mark36, ByShape.template5, [
       (EN.Certificate.SharedKeys.v07373,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove17)]⟩,
     ⟨(blockIndex 4), (blockIndex 37), ByShape.mark4, ByShape.mark37, ByShape.template5, [
       (EN.Certificate.SharedKeys.v07385,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 4), (blockIndex 38), ByShape.mark4, ByShape.mark38, ByShape.template5, [
       (EN.Certificate.SharedKeys.v07391,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 4), (blockIndex 39), ByShape.mark4, ByShape.mark39, ByShape.template5, [
       (EN.Certificate.SharedKeys.v07396,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 4), (blockIndex 40), ByShape.mark4, ByShape.mark40, ByShape.template6, [
       (EN.Certificate.SharedKeys.v02464,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 4), (blockIndex 41), ByShape.mark4, ByShape.mark41, ByShape.template7, [
       (EN.Certificate.SharedKeys.v06182,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 4), (blockIndex 42), ByShape.mark4, ByShape.mark42, ByShape.template6, [
       (EN.Certificate.SharedKeys.v02484,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 4), (blockIndex 43), ByShape.mark4, ByShape.mark43, ByShape.template7, [
       (EN.Certificate.SharedKeys.v06100,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 4), (blockIndex 44), ByShape.mark4, ByShape.mark44, ByShape.template6, [
       (EN.Certificate.SharedKeys.v02478,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove3)]⟩,
     ⟨(blockIndex 4), (blockIndex 45), ByShape.mark4, ByShape.mark45, ByShape.template7, [
       (EN.Certificate.SharedKeys.v06195,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 4), (blockIndex 48), ByShape.mark4, ByShape.mark48, ByShape.template6, [
       (EN.Certificate.SharedKeys.v02496,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 4), (blockIndex 49), ByShape.mark4, ByShape.mark49, ByShape.template7, [
       (EN.Certificate.SharedKeys.v06201,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 4), (blockIndex 50), ByShape.mark4, ByShape.mark50, ByShape.template6, [
       (EN.Certificate.SharedKeys.v02506,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove3)]⟩,
     ⟨(blockIndex 4), (blockIndex 51), ByShape.mark4, ByShape.mark51, ByShape.template7, [
       (EN.Certificate.SharedKeys.v06131,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 4), (blockIndex 52), ByShape.mark4, ByShape.mark52, ByShape.template7, [
       (EN.Certificate.SharedKeys.v06156,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 4), (blockIndex 53), ByShape.mark4, ByShape.mark53, ByShape.template8, [
       (EN.Certificate.SharedKeys.v07350,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 4), (blockIndex 54), ByShape.mark4, ByShape.mark54, ByShape.template8, [
       (EN.Certificate.SharedKeys.v07320,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 4), (blockIndex 55), ByShape.mark4, ByShape.mark55, ByShape.template8, [
       (EN.Certificate.SharedKeys.v07379,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 4), (blockIndex 57), ByShape.mark4, ByShape.mark57, ByShape.template8, [
       (EN.Certificate.SharedKeys.v07379,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 4), (blockIndex 58), ByShape.mark4, ByShape.mark58, ByShape.template8, [
       (EN.Certificate.SharedKeys.v07402,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 4), (blockIndex 59), ByShape.mark4, ByShape.mark59, ByShape.template8, [
       (EN.Certificate.SharedKeys.v07396,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 4), (blockIndex 60), ByShape.mark4, ByShape.mark60, ByShape.template8, [
       (EN.Certificate.SharedKeys.v07396,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 4), (blockIndex 61), ByShape.mark4, ByShape.mark61, ByShape.template9, [
       (EN.Certificate.SharedKeys.v09645,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 4), (blockIndex 62), ByShape.mark4, ByShape.mark62, ByShape.template9, [
       (EN.Certificate.SharedKeys.v09659,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove25)]⟩,
     ⟨(blockIndex 4), (blockIndex 63), ByShape.mark4, ByShape.mark63, ByShape.template9, [
       (EN.Certificate.SharedKeys.v09685,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 4), (blockIndex 64), ByShape.mark4, ByShape.mark64, ByShape.template9, [
       (EN.Certificate.SharedKeys.v09699,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove25)]⟩,
     ⟨(blockIndex 4), (blockIndex 65), ByShape.mark4, ByShape.mark65, ByShape.template9, [
       (EN.Certificate.SharedKeys.v09732,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 4), (blockIndex 66), ByShape.mark4, ByShape.mark66, ByShape.template9, [
       (EN.Certificate.SharedKeys.v09713,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 4), (blockIndex 67), ByShape.mark4, ByShape.mark67, ByShape.template9, [
       (EN.Certificate.SharedKeys.v09739,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 4), (blockIndex 68), ByShape.mark4, ByShape.mark68, ByShape.template9, [
       (EN.Certificate.SharedKeys.v09725,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove25)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives0224
end
end

section
section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives0256


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 4), (blockIndex 69), ByShape.mark4, ByShape.mark69, ByShape.template10, [
      (EN.Certificate.SharedKeys.v10091,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 4), (blockIndex 70), ByShape.mark4, ByShape.mark70, ByShape.template10, [
       (EN.Certificate.SharedKeys.v10105,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove27)]⟩,
     ⟨(blockIndex 4), (blockIndex 71), ByShape.mark4, ByShape.mark71, ByShape.template10, [
       (EN.Certificate.SharedKeys.v10157,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 4), (blockIndex 72), ByShape.mark4, ByShape.mark72, ByShape.template10, [
       (EN.Certificate.SharedKeys.v10171,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove27)]⟩,
     ⟨(blockIndex 4), (blockIndex 73), ByShape.mark4, ByShape.mark73, ByShape.template10, [
       (EN.Certificate.SharedKeys.v10131,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 4), (blockIndex 74), ByShape.mark4, ByShape.mark74, ByShape.template10, [
       (EN.Certificate.SharedKeys.v10204,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 4), (blockIndex 75), ByShape.mark4, ByShape.mark75, ByShape.template10, [
       (EN.Certificate.SharedKeys.v10185,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 4), (blockIndex 76), ByShape.mark4, ByShape.mark76, ByShape.template10, [
       (EN.Certificate.SharedKeys.v10211,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 4), (blockIndex 77), ByShape.mark4, ByShape.mark77, ByShape.template10, [
       (EN.Certificate.SharedKeys.v10197,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove27)]⟩,
     ⟨(blockIndex 4), (blockIndex 116), ByShape.mark4, ByShape.mark116, ByShape.template11, [
       (EN.Certificate.SharedKeys.v12353,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 4), (blockIndex 117), ByShape.mark4, ByShape.mark117, ByShape.template11, [
       (EN.Certificate.SharedKeys.v12383,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 4), (blockIndex 120), ByShape.mark4, ByShape.mark120, ByShape.template11, [
       (EN.Certificate.SharedKeys.v12407,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 4), (blockIndex 121), ByShape.mark4, ByShape.mark121, ByShape.template11, [
       (EN.Certificate.SharedKeys.v12412,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 4), (blockIndex 122), ByShape.mark4, ByShape.mark122, ByShape.template11, [
       (EN.Certificate.SharedKeys.v12417,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 4), (blockIndex 124), ByShape.mark4, ByShape.mark124, ByShape.template12, [
       (EN.Certificate.SharedKeys.v12460,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove38)]⟩,
     ⟨(blockIndex 4), (blockIndex 125), ByShape.mark4, ByShape.mark125, ByShape.template12, [
       (EN.Certificate.SharedKeys.v12481,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove38)]⟩,
     ⟨(blockIndex 4), (blockIndex 128), ByShape.mark4, ByShape.mark128, ByShape.template12, [
       (EN.Certificate.SharedKeys.v12481,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 4), (blockIndex 129), ByShape.mark4, ByShape.mark129, ByShape.template12, [
       (EN.Certificate.SharedKeys.v12497,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove38)]⟩,
     ⟨(blockIndex 4), (blockIndex 130), ByShape.mark4, ByShape.mark130, ByShape.template12, [
       (EN.Certificate.SharedKeys.v12501,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove38)]⟩,
     ⟨(blockIndex 4), (blockIndex 131), ByShape.mark4, ByShape.mark131, ByShape.template12, [
       (EN.Certificate.SharedKeys.v12501,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 4), (blockIndex 133), ByShape.mark4, ByShape.mark133, ByShape.template13, [
       (EN.Certificate.SharedKeys.v12855,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 4), (blockIndex 134), ByShape.mark4, ByShape.mark134, ByShape.template13, [
       (EN.Certificate.SharedKeys.v12901,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 4), (blockIndex 136), ByShape.mark4, ByShape.mark136, ByShape.template13, [
       (EN.Certificate.SharedKeys.v12941,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 4), (blockIndex 137), ByShape.mark4, ByShape.mark137, ByShape.template13, [
       (EN.Certificate.SharedKeys.v12985,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 4), (blockIndex 138), ByShape.mark4, ByShape.mark138, ByShape.template13, [
       (EN.Certificate.SharedKeys.v12966,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 4), (blockIndex 139), ByShape.mark4, ByShape.mark139, ByShape.template13, [
       (EN.Certificate.SharedKeys.v12998,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 4), (blockIndex 140), ByShape.mark4, ByShape.mark140, ByShape.template13, [
       (EN.Certificate.SharedKeys.v12991,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 4), (blockIndex 142), ByShape.mark4, ByShape.mark142, ByShape.template14, [
       (EN.Certificate.SharedKeys.v13170,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove45)]⟩,
     ⟨(blockIndex 4), (blockIndex 143), ByShape.mark4, ByShape.mark143, ByShape.template14, [
       (EN.Certificate.SharedKeys.v13260,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove45)]⟩,
     ⟨(blockIndex 4), (blockIndex 145), ByShape.mark4, ByShape.mark145, ByShape.template14, [
       (EN.Certificate.SharedKeys.v13300,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove45)]⟩,
     ⟨(blockIndex 4), (blockIndex 146), ByShape.mark4, ByShape.mark146, ByShape.template14, [
       (EN.Certificate.SharedKeys.v13214,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove45)]⟩,
     ⟨(blockIndex 4), (blockIndex 147), ByShape.mark4, ByShape.mark147, ByShape.template14, [
       (EN.Certificate.SharedKeys.v13344,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove45)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives0256
end

section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives0288


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 4), (blockIndex 148), ByShape.mark4, ByShape.mark148, ByShape.template14, [
      (EN.Certificate.SharedKeys.v13325,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove45)]⟩,
     ⟨(blockIndex 4), (blockIndex 149), ByShape.mark4, ByShape.mark149, ByShape.template14, [
       (EN.Certificate.SharedKeys.v13357,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove45)]⟩,
     ⟨(blockIndex 4), (blockIndex 150), ByShape.mark4, ByShape.mark150, ByShape.template14, [
       (EN.Certificate.SharedKeys.v13350,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove45)]⟩,
     ⟨(blockIndex 4), (blockIndex 173), ByShape.mark4, ByShape.mark173, ByShape.template18, [
       (EN.Certificate.SharedKeys.v12389,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove49)]⟩,
     ⟨(blockIndex 4), (blockIndex 174), ByShape.mark4, ByShape.mark174, ByShape.template18, [
       (EN.Certificate.SharedKeys.v12359,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove49)]⟩,
     ⟨(blockIndex 4), (blockIndex 177), ByShape.mark4, ByShape.mark177, ByShape.template18, [
       (EN.Certificate.SharedKeys.v12423,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove49)]⟩,
     ⟨(blockIndex 4), (blockIndex 178), ByShape.mark4, ByShape.mark178, ByShape.template18, [
       (EN.Certificate.SharedKeys.v12428,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove49)]⟩,
     ⟨(blockIndex 4), (blockIndex 179), ByShape.mark4, ByShape.mark179, ByShape.template18, [
       (EN.Certificate.SharedKeys.v12412,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove49)]⟩,
     ⟨(blockIndex 4), (blockIndex 181), ByShape.mark4, ByShape.mark181, ByShape.template19, [
       (EN.Certificate.SharedKeys.v12486,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove51)]⟩,
     ⟨(blockIndex 4), (blockIndex 182), ByShape.mark4, ByShape.mark182, ByShape.template19, [
       (EN.Certificate.SharedKeys.v12465,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove51)]⟩,
     ⟨(blockIndex 4), (blockIndex 185), ByShape.mark4, ByShape.mark185, ByShape.template19, [
       (EN.Certificate.SharedKeys.v12492,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove54)]⟩,
     ⟨(blockIndex 4), (blockIndex 186), ByShape.mark4, ByShape.mark186, ByShape.template19, [
       (EN.Certificate.SharedKeys.v12506,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove51)]⟩,
     ⟨(blockIndex 4), (blockIndex 187), ByShape.mark4, ByShape.mark187, ByShape.template19, [
       (EN.Certificate.SharedKeys.v12511,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove51)]⟩,
     ⟨(blockIndex 4), (blockIndex 188), ByShape.mark4, ByShape.mark188, ByShape.template19, [
       (EN.Certificate.SharedKeys.v12501,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove51)]⟩,
     ⟨(blockIndex 4), (blockIndex 207), ByShape.mark4, ByShape.mark207, ByShape.template22, [
       (EN.Certificate.SharedKeys.v12922,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove61)]⟩,
     ⟨(blockIndex 4), (blockIndex 208), ByShape.mark4, ByShape.mark208, ByShape.template22, [
       (EN.Certificate.SharedKeys.v12868,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove61)]⟩,
     ⟨(blockIndex 4), (blockIndex 209), ByShape.mark4, ByShape.mark209, ByShape.template22, [
       (EN.Certificate.SharedKeys.v12954,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove61)]⟩,
     ⟨(blockIndex 4), (blockIndex 211), ByShape.mark4, ByShape.mark211, ByShape.template22, [
       (EN.Certificate.SharedKeys.v13024,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove61)]⟩,
     ⟨(blockIndex 4), (blockIndex 212), ByShape.mark4, ByShape.mark212, ByShape.template22, [
       (EN.Certificate.SharedKeys.v13017,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove61)]⟩,
     ⟨(blockIndex 4), (blockIndex 213), ByShape.mark4, ByShape.mark213, ByShape.template22, [
       (EN.Certificate.SharedKeys.v12998,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove61)]⟩,
     ⟨(blockIndex 4), (blockIndex 214), ByShape.mark4, ByShape.mark214, ByShape.template22, [
       (EN.Certificate.SharedKeys.v12979,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove61)]⟩,
     ⟨(blockIndex 4), (blockIndex 216), ByShape.mark4, ByShape.mark216, ByShape.template23, [
       (EN.Certificate.SharedKeys.v13281,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove63)]⟩,
     ⟨(blockIndex 4), (blockIndex 217), ByShape.mark4, ByShape.mark217, ByShape.template23, [
       (EN.Certificate.SharedKeys.v13183,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove63)]⟩,
     ⟨(blockIndex 4), (blockIndex 218), ByShape.mark4, ByShape.mark218, ByShape.template23, [
       (EN.Certificate.SharedKeys.v13313,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove63)]⟩,
     ⟨(blockIndex 4), (blockIndex 220), ByShape.mark4, ByShape.mark220, ByShape.template23, [
       (EN.Certificate.SharedKeys.v13227,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove63)]⟩,
     ⟨(blockIndex 4), (blockIndex 221), ByShape.mark4, ByShape.mark221, ByShape.template23, [
       (EN.Certificate.SharedKeys.v13383,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove63)]⟩,
     ⟨(blockIndex 4), (blockIndex 222), ByShape.mark4, ByShape.mark222, ByShape.template23, [
       (EN.Certificate.SharedKeys.v13376,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove63)]⟩,
     ⟨(blockIndex 4), (blockIndex 223), ByShape.mark4, ByShape.mark223, ByShape.template23, [
       (EN.Certificate.SharedKeys.v13357,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove63)]⟩,
     ⟨(blockIndex 4), (blockIndex 224), ByShape.mark4, ByShape.mark224, ByShape.template23, [
       (EN.Certificate.SharedKeys.v13338,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove63)]⟩,
     ⟨(blockIndex 4), (blockIndex 281), ByShape.mark4, ByShape.mark281, ByShape.template26, [
       (EN.Certificate.SharedKeys.v14520,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove75)]⟩,
     ⟨(blockIndex 4), (blockIndex 282), ByShape.mark4, ByShape.mark282, ByShape.template26, [
       (EN.Certificate.SharedKeys.v14526,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove76)]⟩,
     ⟨(blockIndex 4), (blockIndex 285), ByShape.mark4, ByShape.mark285, ByShape.template26, [
       (EN.Certificate.SharedKeys.v14532,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove75)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives0288
end

section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives0320


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 4), (blockIndex 286), ByShape.mark4, ByShape.mark286, ByShape.template26, [
      (EN.Certificate.SharedKeys.v14520,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove79)]⟩,
     ⟨(blockIndex 4), (blockIndex 287), ByShape.mark4, ByShape.mark287, ByShape.template26, [
       (EN.Certificate.SharedKeys.v14536,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove75)]⟩,
     ⟨(blockIndex 4), (blockIndex 288), ByShape.mark4, ByShape.mark288, ByShape.template26, [
       (EN.Certificate.SharedKeys.v14526,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove80)]⟩,
     ⟨(blockIndex 4), (blockIndex 291), ByShape.mark4, ByShape.mark291, ByShape.template27, [
       (EN.Certificate.SharedKeys.v14581,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove83)]⟩,
     ⟨(blockIndex 4), (blockIndex 292), ByShape.mark4, ByShape.mark292, ByShape.template27, [
       (EN.Certificate.SharedKeys.v14587,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove84)]⟩,
     ⟨(blockIndex 4), (blockIndex 295), ByShape.mark4, ByShape.mark295, ByShape.template27, [
       (EN.Certificate.SharedKeys.v14548,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove83)]⟩,
     ⟨(blockIndex 4), (blockIndex 296), ByShape.mark4, ByShape.mark296, ByShape.template27, [
       (EN.Certificate.SharedKeys.v14593,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove83)]⟩,
     ⟨(blockIndex 4), (blockIndex 297), ByShape.mark4, ByShape.mark297, ByShape.template27, [
       (EN.Certificate.SharedKeys.v14581,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove87)]⟩,
     ⟨(blockIndex 4), (blockIndex 298), ByShape.mark4, ByShape.mark298, ByShape.template27, [
       (EN.Certificate.SharedKeys.v14597,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove83)]⟩,
     ⟨(blockIndex 4), (blockIndex 299), ByShape.mark4, ByShape.mark299, ByShape.template27, [
       (EN.Certificate.SharedKeys.v14587,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove88)]⟩,
     ⟨(blockIndex 6), (blockIndex 6), ByShape.mark6, ByShape.mark6, ByShape.template28, [
       (EN.Certificate.SharedKeys.v02435,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 6), (blockIndex 7), ByShape.mark6, ByShape.mark7, ByShape.template29, [
       (EN.Certificate.SharedKeys.v04857,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 6), (blockIndex 8), ByShape.mark6, ByShape.mark8, ByShape.template28, [
       (EN.Certificate.SharedKeys.v02448,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 6), (blockIndex 9), ByShape.mark6, ByShape.mark9, ByShape.template29, [
       (EN.Certificate.SharedKeys.v04862,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 6), (blockIndex 12), ByShape.mark6, ByShape.mark12, ByShape.template28, [
       (EN.Certificate.SharedKeys.v02460,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 6), (blockIndex 13), ByShape.mark6, ByShape.mark13, ByShape.template29, [
       (EN.Certificate.SharedKeys.v04867,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 6), (blockIndex 14), ByShape.mark6, ByShape.mark14, ByShape.template29, [
       (EN.Certificate.SharedKeys.v04873,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 6), (blockIndex 15), ByShape.mark6, ByShape.mark15, ByShape.template28, [
       (EN.Certificate.SharedKeys.v02476,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 6), (blockIndex 16), ByShape.mark6, ByShape.mark16, ByShape.template29, [
       (EN.Certificate.SharedKeys.v04879,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 6), (blockIndex 17), ByShape.mark6, ByShape.mark17, ByShape.template28, [
       (EN.Certificate.SharedKeys.v02492,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 6), (blockIndex 18), ByShape.mark6, ByShape.mark18, ByShape.template29, [
       (EN.Certificate.SharedKeys.v04885,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 6), (blockIndex 19), ByShape.mark6, ByShape.mark19, ByShape.template30, [
       (EN.Certificate.SharedKeys.v02434,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 6), (blockIndex 20), ByShape.mark6, ByShape.mark20, ByShape.template31, [
       (EN.Certificate.SharedKeys.v06073,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 6), (blockIndex 21), ByShape.mark6, ByShape.mark21, ByShape.template30, [
       (EN.Certificate.SharedKeys.v02447,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 6), (blockIndex 22), ByShape.mark6, ByShape.mark22, ByShape.template31, [
       (EN.Certificate.SharedKeys.v06092,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 6), (blockIndex 25), ByShape.mark6, ByShape.mark25, ByShape.template30, [
       (EN.Certificate.SharedKeys.v02458,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove6)]⟩,
     ⟨(blockIndex 6), (blockIndex 26), ByShape.mark6, ByShape.mark26, ByShape.template31, [
       (EN.Certificate.SharedKeys.v06098,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 6), (blockIndex 27), ByShape.mark6, ByShape.mark27, ByShape.template30, [
       (EN.Certificate.SharedKeys.v02475,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 6), (blockIndex 28), ByShape.mark6, ByShape.mark28, ByShape.template31, [
       (EN.Certificate.SharedKeys.v06079,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 6), (blockIndex 29), ByShape.mark6, ByShape.mark29, ByShape.template31, [
       (EN.Certificate.SharedKeys.v06085,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 6), (blockIndex 30), ByShape.mark6, ByShape.mark30, ByShape.template30, [
       (EN.Certificate.SharedKeys.v02491,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 6), (blockIndex 31), ByShape.mark6, ByShape.mark31, ByShape.template31, [
       (EN.Certificate.SharedKeys.v06104,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove14)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives0320
end

section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives0352


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 6), (blockIndex 32), ByShape.mark6, ByShape.mark32, ByShape.template32, [
      (EN.Certificate.SharedKeys.v07301,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 6), (blockIndex 33), ByShape.mark6, ByShape.mark33, ByShape.template32, [
       (EN.Certificate.SharedKeys.v07307,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 6), (blockIndex 35), ByShape.mark6, ByShape.mark35, ByShape.template32, [
       (EN.Certificate.SharedKeys.v07313,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 6), (blockIndex 36), ByShape.mark6, ByShape.mark36, ByShape.template32, [
       (EN.Certificate.SharedKeys.v07313,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove17)]⟩,
     ⟨(blockIndex 6), (blockIndex 37), ByShape.mark6, ByShape.mark37, ByShape.template32, [
       (EN.Certificate.SharedKeys.v07319,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 6), (blockIndex 38), ByShape.mark6, ByShape.mark38, ByShape.template32, [
       (EN.Certificate.SharedKeys.v07319,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove17)]⟩,
     ⟨(blockIndex 6), (blockIndex 39), ByShape.mark6, ByShape.mark39, ByShape.template32, [
       (EN.Certificate.SharedKeys.v07324,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 6), (blockIndex 40), ByShape.mark6, ByShape.mark40, ByShape.template33, [
       (EN.Certificate.SharedKeys.v02433,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 6), (blockIndex 41), ByShape.mark6, ByShape.mark41, ByShape.template34, [
       (EN.Certificate.SharedKeys.v06167,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 6), (blockIndex 42), ByShape.mark6, ByShape.mark42, ByShape.template33, [
       (EN.Certificate.SharedKeys.v02447,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 6), (blockIndex 43), ByShape.mark6, ByShape.mark43, ByShape.template34, [
       (EN.Certificate.SharedKeys.v06092,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 6), (blockIndex 44), ByShape.mark6, ByShape.mark44, ByShape.template33, [
       (EN.Certificate.SharedKeys.v02446,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove3)]⟩,
     ⟨(blockIndex 6), (blockIndex 45), ByShape.mark6, ByShape.mark45, ByShape.template34, [
       (EN.Certificate.SharedKeys.v06180,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 6), (blockIndex 46), ByShape.mark6, ByShape.mark46, ByShape.template33, [
       (EN.Certificate.SharedKeys.v02459,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 6), (blockIndex 47), ByShape.mark6, ByShape.mark47, ByShape.template34, [
       (EN.Certificate.SharedKeys.v06173,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 6), (blockIndex 48), ByShape.mark6, ByShape.mark48, ByShape.template33, [
       (EN.Certificate.SharedKeys.v02474,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 6), (blockIndex 49), ByShape.mark6, ByShape.mark49, ByShape.template34, [
       (EN.Certificate.SharedKeys.v06187,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 6), (blockIndex 50), ByShape.mark6, ByShape.mark50, ByShape.template33, [
       (EN.Certificate.SharedKeys.v02490,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 6), (blockIndex 51), ByShape.mark6, ByShape.mark51, ByShape.template34, [
       (EN.Certificate.SharedKeys.v06123,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 6), (blockIndex 52), ByShape.mark6, ByShape.mark52, ByShape.template34, [
       (EN.Certificate.SharedKeys.v06148,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 6), (blockIndex 53), ByShape.mark6, ByShape.mark53, ByShape.template35, [
       (EN.Certificate.SharedKeys.v07330,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 6), (blockIndex 54), ByShape.mark6, ByShape.mark54, ByShape.template35, [
       (EN.Certificate.SharedKeys.v07307,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 6), (blockIndex 55), ByShape.mark6, ByShape.mark55, ByShape.template35, [
       (EN.Certificate.SharedKeys.v07342,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 6), (blockIndex 56), ByShape.mark6, ByShape.mark56, ByShape.template35, [
       (EN.Certificate.SharedKeys.v07335,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 6), (blockIndex 57), ByShape.mark6, ByShape.mark57, ByShape.template35, [
       (EN.Certificate.SharedKeys.v07342,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 6), (blockIndex 58), ByShape.mark6, ByShape.mark58, ByShape.template35, [
       (EN.Certificate.SharedKeys.v07355,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 6), (blockIndex 59), ByShape.mark6, ByShape.mark59, ByShape.template35, [
       (EN.Certificate.SharedKeys.v07349,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 6), (blockIndex 60), ByShape.mark6, ByShape.mark60, ByShape.template35, [
       (EN.Certificate.SharedKeys.v07349,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 6), (blockIndex 61), ByShape.mark6, ByShape.mark61, ByShape.template36, [
       (EN.Certificate.SharedKeys.v09618,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 6), (blockIndex 62), ByShape.mark6, ByShape.mark62, ByShape.template36, [
       (EN.Certificate.SharedKeys.v09623,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 6), (blockIndex 63), ByShape.mark6, ByShape.mark63, ByShape.template36, [
       (EN.Certificate.SharedKeys.v09630,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 6), (blockIndex 64), ByShape.mark6, ByShape.mark64, ByShape.template36, [
       (EN.Certificate.SharedKeys.v09637,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove24)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives0352
end

section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives0384


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 6), (blockIndex 65), ByShape.mark6, ByShape.mark65, ByShape.template36, [
      (EN.Certificate.SharedKeys.v09651,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 6), (blockIndex 66), ByShape.mark6, ByShape.mark66, ByShape.template36, [
       (EN.Certificate.SharedKeys.v09644,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 6), (blockIndex 67), ByShape.mark6, ByShape.mark67, ByShape.template36, [
       (EN.Certificate.SharedKeys.v09665,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 6), (blockIndex 68), ByShape.mark6, ByShape.mark68, ByShape.template36, [
       (EN.Certificate.SharedKeys.v09658,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 6), (blockIndex 69), ByShape.mark6, ByShape.mark69, ByShape.template37, [
       (EN.Certificate.SharedKeys.v10057,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 6), (blockIndex 70), ByShape.mark6, ByShape.mark70, ByShape.template37, [
       (EN.Certificate.SharedKeys.v10062,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 6), (blockIndex 71), ByShape.mark6, ByShape.mark71, ByShape.template37, [
       (EN.Certificate.SharedKeys.v10076,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 6), (blockIndex 72), ByShape.mark6, ByShape.mark72, ByShape.template37, [
       (EN.Certificate.SharedKeys.v10083,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 6), (blockIndex 73), ByShape.mark6, ByShape.mark73, ByShape.template37, [
       (EN.Certificate.SharedKeys.v10069,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 6), (blockIndex 74), ByShape.mark6, ByShape.mark74, ByShape.template37, [
       (EN.Certificate.SharedKeys.v10097,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 6), (blockIndex 75), ByShape.mark6, ByShape.mark75, ByShape.template37, [
       (EN.Certificate.SharedKeys.v10090,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 6), (blockIndex 76), ByShape.mark6, ByShape.mark76, ByShape.template37, [
       (EN.Certificate.SharedKeys.v10111,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 6), (blockIndex 77), ByShape.mark6, ByShape.mark77, ByShape.template37, [
       (EN.Certificate.SharedKeys.v10104,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 6), (blockIndex 116), ByShape.mark6, ByShape.mark116, ByShape.template38, [
       (EN.Certificate.SharedKeys.v12340,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 6), (blockIndex 117), ByShape.mark6, ByShape.mark117, ByShape.template38, [
       (EN.Certificate.SharedKeys.v12347,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 6), (blockIndex 119), ByShape.mark6, ByShape.mark119, ByShape.template38, [
       (EN.Certificate.SharedKeys.v12352,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 6), (blockIndex 120), ByShape.mark6, ByShape.mark120, ByShape.template38, [
       (EN.Certificate.SharedKeys.v12358,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 6), (blockIndex 121), ByShape.mark6, ByShape.mark121, ByShape.template38, [
       (EN.Certificate.SharedKeys.v12364,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 6), (blockIndex 122), ByShape.mark6, ByShape.mark122, ByShape.template38, [
       (EN.Certificate.SharedKeys.v12371,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 6), (blockIndex 124), ByShape.mark6, ByShape.mark124, ByShape.template39, [
       (EN.Certificate.SharedKeys.v12449,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove38)]⟩,
     ⟨(blockIndex 6), (blockIndex 125), ByShape.mark6, ByShape.mark125, ByShape.template39, [
       (EN.Certificate.SharedKeys.v12455,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove38)]⟩,
     ⟨(blockIndex 6), (blockIndex 127), ByShape.mark6, ByShape.mark127, ByShape.template39, [
       (EN.Certificate.SharedKeys.v12459,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove38)]⟩,
     ⟨(blockIndex 6), (blockIndex 128), ByShape.mark6, ByShape.mark128, ByShape.template39, [
       (EN.Certificate.SharedKeys.v12455,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 6), (blockIndex 129), ByShape.mark6, ByShape.mark129, ByShape.template39, [
       (EN.Certificate.SharedKeys.v12464,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove38)]⟩,
     ⟨(blockIndex 6), (blockIndex 130), ByShape.mark6, ByShape.mark130, ByShape.template39, [
       (EN.Certificate.SharedKeys.v12470,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove38)]⟩,
     ⟨(blockIndex 6), (blockIndex 131), ByShape.mark6, ByShape.mark131, ByShape.template39, [
       (EN.Certificate.SharedKeys.v12470,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 6), (blockIndex 133), ByShape.mark6, ByShape.mark133, ByShape.template40, [
       (EN.Certificate.SharedKeys.v12835,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 6), (blockIndex 134), ByShape.mark6, ByShape.mark134, ByShape.template40, [
       (EN.Certificate.SharedKeys.v12842,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 6), (blockIndex 136), ByShape.mark6, ByShape.mark136, ByShape.template40, [
       (EN.Certificate.SharedKeys.v12848,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 6), (blockIndex 137), ByShape.mark6, ByShape.mark137, ByShape.template40, [
       (EN.Certificate.SharedKeys.v12860,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 6), (blockIndex 138), ByShape.mark6, ByShape.mark138, ByShape.template40, [
       (EN.Certificate.SharedKeys.v12854,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 6), (blockIndex 139), ByShape.mark6, ByShape.mark139, ByShape.template40, [
       (EN.Certificate.SharedKeys.v12873,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove44)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives0384
end

section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives0416


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 6), (blockIndex 140), ByShape.mark6, ByShape.mark140, ByShape.template40, [
      (EN.Certificate.SharedKeys.v12867,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 6), (blockIndex 142), ByShape.mark6, ByShape.mark142, ByShape.template41, [
       (EN.Certificate.SharedKeys.v13144,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove45)]⟩,
     ⟨(blockIndex 6), (blockIndex 143), ByShape.mark6, ByShape.mark143, ByShape.template41, [
       (EN.Certificate.SharedKeys.v13157,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove45)]⟩,
     ⟨(blockIndex 6), (blockIndex 145), ByShape.mark6, ByShape.mark145, ByShape.template41, [
       (EN.Certificate.SharedKeys.v13163,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove45)]⟩,
     ⟨(blockIndex 6), (blockIndex 146), ByShape.mark6, ByShape.mark146, ByShape.template41, [
       (EN.Certificate.SharedKeys.v13150,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove45)]⟩,
     ⟨(blockIndex 6), (blockIndex 147), ByShape.mark6, ByShape.mark147, ByShape.template41, [
       (EN.Certificate.SharedKeys.v13175,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove45)]⟩,
     ⟨(blockIndex 6), (blockIndex 148), ByShape.mark6, ByShape.mark148, ByShape.template41, [
       (EN.Certificate.SharedKeys.v13169,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove45)]⟩,
     ⟨(blockIndex 6), (blockIndex 149), ByShape.mark6, ByShape.mark149, ByShape.template41, [
       (EN.Certificate.SharedKeys.v13188,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove45)]⟩,
     ⟨(blockIndex 6), (blockIndex 150), ByShape.mark6, ByShape.mark150, ByShape.template41, [
       (EN.Certificate.SharedKeys.v13182,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove45)]⟩,
     ⟨(blockIndex 6), (blockIndex 152), ByShape.mark6, ByShape.mark152, ByShape.template42, [
       (EN.Certificate.SharedKeys.v02432,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 6), (blockIndex 153), ByShape.mark6, ByShape.mark153, ByShape.template43, [
       (EN.Certificate.SharedKeys.v06193,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 6), (blockIndex 154), ByShape.mark6, ByShape.mark154, ByShape.template42, [
       (EN.Certificate.SharedKeys.v02446,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 6), (blockIndex 155), ByShape.mark6, ByShape.mark155, ByShape.template43, [
       (EN.Certificate.SharedKeys.v06180,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 6), (blockIndex 158), ByShape.mark6, ByShape.mark158, ByShape.template42, [
       (EN.Certificate.SharedKeys.v02458,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 6), (blockIndex 159), ByShape.mark6, ByShape.mark159, ByShape.template43, [
       (EN.Certificate.SharedKeys.v06098,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 6), (blockIndex 160), ByShape.mark6, ByShape.mark160, ByShape.template42, [
       (EN.Certificate.SharedKeys.v02473,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 6), (blockIndex 161), ByShape.mark6, ByShape.mark161, ByShape.template43, [
       (EN.Certificate.SharedKeys.v06129,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 6), (blockIndex 162), ByShape.mark6, ByShape.mark162, ByShape.template42, [
       (EN.Certificate.SharedKeys.v02489,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 6), (blockIndex 163), ByShape.mark6, ByShape.mark163, ByShape.template43, [
       (EN.Certificate.SharedKeys.v06199,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 6), (blockIndex 164), ByShape.mark6, ByShape.mark164, ByShape.template43, [
       (EN.Certificate.SharedKeys.v06154,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 6), (blockIndex 165), ByShape.mark6, ByShape.mark165, ByShape.template44, [
       (EN.Certificate.SharedKeys.v07361,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 6), (blockIndex 166), ByShape.mark6, ByShape.mark166, ByShape.template44, [
       (EN.Certificate.SharedKeys.v07342,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 6), (blockIndex 168), ByShape.mark6, ByShape.mark168, ByShape.template44, [
       (EN.Certificate.SharedKeys.v07313,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 6), (blockIndex 169), ByShape.mark6, ByShape.mark169, ByShape.template44, [
       (EN.Certificate.SharedKeys.v07366,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 6), (blockIndex 170), ByShape.mark6, ByShape.mark170, ByShape.template44, [
       (EN.Certificate.SharedKeys.v07372,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 6), (blockIndex 171), ByShape.mark6, ByShape.mark171, ByShape.template44, [
       (EN.Certificate.SharedKeys.v07384,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 6), (blockIndex 172), ByShape.mark6, ByShape.mark172, ByShape.template44, [
       (EN.Certificate.SharedKeys.v07378,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 6), (blockIndex 173), ByShape.mark6, ByShape.mark173, ByShape.template45, [
       (EN.Certificate.SharedKeys.v12377,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove49)]⟩,
     ⟨(blockIndex 6), (blockIndex 174), ByShape.mark6, ByShape.mark174, ByShape.template45, [
       (EN.Certificate.SharedKeys.v12347,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove49)]⟩,
     ⟨(blockIndex 6), (blockIndex 176), ByShape.mark6, ByShape.mark176, ByShape.template45, [
       (EN.Certificate.SharedKeys.v12382,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove49)]⟩,
     ⟨(blockIndex 6), (blockIndex 177), ByShape.mark6, ByShape.mark177, ByShape.template45, [
       (EN.Certificate.SharedKeys.v12394,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove49)]⟩,
     ⟨(blockIndex 6), (blockIndex 178), ByShape.mark6, ByShape.mark178, ByShape.template45, [
       (EN.Certificate.SharedKeys.v12400,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove49)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives0416
end

section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives0448


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 6), (blockIndex 179), ByShape.mark6, ByShape.mark179, ByShape.template45, [
      (EN.Certificate.SharedKeys.v12388,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove49)]⟩,
     ⟨(blockIndex 6), (blockIndex 180), ByShape.mark6, ByShape.mark180, ByShape.template45, [
       (EN.Certificate.SharedKeys.v12406,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove49)]⟩,
     ⟨(blockIndex 6), (blockIndex 181), ByShape.mark6, ByShape.mark181, ByShape.template46, [
       (EN.Certificate.SharedKeys.v12475,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove51)]⟩,
     ⟨(blockIndex 6), (blockIndex 182), ByShape.mark6, ByShape.mark182, ByShape.template46, [
       (EN.Certificate.SharedKeys.v12455,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove51)]⟩,
     ⟨(blockIndex 6), (blockIndex 184), ByShape.mark6, ByShape.mark184, ByShape.template46, [
       (EN.Certificate.SharedKeys.v12480,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove51)]⟩,
     ⟨(blockIndex 6), (blockIndex 185), ByShape.mark6, ByShape.mark185, ByShape.template46, [
       (EN.Certificate.SharedKeys.v12480,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove52)]⟩,
     ⟨(blockIndex 6), (blockIndex 186), ByShape.mark6, ByShape.mark186, ByShape.template46, [
       (EN.Certificate.SharedKeys.v12491,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove51)]⟩,
     ⟨(blockIndex 6), (blockIndex 187), ByShape.mark6, ByShape.mark187, ByShape.template46, [
       (EN.Certificate.SharedKeys.v12491,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove52)]⟩,
     ⟨(blockIndex 6), (blockIndex 188), ByShape.mark6, ByShape.mark188, ByShape.template46, [
       (EN.Certificate.SharedKeys.v12485,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove51)]⟩,
     ⟨(blockIndex 6), (blockIndex 189), ByShape.mark6, ByShape.mark189, ByShape.template46, [
       (EN.Certificate.SharedKeys.v12496,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove51)]⟩,
     ⟨(blockIndex 6), (blockIndex 190), ByShape.mark6, ByShape.mark190, ByShape.template47, [
       (EN.Certificate.SharedKeys.v09672,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove57)]⟩,
     ⟨(blockIndex 6), (blockIndex 191), ByShape.mark6, ByShape.mark191, ByShape.template47, [
       (EN.Certificate.SharedKeys.v09630,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove57)]⟩,
     ⟨(blockIndex 6), (blockIndex 192), ByShape.mark6, ByShape.mark192, ByShape.template47, [
       (EN.Certificate.SharedKeys.v09677,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove57)]⟩,
     ⟨(blockIndex 6), (blockIndex 193), ByShape.mark6, ByShape.mark193, ByShape.template47, [
       (EN.Certificate.SharedKeys.v09637,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove58)]⟩,
     ⟨(blockIndex 6), (blockIndex 194), ByShape.mark6, ByShape.mark194, ByShape.template47, [
       (EN.Certificate.SharedKeys.v09705,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove57)]⟩,
     ⟨(blockIndex 6), (blockIndex 195), ByShape.mark6, ByShape.mark195, ByShape.template47, [
       (EN.Certificate.SharedKeys.v09691,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove57)]⟩,
     ⟨(blockIndex 6), (blockIndex 196), ByShape.mark6, ByShape.mark196, ByShape.template47, [
       (EN.Certificate.SharedKeys.v09684,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove57)]⟩,
     ⟨(blockIndex 6), (blockIndex 197), ByShape.mark6, ByShape.mark197, ByShape.template47, [
       (EN.Certificate.SharedKeys.v09698,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove57)]⟩,
     ⟨(blockIndex 6), (blockIndex 198), ByShape.mark6, ByShape.mark198, ByShape.template48, [
       (EN.Certificate.SharedKeys.v10144,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove59)]⟩,
     ⟨(blockIndex 6), (blockIndex 199), ByShape.mark6, ByShape.mark199, ByShape.template48, [
       (EN.Certificate.SharedKeys.v10076,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove59)]⟩,
     ⟨(blockIndex 6), (blockIndex 200), ByShape.mark6, ByShape.mark200, ByShape.template48, [
       (EN.Certificate.SharedKeys.v10149,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove59)]⟩,
     ⟨(blockIndex 6), (blockIndex 201), ByShape.mark6, ByShape.mark201, ByShape.template48, [
       (EN.Certificate.SharedKeys.v10083,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 6), (blockIndex 202), ByShape.mark6, ByShape.mark202, ByShape.template48, [
       (EN.Certificate.SharedKeys.v10123,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove59)]⟩,
     ⟨(blockIndex 6), (blockIndex 203), ByShape.mark6, ByShape.mark203, ByShape.template48, [
       (EN.Certificate.SharedKeys.v10177,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove59)]⟩,
     ⟨(blockIndex 6), (blockIndex 204), ByShape.mark6, ByShape.mark204, ByShape.template48, [
       (EN.Certificate.SharedKeys.v10163,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove59)]⟩,
     ⟨(blockIndex 6), (blockIndex 205), ByShape.mark6, ByShape.mark205, ByShape.template48, [
       (EN.Certificate.SharedKeys.v10156,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove59)]⟩,
     ⟨(blockIndex 6), (blockIndex 206), ByShape.mark6, ByShape.mark206, ByShape.template48, [
       (EN.Certificate.SharedKeys.v10170,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove59)]⟩,
     ⟨(blockIndex 6), (blockIndex 207), ByShape.mark6, ByShape.mark207, ByShape.template49, [
       (EN.Certificate.SharedKeys.v12880,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove61)]⟩,
     ⟨(blockIndex 6), (blockIndex 208), ByShape.mark6, ByShape.mark208, ByShape.template49, [
       (EN.Certificate.SharedKeys.v12842,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove61)]⟩,
     ⟨(blockIndex 6), (blockIndex 209), ByShape.mark6, ByShape.mark209, ByShape.template49, [
       (EN.Certificate.SharedKeys.v12893,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove61)]⟩,
     ⟨(blockIndex 6), (blockIndex 210), ByShape.mark6, ByShape.mark210, ByShape.template49, [
       (EN.Certificate.SharedKeys.v12886,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove61)]⟩,
     ⟨(blockIndex 6), (blockIndex 211), ByShape.mark6, ByShape.mark211, ByShape.template49, [
       (EN.Certificate.SharedKeys.v12928,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove61)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives0448
end

section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives0480


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 6), (blockIndex 212), ByShape.mark6, ByShape.mark212, ByShape.template49, [
      (EN.Certificate.SharedKeys.v12914,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove61)]⟩,
     ⟨(blockIndex 6), (blockIndex 213), ByShape.mark6, ByShape.mark213, ByShape.template49, [
       (EN.Certificate.SharedKeys.v12907,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove61)]⟩,
     ⟨(blockIndex 6), (blockIndex 214), ByShape.mark6, ByShape.mark214, ByShape.template49, [
       (EN.Certificate.SharedKeys.v12900,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove61)]⟩,
     ⟨(blockIndex 6), (blockIndex 215), ByShape.mark6, ByShape.mark215, ByShape.template49, [
       (EN.Certificate.SharedKeys.v12921,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove61)]⟩,
     ⟨(blockIndex 6), (blockIndex 216), ByShape.mark6, ByShape.mark216, ByShape.template50, [
       (EN.Certificate.SharedKeys.v13239,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove63)]⟩,
     ⟨(blockIndex 6), (blockIndex 217), ByShape.mark6, ByShape.mark217, ByShape.template50, [
       (EN.Certificate.SharedKeys.v13157,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove63)]⟩,
     ⟨(blockIndex 6), (blockIndex 218), ByShape.mark6, ByShape.mark218, ByShape.template50, [
       (EN.Certificate.SharedKeys.v13252,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove63)]⟩,
     ⟨(blockIndex 6), (blockIndex 219), ByShape.mark6, ByShape.mark219, ByShape.template50, [
       (EN.Certificate.SharedKeys.v13245,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove63)]⟩,
     ⟨(blockIndex 6), (blockIndex 220), ByShape.mark6, ByShape.mark220, ByShape.template50, [
       (EN.Certificate.SharedKeys.v13201,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove63)]⟩,
     ⟨(blockIndex 6), (blockIndex 221), ByShape.mark6, ByShape.mark221, ByShape.template50, [
       (EN.Certificate.SharedKeys.v13287,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove63)]⟩,
     ⟨(blockIndex 6), (blockIndex 222), ByShape.mark6, ByShape.mark222, ByShape.template50, [
       (EN.Certificate.SharedKeys.v13273,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove63)]⟩,
     ⟨(blockIndex 6), (blockIndex 223), ByShape.mark6, ByShape.mark223, ByShape.template50, [
       (EN.Certificate.SharedKeys.v13266,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove63)]⟩,
     ⟨(blockIndex 6), (blockIndex 224), ByShape.mark6, ByShape.mark224, ByShape.template50, [
       (EN.Certificate.SharedKeys.v13259,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove63)]⟩,
     ⟨(blockIndex 6), (blockIndex 225), ByShape.mark6, ByShape.mark225, ByShape.template50, [
       (EN.Certificate.SharedKeys.v13280,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove63)]⟩,
     ⟨(blockIndex 6), (blockIndex 262), ByShape.mark6, ByShape.mark262, ByShape.template51, [
       (EN.Certificate.SharedKeys.v12934,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove73)]⟩,
     ⟨(blockIndex 6), (blockIndex 263), ByShape.mark6, ByShape.mark263, ByShape.template51, [
       (EN.Certificate.SharedKeys.v12893,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove73)]⟩,
     ⟨(blockIndex 6), (blockIndex 265), ByShape.mark6, ByShape.mark265, ByShape.template51, [
       (EN.Certificate.SharedKeys.v12848,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove73)]⟩,
     ⟨(blockIndex 6), (blockIndex 266), ByShape.mark6, ByShape.mark266, ByShape.template51, [
       (EN.Certificate.SharedKeys.v12946,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove73)]⟩,
     ⟨(blockIndex 6), (blockIndex 267), ByShape.mark6, ByShape.mark267, ByShape.template51, [
       (EN.Certificate.SharedKeys.v12959,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove73)]⟩,
     ⟨(blockIndex 6), (blockIndex 268), ByShape.mark6, ByShape.mark268, ByShape.template51, [
       (EN.Certificate.SharedKeys.v12953,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove73)]⟩,
     ⟨(blockIndex 6), (blockIndex 270), ByShape.mark6, ByShape.mark270, ByShape.template51, [
       (EN.Certificate.SharedKeys.v12940,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove73)]⟩,
     ⟨(blockIndex 6), (blockIndex 271), ByShape.mark6, ByShape.mark271, ByShape.template52, [
       (EN.Certificate.SharedKeys.v13293,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove74)]⟩,
     ⟨(blockIndex 6), (blockIndex 272), ByShape.mark6, ByShape.mark272, ByShape.template52, [
       (EN.Certificate.SharedKeys.v13252,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove74)]⟩,
     ⟨(blockIndex 6), (blockIndex 274), ByShape.mark6, ByShape.mark274, ByShape.template52, [
       (EN.Certificate.SharedKeys.v13163,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove74)]⟩,
     ⟨(blockIndex 6), (blockIndex 275), ByShape.mark6, ByShape.mark275, ByShape.template52, [
       (EN.Certificate.SharedKeys.v13207,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove74)]⟩,
     ⟨(blockIndex 6), (blockIndex 276), ByShape.mark6, ByShape.mark276, ByShape.template52, [
       (EN.Certificate.SharedKeys.v13305,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove74)]⟩,
     ⟨(blockIndex 6), (blockIndex 277), ByShape.mark6, ByShape.mark277, ByShape.template52, [
       (EN.Certificate.SharedKeys.v13318,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove74)]⟩,
     ⟨(blockIndex 6), (blockIndex 278), ByShape.mark6, ByShape.mark278, ByShape.template52, [
       (EN.Certificate.SharedKeys.v13312,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove74)]⟩,
     ⟨(blockIndex 6), (blockIndex 280), ByShape.mark6, ByShape.mark280, ByShape.template52, [
       (EN.Certificate.SharedKeys.v13299,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove74)]⟩,
     ⟨(blockIndex 6), (blockIndex 281), ByShape.mark6, ByShape.mark281, ByShape.template53, [
       (EN.Certificate.SharedKeys.v14496,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove75)]⟩,
     ⟨(blockIndex 6), (blockIndex 282), ByShape.mark6, ByShape.mark282, ByShape.template53, [
       (EN.Certificate.SharedKeys.v14501,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove75)]⟩,
     ⟨(blockIndex 6), (blockIndex 284), ByShape.mark6, ByShape.mark284, ByShape.template53, [
       (EN.Certificate.SharedKeys.v14506,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove75)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives0480
end
end

section
section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives0512


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 6), (blockIndex 285), ByShape.mark6, ByShape.mark285, ByShape.template53, [
      (EN.Certificate.SharedKeys.v14525,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove75)]⟩,
     ⟨(blockIndex 6), (blockIndex 286), ByShape.mark6, ByShape.mark286, ByShape.template53, [
       (EN.Certificate.SharedKeys.v14511,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove79)]⟩,
     ⟨(blockIndex 6), (blockIndex 287), ByShape.mark6, ByShape.mark287, ByShape.template53, [
       (EN.Certificate.SharedKeys.v14531,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove75)]⟩,
     ⟨(blockIndex 6), (blockIndex 288), ByShape.mark6, ByShape.mark288, ByShape.template53, [
       (EN.Certificate.SharedKeys.v14515,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove80)]⟩,
     ⟨(blockIndex 6), (blockIndex 290), ByShape.mark6, ByShape.mark290, ByShape.template53, [
       (EN.Certificate.SharedKeys.v14519,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove82)]⟩,
     ⟨(blockIndex 6), (blockIndex 291), ByShape.mark6, ByShape.mark291, ByShape.template54, [
       (EN.Certificate.SharedKeys.v14557,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove83)]⟩,
     ⟨(blockIndex 6), (blockIndex 292), ByShape.mark6, ByShape.mark292, ByShape.template54, [
       (EN.Certificate.SharedKeys.v14562,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove83)]⟩,
     ⟨(blockIndex 6), (blockIndex 294), ByShape.mark6, ByShape.mark294, ByShape.template54, [
       (EN.Certificate.SharedKeys.v14567,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove83)]⟩,
     ⟨(blockIndex 6), (blockIndex 295), ByShape.mark6, ByShape.mark295, ByShape.template54, [
       (EN.Certificate.SharedKeys.v14547,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove83)]⟩,
     ⟨(blockIndex 6), (blockIndex 296), ByShape.mark6, ByShape.mark296, ByShape.template54, [
       (EN.Certificate.SharedKeys.v14586,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove83)]⟩,
     ⟨(blockIndex 6), (blockIndex 297), ByShape.mark6, ByShape.mark297, ByShape.template54, [
       (EN.Certificate.SharedKeys.v14572,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove87)]⟩,
     ⟨(blockIndex 6), (blockIndex 298), ByShape.mark6, ByShape.mark298, ByShape.template54, [
       (EN.Certificate.SharedKeys.v14592,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove83)]⟩,
     ⟨(blockIndex 6), (blockIndex 299), ByShape.mark6, ByShape.mark299, ByShape.template54, [
       (EN.Certificate.SharedKeys.v14576,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove88)]⟩,
     ⟨(blockIndex 6), (blockIndex 301), ByShape.mark6, ByShape.mark301, ByShape.template54, [
       (EN.Certificate.SharedKeys.v14580,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove90)]⟩,
     ⟨(blockIndex 7), (blockIndex 7), ByShape.mark7, ByShape.mark7, ByShape.template55, [
       (EN.Certificate.SharedKeys.v16203,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove91),
       (EN.Certificate.SharedKeys.v24455,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove406)]⟩,
     ⟨(blockIndex 7), (blockIndex 9), ByShape.mark7, ByShape.mark9, ByShape.template55, [
       (EN.Certificate.SharedKeys.v16204,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove91),
       (EN.Certificate.SharedKeys.v24456,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove408)]⟩,
     ⟨(blockIndex 7), (blockIndex 13), ByShape.mark7, ByShape.mark13, ByShape.template55, [
       (EN.Certificate.SharedKeys.v16205,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove91),
       (EN.Certificate.SharedKeys.v24457,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove406)]⟩,
     ⟨(blockIndex 7), (blockIndex 14), ByShape.mark7, ByShape.mark14, ByShape.template55, [
       (EN.Certificate.SharedKeys.v16206,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove92),
       (EN.Certificate.SharedKeys.v24456,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove407)]⟩,
     ⟨(blockIndex 7), (blockIndex 15), ByShape.mark7, ByShape.mark15, ByShape.template56, [
       (EN.Certificate.SharedKeys.v04879,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 7), (blockIndex 16), ByShape.mark7, ByShape.mark16, ByShape.template55, [
       (EN.Certificate.SharedKeys.v16207,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove91),
       (EN.Certificate.SharedKeys.v24458,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove406)]⟩,
     ⟨(blockIndex 7), (blockIndex 17), ByShape.mark7, ByShape.mark17, ByShape.template56, [
       (EN.Certificate.SharedKeys.v04885,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 7), (blockIndex 18), ByShape.mark7, ByShape.mark18, ByShape.template55, [
       (EN.Certificate.SharedKeys.v16208,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove91),
       (EN.Certificate.SharedKeys.v24459,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove405)]⟩,
     ⟨(blockIndex 7), (blockIndex 19), ByShape.mark7, ByShape.mark19, ByShape.template57, [
       (EN.Certificate.SharedKeys.v04856,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 7), (blockIndex 20), ByShape.mark7, ByShape.mark20, ByShape.template58, [
       (EN.Certificate.SharedKeys.v16744,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove93),
       (EN.Certificate.SharedKeys.v24562,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove410)]⟩,
     ⟨(blockIndex 7), (blockIndex 21), ByShape.mark7, ByShape.mark21, ByShape.template57, [
       (EN.Certificate.SharedKeys.v04861,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove10)]⟩,
     ⟨(blockIndex 7), (blockIndex 22), ByShape.mark7, ByShape.mark22, ByShape.template58, [
       (EN.Certificate.SharedKeys.v16745,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove93),
       (EN.Certificate.SharedKeys.v24563,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove410)]⟩,
     ⟨(blockIndex 7), (blockIndex 25), ByShape.mark7, ByShape.mark25, ByShape.template57, [
       (EN.Certificate.SharedKeys.v04865,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 7), (blockIndex 26), ByShape.mark7, ByShape.mark26, ByShape.template58, [
       (EN.Certificate.SharedKeys.v16746,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove93),
       (EN.Certificate.SharedKeys.v24565,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove410)]⟩,
     ⟨(blockIndex 7), (blockIndex 27), ByShape.mark7, ByShape.mark27, ByShape.template57, [
       (EN.Certificate.SharedKeys.v04878,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 7), (blockIndex 28), ByShape.mark7, ByShape.mark28, ByShape.template58, [
       (EN.Certificate.SharedKeys.v16748,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove93),
       (EN.Certificate.SharedKeys.v24567,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove410)]⟩,
     ⟨(blockIndex 7), (blockIndex 29), ByShape.mark7, ByShape.mark29, ByShape.template58, [
       (EN.Certificate.SharedKeys.v16749,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove93),
       (EN.Certificate.SharedKeys.v24566,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove410)]⟩,
     ⟨(blockIndex 7), (blockIndex 30), ByShape.mark7, ByShape.mark30, ByShape.template57, [
       (EN.Certificate.SharedKeys.v04884,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove8)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives0512
end

section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives0544


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 7), (blockIndex 31), ByShape.mark7, ByShape.mark31, ByShape.template58, [
      (EN.Certificate.SharedKeys.v16750,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove93),
      (EN.Certificate.SharedKeys.v24569,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove410)]⟩,
     ⟨(blockIndex 7), (blockIndex 32), ByShape.mark7, ByShape.mark32, ByShape.template59, [
       (EN.Certificate.SharedKeys.v16834,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove94),
       (EN.Certificate.SharedKeys.v24599,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove411)]⟩,
     ⟨(blockIndex 7), (blockIndex 33), ByShape.mark7, ByShape.mark33, ByShape.template59, [
       (EN.Certificate.SharedKeys.v16835,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove94),
       (EN.Certificate.SharedKeys.v24601,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove411)]⟩,
     ⟨(blockIndex 7), (blockIndex 35), ByShape.mark7, ByShape.mark35, ByShape.template59, [
       (EN.Certificate.SharedKeys.v16836,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove94),
       (EN.Certificate.SharedKeys.v24603,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove411)]⟩,
     ⟨(blockIndex 7), (blockIndex 36), ByShape.mark7, ByShape.mark36, ByShape.template59, [
       (EN.Certificate.SharedKeys.v16836,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove95),
       (EN.Certificate.SharedKeys.v24600,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove411)]⟩,
     ⟨(blockIndex 7), (blockIndex 37), ByShape.mark7, ByShape.mark37, ByShape.template59, [
       (EN.Certificate.SharedKeys.v16838,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove94),
       (EN.Certificate.SharedKeys.v24605,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove411)]⟩,
     ⟨(blockIndex 7), (blockIndex 38), ByShape.mark7, ByShape.mark38, ByShape.template59, [
       (EN.Certificate.SharedKeys.v16838,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove95),
       (EN.Certificate.SharedKeys.v24604,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove411)]⟩,
     ⟨(blockIndex 7), (blockIndex 39), ByShape.mark7, ByShape.mark39, ByShape.template59, [
       (EN.Certificate.SharedKeys.v16839,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove94),
       (EN.Certificate.SharedKeys.v24607,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove411)]⟩,
     ⟨(blockIndex 7), (blockIndex 40), ByShape.mark7, ByShape.mark40, ByShape.template60, [
       (EN.Certificate.SharedKeys.v04855,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 7), (blockIndex 41), ByShape.mark7, ByShape.mark41, ByShape.template61, [
       (EN.Certificate.SharedKeys.v16751,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove106),
       (EN.Certificate.SharedKeys.v24570,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove419)]⟩,
     ⟨(blockIndex 7), (blockIndex 42), ByShape.mark7, ByShape.mark42, ByShape.template60, [
       (EN.Certificate.SharedKeys.v04861,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 7), (blockIndex 43), ByShape.mark7, ByShape.mark43, ByShape.template61, [
       (EN.Certificate.SharedKeys.v16745,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove106),
       (EN.Certificate.SharedKeys.v24563,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove419)]⟩,
     ⟨(blockIndex 7), (blockIndex 44), ByShape.mark7, ByShape.mark44, ByShape.template60, [
       (EN.Certificate.SharedKeys.v04860,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove11)]⟩,
     ⟨(blockIndex 7), (blockIndex 45), ByShape.mark7, ByShape.mark45, ByShape.template61, [
       (EN.Certificate.SharedKeys.v16753,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove106),
       (EN.Certificate.SharedKeys.v24573,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove419)]⟩,
     ⟨(blockIndex 7), (blockIndex 46), ByShape.mark7, ByShape.mark46, ByShape.template60, [
       (EN.Certificate.SharedKeys.v04866,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 7), (blockIndex 47), ByShape.mark7, ByShape.mark47, ByShape.template61, [
       (EN.Certificate.SharedKeys.v16752,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove106),
       (EN.Certificate.SharedKeys.v24571,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove419)]⟩,
     ⟨(blockIndex 7), (blockIndex 48), ByShape.mark7, ByShape.mark48, ByShape.template60, [
       (EN.Certificate.SharedKeys.v04877,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 7), (blockIndex 49), ByShape.mark7, ByShape.mark49, ByShape.template61, [
       (EN.Certificate.SharedKeys.v16757,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove106),
       (EN.Certificate.SharedKeys.v24577,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove419)]⟩,
     ⟨(blockIndex 7), (blockIndex 50), ByShape.mark7, ByShape.mark50, ByShape.template60, [
       (EN.Certificate.SharedKeys.v04883,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 7), (blockIndex 51), ByShape.mark7, ByShape.mark51, ByShape.template61, [
       (EN.Certificate.SharedKeys.v16755,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove106),
       (EN.Certificate.SharedKeys.v24575,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove419)]⟩,
     ⟨(blockIndex 7), (blockIndex 52), ByShape.mark7, ByShape.mark52, ByShape.template61, [
       (EN.Certificate.SharedKeys.v16756,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove106),
       (EN.Certificate.SharedKeys.v24574,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove419)]⟩,
     ⟨(blockIndex 7), (blockIndex 53), ByShape.mark7, ByShape.mark53, ByShape.template62, [
       (EN.Certificate.SharedKeys.v16840,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove107),
       (EN.Certificate.SharedKeys.v24608,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove420)]⟩,
     ⟨(blockIndex 7), (blockIndex 54), ByShape.mark7, ByShape.mark54, ByShape.template62, [
       (EN.Certificate.SharedKeys.v16835,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove107),
       (EN.Certificate.SharedKeys.v24601,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove420)]⟩,
     ⟨(blockIndex 7), (blockIndex 55), ByShape.mark7, ByShape.mark55, ByShape.template62, [
       (EN.Certificate.SharedKeys.v16842,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove107),
       (EN.Certificate.SharedKeys.v24610,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove421)]⟩,
     ⟨(blockIndex 7), (blockIndex 56), ByShape.mark7, ByShape.mark56, ByShape.template62, [
       (EN.Certificate.SharedKeys.v16841,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove107),
       (EN.Certificate.SharedKeys.v24609,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove420)]⟩,
     ⟨(blockIndex 7), (blockIndex 57), ByShape.mark7, ByShape.mark57, ByShape.template62, [
       (EN.Certificate.SharedKeys.v16842,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove108),
       (EN.Certificate.SharedKeys.v24601,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove421)]⟩,
     ⟨(blockIndex 7), (blockIndex 58), ByShape.mark7, ByShape.mark58, ByShape.template62, [
       (EN.Certificate.SharedKeys.v16845,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove107),
       (EN.Certificate.SharedKeys.v24613,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove420)]⟩,
     ⟨(blockIndex 7), (blockIndex 59), ByShape.mark7, ByShape.mark59, ByShape.template62, [
       (EN.Certificate.SharedKeys.v16844,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove107),
       (EN.Certificate.SharedKeys.v24612,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove420)]⟩,
     ⟨(blockIndex 7), (blockIndex 60), ByShape.mark7, ByShape.mark60, ByShape.template62, [
       (EN.Certificate.SharedKeys.v16844,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove108),
       (EN.Certificate.SharedKeys.v24611,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove420)]⟩,
     ⟨(blockIndex 7), (blockIndex 61), ByShape.mark7, ByShape.mark61, ByShape.template63, [
       (EN.Certificate.SharedKeys.v18252,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove120),
       (EN.Certificate.SharedKeys.v24986,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove427)]⟩,
     ⟨(blockIndex 7), (blockIndex 62), ByShape.mark7, ByShape.mark62, ByShape.template63, [
       (EN.Certificate.SharedKeys.v18253,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove120),
       (EN.Certificate.SharedKeys.v24987,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove427)]⟩,
     ⟨(blockIndex 7), (blockIndex 63), ByShape.mark7, ByShape.mark63, ByShape.template63, [
       (EN.Certificate.SharedKeys.v18254,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove120),
       (EN.Certificate.SharedKeys.v24988,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove427)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives0544
end

section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives0576


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 7), (blockIndex 64), ByShape.mark7, ByShape.mark64, ByShape.template63, [
      (EN.Certificate.SharedKeys.v18255,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove120),
      (EN.Certificate.SharedKeys.v24989,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove427)]⟩,
     ⟨(blockIndex 7), (blockIndex 65), ByShape.mark7, ByShape.mark65, ByShape.template63, [
       (EN.Certificate.SharedKeys.v18258,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove120),
       (EN.Certificate.SharedKeys.v24994,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove427)]⟩,
     ⟨(blockIndex 7), (blockIndex 66), ByShape.mark7, ByShape.mark66, ByShape.template63, [
       (EN.Certificate.SharedKeys.v18257,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove120),
       (EN.Certificate.SharedKeys.v24991,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove427)]⟩,
     ⟨(blockIndex 7), (blockIndex 67), ByShape.mark7, ByShape.mark67, ByShape.template63, [
       (EN.Certificate.SharedKeys.v18260,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove120),
       (EN.Certificate.SharedKeys.v24995,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove427)]⟩,
     ⟨(blockIndex 7), (blockIndex 68), ByShape.mark7, ByShape.mark68, ByShape.template63, [
       (EN.Certificate.SharedKeys.v18259,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove120),
       (EN.Certificate.SharedKeys.v24992,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove427)]⟩,
     ⟨(blockIndex 7), (blockIndex 69), ByShape.mark7, ByShape.mark69, ByShape.template64, [
       (EN.Certificate.SharedKeys.v18343,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove122),
       (EN.Certificate.SharedKeys.v25024,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove429)]⟩,
     ⟨(blockIndex 7), (blockIndex 70), ByShape.mark7, ByShape.mark70, ByShape.template64, [
       (EN.Certificate.SharedKeys.v18344,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove122),
       (EN.Certificate.SharedKeys.v25025,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove429)]⟩,
     ⟨(blockIndex 7), (blockIndex 71), ByShape.mark7, ByShape.mark71, ByShape.template64, [
       (EN.Certificate.SharedKeys.v18346,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove122),
       (EN.Certificate.SharedKeys.v25026,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove429)]⟩,
     ⟨(blockIndex 7), (blockIndex 72), ByShape.mark7, ByShape.mark72, ByShape.template64, [
       (EN.Certificate.SharedKeys.v18347,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove122),
       (EN.Certificate.SharedKeys.v25027,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove429)]⟩,
     ⟨(blockIndex 7), (blockIndex 73), ByShape.mark7, ByShape.mark73, ByShape.template64, [
       (EN.Certificate.SharedKeys.v18345,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove122),
       (EN.Certificate.SharedKeys.v25018,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove429)]⟩,
     ⟨(blockIndex 7), (blockIndex 74), ByShape.mark7, ByShape.mark74, ByShape.template64, [
       (EN.Certificate.SharedKeys.v18350,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove122),
       (EN.Certificate.SharedKeys.v25032,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove429)]⟩,
     ⟨(blockIndex 7), (blockIndex 75), ByShape.mark7, ByShape.mark75, ByShape.template64, [
       (EN.Certificate.SharedKeys.v18349,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove122),
       (EN.Certificate.SharedKeys.v25029,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove429)]⟩,
     ⟨(blockIndex 7), (blockIndex 76), ByShape.mark7, ByShape.mark76, ByShape.template64, [
       (EN.Certificate.SharedKeys.v18352,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove122),
       (EN.Certificate.SharedKeys.v25033,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove429)]⟩,
     ⟨(blockIndex 7), (blockIndex 77), ByShape.mark7, ByShape.mark77, ByShape.template64, [
       (EN.Certificate.SharedKeys.v18351,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove122),
       (EN.Certificate.SharedKeys.v25030,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove429)]⟩,
     ⟨(blockIndex 7), (blockIndex 116), ByShape.mark7, ByShape.mark116, ByShape.template65, [
       (EN.Certificate.SharedKeys.v21708,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove152),
       (EN.Certificate.SharedKeys.v25238,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove459)]⟩,
     ⟨(blockIndex 7), (blockIndex 117), ByShape.mark7, ByShape.mark117, ByShape.template65, [
       (EN.Certificate.SharedKeys.v21709,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove152),
       (EN.Certificate.SharedKeys.v25239,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove459)]⟩,
     ⟨(blockIndex 7), (blockIndex 119), ByShape.mark7, ByShape.mark119, ByShape.template65, [
       (EN.Certificate.SharedKeys.v21710,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove152),
       (EN.Certificate.SharedKeys.v25240,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove459)]⟩,
     ⟨(blockIndex 7), (blockIndex 120), ByShape.mark7, ByShape.mark120, ByShape.template65, [
       (EN.Certificate.SharedKeys.v21712,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove152),
       (EN.Certificate.SharedKeys.v25244,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove459)]⟩,
     ⟨(blockIndex 7), (blockIndex 121), ByShape.mark7, ByShape.mark121, ByShape.template65, [
       (EN.Certificate.SharedKeys.v21713,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove152),
       (EN.Certificate.SharedKeys.v25245,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove459)]⟩,
     ⟨(blockIndex 7), (blockIndex 122), ByShape.mark7, ByShape.mark122, ByShape.template65, [
       (EN.Certificate.SharedKeys.v21714,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove152),
       (EN.Certificate.SharedKeys.v25242,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove459)]⟩,
     ⟨(blockIndex 7), (blockIndex 124), ByShape.mark7, ByShape.mark124, ByShape.template66, [
       (EN.Certificate.SharedKeys.v21733,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove153),
       (EN.Certificate.SharedKeys.v25278,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove460)]⟩,
     ⟨(blockIndex 7), (blockIndex 125), ByShape.mark7, ByShape.mark125, ByShape.template66, [
       (EN.Certificate.SharedKeys.v21734,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove153),
       (EN.Certificate.SharedKeys.v25279,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove460)]⟩,
     ⟨(blockIndex 7), (blockIndex 127), ByShape.mark7, ByShape.mark127, ByShape.template66, [
       (EN.Certificate.SharedKeys.v21735,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove153),
       (EN.Certificate.SharedKeys.v25280,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove460)]⟩,
     ⟨(blockIndex 7), (blockIndex 128), ByShape.mark7, ByShape.mark128, ByShape.template66, [
       (EN.Certificate.SharedKeys.v21734,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove155),
       (EN.Certificate.SharedKeys.v25271,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove460)]⟩,
     ⟨(blockIndex 7), (blockIndex 129), ByShape.mark7, ByShape.mark129, ByShape.template66, [
       (EN.Certificate.SharedKeys.v21737,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove153),
       (EN.Certificate.SharedKeys.v25284,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove460)]⟩,
     ⟨(blockIndex 7), (blockIndex 130), ByShape.mark7, ByShape.mark130, ByShape.template66, [
       (EN.Certificate.SharedKeys.v21738,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove153),
       (EN.Certificate.SharedKeys.v25285,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove460)]⟩,
     ⟨(blockIndex 7), (blockIndex 131), ByShape.mark7, ByShape.mark131, ByShape.template66, [
       (EN.Certificate.SharedKeys.v21738,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove154),
       (EN.Certificate.SharedKeys.v25282,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove460)]⟩,
     ⟨(blockIndex 7), (blockIndex 133), ByShape.mark7, ByShape.mark133, ByShape.template67, [
       (EN.Certificate.SharedKeys.v22357,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove168),
       (EN.Certificate.SharedKeys.v25480,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove465)]⟩,
     ⟨(blockIndex 7), (blockIndex 134), ByShape.mark7, ByShape.mark134, ByShape.template67, [
       (EN.Certificate.SharedKeys.v22358,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove168),
       (EN.Certificate.SharedKeys.v25481,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove465)]⟩,
     ⟨(blockIndex 7), (blockIndex 136), ByShape.mark7, ByShape.mark136, ByShape.template67, [
       (EN.Certificate.SharedKeys.v22359,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove168),
       (EN.Certificate.SharedKeys.v25482,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove465)]⟩,
     ⟨(blockIndex 7), (blockIndex 137), ByShape.mark7, ByShape.mark137, ByShape.template67, [
       (EN.Certificate.SharedKeys.v22362,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove168),
       (EN.Certificate.SharedKeys.v25487,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove465)]⟩,
     ⟨(blockIndex 7), (blockIndex 138), ByShape.mark7, ByShape.mark138, ByShape.template67, [
       (EN.Certificate.SharedKeys.v22361,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove168),
       (EN.Certificate.SharedKeys.v25484,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove465)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives0576
end

section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives0608


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 7), (blockIndex 139), ByShape.mark7, ByShape.mark139, ByShape.template67, [
      (EN.Certificate.SharedKeys.v22364,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove168),
      (EN.Certificate.SharedKeys.v25488,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove465)]⟩,
     ⟨(blockIndex 7), (blockIndex 140), ByShape.mark7, ByShape.mark140, ByShape.template67, [
       (EN.Certificate.SharedKeys.v22363,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove168),
       (EN.Certificate.SharedKeys.v25485,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove465)]⟩,
     ⟨(blockIndex 7), (blockIndex 142), ByShape.mark7, ByShape.mark142, ByShape.template68, [
       (EN.Certificate.SharedKeys.v22435,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove169),
       (EN.Certificate.SharedKeys.v25538,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove466)]⟩,
     ⟨(blockIndex 7), (blockIndex 143), ByShape.mark7, ByShape.mark143, ByShape.template68, [
       (EN.Certificate.SharedKeys.v22437,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove169),
       (EN.Certificate.SharedKeys.v25539,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove466)]⟩,
     ⟨(blockIndex 7), (blockIndex 145), ByShape.mark7, ByShape.mark145, ByShape.template68, [
       (EN.Certificate.SharedKeys.v22438,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove169),
       (EN.Certificate.SharedKeys.v25540,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove466)]⟩,
     ⟨(blockIndex 7), (blockIndex 146), ByShape.mark7, ByShape.mark146, ByShape.template68, [
       (EN.Certificate.SharedKeys.v22436,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove169),
       (EN.Certificate.SharedKeys.v25529,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove466)]⟩,
     ⟨(blockIndex 7), (blockIndex 147), ByShape.mark7, ByShape.mark147, ByShape.template68, [
       (EN.Certificate.SharedKeys.v22441,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove169),
       (EN.Certificate.SharedKeys.v25545,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove466)]⟩,
     ⟨(blockIndex 7), (blockIndex 148), ByShape.mark7, ByShape.mark148, ByShape.template68, [
       (EN.Certificate.SharedKeys.v22440,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove169),
       (EN.Certificate.SharedKeys.v25542,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove466)]⟩,
     ⟨(blockIndex 7), (blockIndex 149), ByShape.mark7, ByShape.mark149, ByShape.template68, [
       (EN.Certificate.SharedKeys.v22443,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove169),
       (EN.Certificate.SharedKeys.v25546,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove466)]⟩,
     ⟨(blockIndex 7), (blockIndex 150), ByShape.mark7, ByShape.mark150, ByShape.template68, [
       (EN.Certificate.SharedKeys.v22442,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove169),
       (EN.Certificate.SharedKeys.v25543,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove466)]⟩,
     ⟨(blockIndex 7), (blockIndex 152), ByShape.mark7, ByShape.mark152, ByShape.template69, [
       (EN.Certificate.SharedKeys.v04854,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 7), (blockIndex 153), ByShape.mark7, ByShape.mark153, ByShape.template70, [
       (EN.Certificate.SharedKeys.v16758,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v24584,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove521)]⟩,
     ⟨(blockIndex 7), (blockIndex 154), ByShape.mark7, ByShape.mark154, ByShape.template69, [
       (EN.Certificate.SharedKeys.v04860,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 7), (blockIndex 155), ByShape.mark7, ByShape.mark155, ByShape.template70, [
       (EN.Certificate.SharedKeys.v16753,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v24573,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove521)]⟩,
     ⟨(blockIndex 7), (blockIndex 158), ByShape.mark7, ByShape.mark158, ByShape.template69, [
       (EN.Certificate.SharedKeys.v04865,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 7), (blockIndex 159), ByShape.mark7, ByShape.mark159, ByShape.template70, [
       (EN.Certificate.SharedKeys.v16746,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v24565,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove521)]⟩,
     ⟨(blockIndex 7), (blockIndex 160), ByShape.mark7, ByShape.mark160, ByShape.template69, [
       (EN.Certificate.SharedKeys.v04876,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 7), (blockIndex 161), ByShape.mark7, ByShape.mark161, ByShape.template70, [
       (EN.Certificate.SharedKeys.v16760,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v24586,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove521)]⟩,
     ⟨(blockIndex 7), (blockIndex 162), ByShape.mark7, ByShape.mark162, ByShape.template69, [
       (EN.Certificate.SharedKeys.v04882,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 7), (blockIndex 163), ByShape.mark7, ByShape.mark163, ByShape.template70, [
       (EN.Certificate.SharedKeys.v16762,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v24588,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove521)]⟩,
     ⟨(blockIndex 7), (blockIndex 164), ByShape.mark7, ByShape.mark164, ByShape.template70, [
       (EN.Certificate.SharedKeys.v16761,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v24585,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove521)]⟩,
     ⟨(blockIndex 7), (blockIndex 165), ByShape.mark7, ByShape.mark165, ByShape.template71, [
       (EN.Certificate.SharedKeys.v16846,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove207),
       (EN.Certificate.SharedKeys.v24614,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove522)]⟩,
     ⟨(blockIndex 7), (blockIndex 166), ByShape.mark7, ByShape.mark166, ByShape.template71, [
       (EN.Certificate.SharedKeys.v16842,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove207),
       (EN.Certificate.SharedKeys.v24610,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove522)]⟩,
     ⟨(blockIndex 7), (blockIndex 168), ByShape.mark7, ByShape.mark168, ByShape.template71, [
       (EN.Certificate.SharedKeys.v16836,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove207),
       (EN.Certificate.SharedKeys.v24603,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove523)]⟩,
     ⟨(blockIndex 7), (blockIndex 169), ByShape.mark7, ByShape.mark169, ByShape.template71, [
       (EN.Certificate.SharedKeys.v16847,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove207),
       (EN.Certificate.SharedKeys.v24602,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove522)]⟩,
     ⟨(blockIndex 7), (blockIndex 170), ByShape.mark7, ByShape.mark170, ByShape.template71, [
       (EN.Certificate.SharedKeys.v16849,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove207),
       (EN.Certificate.SharedKeys.v24618,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove522)]⟩,
     ⟨(blockIndex 7), (blockIndex 171), ByShape.mark7, ByShape.mark171, ByShape.template71, [
       (EN.Certificate.SharedKeys.v16851,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove207),
       (EN.Certificate.SharedKeys.v24619,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove522)]⟩,
     ⟨(blockIndex 7), (blockIndex 172), ByShape.mark7, ByShape.mark172, ByShape.template71, [
       (EN.Certificate.SharedKeys.v16850,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove207),
       (EN.Certificate.SharedKeys.v24616,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove522)]⟩,
     ⟨(blockIndex 7), (blockIndex 173), ByShape.mark7, ByShape.mark173, ByShape.template72, [
       (EN.Certificate.SharedKeys.v21715,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove213),
       (EN.Certificate.SharedKeys.v25246,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove534)]⟩,
     ⟨(blockIndex 7), (blockIndex 174), ByShape.mark7, ByShape.mark174, ByShape.template72, [
       (EN.Certificate.SharedKeys.v21709,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove213),
       (EN.Certificate.SharedKeys.v25239,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove534)]⟩,
     ⟨(blockIndex 7), (blockIndex 176), ByShape.mark7, ByShape.mark176, ByShape.template72, [
       (EN.Certificate.SharedKeys.v21716,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove213),
       (EN.Certificate.SharedKeys.v25247,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove534)]⟩,
     ⟨(blockIndex 7), (blockIndex 177), ByShape.mark7, ByShape.mark177, ByShape.template72, [
       (EN.Certificate.SharedKeys.v21719,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove213),
       (EN.Certificate.SharedKeys.v25253,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove534)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives0608
end

section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives0640


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 7), (blockIndex 178), ByShape.mark7, ByShape.mark178, ByShape.template72, [
      (EN.Certificate.SharedKeys.v21720,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove213),
      (EN.Certificate.SharedKeys.v25249,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove534)]⟩,
     ⟨(blockIndex 7), (blockIndex 179), ByShape.mark7, ByShape.mark179, ByShape.template72, [
       (EN.Certificate.SharedKeys.v21718,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove213),
       (EN.Certificate.SharedKeys.v25252,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove534)]⟩,
     ⟨(blockIndex 7), (blockIndex 180), ByShape.mark7, ByShape.mark180, ByShape.template72, [
       (EN.Certificate.SharedKeys.v21721,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove213),
       (EN.Certificate.SharedKeys.v25250,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove534)]⟩,
     ⟨(blockIndex 7), (blockIndex 181), ByShape.mark7, ByShape.mark181, ByShape.template73, [
       (EN.Certificate.SharedKeys.v21739,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove214),
       (EN.Certificate.SharedKeys.v25286,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove535)]⟩,
     ⟨(blockIndex 7), (blockIndex 182), ByShape.mark7, ByShape.mark182, ByShape.template73, [
       (EN.Certificate.SharedKeys.v21734,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove214),
       (EN.Certificate.SharedKeys.v25279,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove535)]⟩,
     ⟨(blockIndex 7), (blockIndex 184), ByShape.mark7, ByShape.mark184, ByShape.template73, [
       (EN.Certificate.SharedKeys.v21740,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove214),
       (EN.Certificate.SharedKeys.v25287,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove535)]⟩,
     ⟨(blockIndex 7), (blockIndex 185), ByShape.mark7, ByShape.mark185, ByShape.template73, [
       (EN.Certificate.SharedKeys.v21740,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove215),
       (EN.Certificate.SharedKeys.v25272,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove535)]⟩,
     ⟨(blockIndex 7), (blockIndex 186), ByShape.mark7, ByShape.mark186, ByShape.template73, [
       (EN.Certificate.SharedKeys.v21743,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove214),
       (EN.Certificate.SharedKeys.v25293,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove535)]⟩,
     ⟨(blockIndex 7), (blockIndex 187), ByShape.mark7, ByShape.mark187, ByShape.template73, [
       (EN.Certificate.SharedKeys.v21743,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove215),
       (EN.Certificate.SharedKeys.v25289,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove535)]⟩,
     ⟨(blockIndex 7), (blockIndex 188), ByShape.mark7, ByShape.mark188, ByShape.template73, [
       (EN.Certificate.SharedKeys.v21742,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove214),
       (EN.Certificate.SharedKeys.v25292,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove535)]⟩,
     ⟨(blockIndex 7), (blockIndex 189), ByShape.mark7, ByShape.mark189, ByShape.template73, [
       (EN.Certificate.SharedKeys.v21744,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove214),
       (EN.Certificate.SharedKeys.v25290,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove535)]⟩,
     ⟨(blockIndex 7), (blockIndex 190), ByShape.mark7, ByShape.mark190, ByShape.template74, [
       (EN.Certificate.SharedKeys.v18261,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove229),
       (EN.Certificate.SharedKeys.v24996,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove551)]⟩,
     ⟨(blockIndex 7), (blockIndex 191), ByShape.mark7, ByShape.mark191, ByShape.template74, [
       (EN.Certificate.SharedKeys.v18254,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove229),
       (EN.Certificate.SharedKeys.v24988,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove551)]⟩,
     ⟨(blockIndex 7), (blockIndex 192), ByShape.mark7, ByShape.mark192, ByShape.template74, [
       (EN.Certificate.SharedKeys.v18262,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove229),
       (EN.Certificate.SharedKeys.v24997,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove551)]⟩,
     ⟨(blockIndex 7), (blockIndex 193), ByShape.mark7, ByShape.mark193, ByShape.template74, [
       (EN.Certificate.SharedKeys.v18255,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove230),
       (EN.Certificate.SharedKeys.v24989,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove552)]⟩,
     ⟨(blockIndex 7), (blockIndex 194), ByShape.mark7, ByShape.mark194, ByShape.template74, [
       (EN.Certificate.SharedKeys.v18267,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove229),
       (EN.Certificate.SharedKeys.v25003,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove551)]⟩,
     ⟨(blockIndex 7), (blockIndex 195), ByShape.mark7, ByShape.mark195, ByShape.template74, [
       (EN.Certificate.SharedKeys.v18265,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove229),
       (EN.Certificate.SharedKeys.v25002,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove551)]⟩,
     ⟨(blockIndex 7), (blockIndex 196), ByShape.mark7, ByShape.mark196, ByShape.template74, [
       (EN.Certificate.SharedKeys.v18264,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove229),
       (EN.Certificate.SharedKeys.v24999,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove551)]⟩,
     ⟨(blockIndex 7), (blockIndex 197), ByShape.mark7, ByShape.mark197, ByShape.template74, [
       (EN.Certificate.SharedKeys.v18266,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove229),
       (EN.Certificate.SharedKeys.v25000,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove551)]⟩,
     ⟨(blockIndex 7), (blockIndex 198), ByShape.mark7, ByShape.mark198, ByShape.template75, [
       (EN.Certificate.SharedKeys.v18358,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove231),
       (EN.Certificate.SharedKeys.v25034,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove553)]⟩,
     ⟨(blockIndex 7), (blockIndex 199), ByShape.mark7, ByShape.mark199, ByShape.template75, [
       (EN.Certificate.SharedKeys.v18346,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove231),
       (EN.Certificate.SharedKeys.v25026,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove553)]⟩,
     ⟨(blockIndex 7), (blockIndex 200), ByShape.mark7, ByShape.mark200, ByShape.template75, [
       (EN.Certificate.SharedKeys.v18359,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove231),
       (EN.Certificate.SharedKeys.v25035,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove553)]⟩,
     ⟨(blockIndex 7), (blockIndex 201), ByShape.mark7, ByShape.mark201, ByShape.template75, [
       (EN.Certificate.SharedKeys.v18347,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove232),
       (EN.Certificate.SharedKeys.v25027,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove554)]⟩,
     ⟨(blockIndex 7), (blockIndex 202), ByShape.mark7, ByShape.mark202, ByShape.template75, [
       (EN.Certificate.SharedKeys.v18354,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove231),
       (EN.Certificate.SharedKeys.v25019,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove553)]⟩,
     ⟨(blockIndex 7), (blockIndex 203), ByShape.mark7, ByShape.mark203, ByShape.template75, [
       (EN.Certificate.SharedKeys.v18364,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove231),
       (EN.Certificate.SharedKeys.v25041,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove553)]⟩,
     ⟨(blockIndex 7), (blockIndex 204), ByShape.mark7, ByShape.mark204, ByShape.template75, [
       (EN.Certificate.SharedKeys.v18362,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove231),
       (EN.Certificate.SharedKeys.v25040,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove553)]⟩,
     ⟨(blockIndex 7), (blockIndex 205), ByShape.mark7, ByShape.mark205, ByShape.template75, [
       (EN.Certificate.SharedKeys.v18361,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove231),
       (EN.Certificate.SharedKeys.v25037,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove553)]⟩,
     ⟨(blockIndex 7), (blockIndex 206), ByShape.mark7, ByShape.mark206, ByShape.template75, [
       (EN.Certificate.SharedKeys.v18363,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove231),
       (EN.Certificate.SharedKeys.v25038,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove553)]⟩,
     ⟨(blockIndex 7), (blockIndex 207), ByShape.mark7, ByShape.mark207, ByShape.template76, [
       (EN.Certificate.SharedKeys.v22365,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove238),
       (EN.Certificate.SharedKeys.v25489,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove561)]⟩,
     ⟨(blockIndex 7), (blockIndex 208), ByShape.mark7, ByShape.mark208, ByShape.template76, [
       (EN.Certificate.SharedKeys.v22358,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove238),
       (EN.Certificate.SharedKeys.v25481,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove561)]⟩,
     ⟨(blockIndex 7), (blockIndex 209), ByShape.mark7, ByShape.mark209, ByShape.template76, [
       (EN.Certificate.SharedKeys.v22367,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove238),
       (EN.Certificate.SharedKeys.v25491,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove561)]⟩,
     ⟨(blockIndex 7), (blockIndex 210), ByShape.mark7, ByShape.mark210, ByShape.template76, [
       (EN.Certificate.SharedKeys.v22366,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove238),
       (EN.Certificate.SharedKeys.v25490,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove561)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives0640
end

section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives0672


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 7), (blockIndex 211), ByShape.mark7, ByShape.mark211, ByShape.template76, [
      (EN.Certificate.SharedKeys.v22373,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove238),
      (EN.Certificate.SharedKeys.v25498,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove561)]⟩,
     ⟨(blockIndex 7), (blockIndex 212), ByShape.mark7, ByShape.mark212, ByShape.template76, [
       (EN.Certificate.SharedKeys.v22371,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove238),
       (EN.Certificate.SharedKeys.v25494,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove561)]⟩,
     ⟨(blockIndex 7), (blockIndex 213), ByShape.mark7, ByShape.mark213, ByShape.template76, [
       (EN.Certificate.SharedKeys.v22370,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove238),
       (EN.Certificate.SharedKeys.v25497,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove561)]⟩,
     ⟨(blockIndex 7), (blockIndex 214), ByShape.mark7, ByShape.mark214, ByShape.template76, [
       (EN.Certificate.SharedKeys.v22369,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove238),
       (EN.Certificate.SharedKeys.v25493,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove561)]⟩,
     ⟨(blockIndex 7), (blockIndex 215), ByShape.mark7, ByShape.mark215, ByShape.template76, [
       (EN.Certificate.SharedKeys.v22372,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove238),
       (EN.Certificate.SharedKeys.v25495,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove561)]⟩,
     ⟨(blockIndex 7), (blockIndex 216), ByShape.mark7, ByShape.mark216, ByShape.template77, [
       (EN.Certificate.SharedKeys.v22452,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove239),
       (EN.Certificate.SharedKeys.v25547,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove562)]⟩,
     ⟨(blockIndex 7), (blockIndex 217), ByShape.mark7, ByShape.mark217, ByShape.template77, [
       (EN.Certificate.SharedKeys.v22437,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove239),
       (EN.Certificate.SharedKeys.v25539,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove562)]⟩,
     ⟨(blockIndex 7), (blockIndex 218), ByShape.mark7, ByShape.mark218, ByShape.template77, [
       (EN.Certificate.SharedKeys.v22454,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove239),
       (EN.Certificate.SharedKeys.v25549,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove562)]⟩,
     ⟨(blockIndex 7), (blockIndex 219), ByShape.mark7, ByShape.mark219, ByShape.template77, [
       (EN.Certificate.SharedKeys.v22453,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove239),
       (EN.Certificate.SharedKeys.v25548,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove562)]⟩,
     ⟨(blockIndex 7), (blockIndex 220), ByShape.mark7, ByShape.mark220, ByShape.template77, [
       (EN.Certificate.SharedKeys.v22445,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove239),
       (EN.Certificate.SharedKeys.v25530,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove562)]⟩,
     ⟨(blockIndex 7), (blockIndex 221), ByShape.mark7, ByShape.mark221, ByShape.template77, [
       (EN.Certificate.SharedKeys.v22460,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove239),
       (EN.Certificate.SharedKeys.v25556,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove562)]⟩,
     ⟨(blockIndex 7), (blockIndex 222), ByShape.mark7, ByShape.mark222, ByShape.template77, [
       (EN.Certificate.SharedKeys.v22458,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove239),
       (EN.Certificate.SharedKeys.v25552,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove562)]⟩,
     ⟨(blockIndex 7), (blockIndex 223), ByShape.mark7, ByShape.mark223, ByShape.template77, [
       (EN.Certificate.SharedKeys.v22457,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove239),
       (EN.Certificate.SharedKeys.v25555,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove562)]⟩,
     ⟨(blockIndex 7), (blockIndex 224), ByShape.mark7, ByShape.mark224, ByShape.template77, [
       (EN.Certificate.SharedKeys.v22456,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove239),
       (EN.Certificate.SharedKeys.v25551,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove562)]⟩,
     ⟨(blockIndex 7), (blockIndex 225), ByShape.mark7, ByShape.mark225, ByShape.template77, [
       (EN.Certificate.SharedKeys.v22459,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove239),
       (EN.Certificate.SharedKeys.v25553,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove562)]⟩,
     ⟨(blockIndex 7), (blockIndex 262), ByShape.mark7, ByShape.mark262, ByShape.template78, [
       (EN.Certificate.SharedKeys.v22374,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove311),
       (EN.Certificate.SharedKeys.v25499,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove621)]⟩,
     ⟨(blockIndex 7), (blockIndex 263), ByShape.mark7, ByShape.mark263, ByShape.template78, [
       (EN.Certificate.SharedKeys.v22367,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove311),
       (EN.Certificate.SharedKeys.v25491,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove621)]⟩,
     ⟨(blockIndex 7), (blockIndex 265), ByShape.mark7, ByShape.mark265, ByShape.template78, [
       (EN.Certificate.SharedKeys.v22359,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove311),
       (EN.Certificate.SharedKeys.v25482,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove621)]⟩,
     ⟨(blockIndex 7), (blockIndex 266), ByShape.mark7, ByShape.mark266, ByShape.template78, [
       (EN.Certificate.SharedKeys.v22377,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove311),
       (EN.Certificate.SharedKeys.v25504,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove621)]⟩,
     ⟨(blockIndex 7), (blockIndex 267), ByShape.mark7, ByShape.mark267, ByShape.template78, [
       (EN.Certificate.SharedKeys.v22379,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove311),
       (EN.Certificate.SharedKeys.v25505,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove621)]⟩,
     ⟨(blockIndex 7), (blockIndex 268), ByShape.mark7, ByShape.mark268, ByShape.template78, [
       (EN.Certificate.SharedKeys.v22378,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove311),
       (EN.Certificate.SharedKeys.v25502,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove621)]⟩,
     ⟨(blockIndex 7), (blockIndex 270), ByShape.mark7, ByShape.mark270, ByShape.template78, [
       (EN.Certificate.SharedKeys.v22376,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove311),
       (EN.Certificate.SharedKeys.v25501,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove621)]⟩,
     ⟨(blockIndex 7), (blockIndex 271), ByShape.mark7, ByShape.mark271, ByShape.template79, [
       (EN.Certificate.SharedKeys.v22461,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove312),
       (EN.Certificate.SharedKeys.v25557,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove622)]⟩,
     ⟨(blockIndex 7), (blockIndex 272), ByShape.mark7, ByShape.mark272, ByShape.template79, [
       (EN.Certificate.SharedKeys.v22454,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove312),
       (EN.Certificate.SharedKeys.v25549,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove622)]⟩,
     ⟨(blockIndex 7), (blockIndex 274), ByShape.mark7, ByShape.mark274, ByShape.template79, [
       (EN.Certificate.SharedKeys.v22438,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove312),
       (EN.Certificate.SharedKeys.v25540,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove622)]⟩,
     ⟨(blockIndex 7), (blockIndex 275), ByShape.mark7, ByShape.mark275, ByShape.template79, [
       (EN.Certificate.SharedKeys.v22446,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove312),
       (EN.Certificate.SharedKeys.v25531,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove622)]⟩,
     ⟨(blockIndex 7), (blockIndex 276), ByShape.mark7, ByShape.mark276, ByShape.template79, [
       (EN.Certificate.SharedKeys.v22464,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove312),
       (EN.Certificate.SharedKeys.v25562,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove622)]⟩,
     ⟨(blockIndex 7), (blockIndex 277), ByShape.mark7, ByShape.mark277, ByShape.template79, [
       (EN.Certificate.SharedKeys.v22466,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove312),
       (EN.Certificate.SharedKeys.v25563,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove622)]⟩,
     ⟨(blockIndex 7), (blockIndex 278), ByShape.mark7, ByShape.mark278, ByShape.template79, [
       (EN.Certificate.SharedKeys.v22465,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove312),
       (EN.Certificate.SharedKeys.v25560,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove622)]⟩,
     ⟨(blockIndex 7), (blockIndex 280), ByShape.mark7, ByShape.mark280, ByShape.template79, [
       (EN.Certificate.SharedKeys.v22463,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove312),
       (EN.Certificate.SharedKeys.v25559,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove622)]⟩,
     ⟨(blockIndex 7), (blockIndex 281), ByShape.mark7, ByShape.mark281, ByShape.template80, [
       (EN.Certificate.SharedKeys.v24412,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove317),
       (EN.Certificate.SharedKeys.v25586,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove631)]⟩,
     ⟨(blockIndex 7), (blockIndex 282), ByShape.mark7, ByShape.mark282, ByShape.template80, [
       (EN.Certificate.SharedKeys.v24413,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove317),
       (EN.Certificate.SharedKeys.v25587,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove631)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives0672
end

section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives0704


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 7), (blockIndex 284), ByShape.mark7, ByShape.mark284, ByShape.template80, [
      (EN.Certificate.SharedKeys.v24414,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove317),
      (EN.Certificate.SharedKeys.v25588,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove631)]⟩,
     ⟨(blockIndex 7), (blockIndex 285), ByShape.mark7, ByShape.mark285, ByShape.template80, [
       (EN.Certificate.SharedKeys.v24419,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove317),
       (EN.Certificate.SharedKeys.v25594,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove631)]⟩,
     ⟨(blockIndex 7), (blockIndex 286), ByShape.mark7, ByShape.mark286, ByShape.template80, [
       (EN.Certificate.SharedKeys.v24416,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove317),
       (EN.Certificate.SharedKeys.v25590,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove631)]⟩,
     ⟨(blockIndex 7), (blockIndex 287), ByShape.mark7, ByShape.mark287, ByShape.template80, [
       (EN.Certificate.SharedKeys.v24420,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove317),
       (EN.Certificate.SharedKeys.v25595,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove631)]⟩,
     ⟨(blockIndex 7), (blockIndex 288), ByShape.mark7, ByShape.mark288, ByShape.template80, [
       (EN.Certificate.SharedKeys.v24417,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove317),
       (EN.Certificate.SharedKeys.v25591,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove631)]⟩,
     ⟨(blockIndex 7), (blockIndex 290), ByShape.mark7, ByShape.mark290, ByShape.template80, [
       (EN.Certificate.SharedKeys.v24418,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove317),
       (EN.Certificate.SharedKeys.v25592,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove631)]⟩,
     ⟨(blockIndex 7), (blockIndex 291), ByShape.mark7, ByShape.mark291, ByShape.template81, [
       (EN.Certificate.SharedKeys.v24436,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove319),
       (EN.Certificate.SharedKeys.v25605,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove635)]⟩,
     ⟨(blockIndex 7), (blockIndex 292), ByShape.mark7, ByShape.mark292, ByShape.template81, [
       (EN.Certificate.SharedKeys.v24437,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove319),
       (EN.Certificate.SharedKeys.v25606,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove635)]⟩,
     ⟨(blockIndex 7), (blockIndex 294), ByShape.mark7, ByShape.mark294, ByShape.template81, [
       (EN.Certificate.SharedKeys.v24438,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove319),
       (EN.Certificate.SharedKeys.v25607,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove635)]⟩,
     ⟨(blockIndex 7), (blockIndex 295), ByShape.mark7, ByShape.mark295, ByShape.template81, [
       (EN.Certificate.SharedKeys.v24432,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove319),
       (EN.Certificate.SharedKeys.v25602,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove635)]⟩,
     ⟨(blockIndex 7), (blockIndex 296), ByShape.mark7, ByShape.mark296, ByShape.template81, [
       (EN.Certificate.SharedKeys.v24443,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove319),
       (EN.Certificate.SharedKeys.v25613,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove635)]⟩,
     ⟨(blockIndex 7), (blockIndex 297), ByShape.mark7, ByShape.mark297, ByShape.template81, [
       (EN.Certificate.SharedKeys.v24440,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove319),
       (EN.Certificate.SharedKeys.v25609,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove635)]⟩,
     ⟨(blockIndex 7), (blockIndex 298), ByShape.mark7, ByShape.mark298, ByShape.template81, [
       (EN.Certificate.SharedKeys.v24444,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove319),
       (EN.Certificate.SharedKeys.v25614,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove635)]⟩,
     ⟨(blockIndex 7), (blockIndex 299), ByShape.mark7, ByShape.mark299, ByShape.template81, [
       (EN.Certificate.SharedKeys.v24441,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove319),
       (EN.Certificate.SharedKeys.v25610,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove635)]⟩,
     ⟨(blockIndex 7), (blockIndex 301), ByShape.mark7, ByShape.mark301, ByShape.template81, [
       (EN.Certificate.SharedKeys.v24442,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove319),
       (EN.Certificate.SharedKeys.v25611,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove635)]⟩,
     ⟨(blockIndex 14), (blockIndex 14), ByShape.mark14, ByShape.mark14, ByShape.template55, [
       (EN.Certificate.SharedKeys.v16210,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove91),
       (EN.Certificate.SharedKeys.v24457,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove409)]⟩,
     ⟨(blockIndex 14), (blockIndex 15), ByShape.mark14, ByShape.mark15, ByShape.template56, [
       (EN.Certificate.SharedKeys.v04894,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 14), (blockIndex 16), ByShape.mark14, ByShape.mark16, ByShape.template55, [
       (EN.Certificate.SharedKeys.v16211,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove91),
       (EN.Certificate.SharedKeys.v24459,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove409)]⟩,
     ⟨(blockIndex 14), (blockIndex 19), ByShape.mark14, ByShape.mark19, ByShape.template57, [
       (EN.Certificate.SharedKeys.v04872,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 14), (blockIndex 20), ByShape.mark14, ByShape.mark20, ByShape.template58, [
       (EN.Certificate.SharedKeys.v16747,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove93),
       (EN.Certificate.SharedKeys.v24564,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove410)]⟩,
     ⟨(blockIndex 14), (blockIndex 21), ByShape.mark14, ByShape.mark21, ByShape.template57, [
       (EN.Certificate.SharedKeys.v04871,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove12)]⟩,
     ⟨(blockIndex 14), (blockIndex 22), ByShape.mark14, ByShape.mark22, ByShape.template58, [
       (EN.Certificate.SharedKeys.v16754,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove93),
       (EN.Certificate.SharedKeys.v24572,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove410)]⟩,
     ⟨(blockIndex 14), (blockIndex 25), ByShape.mark14, ByShape.mark25, ByShape.template57, [
       (EN.Certificate.SharedKeys.v04870,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 14), (blockIndex 26), ByShape.mark14, ByShape.mark26, ByShape.template58, [
       (EN.Certificate.SharedKeys.v16759,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove93),
       (EN.Certificate.SharedKeys.v24579,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove410)]⟩,
     ⟨(blockIndex 14), (blockIndex 27), ByShape.mark14, ByShape.mark27, ByShape.template57, [
       (EN.Certificate.SharedKeys.v04892,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 14), (blockIndex 28), ByShape.mark14, ByShape.mark28, ByShape.template58, [
       (EN.Certificate.SharedKeys.v16764,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove93),
       (EN.Certificate.SharedKeys.v24581,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove410)]⟩,
     ⟨(blockIndex 14), (blockIndex 29), ByShape.mark14, ByShape.mark29, ByShape.template58, [
       (EN.Certificate.SharedKeys.v16765,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove93),
       (EN.Certificate.SharedKeys.v24580,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove410)]⟩,
     ⟨(blockIndex 14), (blockIndex 30), ByShape.mark14, ByShape.mark30, ByShape.template57, [
       (EN.Certificate.SharedKeys.v04893,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove12)]⟩,
     ⟨(blockIndex 14), (blockIndex 31), ByShape.mark14, ByShape.mark31, ByShape.template58, [
       (EN.Certificate.SharedKeys.v16766,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove93),
       (EN.Certificate.SharedKeys.v24583,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove410)]⟩,
     ⟨(blockIndex 14), (blockIndex 32), ByShape.mark14, ByShape.mark32, ByShape.template59, [
       (EN.Certificate.SharedKeys.v16837,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove94),
       (EN.Certificate.SharedKeys.v24602,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove411)]⟩,
     ⟨(blockIndex 14), (blockIndex 33), ByShape.mark14, ByShape.mark33, ByShape.template59, [
       (EN.Certificate.SharedKeys.v16843,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove94),
       (EN.Certificate.SharedKeys.v24610,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove411)]⟩,
     ⟨(blockIndex 14), (blockIndex 35), ByShape.mark14, ByShape.mark35, ByShape.template59, [
       (EN.Certificate.SharedKeys.v16848,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove94),
       (EN.Certificate.SharedKeys.v24615,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove411)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives0704
end

section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives0736


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 14), (blockIndex 36), ByShape.mark14, ByShape.mark36, ByShape.template59, [
      (EN.Certificate.SharedKeys.v16848,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove95),
      (EN.Certificate.SharedKeys.v24603,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove412)]⟩,
     ⟨(blockIndex 14), (blockIndex 37), ByShape.mark14, ByShape.mark37, ByShape.template59, [
       (EN.Certificate.SharedKeys.v16853,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove94),
       (EN.Certificate.SharedKeys.v24617,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove411)]⟩,
     ⟨(blockIndex 14), (blockIndex 38), ByShape.mark14, ByShape.mark38, ByShape.template59, [
       (EN.Certificate.SharedKeys.v16853,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove95),
       (EN.Certificate.SharedKeys.v24616,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove411)]⟩,
     ⟨(blockIndex 14), (blockIndex 39), ByShape.mark14, ByShape.mark39, ByShape.template59, [
       (EN.Certificate.SharedKeys.v16854,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove94),
       (EN.Certificate.SharedKeys.v24619,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove411)]⟩,
     ⟨(blockIndex 14), (blockIndex 61), ByShape.mark14, ByShape.mark61, ByShape.template63, [
       (EN.Certificate.SharedKeys.v18256,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove120),
       (EN.Certificate.SharedKeys.v24990,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove427)]⟩,
     ⟨(blockIndex 14), (blockIndex 63), ByShape.mark14, ByShape.mark63, ByShape.template63, [
       (EN.Certificate.SharedKeys.v18263,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove120),
       (EN.Certificate.SharedKeys.v24998,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove427)]⟩,
     ⟨(blockIndex 14), (blockIndex 65), ByShape.mark14, ByShape.mark65, ByShape.template63, [
       (EN.Certificate.SharedKeys.v18270,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove120),
       (EN.Certificate.SharedKeys.v25007,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove427)]⟩,
     ⟨(blockIndex 14), (blockIndex 66), ByShape.mark14, ByShape.mark66, ByShape.template63, [
       (EN.Certificate.SharedKeys.v18269,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove120),
       (EN.Certificate.SharedKeys.v25005,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove427)]⟩,
     ⟨(blockIndex 14), (blockIndex 69), ByShape.mark14, ByShape.mark69, ByShape.template64, [
       (EN.Certificate.SharedKeys.v18348,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove122),
       (EN.Certificate.SharedKeys.v25028,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove429)]⟩,
     ⟨(blockIndex 14), (blockIndex 71), ByShape.mark14, ByShape.mark71, ByShape.template64, [
       (EN.Certificate.SharedKeys.v18360,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove122),
       (EN.Certificate.SharedKeys.v25036,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove429)]⟩,
     ⟨(blockIndex 14), (blockIndex 73), ByShape.mark14, ByShape.mark73, ByShape.template64, [
       (EN.Certificate.SharedKeys.v18355,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove122),
       (EN.Certificate.SharedKeys.v25020,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove429)]⟩,
     ⟨(blockIndex 14), (blockIndex 74), ByShape.mark14, ByShape.mark74, ByShape.template64, [
       (EN.Certificate.SharedKeys.v18367,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove122),
       (EN.Certificate.SharedKeys.v25045,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove429)]⟩,
     ⟨(blockIndex 14), (blockIndex 75), ByShape.mark14, ByShape.mark75, ByShape.template64, [
       (EN.Certificate.SharedKeys.v18366,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove122),
       (EN.Certificate.SharedKeys.v25043,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove429)]⟩,
     ⟨(blockIndex 14), (blockIndex 116), ByShape.mark14, ByShape.mark116, ByShape.template65, [
       (EN.Certificate.SharedKeys.v21711,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove152),
       (EN.Certificate.SharedKeys.v25241,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove459)]⟩,
     ⟨(blockIndex 14), (blockIndex 117), ByShape.mark14, ByShape.mark117, ByShape.template65, [
       (EN.Certificate.SharedKeys.v21717,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove152),
       (EN.Certificate.SharedKeys.v25248,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove459)]⟩,
     ⟨(blockIndex 14), (blockIndex 120), ByShape.mark14, ByShape.mark120, ByShape.template65, [
       (EN.Certificate.SharedKeys.v21723,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove152),
       (EN.Certificate.SharedKeys.v25257,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove459)]⟩,
     ⟨(blockIndex 14), (blockIndex 121), ByShape.mark14, ByShape.mark121, ByShape.template65, [
       (EN.Certificate.SharedKeys.v21724,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove152),
       (EN.Certificate.SharedKeys.v25258,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove459)]⟩,
     ⟨(blockIndex 14), (blockIndex 122), ByShape.mark14, ByShape.mark122, ByShape.template65, [
       (EN.Certificate.SharedKeys.v21725,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove152),
       (EN.Certificate.SharedKeys.v25255,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove459)]⟩,
     ⟨(blockIndex 14), (blockIndex 124), ByShape.mark14, ByShape.mark124, ByShape.template66, [
       (EN.Certificate.SharedKeys.v21736,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove153),
       (EN.Certificate.SharedKeys.v25281,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove460)]⟩,
     ⟨(blockIndex 14), (blockIndex 125), ByShape.mark14, ByShape.mark125, ByShape.template66, [
       (EN.Certificate.SharedKeys.v21741,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove153),
       (EN.Certificate.SharedKeys.v25288,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove460)]⟩,
     ⟨(blockIndex 14), (blockIndex 128), ByShape.mark14, ByShape.mark128, ByShape.template66, [
       (EN.Certificate.SharedKeys.v21741,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove155),
       (EN.Certificate.SharedKeys.v25273,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove460)]⟩,
     ⟨(blockIndex 14), (blockIndex 129), ByShape.mark14, ByShape.mark129, ByShape.template66, [
       (EN.Certificate.SharedKeys.v21746,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove153),
       (EN.Certificate.SharedKeys.v25297,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove460)]⟩,
     ⟨(blockIndex 14), (blockIndex 130), ByShape.mark14, ByShape.mark130, ByShape.template66, [
       (EN.Certificate.SharedKeys.v21747,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove153),
       (EN.Certificate.SharedKeys.v25298,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove460)]⟩,
     ⟨(blockIndex 14), (blockIndex 131), ByShape.mark14, ByShape.mark131, ByShape.template66, [
       (EN.Certificate.SharedKeys.v21747,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove154),
       (EN.Certificate.SharedKeys.v25295,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove460)]⟩,
     ⟨(blockIndex 14), (blockIndex 133), ByShape.mark14, ByShape.mark133, ByShape.template67, [
       (EN.Certificate.SharedKeys.v22360,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove168),
       (EN.Certificate.SharedKeys.v25483,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove465)]⟩,
     ⟨(blockIndex 14), (blockIndex 134), ByShape.mark14, ByShape.mark134, ByShape.template67, [
       (EN.Certificate.SharedKeys.v22368,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove168),
       (EN.Certificate.SharedKeys.v25492,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove465)]⟩,
     ⟨(blockIndex 14), (blockIndex 136), ByShape.mark14, ByShape.mark136, ByShape.template67, [
       (EN.Certificate.SharedKeys.v22375,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove168),
       (EN.Certificate.SharedKeys.v25500,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove465)]⟩,
     ⟨(blockIndex 14), (blockIndex 137), ByShape.mark14, ByShape.mark137, ByShape.template67, [
       (EN.Certificate.SharedKeys.v22382,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove168),
       (EN.Certificate.SharedKeys.v25510,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove465)]⟩,
     ⟨(blockIndex 14), (blockIndex 138), ByShape.mark14, ByShape.mark138, ByShape.template67, [
       (EN.Certificate.SharedKeys.v22381,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove168),
       (EN.Certificate.SharedKeys.v25507,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove465)]⟩,
     ⟨(blockIndex 14), (blockIndex 139), ByShape.mark14, ByShape.mark139, ByShape.template67, [
       (EN.Certificate.SharedKeys.v22384,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove168),
       (EN.Certificate.SharedKeys.v25511,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove465)]⟩,
     ⟨(blockIndex 14), (blockIndex 140), ByShape.mark14, ByShape.mark140, ByShape.template67, [
       (EN.Certificate.SharedKeys.v22383,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove168),
       (EN.Certificate.SharedKeys.v25508,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove465)]⟩,
     ⟨(blockIndex 14), (blockIndex 142), ByShape.mark14, ByShape.mark142, ByShape.template68, [
       (EN.Certificate.SharedKeys.v22439,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove169),
       (EN.Certificate.SharedKeys.v25541,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove466)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives0736
end
end
end

/- ENReplay.Batches.ProofsBlock342.B0003 -/
section
section
section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives0768


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 14), (blockIndex 143), ByShape.mark14, ByShape.mark143, ByShape.template68, [
      (EN.Certificate.SharedKeys.v22455,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove169),
      (EN.Certificate.SharedKeys.v25550,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove466)]⟩,
     ⟨(blockIndex 14), (blockIndex 145), ByShape.mark14, ByShape.mark145, ByShape.template68, [
       (EN.Certificate.SharedKeys.v22462,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove169),
       (EN.Certificate.SharedKeys.v25558,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove466)]⟩,
     ⟨(blockIndex 14), (blockIndex 146), ByShape.mark14, ByShape.mark146, ByShape.template68, [
       (EN.Certificate.SharedKeys.v22447,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove169),
       (EN.Certificate.SharedKeys.v25532,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove466)]⟩,
     ⟨(blockIndex 14), (blockIndex 147), ByShape.mark14, ByShape.mark147, ByShape.template68, [
       (EN.Certificate.SharedKeys.v22469,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove169),
       (EN.Certificate.SharedKeys.v25568,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove466)]⟩,
     ⟨(blockIndex 14), (blockIndex 148), ByShape.mark14, ByShape.mark148, ByShape.template68, [
       (EN.Certificate.SharedKeys.v22468,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove169),
       (EN.Certificate.SharedKeys.v25565,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove466)]⟩,
     ⟨(blockIndex 14), (blockIndex 149), ByShape.mark14, ByShape.mark149, ByShape.template68, [
       (EN.Certificate.SharedKeys.v22471,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove169),
       (EN.Certificate.SharedKeys.v25569,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove466)]⟩,
     ⟨(blockIndex 14), (blockIndex 150), ByShape.mark14, ByShape.mark150, ByShape.template68, [
       (EN.Certificate.SharedKeys.v22470,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove169),
       (EN.Certificate.SharedKeys.v25566,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove466)]⟩,
     ⟨(blockIndex 14), (blockIndex 281), ByShape.mark14, ByShape.mark281, ByShape.template80, [
       (EN.Certificate.SharedKeys.v24415,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove317),
       (EN.Certificate.SharedKeys.v25589,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove631)]⟩,
     ⟨(blockIndex 14), (blockIndex 285), ByShape.mark14, ByShape.mark285, ByShape.template80, [
       (EN.Certificate.SharedKeys.v24423,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove317),
       (EN.Certificate.SharedKeys.v25598,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove631)]⟩,
     ⟨(blockIndex 14), (blockIndex 286), ByShape.mark14, ByShape.mark286, ByShape.template80, [
       (EN.Certificate.SharedKeys.v24422,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove317),
       (EN.Certificate.SharedKeys.v25593,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove633)]⟩,
     ⟨(blockIndex 14), (blockIndex 291), ByShape.mark14, ByShape.mark291, ByShape.template81, [
       (EN.Certificate.SharedKeys.v24439,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove319),
       (EN.Certificate.SharedKeys.v25608,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove635)]⟩,
     ⟨(blockIndex 14), (blockIndex 295), ByShape.mark14, ByShape.mark295, ByShape.template81, [
       (EN.Certificate.SharedKeys.v24433,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove319),
       (EN.Certificate.SharedKeys.v25603,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove635)]⟩,
     ⟨(blockIndex 14), (blockIndex 296), ByShape.mark14, ByShape.mark296, ByShape.template81, [
       (EN.Certificate.SharedKeys.v24447,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove319),
       (EN.Certificate.SharedKeys.v25617,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove635)]⟩,
     ⟨(blockIndex 14), (blockIndex 297), ByShape.mark14, ByShape.mark297, ByShape.template81, [
       (EN.Certificate.SharedKeys.v24446,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove319),
       (EN.Certificate.SharedKeys.v25612,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove637)]⟩,
     ⟨(blockIndex 15), (blockIndex 15), ByShape.mark15, ByShape.mark15, ByShape.template28, [
       (EN.Certificate.SharedKeys.v02504,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 15), (blockIndex 16), ByShape.mark15, ByShape.mark16, ByShape.template29, [
       (EN.Certificate.SharedKeys.v04899,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 15), (blockIndex 17), ByShape.mark15, ByShape.mark17, ByShape.template28, [
       (EN.Certificate.SharedKeys.v02512,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 15), (blockIndex 18), ByShape.mark15, ByShape.mark18, ByShape.template29, [
       (EN.Certificate.SharedKeys.v04903,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 15), (blockIndex 19), ByShape.mark15, ByShape.mark19, ByShape.template30, [
       (EN.Certificate.SharedKeys.v02475,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 15), (blockIndex 20), ByShape.mark15, ByShape.mark20, ByShape.template31, [
       (EN.Certificate.SharedKeys.v06079,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 15), (blockIndex 21), ByShape.mark15, ByShape.mark21, ByShape.template30, [
       (EN.Certificate.SharedKeys.v02490,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 15), (blockIndex 22), ByShape.mark15, ByShape.mark22, ByShape.template31, [
       (EN.Certificate.SharedKeys.v06123,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 15), (blockIndex 25), ByShape.mark15, ByShape.mark25, ByShape.template30, [
       (EN.Certificate.SharedKeys.v02473,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove6)]⟩,
     ⟨(blockIndex 15), (blockIndex 26), ByShape.mark15, ByShape.mark26, ByShape.template31, [
       (EN.Certificate.SharedKeys.v06129,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 15), (blockIndex 27), ByShape.mark15, ByShape.mark27, ByShape.template30, [
       (EN.Certificate.SharedKeys.v02502,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove6)]⟩,
     ⟨(blockIndex 15), (blockIndex 28), ByShape.mark15, ByShape.mark28, ByShape.template31, [
       (EN.Certificate.SharedKeys.v06110,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 15), (blockIndex 29), ByShape.mark15, ByShape.mark29, ByShape.template31, [
       (EN.Certificate.SharedKeys.v06116,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 15), (blockIndex 30), ByShape.mark15, ByShape.mark30, ByShape.template30, [
       (EN.Certificate.SharedKeys.v02511,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove6)]⟩,
     ⟨(blockIndex 15), (blockIndex 31), ByShape.mark15, ByShape.mark31, ByShape.template31, [
       (EN.Certificate.SharedKeys.v06135,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 15), (blockIndex 32), ByShape.mark15, ByShape.mark32, ByShape.template32, [
       (EN.Certificate.SharedKeys.v07319,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 15), (blockIndex 33), ByShape.mark15, ByShape.mark33, ByShape.template32, [
       (EN.Certificate.SharedKeys.v07349,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 15), (blockIndex 35), ByShape.mark15, ByShape.mark35, ByShape.template32, [
       (EN.Certificate.SharedKeys.v07372,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove16)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives0768
end

section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives0800


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 15), (blockIndex 36), ByShape.mark15, ByShape.mark36, ByShape.template32, [
      (EN.Certificate.SharedKeys.v07378,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove17)]⟩,
     ⟨(blockIndex 15), (blockIndex 37), ByShape.mark15, ByShape.mark37, ByShape.template32, [
       (EN.Certificate.SharedKeys.v07390,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 15), (blockIndex 38), ByShape.mark15, ByShape.mark38, ByShape.template32, [
       (EN.Certificate.SharedKeys.v07395,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 15), (blockIndex 39), ByShape.mark15, ByShape.mark39, ByShape.template32, [
       (EN.Certificate.SharedKeys.v07401,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 15), (blockIndex 40), ByShape.mark15, ByShape.mark40, ByShape.template33, [
       (EN.Certificate.SharedKeys.v02474,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 15), (blockIndex 41), ByShape.mark15, ByShape.mark41, ByShape.template34, [
       (EN.Certificate.SharedKeys.v06187,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 15), (blockIndex 42), ByShape.mark15, ByShape.mark42, ByShape.template33, [
       (EN.Certificate.SharedKeys.v02491,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 15), (blockIndex 43), ByShape.mark15, ByShape.mark43, ByShape.template34, [
       (EN.Certificate.SharedKeys.v06104,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 15), (blockIndex 44), ByShape.mark15, ByShape.mark44, ByShape.template33, [
       (EN.Certificate.SharedKeys.v02489,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove3)]⟩,
     ⟨(blockIndex 15), (blockIndex 45), ByShape.mark15, ByShape.mark45, ByShape.template34, [
       (EN.Certificate.SharedKeys.v06199,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 15), (blockIndex 48), ByShape.mark15, ByShape.mark48, ByShape.template33, [
       (EN.Certificate.SharedKeys.v02503,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 15), (blockIndex 49), ByShape.mark15, ByShape.mark49, ByShape.template34, [
       (EN.Certificate.SharedKeys.v06205,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 15), (blockIndex 50), ByShape.mark15, ByShape.mark50, ByShape.template33, [
       (EN.Certificate.SharedKeys.v02511,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove3)]⟩,
     ⟨(blockIndex 15), (blockIndex 51), ByShape.mark15, ByShape.mark51, ByShape.template34, [
       (EN.Certificate.SharedKeys.v06135,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 15), (blockIndex 52), ByShape.mark15, ByShape.mark52, ByShape.template34, [
       (EN.Certificate.SharedKeys.v06160,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 15), (blockIndex 53), ByShape.mark15, ByShape.mark53, ByShape.template35, [
       (EN.Certificate.SharedKeys.v07355,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 15), (blockIndex 54), ByShape.mark15, ByShape.mark54, ByShape.template35, [
       (EN.Certificate.SharedKeys.v07324,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 15), (blockIndex 55), ByShape.mark15, ByShape.mark55, ByShape.template35, [
       (EN.Certificate.SharedKeys.v07384,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 15), (blockIndex 57), ByShape.mark15, ByShape.mark57, ByShape.template35, [
       (EN.Certificate.SharedKeys.v07384,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 15), (blockIndex 58), ByShape.mark15, ByShape.mark58, ByShape.template35, [
       (EN.Certificate.SharedKeys.v07406,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 15), (blockIndex 59), ByShape.mark15, ByShape.mark59, ByShape.template35, [
       (EN.Certificate.SharedKeys.v07401,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 15), (blockIndex 60), ByShape.mark15, ByShape.mark60, ByShape.template35, [
       (EN.Certificate.SharedKeys.v07401,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 15), (blockIndex 61), ByShape.mark15, ByShape.mark61, ByShape.template36, [
       (EN.Certificate.SharedKeys.v09651,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 15), (blockIndex 62), ByShape.mark15, ByShape.mark62, ByShape.template36, [
       (EN.Certificate.SharedKeys.v09665,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove25)]⟩,
     ⟨(blockIndex 15), (blockIndex 63), ByShape.mark15, ByShape.mark63, ByShape.template36, [
       (EN.Certificate.SharedKeys.v09691,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 15), (blockIndex 64), ByShape.mark15, ByShape.mark64, ByShape.template36, [
       (EN.Certificate.SharedKeys.v09705,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove25)]⟩,
     ⟨(blockIndex 15), (blockIndex 65), ByShape.mark15, ByShape.mark65, ByShape.template36, [
       (EN.Certificate.SharedKeys.v09738,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 15), (blockIndex 66), ByShape.mark15, ByShape.mark66, ByShape.template36, [
       (EN.Certificate.SharedKeys.v09719,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 15), (blockIndex 67), ByShape.mark15, ByShape.mark67, ByShape.template36, [
       (EN.Certificate.SharedKeys.v09743,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 15), (blockIndex 68), ByShape.mark15, ByShape.mark68, ByShape.template36, [
       (EN.Certificate.SharedKeys.v09731,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove25)]⟩,
     ⟨(blockIndex 15), (blockIndex 69), ByShape.mark15, ByShape.mark69, ByShape.template37, [
       (EN.Certificate.SharedKeys.v10097,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 15), (blockIndex 70), ByShape.mark15, ByShape.mark70, ByShape.template37, [
       (EN.Certificate.SharedKeys.v10111,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove27)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives0800
end

section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives0832


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 15), (blockIndex 71), ByShape.mark15, ByShape.mark71, ByShape.template37, [
      (EN.Certificate.SharedKeys.v10163,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 15), (blockIndex 72), ByShape.mark15, ByShape.mark72, ByShape.template37, [
       (EN.Certificate.SharedKeys.v10177,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove27)]⟩,
     ⟨(blockIndex 15), (blockIndex 73), ByShape.mark15, ByShape.mark73, ByShape.template37, [
       (EN.Certificate.SharedKeys.v10137,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 15), (blockIndex 74), ByShape.mark15, ByShape.mark74, ByShape.template37, [
       (EN.Certificate.SharedKeys.v10210,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 15), (blockIndex 75), ByShape.mark15, ByShape.mark75, ByShape.template37, [
       (EN.Certificate.SharedKeys.v10191,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 15), (blockIndex 76), ByShape.mark15, ByShape.mark76, ByShape.template37, [
       (EN.Certificate.SharedKeys.v10215,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 15), (blockIndex 77), ByShape.mark15, ByShape.mark77, ByShape.template37, [
       (EN.Certificate.SharedKeys.v10203,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove27)]⟩,
     ⟨(blockIndex 15), (blockIndex 116), ByShape.mark15, ByShape.mark116, ByShape.template38, [
       (EN.Certificate.SharedKeys.v12358,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 15), (blockIndex 117), ByShape.mark15, ByShape.mark117, ByShape.template38, [
       (EN.Certificate.SharedKeys.v12388,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 15), (blockIndex 120), ByShape.mark15, ByShape.mark120, ByShape.template38, [
       (EN.Certificate.SharedKeys.v12411,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 15), (blockIndex 121), ByShape.mark15, ByShape.mark121, ByShape.template38, [
       (EN.Certificate.SharedKeys.v12416,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 15), (blockIndex 122), ByShape.mark15, ByShape.mark122, ByShape.template38, [
       (EN.Certificate.SharedKeys.v12422,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 15), (blockIndex 124), ByShape.mark15, ByShape.mark124, ByShape.template39, [
       (EN.Certificate.SharedKeys.v12464,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove38)]⟩,
     ⟨(blockIndex 15), (blockIndex 125), ByShape.mark15, ByShape.mark125, ByShape.template39, [
       (EN.Certificate.SharedKeys.v12485,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove38)]⟩,
     ⟨(blockIndex 15), (blockIndex 128), ByShape.mark15, ByShape.mark128, ByShape.template39, [
       (EN.Certificate.SharedKeys.v12485,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 15), (blockIndex 129), ByShape.mark15, ByShape.mark129, ByShape.template39, [
       (EN.Certificate.SharedKeys.v12500,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove38)]⟩,
     ⟨(blockIndex 15), (blockIndex 130), ByShape.mark15, ByShape.mark130, ByShape.template39, [
       (EN.Certificate.SharedKeys.v12505,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove38)]⟩,
     ⟨(blockIndex 15), (blockIndex 131), ByShape.mark15, ByShape.mark131, ByShape.template39, [
       (EN.Certificate.SharedKeys.v12505,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 15), (blockIndex 133), ByShape.mark15, ByShape.mark133, ByShape.template40, [
       (EN.Certificate.SharedKeys.v12860,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 15), (blockIndex 134), ByShape.mark15, ByShape.mark134, ByShape.template40, [
       (EN.Certificate.SharedKeys.v12907,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 15), (blockIndex 136), ByShape.mark15, ByShape.mark136, ByShape.template40, [
       (EN.Certificate.SharedKeys.v12946,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 15), (blockIndex 137), ByShape.mark15, ByShape.mark137, ByShape.template40, [
       (EN.Certificate.SharedKeys.v12990,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 15), (blockIndex 138), ByShape.mark15, ByShape.mark138, ByShape.template40, [
       (EN.Certificate.SharedKeys.v12971,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 15), (blockIndex 139), ByShape.mark15, ByShape.mark139, ByShape.template40, [
       (EN.Certificate.SharedKeys.v13003,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 15), (blockIndex 140), ByShape.mark15, ByShape.mark140, ByShape.template40, [
       (EN.Certificate.SharedKeys.v12997,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 15), (blockIndex 142), ByShape.mark15, ByShape.mark142, ByShape.template41, [
       (EN.Certificate.SharedKeys.v13175,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove45)]⟩,
     ⟨(blockIndex 15), (blockIndex 143), ByShape.mark15, ByShape.mark143, ByShape.template41, [
       (EN.Certificate.SharedKeys.v13266,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove45)]⟩,
     ⟨(blockIndex 15), (blockIndex 145), ByShape.mark15, ByShape.mark145, ByShape.template41, [
       (EN.Certificate.SharedKeys.v13305,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove45)]⟩,
     ⟨(blockIndex 15), (blockIndex 146), ByShape.mark15, ByShape.mark146, ByShape.template41, [
       (EN.Certificate.SharedKeys.v13219,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove45)]⟩,
     ⟨(blockIndex 15), (blockIndex 147), ByShape.mark15, ByShape.mark147, ByShape.template41, [
       (EN.Certificate.SharedKeys.v13349,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove45)]⟩,
     ⟨(blockIndex 15), (blockIndex 148), ByShape.mark15, ByShape.mark148, ByShape.template41, [
       (EN.Certificate.SharedKeys.v13330,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove45)]⟩,
     ⟨(blockIndex 15), (blockIndex 149), ByShape.mark15, ByShape.mark149, ByShape.template41, [
       (EN.Certificate.SharedKeys.v13362,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove45)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives0832
end

section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives0864


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 15), (blockIndex 150), ByShape.mark15, ByShape.mark150, ByShape.template41, [
      (EN.Certificate.SharedKeys.v13356,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove45)]⟩,
     ⟨(blockIndex 15), (blockIndex 173), ByShape.mark15, ByShape.mark173, ByShape.template45, [
       (EN.Certificate.SharedKeys.v12394,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove49)]⟩,
     ⟨(blockIndex 15), (blockIndex 174), ByShape.mark15, ByShape.mark174, ByShape.template45, [
       (EN.Certificate.SharedKeys.v12364,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove49)]⟩,
     ⟨(blockIndex 15), (blockIndex 177), ByShape.mark15, ByShape.mark177, ByShape.template45, [
       (EN.Certificate.SharedKeys.v12427,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove49)]⟩,
     ⟨(blockIndex 15), (blockIndex 178), ByShape.mark15, ByShape.mark178, ByShape.template45, [
       (EN.Certificate.SharedKeys.v12433,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove49)]⟩,
     ⟨(blockIndex 15), (blockIndex 179), ByShape.mark15, ByShape.mark179, ByShape.template45, [
       (EN.Certificate.SharedKeys.v12416,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove49)]⟩,
     ⟨(blockIndex 15), (blockIndex 181), ByShape.mark15, ByShape.mark181, ByShape.template46, [
       (EN.Certificate.SharedKeys.v12491,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove51)]⟩,
     ⟨(blockIndex 15), (blockIndex 182), ByShape.mark15, ByShape.mark182, ByShape.template46, [
       (EN.Certificate.SharedKeys.v12470,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove51)]⟩,
     ⟨(blockIndex 15), (blockIndex 185), ByShape.mark15, ByShape.mark185, ByShape.template46, [
       (EN.Certificate.SharedKeys.v12496,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove54)]⟩,
     ⟨(blockIndex 15), (blockIndex 186), ByShape.mark15, ByShape.mark186, ByShape.template46, [
       (EN.Certificate.SharedKeys.v12510,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove51)]⟩,
     ⟨(blockIndex 15), (blockIndex 187), ByShape.mark15, ByShape.mark187, ByShape.template46, [
       (EN.Certificate.SharedKeys.v12515,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove51)]⟩,
     ⟨(blockIndex 15), (blockIndex 188), ByShape.mark15, ByShape.mark188, ByShape.template46, [
       (EN.Certificate.SharedKeys.v12505,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove51)]⟩,
     ⟨(blockIndex 15), (blockIndex 207), ByShape.mark15, ByShape.mark207, ByShape.template49, [
       (EN.Certificate.SharedKeys.v12928,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove61)]⟩,
     ⟨(blockIndex 15), (blockIndex 208), ByShape.mark15, ByShape.mark208, ByShape.template49, [
       (EN.Certificate.SharedKeys.v12873,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove61)]⟩,
     ⟨(blockIndex 15), (blockIndex 209), ByShape.mark15, ByShape.mark209, ByShape.template49, [
       (EN.Certificate.SharedKeys.v12959,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove61)]⟩,
     ⟨(blockIndex 15), (blockIndex 211), ByShape.mark15, ByShape.mark211, ByShape.template49, [
       (EN.Certificate.SharedKeys.v13029,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove61)]⟩,
     ⟨(blockIndex 15), (blockIndex 212), ByShape.mark15, ByShape.mark212, ByShape.template49, [
       (EN.Certificate.SharedKeys.v13023,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove61)]⟩,
     ⟨(blockIndex 15), (blockIndex 213), ByShape.mark15, ByShape.mark213, ByShape.template49, [
       (EN.Certificate.SharedKeys.v13003,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove61)]⟩,
     ⟨(blockIndex 15), (blockIndex 214), ByShape.mark15, ByShape.mark214, ByShape.template49, [
       (EN.Certificate.SharedKeys.v12984,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove61)]⟩,
     ⟨(blockIndex 15), (blockIndex 216), ByShape.mark15, ByShape.mark216, ByShape.template50, [
       (EN.Certificate.SharedKeys.v13287,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove63)]⟩,
     ⟨(blockIndex 15), (blockIndex 217), ByShape.mark15, ByShape.mark217, ByShape.template50, [
       (EN.Certificate.SharedKeys.v13188,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove63)]⟩,
     ⟨(blockIndex 15), (blockIndex 218), ByShape.mark15, ByShape.mark218, ByShape.template50, [
       (EN.Certificate.SharedKeys.v13318,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove63)]⟩,
     ⟨(blockIndex 15), (blockIndex 220), ByShape.mark15, ByShape.mark220, ByShape.template50, [
       (EN.Certificate.SharedKeys.v13232,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove63)]⟩,
     ⟨(blockIndex 15), (blockIndex 221), ByShape.mark15, ByShape.mark221, ByShape.template50, [
       (EN.Certificate.SharedKeys.v13388,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove63)]⟩,
     ⟨(blockIndex 15), (blockIndex 222), ByShape.mark15, ByShape.mark222, ByShape.template50, [
       (EN.Certificate.SharedKeys.v13382,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove63)]⟩,
     ⟨(blockIndex 15), (blockIndex 223), ByShape.mark15, ByShape.mark223, ByShape.template50, [
       (EN.Certificate.SharedKeys.v13362,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove63)]⟩,
     ⟨(blockIndex 15), (blockIndex 224), ByShape.mark15, ByShape.mark224, ByShape.template50, [
       (EN.Certificate.SharedKeys.v13343,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove63)]⟩,
     ⟨(blockIndex 15), (blockIndex 281), ByShape.mark15, ByShape.mark281, ByShape.template53, [
       (EN.Certificate.SharedKeys.v14525,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove75)]⟩,
     ⟨(blockIndex 15), (blockIndex 282), ByShape.mark15, ByShape.mark282, ByShape.template53, [
       (EN.Certificate.SharedKeys.v14531,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove76)]⟩,
     ⟨(blockIndex 15), (blockIndex 285), ByShape.mark15, ByShape.mark285, ByShape.template53, [
       (EN.Certificate.SharedKeys.v14535,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove79)]⟩,
     ⟨(blockIndex 15), (blockIndex 286), ByShape.mark15, ByShape.mark286, ByShape.template53, [
       (EN.Certificate.SharedKeys.v14524,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove79)]⟩,
     ⟨(blockIndex 15), (blockIndex 287), ByShape.mark15, ByShape.mark287, ByShape.template53, [
       (EN.Certificate.SharedKeys.v14538,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove79)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives0864
end

section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives0896


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 15), (blockIndex 288), ByShape.mark15, ByShape.mark288, ByShape.template53, [
      (EN.Certificate.SharedKeys.v14530,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove80)]⟩,
     ⟨(blockIndex 15), (blockIndex 291), ByShape.mark15, ByShape.mark291, ByShape.template54, [
       (EN.Certificate.SharedKeys.v14586,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove83)]⟩,
     ⟨(blockIndex 15), (blockIndex 292), ByShape.mark15, ByShape.mark292, ByShape.template54, [
       (EN.Certificate.SharedKeys.v14592,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove84)]⟩,
     ⟨(blockIndex 15), (blockIndex 295), ByShape.mark15, ByShape.mark295, ByShape.template54, [
       (EN.Certificate.SharedKeys.v14551,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove87)]⟩,
     ⟨(blockIndex 15), (blockIndex 296), ByShape.mark15, ByShape.mark296, ByShape.template54, [
       (EN.Certificate.SharedKeys.v14596,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove87)]⟩,
     ⟨(blockIndex 15), (blockIndex 297), ByShape.mark15, ByShape.mark297, ByShape.template54, [
       (EN.Certificate.SharedKeys.v14585,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove87)]⟩,
     ⟨(blockIndex 15), (blockIndex 298), ByShape.mark15, ByShape.mark298, ByShape.template54, [
       (EN.Certificate.SharedKeys.v14599,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove87)]⟩,
     ⟨(blockIndex 15), (blockIndex 299), ByShape.mark15, ByShape.mark299, ByShape.template54, [
       (EN.Certificate.SharedKeys.v14591,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove88)]⟩,
     ⟨(blockIndex 16), (blockIndex 16), ByShape.mark16, ByShape.mark16, ByShape.template55, [
       (EN.Certificate.SharedKeys.v16212,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove91),
       (EN.Certificate.SharedKeys.v24460,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove406)]⟩,
     ⟨(blockIndex 16), (blockIndex 18), ByShape.mark16, ByShape.mark18, ByShape.template55, [
       (EN.Certificate.SharedKeys.v16213,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove91),
       (EN.Certificate.SharedKeys.v24461,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove408)]⟩,
     ⟨(blockIndex 16), (blockIndex 19), ByShape.mark16, ByShape.mark19, ByShape.template57, [
       (EN.Certificate.SharedKeys.v04878,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 16), (blockIndex 20), ByShape.mark16, ByShape.mark20, ByShape.template58, [
       (EN.Certificate.SharedKeys.v16748,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove93),
       (EN.Certificate.SharedKeys.v24567,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove410)]⟩,
     ⟨(blockIndex 16), (blockIndex 21), ByShape.mark16, ByShape.mark21, ByShape.template57, [
       (EN.Certificate.SharedKeys.v04883,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove12)]⟩,
     ⟨(blockIndex 16), (blockIndex 22), ByShape.mark16, ByShape.mark22, ByShape.template58, [
       (EN.Certificate.SharedKeys.v16755,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove93),
       (EN.Certificate.SharedKeys.v24575,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove410)]⟩,
     ⟨(blockIndex 16), (blockIndex 25), ByShape.mark16, ByShape.mark25, ByShape.template57, [
       (EN.Certificate.SharedKeys.v04876,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 16), (blockIndex 26), ByShape.mark16, ByShape.mark26, ByShape.template58, [
       (EN.Certificate.SharedKeys.v16760,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove93),
       (EN.Certificate.SharedKeys.v24586,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove410)]⟩,
     ⟨(blockIndex 16), (blockIndex 27), ByShape.mark16, ByShape.mark27, ByShape.template57, [
       (EN.Certificate.SharedKeys.v04897,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 16), (blockIndex 28), ByShape.mark16, ByShape.mark28, ByShape.template58, [
       (EN.Certificate.SharedKeys.v16767,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove93),
       (EN.Certificate.SharedKeys.v24593,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove410)]⟩,
     ⟨(blockIndex 16), (blockIndex 29), ByShape.mark16, ByShape.mark29, ByShape.template58, [
       (EN.Certificate.SharedKeys.v16768,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove93),
       (EN.Certificate.SharedKeys.v24590,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove410)]⟩,
     ⟨(blockIndex 16), (blockIndex 30), ByShape.mark16, ByShape.mark30, ByShape.template57, [
       (EN.Certificate.SharedKeys.v04902,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 16), (blockIndex 31), ByShape.mark16, ByShape.mark31, ByShape.template58, [
       (EN.Certificate.SharedKeys.v16769,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove93),
       (EN.Certificate.SharedKeys.v24595,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove410)]⟩,
     ⟨(blockIndex 16), (blockIndex 32), ByShape.mark16, ByShape.mark32, ByShape.template59, [
       (EN.Certificate.SharedKeys.v16838,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove94),
       (EN.Certificate.SharedKeys.v24605,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove411)]⟩,
     ⟨(blockIndex 16), (blockIndex 33), ByShape.mark16, ByShape.mark33, ByShape.template59, [
       (EN.Certificate.SharedKeys.v16844,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove94),
       (EN.Certificate.SharedKeys.v24612,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove411)]⟩,
     ⟨(blockIndex 16), (blockIndex 35), ByShape.mark16, ByShape.mark35, ByShape.template59, [
       (EN.Certificate.SharedKeys.v16849,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove94),
       (EN.Certificate.SharedKeys.v24618,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove412)]⟩,
     ⟨(blockIndex 16), (blockIndex 36), ByShape.mark16, ByShape.mark36, ByShape.template59, [
       (EN.Certificate.SharedKeys.v16850,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove95),
       (EN.Certificate.SharedKeys.v24606,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove412)]⟩,
     ⟨(blockIndex 16), (blockIndex 37), ByShape.mark16, ByShape.mark37, ByShape.template59, [
       (EN.Certificate.SharedKeys.v16855,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove94),
       (EN.Certificate.SharedKeys.v24623,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove411)]⟩,
     ⟨(blockIndex 16), (blockIndex 38), ByShape.mark16, ByShape.mark38, ByShape.template59, [
       (EN.Certificate.SharedKeys.v16856,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove94),
       (EN.Certificate.SharedKeys.v24621,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove411)]⟩,
     ⟨(blockIndex 16), (blockIndex 39), ByShape.mark16, ByShape.mark39, ByShape.template59, [
       (EN.Certificate.SharedKeys.v16857,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove94),
       (EN.Certificate.SharedKeys.v24625,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove411)]⟩,
     ⟨(blockIndex 16), (blockIndex 40), ByShape.mark16, ByShape.mark40, ByShape.template60, [
       (EN.Certificate.SharedKeys.v04877,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 16), (blockIndex 41), ByShape.mark16, ByShape.mark41, ByShape.template61, [
       (EN.Certificate.SharedKeys.v16757,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove106),
       (EN.Certificate.SharedKeys.v24577,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove419)]⟩,
     ⟨(blockIndex 16), (blockIndex 42), ByShape.mark16, ByShape.mark42, ByShape.template60, [
       (EN.Certificate.SharedKeys.v04884,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove10)]⟩,
     ⟨(blockIndex 16), (blockIndex 43), ByShape.mark16, ByShape.mark43, ByShape.template61, [
       (EN.Certificate.SharedKeys.v16750,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove106),
       (EN.Certificate.SharedKeys.v24569,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove419)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives0896
end

section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives0928


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 16), (blockIndex 44), ByShape.mark16, ByShape.mark44, ByShape.template60, [
      (EN.Certificate.SharedKeys.v04882,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove11)]⟩,
     ⟨(blockIndex 16), (blockIndex 45), ByShape.mark16, ByShape.mark45, ByShape.template61, [
       (EN.Certificate.SharedKeys.v16762,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove106),
       (EN.Certificate.SharedKeys.v24588,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove419)]⟩,
     ⟨(blockIndex 16), (blockIndex 48), ByShape.mark16, ByShape.mark48, ByShape.template60, [
       (EN.Certificate.SharedKeys.v04898,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 16), (blockIndex 49), ByShape.mark16, ByShape.mark49, ByShape.template61, [
       (EN.Certificate.SharedKeys.v16772,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove106),
       (EN.Certificate.SharedKeys.v24598,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove419)]⟩,
     ⟨(blockIndex 16), (blockIndex 50), ByShape.mark16, ByShape.mark50, ByShape.template60, [
       (EN.Certificate.SharedKeys.v04902,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove11)]⟩,
     ⟨(blockIndex 16), (blockIndex 51), ByShape.mark16, ByShape.mark51, ByShape.template61, [
       (EN.Certificate.SharedKeys.v16769,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove106),
       (EN.Certificate.SharedKeys.v24595,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove419)]⟩,
     ⟨(blockIndex 16), (blockIndex 52), ByShape.mark16, ByShape.mark52, ByShape.template61, [
       (EN.Certificate.SharedKeys.v16771,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove106),
       (EN.Certificate.SharedKeys.v24592,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove419)]⟩,
     ⟨(blockIndex 16), (blockIndex 53), ByShape.mark16, ByShape.mark53, ByShape.template62, [
       (EN.Certificate.SharedKeys.v16845,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove107),
       (EN.Certificate.SharedKeys.v24613,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove420)]⟩,
     ⟨(blockIndex 16), (blockIndex 54), ByShape.mark16, ByShape.mark54, ByShape.template62, [
       (EN.Certificate.SharedKeys.v16839,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove107),
       (EN.Certificate.SharedKeys.v24607,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove420)]⟩,
     ⟨(blockIndex 16), (blockIndex 55), ByShape.mark16, ByShape.mark55, ByShape.template62, [
       (EN.Certificate.SharedKeys.v16851,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove107),
       (EN.Certificate.SharedKeys.v24619,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove421)]⟩,
     ⟨(blockIndex 16), (blockIndex 57), ByShape.mark16, ByShape.mark57, ByShape.template62, [
       (EN.Certificate.SharedKeys.v16851,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove108),
       (EN.Certificate.SharedKeys.v24607,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove421)]⟩,
     ⟨(blockIndex 16), (blockIndex 58), ByShape.mark16, ByShape.mark58, ByShape.template62, [
       (EN.Certificate.SharedKeys.v16858,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove107),
       (EN.Certificate.SharedKeys.v24626,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove420)]⟩,
     ⟨(blockIndex 16), (blockIndex 59), ByShape.mark16, ByShape.mark59, ByShape.template62, [
       (EN.Certificate.SharedKeys.v16857,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove107),
       (EN.Certificate.SharedKeys.v24625,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove420)]⟩,
     ⟨(blockIndex 16), (blockIndex 60), ByShape.mark16, ByShape.mark60, ByShape.template62, [
       (EN.Certificate.SharedKeys.v16857,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove108),
       (EN.Certificate.SharedKeys.v24622,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove420)]⟩,
     ⟨(blockIndex 16), (blockIndex 61), ByShape.mark16, ByShape.mark61, ByShape.template63, [
       (EN.Certificate.SharedKeys.v18258,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove120),
       (EN.Certificate.SharedKeys.v24994,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove427)]⟩,
     ⟨(blockIndex 16), (blockIndex 62), ByShape.mark16, ByShape.mark62, ByShape.template63, [
       (EN.Certificate.SharedKeys.v18260,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove121),
       (EN.Certificate.SharedKeys.v24995,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove428)]⟩,
     ⟨(blockIndex 16), (blockIndex 63), ByShape.mark16, ByShape.mark63, ByShape.template63, [
       (EN.Certificate.SharedKeys.v18265,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove120),
       (EN.Certificate.SharedKeys.v25002,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove427)]⟩,
     ⟨(blockIndex 16), (blockIndex 64), ByShape.mark16, ByShape.mark64, ByShape.template63, [
       (EN.Certificate.SharedKeys.v18267,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove121),
       (EN.Certificate.SharedKeys.v25003,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove428)]⟩,
     ⟨(blockIndex 16), (blockIndex 65), ByShape.mark16, ByShape.mark65, ByShape.template63, [
       (EN.Certificate.SharedKeys.v18275,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove120),
       (EN.Certificate.SharedKeys.v25015,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove427)]⟩,
     ⟨(blockIndex 16), (blockIndex 66), ByShape.mark16, ByShape.mark66, ByShape.template63, [
       (EN.Certificate.SharedKeys.v18272,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove120),
       (EN.Certificate.SharedKeys.v25011,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove427)]⟩,
     ⟨(blockIndex 16), (blockIndex 67), ByShape.mark16, ByShape.mark67, ByShape.template63, [
       (EN.Certificate.SharedKeys.v18276,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove120),
       (EN.Certificate.SharedKeys.v25016,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove427)]⟩,
     ⟨(blockIndex 16), (blockIndex 68), ByShape.mark16, ByShape.mark68, ByShape.template63, [
       (EN.Certificate.SharedKeys.v18274,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove121),
       (EN.Certificate.SharedKeys.v25012,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove428)]⟩,
     ⟨(blockIndex 16), (blockIndex 69), ByShape.mark16, ByShape.mark69, ByShape.template64, [
       (EN.Certificate.SharedKeys.v18350,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove122),
       (EN.Certificate.SharedKeys.v25032,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove429)]⟩,
     ⟨(blockIndex 16), (blockIndex 70), ByShape.mark16, ByShape.mark70, ByShape.template64, [
       (EN.Certificate.SharedKeys.v18352,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove123),
       (EN.Certificate.SharedKeys.v25033,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove430)]⟩,
     ⟨(blockIndex 16), (blockIndex 71), ByShape.mark16, ByShape.mark71, ByShape.template64, [
       (EN.Certificate.SharedKeys.v18362,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove122),
       (EN.Certificate.SharedKeys.v25040,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove429)]⟩,
     ⟨(blockIndex 16), (blockIndex 72), ByShape.mark16, ByShape.mark72, ByShape.template64, [
       (EN.Certificate.SharedKeys.v18364,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove123),
       (EN.Certificate.SharedKeys.v25041,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove430)]⟩,
     ⟨(blockIndex 16), (blockIndex 73), ByShape.mark16, ByShape.mark73, ByShape.template64, [
       (EN.Certificate.SharedKeys.v18357,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove122),
       (EN.Certificate.SharedKeys.v25023,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove429)]⟩,
     ⟨(blockIndex 16), (blockIndex 74), ByShape.mark16, ByShape.mark74, ByShape.template64, [
       (EN.Certificate.SharedKeys.v18372,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove122),
       (EN.Certificate.SharedKeys.v25053,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove429)]⟩,
     ⟨(blockIndex 16), (blockIndex 75), ByShape.mark16, ByShape.mark75, ByShape.template64, [
       (EN.Certificate.SharedKeys.v18369,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove122),
       (EN.Certificate.SharedKeys.v25049,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove429)]⟩,
     ⟨(blockIndex 16), (blockIndex 76), ByShape.mark16, ByShape.mark76, ByShape.template64, [
       (EN.Certificate.SharedKeys.v18373,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove122),
       (EN.Certificate.SharedKeys.v25054,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove429)]⟩,
     ⟨(blockIndex 16), (blockIndex 77), ByShape.mark16, ByShape.mark77, ByShape.template64, [
       (EN.Certificate.SharedKeys.v18371,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove123),
       (EN.Certificate.SharedKeys.v25050,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove430)]⟩,
     ⟨(blockIndex 16), (blockIndex 116), ByShape.mark16, ByShape.mark116, ByShape.template65, [
       (EN.Certificate.SharedKeys.v21712,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove152),
       (EN.Certificate.SharedKeys.v25244,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove459)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives0928
end

section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives0960


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 16), (blockIndex 117), ByShape.mark16, ByShape.mark117, ByShape.template65, [
      (EN.Certificate.SharedKeys.v21718,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove152),
      (EN.Certificate.SharedKeys.v25252,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove459)]⟩,
     ⟨(blockIndex 16), (blockIndex 120), ByShape.mark16, ByShape.mark120, ByShape.template65, [
       (EN.Certificate.SharedKeys.v21726,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove152),
       (EN.Certificate.SharedKeys.v25267,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove459)]⟩,
     ⟨(blockIndex 16), (blockIndex 121), ByShape.mark16, ByShape.mark121, ByShape.template65, [
       (EN.Certificate.SharedKeys.v21727,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove152),
       (EN.Certificate.SharedKeys.v25268,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove459)]⟩,
     ⟨(blockIndex 16), (blockIndex 122), ByShape.mark16, ByShape.mark122, ByShape.template65, [
       (EN.Certificate.SharedKeys.v21728,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove152),
       (EN.Certificate.SharedKeys.v25262,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove459)]⟩,
     ⟨(blockIndex 16), (blockIndex 124), ByShape.mark16, ByShape.mark124, ByShape.template66, [
       (EN.Certificate.SharedKeys.v21737,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove153),
       (EN.Certificate.SharedKeys.v25284,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove460)]⟩,
     ⟨(blockIndex 16), (blockIndex 125), ByShape.mark16, ByShape.mark125, ByShape.template66, [
       (EN.Certificate.SharedKeys.v21742,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove153),
       (EN.Certificate.SharedKeys.v25292,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove460)]⟩,
     ⟨(blockIndex 16), (blockIndex 128), ByShape.mark16, ByShape.mark128, ByShape.template66, [
       (EN.Certificate.SharedKeys.v21742,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove155),
       (EN.Certificate.SharedKeys.v25276,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove460)]⟩,
     ⟨(blockIndex 16), (blockIndex 129), ByShape.mark16, ByShape.mark129, ByShape.template66, [
       (EN.Certificate.SharedKeys.v21748,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove153),
       (EN.Certificate.SharedKeys.v25307,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove460)]⟩,
     ⟨(blockIndex 16), (blockIndex 130), ByShape.mark16, ByShape.mark130, ByShape.template66, [
       (EN.Certificate.SharedKeys.v21749,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove153),
       (EN.Certificate.SharedKeys.v25308,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove460)]⟩,
     ⟨(blockIndex 16), (blockIndex 131), ByShape.mark16, ByShape.mark131, ByShape.template66, [
       (EN.Certificate.SharedKeys.v21749,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove154),
       (EN.Certificate.SharedKeys.v25302,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove460)]⟩,
     ⟨(blockIndex 16), (blockIndex 133), ByShape.mark16, ByShape.mark133, ByShape.template67, [
       (EN.Certificate.SharedKeys.v22362,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove168),
       (EN.Certificate.SharedKeys.v25487,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove465)]⟩,
     ⟨(blockIndex 16), (blockIndex 134), ByShape.mark16, ByShape.mark134, ByShape.template67, [
       (EN.Certificate.SharedKeys.v22370,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove168),
       (EN.Certificate.SharedKeys.v25497,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove465)]⟩,
     ⟨(blockIndex 16), (blockIndex 136), ByShape.mark16, ByShape.mark136, ByShape.template67, [
       (EN.Certificate.SharedKeys.v22377,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove168),
       (EN.Certificate.SharedKeys.v25504,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove465)]⟩,
     ⟨(blockIndex 16), (blockIndex 137), ByShape.mark16, ByShape.mark137, ByShape.template67, [
       (EN.Certificate.SharedKeys.v22389,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove168),
       (EN.Certificate.SharedKeys.v25525,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove465)]⟩,
     ⟨(blockIndex 16), (blockIndex 138), ByShape.mark16, ByShape.mark138, ByShape.template67, [
       (EN.Certificate.SharedKeys.v22386,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove168),
       (EN.Certificate.SharedKeys.v25515,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove465)]⟩,
     ⟨(blockIndex 16), (blockIndex 139), ByShape.mark16, ByShape.mark139, ByShape.template67, [
       (EN.Certificate.SharedKeys.v22391,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove168),
       (EN.Certificate.SharedKeys.v25526,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove465)]⟩,
     ⟨(blockIndex 16), (blockIndex 140), ByShape.mark16, ByShape.mark140, ByShape.template67, [
       (EN.Certificate.SharedKeys.v22390,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove168),
       (EN.Certificate.SharedKeys.v25520,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove465)]⟩,
     ⟨(blockIndex 16), (blockIndex 142), ByShape.mark16, ByShape.mark142, ByShape.template68, [
       (EN.Certificate.SharedKeys.v22441,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove169),
       (EN.Certificate.SharedKeys.v25545,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove466)]⟩,
     ⟨(blockIndex 16), (blockIndex 143), ByShape.mark16, ByShape.mark143, ByShape.template68, [
       (EN.Certificate.SharedKeys.v22457,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove169),
       (EN.Certificate.SharedKeys.v25555,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove466)]⟩,
     ⟨(blockIndex 16), (blockIndex 145), ByShape.mark16, ByShape.mark145, ByShape.template68, [
       (EN.Certificate.SharedKeys.v22464,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove169),
       (EN.Certificate.SharedKeys.v25562,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove466)]⟩,
     ⟨(blockIndex 16), (blockIndex 146), ByShape.mark16, ByShape.mark146, ByShape.template68, [
       (EN.Certificate.SharedKeys.v22449,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove169),
       (EN.Certificate.SharedKeys.v25536,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove466)]⟩,
     ⟨(blockIndex 16), (blockIndex 147), ByShape.mark16, ByShape.mark147, ByShape.template68, [
       (EN.Certificate.SharedKeys.v22476,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove169),
       (EN.Certificate.SharedKeys.v25583,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove466)]⟩,
     ⟨(blockIndex 16), (blockIndex 148), ByShape.mark16, ByShape.mark148, ByShape.template68, [
       (EN.Certificate.SharedKeys.v22473,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove169),
       (EN.Certificate.SharedKeys.v25573,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove466)]⟩,
     ⟨(blockIndex 16), (blockIndex 149), ByShape.mark16, ByShape.mark149, ByShape.template68, [
       (EN.Certificate.SharedKeys.v22478,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove169),
       (EN.Certificate.SharedKeys.v25584,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove466)]⟩,
     ⟨(blockIndex 16), (blockIndex 150), ByShape.mark16, ByShape.mark150, ByShape.template68, [
       (EN.Certificate.SharedKeys.v22477,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove169),
       (EN.Certificate.SharedKeys.v25578,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove466)]⟩,
     ⟨(blockIndex 16), (blockIndex 173), ByShape.mark16, ByShape.mark173, ByShape.template72, [
       (EN.Certificate.SharedKeys.v21719,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove213),
       (EN.Certificate.SharedKeys.v25253,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove534)]⟩,
     ⟨(blockIndex 16), (blockIndex 174), ByShape.mark16, ByShape.mark174, ByShape.template72, [
       (EN.Certificate.SharedKeys.v21713,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove213),
       (EN.Certificate.SharedKeys.v25245,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove534)]⟩,
     ⟨(blockIndex 16), (blockIndex 177), ByShape.mark16, ByShape.mark177, ByShape.template72, [
       (EN.Certificate.SharedKeys.v21729,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove213),
       (EN.Certificate.SharedKeys.v25269,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove534)]⟩,
     ⟨(blockIndex 16), (blockIndex 178), ByShape.mark16, ByShape.mark178, ByShape.template72, [
       (EN.Certificate.SharedKeys.v21730,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove213),
       (EN.Certificate.SharedKeys.v25263,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove534)]⟩,
     ⟨(blockIndex 16), (blockIndex 179), ByShape.mark16, ByShape.mark179, ByShape.template72, [
       (EN.Certificate.SharedKeys.v21727,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove213),
       (EN.Certificate.SharedKeys.v25268,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove534)]⟩,
     ⟨(blockIndex 16), (blockIndex 181), ByShape.mark16, ByShape.mark181, ByShape.template73, [
       (EN.Certificate.SharedKeys.v21743,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove214),
       (EN.Certificate.SharedKeys.v25293,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove535)]⟩,
     ⟨(blockIndex 16), (blockIndex 182), ByShape.mark16, ByShape.mark182, ByShape.template73, [
       (EN.Certificate.SharedKeys.v21738,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove214),
       (EN.Certificate.SharedKeys.v25285,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove535)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives0960
end

section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives0992


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 16), (blockIndex 185), ByShape.mark16, ByShape.mark185, ByShape.template73, [
      (EN.Certificate.SharedKeys.v21744,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove216),
      (EN.Certificate.SharedKeys.v25277,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove535)]⟩,
     ⟨(blockIndex 16), (blockIndex 186), ByShape.mark16, ByShape.mark186, ByShape.template73, [
       (EN.Certificate.SharedKeys.v21750,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove214),
       (EN.Certificate.SharedKeys.v25309,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove535)]⟩,
     ⟨(blockIndex 16), (blockIndex 187), ByShape.mark16, ByShape.mark187, ByShape.template73, [
       (EN.Certificate.SharedKeys.v21751,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove214),
       (EN.Certificate.SharedKeys.v25303,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove535)]⟩,
     ⟨(blockIndex 16), (blockIndex 188), ByShape.mark16, ByShape.mark188, ByShape.template73, [
       (EN.Certificate.SharedKeys.v21749,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove214),
       (EN.Certificate.SharedKeys.v25308,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove535)]⟩,
     ⟨(blockIndex 16), (blockIndex 207), ByShape.mark16, ByShape.mark207, ByShape.template76, [
       (EN.Certificate.SharedKeys.v22373,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove238),
       (EN.Certificate.SharedKeys.v25498,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove561)]⟩,
     ⟨(blockIndex 16), (blockIndex 208), ByShape.mark16, ByShape.mark208, ByShape.template76, [
       (EN.Certificate.SharedKeys.v22364,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove238),
       (EN.Certificate.SharedKeys.v25488,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove561)]⟩,
     ⟨(blockIndex 16), (blockIndex 209), ByShape.mark16, ByShape.mark209, ByShape.template76, [
       (EN.Certificate.SharedKeys.v22379,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove238),
       (EN.Certificate.SharedKeys.v25505,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove561)]⟩,
     ⟨(blockIndex 16), (blockIndex 211), ByShape.mark16, ByShape.mark211, ByShape.template76, [
       (EN.Certificate.SharedKeys.v22395,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove238),
       (EN.Certificate.SharedKeys.v25527,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove561)]⟩,
     ⟨(blockIndex 16), (blockIndex 212), ByShape.mark16, ByShape.mark212, ByShape.template76, [
       (EN.Certificate.SharedKeys.v22394,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove238),
       (EN.Certificate.SharedKeys.v25521,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove561)]⟩,
     ⟨(blockIndex 16), (blockIndex 213), ByShape.mark16, ByShape.mark213, ByShape.template76, [
       (EN.Certificate.SharedKeys.v22391,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove238),
       (EN.Certificate.SharedKeys.v25526,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove561)]⟩,
     ⟨(blockIndex 16), (blockIndex 214), ByShape.mark16, ByShape.mark214, ByShape.template76, [
       (EN.Certificate.SharedKeys.v22388,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove238),
       (EN.Certificate.SharedKeys.v25516,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove561)]⟩,
     ⟨(blockIndex 16), (blockIndex 216), ByShape.mark16, ByShape.mark216, ByShape.template77, [
       (EN.Certificate.SharedKeys.v22460,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove239),
       (EN.Certificate.SharedKeys.v25556,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove562)]⟩,
     ⟨(blockIndex 16), (blockIndex 217), ByShape.mark16, ByShape.mark217, ByShape.template77, [
       (EN.Certificate.SharedKeys.v22443,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove239),
       (EN.Certificate.SharedKeys.v25546,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove562)]⟩,
     ⟨(blockIndex 16), (blockIndex 218), ByShape.mark16, ByShape.mark218, ByShape.template77, [
       (EN.Certificate.SharedKeys.v22466,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove239),
       (EN.Certificate.SharedKeys.v25563,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove562)]⟩,
     ⟨(blockIndex 16), (blockIndex 220), ByShape.mark16, ByShape.mark220, ByShape.template77, [
       (EN.Certificate.SharedKeys.v22451,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove239),
       (EN.Certificate.SharedKeys.v25537,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove562)]⟩,
     ⟨(blockIndex 16), (blockIndex 221), ByShape.mark16, ByShape.mark221, ByShape.template77, [
       (EN.Certificate.SharedKeys.v22482,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove239),
       (EN.Certificate.SharedKeys.v25585,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove562)]⟩,
     ⟨(blockIndex 16), (blockIndex 222), ByShape.mark16, ByShape.mark222, ByShape.template77, [
       (EN.Certificate.SharedKeys.v22481,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove239),
       (EN.Certificate.SharedKeys.v25579,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove562)]⟩,
     ⟨(blockIndex 16), (blockIndex 223), ByShape.mark16, ByShape.mark223, ByShape.template77, [
       (EN.Certificate.SharedKeys.v22478,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove239),
       (EN.Certificate.SharedKeys.v25584,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove562)]⟩,
     ⟨(blockIndex 16), (blockIndex 224), ByShape.mark16, ByShape.mark224, ByShape.template77, [
       (EN.Certificate.SharedKeys.v22475,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove239),
       (EN.Certificate.SharedKeys.v25574,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove562)]⟩,
     ⟨(blockIndex 16), (blockIndex 281), ByShape.mark16, ByShape.mark281, ByShape.template80, [
       (EN.Certificate.SharedKeys.v24419,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove317),
       (EN.Certificate.SharedKeys.v25594,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove631)]⟩,
     ⟨(blockIndex 16), (blockIndex 282), ByShape.mark16, ByShape.mark282, ByShape.template80, [
       (EN.Certificate.SharedKeys.v24420,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove318),
       (EN.Certificate.SharedKeys.v25595,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove632)]⟩,
     ⟨(blockIndex 16), (blockIndex 285), ByShape.mark16, ByShape.mark285, ByShape.template80, [
       (EN.Certificate.SharedKeys.v24429,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove317),
       (EN.Certificate.SharedKeys.v25599,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove631)]⟩,
     ⟨(blockIndex 16), (blockIndex 286), ByShape.mark16, ByShape.mark286, ByShape.template80, [
       (EN.Certificate.SharedKeys.v24427,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove317),
       (EN.Certificate.SharedKeys.v25594,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove633)]⟩,
     ⟨(blockIndex 16), (blockIndex 287), ByShape.mark16, ByShape.mark287, ByShape.template80, [
       (EN.Certificate.SharedKeys.v24430,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove317),
       (EN.Certificate.SharedKeys.v25600,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove631)]⟩,
     ⟨(blockIndex 16), (blockIndex 288), ByShape.mark16, ByShape.mark288, ByShape.template80, [
       (EN.Certificate.SharedKeys.v24428,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove318),
       (EN.Certificate.SharedKeys.v25595,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove634)]⟩,
     ⟨(blockIndex 16), (blockIndex 291), ByShape.mark16, ByShape.mark291, ByShape.template81, [
       (EN.Certificate.SharedKeys.v24443,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove319),
       (EN.Certificate.SharedKeys.v25613,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove635)]⟩,
     ⟨(blockIndex 16), (blockIndex 292), ByShape.mark16, ByShape.mark292, ByShape.template81, [
       (EN.Certificate.SharedKeys.v24444,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove320),
       (EN.Certificate.SharedKeys.v25614,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove636)]⟩,
     ⟨(blockIndex 16), (blockIndex 295), ByShape.mark16, ByShape.mark295, ByShape.template81, [
       (EN.Certificate.SharedKeys.v24435,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove319),
       (EN.Certificate.SharedKeys.v25604,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove635)]⟩,
     ⟨(blockIndex 16), (blockIndex 296), ByShape.mark16, ByShape.mark296, ByShape.template81, [
       (EN.Certificate.SharedKeys.v24453,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove319),
       (EN.Certificate.SharedKeys.v25618,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove635)]⟩,
     ⟨(blockIndex 16), (blockIndex 297), ByShape.mark16, ByShape.mark297, ByShape.template81, [
       (EN.Certificate.SharedKeys.v24451,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove319),
       (EN.Certificate.SharedKeys.v25613,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove637)]⟩,
     ⟨(blockIndex 16), (blockIndex 298), ByShape.mark16, ByShape.mark298, ByShape.template81, [
       (EN.Certificate.SharedKeys.v24454,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove319),
       (EN.Certificate.SharedKeys.v25619,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove635)]⟩,
     ⟨(blockIndex 16), (blockIndex 299), ByShape.mark16, ByShape.mark299, ByShape.template81, [
       (EN.Certificate.SharedKeys.v24452,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove320),
       (EN.Certificate.SharedKeys.v25614,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove638)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives0992
end
end

section
section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives1024


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 19), (blockIndex 19), ByShape.mark19, ByShape.mark19, ByShape.template82, [
      (EN.Certificate.SharedKeys.v02430,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 19), (blockIndex 20), ByShape.mark19, ByShape.mark20, ByShape.template83, [
       (EN.Certificate.SharedKeys.v06074,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 19), (blockIndex 21), ByShape.mark19, ByShape.mark21, ByShape.template82, [
       (EN.Certificate.SharedKeys.v02443,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 19), (blockIndex 22), ByShape.mark19, ByShape.mark22, ByShape.template83, [
       (EN.Certificate.SharedKeys.v06093,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 19), (blockIndex 25), ByShape.mark19, ByShape.mark25, ByShape.template82, [
       (EN.Certificate.SharedKeys.v02451,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove6)]⟩,
     ⟨(blockIndex 19), (blockIndex 26), ByShape.mark19, ByShape.mark26, ByShape.template83, [
       (EN.Certificate.SharedKeys.v06099,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 19), (blockIndex 27), ByShape.mark19, ByShape.mark27, ByShape.template82, [
       (EN.Certificate.SharedKeys.v02471,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 19), (blockIndex 28), ByShape.mark19, ByShape.mark28, ByShape.template83, [
       (EN.Certificate.SharedKeys.v06080,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 19), (blockIndex 29), ByShape.mark19, ByShape.mark29, ByShape.template83, [
       (EN.Certificate.SharedKeys.v06086,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 19), (blockIndex 30), ByShape.mark19, ByShape.mark30, ByShape.template82, [
       (EN.Certificate.SharedKeys.v02487,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 19), (blockIndex 31), ByShape.mark19, ByShape.mark31, ByShape.template83, [
       (EN.Certificate.SharedKeys.v06105,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 19), (blockIndex 32), ByShape.mark19, ByShape.mark32, ByShape.template84, [
       (EN.Certificate.SharedKeys.v07300,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 19), (blockIndex 33), ByShape.mark19, ByShape.mark33, ByShape.template84, [
       (EN.Certificate.SharedKeys.v07306,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 19), (blockIndex 35), ByShape.mark19, ByShape.mark35, ByShape.template84, [
       (EN.Certificate.SharedKeys.v07312,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 19), (blockIndex 36), ByShape.mark19, ByShape.mark36, ByShape.template84, [
       (EN.Certificate.SharedKeys.v07312,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove17)]⟩,
     ⟨(blockIndex 19), (blockIndex 37), ByShape.mark19, ByShape.mark37, ByShape.template84, [
       (EN.Certificate.SharedKeys.v07318,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 19), (blockIndex 38), ByShape.mark19, ByShape.mark38, ByShape.template84, [
       (EN.Certificate.SharedKeys.v07318,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove17)]⟩,
     ⟨(blockIndex 19), (blockIndex 39), ByShape.mark19, ByShape.mark39, ByShape.template84, [
       (EN.Certificate.SharedKeys.v07323,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 19), (blockIndex 40), ByShape.mark19, ByShape.mark40, ByShape.template85, [
       (EN.Certificate.SharedKeys.v02429,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 19), (blockIndex 41), ByShape.mark19, ByShape.mark41, ByShape.template86, [
       (EN.Certificate.SharedKeys.v06166,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 19), (blockIndex 42), ByShape.mark19, ByShape.mark42, ByShape.template85, [
       (EN.Certificate.SharedKeys.v02444,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 19), (blockIndex 43), ByShape.mark19, ByShape.mark43, ByShape.template86, [
       (EN.Certificate.SharedKeys.v06091,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 19), (blockIndex 44), ByShape.mark19, ByShape.mark44, ByShape.template85, [
       (EN.Certificate.SharedKeys.v02441,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove3)]⟩,
     ⟨(blockIndex 19), (blockIndex 45), ByShape.mark19, ByShape.mark45, ByShape.template86, [
       (EN.Certificate.SharedKeys.v06179,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 19), (blockIndex 46), ByShape.mark19, ByShape.mark46, ByShape.template85, [
       (EN.Certificate.SharedKeys.v02453,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove7)]⟩,
     ⟨(blockIndex 19), (blockIndex 47), ByShape.mark19, ByShape.mark47, ByShape.template86, [
       (EN.Certificate.SharedKeys.v06172,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 19), (blockIndex 48), ByShape.mark19, ByShape.mark48, ByShape.template85, [
       (EN.Certificate.SharedKeys.v02470,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 19), (blockIndex 49), ByShape.mark19, ByShape.mark49, ByShape.template86, [
       (EN.Certificate.SharedKeys.v06186,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 19), (blockIndex 50), ByShape.mark19, ByShape.mark50, ByShape.template85, [
       (EN.Certificate.SharedKeys.v02486,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 19), (blockIndex 51), ByShape.mark19, ByShape.mark51, ByShape.template86, [
       (EN.Certificate.SharedKeys.v06122,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 19), (blockIndex 52), ByShape.mark19, ByShape.mark52, ByShape.template86, [
       (EN.Certificate.SharedKeys.v06147,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 19), (blockIndex 53), ByShape.mark19, ByShape.mark53, ByShape.template87, [
       (EN.Certificate.SharedKeys.v07328,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove20)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives1024
end

section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives1056


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 19), (blockIndex 54), ByShape.mark19, ByShape.mark54, ByShape.template87, [
      (EN.Certificate.SharedKeys.v07305,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 19), (blockIndex 55), ByShape.mark19, ByShape.mark55, ByShape.template87, [
       (EN.Certificate.SharedKeys.v07340,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 19), (blockIndex 56), ByShape.mark19, ByShape.mark56, ByShape.template87, [
       (EN.Certificate.SharedKeys.v07333,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 19), (blockIndex 57), ByShape.mark19, ByShape.mark57, ByShape.template87, [
       (EN.Certificate.SharedKeys.v07340,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 19), (blockIndex 58), ByShape.mark19, ByShape.mark58, ByShape.template87, [
       (EN.Certificate.SharedKeys.v07353,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 19), (blockIndex 59), ByShape.mark19, ByShape.mark59, ByShape.template87, [
       (EN.Certificate.SharedKeys.v07347,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 19), (blockIndex 60), ByShape.mark19, ByShape.mark60, ByShape.template87, [
       (EN.Certificate.SharedKeys.v07347,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 19), (blockIndex 61), ByShape.mark19, ByShape.mark61, ByShape.template88, [
       (EN.Certificate.SharedKeys.v09617,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 19), (blockIndex 62), ByShape.mark19, ByShape.mark62, ByShape.template88, [
       (EN.Certificate.SharedKeys.v09622,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove25)]⟩,
     ⟨(blockIndex 19), (blockIndex 63), ByShape.mark19, ByShape.mark63, ByShape.template88, [
       (EN.Certificate.SharedKeys.v09629,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 19), (blockIndex 64), ByShape.mark19, ByShape.mark64, ByShape.template88, [
       (EN.Certificate.SharedKeys.v09636,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 19), (blockIndex 65), ByShape.mark19, ByShape.mark65, ByShape.template88, [
       (EN.Certificate.SharedKeys.v09650,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 19), (blockIndex 66), ByShape.mark19, ByShape.mark66, ByShape.template88, [
       (EN.Certificate.SharedKeys.v09643,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 19), (blockIndex 67), ByShape.mark19, ByShape.mark67, ByShape.template88, [
       (EN.Certificate.SharedKeys.v09664,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 19), (blockIndex 68), ByShape.mark19, ByShape.mark68, ByShape.template88, [
       (EN.Certificate.SharedKeys.v09657,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 19), (blockIndex 69), ByShape.mark19, ByShape.mark69, ByShape.template89, [
       (EN.Certificate.SharedKeys.v10056,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 19), (blockIndex 70), ByShape.mark19, ByShape.mark70, ByShape.template89, [
       (EN.Certificate.SharedKeys.v10061,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove27)]⟩,
     ⟨(blockIndex 19), (blockIndex 71), ByShape.mark19, ByShape.mark71, ByShape.template89, [
       (EN.Certificate.SharedKeys.v10075,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 19), (blockIndex 72), ByShape.mark19, ByShape.mark72, ByShape.template89, [
       (EN.Certificate.SharedKeys.v10082,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 19), (blockIndex 73), ByShape.mark19, ByShape.mark73, ByShape.template89, [
       (EN.Certificate.SharedKeys.v10068,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 19), (blockIndex 74), ByShape.mark19, ByShape.mark74, ByShape.template89, [
       (EN.Certificate.SharedKeys.v10096,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 19), (blockIndex 75), ByShape.mark19, ByShape.mark75, ByShape.template89, [
       (EN.Certificate.SharedKeys.v10089,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 19), (blockIndex 76), ByShape.mark19, ByShape.mark76, ByShape.template89, [
       (EN.Certificate.SharedKeys.v10110,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 19), (blockIndex 77), ByShape.mark19, ByShape.mark77, ByShape.template89, [
       (EN.Certificate.SharedKeys.v10103,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 19), (blockIndex 116), ByShape.mark19, ByShape.mark116, ByShape.template90, [
       (EN.Certificate.SharedKeys.v12339,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 19), (blockIndex 117), ByShape.mark19, ByShape.mark117, ByShape.template90, [
       (EN.Certificate.SharedKeys.v12346,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 19), (blockIndex 119), ByShape.mark19, ByShape.mark119, ByShape.template90, [
       (EN.Certificate.SharedKeys.v12349,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 19), (blockIndex 120), ByShape.mark19, ByShape.mark120, ByShape.template90, [
       (EN.Certificate.SharedKeys.v12357,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 19), (blockIndex 121), ByShape.mark19, ByShape.mark121, ByShape.template90, [
       (EN.Certificate.SharedKeys.v12363,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 19), (blockIndex 122), ByShape.mark19, ByShape.mark122, ByShape.template90, [
       (EN.Certificate.SharedKeys.v12370,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 19), (blockIndex 124), ByShape.mark19, ByShape.mark124, ByShape.template91, [
       (EN.Certificate.SharedKeys.v12448,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove38)]⟩,
     ⟨(blockIndex 19), (blockIndex 125), ByShape.mark19, ByShape.mark125, ByShape.template91, [
       (EN.Certificate.SharedKeys.v12454,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove38)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives1056
end

section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives1088


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 19), (blockIndex 127), ByShape.mark19, ByShape.mark127, ByShape.template91, [
      (EN.Certificate.SharedKeys.v12457,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove41)]⟩,
     ⟨(blockIndex 19), (blockIndex 128), ByShape.mark19, ByShape.mark128, ByShape.template91, [
       (EN.Certificate.SharedKeys.v12454,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 19), (blockIndex 129), ByShape.mark19, ByShape.mark129, ByShape.template91, [
       (EN.Certificate.SharedKeys.v12463,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove38)]⟩,
     ⟨(blockIndex 19), (blockIndex 130), ByShape.mark19, ByShape.mark130, ByShape.template91, [
       (EN.Certificate.SharedKeys.v12469,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove38)]⟩,
     ⟨(blockIndex 19), (blockIndex 131), ByShape.mark19, ByShape.mark131, ByShape.template91, [
       (EN.Certificate.SharedKeys.v12469,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 19), (blockIndex 133), ByShape.mark19, ByShape.mark133, ByShape.template92, [
       (EN.Certificate.SharedKeys.v12834,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 19), (blockIndex 134), ByShape.mark19, ByShape.mark134, ByShape.template92, [
       (EN.Certificate.SharedKeys.v12841,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 19), (blockIndex 136), ByShape.mark19, ByShape.mark136, ByShape.template92, [
       (EN.Certificate.SharedKeys.v12847,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 19), (blockIndex 137), ByShape.mark19, ByShape.mark137, ByShape.template92, [
       (EN.Certificate.SharedKeys.v12859,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 19), (blockIndex 138), ByShape.mark19, ByShape.mark138, ByShape.template92, [
       (EN.Certificate.SharedKeys.v12853,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 19), (blockIndex 139), ByShape.mark19, ByShape.mark139, ByShape.template92, [
       (EN.Certificate.SharedKeys.v12872,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 19), (blockIndex 140), ByShape.mark19, ByShape.mark140, ByShape.template92, [
       (EN.Certificate.SharedKeys.v12866,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 19), (blockIndex 142), ByShape.mark19, ByShape.mark142, ByShape.template93, [
       (EN.Certificate.SharedKeys.v13143,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove45)]⟩,
     ⟨(blockIndex 19), (blockIndex 143), ByShape.mark19, ByShape.mark143, ByShape.template93, [
       (EN.Certificate.SharedKeys.v13156,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove45)]⟩,
     ⟨(blockIndex 19), (blockIndex 145), ByShape.mark19, ByShape.mark145, ByShape.template93, [
       (EN.Certificate.SharedKeys.v13162,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove45)]⟩,
     ⟨(blockIndex 19), (blockIndex 146), ByShape.mark19, ByShape.mark146, ByShape.template93, [
       (EN.Certificate.SharedKeys.v13149,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove45)]⟩,
     ⟨(blockIndex 19), (blockIndex 147), ByShape.mark19, ByShape.mark147, ByShape.template93, [
       (EN.Certificate.SharedKeys.v13174,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove45)]⟩,
     ⟨(blockIndex 19), (blockIndex 148), ByShape.mark19, ByShape.mark148, ByShape.template93, [
       (EN.Certificate.SharedKeys.v13168,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove45)]⟩,
     ⟨(blockIndex 19), (blockIndex 149), ByShape.mark19, ByShape.mark149, ByShape.template93, [
       (EN.Certificate.SharedKeys.v13187,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove45)]⟩,
     ⟨(blockIndex 19), (blockIndex 150), ByShape.mark19, ByShape.mark150, ByShape.template93, [
       (EN.Certificate.SharedKeys.v13181,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove45)]⟩,
     ⟨(blockIndex 19), (blockIndex 152), ByShape.mark19, ByShape.mark152, ByShape.template94, [
       (EN.Certificate.SharedKeys.v02428,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 19), (blockIndex 153), ByShape.mark19, ByShape.mark153, ByShape.template95, [
       (EN.Certificate.SharedKeys.v06191,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 19), (blockIndex 154), ByShape.mark19, ByShape.mark154, ByShape.template94, [
       (EN.Certificate.SharedKeys.v02442,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 19), (blockIndex 155), ByShape.mark19, ByShape.mark155, ByShape.template95, [
       (EN.Certificate.SharedKeys.v06177,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 19), (blockIndex 158), ByShape.mark19, ByShape.mark158, ByShape.template94, [
       (EN.Certificate.SharedKeys.v02456,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 19), (blockIndex 159), ByShape.mark19, ByShape.mark159, ByShape.template95, [
       (EN.Certificate.SharedKeys.v06096,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 19), (blockIndex 160), ByShape.mark19, ByShape.mark160, ByShape.template94, [
       (EN.Certificate.SharedKeys.v02469,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 19), (blockIndex 161), ByShape.mark19, ByShape.mark161, ByShape.template95, [
       (EN.Certificate.SharedKeys.v06127,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 19), (blockIndex 162), ByShape.mark19, ByShape.mark162, ByShape.template94, [
       (EN.Certificate.SharedKeys.v02485,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 19), (blockIndex 163), ByShape.mark19, ByShape.mark163, ByShape.template95, [
       (EN.Certificate.SharedKeys.v06197,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 19), (blockIndex 164), ByShape.mark19, ByShape.mark164, ByShape.template95, [
       (EN.Certificate.SharedKeys.v06152,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 19), (blockIndex 165), ByShape.mark19, ByShape.mark165, ByShape.template96, [
       (EN.Certificate.SharedKeys.v07358,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove47)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives1088
end

section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives1120


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 19), (blockIndex 166), ByShape.mark19, ByShape.mark166, ByShape.template96, [
      (EN.Certificate.SharedKeys.v07338,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 19), (blockIndex 168), ByShape.mark19, ByShape.mark168, ByShape.template96, [
       (EN.Certificate.SharedKeys.v07310,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 19), (blockIndex 169), ByShape.mark19, ByShape.mark169, ByShape.template96, [
       (EN.Certificate.SharedKeys.v07363,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove48)]⟩,
     ⟨(blockIndex 19), (blockIndex 170), ByShape.mark19, ByShape.mark170, ByShape.template96, [
       (EN.Certificate.SharedKeys.v07369,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 19), (blockIndex 171), ByShape.mark19, ByShape.mark171, ByShape.template96, [
       (EN.Certificate.SharedKeys.v07381,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 19), (blockIndex 172), ByShape.mark19, ByShape.mark172, ByShape.template96, [
       (EN.Certificate.SharedKeys.v07375,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 19), (blockIndex 173), ByShape.mark19, ByShape.mark173, ByShape.template97, [
       (EN.Certificate.SharedKeys.v12376,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove49)]⟩,
     ⟨(blockIndex 19), (blockIndex 174), ByShape.mark19, ByShape.mark174, ByShape.template97, [
       (EN.Certificate.SharedKeys.v12345,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove49)]⟩,
     ⟨(blockIndex 19), (blockIndex 176), ByShape.mark19, ByShape.mark176, ByShape.template97, [
       (EN.Certificate.SharedKeys.v12381,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove50)]⟩,
     ⟨(blockIndex 19), (blockIndex 177), ByShape.mark19, ByShape.mark177, ByShape.template97, [
       (EN.Certificate.SharedKeys.v12393,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove49)]⟩,
     ⟨(blockIndex 19), (blockIndex 178), ByShape.mark19, ByShape.mark178, ByShape.template97, [
       (EN.Certificate.SharedKeys.v12399,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove49)]⟩,
     ⟨(blockIndex 19), (blockIndex 179), ByShape.mark19, ByShape.mark179, ByShape.template97, [
       (EN.Certificate.SharedKeys.v12387,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove49)]⟩,
     ⟨(blockIndex 19), (blockIndex 180), ByShape.mark19, ByShape.mark180, ByShape.template97, [
       (EN.Certificate.SharedKeys.v12405,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove49)]⟩,
     ⟨(blockIndex 19), (blockIndex 181), ByShape.mark19, ByShape.mark181, ByShape.template98, [
       (EN.Certificate.SharedKeys.v12474,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove51)]⟩,
     ⟨(blockIndex 19), (blockIndex 182), ByShape.mark19, ByShape.mark182, ByShape.template98, [
       (EN.Certificate.SharedKeys.v12453,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove51)]⟩,
     ⟨(blockIndex 19), (blockIndex 184), ByShape.mark19, ByShape.mark184, ByShape.template98, [
       (EN.Certificate.SharedKeys.v12479,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove53)]⟩,
     ⟨(blockIndex 19), (blockIndex 185), ByShape.mark19, ByShape.mark185, ByShape.template98, [
       (EN.Certificate.SharedKeys.v12479,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove54)]⟩,
     ⟨(blockIndex 19), (blockIndex 186), ByShape.mark19, ByShape.mark186, ByShape.template98, [
       (EN.Certificate.SharedKeys.v12490,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove51)]⟩,
     ⟨(blockIndex 19), (blockIndex 187), ByShape.mark19, ByShape.mark187, ByShape.template98, [
       (EN.Certificate.SharedKeys.v12490,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove52)]⟩,
     ⟨(blockIndex 19), (blockIndex 188), ByShape.mark19, ByShape.mark188, ByShape.template98, [
       (EN.Certificate.SharedKeys.v12484,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove51)]⟩,
     ⟨(blockIndex 19), (blockIndex 189), ByShape.mark19, ByShape.mark189, ByShape.template98, [
       (EN.Certificate.SharedKeys.v12495,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove51)]⟩,
     ⟨(blockIndex 19), (blockIndex 190), ByShape.mark19, ByShape.mark190, ByShape.template99, [
       (EN.Certificate.SharedKeys.v09668,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove57)]⟩,
     ⟨(blockIndex 19), (blockIndex 191), ByShape.mark19, ByShape.mark191, ByShape.template99, [
       (EN.Certificate.SharedKeys.v09626,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove57)]⟩,
     ⟨(blockIndex 19), (blockIndex 192), ByShape.mark19, ByShape.mark192, ByShape.template99, [
       (EN.Certificate.SharedKeys.v09674,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove58)]⟩,
     ⟨(blockIndex 19), (blockIndex 193), ByShape.mark19, ByShape.mark193, ByShape.template99, [
       (EN.Certificate.SharedKeys.v09632,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove58)]⟩,
     ⟨(blockIndex 19), (blockIndex 194), ByShape.mark19, ByShape.mark194, ByShape.template99, [
       (EN.Certificate.SharedKeys.v09701,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove57)]⟩,
     ⟨(blockIndex 19), (blockIndex 195), ByShape.mark19, ByShape.mark195, ByShape.template99, [
       (EN.Certificate.SharedKeys.v09687,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove57)]⟩,
     ⟨(blockIndex 19), (blockIndex 196), ByShape.mark19, ByShape.mark196, ByShape.template99, [
       (EN.Certificate.SharedKeys.v09680,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove57)]⟩,
     ⟨(blockIndex 19), (blockIndex 197), ByShape.mark19, ByShape.mark197, ByShape.template99, [
       (EN.Certificate.SharedKeys.v09694,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove57)]⟩,
     ⟨(blockIndex 19), (blockIndex 198), ByShape.mark19, ByShape.mark198, ByShape.template100, [
       (EN.Certificate.SharedKeys.v10140,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove59)]⟩,
     ⟨(blockIndex 19), (blockIndex 199), ByShape.mark19, ByShape.mark199, ByShape.template100, [
       (EN.Certificate.SharedKeys.v10072,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove59)]⟩,
     ⟨(blockIndex 19), (blockIndex 200), ByShape.mark19, ByShape.mark200, ByShape.template100, [
       (EN.Certificate.SharedKeys.v10146,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove60)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives1120
end

section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives1152


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 19), (blockIndex 201), ByShape.mark19, ByShape.mark201, ByShape.template100, [
      (EN.Certificate.SharedKeys.v10078,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 19), (blockIndex 202), ByShape.mark19, ByShape.mark202, ByShape.template100, [
       (EN.Certificate.SharedKeys.v10119,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove59)]⟩,
     ⟨(blockIndex 19), (blockIndex 203), ByShape.mark19, ByShape.mark203, ByShape.template100, [
       (EN.Certificate.SharedKeys.v10173,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove59)]⟩,
     ⟨(blockIndex 19), (blockIndex 204), ByShape.mark19, ByShape.mark204, ByShape.template100, [
       (EN.Certificate.SharedKeys.v10159,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove59)]⟩,
     ⟨(blockIndex 19), (blockIndex 205), ByShape.mark19, ByShape.mark205, ByShape.template100, [
       (EN.Certificate.SharedKeys.v10152,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove59)]⟩,
     ⟨(blockIndex 19), (blockIndex 206), ByShape.mark19, ByShape.mark206, ByShape.template100, [
       (EN.Certificate.SharedKeys.v10166,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove59)]⟩,
     ⟨(blockIndex 19), (blockIndex 207), ByShape.mark19, ByShape.mark207, ByShape.template101, [
       (EN.Certificate.SharedKeys.v12877,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove61)]⟩,
     ⟨(blockIndex 19), (blockIndex 208), ByShape.mark19, ByShape.mark208, ByShape.template101, [
       (EN.Certificate.SharedKeys.v12839,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove61)]⟩,
     ⟨(blockIndex 19), (blockIndex 209), ByShape.mark19, ByShape.mark209, ByShape.template101, [
       (EN.Certificate.SharedKeys.v12890,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove61)]⟩,
     ⟨(blockIndex 19), (blockIndex 210), ByShape.mark19, ByShape.mark210, ByShape.template101, [
       (EN.Certificate.SharedKeys.v12883,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove62)]⟩,
     ⟨(blockIndex 19), (blockIndex 211), ByShape.mark19, ByShape.mark211, ByShape.template101, [
       (EN.Certificate.SharedKeys.v12925,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove61)]⟩,
     ⟨(blockIndex 19), (blockIndex 212), ByShape.mark19, ByShape.mark212, ByShape.template101, [
       (EN.Certificate.SharedKeys.v12911,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove61)]⟩,
     ⟨(blockIndex 19), (blockIndex 213), ByShape.mark19, ByShape.mark213, ByShape.template101, [
       (EN.Certificate.SharedKeys.v12904,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove61)]⟩,
     ⟨(blockIndex 19), (blockIndex 214), ByShape.mark19, ByShape.mark214, ByShape.template101, [
       (EN.Certificate.SharedKeys.v12897,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove61)]⟩,
     ⟨(blockIndex 19), (blockIndex 215), ByShape.mark19, ByShape.mark215, ByShape.template101, [
       (EN.Certificate.SharedKeys.v12918,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove61)]⟩,
     ⟨(blockIndex 19), (blockIndex 216), ByShape.mark19, ByShape.mark216, ByShape.template102, [
       (EN.Certificate.SharedKeys.v13236,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove63)]⟩,
     ⟨(blockIndex 19), (blockIndex 217), ByShape.mark19, ByShape.mark217, ByShape.template102, [
       (EN.Certificate.SharedKeys.v13154,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove63)]⟩,
     ⟨(blockIndex 19), (blockIndex 218), ByShape.mark19, ByShape.mark218, ByShape.template102, [
       (EN.Certificate.SharedKeys.v13249,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove63)]⟩,
     ⟨(blockIndex 19), (blockIndex 219), ByShape.mark19, ByShape.mark219, ByShape.template102, [
       (EN.Certificate.SharedKeys.v13242,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove64)]⟩,
     ⟨(blockIndex 19), (blockIndex 220), ByShape.mark19, ByShape.mark220, ByShape.template102, [
       (EN.Certificate.SharedKeys.v13198,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove63)]⟩,
     ⟨(blockIndex 19), (blockIndex 221), ByShape.mark19, ByShape.mark221, ByShape.template102, [
       (EN.Certificate.SharedKeys.v13284,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove63)]⟩,
     ⟨(blockIndex 19), (blockIndex 222), ByShape.mark19, ByShape.mark222, ByShape.template102, [
       (EN.Certificate.SharedKeys.v13270,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove63)]⟩,
     ⟨(blockIndex 19), (blockIndex 223), ByShape.mark19, ByShape.mark223, ByShape.template102, [
       (EN.Certificate.SharedKeys.v13263,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove63)]⟩,
     ⟨(blockIndex 19), (blockIndex 224), ByShape.mark19, ByShape.mark224, ByShape.template102, [
       (EN.Certificate.SharedKeys.v13256,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove63)]⟩,
     ⟨(blockIndex 19), (blockIndex 225), ByShape.mark19, ByShape.mark225, ByShape.template102, [
       (EN.Certificate.SharedKeys.v13277,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove63)]⟩,
     ⟨(blockIndex 19), (blockIndex 262), ByShape.mark19, ByShape.mark262, ByShape.template103, [
       (EN.Certificate.SharedKeys.v12930,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove73)]⟩,
     ⟨(blockIndex 19), (blockIndex 263), ByShape.mark19, ByShape.mark263, ByShape.template103, [
       (EN.Certificate.SharedKeys.v12888,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove73)]⟩,
     ⟨(blockIndex 19), (blockIndex 265), ByShape.mark19, ByShape.mark265, ByShape.template103, [
       (EN.Certificate.SharedKeys.v12844,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove73)]⟩,
     ⟨(blockIndex 19), (blockIndex 266), ByShape.mark19, ByShape.mark266, ByShape.template103, [
       (EN.Certificate.SharedKeys.v12942,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove73)]⟩,
     ⟨(blockIndex 19), (blockIndex 267), ByShape.mark19, ByShape.mark267, ByShape.template103, [
       (EN.Certificate.SharedKeys.v12955,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove73)]⟩,
     ⟨(blockIndex 19), (blockIndex 268), ByShape.mark19, ByShape.mark268, ByShape.template103, [
       (EN.Certificate.SharedKeys.v12948,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove73)]⟩,
     ⟨(blockIndex 19), (blockIndex 270), ByShape.mark19, ByShape.mark270, ByShape.template103, [
       (EN.Certificate.SharedKeys.v12936,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove73)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives1152
end

section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives1184


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 19), (blockIndex 271), ByShape.mark19, ByShape.mark271, ByShape.template104, [
      (EN.Certificate.SharedKeys.v13289,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove74)]⟩,
     ⟨(blockIndex 19), (blockIndex 272), ByShape.mark19, ByShape.mark272, ByShape.template104, [
       (EN.Certificate.SharedKeys.v13247,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove74)]⟩,
     ⟨(blockIndex 19), (blockIndex 274), ByShape.mark19, ByShape.mark274, ByShape.template104, [
       (EN.Certificate.SharedKeys.v13159,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove74)]⟩,
     ⟨(blockIndex 19), (blockIndex 275), ByShape.mark19, ByShape.mark275, ByShape.template104, [
       (EN.Certificate.SharedKeys.v13203,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove74)]⟩,
     ⟨(blockIndex 19), (blockIndex 276), ByShape.mark19, ByShape.mark276, ByShape.template104, [
       (EN.Certificate.SharedKeys.v13301,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove74)]⟩,
     ⟨(blockIndex 19), (blockIndex 277), ByShape.mark19, ByShape.mark277, ByShape.template104, [
       (EN.Certificate.SharedKeys.v13314,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove74)]⟩,
     ⟨(blockIndex 19), (blockIndex 278), ByShape.mark19, ByShape.mark278, ByShape.template104, [
       (EN.Certificate.SharedKeys.v13307,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove74)]⟩,
     ⟨(blockIndex 19), (blockIndex 280), ByShape.mark19, ByShape.mark280, ByShape.template104, [
       (EN.Certificate.SharedKeys.v13295,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove74)]⟩,
     ⟨(blockIndex 19), (blockIndex 281), ByShape.mark19, ByShape.mark281, ByShape.template105, [
       (EN.Certificate.SharedKeys.v14494,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove75)]⟩,
     ⟨(blockIndex 19), (blockIndex 282), ByShape.mark19, ByShape.mark282, ByShape.template105, [
       (EN.Certificate.SharedKeys.v14499,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove76)]⟩,
     ⟨(blockIndex 19), (blockIndex 284), ByShape.mark19, ByShape.mark284, ByShape.template105, [
       (EN.Certificate.SharedKeys.v14503,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove78)]⟩,
     ⟨(blockIndex 19), (blockIndex 285), ByShape.mark19, ByShape.mark285, ByShape.template105, [
       (EN.Certificate.SharedKeys.v14523,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove75)]⟩,
     ⟨(blockIndex 19), (blockIndex 286), ByShape.mark19, ByShape.mark286, ByShape.template105, [
       (EN.Certificate.SharedKeys.v14510,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove75)]⟩,
     ⟨(blockIndex 19), (blockIndex 287), ByShape.mark19, ByShape.mark287, ByShape.template105, [
       (EN.Certificate.SharedKeys.v14529,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove75)]⟩,
     ⟨(blockIndex 19), (blockIndex 288), ByShape.mark19, ByShape.mark288, ByShape.template105, [
       (EN.Certificate.SharedKeys.v14514,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove80)]⟩,
     ⟨(blockIndex 19), (blockIndex 290), ByShape.mark19, ByShape.mark290, ByShape.template105, [
       (EN.Certificate.SharedKeys.v14517,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove82)]⟩,
     ⟨(blockIndex 19), (blockIndex 291), ByShape.mark19, ByShape.mark291, ByShape.template106, [
       (EN.Certificate.SharedKeys.v14555,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove83)]⟩,
     ⟨(blockIndex 19), (blockIndex 292), ByShape.mark19, ByShape.mark292, ByShape.template106, [
       (EN.Certificate.SharedKeys.v14560,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove84)]⟩,
     ⟨(blockIndex 19), (blockIndex 294), ByShape.mark19, ByShape.mark294, ByShape.template106, [
       (EN.Certificate.SharedKeys.v14564,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove86)]⟩,
     ⟨(blockIndex 19), (blockIndex 295), ByShape.mark19, ByShape.mark295, ByShape.template106, [
       (EN.Certificate.SharedKeys.v14545,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove83)]⟩,
     ⟨(blockIndex 19), (blockIndex 296), ByShape.mark19, ByShape.mark296, ByShape.template106, [
       (EN.Certificate.SharedKeys.v14584,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove83)]⟩,
     ⟨(blockIndex 19), (blockIndex 297), ByShape.mark19, ByShape.mark297, ByShape.template106, [
       (EN.Certificate.SharedKeys.v14571,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove83)]⟩,
     ⟨(blockIndex 19), (blockIndex 298), ByShape.mark19, ByShape.mark298, ByShape.template106, [
       (EN.Certificate.SharedKeys.v14590,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove83)]⟩,
     ⟨(blockIndex 19), (blockIndex 299), ByShape.mark19, ByShape.mark299, ByShape.template106, [
       (EN.Certificate.SharedKeys.v14575,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove88)]⟩,
     ⟨(blockIndex 19), (blockIndex 301), ByShape.mark19, ByShape.mark301, ByShape.template106, [
       (EN.Certificate.SharedKeys.v14578,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove90)]⟩,
     ⟨(blockIndex 20), (blockIndex 20), ByShape.mark20, ByShape.mark20, ByShape.template107, [
       (EN.Certificate.SharedKeys.v16527,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove96),
       (EN.Certificate.SharedKeys.v25138,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove414)]⟩,
     ⟨(blockIndex 20), (blockIndex 21), ByShape.mark20, ByShape.mark21, ByShape.template108, [
       (EN.Certificate.SharedKeys.v06093,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 20), (blockIndex 22), ByShape.mark20, ByShape.mark22, ByShape.template107, [
       (EN.Certificate.SharedKeys.v16530,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove96),
       (EN.Certificate.SharedKeys.v25139,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove413)]⟩,
     ⟨(blockIndex 20), (blockIndex 25), ByShape.mark20, ByShape.mark25, ByShape.template108, [
       (EN.Certificate.SharedKeys.v06099,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 20), (blockIndex 26), ByShape.mark20, ByShape.mark26, ByShape.template107, [
       (EN.Certificate.SharedKeys.v16531,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove96),
       (EN.Certificate.SharedKeys.v25140,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove413)]⟩,
     ⟨(blockIndex 20), (blockIndex 27), ByShape.mark20, ByShape.mark27, ByShape.template108, [
       (EN.Certificate.SharedKeys.v06080,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 20), (blockIndex 28), ByShape.mark20, ByShape.mark28, ByShape.template107, [
       (EN.Certificate.SharedKeys.v16528,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove96),
       (EN.Certificate.SharedKeys.v25140,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove414)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives1184
end

section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives1216


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 20), (blockIndex 29), ByShape.mark20, ByShape.mark29, ByShape.template107, [
      (EN.Certificate.SharedKeys.v16529,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove97),
      (EN.Certificate.SharedKeys.v25139,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove415)]⟩,
     ⟨(blockIndex 20), (blockIndex 30), ByShape.mark20, ByShape.mark30, ByShape.template108, [
       (EN.Certificate.SharedKeys.v06105,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 20), (blockIndex 31), ByShape.mark20, ByShape.mark31, ByShape.template107, [
       (EN.Certificate.SharedKeys.v16532,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove96),
       (EN.Certificate.SharedKeys.v25141,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove413)]⟩,
     ⟨(blockIndex 20), (blockIndex 32), ByShape.mark20, ByShape.mark32, ByShape.template109, [
       (EN.Certificate.SharedKeys.v17296,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove98),
       (EN.Certificate.SharedKeys.v25192,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove416)]⟩,
     ⟨(blockIndex 20), (blockIndex 33), ByShape.mark20, ByShape.mark33, ByShape.template109, [
       (EN.Certificate.SharedKeys.v17299,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove98),
       (EN.Certificate.SharedKeys.v25193,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove416)]⟩,
     ⟨(blockIndex 20), (blockIndex 35), ByShape.mark20, ByShape.mark35, ByShape.template109, [
       (EN.Certificate.SharedKeys.v17300,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove98),
       (EN.Certificate.SharedKeys.v25195,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove416)]⟩,
     ⟨(blockIndex 20), (blockIndex 36), ByShape.mark20, ByShape.mark36, ByShape.template109, [
       (EN.Certificate.SharedKeys.v17300,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove99),
       (EN.Certificate.SharedKeys.v25194,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove416)]⟩,
     ⟨(blockIndex 20), (blockIndex 37), ByShape.mark20, ByShape.mark37, ByShape.template109, [
       (EN.Certificate.SharedKeys.v17297,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove98),
       (EN.Certificate.SharedKeys.v25198,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove416)]⟩,
     ⟨(blockIndex 20), (blockIndex 38), ByShape.mark20, ByShape.mark38, ByShape.template109, [
       (EN.Certificate.SharedKeys.v17297,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove99),
       (EN.Certificate.SharedKeys.v25196,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove416)]⟩,
     ⟨(blockIndex 20), (blockIndex 39), ByShape.mark20, ByShape.mark39, ByShape.template109, [
       (EN.Certificate.SharedKeys.v17301,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove98),
       (EN.Certificate.SharedKeys.v25199,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove416)]⟩,
     ⟨(blockIndex 20), (blockIndex 40), ByShape.mark20, ByShape.mark40, ByShape.template110, [
       (EN.Certificate.SharedKeys.v06072,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove15)]⟩,
     ⟨(blockIndex 20), (blockIndex 41), ByShape.mark20, ByShape.mark41, ByShape.template111, [
       (EN.Certificate.SharedKeys.v18386,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove109),
       (EN.Certificate.SharedKeys.v27419,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove422)]⟩,
     ⟨(blockIndex 20), (blockIndex 43), ByShape.mark20, ByShape.mark43, ByShape.template111, [
       (EN.Certificate.SharedKeys.v18389,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove109),
       (EN.Certificate.SharedKeys.v27420,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove422)]⟩,
     ⟨(blockIndex 20), (blockIndex 44), ByShape.mark20, ByShape.mark44, ByShape.template110, [
       (EN.Certificate.SharedKeys.v06090,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove15)]⟩,
     ⟨(blockIndex 20), (blockIndex 45), ByShape.mark20, ByShape.mark45, ByShape.template111, [
       (EN.Certificate.SharedKeys.v18392,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove109),
       (EN.Certificate.SharedKeys.v27421,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove422)]⟩,
     ⟨(blockIndex 20), (blockIndex 46), ByShape.mark20, ByShape.mark46, ByShape.template110, [
       (EN.Certificate.SharedKeys.v06097,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove15)]⟩,
     ⟨(blockIndex 20), (blockIndex 47), ByShape.mark20, ByShape.mark47, ByShape.template111, [
       (EN.Certificate.SharedKeys.v18393,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove109),
       (EN.Certificate.SharedKeys.v27422,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove422)]⟩,
     ⟨(blockIndex 20), (blockIndex 48), ByShape.mark20, ByShape.mark48, ByShape.template110, [
       (EN.Certificate.SharedKeys.v06078,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove15)]⟩,
     ⟨(blockIndex 20), (blockIndex 49), ByShape.mark20, ByShape.mark49, ByShape.template111, [
       (EN.Certificate.SharedKeys.v18387,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove109),
       (EN.Certificate.SharedKeys.v27424,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove422)]⟩,
     ⟨(blockIndex 20), (blockIndex 50), ByShape.mark20, ByShape.mark50, ByShape.template110, [
       (EN.Certificate.SharedKeys.v06103,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove15)]⟩,
     ⟨(blockIndex 20), (blockIndex 51), ByShape.mark20, ByShape.mark51, ByShape.template111, [
       (EN.Certificate.SharedKeys.v18390,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove109),
       (EN.Certificate.SharedKeys.v27426,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove422)]⟩,
     ⟨(blockIndex 20), (blockIndex 52), ByShape.mark20, ByShape.mark52, ByShape.template111, [
       (EN.Certificate.SharedKeys.v18391,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove109),
       (EN.Certificate.SharedKeys.v27425,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove422)]⟩,
     ⟨(blockIndex 20), (blockIndex 53), ByShape.mark20, ByShape.mark53, ByShape.template112, [
       (EN.Certificate.SharedKeys.v19404,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove111),
       (EN.Certificate.SharedKeys.v27555,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove424)]⟩,
     ⟨(blockIndex 20), (blockIndex 54), ByShape.mark20, ByShape.mark54, ByShape.template112, [
       (EN.Certificate.SharedKeys.v19407,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove111),
       (EN.Certificate.SharedKeys.v27556,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove424)]⟩,
     ⟨(blockIndex 20), (blockIndex 55), ByShape.mark20, ByShape.mark55, ByShape.template112, [
       (EN.Certificate.SharedKeys.v19408,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove111),
       (EN.Certificate.SharedKeys.v27558,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove424)]⟩,
     ⟨(blockIndex 20), (blockIndex 56), ByShape.mark20, ByShape.mark56, ByShape.template112, [
       (EN.Certificate.SharedKeys.v19409,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove111),
       (EN.Certificate.SharedKeys.v27559,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove424)]⟩,
     ⟨(blockIndex 20), (blockIndex 57), ByShape.mark20, ByShape.mark57, ByShape.template112, [
       (EN.Certificate.SharedKeys.v19408,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove112),
       (EN.Certificate.SharedKeys.v27557,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove424)]⟩,
     ⟨(blockIndex 20), (blockIndex 58), ByShape.mark20, ByShape.mark58, ByShape.template112, [
       (EN.Certificate.SharedKeys.v19405,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove111),
       (EN.Certificate.SharedKeys.v27561,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove424)]⟩,
     ⟨(blockIndex 20), (blockIndex 59), ByShape.mark20, ByShape.mark59, ByShape.template112, [
       (EN.Certificate.SharedKeys.v19410,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove111),
       (EN.Certificate.SharedKeys.v27563,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove424)]⟩,
     ⟨(blockIndex 20), (blockIndex 60), ByShape.mark20, ByShape.mark60, ByShape.template112, [
       (EN.Certificate.SharedKeys.v19410,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove112),
       (EN.Certificate.SharedKeys.v27562,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove424)]⟩,
     ⟨(blockIndex 20), (blockIndex 61), ByShape.mark20, ByShape.mark61, ByShape.template113, [
       (EN.Certificate.SharedKeys.v18633,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove124),
       (EN.Certificate.SharedKeys.v28281,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove432)]⟩,
     ⟨(blockIndex 20), (blockIndex 62), ByShape.mark20, ByShape.mark62, ByShape.template113, [
       (EN.Certificate.SharedKeys.v18637,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove124),
       (EN.Certificate.SharedKeys.v28282,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove431)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives1216
end

section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives1248


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 20), (blockIndex 63), ByShape.mark20, ByShape.mark63, ByShape.template113, [
      (EN.Certificate.SharedKeys.v18638,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove124),
      (EN.Certificate.SharedKeys.v28283,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove431)]⟩,
     ⟨(blockIndex 20), (blockIndex 64), ByShape.mark20, ByShape.mark64, ByShape.template113, [
       (EN.Certificate.SharedKeys.v18639,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove124),
       (EN.Certificate.SharedKeys.v28284,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove431)]⟩,
     ⟨(blockIndex 20), (blockIndex 65), ByShape.mark20, ByShape.mark65, ByShape.template113, [
       (EN.Certificate.SharedKeys.v18635,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove124),
       (EN.Certificate.SharedKeys.v28284,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove432)]⟩,
     ⟨(blockIndex 20), (blockIndex 66), ByShape.mark20, ByShape.mark66, ByShape.template113, [
       (EN.Certificate.SharedKeys.v18634,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove124),
       (EN.Certificate.SharedKeys.v28282,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove432)]⟩,
     ⟨(blockIndex 20), (blockIndex 67), ByShape.mark20, ByShape.mark67, ByShape.template113, [
       (EN.Certificate.SharedKeys.v18640,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove124),
       (EN.Certificate.SharedKeys.v28286,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove431)]⟩,
     ⟨(blockIndex 20), (blockIndex 68), ByShape.mark20, ByShape.mark68, ByShape.template113, [
       (EN.Certificate.SharedKeys.v18641,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove124),
       (EN.Certificate.SharedKeys.v28285,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove432)]⟩,
     ⟨(blockIndex 20), (blockIndex 69), ByShape.mark20, ByShape.mark69, ByShape.template114, [
       (EN.Certificate.SharedKeys.v19550,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove127),
       (EN.Certificate.SharedKeys.v28367,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove434)]⟩,
     ⟨(blockIndex 20), (blockIndex 70), ByShape.mark20, ByShape.mark70, ByShape.template114, [
       (EN.Certificate.SharedKeys.v19554,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove127),
       (EN.Certificate.SharedKeys.v28368,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove434)]⟩,
     ⟨(blockIndex 20), (blockIndex 71), ByShape.mark20, ByShape.mark71, ByShape.template114, [
       (EN.Certificate.SharedKeys.v19556,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove127),
       (EN.Certificate.SharedKeys.v28370,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove434)]⟩,
     ⟨(blockIndex 20), (blockIndex 72), ByShape.mark20, ByShape.mark72, ByShape.template114, [
       (EN.Certificate.SharedKeys.v19557,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove127),
       (EN.Certificate.SharedKeys.v28371,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove434)]⟩,
     ⟨(blockIndex 20), (blockIndex 73), ByShape.mark20, ByShape.mark73, ByShape.template114, [
       (EN.Certificate.SharedKeys.v19555,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove127),
       (EN.Certificate.SharedKeys.v28369,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove434)]⟩,
     ⟨(blockIndex 20), (blockIndex 74), ByShape.mark20, ByShape.mark74, ByShape.template114, [
       (EN.Certificate.SharedKeys.v19552,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove127),
       (EN.Certificate.SharedKeys.v28374,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove434)]⟩,
     ⟨(blockIndex 20), (blockIndex 75), ByShape.mark20, ByShape.mark75, ByShape.template114, [
       (EN.Certificate.SharedKeys.v19551,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove127),
       (EN.Certificate.SharedKeys.v28372,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove434)]⟩,
     ⟨(blockIndex 20), (blockIndex 76), ByShape.mark20, ByShape.mark76, ByShape.template114, [
       (EN.Certificate.SharedKeys.v19559,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove127),
       (EN.Certificate.SharedKeys.v28376,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove434)]⟩,
     ⟨(blockIndex 20), (blockIndex 77), ByShape.mark20, ByShape.mark77, ByShape.template114, [
       (EN.Certificate.SharedKeys.v19558,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove127),
       (EN.Certificate.SharedKeys.v28375,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove434)]⟩,
     ⟨(blockIndex 20), (blockIndex 116), ByShape.mark20, ByShape.mark116, ByShape.template115, [
       (EN.Certificate.SharedKeys.v22678,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove156),
       (EN.Certificate.SharedKeys.v31310,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove461)]⟩,
     ⟨(blockIndex 20), (blockIndex 117), ByShape.mark20, ByShape.mark117, ByShape.template115, [
       (EN.Certificate.SharedKeys.v22681,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove156),
       (EN.Certificate.SharedKeys.v31313,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove461)]⟩,
     ⟨(blockIndex 20), (blockIndex 119), ByShape.mark20, ByShape.mark119, ByShape.template115, [
       (EN.Certificate.SharedKeys.v22682,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove156),
       (EN.Certificate.SharedKeys.v31314,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove461)]⟩,
     ⟨(blockIndex 20), (blockIndex 120), ByShape.mark20, ByShape.mark120, ByShape.template115, [
       (EN.Certificate.SharedKeys.v22679,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove156),
       (EN.Certificate.SharedKeys.v31312,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove461)]⟩,
     ⟨(blockIndex 20), (blockIndex 121), ByShape.mark20, ByShape.mark121, ByShape.template115, [
       (EN.Certificate.SharedKeys.v22683,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove156),
       (EN.Certificate.SharedKeys.v31317,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove461)]⟩,
     ⟨(blockIndex 20), (blockIndex 122), ByShape.mark20, ByShape.mark122, ByShape.template115, [
       (EN.Certificate.SharedKeys.v22684,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove156),
       (EN.Certificate.SharedKeys.v31315,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove461)]⟩,
     ⟨(blockIndex 20), (blockIndex 124), ByShape.mark20, ByShape.mark124, ByShape.template116, [
       (EN.Certificate.SharedKeys.v23217,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove159),
       (EN.Certificate.SharedKeys.v31650,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove463)]⟩,
     ⟨(blockIndex 20), (blockIndex 125), ByShape.mark20, ByShape.mark125, ByShape.template116, [
       (EN.Certificate.SharedKeys.v23220,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove159),
       (EN.Certificate.SharedKeys.v31654,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove463)]⟩,
     ⟨(blockIndex 20), (blockIndex 127), ByShape.mark20, ByShape.mark127, ByShape.template116, [
       (EN.Certificate.SharedKeys.v23221,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove159),
       (EN.Certificate.SharedKeys.v31655,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove463)]⟩,
     ⟨(blockIndex 20), (blockIndex 128), ByShape.mark20, ByShape.mark128, ByShape.template116, [
       (EN.Certificate.SharedKeys.v23220,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove161),
       (EN.Certificate.SharedKeys.v31653,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove463)]⟩,
     ⟨(blockIndex 20), (blockIndex 129), ByShape.mark20, ByShape.mark129, ByShape.template116, [
       (EN.Certificate.SharedKeys.v23218,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove159),
       (EN.Certificate.SharedKeys.v31652,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove463)]⟩,
     ⟨(blockIndex 20), (blockIndex 130), ByShape.mark20, ByShape.mark130, ByShape.template116, [
       (EN.Certificate.SharedKeys.v23222,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove159),
       (EN.Certificate.SharedKeys.v31658,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove463)]⟩,
     ⟨(blockIndex 20), (blockIndex 131), ByShape.mark20, ByShape.mark131, ByShape.template116, [
       (EN.Certificate.SharedKeys.v23222,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove160),
       (EN.Certificate.SharedKeys.v31656,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove463)]⟩,
     ⟨(blockIndex 20), (blockIndex 133), ByShape.mark20, ByShape.mark133, ByShape.template117, [
       (EN.Certificate.SharedKeys.v22916,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v31349,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove467)]⟩,
     ⟨(blockIndex 20), (blockIndex 134), ByShape.mark20, ByShape.mark134, ByShape.template117, [
       (EN.Certificate.SharedKeys.v22920,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v31353,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove467)]⟩,
     ⟨(blockIndex 20), (blockIndex 136), ByShape.mark20, ByShape.mark136, ByShape.template117, [
       (EN.Certificate.SharedKeys.v22921,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v31354,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove467)]⟩,
     ⟨(blockIndex 20), (blockIndex 137), ByShape.mark20, ByShape.mark137, ByShape.template117, [
       (EN.Certificate.SharedKeys.v22918,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v31352,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove467)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives1248
end
end

section
section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives1280


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 20), (blockIndex 138), ByShape.mark20, ByShape.mark138, ByShape.template117, [
      (EN.Certificate.SharedKeys.v22917,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove170),
      (EN.Certificate.SharedKeys.v31350,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove467)]⟩,
     ⟨(blockIndex 20), (blockIndex 139), ByShape.mark20, ByShape.mark139, ByShape.template117, [
       (EN.Certificate.SharedKeys.v22922,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v31357,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove467)]⟩,
     ⟨(blockIndex 20), (blockIndex 140), ByShape.mark20, ByShape.mark140, ByShape.template117, [
       (EN.Certificate.SharedKeys.v22923,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v31355,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove467)]⟩,
     ⟨(blockIndex 20), (blockIndex 142), ByShape.mark20, ByShape.mark142, ByShape.template118, [
       (EN.Certificate.SharedKeys.v23280,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove173),
       (EN.Certificate.SharedKeys.v31698,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove470)]⟩,
     ⟨(blockIndex 20), (blockIndex 143), ByShape.mark20, ByShape.mark143, ByShape.template118, [
       (EN.Certificate.SharedKeys.v23285,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove173),
       (EN.Certificate.SharedKeys.v31703,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove470)]⟩,
     ⟨(blockIndex 20), (blockIndex 145), ByShape.mark20, ByShape.mark145, ByShape.template118, [
       (EN.Certificate.SharedKeys.v23286,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove173),
       (EN.Certificate.SharedKeys.v31704,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove470)]⟩,
     ⟨(blockIndex 20), (blockIndex 146), ByShape.mark20, ByShape.mark146, ByShape.template118, [
       (EN.Certificate.SharedKeys.v23284,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove173),
       (EN.Certificate.SharedKeys.v31702,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove470)]⟩,
     ⟨(blockIndex 20), (blockIndex 147), ByShape.mark20, ByShape.mark147, ByShape.template118, [
       (EN.Certificate.SharedKeys.v23282,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove173),
       (EN.Certificate.SharedKeys.v31701,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove470)]⟩,
     ⟨(blockIndex 20), (blockIndex 148), ByShape.mark20, ByShape.mark148, ByShape.template118, [
       (EN.Certificate.SharedKeys.v23281,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove173),
       (EN.Certificate.SharedKeys.v31699,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove470)]⟩,
     ⟨(blockIndex 20), (blockIndex 149), ByShape.mark20, ByShape.mark149, ByShape.template118, [
       (EN.Certificate.SharedKeys.v23288,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove173),
       (EN.Certificate.SharedKeys.v31707,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove470)]⟩,
     ⟨(blockIndex 20), (blockIndex 150), ByShape.mark20, ByShape.mark150, ByShape.template118, [
       (EN.Certificate.SharedKeys.v23287,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove173),
       (EN.Certificate.SharedKeys.v31705,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove470)]⟩,
     ⟨(blockIndex 20), (blockIndex 152), ByShape.mark20, ByShape.mark152, ByShape.template119, [
       (EN.Certificate.SharedKeys.v06071,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 20), (blockIndex 153), ByShape.mark20, ByShape.mark153, ByShape.template120, [
       (EN.Certificate.SharedKeys.v21771,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove208),
       (EN.Certificate.SharedKeys.v32057,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove524)]⟩,
     ⟨(blockIndex 20), (blockIndex 154), ByShape.mark20, ByShape.mark154, ByShape.template119, [
       (EN.Certificate.SharedKeys.v06089,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 20), (blockIndex 155), ByShape.mark20, ByShape.mark155, ByShape.template120, [
       (EN.Certificate.SharedKeys.v21775,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove208),
       (EN.Certificate.SharedKeys.v32062,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove524)]⟩,
     ⟨(blockIndex 20), (blockIndex 159), ByShape.mark20, ByShape.mark159, ByShape.template120, [
       (EN.Certificate.SharedKeys.v21773,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove208),
       (EN.Certificate.SharedKeys.v32063,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove525)]⟩,
     ⟨(blockIndex 20), (blockIndex 160), ByShape.mark20, ByShape.mark160, ByShape.template119, [
       (EN.Certificate.SharedKeys.v06077,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 20), (blockIndex 161), ByShape.mark20, ByShape.mark161, ByShape.template120, [
       (EN.Certificate.SharedKeys.v21767,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove208),
       (EN.Certificate.SharedKeys.v32058,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove524)]⟩,
     ⟨(blockIndex 20), (blockIndex 162), ByShape.mark20, ByShape.mark162, ByShape.template119, [
       (EN.Certificate.SharedKeys.v06102,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 20), (blockIndex 163), ByShape.mark20, ByShape.mark163, ByShape.template120, [
       (EN.Certificate.SharedKeys.v21776,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove208),
       (EN.Certificate.SharedKeys.v32064,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove524)]⟩,
     ⟨(blockIndex 20), (blockIndex 164), ByShape.mark20, ByShape.mark164, ByShape.template120, [
       (EN.Certificate.SharedKeys.v21774,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove208),
       (EN.Certificate.SharedKeys.v32060,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove524)]⟩,
     ⟨(blockIndex 20), (blockIndex 165), ByShape.mark20, ByShape.mark165, ByShape.template121, [
       (EN.Certificate.SharedKeys.v24175,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove210),
       (EN.Certificate.SharedKeys.v32524,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove526)]⟩,
     ⟨(blockIndex 20), (blockIndex 166), ByShape.mark20, ByShape.mark166, ByShape.template121, [
       (EN.Certificate.SharedKeys.v24179,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove210),
       (EN.Certificate.SharedKeys.v32530,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove526)]⟩,
     ⟨(blockIndex 20), (blockIndex 168), ByShape.mark20, ByShape.mark168, ByShape.template121, [
       (EN.Certificate.SharedKeys.v24178,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove210),
       (EN.Certificate.SharedKeys.v32531,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove526)]⟩,
     ⟨(blockIndex 20), (blockIndex 169), ByShape.mark20, ByShape.mark169, ByShape.template121, [
       (EN.Certificate.SharedKeys.v24180,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove210),
       (EN.Certificate.SharedKeys.v32527,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove526)]⟩,
     ⟨(blockIndex 20), (blockIndex 170), ByShape.mark20, ByShape.mark170, ByShape.template121, [
       (EN.Certificate.SharedKeys.v24176,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove210),
       (EN.Certificate.SharedKeys.v32525,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove526)]⟩,
     ⟨(blockIndex 20), (blockIndex 171), ByShape.mark20, ByShape.mark171, ByShape.template121, [
       (EN.Certificate.SharedKeys.v24182,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove210),
       (EN.Certificate.SharedKeys.v32532,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove526)]⟩,
     ⟨(blockIndex 20), (blockIndex 172), ByShape.mark20, ByShape.mark172, ByShape.template121, [
       (EN.Certificate.SharedKeys.v24181,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove210),
       (EN.Certificate.SharedKeys.v32528,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove526)]⟩,
     ⟨(blockIndex 20), (blockIndex 173), ByShape.mark20, ByShape.mark173, ByShape.template122, [
       (EN.Certificate.SharedKeys.v22116,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove217),
       (EN.Certificate.SharedKeys.v32091,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove536)]⟩,
     ⟨(blockIndex 20), (blockIndex 174), ByShape.mark20, ByShape.mark174, ByShape.template122, [
       (EN.Certificate.SharedKeys.v22121,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove217),
       (EN.Certificate.SharedKeys.v32096,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove536)]⟩,
     ⟨(blockIndex 20), (blockIndex 176), ByShape.mark20, ByShape.mark176, ByShape.template122, [
       (EN.Certificate.SharedKeys.v22119,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove217),
       (EN.Certificate.SharedKeys.v32097,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove536)]⟩,
     ⟨(blockIndex 20), (blockIndex 177), ByShape.mark20, ByShape.mark177, ByShape.template122, [
       (EN.Certificate.SharedKeys.v22109,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove217),
       (EN.Certificate.SharedKeys.v32092,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove536)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives1280
end

section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives1312


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 20), (blockIndex 178), ByShape.mark20, ByShape.mark178, ByShape.template122, [
      (EN.Certificate.SharedKeys.v22117,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove217),
      (EN.Certificate.SharedKeys.v32083,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove536)]⟩,
     ⟨(blockIndex 20), (blockIndex 179), ByShape.mark20, ByShape.mark179, ByShape.template122, [
       (EN.Certificate.SharedKeys.v22122,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove217),
       (EN.Certificate.SharedKeys.v32098,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove536)]⟩,
     ⟨(blockIndex 20), (blockIndex 180), ByShape.mark20, ByShape.mark180, ByShape.template122, [
       (EN.Certificate.SharedKeys.v22120,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove217),
       (EN.Certificate.SharedKeys.v32094,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove536)]⟩,
     ⟨(blockIndex 20), (blockIndex 181), ByShape.mark20, ByShape.mark181, ByShape.template123, [
       (EN.Certificate.SharedKeys.v24293,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove219),
       (EN.Certificate.SharedKeys.v32559,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove539)]⟩,
     ⟨(blockIndex 20), (blockIndex 182), ByShape.mark20, ByShape.mark182, ByShape.template123, [
       (EN.Certificate.SharedKeys.v24296,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove219),
       (EN.Certificate.SharedKeys.v32565,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove539)]⟩,
     ⟨(blockIndex 20), (blockIndex 184), ByShape.mark20, ByShape.mark184, ByShape.template123, [
       (EN.Certificate.SharedKeys.v24297,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove219),
       (EN.Certificate.SharedKeys.v32566,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove539)]⟩,
     ⟨(blockIndex 20), (blockIndex 185), ByShape.mark20, ByShape.mark185, ByShape.template123, [
       (EN.Certificate.SharedKeys.v24297,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove220),
       (EN.Certificate.SharedKeys.v32562,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove539)]⟩,
     ⟨(blockIndex 20), (blockIndex 186), ByShape.mark20, ByShape.mark186, ByShape.template123, [
       (EN.Certificate.SharedKeys.v24294,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove219),
       (EN.Certificate.SharedKeys.v32560,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove539)]⟩,
     ⟨(blockIndex 20), (blockIndex 187), ByShape.mark20, ByShape.mark187, ByShape.template123, [
       (EN.Certificate.SharedKeys.v24294,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove220),
       (EN.Certificate.SharedKeys.v32553,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove539)]⟩,
     ⟨(blockIndex 20), (blockIndex 188), ByShape.mark20, ByShape.mark188, ByShape.template123, [
       (EN.Certificate.SharedKeys.v24298,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove219),
       (EN.Certificate.SharedKeys.v32567,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove539)]⟩,
     ⟨(blockIndex 20), (blockIndex 189), ByShape.mark20, ByShape.mark189, ByShape.template123, [
       (EN.Certificate.SharedKeys.v24299,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove219),
       (EN.Certificate.SharedKeys.v32563,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove539)]⟩,
     ⟨(blockIndex 20), (blockIndex 190), ByShape.mark20, ByShape.mark190, ByShape.template124, [
       (EN.Certificate.SharedKeys.v25738,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove233),
       (EN.Certificate.SharedKeys.v32614,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove555)]⟩,
     ⟨(blockIndex 20), (blockIndex 191), ByShape.mark20, ByShape.mark191, ByShape.template124, [
       (EN.Certificate.SharedKeys.v25741,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove233),
       (EN.Certificate.SharedKeys.v32617,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove555)]⟩,
     ⟨(blockIndex 20), (blockIndex 192), ByShape.mark20, ByShape.mark192, ByShape.template124, [
       (EN.Certificate.SharedKeys.v25745,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove233),
       (EN.Certificate.SharedKeys.v32618,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove555)]⟩,
     ⟨(blockIndex 20), (blockIndex 193), ByShape.mark20, ByShape.mark193, ByShape.template124, [
       (EN.Certificate.SharedKeys.v25744,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove233),
       (EN.Certificate.SharedKeys.v32619,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove555)]⟩,
     ⟨(blockIndex 20), (blockIndex 194), ByShape.mark20, ByShape.mark194, ByShape.template124, [
       (EN.Certificate.SharedKeys.v25739,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove233),
       (EN.Certificate.SharedKeys.v32615,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove555)]⟩,
     ⟨(blockIndex 20), (blockIndex 195), ByShape.mark20, ByShape.mark195, ByShape.template124, [
       (EN.Certificate.SharedKeys.v25743,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove233),
       (EN.Certificate.SharedKeys.v32620,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove555)]⟩,
     ⟨(blockIndex 20), (blockIndex 196), ByShape.mark20, ByShape.mark196, ByShape.template124, [
       (EN.Certificate.SharedKeys.v25742,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove233),
       (EN.Certificate.SharedKeys.v32590,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove555)]⟩,
     ⟨(blockIndex 20), (blockIndex 197), ByShape.mark20, ByShape.mark197, ByShape.template124, [
       (EN.Certificate.SharedKeys.v25746,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove233),
       (EN.Certificate.SharedKeys.v32599,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove555)]⟩,
     ⟨(blockIndex 20), (blockIndex 198), ByShape.mark20, ByShape.mark198, ByShape.template125, [
       (EN.Certificate.SharedKeys.v26542,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove235),
       (EN.Certificate.SharedKeys.v32746,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove558)]⟩,
     ⟨(blockIndex 20), (blockIndex 199), ByShape.mark20, ByShape.mark199, ByShape.template125, [
       (EN.Certificate.SharedKeys.v26545,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove235),
       (EN.Certificate.SharedKeys.v32749,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove558)]⟩,
     ⟨(blockIndex 20), (blockIndex 200), ByShape.mark20, ByShape.mark200, ByShape.template125, [
       (EN.Certificate.SharedKeys.v26548,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove235),
       (EN.Certificate.SharedKeys.v32750,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove558)]⟩,
     ⟨(blockIndex 20), (blockIndex 201), ByShape.mark20, ByShape.mark201, ByShape.template125, [
       (EN.Certificate.SharedKeys.v26547,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove235),
       (EN.Certificate.SharedKeys.v32751,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove558)]⟩,
     ⟨(blockIndex 20), (blockIndex 202), ByShape.mark20, ByShape.mark202, ByShape.template125, [
       (EN.Certificate.SharedKeys.v26546,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove235),
       (EN.Certificate.SharedKeys.v32712,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove558)]⟩,
     ⟨(blockIndex 20), (blockIndex 203), ByShape.mark20, ByShape.mark203, ByShape.template125, [
       (EN.Certificate.SharedKeys.v26543,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove235),
       (EN.Certificate.SharedKeys.v32747,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove558)]⟩,
     ⟨(blockIndex 20), (blockIndex 204), ByShape.mark20, ByShape.mark204, ByShape.template125, [
       (EN.Certificate.SharedKeys.v26550,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove235),
       (EN.Certificate.SharedKeys.v32752,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove558)]⟩,
     ⟨(blockIndex 20), (blockIndex 205), ByShape.mark20, ByShape.mark205, ByShape.template125, [
       (EN.Certificate.SharedKeys.v26549,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove235),
       (EN.Certificate.SharedKeys.v32722,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove558)]⟩,
     ⟨(blockIndex 20), (blockIndex 206), ByShape.mark20, ByShape.mark206, ByShape.template125, [
       (EN.Certificate.SharedKeys.v26551,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove235),
       (EN.Certificate.SharedKeys.v32731,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove558)]⟩,
     ⟨(blockIndex 20), (blockIndex 207), ByShape.mark20, ByShape.mark207, ByShape.template126, [
       (EN.Certificate.SharedKeys.v25865,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove240),
       (EN.Certificate.SharedKeys.v32680,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove563)]⟩,
     ⟨(blockIndex 20), (blockIndex 208), ByShape.mark20, ByShape.mark208, ByShape.template126, [
       (EN.Certificate.SharedKeys.v25869,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove240),
       (EN.Certificate.SharedKeys.v32683,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove563)]⟩,
     ⟨(blockIndex 20), (blockIndex 209), ByShape.mark20, ByShape.mark209, ByShape.template126, [
       (EN.Certificate.SharedKeys.v25871,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove240),
       (EN.Certificate.SharedKeys.v32684,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove563)]⟩,
     ⟨(blockIndex 20), (blockIndex 210), ByShape.mark20, ByShape.mark210, ByShape.template126, [
       (EN.Certificate.SharedKeys.v25870,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove240),
       (EN.Certificate.SharedKeys.v32685,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove563)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives1312
end

section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives1344


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 20), (blockIndex 211), ByShape.mark20, ByShape.mark211, ByShape.template126, [
      (EN.Certificate.SharedKeys.v25867,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove240),
      (EN.Certificate.SharedKeys.v32681,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove563)]⟩,
     ⟨(blockIndex 20), (blockIndex 212), ByShape.mark20, ByShape.mark212, ByShape.template126, [
       (EN.Certificate.SharedKeys.v25866,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove240),
       (EN.Certificate.SharedKeys.v32646,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove563)]⟩,
     ⟨(blockIndex 20), (blockIndex 213), ByShape.mark20, ByShape.mark213, ByShape.template126, [
       (EN.Certificate.SharedKeys.v25873,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove240),
       (EN.Certificate.SharedKeys.v32686,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove563)]⟩,
     ⟨(blockIndex 20), (blockIndex 214), ByShape.mark20, ByShape.mark214, ByShape.template126, [
       (EN.Certificate.SharedKeys.v25872,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove240),
       (EN.Certificate.SharedKeys.v32656,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove563)]⟩,
     ⟨(blockIndex 20), (blockIndex 215), ByShape.mark20, ByShape.mark215, ByShape.template126, [
       (EN.Certificate.SharedKeys.v25874,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove240),
       (EN.Certificate.SharedKeys.v32665,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove563)]⟩,
     ⟨(blockIndex 20), (blockIndex 216), ByShape.mark20, ByShape.mark216, ByShape.template127, [
       (EN.Certificate.SharedKeys.v26773,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove242),
       (EN.Certificate.SharedKeys.v32824,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove566)]⟩,
     ⟨(blockIndex 20), (blockIndex 217), ByShape.mark20, ByShape.mark217, ByShape.template127, [
       (EN.Certificate.SharedKeys.v26777,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove242),
       (EN.Certificate.SharedKeys.v32827,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove566)]⟩,
     ⟨(blockIndex 20), (blockIndex 218), ByShape.mark20, ByShape.mark218, ByShape.template127, [
       (EN.Certificate.SharedKeys.v26780,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove242),
       (EN.Certificate.SharedKeys.v32828,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove566)]⟩,
     ⟨(blockIndex 20), (blockIndex 219), ByShape.mark20, ByShape.mark219, ByShape.template127, [
       (EN.Certificate.SharedKeys.v26779,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove242),
       (EN.Certificate.SharedKeys.v32829,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove566)]⟩,
     ⟨(blockIndex 20), (blockIndex 220), ByShape.mark20, ByShape.mark220, ByShape.template127, [
       (EN.Certificate.SharedKeys.v26778,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove242),
       (EN.Certificate.SharedKeys.v32790,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove566)]⟩,
     ⟨(blockIndex 20), (blockIndex 221), ByShape.mark20, ByShape.mark221, ByShape.template127, [
       (EN.Certificate.SharedKeys.v26775,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove242),
       (EN.Certificate.SharedKeys.v32825,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove566)]⟩,
     ⟨(blockIndex 20), (blockIndex 222), ByShape.mark20, ByShape.mark222, ByShape.template127, [
       (EN.Certificate.SharedKeys.v26774,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove242),
       (EN.Certificate.SharedKeys.v32779,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove566)]⟩,
     ⟨(blockIndex 20), (blockIndex 223), ByShape.mark20, ByShape.mark223, ByShape.template127, [
       (EN.Certificate.SharedKeys.v26782,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove242),
       (EN.Certificate.SharedKeys.v32830,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove566)]⟩,
     ⟨(blockIndex 20), (blockIndex 224), ByShape.mark20, ByShape.mark224, ByShape.template127, [
       (EN.Certificate.SharedKeys.v26781,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove242),
       (EN.Certificate.SharedKeys.v32800,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove566)]⟩,
     ⟨(blockIndex 20), (blockIndex 225), ByShape.mark20, ByShape.mark225, ByShape.template127, [
       (EN.Certificate.SharedKeys.v26783,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove242),
       (EN.Certificate.SharedKeys.v32809,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove566)]⟩,
     ⟨(blockIndex 20), (blockIndex 262), ByShape.mark20, ByShape.mark262, ByShape.template128, [
       (EN.Certificate.SharedKeys.v30417,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove313),
       (EN.Certificate.SharedKeys.v32878,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove623)]⟩,
     ⟨(blockIndex 20), (blockIndex 263), ByShape.mark20, ByShape.mark263, ByShape.template128, [
       (EN.Certificate.SharedKeys.v30420,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove313),
       (EN.Certificate.SharedKeys.v32881,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove623)]⟩,
     ⟨(blockIndex 20), (blockIndex 265), ByShape.mark20, ByShape.mark265, ByShape.template128, [
       (EN.Certificate.SharedKeys.v30421,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove313),
       (EN.Certificate.SharedKeys.v32882,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove623)]⟩,
     ⟨(blockIndex 20), (blockIndex 266), ByShape.mark20, ByShape.mark266, ByShape.template128, [
       (EN.Certificate.SharedKeys.v30418,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove313),
       (EN.Certificate.SharedKeys.v32879,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove623)]⟩,
     ⟨(blockIndex 20), (blockIndex 267), ByShape.mark20, ByShape.mark267, ByShape.template128, [
       (EN.Certificate.SharedKeys.v30424,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove313),
       (EN.Certificate.SharedKeys.v32883,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove623)]⟩,
     ⟨(blockIndex 20), (blockIndex 268), ByShape.mark20, ByShape.mark268, ByShape.template128, [
       (EN.Certificate.SharedKeys.v30422,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove313),
       (EN.Certificate.SharedKeys.v32856,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove623)]⟩,
     ⟨(blockIndex 20), (blockIndex 270), ByShape.mark20, ByShape.mark270, ByShape.template128, [
       (EN.Certificate.SharedKeys.v30423,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove313),
       (EN.Certificate.SharedKeys.v32865,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove623)]⟩,
     ⟨(blockIndex 20), (blockIndex 271), ByShape.mark20, ByShape.mark271, ByShape.template129, [
       (EN.Certificate.SharedKeys.v30891,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v32994,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove627)]⟩,
     ⟨(blockIndex 20), (blockIndex 272), ByShape.mark20, ByShape.mark272, ByShape.template129, [
       (EN.Certificate.SharedKeys.v30895,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v32997,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove627)]⟩,
     ⟨(blockIndex 20), (blockIndex 274), ByShape.mark20, ByShape.mark274, ByShape.template129, [
       (EN.Certificate.SharedKeys.v30896,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v32998,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove627)]⟩,
     ⟨(blockIndex 20), (blockIndex 275), ByShape.mark20, ByShape.mark275, ByShape.template129, [
       (EN.Certificate.SharedKeys.v30894,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v32962,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove627)]⟩,
     ⟨(blockIndex 20), (blockIndex 276), ByShape.mark20, ByShape.mark276, ByShape.template129, [
       (EN.Certificate.SharedKeys.v30892,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v32995,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove627)]⟩,
     ⟨(blockIndex 20), (blockIndex 277), ByShape.mark20, ByShape.mark277, ByShape.template129, [
       (EN.Certificate.SharedKeys.v30899,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v32999,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove627)]⟩,
     ⟨(blockIndex 20), (blockIndex 278), ByShape.mark20, ByShape.mark278, ByShape.template129, [
       (EN.Certificate.SharedKeys.v30897,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v32972,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove627)]⟩,
     ⟨(blockIndex 20), (blockIndex 280), ByShape.mark20, ByShape.mark280, ByShape.template129, [
       (EN.Certificate.SharedKeys.v30898,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v32981,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove627)]⟩,
     ⟨(blockIndex 20), (blockIndex 281), ByShape.mark20, ByShape.mark281, ByShape.template130, [
       (EN.Certificate.SharedKeys.v30456,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove321),
       (EN.Certificate.SharedKeys.v32936,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove639)]⟩,
     ⟨(blockIndex 20), (blockIndex 282), ByShape.mark20, ByShape.mark282, ByShape.template130, [
       (EN.Certificate.SharedKeys.v30460,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove321),
       (EN.Certificate.SharedKeys.v32939,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove639)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives1344
end

section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives1376


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 20), (blockIndex 284), ByShape.mark20, ByShape.mark284, ByShape.template130, [
      (EN.Certificate.SharedKeys.v30461,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove321),
      (EN.Certificate.SharedKeys.v32940,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove639)]⟩,
     ⟨(blockIndex 20), (blockIndex 285), ByShape.mark20, ByShape.mark285, ByShape.template130, [
       (EN.Certificate.SharedKeys.v30458,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove321),
       (EN.Certificate.SharedKeys.v32937,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove639)]⟩,
     ⟨(blockIndex 20), (blockIndex 286), ByShape.mark20, ByShape.mark286, ByShape.template130, [
       (EN.Certificate.SharedKeys.v30457,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove321),
       (EN.Certificate.SharedKeys.v32904,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove639)]⟩,
     ⟨(blockIndex 20), (blockIndex 287), ByShape.mark20, ByShape.mark287, ByShape.template130, [
       (EN.Certificate.SharedKeys.v30464,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove321),
       (EN.Certificate.SharedKeys.v32941,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove639)]⟩,
     ⟨(blockIndex 20), (blockIndex 288), ByShape.mark20, ByShape.mark288, ByShape.template130, [
       (EN.Certificate.SharedKeys.v30462,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove321),
       (EN.Certificate.SharedKeys.v32914,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove639)]⟩,
     ⟨(blockIndex 20), (blockIndex 290), ByShape.mark20, ByShape.mark290, ByShape.template130, [
       (EN.Certificate.SharedKeys.v30463,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove321),
       (EN.Certificate.SharedKeys.v32923,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove639)]⟩,
     ⟨(blockIndex 20), (blockIndex 291), ByShape.mark20, ByShape.mark291, ByShape.template131, [
       (EN.Certificate.SharedKeys.v30939,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove324),
       (EN.Certificate.SharedKeys.v33063,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove645)]⟩,
     ⟨(blockIndex 20), (blockIndex 292), ByShape.mark20, ByShape.mark292, ByShape.template131, [
       (EN.Certificate.SharedKeys.v30944,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove324),
       (EN.Certificate.SharedKeys.v33066,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove645)]⟩,
     ⟨(blockIndex 20), (blockIndex 294), ByShape.mark20, ByShape.mark294, ByShape.template131, [
       (EN.Certificate.SharedKeys.v30945,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove324),
       (EN.Certificate.SharedKeys.v33067,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove645)]⟩,
     ⟨(blockIndex 20), (blockIndex 295), ByShape.mark20, ByShape.mark295, ByShape.template131, [
       (EN.Certificate.SharedKeys.v30943,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove324),
       (EN.Certificate.SharedKeys.v33031,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove645)]⟩,
     ⟨(blockIndex 20), (blockIndex 296), ByShape.mark20, ByShape.mark296, ByShape.template131, [
       (EN.Certificate.SharedKeys.v30941,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove324),
       (EN.Certificate.SharedKeys.v33064,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove645)]⟩,
     ⟨(blockIndex 20), (blockIndex 297), ByShape.mark20, ByShape.mark297, ByShape.template131, [
       (EN.Certificate.SharedKeys.v30940,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove324),
       (EN.Certificate.SharedKeys.v33021,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove645)]⟩,
     ⟨(blockIndex 20), (blockIndex 298), ByShape.mark20, ByShape.mark298, ByShape.template131, [
       (EN.Certificate.SharedKeys.v30948,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove324),
       (EN.Certificate.SharedKeys.v33068,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove645)]⟩,
     ⟨(blockIndex 20), (blockIndex 299), ByShape.mark20, ByShape.mark299, ByShape.template131, [
       (EN.Certificate.SharedKeys.v30946,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove324),
       (EN.Certificate.SharedKeys.v33041,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove645)]⟩,
     ⟨(blockIndex 20), (blockIndex 301), ByShape.mark20, ByShape.mark301, ByShape.template131, [
       (EN.Certificate.SharedKeys.v30947,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove324),
       (EN.Certificate.SharedKeys.v33050,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove645)]⟩,
     ⟨(blockIndex 21), (blockIndex 21), ByShape.mark21, ByShape.mark21, ByShape.template82, [
       (EN.Certificate.SharedKeys.v02425,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 21), (blockIndex 22), ByShape.mark21, ByShape.mark22, ByShape.template83, [
       (EN.Certificate.SharedKeys.v06168,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 21), (blockIndex 23), ByShape.mark21, ByShape.mark23, ByShape.template82, [
       (EN.Certificate.SharedKeys.v02454,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 21), (blockIndex 24), ByShape.mark21, ByShape.mark24, ByShape.template83, [
       (EN.Certificate.SharedKeys.v06174,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 21), (blockIndex 25), ByShape.mark21, ByShape.mark25, ByShape.template82, [
       (EN.Certificate.SharedKeys.v02438,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove6)]⟩,
     ⟨(blockIndex 21), (blockIndex 26), ByShape.mark21, ByShape.mark26, ByShape.template83, [
       (EN.Certificate.SharedKeys.v06181,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 21), (blockIndex 27), ByShape.mark21, ByShape.mark27, ByShape.template82, [
       (EN.Certificate.SharedKeys.v02482,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 21), (blockIndex 28), ByShape.mark21, ByShape.mark28, ByShape.template83, [
       (EN.Certificate.SharedKeys.v06124,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 21), (blockIndex 29), ByShape.mark21, ByShape.mark29, ByShape.template83, [
       (EN.Certificate.SharedKeys.v06149,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 21), (blockIndex 30), ByShape.mark21, ByShape.mark30, ByShape.template82, [
       (EN.Certificate.SharedKeys.v02466,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 21), (blockIndex 31), ByShape.mark21, ByShape.mark31, ByShape.template83, [
       (EN.Certificate.SharedKeys.v06188,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 21), (blockIndex 32), ByShape.mark21, ByShape.mark32, ByShape.template84, [
       (EN.Certificate.SharedKeys.v07306,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 21), (blockIndex 33), ByShape.mark21, ByShape.mark33, ByShape.template84, [
       (EN.Certificate.SharedKeys.v07329,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 21), (blockIndex 34), ByShape.mark21, ByShape.mark34, ByShape.template84, [
       (EN.Certificate.SharedKeys.v07334,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 21), (blockIndex 35), ByShape.mark21, ByShape.mark35, ByShape.template84, [
       (EN.Certificate.SharedKeys.v07341,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 21), (blockIndex 36), ByShape.mark21, ByShape.mark36, ByShape.template84, [
       (EN.Certificate.SharedKeys.v07341,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove17)]⟩,
     ⟨(blockIndex 21), (blockIndex 37), ByShape.mark21, ByShape.mark37, ByShape.template84, [
       (EN.Certificate.SharedKeys.v07348,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove16)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives1376
end

section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives1408


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 21), (blockIndex 38), ByShape.mark21, ByShape.mark38, ByShape.template84, [
      (EN.Certificate.SharedKeys.v07348,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove17)]⟩,
     ⟨(blockIndex 21), (blockIndex 39), ByShape.mark21, ByShape.mark39, ByShape.template84, [
       (EN.Certificate.SharedKeys.v07354,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 21), (blockIndex 40), ByShape.mark21, ByShape.mark40, ByShape.template85, [
       (EN.Certificate.SharedKeys.v02444,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 21), (blockIndex 41), ByShape.mark21, ByShape.mark41, ByShape.template86, [
       (EN.Certificate.SharedKeys.v06091,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 21), (blockIndex 44), ByShape.mark21, ByShape.mark44, ByShape.template85, [
       (EN.Certificate.SharedKeys.v02453,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 21), (blockIndex 45), ByShape.mark21, ByShape.mark45, ByShape.template86, [
       (EN.Certificate.SharedKeys.v06097,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 21), (blockIndex 46), ByShape.mark21, ByShape.mark46, ByShape.template85, [
       (EN.Certificate.SharedKeys.v02441,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove6)]⟩,
     ⟨(blockIndex 21), (blockIndex 47), ByShape.mark21, ByShape.mark47, ByShape.template86, [
       (EN.Certificate.SharedKeys.v06090,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 21), (blockIndex 48), ByShape.mark21, ByShape.mark48, ByShape.template85, [
       (EN.Certificate.SharedKeys.v02486,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 21), (blockIndex 49), ByShape.mark21, ByShape.mark49, ByShape.template86, [
       (EN.Certificate.SharedKeys.v06103,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 21), (blockIndex 50), ByShape.mark21, ByShape.mark50, ByShape.template85, [
       (EN.Certificate.SharedKeys.v02470,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 21), (blockIndex 51), ByShape.mark21, ByShape.mark51, ByShape.template86, [
       (EN.Certificate.SharedKeys.v06078,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 21), (blockIndex 52), ByShape.mark21, ByShape.mark52, ByShape.template86, [
       (EN.Certificate.SharedKeys.v06084,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 21), (blockIndex 53), ByShape.mark21, ByShape.mark53, ByShape.template87, [
       (EN.Certificate.SharedKeys.v07305,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 21), (blockIndex 54), ByShape.mark21, ByShape.mark54, ByShape.template87, [
       (EN.Certificate.SharedKeys.v07299,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 21), (blockIndex 55), ByShape.mark21, ByShape.mark55, ByShape.template87, [
       (EN.Certificate.SharedKeys.v07311,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 21), (blockIndex 56), ByShape.mark21, ByShape.mark56, ByShape.template87, [
       (EN.Certificate.SharedKeys.v07304,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 21), (blockIndex 57), ByShape.mark21, ByShape.mark57, ByShape.template87, [
       (EN.Certificate.SharedKeys.v07311,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove23)]⟩,
     ⟨(blockIndex 21), (blockIndex 58), ByShape.mark21, ByShape.mark58, ByShape.template87, [
       (EN.Certificate.SharedKeys.v07322,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 21), (blockIndex 59), ByShape.mark21, ByShape.mark59, ByShape.template87, [
       (EN.Certificate.SharedKeys.v07317,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 21), (blockIndex 60), ByShape.mark21, ByShape.mark60, ByShape.template87, [
       (EN.Certificate.SharedKeys.v07317,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove23)]⟩,
     ⟨(blockIndex 21), (blockIndex 61), ByShape.mark21, ByShape.mark61, ByShape.template88, [
       (EN.Certificate.SharedKeys.v09622,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove25)]⟩,
     ⟨(blockIndex 21), (blockIndex 62), ByShape.mark21, ByShape.mark62, ByShape.template88, [
       (EN.Certificate.SharedKeys.v09616,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove25)]⟩,
     ⟨(blockIndex 21), (blockIndex 63), ByShape.mark21, ByShape.mark63, ByShape.template88, [
       (EN.Certificate.SharedKeys.v09635,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove25)]⟩,
     ⟨(blockIndex 21), (blockIndex 64), ByShape.mark21, ByShape.mark64, ByShape.template88, [
       (EN.Certificate.SharedKeys.v09628,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove25)]⟩,
     ⟨(blockIndex 21), (blockIndex 65), ByShape.mark21, ByShape.mark65, ByShape.template88, [
       (EN.Certificate.SharedKeys.v09663,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove25)]⟩,
     ⟨(blockIndex 21), (blockIndex 66), ByShape.mark21, ByShape.mark66, ByShape.template88, [
       (EN.Certificate.SharedKeys.v09656,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove25)]⟩,
     ⟨(blockIndex 21), (blockIndex 67), ByShape.mark21, ByShape.mark67, ByShape.template88, [
       (EN.Certificate.SharedKeys.v09649,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove25)]⟩,
     ⟨(blockIndex 21), (blockIndex 68), ByShape.mark21, ByShape.mark68, ByShape.template88, [
       (EN.Certificate.SharedKeys.v09642,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove25)]⟩,
     ⟨(blockIndex 21), (blockIndex 69), ByShape.mark21, ByShape.mark69, ByShape.template89, [
       (EN.Certificate.SharedKeys.v10061,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove27)]⟩,
     ⟨(blockIndex 21), (blockIndex 70), ByShape.mark21, ByShape.mark70, ByShape.template89, [
       (EN.Certificate.SharedKeys.v10055,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove27)]⟩,
     ⟨(blockIndex 21), (blockIndex 71), ByShape.mark21, ByShape.mark71, ByShape.template89, [
       (EN.Certificate.SharedKeys.v10081,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove27)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives1408
end

section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives1440


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 21), (blockIndex 72), ByShape.mark21, ByShape.mark72, ByShape.template89, [
      (EN.Certificate.SharedKeys.v10074,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove27)]⟩,
     ⟨(blockIndex 21), (blockIndex 73), ByShape.mark21, ByShape.mark73, ByShape.template89, [
       (EN.Certificate.SharedKeys.v10067,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove27)]⟩,
     ⟨(blockIndex 21), (blockIndex 74), ByShape.mark21, ByShape.mark74, ByShape.template89, [
       (EN.Certificate.SharedKeys.v10109,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove27)]⟩,
     ⟨(blockIndex 21), (blockIndex 75), ByShape.mark21, ByShape.mark75, ByShape.template89, [
       (EN.Certificate.SharedKeys.v10102,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove27)]⟩,
     ⟨(blockIndex 21), (blockIndex 76), ByShape.mark21, ByShape.mark76, ByShape.template89, [
       (EN.Certificate.SharedKeys.v10095,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove27)]⟩,
     ⟨(blockIndex 21), (blockIndex 77), ByShape.mark21, ByShape.mark77, ByShape.template89, [
       (EN.Certificate.SharedKeys.v10088,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove27)]⟩,
     ⟨(blockIndex 21), (blockIndex 79), ByShape.mark21, ByShape.mark79, ByShape.template132, [
       (EN.Certificate.SharedKeys.v06179,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 21), (blockIndex 80), ByShape.mark21, ByShape.mark80, ByShape.template133, [
       (EN.Certificate.SharedKeys.v02424,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 21), (blockIndex 81), ByShape.mark21, ByShape.mark81, ByShape.template132, [
       (EN.Certificate.SharedKeys.v06192,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove29)]⟩,
     ⟨(blockIndex 21), (blockIndex 84), ByShape.mark21, ByShape.mark84, ByShape.template133, [
       (EN.Certificate.SharedKeys.v02439,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 21), (blockIndex 85), ByShape.mark21, ByShape.mark85, ByShape.template132, [
       (EN.Certificate.SharedKeys.v06178,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove29)]⟩,
     ⟨(blockIndex 21), (blockIndex 86), ByShape.mark21, ByShape.mark86, ByShape.template133, [
       (EN.Certificate.SharedKeys.v02481,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 21), (blockIndex 87), ByShape.mark21, ByShape.mark87, ByShape.template132, [
       (EN.Certificate.SharedKeys.v06198,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove29)]⟩,
     ⟨(blockIndex 21), (blockIndex 88), ByShape.mark21, ByShape.mark88, ByShape.template133, [
       (EN.Certificate.SharedKeys.v02465,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 21), (blockIndex 89), ByShape.mark21, ByShape.mark89, ByShape.template132, [
       (EN.Certificate.SharedKeys.v06128,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove29)]⟩,
     ⟨(blockIndex 21), (blockIndex 90), ByShape.mark21, ByShape.mark90, ByShape.template132, [
       (EN.Certificate.SharedKeys.v06153,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove29)]⟩,
     ⟨(blockIndex 21), (blockIndex 91), ByShape.mark21, ByShape.mark91, ByShape.template134, [
       (EN.Certificate.SharedKeys.v07340,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 21), (blockIndex 92), ByShape.mark21, ByShape.mark92, ByShape.template134, [
       (EN.Certificate.SharedKeys.v07359,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove31)]⟩,
     ⟨(blockIndex 21), (blockIndex 93), ByShape.mark21, ByShape.mark93, ByShape.template134, [
       (EN.Certificate.SharedKeys.v07311,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove31)]⟩,
     ⟨(blockIndex 21), (blockIndex 94), ByShape.mark21, ByShape.mark94, ByShape.template134, [
       (EN.Certificate.SharedKeys.v07339,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove31)]⟩,
     ⟨(blockIndex 21), (blockIndex 95), ByShape.mark21, ByShape.mark95, ByShape.template134, [
       (EN.Certificate.SharedKeys.v07364,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove31)]⟩,
     ⟨(blockIndex 21), (blockIndex 96), ByShape.mark21, ByShape.mark96, ByShape.template134, [
       (EN.Certificate.SharedKeys.v07382,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove31)]⟩,
     ⟨(blockIndex 21), (blockIndex 97), ByShape.mark21, ByShape.mark97, ByShape.template134, [
       (EN.Certificate.SharedKeys.v07370,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove31)]⟩,
     ⟨(blockIndex 21), (blockIndex 98), ByShape.mark21, ByShape.mark98, ByShape.template134, [
       (EN.Certificate.SharedKeys.v07376,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove31)]⟩,
     ⟨(blockIndex 21), (blockIndex 99), ByShape.mark21, ByShape.mark99, ByShape.template135, [
       (EN.Certificate.SharedKeys.v09629,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 21), (blockIndex 100), ByShape.mark21, ByShape.mark100, ByShape.template135, [
       (EN.Certificate.SharedKeys.v09671,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 21), (blockIndex 101), ByShape.mark21, ByShape.mark101, ByShape.template135, [
       (EN.Certificate.SharedKeys.v09635,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove33)]⟩,
     ⟨(blockIndex 21), (blockIndex 102), ByShape.mark21, ByShape.mark102, ByShape.template135, [
       (EN.Certificate.SharedKeys.v09676,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove33)]⟩,
     ⟨(blockIndex 21), (blockIndex 103), ByShape.mark21, ByShape.mark103, ByShape.template135, [
       (EN.Certificate.SharedKeys.v09690,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 21), (blockIndex 104), ByShape.mark21, ByShape.mark104, ByShape.template135, [
       (EN.Certificate.SharedKeys.v09683,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 21), (blockIndex 105), ByShape.mark21, ByShape.mark105, ByShape.template135, [
       (EN.Certificate.SharedKeys.v09704,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 21), (blockIndex 106), ByShape.mark21, ByShape.mark106, ByShape.template135, [
       (EN.Certificate.SharedKeys.v09697,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove32)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives1440
end

section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives1472


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 21), (blockIndex 107), ByShape.mark21, ByShape.mark107, ByShape.template136, [
      (EN.Certificate.SharedKeys.v10075,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove34)]⟩,
     ⟨(blockIndex 21), (blockIndex 108), ByShape.mark21, ByShape.mark108, ByShape.template136, [
       (EN.Certificate.SharedKeys.v10143,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove34)]⟩,
     ⟨(blockIndex 21), (blockIndex 109), ByShape.mark21, ByShape.mark109, ByShape.template136, [
       (EN.Certificate.SharedKeys.v10081,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove35)]⟩,
     ⟨(blockIndex 21), (blockIndex 110), ByShape.mark21, ByShape.mark110, ByShape.template136, [
       (EN.Certificate.SharedKeys.v10148,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove35)]⟩,
     ⟨(blockIndex 21), (blockIndex 111), ByShape.mark21, ByShape.mark111, ByShape.template136, [
       (EN.Certificate.SharedKeys.v10122,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove34)]⟩,
     ⟨(blockIndex 21), (blockIndex 112), ByShape.mark21, ByShape.mark112, ByShape.template136, [
       (EN.Certificate.SharedKeys.v10162,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove34)]⟩,
     ⟨(blockIndex 21), (blockIndex 113), ByShape.mark21, ByShape.mark113, ByShape.template136, [
       (EN.Certificate.SharedKeys.v10155,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove34)]⟩,
     ⟨(blockIndex 21), (blockIndex 114), ByShape.mark21, ByShape.mark114, ByShape.template136, [
       (EN.Certificate.SharedKeys.v10176,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove34)]⟩,
     ⟨(blockIndex 21), (blockIndex 115), ByShape.mark21, ByShape.mark115, ByShape.template136, [
       (EN.Certificate.SharedKeys.v10169,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove34)]⟩,
     ⟨(blockIndex 21), (blockIndex 116), ByShape.mark21, ByShape.mark116, ByShape.template90, [
       (EN.Certificate.SharedKeys.v12346,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 21), (blockIndex 117), ByShape.mark21, ByShape.mark117, ByShape.template90, [
       (EN.Certificate.SharedKeys.v12373,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 21), (blockIndex 118), ByShape.mark21, ByShape.mark118, ByShape.template90, [
       (EN.Certificate.SharedKeys.v12379,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 21), (blockIndex 119), ByShape.mark21, ByShape.mark119, ByShape.template90, [
       (EN.Certificate.SharedKeys.v12342,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 21), (blockIndex 120), ByShape.mark21, ByShape.mark120, ByShape.template90, [
       (EN.Certificate.SharedKeys.v12384,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 21), (blockIndex 121), ByShape.mark21, ByShape.mark121, ByShape.template90, [
       (EN.Certificate.SharedKeys.v12390,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 21), (blockIndex 122), ByShape.mark21, ByShape.mark122, ByShape.template90, [
       (EN.Certificate.SharedKeys.v12396,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 21), (blockIndex 123), ByShape.mark21, ByShape.mark123, ByShape.template90, [
       (EN.Certificate.SharedKeys.v12402,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 21), (blockIndex 124), ByShape.mark21, ByShape.mark124, ByShape.template91, [
       (EN.Certificate.SharedKeys.v12454,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove38)]⟩,
     ⟨(blockIndex 21), (blockIndex 125), ByShape.mark21, ByShape.mark125, ByShape.template91, [
       (EN.Certificate.SharedKeys.v12472,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove41)]⟩,
     ⟨(blockIndex 21), (blockIndex 126), ByShape.mark21, ByShape.mark126, ByShape.template91, [
       (EN.Certificate.SharedKeys.v12477,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove41)]⟩,
     ⟨(blockIndex 21), (blockIndex 127), ByShape.mark21, ByShape.mark127, ByShape.template91, [
       (EN.Certificate.SharedKeys.v12451,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove41)]⟩,
     ⟨(blockIndex 21), (blockIndex 128), ByShape.mark21, ByShape.mark128, ByShape.template91, [
       (EN.Certificate.SharedKeys.v12477,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 21), (blockIndex 129), ByShape.mark21, ByShape.mark129, ByShape.template91, [
       (EN.Certificate.SharedKeys.v12482,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove41)]⟩,
     ⟨(blockIndex 21), (blockIndex 130), ByShape.mark21, ByShape.mark130, ByShape.template91, [
       (EN.Certificate.SharedKeys.v12487,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove41)]⟩,
     ⟨(blockIndex 21), (blockIndex 131), ByShape.mark21, ByShape.mark131, ByShape.template91, [
       (EN.Certificate.SharedKeys.v12487,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 21), (blockIndex 132), ByShape.mark21, ByShape.mark132, ByShape.template91, [
       (EN.Certificate.SharedKeys.v12493,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove41)]⟩,
     ⟨(blockIndex 21), (blockIndex 133), ByShape.mark21, ByShape.mark133, ByShape.template92, [
       (EN.Certificate.SharedKeys.v12841,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 21), (blockIndex 134), ByShape.mark21, ByShape.mark134, ByShape.template92, [
       (EN.Certificate.SharedKeys.v12879,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 21), (blockIndex 135), ByShape.mark21, ByShape.mark135, ByShape.template92, [
       (EN.Certificate.SharedKeys.v12885,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 21), (blockIndex 136), ByShape.mark21, ByShape.mark136, ByShape.template92, [
       (EN.Certificate.SharedKeys.v12892,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 21), (blockIndex 137), ByShape.mark21, ByShape.mark137, ByShape.template92, [
       (EN.Certificate.SharedKeys.v12906,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 21), (blockIndex 138), ByShape.mark21, ByShape.mark138, ByShape.template92, [
       (EN.Certificate.SharedKeys.v12899,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove44)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives1472
end

section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives1504


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 21), (blockIndex 139), ByShape.mark21, ByShape.mark139, ByShape.template92, [
      (EN.Certificate.SharedKeys.v12927,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 21), (blockIndex 140), ByShape.mark21, ByShape.mark140, ByShape.template92, [
       (EN.Certificate.SharedKeys.v12913,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 21), (blockIndex 141), ByShape.mark21, ByShape.mark141, ByShape.template92, [
       (EN.Certificate.SharedKeys.v12920,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 21), (blockIndex 142), ByShape.mark21, ByShape.mark142, ByShape.template93, [
       (EN.Certificate.SharedKeys.v13156,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove45)]⟩,
     ⟨(blockIndex 21), (blockIndex 143), ByShape.mark21, ByShape.mark143, ByShape.template93, [
       (EN.Certificate.SharedKeys.v13238,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove45)]⟩,
     ⟨(blockIndex 21), (blockIndex 144), ByShape.mark21, ByShape.mark144, ByShape.template93, [
       (EN.Certificate.SharedKeys.v13244,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove45)]⟩,
     ⟨(blockIndex 21), (blockIndex 145), ByShape.mark21, ByShape.mark145, ByShape.template93, [
       (EN.Certificate.SharedKeys.v13251,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove45)]⟩,
     ⟨(blockIndex 21), (blockIndex 146), ByShape.mark21, ByShape.mark146, ByShape.template93, [
       (EN.Certificate.SharedKeys.v13200,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove45)]⟩,
     ⟨(blockIndex 21), (blockIndex 147), ByShape.mark21, ByShape.mark147, ByShape.template93, [
       (EN.Certificate.SharedKeys.v13265,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove45)]⟩,
     ⟨(blockIndex 21), (blockIndex 148), ByShape.mark21, ByShape.mark148, ByShape.template93, [
       (EN.Certificate.SharedKeys.v13258,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove45)]⟩,
     ⟨(blockIndex 21), (blockIndex 149), ByShape.mark21, ByShape.mark149, ByShape.template93, [
       (EN.Certificate.SharedKeys.v13286,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove45)]⟩,
     ⟨(blockIndex 21), (blockIndex 150), ByShape.mark21, ByShape.mark150, ByShape.template93, [
       (EN.Certificate.SharedKeys.v13272,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove45)]⟩,
     ⟨(blockIndex 21), (blockIndex 151), ByShape.mark21, ByShape.mark151, ByShape.template93, [
       (EN.Certificate.SharedKeys.v13279,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove45)]⟩,
     ⟨(blockIndex 21), (blockIndex 152), ByShape.mark21, ByShape.mark152, ByShape.template94, [
       (EN.Certificate.SharedKeys.v02442,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 21), (blockIndex 153), ByShape.mark21, ByShape.mark153, ByShape.template95, [
       (EN.Certificate.SharedKeys.v06177,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 21), (blockIndex 154), ByShape.mark21, ByShape.mark154, ByShape.template94, [
       (EN.Certificate.SharedKeys.v02426,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 21), (blockIndex 155), ByShape.mark21, ByShape.mark155, ByShape.template95, [
       (EN.Certificate.SharedKeys.v06164,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 21), (blockIndex 156), ByShape.mark21, ByShape.mark156, ByShape.template94, [
       (EN.Certificate.SharedKeys.v02455,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 21), (blockIndex 157), ByShape.mark21, ByShape.mark157, ByShape.template95, [
       (EN.Certificate.SharedKeys.v06171,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 21), (blockIndex 160), ByShape.mark21, ByShape.mark160, ByShape.template94, [
       (EN.Certificate.SharedKeys.v02483,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 21), (blockIndex 161), ByShape.mark21, ByShape.mark161, ByShape.template95, [
       (EN.Certificate.SharedKeys.v06120,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 21), (blockIndex 162), ByShape.mark21, ByShape.mark162, ByShape.template94, [
       (EN.Certificate.SharedKeys.v02467,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 21), (blockIndex 163), ByShape.mark21, ByShape.mark163, ByShape.template95, [
       (EN.Certificate.SharedKeys.v06184,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 21), (blockIndex 164), ByShape.mark21, ByShape.mark164, ByShape.template95, [
       (EN.Certificate.SharedKeys.v06145,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 21), (blockIndex 165), ByShape.mark21, ByShape.mark165, ByShape.template96, [
       (EN.Certificate.SharedKeys.v07338,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 21), (blockIndex 166), ByShape.mark21, ByShape.mark166, ByShape.template96, [
       (EN.Certificate.SharedKeys.v07326,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove48)]⟩,
     ⟨(blockIndex 21), (blockIndex 167), ByShape.mark21, ByShape.mark167, ByShape.template96, [
       (EN.Certificate.SharedKeys.v07332,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove48)]⟩,
     ⟨(blockIndex 21), (blockIndex 168), ByShape.mark21, ByShape.mark168, ByShape.template96, [
       (EN.Certificate.SharedKeys.v07303,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove48)]⟩,
     ⟨(blockIndex 21), (blockIndex 169), ByShape.mark21, ByShape.mark169, ByShape.template96, [
       (EN.Certificate.SharedKeys.v07337,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove48)]⟩,
     ⟨(blockIndex 21), (blockIndex 170), ByShape.mark21, ByShape.mark170, ByShape.template96, [
       (EN.Certificate.SharedKeys.v07345,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 21), (blockIndex 171), ByShape.mark21, ByShape.mark171, ByShape.template96, [
       (EN.Certificate.SharedKeys.v07351,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove48)]⟩,
     ⟨(blockIndex 21), (blockIndex 172), ByShape.mark21, ByShape.mark172, ByShape.template96, [
       (EN.Certificate.SharedKeys.v07344,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove48)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives1504
end
end
end

/- ENReplay.Batches.ProofsBlock342.B0006 -/
section
section
section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives1536


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 21), (blockIndex 173), ByShape.mark21, ByShape.mark173, ByShape.template97, [
      (EN.Certificate.SharedKeys.v12345,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove49)]⟩,
     ⟨(blockIndex 21), (blockIndex 174), ByShape.mark21, ByShape.mark174, ByShape.template97, [
       (EN.Certificate.SharedKeys.v12338,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove50)]⟩,
     ⟨(blockIndex 21), (blockIndex 175), ByShape.mark21, ByShape.mark175, ByShape.template97, [
       (EN.Certificate.SharedKeys.v12351,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove50)]⟩,
     ⟨(blockIndex 21), (blockIndex 176), ByShape.mark21, ByShape.mark176, ByShape.template97, [
       (EN.Certificate.SharedKeys.v12344,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove50)]⟩,
     ⟨(blockIndex 21), (blockIndex 177), ByShape.mark21, ByShape.mark177, ByShape.template97, [
       (EN.Certificate.SharedKeys.v12362,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove50)]⟩,
     ⟨(blockIndex 21), (blockIndex 178), ByShape.mark21, ByShape.mark178, ByShape.template97, [
       (EN.Certificate.SharedKeys.v12369,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove49)]⟩,
     ⟨(blockIndex 21), (blockIndex 179), ByShape.mark21, ByShape.mark179, ByShape.template97, [
       (EN.Certificate.SharedKeys.v12356,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove50)]⟩,
     ⟨(blockIndex 21), (blockIndex 180), ByShape.mark21, ByShape.mark180, ByShape.template97, [
       (EN.Certificate.SharedKeys.v12368,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove50)]⟩,
     ⟨(blockIndex 21), (blockIndex 181), ByShape.mark21, ByShape.mark181, ByShape.template98, [
       (EN.Certificate.SharedKeys.v12453,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove51)]⟩,
     ⟨(blockIndex 21), (blockIndex 182), ByShape.mark21, ByShape.mark182, ByShape.template98, [
       (EN.Certificate.SharedKeys.v12447,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove56)]⟩,
     ⟨(blockIndex 21), (blockIndex 183), ByShape.mark21, ByShape.mark183, ByShape.template98, [
       (EN.Certificate.SharedKeys.v12458,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove56)]⟩,
     ⟨(blockIndex 21), (blockIndex 184), ByShape.mark21, ByShape.mark184, ByShape.template98, [
       (EN.Certificate.SharedKeys.v12452,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove55)]⟩,
     ⟨(blockIndex 21), (blockIndex 185), ByShape.mark21, ByShape.mark185, ByShape.template98, [
       (EN.Certificate.SharedKeys.v12452,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove56)]⟩,
     ⟨(blockIndex 21), (blockIndex 186), ByShape.mark21, ByShape.mark186, ByShape.template98, [
       (EN.Certificate.SharedKeys.v12468,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove53)]⟩,
     ⟨(blockIndex 21), (blockIndex 187), ByShape.mark21, ByShape.mark187, ByShape.template98, [
       (EN.Certificate.SharedKeys.v12468,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove54)]⟩,
     ⟨(blockIndex 21), (blockIndex 188), ByShape.mark21, ByShape.mark188, ByShape.template98, [
       (EN.Certificate.SharedKeys.v12462,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove56)]⟩,
     ⟨(blockIndex 21), (blockIndex 189), ByShape.mark21, ByShape.mark189, ByShape.template98, [
       (EN.Certificate.SharedKeys.v12467,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove56)]⟩,
     ⟨(blockIndex 21), (blockIndex 190), ByShape.mark21, ByShape.mark190, ByShape.template99, [
       (EN.Certificate.SharedKeys.v09626,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove57)]⟩,
     ⟨(blockIndex 21), (blockIndex 191), ByShape.mark21, ByShape.mark191, ByShape.template99, [
       (EN.Certificate.SharedKeys.v09614,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove57)]⟩,
     ⟨(blockIndex 21), (blockIndex 192), ByShape.mark21, ByShape.mark192, ByShape.template99, [
       (EN.Certificate.SharedKeys.v09633,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove57)]⟩,
     ⟨(blockIndex 21), (blockIndex 193), ByShape.mark21, ByShape.mark193, ByShape.template99, [
       (EN.Certificate.SharedKeys.v09620,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove58)]⟩,
     ⟨(blockIndex 21), (blockIndex 194), ByShape.mark21, ByShape.mark194, ByShape.template99, [
       (EN.Certificate.SharedKeys.v09661,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove57)]⟩,
     ⟨(blockIndex 21), (blockIndex 195), ByShape.mark21, ByShape.mark195, ByShape.template99, [
       (EN.Certificate.SharedKeys.v09647,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove57)]⟩,
     ⟨(blockIndex 21), (blockIndex 196), ByShape.mark21, ByShape.mark196, ByShape.template99, [
       (EN.Certificate.SharedKeys.v09640,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove57)]⟩,
     ⟨(blockIndex 21), (blockIndex 197), ByShape.mark21, ByShape.mark197, ByShape.template99, [
       (EN.Certificate.SharedKeys.v09654,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove57)]⟩,
     ⟨(blockIndex 21), (blockIndex 198), ByShape.mark21, ByShape.mark198, ByShape.template100, [
       (EN.Certificate.SharedKeys.v10072,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove59)]⟩,
     ⟨(blockIndex 21), (blockIndex 199), ByShape.mark21, ByShape.mark199, ByShape.template100, [
       (EN.Certificate.SharedKeys.v10053,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove59)]⟩,
     ⟨(blockIndex 21), (blockIndex 200), ByShape.mark21, ByShape.mark200, ByShape.template100, [
       (EN.Certificate.SharedKeys.v10079,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove59)]⟩,
     ⟨(blockIndex 21), (blockIndex 201), ByShape.mark21, ByShape.mark201, ByShape.template100, [
       (EN.Certificate.SharedKeys.v10059,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 21), (blockIndex 202), ByShape.mark21, ByShape.mark202, ByShape.template100, [
       (EN.Certificate.SharedKeys.v10065,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove59)]⟩,
     ⟨(blockIndex 21), (blockIndex 203), ByShape.mark21, ByShape.mark203, ByShape.template100, [
       (EN.Certificate.SharedKeys.v10107,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove59)]⟩,
     ⟨(blockIndex 21), (blockIndex 204), ByShape.mark21, ByShape.mark204, ByShape.template100, [
       (EN.Certificate.SharedKeys.v10093,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove59)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives1536
end

section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives1568


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 21), (blockIndex 205), ByShape.mark21, ByShape.mark205, ByShape.template100, [
      (EN.Certificate.SharedKeys.v10086,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove59)]⟩,
     ⟨(blockIndex 21), (blockIndex 206), ByShape.mark21, ByShape.mark206, ByShape.template100, [
       (EN.Certificate.SharedKeys.v10100,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove59)]⟩,
     ⟨(blockIndex 21), (blockIndex 207), ByShape.mark21, ByShape.mark207, ByShape.template101, [
       (EN.Certificate.SharedKeys.v12839,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove61)]⟩,
     ⟨(blockIndex 21), (blockIndex 208), ByShape.mark21, ByShape.mark208, ByShape.template101, [
       (EN.Certificate.SharedKeys.v12832,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove62)]⟩,
     ⟨(blockIndex 21), (blockIndex 209), ByShape.mark21, ByShape.mark209, ByShape.template101, [
       (EN.Certificate.SharedKeys.v12845,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove62)]⟩,
     ⟨(blockIndex 21), (blockIndex 210), ByShape.mark21, ByShape.mark210, ByShape.template101, [
       (EN.Certificate.SharedKeys.v12838,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove62)]⟩,
     ⟨(blockIndex 21), (blockIndex 211), ByShape.mark21, ByShape.mark211, ByShape.template101, [
       (EN.Certificate.SharedKeys.v12870,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove62)]⟩,
     ⟨(blockIndex 21), (blockIndex 212), ByShape.mark21, ByShape.mark212, ByShape.template101, [
       (EN.Certificate.SharedKeys.v12864,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove61)]⟩,
     ⟨(blockIndex 21), (blockIndex 213), ByShape.mark21, ByShape.mark213, ByShape.template101, [
       (EN.Certificate.SharedKeys.v12857,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove62)]⟩,
     ⟨(blockIndex 21), (blockIndex 214), ByShape.mark21, ByShape.mark214, ByShape.template101, [
       (EN.Certificate.SharedKeys.v12851,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove62)]⟩,
     ⟨(blockIndex 21), (blockIndex 215), ByShape.mark21, ByShape.mark215, ByShape.template101, [
       (EN.Certificate.SharedKeys.v12863,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove62)]⟩,
     ⟨(blockIndex 21), (blockIndex 216), ByShape.mark21, ByShape.mark216, ByShape.template102, [
       (EN.Certificate.SharedKeys.v13154,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove63)]⟩,
     ⟨(blockIndex 21), (blockIndex 217), ByShape.mark21, ByShape.mark217, ByShape.template102, [
       (EN.Certificate.SharedKeys.v13141,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove64)]⟩,
     ⟨(blockIndex 21), (blockIndex 218), ByShape.mark21, ByShape.mark218, ByShape.template102, [
       (EN.Certificate.SharedKeys.v13160,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove64)]⟩,
     ⟨(blockIndex 21), (blockIndex 219), ByShape.mark21, ByShape.mark219, ByShape.template102, [
       (EN.Certificate.SharedKeys.v13153,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove64)]⟩,
     ⟨(blockIndex 21), (blockIndex 220), ByShape.mark21, ByShape.mark220, ByShape.template102, [
       (EN.Certificate.SharedKeys.v13147,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove64)]⟩,
     ⟨(blockIndex 21), (blockIndex 221), ByShape.mark21, ByShape.mark221, ByShape.template102, [
       (EN.Certificate.SharedKeys.v13185,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove64)]⟩,
     ⟨(blockIndex 21), (blockIndex 222), ByShape.mark21, ByShape.mark222, ByShape.template102, [
       (EN.Certificate.SharedKeys.v13179,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove63)]⟩,
     ⟨(blockIndex 21), (blockIndex 223), ByShape.mark21, ByShape.mark223, ByShape.template102, [
       (EN.Certificate.SharedKeys.v13172,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove64)]⟩,
     ⟨(blockIndex 21), (blockIndex 224), ByShape.mark21, ByShape.mark224, ByShape.template102, [
       (EN.Certificate.SharedKeys.v13166,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove64)]⟩,
     ⟨(blockIndex 21), (blockIndex 225), ByShape.mark21, ByShape.mark225, ByShape.template102, [
       (EN.Certificate.SharedKeys.v13178,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove64)]⟩,
     ⟨(blockIndex 21), (blockIndex 226), ByShape.mark21, ByShape.mark226, ByShape.template137, [
       (EN.Certificate.SharedKeys.v09674,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 21), (blockIndex 227), ByShape.mark21, ByShape.mark227, ByShape.template137, [
       (EN.Certificate.SharedKeys.v09667,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 21), (blockIndex 228), ByShape.mark21, ByShape.mark228, ByShape.template137, [
       (EN.Certificate.SharedKeys.v09633,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 21), (blockIndex 229), ByShape.mark21, ByShape.mark229, ByShape.template137, [
       (EN.Certificate.SharedKeys.v09625,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 21), (blockIndex 230), ByShape.mark21, ByShape.mark230, ByShape.template137, [
       (EN.Certificate.SharedKeys.v09686,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 21), (blockIndex 231), ByShape.mark21, ByShape.mark231, ByShape.template137, [
       (EN.Certificate.SharedKeys.v09700,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 21), (blockIndex 232), ByShape.mark21, ByShape.mark232, ByShape.template137, [
       (EN.Certificate.SharedKeys.v09693,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 21), (blockIndex 233), ByShape.mark21, ByShape.mark233, ByShape.template137, [
       (EN.Certificate.SharedKeys.v09679,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 21), (blockIndex 234), ByShape.mark21, ByShape.mark234, ByShape.template138, [
       (EN.Certificate.SharedKeys.v10146,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove68)]⟩,
     ⟨(blockIndex 21), (blockIndex 235), ByShape.mark21, ByShape.mark235, ByShape.template138, [
       (EN.Certificate.SharedKeys.v10139,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove68)]⟩,
     ⟨(blockIndex 21), (blockIndex 236), ByShape.mark21, ByShape.mark236, ByShape.template138, [
       (EN.Certificate.SharedKeys.v10079,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove67)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives1568
end

section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives1600


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 21), (blockIndex 237), ByShape.mark21, ByShape.mark237, ByShape.template138, [
      (EN.Certificate.SharedKeys.v10071,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove68)]⟩,
     ⟨(blockIndex 21), (blockIndex 238), ByShape.mark21, ByShape.mark238, ByShape.template138, [
       (EN.Certificate.SharedKeys.v10118,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove68)]⟩,
     ⟨(blockIndex 21), (blockIndex 239), ByShape.mark21, ByShape.mark239, ByShape.template138, [
       (EN.Certificate.SharedKeys.v10158,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove68)]⟩,
     ⟨(blockIndex 21), (blockIndex 240), ByShape.mark21, ByShape.mark240, ByShape.template138, [
       (EN.Certificate.SharedKeys.v10172,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove68)]⟩,
     ⟨(blockIndex 21), (blockIndex 241), ByShape.mark21, ByShape.mark241, ByShape.template138, [
       (EN.Certificate.SharedKeys.v10165,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove68)]⟩,
     ⟨(blockIndex 21), (blockIndex 242), ByShape.mark21, ByShape.mark242, ByShape.template138, [
       (EN.Certificate.SharedKeys.v10151,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove68)]⟩,
     ⟨(blockIndex 21), (blockIndex 243), ByShape.mark21, ByShape.mark243, ByShape.template139, [
       (EN.Certificate.SharedKeys.v12890,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove69)]⟩,
     ⟨(blockIndex 21), (blockIndex 244), ByShape.mark21, ByShape.mark244, ByShape.template139, [
       (EN.Certificate.SharedKeys.v12931,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 21), (blockIndex 245), ByShape.mark21, ByShape.mark245, ByShape.template139, [
       (EN.Certificate.SharedKeys.v12845,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 21), (blockIndex 246), ByShape.mark21, ByShape.mark246, ByShape.template139, [
       (EN.Certificate.SharedKeys.v12889,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 21), (blockIndex 247), ByShape.mark21, ByShape.mark247, ByShape.template139, [
       (EN.Certificate.SharedKeys.v12956,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 21), (blockIndex 248), ByShape.mark21, ByShape.mark248, ByShape.template139, [
       (EN.Certificate.SharedKeys.v12950,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove69)]⟩,
     ⟨(blockIndex 21), (blockIndex 249), ByShape.mark21, ByShape.mark249, ByShape.template139, [
       (EN.Certificate.SharedKeys.v12943,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 21), (blockIndex 250), ByShape.mark21, ByShape.mark250, ByShape.template139, [
       (EN.Certificate.SharedKeys.v12937,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 21), (blockIndex 251), ByShape.mark21, ByShape.mark251, ByShape.template139, [
       (EN.Certificate.SharedKeys.v12949,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 21), (blockIndex 252), ByShape.mark21, ByShape.mark252, ByShape.template140, [
       (EN.Certificate.SharedKeys.v13249,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 21), (blockIndex 253), ByShape.mark21, ByShape.mark253, ByShape.template140, [
       (EN.Certificate.SharedKeys.v13290,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove72)]⟩,
     ⟨(blockIndex 21), (blockIndex 254), ByShape.mark21, ByShape.mark254, ByShape.template140, [
       (EN.Certificate.SharedKeys.v13160,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove72)]⟩,
     ⟨(blockIndex 21), (blockIndex 255), ByShape.mark21, ByShape.mark255, ByShape.template140, [
       (EN.Certificate.SharedKeys.v13248,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove72)]⟩,
     ⟨(blockIndex 21), (blockIndex 256), ByShape.mark21, ByShape.mark256, ByShape.template140, [
       (EN.Certificate.SharedKeys.v13204,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove72)]⟩,
     ⟨(blockIndex 21), (blockIndex 257), ByShape.mark21, ByShape.mark257, ByShape.template140, [
       (EN.Certificate.SharedKeys.v13315,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove72)]⟩,
     ⟨(blockIndex 21), (blockIndex 258), ByShape.mark21, ByShape.mark258, ByShape.template140, [
       (EN.Certificate.SharedKeys.v13309,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 21), (blockIndex 259), ByShape.mark21, ByShape.mark259, ByShape.template140, [
       (EN.Certificate.SharedKeys.v13302,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove72)]⟩,
     ⟨(blockIndex 21), (blockIndex 260), ByShape.mark21, ByShape.mark260, ByShape.template140, [
       (EN.Certificate.SharedKeys.v13296,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove72)]⟩,
     ⟨(blockIndex 21), (blockIndex 261), ByShape.mark21, ByShape.mark261, ByShape.template140, [
       (EN.Certificate.SharedKeys.v13308,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove72)]⟩,
     ⟨(blockIndex 21), (blockIndex 262), ByShape.mark21, ByShape.mark262, ByShape.template103, [
       (EN.Certificate.SharedKeys.v12888,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove73)]⟩,
     ⟨(blockIndex 21), (blockIndex 263), ByShape.mark21, ByShape.mark263, ByShape.template103, [
       (EN.Certificate.SharedKeys.v12875,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove73)]⟩,
     ⟨(blockIndex 21), (blockIndex 264), ByShape.mark21, ByShape.mark264, ByShape.template103, [
       (EN.Certificate.SharedKeys.v12882,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove73)]⟩,
     ⟨(blockIndex 21), (blockIndex 265), ByShape.mark21, ByShape.mark265, ByShape.template103, [
       (EN.Certificate.SharedKeys.v12837,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove73)]⟩,
     ⟨(blockIndex 21), (blockIndex 266), ByShape.mark21, ByShape.mark266, ByShape.template103, [
       (EN.Certificate.SharedKeys.v12902,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove73)]⟩,
     ⟨(blockIndex 21), (blockIndex 267), ByShape.mark21, ByShape.mark267, ByShape.template103, [
       (EN.Certificate.SharedKeys.v12923,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove73)]⟩,
     ⟨(blockIndex 21), (blockIndex 268), ByShape.mark21, ByShape.mark268, ByShape.template103, [
       (EN.Certificate.SharedKeys.v12909,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove73)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives1600
end

section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives1632


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 21), (blockIndex 269), ByShape.mark21, ByShape.mark269, ByShape.template103, [
      (EN.Certificate.SharedKeys.v12916,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove73)]⟩,
     ⟨(blockIndex 21), (blockIndex 270), ByShape.mark21, ByShape.mark270, ByShape.template103, [
       (EN.Certificate.SharedKeys.v12895,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove73)]⟩,
     ⟨(blockIndex 21), (blockIndex 271), ByShape.mark21, ByShape.mark271, ByShape.template104, [
       (EN.Certificate.SharedKeys.v13247,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove74)]⟩,
     ⟨(blockIndex 21), (blockIndex 272), ByShape.mark21, ByShape.mark272, ByShape.template104, [
       (EN.Certificate.SharedKeys.v13234,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove74)]⟩,
     ⟨(blockIndex 21), (blockIndex 273), ByShape.mark21, ByShape.mark273, ByShape.template104, [
       (EN.Certificate.SharedKeys.v13241,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove74)]⟩,
     ⟨(blockIndex 21), (blockIndex 274), ByShape.mark21, ByShape.mark274, ByShape.template104, [
       (EN.Certificate.SharedKeys.v13152,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove74)]⟩,
     ⟨(blockIndex 21), (blockIndex 275), ByShape.mark21, ByShape.mark275, ByShape.template104, [
       (EN.Certificate.SharedKeys.v13196,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove74)]⟩,
     ⟨(blockIndex 21), (blockIndex 276), ByShape.mark21, ByShape.mark276, ByShape.template104, [
       (EN.Certificate.SharedKeys.v13261,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove74)]⟩,
     ⟨(blockIndex 21), (blockIndex 277), ByShape.mark21, ByShape.mark277, ByShape.template104, [
       (EN.Certificate.SharedKeys.v13282,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove74)]⟩,
     ⟨(blockIndex 21), (blockIndex 278), ByShape.mark21, ByShape.mark278, ByShape.template104, [
       (EN.Certificate.SharedKeys.v13268,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove74)]⟩,
     ⟨(blockIndex 21), (blockIndex 279), ByShape.mark21, ByShape.mark279, ByShape.template104, [
       (EN.Certificate.SharedKeys.v13275,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove74)]⟩,
     ⟨(blockIndex 21), (blockIndex 280), ByShape.mark21, ByShape.mark280, ByShape.template104, [
       (EN.Certificate.SharedKeys.v13254,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove74)]⟩,
     ⟨(blockIndex 21), (blockIndex 281), ByShape.mark21, ByShape.mark281, ByShape.template105, [
       (EN.Certificate.SharedKeys.v14499,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove76)]⟩,
     ⟨(blockIndex 21), (blockIndex 282), ByShape.mark21, ByShape.mark282, ByShape.template105, [
       (EN.Certificate.SharedKeys.v14493,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove77)]⟩,
     ⟨(blockIndex 21), (blockIndex 283), ByShape.mark21, ByShape.mark283, ByShape.template105, [
       (EN.Certificate.SharedKeys.v14504,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove77)]⟩,
     ⟨(blockIndex 21), (blockIndex 284), ByShape.mark21, ByShape.mark284, ByShape.template105, [
       (EN.Certificate.SharedKeys.v14498,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove78)]⟩,
     ⟨(blockIndex 21), (blockIndex 285), ByShape.mark21, ByShape.mark285, ByShape.template105, [
       (EN.Certificate.SharedKeys.v14528,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove77)]⟩,
     ⟨(blockIndex 21), (blockIndex 286), ByShape.mark21, ByShape.mark286, ByShape.template105, [
       (EN.Certificate.SharedKeys.v14514,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove76)]⟩,
     ⟨(blockIndex 21), (blockIndex 287), ByShape.mark21, ByShape.mark287, ByShape.template105, [
       (EN.Certificate.SharedKeys.v14522,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove77)]⟩,
     ⟨(blockIndex 21), (blockIndex 288), ByShape.mark21, ByShape.mark288, ByShape.template105, [
       (EN.Certificate.SharedKeys.v14509,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove77)]⟩,
     ⟨(blockIndex 21), (blockIndex 289), ByShape.mark21, ByShape.mark289, ByShape.template105, [
       (EN.Certificate.SharedKeys.v14518,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove77)]⟩,
     ⟨(blockIndex 21), (blockIndex 290), ByShape.mark21, ByShape.mark290, ByShape.template105, [
       (EN.Certificate.SharedKeys.v14513,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove82)]⟩,
     ⟨(blockIndex 21), (blockIndex 291), ByShape.mark21, ByShape.mark291, ByShape.template106, [
       (EN.Certificate.SharedKeys.v14560,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove84)]⟩,
     ⟨(blockIndex 21), (blockIndex 292), ByShape.mark21, ByShape.mark292, ByShape.template106, [
       (EN.Certificate.SharedKeys.v14554,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove85)]⟩,
     ⟨(blockIndex 21), (blockIndex 293), ByShape.mark21, ByShape.mark293, ByShape.template106, [
       (EN.Certificate.SharedKeys.v14565,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove85)]⟩,
     ⟨(blockIndex 21), (blockIndex 294), ByShape.mark21, ByShape.mark294, ByShape.template106, [
       (EN.Certificate.SharedKeys.v14559,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove86)]⟩,
     ⟨(blockIndex 21), (blockIndex 295), ByShape.mark21, ByShape.mark295, ByShape.template106, [
       (EN.Certificate.SharedKeys.v14544,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove85)]⟩,
     ⟨(blockIndex 21), (blockIndex 296), ByShape.mark21, ByShape.mark296, ByShape.template106, [
       (EN.Certificate.SharedKeys.v14589,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove85)]⟩,
     ⟨(blockIndex 21), (blockIndex 297), ByShape.mark21, ByShape.mark297, ByShape.template106, [
       (EN.Certificate.SharedKeys.v14575,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove84)]⟩,
     ⟨(blockIndex 21), (blockIndex 298), ByShape.mark21, ByShape.mark298, ByShape.template106, [
       (EN.Certificate.SharedKeys.v14583,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove85)]⟩,
     ⟨(blockIndex 21), (blockIndex 299), ByShape.mark21, ByShape.mark299, ByShape.template106, [
       (EN.Certificate.SharedKeys.v14570,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove85)]⟩,
     ⟨(blockIndex 21), (blockIndex 300), ByShape.mark21, ByShape.mark300, ByShape.template106, [
       (EN.Certificate.SharedKeys.v14579,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove85)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives1632
end

section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives1664


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 21), (blockIndex 301), ByShape.mark21, ByShape.mark301, ByShape.template106, [
      (EN.Certificate.SharedKeys.v14574,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove90)]⟩,
     ⟨(blockIndex 22), (blockIndex 22), ByShape.mark22, ByShape.mark22, ByShape.template107, [
       (EN.Certificate.SharedKeys.v16543,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove96),
       (EN.Certificate.SharedKeys.v25142,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove413)]⟩,
     ⟨(blockIndex 22), (blockIndex 24), ByShape.mark22, ByShape.mark24, ByShape.template107, [
       (EN.Certificate.SharedKeys.v16544,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove96),
       (EN.Certificate.SharedKeys.v25143,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove413)]⟩,
     ⟨(blockIndex 22), (blockIndex 25), ByShape.mark22, ByShape.mark25, ByShape.template108, [
       (EN.Certificate.SharedKeys.v06181,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 22), (blockIndex 26), ByShape.mark22, ByShape.mark26, ByShape.template107, [
       (EN.Certificate.SharedKeys.v16545,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove96),
       (EN.Certificate.SharedKeys.v25144,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove413)]⟩,
     ⟨(blockIndex 22), (blockIndex 27), ByShape.mark22, ByShape.mark27, ByShape.template108, [
       (EN.Certificate.SharedKeys.v06124,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 22), (blockIndex 28), ByShape.mark22, ByShape.mark28, ByShape.template107, [
       (EN.Certificate.SharedKeys.v16535,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove96),
       (EN.Certificate.SharedKeys.v25146,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove413)]⟩,
     ⟨(blockIndex 22), (blockIndex 29), ByShape.mark22, ByShape.mark29, ByShape.template107, [
       (EN.Certificate.SharedKeys.v16540,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove97),
       (EN.Certificate.SharedKeys.v25145,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove415)]⟩,
     ⟨(blockIndex 22), (blockIndex 30), ByShape.mark22, ByShape.mark30, ByShape.template108, [
       (EN.Certificate.SharedKeys.v06188,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 22), (blockIndex 31), ByShape.mark22, ByShape.mark31, ByShape.template107, [
       (EN.Certificate.SharedKeys.v16546,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove96),
       (EN.Certificate.SharedKeys.v25147,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove413)]⟩,
     ⟨(blockIndex 22), (blockIndex 32), ByShape.mark22, ByShape.mark32, ByShape.template109, [
       (EN.Certificate.SharedKeys.v17299,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove98),
       (EN.Certificate.SharedKeys.v25193,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove416)]⟩,
     ⟨(blockIndex 22), (blockIndex 33), ByShape.mark22, ByShape.mark33, ByShape.template109, [
       (EN.Certificate.SharedKeys.v17313,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove98),
       (EN.Certificate.SharedKeys.v25201,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove416)]⟩,
     ⟨(blockIndex 22), (blockIndex 34), ByShape.mark22, ByShape.mark34, ByShape.template109, [
       (EN.Certificate.SharedKeys.v17314,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove98),
       (EN.Certificate.SharedKeys.v25203,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove416)]⟩,
     ⟨(blockIndex 22), (blockIndex 35), ByShape.mark22, ByShape.mark35, ByShape.template109, [
       (EN.Certificate.SharedKeys.v17315,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove98),
       (EN.Certificate.SharedKeys.v25204,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove416)]⟩,
     ⟨(blockIndex 22), (blockIndex 36), ByShape.mark22, ByShape.mark36, ByShape.template109, [
       (EN.Certificate.SharedKeys.v17315,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove99),
       (EN.Certificate.SharedKeys.v25202,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove416)]⟩,
     ⟨(blockIndex 22), (blockIndex 37), ByShape.mark22, ByShape.mark37, ByShape.template109, [
       (EN.Certificate.SharedKeys.v17305,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove98),
       (EN.Certificate.SharedKeys.v25207,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove416)]⟩,
     ⟨(blockIndex 22), (blockIndex 38), ByShape.mark22, ByShape.mark38, ByShape.template109, [
       (EN.Certificate.SharedKeys.v17305,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove99),
       (EN.Certificate.SharedKeys.v25205,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove416)]⟩,
     ⟨(blockIndex 22), (blockIndex 39), ByShape.mark22, ByShape.mark39, ByShape.template109, [
       (EN.Certificate.SharedKeys.v17316,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove98),
       (EN.Certificate.SharedKeys.v25208,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove416)]⟩,
     ⟨(blockIndex 22), (blockIndex 41), ByShape.mark22, ByShape.mark41, ByShape.template111, [
       (EN.Certificate.SharedKeys.v18389,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove109),
       (EN.Certificate.SharedKeys.v27420,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove422)]⟩,
     ⟨(blockIndex 22), (blockIndex 44), ByShape.mark22, ByShape.mark44, ByShape.template110, [
       (EN.Certificate.SharedKeys.v06172,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove15)]⟩,
     ⟨(blockIndex 22), (blockIndex 45), ByShape.mark22, ByShape.mark45, ByShape.template111, [
       (EN.Certificate.SharedKeys.v18393,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove110),
       (EN.Certificate.SharedKeys.v27422,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove423)]⟩,
     ⟨(blockIndex 22), (blockIndex 47), ByShape.mark22, ByShape.mark47, ByShape.template111, [
       (EN.Certificate.SharedKeys.v18392,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove110),
       (EN.Certificate.SharedKeys.v27421,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove423)]⟩,
     ⟨(blockIndex 22), (blockIndex 48), ByShape.mark22, ByShape.mark48, ByShape.template110, [
       (EN.Certificate.SharedKeys.v06122,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 22), (blockIndex 49), ByShape.mark22, ByShape.mark49, ByShape.template111, [
       (EN.Certificate.SharedKeys.v18390,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove110),
       (EN.Certificate.SharedKeys.v27426,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove423)]⟩,
     ⟨(blockIndex 22), (blockIndex 50), ByShape.mark22, ByShape.mark50, ByShape.template110, [
       (EN.Certificate.SharedKeys.v06186,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 22), (blockIndex 51), ByShape.mark22, ByShape.mark51, ByShape.template111, [
       (EN.Certificate.SharedKeys.v18387,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove110),
       (EN.Certificate.SharedKeys.v27424,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove423)]⟩,
     ⟨(blockIndex 22), (blockIndex 52), ByShape.mark22, ByShape.mark52, ByShape.template111, [
       (EN.Certificate.SharedKeys.v18388,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove110),
       (EN.Certificate.SharedKeys.v27423,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove423)]⟩,
     ⟨(blockIndex 22), (blockIndex 53), ByShape.mark22, ByShape.mark53, ByShape.template112, [
       (EN.Certificate.SharedKeys.v19407,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove111),
       (EN.Certificate.SharedKeys.v27556,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove424)]⟩,
     ⟨(blockIndex 22), (blockIndex 54), ByShape.mark22, ByShape.mark54, ByShape.template112, [
       (EN.Certificate.SharedKeys.v19422,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove111),
       (EN.Certificate.SharedKeys.v27565,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove424)]⟩,
     ⟨(blockIndex 22), (blockIndex 55), ByShape.mark22, ByShape.mark55, ByShape.template112, [
       (EN.Certificate.SharedKeys.v19423,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove111),
       (EN.Certificate.SharedKeys.v27567,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove424)]⟩,
     ⟨(blockIndex 22), (blockIndex 56), ByShape.mark22, ByShape.mark56, ByShape.template112, [
       (EN.Certificate.SharedKeys.v19424,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove111),
       (EN.Certificate.SharedKeys.v27568,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove424)]⟩,
     ⟨(blockIndex 22), (blockIndex 57), ByShape.mark22, ByShape.mark57, ByShape.template112, [
       (EN.Certificate.SharedKeys.v19423,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove112),
       (EN.Certificate.SharedKeys.v27566,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove424)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives1664
end

section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives1696


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 22), (blockIndex 58), ByShape.mark22, ByShape.mark58, ByShape.template112, [
      (EN.Certificate.SharedKeys.v19413,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove111),
      (EN.Certificate.SharedKeys.v27570,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove424)]⟩,
     ⟨(blockIndex 22), (blockIndex 59), ByShape.mark22, ByShape.mark59, ByShape.template112, [
       (EN.Certificate.SharedKeys.v19425,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove111),
       (EN.Certificate.SharedKeys.v27572,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove424)]⟩,
     ⟨(blockIndex 22), (blockIndex 60), ByShape.mark22, ByShape.mark60, ByShape.template112, [
       (EN.Certificate.SharedKeys.v19425,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove112),
       (EN.Certificate.SharedKeys.v27571,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove424)]⟩,
     ⟨(blockIndex 22), (blockIndex 61), ByShape.mark22, ByShape.mark61, ByShape.template113, [
       (EN.Certificate.SharedKeys.v18637,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove124),
       (EN.Certificate.SharedKeys.v28282,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove431)]⟩,
     ⟨(blockIndex 22), (blockIndex 62), ByShape.mark22, ByShape.mark62, ByShape.template113, [
       (EN.Certificate.SharedKeys.v18663,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove124),
       (EN.Certificate.SharedKeys.v28287,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove431)]⟩,
     ⟨(blockIndex 22), (blockIndex 63), ByShape.mark22, ByShape.mark63, ByShape.template113, [
       (EN.Certificate.SharedKeys.v18664,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove124),
       (EN.Certificate.SharedKeys.v28288,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove431)]⟩,
     ⟨(blockIndex 22), (blockIndex 64), ByShape.mark22, ByShape.mark64, ByShape.template113, [
       (EN.Certificate.SharedKeys.v18665,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove124),
       (EN.Certificate.SharedKeys.v28289,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove431)]⟩,
     ⟨(blockIndex 22), (blockIndex 65), ByShape.mark22, ByShape.mark65, ByShape.template113, [
       (EN.Certificate.SharedKeys.v18652,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove124),
       (EN.Certificate.SharedKeys.v28292,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove431)]⟩,
     ⟨(blockIndex 22), (blockIndex 66), ByShape.mark22, ByShape.mark66, ByShape.template113, [
       (EN.Certificate.SharedKeys.v18645,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove124),
       (EN.Certificate.SharedKeys.v28290,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove432)]⟩,
     ⟨(blockIndex 22), (blockIndex 67), ByShape.mark22, ByShape.mark67, ByShape.template113, [
       (EN.Certificate.SharedKeys.v18666,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove124),
       (EN.Certificate.SharedKeys.v28294,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove431)]⟩,
     ⟨(blockIndex 22), (blockIndex 68), ByShape.mark22, ByShape.mark68, ByShape.template113, [
       (EN.Certificate.SharedKeys.v18667,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove124),
       (EN.Certificate.SharedKeys.v28293,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove431)]⟩,
     ⟨(blockIndex 22), (blockIndex 69), ByShape.mark22, ByShape.mark69, ByShape.template114, [
       (EN.Certificate.SharedKeys.v19554,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove127),
       (EN.Certificate.SharedKeys.v28368,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove434)]⟩,
     ⟨(blockIndex 22), (blockIndex 70), ByShape.mark22, ByShape.mark70, ByShape.template114, [
       (EN.Certificate.SharedKeys.v19584,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove127),
       (EN.Certificate.SharedKeys.v28378,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove434)]⟩,
     ⟨(blockIndex 22), (blockIndex 71), ByShape.mark22, ByShape.mark71, ByShape.template114, [
       (EN.Certificate.SharedKeys.v19586,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove127),
       (EN.Certificate.SharedKeys.v28380,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove434)]⟩,
     ⟨(blockIndex 22), (blockIndex 72), ByShape.mark22, ByShape.mark72, ByShape.template114, [
       (EN.Certificate.SharedKeys.v19587,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove127),
       (EN.Certificate.SharedKeys.v28381,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove434)]⟩,
     ⟨(blockIndex 22), (blockIndex 73), ByShape.mark22, ByShape.mark73, ByShape.template114, [
       (EN.Certificate.SharedKeys.v19585,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove127),
       (EN.Certificate.SharedKeys.v28379,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove434)]⟩,
     ⟨(blockIndex 22), (blockIndex 74), ByShape.mark22, ByShape.mark74, ByShape.template114, [
       (EN.Certificate.SharedKeys.v19571,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove127),
       (EN.Certificate.SharedKeys.v28384,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove434)]⟩,
     ⟨(blockIndex 22), (blockIndex 75), ByShape.mark22, ByShape.mark75, ByShape.template114, [
       (EN.Certificate.SharedKeys.v19563,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove127),
       (EN.Certificate.SharedKeys.v28382,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove434)]⟩,
     ⟨(blockIndex 22), (blockIndex 76), ByShape.mark22, ByShape.mark76, ByShape.template114, [
       (EN.Certificate.SharedKeys.v19589,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove127),
       (EN.Certificate.SharedKeys.v28386,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove434)]⟩,
     ⟨(blockIndex 22), (blockIndex 77), ByShape.mark22, ByShape.mark77, ByShape.template114, [
       (EN.Certificate.SharedKeys.v19588,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove127),
       (EN.Certificate.SharedKeys.v28385,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove434)]⟩,
     ⟨(blockIndex 22), (blockIndex 80), ByShape.mark22, ByShape.mark80, ByShape.template141, [
       (EN.Certificate.SharedKeys.v06165,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 22), (blockIndex 81), ByShape.mark22, ByShape.mark81, ByShape.template142, [
       (EN.Certificate.SharedKeys.v18404,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove139),
       (EN.Certificate.SharedKeys.v27428,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove444)]⟩,
     ⟨(blockIndex 22), (blockIndex 85), ByShape.mark22, ByShape.mark85, ByShape.template142, [
       (EN.Certificate.SharedKeys.v18405,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove139),
       (EN.Certificate.SharedKeys.v27429,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove444)]⟩,
     ⟨(blockIndex 22), (blockIndex 86), ByShape.mark22, ByShape.mark86, ByShape.template141, [
       (EN.Certificate.SharedKeys.v06121,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 22), (blockIndex 87), ByShape.mark22, ByShape.mark87, ByShape.template142, [
       (EN.Certificate.SharedKeys.v18398,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove139),
       (EN.Certificate.SharedKeys.v27431,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove444)]⟩,
     ⟨(blockIndex 22), (blockIndex 88), ByShape.mark22, ByShape.mark88, ByShape.template141, [
       (EN.Certificate.SharedKeys.v06185,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 22), (blockIndex 89), ByShape.mark22, ByShape.mark89, ByShape.template142, [
       (EN.Certificate.SharedKeys.v18399,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove140),
       (EN.Certificate.SharedKeys.v27433,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove444)]⟩,
     ⟨(blockIndex 22), (blockIndex 90), ByShape.mark22, ByShape.mark90, ByShape.template142, [
       (EN.Certificate.SharedKeys.v18403,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove140),
       (EN.Certificate.SharedKeys.v27432,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove444)]⟩,
     ⟨(blockIndex 22), (blockIndex 91), ByShape.mark22, ByShape.mark91, ByShape.template143, [
       (EN.Certificate.SharedKeys.v19408,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove141),
       (EN.Certificate.SharedKeys.v27558,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove445)]⟩,
     ⟨(blockIndex 22), (blockIndex 92), ByShape.mark22, ByShape.mark92, ByShape.template143, [
       (EN.Certificate.SharedKeys.v19426,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove141),
       (EN.Certificate.SharedKeys.v27582,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove445)]⟩,
     ⟨(blockIndex 22), (blockIndex 93), ByShape.mark22, ByShape.mark93, ByShape.template143, [
       (EN.Certificate.SharedKeys.v19423,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove141),
       (EN.Certificate.SharedKeys.v27567,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove445)]⟩,
     ⟨(blockIndex 22), (blockIndex 94), ByShape.mark22, ByShape.mark94, ByShape.template143, [
       (EN.Certificate.SharedKeys.v19428,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove141),
       (EN.Certificate.SharedKeys.v27583,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove445)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives1696
end

section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives1728


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 22), (blockIndex 95), ByShape.mark22, ByShape.mark95, ByShape.template143, [
      (EN.Certificate.SharedKeys.v19427,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove141),
      (EN.Certificate.SharedKeys.v27575,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove445)]⟩,
     ⟨(blockIndex 22), (blockIndex 96), ByShape.mark22, ByShape.mark96, ByShape.template143, [
       (EN.Certificate.SharedKeys.v19414,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove141),
       (EN.Certificate.SharedKeys.v27585,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove445)]⟩,
     ⟨(blockIndex 22), (blockIndex 97), ByShape.mark22, ByShape.mark97, ByShape.template143, [
       (EN.Certificate.SharedKeys.v19429,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove141),
       (EN.Certificate.SharedKeys.v27587,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove445)]⟩,
     ⟨(blockIndex 22), (blockIndex 98), ByShape.mark22, ByShape.mark98, ByShape.template143, [
       (EN.Certificate.SharedKeys.v19430,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove141),
       (EN.Certificate.SharedKeys.v27586,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove445)]⟩,
     ⟨(blockIndex 22), (blockIndex 99), ByShape.mark22, ByShape.mark99, ByShape.template144, [
       (EN.Certificate.SharedKeys.v18638,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove143),
       (EN.Certificate.SharedKeys.v28283,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove447)]⟩,
     ⟨(blockIndex 22), (blockIndex 100), ByShape.mark22, ByShape.mark100, ByShape.template144, [
       (EN.Certificate.SharedKeys.v18668,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove143),
       (EN.Certificate.SharedKeys.v28296,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove447)]⟩,
     ⟨(blockIndex 22), (blockIndex 101), ByShape.mark22, ByShape.mark101, ByShape.template144, [
       (EN.Certificate.SharedKeys.v18664,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove143),
       (EN.Certificate.SharedKeys.v28288,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove447)]⟩,
     ⟨(blockIndex 22), (blockIndex 102), ByShape.mark22, ByShape.mark102, ByShape.template144, [
       (EN.Certificate.SharedKeys.v18669,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove143),
       (EN.Certificate.SharedKeys.v28297,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove447)]⟩,
     ⟨(blockIndex 22), (blockIndex 103), ByShape.mark22, ByShape.mark103, ByShape.template144, [
       (EN.Certificate.SharedKeys.v18653,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove143),
       (EN.Certificate.SharedKeys.v28299,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove447)]⟩,
     ⟨(blockIndex 22), (blockIndex 104), ByShape.mark22, ByShape.mark104, ByShape.template144, [
       (EN.Certificate.SharedKeys.v18646,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove143),
       (EN.Certificate.SharedKeys.v28291,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove448)]⟩,
     ⟨(blockIndex 22), (blockIndex 105), ByShape.mark22, ByShape.mark105, ByShape.template144, [
       (EN.Certificate.SharedKeys.v18670,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove143),
       (EN.Certificate.SharedKeys.v28301,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove447)]⟩,
     ⟨(blockIndex 22), (blockIndex 106), ByShape.mark22, ByShape.mark106, ByShape.template144, [
       (EN.Certificate.SharedKeys.v18671,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove143),
       (EN.Certificate.SharedKeys.v28300,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove447)]⟩,
     ⟨(blockIndex 22), (blockIndex 107), ByShape.mark22, ByShape.mark107, ByShape.template145, [
       (EN.Certificate.SharedKeys.v19556,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove145),
       (EN.Certificate.SharedKeys.v28370,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove450)]⟩,
     ⟨(blockIndex 22), (blockIndex 108), ByShape.mark22, ByShape.mark108, ByShape.template145, [
       (EN.Certificate.SharedKeys.v19595,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove145),
       (EN.Certificate.SharedKeys.v28397,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove450)]⟩,
     ⟨(blockIndex 22), (blockIndex 109), ByShape.mark22, ByShape.mark109, ByShape.template145, [
       (EN.Certificate.SharedKeys.v19586,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove145),
       (EN.Certificate.SharedKeys.v28380,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove450)]⟩,
     ⟨(blockIndex 22), (blockIndex 110), ByShape.mark22, ByShape.mark110, ByShape.template145, [
       (EN.Certificate.SharedKeys.v19596,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove145),
       (EN.Certificate.SharedKeys.v28398,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove450)]⟩,
     ⟨(blockIndex 22), (blockIndex 111), ByShape.mark22, ByShape.mark111, ByShape.template145, [
       (EN.Certificate.SharedKeys.v19591,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove145),
       (EN.Certificate.SharedKeys.v28389,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove450)]⟩,
     ⟨(blockIndex 22), (blockIndex 112), ByShape.mark22, ByShape.mark112, ByShape.template145, [
       (EN.Certificate.SharedKeys.v19573,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove145),
       (EN.Certificate.SharedKeys.v28401,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove450)]⟩,
     ⟨(blockIndex 22), (blockIndex 113), ByShape.mark22, ByShape.mark113, ByShape.template145, [
       (EN.Certificate.SharedKeys.v19565,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove145),
       (EN.Certificate.SharedKeys.v28399,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove450)]⟩,
     ⟨(blockIndex 22), (blockIndex 114), ByShape.mark22, ByShape.mark114, ByShape.template145, [
       (EN.Certificate.SharedKeys.v19598,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove145),
       (EN.Certificate.SharedKeys.v28403,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove450)]⟩,
     ⟨(blockIndex 22), (blockIndex 115), ByShape.mark22, ByShape.mark115, ByShape.template145, [
       (EN.Certificate.SharedKeys.v19597,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove145),
       (EN.Certificate.SharedKeys.v28402,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove450)]⟩,
     ⟨(blockIndex 22), (blockIndex 116), ByShape.mark22, ByShape.mark116, ByShape.template115, [
       (EN.Certificate.SharedKeys.v22681,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove156),
       (EN.Certificate.SharedKeys.v31313,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove461)]⟩,
     ⟨(blockIndex 22), (blockIndex 117), ByShape.mark22, ByShape.mark117, ByShape.template115, [
       (EN.Certificate.SharedKeys.v22696,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove156),
       (EN.Certificate.SharedKeys.v31331,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove461)]⟩,
     ⟨(blockIndex 22), (blockIndex 118), ByShape.mark22, ByShape.mark118, ByShape.template115, [
       (EN.Certificate.SharedKeys.v22697,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove156),
       (EN.Certificate.SharedKeys.v31332,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove461)]⟩,
     ⟨(blockIndex 22), (blockIndex 119), ByShape.mark22, ByShape.mark119, ByShape.template115, [
       (EN.Certificate.SharedKeys.v22698,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove156),
       (EN.Certificate.SharedKeys.v31333,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove461)]⟩,
     ⟨(blockIndex 22), (blockIndex 120), ByShape.mark22, ByShape.mark120, ByShape.template115, [
       (EN.Certificate.SharedKeys.v22687,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove156),
       (EN.Certificate.SharedKeys.v31326,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove461)]⟩,
     ⟨(blockIndex 22), (blockIndex 121), ByShape.mark22, ByShape.mark121, ByShape.template115, [
       (EN.Certificate.SharedKeys.v22699,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove156),
       (EN.Certificate.SharedKeys.v31337,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove461)]⟩,
     ⟨(blockIndex 22), (blockIndex 122), ByShape.mark22, ByShape.mark122, ByShape.template115, [
       (EN.Certificate.SharedKeys.v22700,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove156),
       (EN.Certificate.SharedKeys.v31334,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove461)]⟩,
     ⟨(blockIndex 22), (blockIndex 123), ByShape.mark22, ByShape.mark123, ByShape.template115, [
       (EN.Certificate.SharedKeys.v22701,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove156),
       (EN.Certificate.SharedKeys.v31335,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove461)]⟩,
     ⟨(blockIndex 22), (blockIndex 124), ByShape.mark22, ByShape.mark124, ByShape.template116, [
       (EN.Certificate.SharedKeys.v23220,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove159),
       (EN.Certificate.SharedKeys.v31654,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove463)]⟩,
     ⟨(blockIndex 22), (blockIndex 125), ByShape.mark22, ByShape.mark125, ByShape.template116, [
       (EN.Certificate.SharedKeys.v23232,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove159),
       (EN.Certificate.SharedKeys.v31680,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove463)]⟩,
     ⟨(blockIndex 22), (blockIndex 126), ByShape.mark22, ByShape.mark126, ByShape.template116, [
       (EN.Certificate.SharedKeys.v23233,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove159),
       (EN.Certificate.SharedKeys.v31681,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove463)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives1728
end

section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives1760


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 22), (blockIndex 127), ByShape.mark22, ByShape.mark127, ByShape.template116, [
      (EN.Certificate.SharedKeys.v23234,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove159),
      (EN.Certificate.SharedKeys.v31682,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove463)]⟩,
     ⟨(blockIndex 22), (blockIndex 128), ByShape.mark22, ByShape.mark128, ByShape.template116, [
       (EN.Certificate.SharedKeys.v23233,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove160),
       (EN.Certificate.SharedKeys.v31675,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove463)]⟩,
     ⟨(blockIndex 22), (blockIndex 129), ByShape.mark22, ByShape.mark129, ByShape.template116, [
       (EN.Certificate.SharedKeys.v23225,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove159),
       (EN.Certificate.SharedKeys.v31669,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove463)]⟩,
     ⟨(blockIndex 22), (blockIndex 130), ByShape.mark22, ByShape.mark130, ByShape.template116, [
       (EN.Certificate.SharedKeys.v23235,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove159),
       (EN.Certificate.SharedKeys.v31686,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove463)]⟩,
     ⟨(blockIndex 22), (blockIndex 131), ByShape.mark22, ByShape.mark131, ByShape.template116, [
       (EN.Certificate.SharedKeys.v23235,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove160),
       (EN.Certificate.SharedKeys.v31683,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove463)]⟩,
     ⟨(blockIndex 22), (blockIndex 132), ByShape.mark22, ByShape.mark132, ByShape.template116, [
       (EN.Certificate.SharedKeys.v23236,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove159),
       (EN.Certificate.SharedKeys.v31684,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove463)]⟩,
     ⟨(blockIndex 22), (blockIndex 133), ByShape.mark22, ByShape.mark133, ByShape.template117, [
       (EN.Certificate.SharedKeys.v22920,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v31353,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove467)]⟩,
     ⟨(blockIndex 22), (blockIndex 134), ByShape.mark22, ByShape.mark134, ByShape.template117, [
       (EN.Certificate.SharedKeys.v22942,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v31365,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove467)]⟩,
     ⟨(blockIndex 22), (blockIndex 135), ByShape.mark22, ByShape.mark135, ByShape.template117, [
       (EN.Certificate.SharedKeys.v22943,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v31366,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove467)]⟩,
     ⟨(blockIndex 22), (blockIndex 136), ByShape.mark22, ByShape.mark136, ByShape.template117, [
       (EN.Certificate.SharedKeys.v22944,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v31367,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove467)]⟩,
     ⟨(blockIndex 22), (blockIndex 137), ByShape.mark22, ByShape.mark137, ByShape.template117, [
       (EN.Certificate.SharedKeys.v22933,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v31362,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove468)]⟩,
     ⟨(blockIndex 22), (blockIndex 138), ByShape.mark22, ByShape.mark138, ByShape.template117, [
       (EN.Certificate.SharedKeys.v22927,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v31355,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove468)]⟩,
     ⟨(blockIndex 22), (blockIndex 139), ByShape.mark22, ByShape.mark139, ByShape.template117, [
       (EN.Certificate.SharedKeys.v22945,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v31371,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove467)]⟩,
     ⟨(blockIndex 22), (blockIndex 140), ByShape.mark22, ByShape.mark140, ByShape.template117, [
       (EN.Certificate.SharedKeys.v22946,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v31368,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove467)]⟩,
     ⟨(blockIndex 22), (blockIndex 141), ByShape.mark22, ByShape.mark141, ByShape.template117, [
       (EN.Certificate.SharedKeys.v22947,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v31369,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove467)]⟩,
     ⟨(blockIndex 22), (blockIndex 142), ByShape.mark22, ByShape.mark142, ByShape.template118, [
       (EN.Certificate.SharedKeys.v23285,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove173),
       (EN.Certificate.SharedKeys.v31703,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove470)]⟩,
     ⟨(blockIndex 22), (blockIndex 143), ByShape.mark22, ByShape.mark143, ByShape.template118, [
       (EN.Certificate.SharedKeys.v23315,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove173),
       (EN.Certificate.SharedKeys.v31720,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove470)]⟩,
     ⟨(blockIndex 22), (blockIndex 144), ByShape.mark22, ByShape.mark144, ByShape.template118, [
       (EN.Certificate.SharedKeys.v23316,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove173),
       (EN.Certificate.SharedKeys.v31721,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove470)]⟩,
     ⟨(blockIndex 22), (blockIndex 145), ByShape.mark22, ByShape.mark145, ByShape.template118, [
       (EN.Certificate.SharedKeys.v23317,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove173),
       (EN.Certificate.SharedKeys.v31722,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove470)]⟩,
     ⟨(blockIndex 22), (blockIndex 146), ByShape.mark22, ByShape.mark146, ByShape.template118, [
       (EN.Certificate.SharedKeys.v23311,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove173),
       (EN.Certificate.SharedKeys.v31717,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove470)]⟩,
     ⟨(blockIndex 22), (blockIndex 147), ByShape.mark22, ByShape.mark147, ByShape.template118, [
       (EN.Certificate.SharedKeys.v23300,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove173),
       (EN.Certificate.SharedKeys.v31713,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove471)]⟩,
     ⟨(blockIndex 22), (blockIndex 148), ByShape.mark22, ByShape.mark148, ByShape.template118, [
       (EN.Certificate.SharedKeys.v23293,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove173),
       (EN.Certificate.SharedKeys.v31705,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove471)]⟩,
     ⟨(blockIndex 22), (blockIndex 149), ByShape.mark22, ByShape.mark149, ByShape.template118, [
       (EN.Certificate.SharedKeys.v23320,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove173),
       (EN.Certificate.SharedKeys.v31726,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove470)]⟩,
     ⟨(blockIndex 22), (blockIndex 150), ByShape.mark22, ByShape.mark150, ByShape.template118, [
       (EN.Certificate.SharedKeys.v23318,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove173),
       (EN.Certificate.SharedKeys.v31723,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove470)]⟩,
     ⟨(blockIndex 22), (blockIndex 151), ByShape.mark22, ByShape.mark151, ByShape.template118, [
       (EN.Certificate.SharedKeys.v23319,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove173),
       (EN.Certificate.SharedKeys.v31724,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove470)]⟩,
     ⟨(blockIndex 22), (blockIndex 152), ByShape.mark22, ByShape.mark152, ByShape.template119, [
       (EN.Certificate.SharedKeys.v06089,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 22), (blockIndex 153), ByShape.mark22, ByShape.mark153, ByShape.template120, [
       (EN.Certificate.SharedKeys.v21775,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove208),
       (EN.Certificate.SharedKeys.v32062,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove524)]⟩,
     ⟨(blockIndex 22), (blockIndex 155), ByShape.mark22, ByShape.mark155, ByShape.template120, [
       (EN.Certificate.SharedKeys.v21781,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove208),
       (EN.Certificate.SharedKeys.v32078,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove525)]⟩,
     ⟨(blockIndex 22), (blockIndex 157), ByShape.mark22, ByShape.mark157, ByShape.template120, [
       (EN.Certificate.SharedKeys.v21782,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove208),
       (EN.Certificate.SharedKeys.v32079,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove525)]⟩,
     ⟨(blockIndex 22), (blockIndex 160), ByShape.mark22, ByShape.mark160, ByShape.template119, [
       (EN.Certificate.SharedKeys.v06120,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 22), (blockIndex 161), ByShape.mark22, ByShape.mark161, ByShape.template120, [
       (EN.Certificate.SharedKeys.v21769,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove208),
       (EN.Certificate.SharedKeys.v32068,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove525)]⟩,
     ⟨(blockIndex 22), (blockIndex 162), ByShape.mark22, ByShape.mark162, ByShape.template119, [
       (EN.Certificate.SharedKeys.v06184,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove14)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives1760
end
end

section
section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives1792


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 22), (blockIndex 163), ByShape.mark22, ByShape.mark163, ByShape.template120, [
      (EN.Certificate.SharedKeys.v21783,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove208),
      (EN.Certificate.SharedKeys.v32080,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove525)]⟩,
     ⟨(blockIndex 22), (blockIndex 164), ByShape.mark22, ByShape.mark164, ByShape.template120, [
       (EN.Certificate.SharedKeys.v21779,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove209),
       (EN.Certificate.SharedKeys.v32073,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove525)]⟩,
     ⟨(blockIndex 22), (blockIndex 165), ByShape.mark22, ByShape.mark165, ByShape.template121, [
       (EN.Certificate.SharedKeys.v24179,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove210),
       (EN.Certificate.SharedKeys.v32530,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove526)]⟩,
     ⟨(blockIndex 22), (blockIndex 166), ByShape.mark22, ByShape.mark166, ByShape.template121, [
       (EN.Certificate.SharedKeys.v24201,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove210),
       (EN.Certificate.SharedKeys.v32545,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove526)]⟩,
     ⟨(blockIndex 22), (blockIndex 167), ByShape.mark22, ByShape.mark167, ByShape.template121, [
       (EN.Certificate.SharedKeys.v24202,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove210),
       (EN.Certificate.SharedKeys.v32546,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove526)]⟩,
     ⟨(blockIndex 22), (blockIndex 168), ByShape.mark22, ByShape.mark168, ByShape.template121, [
       (EN.Certificate.SharedKeys.v24197,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove210),
       (EN.Certificate.SharedKeys.v32547,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove526)]⟩,
     ⟨(blockIndex 22), (blockIndex 169), ByShape.mark22, ByShape.mark169, ByShape.template121, [
       (EN.Certificate.SharedKeys.v24203,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove210),
       (EN.Certificate.SharedKeys.v32530,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove527)]⟩,
     ⟨(blockIndex 22), (blockIndex 170), ByShape.mark22, ByShape.mark170, ByShape.template121, [
       (EN.Certificate.SharedKeys.v24186,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove210),
       (EN.Certificate.SharedKeys.v32537,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove526)]⟩,
     ⟨(blockIndex 22), (blockIndex 171), ByShape.mark22, ByShape.mark171, ByShape.template121, [
       (EN.Certificate.SharedKeys.v24205,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove210),
       (EN.Certificate.SharedKeys.v32548,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove526)]⟩,
     ⟨(blockIndex 22), (blockIndex 172), ByShape.mark22, ByShape.mark172, ByShape.template121, [
       (EN.Certificate.SharedKeys.v24204,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove210),
       (EN.Certificate.SharedKeys.v32537,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove527)]⟩,
     ⟨(blockIndex 22), (blockIndex 173), ByShape.mark22, ByShape.mark173, ByShape.template122, [
       (EN.Certificate.SharedKeys.v22121,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove217),
       (EN.Certificate.SharedKeys.v32096,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove536)]⟩,
     ⟨(blockIndex 22), (blockIndex 174), ByShape.mark22, ByShape.mark174, ByShape.template122, [
       (EN.Certificate.SharedKeys.v22141,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove217),
       (EN.Certificate.SharedKeys.v32121,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove536)]⟩,
     ⟨(blockIndex 22), (blockIndex 175), ByShape.mark22, ByShape.mark175, ByShape.template122, [
       (EN.Certificate.SharedKeys.v22142,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove217),
       (EN.Certificate.SharedKeys.v32122,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove536)]⟩,
     ⟨(blockIndex 22), (blockIndex 176), ByShape.mark22, ByShape.mark176, ByShape.template122, [
       (EN.Certificate.SharedKeys.v22136,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove217),
       (EN.Certificate.SharedKeys.v32123,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove536)]⟩,
     ⟨(blockIndex 22), (blockIndex 177), ByShape.mark22, ByShape.mark177, ByShape.template122, [
       (EN.Certificate.SharedKeys.v22114,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove217),
       (EN.Certificate.SharedKeys.v32103,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove536)]⟩,
     ⟨(blockIndex 22), (blockIndex 178), ByShape.mark22, ByShape.mark178, ByShape.template122, [
       (EN.Certificate.SharedKeys.v22127,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove217),
       (EN.Certificate.SharedKeys.v32088,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove536)]⟩,
     ⟨(blockIndex 22), (blockIndex 179), ByShape.mark22, ByShape.mark179, ByShape.template122, [
       (EN.Certificate.SharedKeys.v22143,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove217),
       (EN.Certificate.SharedKeys.v32124,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove536)]⟩,
     ⟨(blockIndex 22), (blockIndex 180), ByShape.mark22, ByShape.mark180, ByShape.template122, [
       (EN.Certificate.SharedKeys.v22139,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove217),
       (EN.Certificate.SharedKeys.v32114,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove536)]⟩,
     ⟨(blockIndex 22), (blockIndex 181), ByShape.mark22, ByShape.mark181, ByShape.template123, [
       (EN.Certificate.SharedKeys.v24296,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove219),
       (EN.Certificate.SharedKeys.v32565,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove539)]⟩,
     ⟨(blockIndex 22), (blockIndex 182), ByShape.mark22, ByShape.mark182, ByShape.template123, [
       (EN.Certificate.SharedKeys.v24313,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove219),
       (EN.Certificate.SharedKeys.v32580,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove539)]⟩,
     ⟨(blockIndex 22), (blockIndex 183), ByShape.mark22, ByShape.mark183, ByShape.template123, [
       (EN.Certificate.SharedKeys.v24315,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove219),
       (EN.Certificate.SharedKeys.v32581,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove539)]⟩,
     ⟨(blockIndex 22), (blockIndex 184), ByShape.mark22, ByShape.mark184, ByShape.template123, [
       (EN.Certificate.SharedKeys.v24314,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove219),
       (EN.Certificate.SharedKeys.v32582,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove539)]⟩,
     ⟨(blockIndex 22), (blockIndex 185), ByShape.mark22, ByShape.mark185, ByShape.template123, [
       (EN.Certificate.SharedKeys.v24314,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove220),
       (EN.Certificate.SharedKeys.v32565,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove540)]⟩,
     ⟨(blockIndex 22), (blockIndex 186), ByShape.mark22, ByShape.mark186, ByShape.template123, [
       (EN.Certificate.SharedKeys.v24303,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove219),
       (EN.Certificate.SharedKeys.v32572,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove539)]⟩,
     ⟨(blockIndex 22), (blockIndex 187), ByShape.mark22, ByShape.mark187, ByShape.template123, [
       (EN.Certificate.SharedKeys.v24303,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove220),
       (EN.Certificate.SharedKeys.v32556,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove539)]⟩,
     ⟨(blockIndex 22), (blockIndex 188), ByShape.mark22, ByShape.mark188, ByShape.template123, [
       (EN.Certificate.SharedKeys.v24316,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove219),
       (EN.Certificate.SharedKeys.v32583,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove539)]⟩,
     ⟨(blockIndex 22), (blockIndex 189), ByShape.mark22, ByShape.mark189, ByShape.template123, [
       (EN.Certificate.SharedKeys.v24317,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove219),
       (EN.Certificate.SharedKeys.v32572,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove540)]⟩,
     ⟨(blockIndex 22), (blockIndex 190), ByShape.mark22, ByShape.mark190, ByShape.template124, [
       (EN.Certificate.SharedKeys.v25741,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove233),
       (EN.Certificate.SharedKeys.v32617,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove555)]⟩,
     ⟨(blockIndex 22), (blockIndex 191), ByShape.mark22, ByShape.mark191, ByShape.template124, [
       (EN.Certificate.SharedKeys.v25762,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove233),
       (EN.Certificate.SharedKeys.v32632,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove555)]⟩,
     ⟨(blockIndex 22), (blockIndex 192), ByShape.mark22, ByShape.mark192, ByShape.template124, [
       (EN.Certificate.SharedKeys.v25766,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove233),
       (EN.Certificate.SharedKeys.v32633,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove555)]⟩,
     ⟨(blockIndex 22), (blockIndex 193), ByShape.mark22, ByShape.mark193, ByShape.template124, [
       (EN.Certificate.SharedKeys.v25765,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove233),
       (EN.Certificate.SharedKeys.v32634,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove555)]⟩,
     ⟨(blockIndex 22), (blockIndex 194), ByShape.mark22, ByShape.mark194, ByShape.template124, [
       (EN.Certificate.SharedKeys.v25749,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove233),
       (EN.Certificate.SharedKeys.v32623,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove555)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives1792
end

section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives1824


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 22), (blockIndex 195), ByShape.mark22, ByShape.mark195, ByShape.template124, [
      (EN.Certificate.SharedKeys.v25764,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove233),
      (EN.Certificate.SharedKeys.v32635,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove555)]⟩,
     ⟨(blockIndex 22), (blockIndex 196), ByShape.mark22, ByShape.mark196, ByShape.template124, [
       (EN.Certificate.SharedKeys.v25763,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove233),
       (EN.Certificate.SharedKeys.v32593,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove555)]⟩,
     ⟨(blockIndex 22), (blockIndex 197), ByShape.mark22, ByShape.mark197, ByShape.template124, [
       (EN.Certificate.SharedKeys.v25767,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove233),
       (EN.Certificate.SharedKeys.v32602,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove555)]⟩,
     ⟨(blockIndex 22), (blockIndex 198), ByShape.mark22, ByShape.mark198, ByShape.template125, [
       (EN.Certificate.SharedKeys.v26545,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove235),
       (EN.Certificate.SharedKeys.v32749,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove558)]⟩,
     ⟨(blockIndex 22), (blockIndex 199), ByShape.mark22, ByShape.mark199, ByShape.template125, [
       (EN.Certificate.SharedKeys.v26569,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove235),
       (EN.Certificate.SharedKeys.v32764,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove558)]⟩,
     ⟨(blockIndex 22), (blockIndex 200), ByShape.mark22, ByShape.mark200, ByShape.template125, [
       (EN.Certificate.SharedKeys.v26572,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove235),
       (EN.Certificate.SharedKeys.v32765,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove558)]⟩,
     ⟨(blockIndex 22), (blockIndex 201), ByShape.mark22, ByShape.mark201, ByShape.template125, [
       (EN.Certificate.SharedKeys.v26571,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove235),
       (EN.Certificate.SharedKeys.v32766,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove558)]⟩,
     ⟨(blockIndex 22), (blockIndex 202), ByShape.mark22, ByShape.mark202, ByShape.template125, [
       (EN.Certificate.SharedKeys.v26570,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove235),
       (EN.Certificate.SharedKeys.v32715,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove558)]⟩,
     ⟨(blockIndex 22), (blockIndex 203), ByShape.mark22, ByShape.mark203, ByShape.template125, [
       (EN.Certificate.SharedKeys.v26554,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove235),
       (EN.Certificate.SharedKeys.v32755,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove558)]⟩,
     ⟨(blockIndex 22), (blockIndex 204), ByShape.mark22, ByShape.mark204, ByShape.template125, [
       (EN.Certificate.SharedKeys.v26574,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove235),
       (EN.Certificate.SharedKeys.v32767,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove558)]⟩,
     ⟨(blockIndex 22), (blockIndex 205), ByShape.mark22, ByShape.mark205, ByShape.template125, [
       (EN.Certificate.SharedKeys.v26573,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove235),
       (EN.Certificate.SharedKeys.v32725,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove558)]⟩,
     ⟨(blockIndex 22), (blockIndex 206), ByShape.mark22, ByShape.mark206, ByShape.template125, [
       (EN.Certificate.SharedKeys.v26575,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove235),
       (EN.Certificate.SharedKeys.v32734,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove558)]⟩,
     ⟨(blockIndex 22), (blockIndex 207), ByShape.mark22, ByShape.mark207, ByShape.template126, [
       (EN.Certificate.SharedKeys.v25869,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove240),
       (EN.Certificate.SharedKeys.v32683,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove563)]⟩,
     ⟨(blockIndex 22), (blockIndex 208), ByShape.mark22, ByShape.mark208, ByShape.template126, [
       (EN.Certificate.SharedKeys.v25899,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove240),
       (EN.Certificate.SharedKeys.v32698,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove563)]⟩,
     ⟨(blockIndex 22), (blockIndex 209), ByShape.mark22, ByShape.mark209, ByShape.template126, [
       (EN.Certificate.SharedKeys.v25901,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove240),
       (EN.Certificate.SharedKeys.v32699,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove563)]⟩,
     ⟨(blockIndex 22), (blockIndex 210), ByShape.mark22, ByShape.mark210, ByShape.template126, [
       (EN.Certificate.SharedKeys.v25900,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove240),
       (EN.Certificate.SharedKeys.v32700,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove563)]⟩,
     ⟨(blockIndex 22), (blockIndex 211), ByShape.mark22, ByShape.mark211, ByShape.template126, [
       (EN.Certificate.SharedKeys.v25886,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove240),
       (EN.Certificate.SharedKeys.v32689,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove563)]⟩,
     ⟨(blockIndex 22), (blockIndex 212), ByShape.mark22, ByShape.mark212, ByShape.template126, [
       (EN.Certificate.SharedKeys.v25878,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove240),
       (EN.Certificate.SharedKeys.v32649,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove563)]⟩,
     ⟨(blockIndex 22), (blockIndex 213), ByShape.mark22, ByShape.mark213, ByShape.template126, [
       (EN.Certificate.SharedKeys.v25903,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove240),
       (EN.Certificate.SharedKeys.v32701,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove563)]⟩,
     ⟨(blockIndex 22), (blockIndex 214), ByShape.mark22, ByShape.mark214, ByShape.template126, [
       (EN.Certificate.SharedKeys.v25902,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove240),
       (EN.Certificate.SharedKeys.v32659,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove563)]⟩,
     ⟨(blockIndex 22), (blockIndex 215), ByShape.mark22, ByShape.mark215, ByShape.template126, [
       (EN.Certificate.SharedKeys.v25904,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove240),
       (EN.Certificate.SharedKeys.v32668,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove563)]⟩,
     ⟨(blockIndex 22), (blockIndex 216), ByShape.mark22, ByShape.mark216, ByShape.template127, [
       (EN.Certificate.SharedKeys.v26777,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove242),
       (EN.Certificate.SharedKeys.v32827,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove566)]⟩,
     ⟨(blockIndex 22), (blockIndex 217), ByShape.mark22, ByShape.mark217, ByShape.template127, [
       (EN.Certificate.SharedKeys.v26811,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove242),
       (EN.Certificate.SharedKeys.v32842,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove566)]⟩,
     ⟨(blockIndex 22), (blockIndex 218), ByShape.mark22, ByShape.mark218, ByShape.template127, [
       (EN.Certificate.SharedKeys.v26814,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove242),
       (EN.Certificate.SharedKeys.v32843,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove566)]⟩,
     ⟨(blockIndex 22), (blockIndex 219), ByShape.mark22, ByShape.mark219, ByShape.template127, [
       (EN.Certificate.SharedKeys.v26813,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove242),
       (EN.Certificate.SharedKeys.v32844,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove566)]⟩,
     ⟨(blockIndex 22), (blockIndex 220), ByShape.mark22, ByShape.mark220, ByShape.template127, [
       (EN.Certificate.SharedKeys.v26812,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove242),
       (EN.Certificate.SharedKeys.v32793,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove566)]⟩,
     ⟨(blockIndex 22), (blockIndex 221), ByShape.mark22, ByShape.mark221, ByShape.template127, [
       (EN.Certificate.SharedKeys.v26796,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove242),
       (EN.Certificate.SharedKeys.v32833,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove566)]⟩,
     ⟨(blockIndex 22), (blockIndex 222), ByShape.mark22, ByShape.mark222, ByShape.template127, [
       (EN.Certificate.SharedKeys.v26787,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove242),
       (EN.Certificate.SharedKeys.v32782,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove566)]⟩,
     ⟨(blockIndex 22), (blockIndex 223), ByShape.mark22, ByShape.mark223, ByShape.template127, [
       (EN.Certificate.SharedKeys.v26816,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove242),
       (EN.Certificate.SharedKeys.v32845,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove566)]⟩,
     ⟨(blockIndex 22), (blockIndex 224), ByShape.mark22, ByShape.mark224, ByShape.template127, [
       (EN.Certificate.SharedKeys.v26815,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove242),
       (EN.Certificate.SharedKeys.v32803,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove566)]⟩,
     ⟨(blockIndex 22), (blockIndex 225), ByShape.mark22, ByShape.mark225, ByShape.template127, [
       (EN.Certificate.SharedKeys.v26817,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove242),
       (EN.Certificate.SharedKeys.v32812,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove566)]⟩,
     ⟨(blockIndex 22), (blockIndex 226), ByShape.mark22, ByShape.mark226, ByShape.template146, [
       (EN.Certificate.SharedKeys.v25745,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove283),
       (EN.Certificate.SharedKeys.v32618,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove600)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives1824
end

section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives1856


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 22), (blockIndex 227), ByShape.mark22, ByShape.mark227, ByShape.template146, [
      (EN.Certificate.SharedKeys.v25780,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove283),
      (EN.Certificate.SharedKeys.v32636,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove600)]⟩,
     ⟨(blockIndex 22), (blockIndex 228), ByShape.mark22, ByShape.mark228, ByShape.template146, [
       (EN.Certificate.SharedKeys.v25766,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove283),
       (EN.Certificate.SharedKeys.v32633,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove600)]⟩,
     ⟨(blockIndex 22), (blockIndex 229), ByShape.mark22, ByShape.mark229, ByShape.template146, [
       (EN.Certificate.SharedKeys.v25778,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove283),
       (EN.Certificate.SharedKeys.v32637,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove600)]⟩,
     ⟨(blockIndex 22), (blockIndex 230), ByShape.mark22, ByShape.mark230, ByShape.template146, [
       (EN.Certificate.SharedKeys.v25753,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove283),
       (EN.Certificate.SharedKeys.v32624,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove600)]⟩,
     ⟨(blockIndex 22), (blockIndex 231), ByShape.mark22, ByShape.mark231, ByShape.template146, [
       (EN.Certificate.SharedKeys.v25775,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove283),
       (EN.Certificate.SharedKeys.v32638,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove600)]⟩,
     ⟨(blockIndex 22), (blockIndex 232), ByShape.mark22, ByShape.mark232, ByShape.template146, [
       (EN.Certificate.SharedKeys.v25771,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove283),
       (EN.Certificate.SharedKeys.v32594,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove600)]⟩,
     ⟨(blockIndex 22), (blockIndex 233), ByShape.mark22, ByShape.mark233, ByShape.template146, [
       (EN.Certificate.SharedKeys.v25781,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove283),
       (EN.Certificate.SharedKeys.v32603,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove600)]⟩,
     ⟨(blockIndex 22), (blockIndex 234), ByShape.mark22, ByShape.mark234, ByShape.template147, [
       (EN.Certificate.SharedKeys.v26548,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove285),
       (EN.Certificate.SharedKeys.v32750,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove602)]⟩,
     ⟨(blockIndex 22), (blockIndex 235), ByShape.mark22, ByShape.mark235, ByShape.template147, [
       (EN.Certificate.SharedKeys.v26587,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove285),
       (EN.Certificate.SharedKeys.v32768,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove602)]⟩,
     ⟨(blockIndex 22), (blockIndex 236), ByShape.mark22, ByShape.mark236, ByShape.template147, [
       (EN.Certificate.SharedKeys.v26572,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove285),
       (EN.Certificate.SharedKeys.v32765,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove602)]⟩,
     ⟨(blockIndex 22), (blockIndex 237), ByShape.mark22, ByShape.mark237, ByShape.template147, [
       (EN.Certificate.SharedKeys.v26583,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove285),
       (EN.Certificate.SharedKeys.v32769,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove602)]⟩,
     ⟨(blockIndex 22), (blockIndex 238), ByShape.mark22, ByShape.mark238, ByShape.template147, [
       (EN.Certificate.SharedKeys.v26578,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove285),
       (EN.Certificate.SharedKeys.v32716,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove602)]⟩,
     ⟨(blockIndex 22), (blockIndex 239), ByShape.mark22, ByShape.mark239, ByShape.template147, [
       (EN.Certificate.SharedKeys.v26557,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove285),
       (EN.Certificate.SharedKeys.v32756,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove602)]⟩,
     ⟨(blockIndex 22), (blockIndex 240), ByShape.mark22, ByShape.mark240, ByShape.template147, [
       (EN.Certificate.SharedKeys.v26589,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove285),
       (EN.Certificate.SharedKeys.v32770,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove602)]⟩,
     ⟨(blockIndex 22), (blockIndex 241), ByShape.mark22, ByShape.mark241, ByShape.template147, [
       (EN.Certificate.SharedKeys.v26588,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove285),
       (EN.Certificate.SharedKeys.v32726,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove602)]⟩,
     ⟨(blockIndex 22), (blockIndex 242), ByShape.mark22, ByShape.mark242, ByShape.template147, [
       (EN.Certificate.SharedKeys.v26590,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove285),
       (EN.Certificate.SharedKeys.v32735,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove602)]⟩,
     ⟨(blockIndex 22), (blockIndex 243), ByShape.mark22, ByShape.mark243, ByShape.template148, [
       (EN.Certificate.SharedKeys.v25871,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove288),
       (EN.Certificate.SharedKeys.v32684,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove604)]⟩,
     ⟨(blockIndex 22), (blockIndex 244), ByShape.mark22, ByShape.mark244, ByShape.template148, [
       (EN.Certificate.SharedKeys.v25910,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove288),
       (EN.Certificate.SharedKeys.v32702,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove604)]⟩,
     ⟨(blockIndex 22), (blockIndex 245), ByShape.mark22, ByShape.mark245, ByShape.template148, [
       (EN.Certificate.SharedKeys.v25901,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove288),
       (EN.Certificate.SharedKeys.v32699,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove604)]⟩,
     ⟨(blockIndex 22), (blockIndex 246), ByShape.mark22, ByShape.mark246, ByShape.template148, [
       (EN.Certificate.SharedKeys.v25906,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove288),
       (EN.Certificate.SharedKeys.v32703,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove604)]⟩,
     ⟨(blockIndex 22), (blockIndex 247), ByShape.mark22, ByShape.mark247, ByShape.template148, [
       (EN.Certificate.SharedKeys.v25888,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove288),
       (EN.Certificate.SharedKeys.v32690,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove604)]⟩,
     ⟨(blockIndex 22), (blockIndex 248), ByShape.mark22, ByShape.mark248, ByShape.template148, [
       (EN.Certificate.SharedKeys.v25880,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove288),
       (EN.Certificate.SharedKeys.v32650,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove604)]⟩,
     ⟨(blockIndex 22), (blockIndex 249), ByShape.mark22, ByShape.mark249, ByShape.template148, [
       (EN.Certificate.SharedKeys.v25912,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove288),
       (EN.Certificate.SharedKeys.v32704,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove604)]⟩,
     ⟨(blockIndex 22), (blockIndex 250), ByShape.mark22, ByShape.mark250, ByShape.template148, [
       (EN.Certificate.SharedKeys.v25911,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove288),
       (EN.Certificate.SharedKeys.v32660,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove604)]⟩,
     ⟨(blockIndex 22), (blockIndex 251), ByShape.mark22, ByShape.mark251, ByShape.template148, [
       (EN.Certificate.SharedKeys.v25913,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove288),
       (EN.Certificate.SharedKeys.v32669,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove604)]⟩,
     ⟨(blockIndex 22), (blockIndex 252), ByShape.mark22, ByShape.mark252, ByShape.template149, [
       (EN.Certificate.SharedKeys.v26780,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove290),
       (EN.Certificate.SharedKeys.v32828,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove606)]⟩,
     ⟨(blockIndex 22), (blockIndex 253), ByShape.mark22, ByShape.mark253, ByShape.template149, [
       (EN.Certificate.SharedKeys.v26829,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove290),
       (EN.Certificate.SharedKeys.v32846,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove606)]⟩,
     ⟨(blockIndex 22), (blockIndex 254), ByShape.mark22, ByShape.mark254, ByShape.template149, [
       (EN.Certificate.SharedKeys.v26814,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove290),
       (EN.Certificate.SharedKeys.v32843,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove606)]⟩,
     ⟨(blockIndex 22), (blockIndex 255), ByShape.mark22, ByShape.mark255, ByShape.template149, [
       (EN.Certificate.SharedKeys.v26825,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove290),
       (EN.Certificate.SharedKeys.v32847,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove606)]⟩,
     ⟨(blockIndex 22), (blockIndex 256), ByShape.mark22, ByShape.mark256, ByShape.template149, [
       (EN.Certificate.SharedKeys.v26820,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove290),
       (EN.Certificate.SharedKeys.v32794,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove606)]⟩,
     ⟨(blockIndex 22), (blockIndex 257), ByShape.mark22, ByShape.mark257, ByShape.template149, [
       (EN.Certificate.SharedKeys.v26799,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove290),
       (EN.Certificate.SharedKeys.v32834,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove606)]⟩,
     ⟨(blockIndex 22), (blockIndex 258), ByShape.mark22, ByShape.mark258, ByShape.template149, [
       (EN.Certificate.SharedKeys.v26790,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove290),
       (EN.Certificate.SharedKeys.v32783,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove606)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives1856
end

section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives1888


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 22), (blockIndex 259), ByShape.mark22, ByShape.mark259, ByShape.template149, [
      (EN.Certificate.SharedKeys.v26831,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove290),
      (EN.Certificate.SharedKeys.v32848,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove606)]⟩,
     ⟨(blockIndex 22), (blockIndex 260), ByShape.mark22, ByShape.mark260, ByShape.template149, [
       (EN.Certificate.SharedKeys.v26830,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove290),
       (EN.Certificate.SharedKeys.v32804,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove606)]⟩,
     ⟨(blockIndex 22), (blockIndex 261), ByShape.mark22, ByShape.mark261, ByShape.template149, [
       (EN.Certificate.SharedKeys.v26832,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove290),
       (EN.Certificate.SharedKeys.v32813,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove606)]⟩,
     ⟨(blockIndex 22), (blockIndex 262), ByShape.mark22, ByShape.mark262, ByShape.template128, [
       (EN.Certificate.SharedKeys.v30420,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove313),
       (EN.Certificate.SharedKeys.v32881,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove623)]⟩,
     ⟨(blockIndex 22), (blockIndex 263), ByShape.mark22, ByShape.mark263, ByShape.template128, [
       (EN.Certificate.SharedKeys.v30438,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove313),
       (EN.Certificate.SharedKeys.v32893,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove623)]⟩,
     ⟨(blockIndex 22), (blockIndex 264), ByShape.mark22, ByShape.mark264, ByShape.template128, [
       (EN.Certificate.SharedKeys.v30439,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove313),
       (EN.Certificate.SharedKeys.v32894,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove623)]⟩,
     ⟨(blockIndex 22), (blockIndex 265), ByShape.mark22, ByShape.mark265, ByShape.template128, [
       (EN.Certificate.SharedKeys.v30440,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove313),
       (EN.Certificate.SharedKeys.v32895,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove623)]⟩,
     ⟨(blockIndex 22), (blockIndex 266), ByShape.mark22, ByShape.mark266, ByShape.template128, [
       (EN.Certificate.SharedKeys.v30427,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove313),
       (EN.Certificate.SharedKeys.v32886,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove623)]⟩,
     ⟨(blockIndex 22), (blockIndex 267), ByShape.mark22, ByShape.mark267, ByShape.template128, [
       (EN.Certificate.SharedKeys.v30444,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove313),
       (EN.Certificate.SharedKeys.v32896,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove623)]⟩,
     ⟨(blockIndex 22), (blockIndex 268), ByShape.mark22, ByShape.mark268, ByShape.template128, [
       (EN.Certificate.SharedKeys.v30441,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove313),
       (EN.Certificate.SharedKeys.v32859,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove623)]⟩,
     ⟨(blockIndex 22), (blockIndex 269), ByShape.mark22, ByShape.mark269, ByShape.template128, [
       (EN.Certificate.SharedKeys.v30442,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove313),
       (EN.Certificate.SharedKeys.v32860,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove624)]⟩,
     ⟨(blockIndex 22), (blockIndex 270), ByShape.mark22, ByShape.mark270, ByShape.template128, [
       (EN.Certificate.SharedKeys.v30443,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove313),
       (EN.Certificate.SharedKeys.v32868,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove623)]⟩,
     ⟨(blockIndex 22), (blockIndex 271), ByShape.mark22, ByShape.mark271, ByShape.template129, [
       (EN.Certificate.SharedKeys.v30895,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v32997,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove627)]⟩,
     ⟨(blockIndex 22), (blockIndex 272), ByShape.mark22, ByShape.mark272, ByShape.template129, [
       (EN.Certificate.SharedKeys.v30921,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v33009,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove627)]⟩,
     ⟨(blockIndex 22), (blockIndex 273), ByShape.mark22, ByShape.mark273, ByShape.template129, [
       (EN.Certificate.SharedKeys.v30922,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v33010,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove627)]⟩,
     ⟨(blockIndex 22), (blockIndex 274), ByShape.mark22, ByShape.mark274, ByShape.template129, [
       (EN.Certificate.SharedKeys.v30923,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v33011,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove627)]⟩,
     ⟨(blockIndex 22), (blockIndex 275), ByShape.mark22, ByShape.mark275, ByShape.template129, [
       (EN.Certificate.SharedKeys.v30916,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v32965,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove627)]⟩,
     ⟨(blockIndex 22), (blockIndex 276), ByShape.mark22, ByShape.mark276, ByShape.template129, [
       (EN.Certificate.SharedKeys.v30903,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v33002,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove627)]⟩,
     ⟨(blockIndex 22), (blockIndex 277), ByShape.mark22, ByShape.mark277, ByShape.template129, [
       (EN.Certificate.SharedKeys.v30927,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v33012,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove627)]⟩,
     ⟨(blockIndex 22), (blockIndex 278), ByShape.mark22, ByShape.mark278, ByShape.template129, [
       (EN.Certificate.SharedKeys.v30924,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v32975,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove627)]⟩,
     ⟨(blockIndex 22), (blockIndex 279), ByShape.mark22, ByShape.mark279, ByShape.template129, [
       (EN.Certificate.SharedKeys.v30925,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v32976,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove628)]⟩,
     ⟨(blockIndex 22), (blockIndex 280), ByShape.mark22, ByShape.mark280, ByShape.template129, [
       (EN.Certificate.SharedKeys.v30926,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v32984,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove627)]⟩,
     ⟨(blockIndex 22), (blockIndex 281), ByShape.mark22, ByShape.mark281, ByShape.template130, [
       (EN.Certificate.SharedKeys.v30460,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove321),
       (EN.Certificate.SharedKeys.v32939,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove639)]⟩,
     ⟨(blockIndex 22), (blockIndex 282), ByShape.mark22, ByShape.mark282, ByShape.template130, [
       (EN.Certificate.SharedKeys.v30474,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove321),
       (EN.Certificate.SharedKeys.v32951,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove639)]⟩,
     ⟨(blockIndex 22), (blockIndex 283), ByShape.mark22, ByShape.mark283, ByShape.template130, [
       (EN.Certificate.SharedKeys.v30475,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove321),
       (EN.Certificate.SharedKeys.v32952,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove639)]⟩,
     ⟨(blockIndex 22), (blockIndex 284), ByShape.mark22, ByShape.mark284, ByShape.template130, [
       (EN.Certificate.SharedKeys.v30476,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove321),
       (EN.Certificate.SharedKeys.v32953,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove639)]⟩,
     ⟨(blockIndex 22), (blockIndex 285), ByShape.mark22, ByShape.mark285, ByShape.template130, [
       (EN.Certificate.SharedKeys.v30467,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove321),
       (EN.Certificate.SharedKeys.v32944,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove639)]⟩,
     ⟨(blockIndex 22), (blockIndex 286), ByShape.mark22, ByShape.mark286, ByShape.template130, [
       (EN.Certificate.SharedKeys.v30462,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove322),
       (EN.Certificate.SharedKeys.v32907,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove639)]⟩,
     ⟨(blockIndex 22), (blockIndex 287), ByShape.mark22, ByShape.mark287, ByShape.template130, [
       (EN.Certificate.SharedKeys.v30480,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove321),
       (EN.Certificate.SharedKeys.v32954,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove639)]⟩,
     ⟨(blockIndex 22), (blockIndex 288), ByShape.mark22, ByShape.mark288, ByShape.template130, [
       (EN.Certificate.SharedKeys.v30477,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove321),
       (EN.Certificate.SharedKeys.v32917,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove639)]⟩,
     ⟨(blockIndex 22), (blockIndex 289), ByShape.mark22, ByShape.mark289, ByShape.template130, [
       (EN.Certificate.SharedKeys.v30478,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove321),
       (EN.Certificate.SharedKeys.v32918,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove640)]⟩,
     ⟨(blockIndex 22), (blockIndex 290), ByShape.mark22, ByShape.mark290, ByShape.template130, [
       (EN.Certificate.SharedKeys.v30479,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove321),
       (EN.Certificate.SharedKeys.v32926,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove639)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives1888
end

section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives1920


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 22), (blockIndex 291), ByShape.mark22, ByShape.mark291, ByShape.template131, [
      (EN.Certificate.SharedKeys.v30944,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove324),
      (EN.Certificate.SharedKeys.v33066,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove645)]⟩,
     ⟨(blockIndex 22), (blockIndex 292), ByShape.mark22, ByShape.mark292, ByShape.template131, [
       (EN.Certificate.SharedKeys.v30964,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove324),
       (EN.Certificate.SharedKeys.v33078,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove645)]⟩,
     ⟨(blockIndex 22), (blockIndex 293), ByShape.mark22, ByShape.mark293, ByShape.template131, [
       (EN.Certificate.SharedKeys.v30965,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove324),
       (EN.Certificate.SharedKeys.v33079,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove645)]⟩,
     ⟨(blockIndex 22), (blockIndex 294), ByShape.mark22, ByShape.mark294, ByShape.template131, [
       (EN.Certificate.SharedKeys.v30966,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove324),
       (EN.Certificate.SharedKeys.v33080,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove645)]⟩,
     ⟨(blockIndex 22), (blockIndex 295), ByShape.mark22, ByShape.mark295, ByShape.template131, [
       (EN.Certificate.SharedKeys.v30961,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove324),
       (EN.Certificate.SharedKeys.v33034,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove645)]⟩,
     ⟨(blockIndex 22), (blockIndex 296), ByShape.mark22, ByShape.mark296, ByShape.template131, [
       (EN.Certificate.SharedKeys.v30952,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove324),
       (EN.Certificate.SharedKeys.v33071,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove645)]⟩,
     ⟨(blockIndex 22), (blockIndex 297), ByShape.mark22, ByShape.mark297, ByShape.template131, [
       (EN.Certificate.SharedKeys.v30946,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove325),
       (EN.Certificate.SharedKeys.v33024,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove645)]⟩,
     ⟨(blockIndex 22), (blockIndex 298), ByShape.mark22, ByShape.mark298, ByShape.template131, [
       (EN.Certificate.SharedKeys.v30970,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove324),
       (EN.Certificate.SharedKeys.v33081,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove645)]⟩,
     ⟨(blockIndex 22), (blockIndex 299), ByShape.mark22, ByShape.mark299, ByShape.template131, [
       (EN.Certificate.SharedKeys.v30967,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove324),
       (EN.Certificate.SharedKeys.v33044,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove645)]⟩,
     ⟨(blockIndex 22), (blockIndex 300), ByShape.mark22, ByShape.mark300, ByShape.template131, [
       (EN.Certificate.SharedKeys.v30968,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove324),
       (EN.Certificate.SharedKeys.v33045,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove646)]⟩,
     ⟨(blockIndex 22), (blockIndex 301), ByShape.mark22, ByShape.mark301, ByShape.template131, [
       (EN.Certificate.SharedKeys.v30969,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove324),
       (EN.Certificate.SharedKeys.v33053,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove645)]⟩,
     ⟨(blockIndex 25), (blockIndex 25), ByShape.mark25, ByShape.mark25, ByShape.template82, [
       (EN.Certificate.SharedKeys.v02422,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove6)]⟩,
     ⟨(blockIndex 25), (blockIndex 26), ByShape.mark25, ByShape.mark26, ByShape.template83, [
       (EN.Certificate.SharedKeys.v06194,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 25), (blockIndex 27), ByShape.mark25, ByShape.mark27, ByShape.template82, [
       (EN.Certificate.SharedKeys.v02463,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove6)]⟩,
     ⟨(blockIndex 25), (blockIndex 28), ByShape.mark25, ByShape.mark28, ByShape.template83, [
       (EN.Certificate.SharedKeys.v06130,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 25), (blockIndex 29), ByShape.mark25, ByShape.mark29, ByShape.template83, [
       (EN.Certificate.SharedKeys.v06155,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 25), (blockIndex 30), ByShape.mark25, ByShape.mark30, ByShape.template82, [
       (EN.Certificate.SharedKeys.v02479,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove6)]⟩,
     ⟨(blockIndex 25), (blockIndex 31), ByShape.mark25, ByShape.mark31, ByShape.template83, [
       (EN.Certificate.SharedKeys.v06200,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 25), (blockIndex 32), ByShape.mark25, ByShape.mark32, ByShape.template84, [
       (EN.Certificate.SharedKeys.v07312,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 25), (blockIndex 33), ByShape.mark25, ByShape.mark33, ByShape.template84, [
       (EN.Certificate.SharedKeys.v07341,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 25), (blockIndex 35), ByShape.mark25, ByShape.mark35, ByShape.template84, [
       (EN.Certificate.SharedKeys.v07360,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 25), (blockIndex 36), ByShape.mark25, ByShape.mark36, ByShape.template84, [
       (EN.Certificate.SharedKeys.v07365,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 25), (blockIndex 37), ByShape.mark25, ByShape.mark37, ByShape.template84, [
       (EN.Certificate.SharedKeys.v07371,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 25), (blockIndex 38), ByShape.mark25, ByShape.mark38, ByShape.template84, [
       (EN.Certificate.SharedKeys.v07377,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 25), (blockIndex 39), ByShape.mark25, ByShape.mark39, ByShape.template84, [
       (EN.Certificate.SharedKeys.v07383,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 25), (blockIndex 44), ByShape.mark25, ByShape.mark44, ByShape.template85, [
       (EN.Certificate.SharedKeys.v02439,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 25), (blockIndex 45), ByShape.mark25, ByShape.mark45, ByShape.template86, [
       (EN.Certificate.SharedKeys.v06178,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 25), (blockIndex 48), ByShape.mark25, ByShape.mark48, ByShape.template85, [
       (EN.Certificate.SharedKeys.v02465,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove7)]⟩,
     ⟨(blockIndex 25), (blockIndex 49), ByShape.mark25, ByShape.mark49, ByShape.template86, [
       (EN.Certificate.SharedKeys.v06185,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 25), (blockIndex 50), ByShape.mark25, ByShape.mark50, ByShape.template85, [
       (EN.Certificate.SharedKeys.v02481,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove7)]⟩,
     ⟨(blockIndex 25), (blockIndex 51), ByShape.mark25, ByShape.mark51, ByShape.template86, [
       (EN.Certificate.SharedKeys.v06121,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 25), (blockIndex 52), ByShape.mark25, ByShape.mark52, ByShape.template86, [
       (EN.Certificate.SharedKeys.v06146,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove19)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives1920
end

section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives1952


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 25), (blockIndex 53), ByShape.mark25, ByShape.mark53, ByShape.template87, [
      (EN.Certificate.SharedKeys.v07333,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 25), (blockIndex 54), ByShape.mark25, ByShape.mark54, ByShape.template87, [
       (EN.Certificate.SharedKeys.v07304,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 25), (blockIndex 55), ByShape.mark25, ByShape.mark55, ByShape.template87, [
       (EN.Certificate.SharedKeys.v07339,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 25), (blockIndex 56), ByShape.mark25, ByShape.mark56, ByShape.template87, [
       (EN.Certificate.SharedKeys.v07327,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 25), (blockIndex 57), ByShape.mark25, ByShape.mark57, ByShape.template87, [
       (EN.Certificate.SharedKeys.v07339,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove23)]⟩,
     ⟨(blockIndex 25), (blockIndex 58), ByShape.mark25, ByShape.mark58, ByShape.template87, [
       (EN.Certificate.SharedKeys.v07352,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 25), (blockIndex 59), ByShape.mark25, ByShape.mark59, ByShape.template87, [
       (EN.Certificate.SharedKeys.v07346,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 25), (blockIndex 60), ByShape.mark25, ByShape.mark60, ByShape.template87, [
       (EN.Certificate.SharedKeys.v07346,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove23)]⟩,
     ⟨(blockIndex 25), (blockIndex 61), ByShape.mark25, ByShape.mark61, ByShape.template88, [
       (EN.Certificate.SharedKeys.v09636,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 25), (blockIndex 62), ByShape.mark25, ByShape.mark62, ByShape.template88, [
       (EN.Certificate.SharedKeys.v09628,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove25)]⟩,
     ⟨(blockIndex 25), (blockIndex 63), ByShape.mark25, ByShape.mark63, ByShape.template88, [
       (EN.Certificate.SharedKeys.v09676,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove25)]⟩,
     ⟨(blockIndex 25), (blockIndex 64), ByShape.mark25, ByShape.mark64, ByShape.template88, [
       (EN.Certificate.SharedKeys.v09670,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove25)]⟩,
     ⟨(blockIndex 25), (blockIndex 65), ByShape.mark25, ByShape.mark65, ByShape.template88, [
       (EN.Certificate.SharedKeys.v09703,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove25)]⟩,
     ⟨(blockIndex 25), (blockIndex 66), ByShape.mark25, ByShape.mark66, ByShape.template88, [
       (EN.Certificate.SharedKeys.v09696,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove25)]⟩,
     ⟨(blockIndex 25), (blockIndex 67), ByShape.mark25, ByShape.mark67, ByShape.template88, [
       (EN.Certificate.SharedKeys.v09689,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove25)]⟩,
     ⟨(blockIndex 25), (blockIndex 68), ByShape.mark25, ByShape.mark68, ByShape.template88, [
       (EN.Certificate.SharedKeys.v09682,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove25)]⟩,
     ⟨(blockIndex 25), (blockIndex 69), ByShape.mark25, ByShape.mark69, ByShape.template89, [
       (EN.Certificate.SharedKeys.v10082,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 25), (blockIndex 70), ByShape.mark25, ByShape.mark70, ByShape.template89, [
       (EN.Certificate.SharedKeys.v10074,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove27)]⟩,
     ⟨(blockIndex 25), (blockIndex 71), ByShape.mark25, ByShape.mark71, ByShape.template89, [
       (EN.Certificate.SharedKeys.v10148,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove27)]⟩,
     ⟨(blockIndex 25), (blockIndex 72), ByShape.mark25, ByShape.mark72, ByShape.template89, [
       (EN.Certificate.SharedKeys.v10142,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove27)]⟩,
     ⟨(blockIndex 25), (blockIndex 73), ByShape.mark25, ByShape.mark73, ByShape.template89, [
       (EN.Certificate.SharedKeys.v10121,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove27)]⟩,
     ⟨(blockIndex 25), (blockIndex 74), ByShape.mark25, ByShape.mark74, ByShape.template89, [
       (EN.Certificate.SharedKeys.v10175,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove27)]⟩,
     ⟨(blockIndex 25), (blockIndex 75), ByShape.mark25, ByShape.mark75, ByShape.template89, [
       (EN.Certificate.SharedKeys.v10168,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove27)]⟩,
     ⟨(blockIndex 25), (blockIndex 76), ByShape.mark25, ByShape.mark76, ByShape.template89, [
       (EN.Certificate.SharedKeys.v10161,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove27)]⟩,
     ⟨(blockIndex 25), (blockIndex 77), ByShape.mark25, ByShape.mark77, ByShape.template89, [
       (EN.Certificate.SharedKeys.v10154,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove27)]⟩,
     ⟨(blockIndex 25), (blockIndex 116), ByShape.mark25, ByShape.mark116, ByShape.template90, [
       (EN.Certificate.SharedKeys.v12349,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 25), (blockIndex 117), ByShape.mark25, ByShape.mark117, ByShape.template90, [
       (EN.Certificate.SharedKeys.v12342,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 25), (blockIndex 119), ByShape.mark25, ByShape.mark119, ByShape.template90, [
       (EN.Certificate.SharedKeys.v12336,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 25), (blockIndex 120), ByShape.mark25, ByShape.mark120, ByShape.template90, [
       (EN.Certificate.SharedKeys.v12354,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 25), (blockIndex 121), ByShape.mark25, ByShape.mark121, ByShape.template90, [
       (EN.Certificate.SharedKeys.v12360,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 25), (blockIndex 122), ByShape.mark25, ByShape.mark122, ByShape.template90, [
       (EN.Certificate.SharedKeys.v12366,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 25), (blockIndex 124), ByShape.mark25, ByShape.mark124, ByShape.template91, [
       (EN.Certificate.SharedKeys.v12457,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove41)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives1952
end

section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives1984


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 25), (blockIndex 125), ByShape.mark25, ByShape.mark125, ByShape.template91, [
      (EN.Certificate.SharedKeys.v12451,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove41)]⟩,
     ⟨(blockIndex 25), (blockIndex 127), ByShape.mark25, ByShape.mark127, ByShape.template91, [
       (EN.Certificate.SharedKeys.v12446,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove41)]⟩,
     ⟨(blockIndex 25), (blockIndex 128), ByShape.mark25, ByShape.mark128, ByShape.template91, [
       (EN.Certificate.SharedKeys.v12451,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove43)]⟩,
     ⟨(blockIndex 25), (blockIndex 129), ByShape.mark25, ByShape.mark129, ByShape.template91, [
       (EN.Certificate.SharedKeys.v12461,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove41)]⟩,
     ⟨(blockIndex 25), (blockIndex 130), ByShape.mark25, ByShape.mark130, ByShape.template91, [
       (EN.Certificate.SharedKeys.v12466,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove41)]⟩,
     ⟨(blockIndex 25), (blockIndex 131), ByShape.mark25, ByShape.mark131, ByShape.template91, [
       (EN.Certificate.SharedKeys.v12466,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 25), (blockIndex 133), ByShape.mark25, ByShape.mark133, ByShape.template92, [
       (EN.Certificate.SharedKeys.v12847,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 25), (blockIndex 134), ByShape.mark25, ByShape.mark134, ByShape.template92, [
       (EN.Certificate.SharedKeys.v12892,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 25), (blockIndex 136), ByShape.mark25, ByShape.mark136, ByShape.template92, [
       (EN.Certificate.SharedKeys.v12933,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 25), (blockIndex 137), ByShape.mark25, ByShape.mark137, ByShape.template92, [
       (EN.Certificate.SharedKeys.v12945,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 25), (blockIndex 138), ByShape.mark25, ByShape.mark138, ByShape.template92, [
       (EN.Certificate.SharedKeys.v12939,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 25), (blockIndex 139), ByShape.mark25, ByShape.mark139, ByShape.template92, [
       (EN.Certificate.SharedKeys.v12958,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 25), (blockIndex 140), ByShape.mark25, ByShape.mark140, ByShape.template92, [
       (EN.Certificate.SharedKeys.v12952,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 25), (blockIndex 142), ByShape.mark25, ByShape.mark142, ByShape.template93, [
       (EN.Certificate.SharedKeys.v13162,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove45)]⟩,
     ⟨(blockIndex 25), (blockIndex 143), ByShape.mark25, ByShape.mark143, ByShape.template93, [
       (EN.Certificate.SharedKeys.v13251,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove45)]⟩,
     ⟨(blockIndex 25), (blockIndex 145), ByShape.mark25, ByShape.mark145, ByShape.template93, [
       (EN.Certificate.SharedKeys.v13292,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove45)]⟩,
     ⟨(blockIndex 25), (blockIndex 146), ByShape.mark25, ByShape.mark146, ByShape.template93, [
       (EN.Certificate.SharedKeys.v13206,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove45)]⟩,
     ⟨(blockIndex 25), (blockIndex 147), ByShape.mark25, ByShape.mark147, ByShape.template93, [
       (EN.Certificate.SharedKeys.v13304,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove45)]⟩,
     ⟨(blockIndex 25), (blockIndex 148), ByShape.mark25, ByShape.mark148, ByShape.template93, [
       (EN.Certificate.SharedKeys.v13298,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove45)]⟩,
     ⟨(blockIndex 25), (blockIndex 149), ByShape.mark25, ByShape.mark149, ByShape.template93, [
       (EN.Certificate.SharedKeys.v13317,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove45)]⟩,
     ⟨(blockIndex 25), (blockIndex 150), ByShape.mark25, ByShape.mark150, ByShape.template93, [
       (EN.Certificate.SharedKeys.v13311,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove45)]⟩,
     ⟨(blockIndex 25), (blockIndex 152), ByShape.mark25, ByShape.mark152, ByShape.template94, [
       (EN.Certificate.SharedKeys.v02456,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 25), (blockIndex 153), ByShape.mark25, ByShape.mark153, ByShape.template95, [
       (EN.Certificate.SharedKeys.v06096,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 25), (blockIndex 160), ByShape.mark25, ByShape.mark160, ByShape.template94, [
       (EN.Certificate.SharedKeys.v02469,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove6)]⟩,
     ⟨(blockIndex 25), (blockIndex 161), ByShape.mark25, ByShape.mark161, ByShape.template95, [
       (EN.Certificate.SharedKeys.v06077,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 25), (blockIndex 162), ByShape.mark25, ByShape.mark162, ByShape.template94, [
       (EN.Certificate.SharedKeys.v02485,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove6)]⟩,
     ⟨(blockIndex 25), (blockIndex 163), ByShape.mark25, ByShape.mark163, ByShape.template95, [
       (EN.Certificate.SharedKeys.v06102,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 25), (blockIndex 164), ByShape.mark25, ByShape.mark164, ByShape.template95, [
       (EN.Certificate.SharedKeys.v06083,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 25), (blockIndex 165), ByShape.mark25, ByShape.mark165, ByShape.template96, [
       (EN.Certificate.SharedKeys.v07310,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 25), (blockIndex 166), ByShape.mark25, ByShape.mark166, ByShape.template96, [
       (EN.Certificate.SharedKeys.v07303,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove48)]⟩,
     ⟨(blockIndex 25), (blockIndex 168), ByShape.mark25, ByShape.mark168, ByShape.template96, [
       (EN.Certificate.SharedKeys.v07298,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove48)]⟩,
     ⟨(blockIndex 25), (blockIndex 169), ByShape.mark25, ByShape.mark169, ByShape.template96, [
       (EN.Certificate.SharedKeys.v07309,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove48)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives1984
end

section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives2016


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 25), (blockIndex 170), ByShape.mark25, ByShape.mark170, ByShape.template96, [
      (EN.Certificate.SharedKeys.v07316,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 25), (blockIndex 171), ByShape.mark25, ByShape.mark171, ByShape.template96, [
       (EN.Certificate.SharedKeys.v07321,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove48)]⟩,
     ⟨(blockIndex 25), (blockIndex 172), ByShape.mark25, ByShape.mark172, ByShape.template96, [
       (EN.Certificate.SharedKeys.v07315,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove48)]⟩,
     ⟨(blockIndex 25), (blockIndex 173), ByShape.mark25, ByShape.mark173, ByShape.template97, [
       (EN.Certificate.SharedKeys.v12381,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove50)]⟩,
     ⟨(blockIndex 25), (blockIndex 174), ByShape.mark25, ByShape.mark174, ByShape.template97, [
       (EN.Certificate.SharedKeys.v12344,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove50)]⟩,
     ⟨(blockIndex 25), (blockIndex 176), ByShape.mark25, ByShape.mark176, ByShape.template97, [
       (EN.Certificate.SharedKeys.v12375,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove50)]⟩,
     ⟨(blockIndex 25), (blockIndex 177), ByShape.mark25, ByShape.mark177, ByShape.template97, [
       (EN.Certificate.SharedKeys.v12392,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove50)]⟩,
     ⟨(blockIndex 25), (blockIndex 178), ByShape.mark25, ByShape.mark178, ByShape.template97, [
       (EN.Certificate.SharedKeys.v12404,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove50)]⟩,
     ⟨(blockIndex 25), (blockIndex 179), ByShape.mark25, ByShape.mark179, ByShape.template97, [
       (EN.Certificate.SharedKeys.v12386,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove50)]⟩,
     ⟨(blockIndex 25), (blockIndex 180), ByShape.mark25, ByShape.mark180, ByShape.template97, [
       (EN.Certificate.SharedKeys.v12398,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove50)]⟩,
     ⟨(blockIndex 25), (blockIndex 181), ByShape.mark25, ByShape.mark181, ByShape.template98, [
       (EN.Certificate.SharedKeys.v12479,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove53)]⟩,
     ⟨(blockIndex 25), (blockIndex 182), ByShape.mark25, ByShape.mark182, ByShape.template98, [
       (EN.Certificate.SharedKeys.v12452,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove55)]⟩,
     ⟨(blockIndex 25), (blockIndex 184), ByShape.mark25, ByShape.mark184, ByShape.template98, [
       (EN.Certificate.SharedKeys.v12473,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove55)]⟩,
     ⟨(blockIndex 25), (blockIndex 185), ByShape.mark25, ByShape.mark185, ByShape.template98, [
       (EN.Certificate.SharedKeys.v12478,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove56)]⟩,
     ⟨(blockIndex 25), (blockIndex 186), ByShape.mark25, ByShape.mark186, ByShape.template98, [
       (EN.Certificate.SharedKeys.v12489,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove53)]⟩,
     ⟨(blockIndex 25), (blockIndex 187), ByShape.mark25, ByShape.mark187, ByShape.template98, [
       (EN.Certificate.SharedKeys.v12494,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove55)]⟩,
     ⟨(blockIndex 25), (blockIndex 188), ByShape.mark25, ByShape.mark188, ByShape.template98, [
       (EN.Certificate.SharedKeys.v12483,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove55)]⟩,
     ⟨(blockIndex 25), (blockIndex 189), ByShape.mark25, ByShape.mark189, ByShape.template98, [
       (EN.Certificate.SharedKeys.v12488,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove55)]⟩,
     ⟨(blockIndex 25), (blockIndex 190), ByShape.mark25, ByShape.mark190, ByShape.template99, [
       (EN.Certificate.SharedKeys.v09632,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove58)]⟩,
     ⟨(blockIndex 25), (blockIndex 191), ByShape.mark25, ByShape.mark191, ByShape.template99, [
       (EN.Certificate.SharedKeys.v09620,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove58)]⟩,
     ⟨(blockIndex 25), (blockIndex 192), ByShape.mark25, ByShape.mark192, ByShape.template99, [
       (EN.Certificate.SharedKeys.v09625,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove58)]⟩,
     ⟨(blockIndex 25), (blockIndex 193), ByShape.mark25, ByShape.mark193, ByShape.template99, [
       (EN.Certificate.SharedKeys.v09613,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove58)]⟩,
     ⟨(blockIndex 25), (blockIndex 194), ByShape.mark25, ByShape.mark194, ByShape.template99, [
       (EN.Certificate.SharedKeys.v09646,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove58)]⟩,
     ⟨(blockIndex 25), (blockIndex 195), ByShape.mark25, ByShape.mark195, ByShape.template99, [
       (EN.Certificate.SharedKeys.v09660,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove58)]⟩,
     ⟨(blockIndex 25), (blockIndex 196), ByShape.mark25, ByShape.mark196, ByShape.template99, [
       (EN.Certificate.SharedKeys.v09653,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove58)]⟩,
     ⟨(blockIndex 25), (blockIndex 197), ByShape.mark25, ByShape.mark197, ByShape.template99, [
       (EN.Certificate.SharedKeys.v09639,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove58)]⟩,
     ⟨(blockIndex 25), (blockIndex 198), ByShape.mark25, ByShape.mark198, ByShape.template100, [
       (EN.Certificate.SharedKeys.v10078,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 25), (blockIndex 199), ByShape.mark25, ByShape.mark199, ByShape.template100, [
       (EN.Certificate.SharedKeys.v10059,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 25), (blockIndex 200), ByShape.mark25, ByShape.mark200, ByShape.template100, [
       (EN.Certificate.SharedKeys.v10071,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 25), (blockIndex 201), ByShape.mark25, ByShape.mark201, ByShape.template100, [
       (EN.Certificate.SharedKeys.v10052,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 25), (blockIndex 202), ByShape.mark25, ByShape.mark202, ByShape.template100, [
       (EN.Certificate.SharedKeys.v10064,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 25), (blockIndex 203), ByShape.mark25, ByShape.mark203, ByShape.template100, [
       (EN.Certificate.SharedKeys.v10092,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove60)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives2016
end
end

section
section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives2048


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 25), (blockIndex 204), ByShape.mark25, ByShape.mark204, ByShape.template100, [
      (EN.Certificate.SharedKeys.v10106,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 25), (blockIndex 205), ByShape.mark25, ByShape.mark205, ByShape.template100, [
       (EN.Certificate.SharedKeys.v10099,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 25), (blockIndex 206), ByShape.mark25, ByShape.mark206, ByShape.template100, [
       (EN.Certificate.SharedKeys.v10085,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 25), (blockIndex 207), ByShape.mark25, ByShape.mark207, ByShape.template101, [
       (EN.Certificate.SharedKeys.v12883,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove62)]⟩,
     ⟨(blockIndex 25), (blockIndex 208), ByShape.mark25, ByShape.mark208, ByShape.template101, [
       (EN.Certificate.SharedKeys.v12838,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove62)]⟩,
     ⟨(blockIndex 25), (blockIndex 209), ByShape.mark25, ByShape.mark209, ByShape.template101, [
       (EN.Certificate.SharedKeys.v12889,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove62)]⟩,
     ⟨(blockIndex 25), (blockIndex 210), ByShape.mark25, ByShape.mark210, ByShape.template101, [
       (EN.Certificate.SharedKeys.v12876,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove62)]⟩,
     ⟨(blockIndex 25), (blockIndex 211), ByShape.mark25, ByShape.mark211, ByShape.template101, [
       (EN.Certificate.SharedKeys.v12924,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove62)]⟩,
     ⟨(blockIndex 25), (blockIndex 212), ByShape.mark25, ByShape.mark212, ByShape.template101, [
       (EN.Certificate.SharedKeys.v12917,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove62)]⟩,
     ⟨(blockIndex 25), (blockIndex 213), ByShape.mark25, ByShape.mark213, ByShape.template101, [
       (EN.Certificate.SharedKeys.v12903,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove62)]⟩,
     ⟨(blockIndex 25), (blockIndex 214), ByShape.mark25, ByShape.mark214, ByShape.template101, [
       (EN.Certificate.SharedKeys.v12896,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove62)]⟩,
     ⟨(blockIndex 25), (blockIndex 215), ByShape.mark25, ByShape.mark215, ByShape.template101, [
       (EN.Certificate.SharedKeys.v12910,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove62)]⟩,
     ⟨(blockIndex 25), (blockIndex 216), ByShape.mark25, ByShape.mark216, ByShape.template102, [
       (EN.Certificate.SharedKeys.v13242,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove64)]⟩,
     ⟨(blockIndex 25), (blockIndex 217), ByShape.mark25, ByShape.mark217, ByShape.template102, [
       (EN.Certificate.SharedKeys.v13153,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove64)]⟩,
     ⟨(blockIndex 25), (blockIndex 218), ByShape.mark25, ByShape.mark218, ByShape.template102, [
       (EN.Certificate.SharedKeys.v13248,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove64)]⟩,
     ⟨(blockIndex 25), (blockIndex 219), ByShape.mark25, ByShape.mark219, ByShape.template102, [
       (EN.Certificate.SharedKeys.v13235,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove64)]⟩,
     ⟨(blockIndex 25), (blockIndex 220), ByShape.mark25, ByShape.mark220, ByShape.template102, [
       (EN.Certificate.SharedKeys.v13197,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove64)]⟩,
     ⟨(blockIndex 25), (blockIndex 221), ByShape.mark25, ByShape.mark221, ByShape.template102, [
       (EN.Certificate.SharedKeys.v13283,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove64)]⟩,
     ⟨(blockIndex 25), (blockIndex 222), ByShape.mark25, ByShape.mark222, ByShape.template102, [
       (EN.Certificate.SharedKeys.v13276,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove64)]⟩,
     ⟨(blockIndex 25), (blockIndex 223), ByShape.mark25, ByShape.mark223, ByShape.template102, [
       (EN.Certificate.SharedKeys.v13262,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove64)]⟩,
     ⟨(blockIndex 25), (blockIndex 224), ByShape.mark25, ByShape.mark224, ByShape.template102, [
       (EN.Certificate.SharedKeys.v13255,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove64)]⟩,
     ⟨(blockIndex 25), (blockIndex 225), ByShape.mark25, ByShape.mark225, ByShape.template102, [
       (EN.Certificate.SharedKeys.v13269,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove64)]⟩,
     ⟨(blockIndex 25), (blockIndex 262), ByShape.mark25, ByShape.mark262, ByShape.template103, [
       (EN.Certificate.SharedKeys.v12844,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove73)]⟩,
     ⟨(blockIndex 25), (blockIndex 263), ByShape.mark25, ByShape.mark263, ByShape.template103, [
       (EN.Certificate.SharedKeys.v12837,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove73)]⟩,
     ⟨(blockIndex 25), (blockIndex 265), ByShape.mark25, ByShape.mark265, ByShape.template103, [
       (EN.Certificate.SharedKeys.v12831,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove73)]⟩,
     ⟨(blockIndex 25), (blockIndex 266), ByShape.mark25, ByShape.mark266, ByShape.template103, [
       (EN.Certificate.SharedKeys.v12856,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove73)]⟩,
     ⟨(blockIndex 25), (blockIndex 267), ByShape.mark25, ByShape.mark267, ByShape.template103, [
       (EN.Certificate.SharedKeys.v12869,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove73)]⟩,
     ⟨(blockIndex 25), (blockIndex 268), ByShape.mark25, ByShape.mark268, ByShape.template103, [
       (EN.Certificate.SharedKeys.v12862,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove73)]⟩,
     ⟨(blockIndex 25), (blockIndex 270), ByShape.mark25, ByShape.mark270, ByShape.template103, [
       (EN.Certificate.SharedKeys.v12850,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove73)]⟩,
     ⟨(blockIndex 25), (blockIndex 271), ByShape.mark25, ByShape.mark271, ByShape.template104, [
       (EN.Certificate.SharedKeys.v13159,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove74)]⟩,
     ⟨(blockIndex 25), (blockIndex 272), ByShape.mark25, ByShape.mark272, ByShape.template104, [
       (EN.Certificate.SharedKeys.v13152,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove74)]⟩,
     ⟨(blockIndex 25), (blockIndex 274), ByShape.mark25, ByShape.mark274, ByShape.template104, [
       (EN.Certificate.SharedKeys.v13140,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove74)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives2048
end

section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives2080


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 25), (blockIndex 275), ByShape.mark25, ByShape.mark275, ByShape.template104, [
      (EN.Certificate.SharedKeys.v13146,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove74)]⟩,
     ⟨(blockIndex 25), (blockIndex 276), ByShape.mark25, ByShape.mark276, ByShape.template104, [
       (EN.Certificate.SharedKeys.v13171,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove74)]⟩,
     ⟨(blockIndex 25), (blockIndex 277), ByShape.mark25, ByShape.mark277, ByShape.template104, [
       (EN.Certificate.SharedKeys.v13184,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove74)]⟩,
     ⟨(blockIndex 25), (blockIndex 278), ByShape.mark25, ByShape.mark278, ByShape.template104, [
       (EN.Certificate.SharedKeys.v13177,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove74)]⟩,
     ⟨(blockIndex 25), (blockIndex 280), ByShape.mark25, ByShape.mark280, ByShape.template104, [
       (EN.Certificate.SharedKeys.v13165,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove74)]⟩,
     ⟨(blockIndex 25), (blockIndex 281), ByShape.mark25, ByShape.mark281, ByShape.template105, [
       (EN.Certificate.SharedKeys.v14503,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove78)]⟩,
     ⟨(blockIndex 25), (blockIndex 282), ByShape.mark25, ByShape.mark282, ByShape.template105, [
       (EN.Certificate.SharedKeys.v14498,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove78)]⟩,
     ⟨(blockIndex 25), (blockIndex 284), ByShape.mark25, ByShape.mark284, ByShape.template105, [
       (EN.Certificate.SharedKeys.v14492,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove78)]⟩,
     ⟨(blockIndex 25), (blockIndex 285), ByShape.mark25, ByShape.mark285, ByShape.template105, [
       (EN.Certificate.SharedKeys.v14521,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove78)]⟩,
     ⟨(blockIndex 25), (blockIndex 286), ByShape.mark25, ByShape.mark286, ByShape.template105, [
       (EN.Certificate.SharedKeys.v14517,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove78)]⟩,
     ⟨(blockIndex 25), (blockIndex 287), ByShape.mark25, ByShape.mark287, ByShape.template105, [
       (EN.Certificate.SharedKeys.v14527,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove78)]⟩,
     ⟨(blockIndex 25), (blockIndex 288), ByShape.mark25, ByShape.mark288, ByShape.template105, [
       (EN.Certificate.SharedKeys.v14513,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove78)]⟩,
     ⟨(blockIndex 25), (blockIndex 290), ByShape.mark25, ByShape.mark290, ByShape.template105, [
       (EN.Certificate.SharedKeys.v14508,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove78)]⟩,
     ⟨(blockIndex 25), (blockIndex 291), ByShape.mark25, ByShape.mark291, ByShape.template106, [
       (EN.Certificate.SharedKeys.v14564,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove86)]⟩,
     ⟨(blockIndex 25), (blockIndex 292), ByShape.mark25, ByShape.mark292, ByShape.template106, [
       (EN.Certificate.SharedKeys.v14559,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove86)]⟩,
     ⟨(blockIndex 25), (blockIndex 294), ByShape.mark25, ByShape.mark294, ByShape.template106, [
       (EN.Certificate.SharedKeys.v14553,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove86)]⟩,
     ⟨(blockIndex 25), (blockIndex 295), ByShape.mark25, ByShape.mark295, ByShape.template106, [
       (EN.Certificate.SharedKeys.v14543,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove86)]⟩,
     ⟨(blockIndex 25), (blockIndex 296), ByShape.mark25, ByShape.mark296, ByShape.template106, [
       (EN.Certificate.SharedKeys.v14582,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove86)]⟩,
     ⟨(blockIndex 25), (blockIndex 297), ByShape.mark25, ByShape.mark297, ByShape.template106, [
       (EN.Certificate.SharedKeys.v14578,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove86)]⟩,
     ⟨(blockIndex 25), (blockIndex 298), ByShape.mark25, ByShape.mark298, ByShape.template106, [
       (EN.Certificate.SharedKeys.v14588,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove86)]⟩,
     ⟨(blockIndex 25), (blockIndex 299), ByShape.mark25, ByShape.mark299, ByShape.template106, [
       (EN.Certificate.SharedKeys.v14574,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove86)]⟩,
     ⟨(blockIndex 25), (blockIndex 301), ByShape.mark25, ByShape.mark301, ByShape.template106, [
       (EN.Certificate.SharedKeys.v14569,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove86)]⟩,
     ⟨(blockIndex 26), (blockIndex 26), ByShape.mark26, ByShape.mark26, ByShape.template107, [
       (EN.Certificate.SharedKeys.v16547,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove96),
       (EN.Certificate.SharedKeys.v25149,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove413)]⟩,
     ⟨(blockIndex 26), (blockIndex 27), ByShape.mark26, ByShape.mark27, ByShape.template108, [
       (EN.Certificate.SharedKeys.v06130,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 26), (blockIndex 28), ByShape.mark26, ByShape.mark28, ByShape.template107, [
       (EN.Certificate.SharedKeys.v16536,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove96),
       (EN.Certificate.SharedKeys.v25150,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove414)]⟩,
     ⟨(blockIndex 26), (blockIndex 29), ByShape.mark26, ByShape.mark29, ByShape.template107, [
       (EN.Certificate.SharedKeys.v16541,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove97),
       (EN.Certificate.SharedKeys.v25146,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove415)]⟩,
     ⟨(blockIndex 26), (blockIndex 30), ByShape.mark26, ByShape.mark30, ByShape.template108, [
       (EN.Certificate.SharedKeys.v06200,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 26), (blockIndex 31), ByShape.mark26, ByShape.mark31, ByShape.template107, [
       (EN.Certificate.SharedKeys.v16548,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove96),
       (EN.Certificate.SharedKeys.v25151,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove413)]⟩,
     ⟨(blockIndex 26), (blockIndex 32), ByShape.mark26, ByShape.mark32, ByShape.template109, [
       (EN.Certificate.SharedKeys.v17300,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove98),
       (EN.Certificate.SharedKeys.v25195,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove416)]⟩,
     ⟨(blockIndex 26), (blockIndex 33), ByShape.mark26, ByShape.mark33, ByShape.template109, [
       (EN.Certificate.SharedKeys.v17315,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove98),
       (EN.Certificate.SharedKeys.v25204,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove416)]⟩,
     ⟨(blockIndex 26), (blockIndex 35), ByShape.mark26, ByShape.mark35, ByShape.template109, [
       (EN.Certificate.SharedKeys.v17317,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove98),
       (EN.Certificate.SharedKeys.v25217,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove416)]⟩,
     ⟨(blockIndex 26), (blockIndex 36), ByShape.mark26, ByShape.mark36, ByShape.template109, [
       (EN.Certificate.SharedKeys.v17318,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove98),
       (EN.Certificate.SharedKeys.v25211,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove416)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives2080
end

section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives2112


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 26), (blockIndex 37), ByShape.mark26, ByShape.mark37, ByShape.template109, [
      (EN.Certificate.SharedKeys.v17306,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove98),
      (EN.Certificate.SharedKeys.v25220,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove416)]⟩,
     ⟨(blockIndex 26), (blockIndex 38), ByShape.mark26, ByShape.mark38, ByShape.template109, [
       (EN.Certificate.SharedKeys.v17307,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove99),
       (EN.Certificate.SharedKeys.v25218,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove416)]⟩,
     ⟨(blockIndex 26), (blockIndex 39), ByShape.mark26, ByShape.mark39, ByShape.template109, [
       (EN.Certificate.SharedKeys.v17319,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove98),
       (EN.Certificate.SharedKeys.v25221,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove416)]⟩,
     ⟨(blockIndex 26), (blockIndex 45), ByShape.mark26, ByShape.mark45, ByShape.template111, [
       (EN.Certificate.SharedKeys.v18405,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove109),
       (EN.Certificate.SharedKeys.v27429,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove422)]⟩,
     ⟨(blockIndex 26), (blockIndex 48), ByShape.mark26, ByShape.mark48, ByShape.template110, [
       (EN.Certificate.SharedKeys.v06128,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove15)]⟩,
     ⟨(blockIndex 26), (blockIndex 49), ByShape.mark26, ByShape.mark49, ByShape.template111, [
       (EN.Certificate.SharedKeys.v18399,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove109),
       (EN.Certificate.SharedKeys.v27433,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove423)]⟩,
     ⟨(blockIndex 26), (blockIndex 50), ByShape.mark26, ByShape.mark50, ByShape.template110, [
       (EN.Certificate.SharedKeys.v06198,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove15)]⟩,
     ⟨(blockIndex 26), (blockIndex 51), ByShape.mark26, ByShape.mark51, ByShape.template111, [
       (EN.Certificate.SharedKeys.v18398,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove110),
       (EN.Certificate.SharedKeys.v27431,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove423)]⟩,
     ⟨(blockIndex 26), (blockIndex 52), ByShape.mark26, ByShape.mark52, ByShape.template111, [
       (EN.Certificate.SharedKeys.v18402,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove110),
       (EN.Certificate.SharedKeys.v27430,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove423)]⟩,
     ⟨(blockIndex 26), (blockIndex 53), ByShape.mark26, ByShape.mark53, ByShape.template112, [
       (EN.Certificate.SharedKeys.v19409,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove111),
       (EN.Certificate.SharedKeys.v27559,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove424)]⟩,
     ⟨(blockIndex 26), (blockIndex 54), ByShape.mark26, ByShape.mark54, ByShape.template112, [
       (EN.Certificate.SharedKeys.v19424,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove111),
       (EN.Certificate.SharedKeys.v27568,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove424)]⟩,
     ⟨(blockIndex 26), (blockIndex 55), ByShape.mark26, ByShape.mark55, ByShape.template112, [
       (EN.Certificate.SharedKeys.v19428,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove111),
       (EN.Certificate.SharedKeys.v27583,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove424)]⟩,
     ⟨(blockIndex 26), (blockIndex 56), ByShape.mark26, ByShape.mark56, ByShape.template112, [
       (EN.Certificate.SharedKeys.v19431,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove111),
       (EN.Certificate.SharedKeys.v27589,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove424)]⟩,
     ⟨(blockIndex 26), (blockIndex 57), ByShape.mark26, ByShape.mark57, ByShape.template112, [
       (EN.Certificate.SharedKeys.v19428,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove112),
       (EN.Certificate.SharedKeys.v27576,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove424)]⟩,
     ⟨(blockIndex 26), (blockIndex 58), ByShape.mark26, ByShape.mark58, ByShape.template112, [
       (EN.Certificate.SharedKeys.v19415,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove111),
       (EN.Certificate.SharedKeys.v27591,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove424)]⟩,
     ⟨(blockIndex 26), (blockIndex 59), ByShape.mark26, ByShape.mark59, ByShape.template112, [
       (EN.Certificate.SharedKeys.v19432,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove111),
       (EN.Certificate.SharedKeys.v27593,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove424)]⟩,
     ⟨(blockIndex 26), (blockIndex 60), ByShape.mark26, ByShape.mark60, ByShape.template112, [
       (EN.Certificate.SharedKeys.v19432,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove112),
       (EN.Certificate.SharedKeys.v27592,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove424)]⟩,
     ⟨(blockIndex 26), (blockIndex 61), ByShape.mark26, ByShape.mark61, ByShape.template113, [
       (EN.Certificate.SharedKeys.v18639,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove124),
       (EN.Certificate.SharedKeys.v28284,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove431)]⟩,
     ⟨(blockIndex 26), (blockIndex 62), ByShape.mark26, ByShape.mark62, ByShape.template113, [
       (EN.Certificate.SharedKeys.v18665,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove124),
       (EN.Certificate.SharedKeys.v28289,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove431)]⟩,
     ⟨(blockIndex 26), (blockIndex 63), ByShape.mark26, ByShape.mark63, ByShape.template113, [
       (EN.Certificate.SharedKeys.v18669,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove124),
       (EN.Certificate.SharedKeys.v28297,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove431)]⟩,
     ⟨(blockIndex 26), (blockIndex 64), ByShape.mark26, ByShape.mark64, ByShape.template113, [
       (EN.Certificate.SharedKeys.v18672,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove124),
       (EN.Certificate.SharedKeys.v28303,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove431)]⟩,
     ⟨(blockIndex 26), (blockIndex 65), ByShape.mark26, ByShape.mark65, ByShape.template113, [
       (EN.Certificate.SharedKeys.v18654,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove124),
       (EN.Certificate.SharedKeys.v28304,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove432)]⟩,
     ⟨(blockIndex 26), (blockIndex 66), ByShape.mark26, ByShape.mark66, ByShape.template113, [
       (EN.Certificate.SharedKeys.v18647,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove124),
       (EN.Certificate.SharedKeys.v28292,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove432)]⟩,
     ⟨(blockIndex 26), (blockIndex 67), ByShape.mark26, ByShape.mark67, ByShape.template113, [
       (EN.Certificate.SharedKeys.v18673,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove124),
       (EN.Certificate.SharedKeys.v28306,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove431)]⟩,
     ⟨(blockIndex 26), (blockIndex 68), ByShape.mark26, ByShape.mark68, ByShape.template113, [
       (EN.Certificate.SharedKeys.v18674,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove124),
       (EN.Certificate.SharedKeys.v28305,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove431)]⟩,
     ⟨(blockIndex 26), (blockIndex 69), ByShape.mark26, ByShape.mark69, ByShape.template114, [
       (EN.Certificate.SharedKeys.v19557,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove127),
       (EN.Certificate.SharedKeys.v28371,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove434)]⟩,
     ⟨(blockIndex 26), (blockIndex 70), ByShape.mark26, ByShape.mark70, ByShape.template114, [
       (EN.Certificate.SharedKeys.v19587,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove127),
       (EN.Certificate.SharedKeys.v28381,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove434)]⟩,
     ⟨(blockIndex 26), (blockIndex 71), ByShape.mark26, ByShape.mark71, ByShape.template114, [
       (EN.Certificate.SharedKeys.v19596,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove127),
       (EN.Certificate.SharedKeys.v28398,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove434)]⟩,
     ⟨(blockIndex 26), (blockIndex 72), ByShape.mark26, ByShape.mark72, ByShape.template114, [
       (EN.Certificate.SharedKeys.v19599,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove127),
       (EN.Certificate.SharedKeys.v28405,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove434)]⟩,
     ⟨(blockIndex 26), (blockIndex 73), ByShape.mark26, ByShape.mark73, ByShape.template114, [
       (EN.Certificate.SharedKeys.v19592,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove127),
       (EN.Certificate.SharedKeys.v28390,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove434)]⟩,
     ⟨(blockIndex 26), (blockIndex 74), ByShape.mark26, ByShape.mark74, ByShape.template114, [
       (EN.Certificate.SharedKeys.v19574,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove127),
       (EN.Certificate.SharedKeys.v28408,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove434)]⟩,
     ⟨(blockIndex 26), (blockIndex 75), ByShape.mark26, ByShape.mark75, ByShape.template114, [
       (EN.Certificate.SharedKeys.v19566,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove127),
       (EN.Certificate.SharedKeys.v28406,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove434)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives2112
end

section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives2144


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 26), (blockIndex 76), ByShape.mark26, ByShape.mark76, ByShape.template114, [
      (EN.Certificate.SharedKeys.v19601,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove127),
      (EN.Certificate.SharedKeys.v28410,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove434)]⟩,
     ⟨(blockIndex 26), (blockIndex 77), ByShape.mark26, ByShape.mark77, ByShape.template114, [
       (EN.Certificate.SharedKeys.v19600,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove127),
       (EN.Certificate.SharedKeys.v28409,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove434)]⟩,
     ⟨(blockIndex 26), (blockIndex 116), ByShape.mark26, ByShape.mark116, ByShape.template115, [
       (EN.Certificate.SharedKeys.v22682,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove156),
       (EN.Certificate.SharedKeys.v31314,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove461)]⟩,
     ⟨(blockIndex 26), (blockIndex 117), ByShape.mark26, ByShape.mark117, ByShape.template115, [
       (EN.Certificate.SharedKeys.v22698,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove156),
       (EN.Certificate.SharedKeys.v31333,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove461)]⟩,
     ⟨(blockIndex 26), (blockIndex 119), ByShape.mark26, ByShape.mark119, ByShape.template115, [
       (EN.Certificate.SharedKeys.v22702,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove156),
       (EN.Certificate.SharedKeys.v31338,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove461)]⟩,
     ⟨(blockIndex 26), (blockIndex 120), ByShape.mark26, ByShape.mark120, ByShape.template115, [
       (EN.Certificate.SharedKeys.v22688,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove156),
       (EN.Certificate.SharedKeys.v31327,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove461)]⟩,
     ⟨(blockIndex 26), (blockIndex 121), ByShape.mark26, ByShape.mark121, ByShape.template115, [
       (EN.Certificate.SharedKeys.v22703,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove156),
       (EN.Certificate.SharedKeys.v31341,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove461)]⟩,
     ⟨(blockIndex 26), (blockIndex 122), ByShape.mark26, ByShape.mark122, ByShape.template115, [
       (EN.Certificate.SharedKeys.v22704,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove156),
       (EN.Certificate.SharedKeys.v31339,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove461)]⟩,
     ⟨(blockIndex 26), (blockIndex 124), ByShape.mark26, ByShape.mark124, ByShape.template116, [
       (EN.Certificate.SharedKeys.v23221,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove159),
       (EN.Certificate.SharedKeys.v31655,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove463)]⟩,
     ⟨(blockIndex 26), (blockIndex 125), ByShape.mark26, ByShape.mark125, ByShape.template116, [
       (EN.Certificate.SharedKeys.v23234,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove159),
       (EN.Certificate.SharedKeys.v31682,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove463)]⟩,
     ⟨(blockIndex 26), (blockIndex 127), ByShape.mark26, ByShape.mark127, ByShape.template116, [
       (EN.Certificate.SharedKeys.v23237,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove159),
       (EN.Certificate.SharedKeys.v31687,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove463)]⟩,
     ⟨(blockIndex 26), (blockIndex 128), ByShape.mark26, ByShape.mark128, ByShape.template116, [
       (EN.Certificate.SharedKeys.v23234,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove161),
       (EN.Certificate.SharedKeys.v31676,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove463)]⟩,
     ⟨(blockIndex 26), (blockIndex 129), ByShape.mark26, ByShape.mark129, ByShape.template116, [
       (EN.Certificate.SharedKeys.v23226,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove159),
       (EN.Certificate.SharedKeys.v31670,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove463)]⟩,
     ⟨(blockIndex 26), (blockIndex 130), ByShape.mark26, ByShape.mark130, ByShape.template116, [
       (EN.Certificate.SharedKeys.v23238,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove159),
       (EN.Certificate.SharedKeys.v31690,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove463)]⟩,
     ⟨(blockIndex 26), (blockIndex 131), ByShape.mark26, ByShape.mark131, ByShape.template116, [
       (EN.Certificate.SharedKeys.v23238,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove160),
       (EN.Certificate.SharedKeys.v31688,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove463)]⟩,
     ⟨(blockIndex 26), (blockIndex 133), ByShape.mark26, ByShape.mark133, ByShape.template117, [
       (EN.Certificate.SharedKeys.v22921,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v31354,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove467)]⟩,
     ⟨(blockIndex 26), (blockIndex 134), ByShape.mark26, ByShape.mark134, ByShape.template117, [
       (EN.Certificate.SharedKeys.v22944,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v31367,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove467)]⟩,
     ⟨(blockIndex 26), (blockIndex 136), ByShape.mark26, ByShape.mark136, ByShape.template117, [
       (EN.Certificate.SharedKeys.v22948,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v31372,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove467)]⟩,
     ⟨(blockIndex 26), (blockIndex 137), ByShape.mark26, ByShape.mark137, ByShape.template117, [
       (EN.Certificate.SharedKeys.v22934,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v31363,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove468)]⟩,
     ⟨(blockIndex 26), (blockIndex 138), ByShape.mark26, ByShape.mark138, ByShape.template117, [
       (EN.Certificate.SharedKeys.v22928,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v31356,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove468)]⟩,
     ⟨(blockIndex 26), (blockIndex 139), ByShape.mark26, ByShape.mark139, ByShape.template117, [
       (EN.Certificate.SharedKeys.v22949,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v31374,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove467)]⟩,
     ⟨(blockIndex 26), (blockIndex 140), ByShape.mark26, ByShape.mark140, ByShape.template117, [
       (EN.Certificate.SharedKeys.v22950,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v31370,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove468)]⟩,
     ⟨(blockIndex 26), (blockIndex 142), ByShape.mark26, ByShape.mark142, ByShape.template118, [
       (EN.Certificate.SharedKeys.v23286,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove173),
       (EN.Certificate.SharedKeys.v31704,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove470)]⟩,
     ⟨(blockIndex 26), (blockIndex 143), ByShape.mark26, ByShape.mark143, ByShape.template118, [
       (EN.Certificate.SharedKeys.v23317,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove173),
       (EN.Certificate.SharedKeys.v31722,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove470)]⟩,
     ⟨(blockIndex 26), (blockIndex 145), ByShape.mark26, ByShape.mark145, ByShape.template118, [
       (EN.Certificate.SharedKeys.v23321,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove173),
       (EN.Certificate.SharedKeys.v31727,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove470)]⟩,
     ⟨(blockIndex 26), (blockIndex 146), ByShape.mark26, ByShape.mark146, ByShape.template118, [
       (EN.Certificate.SharedKeys.v23312,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove173),
       (EN.Certificate.SharedKeys.v31718,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove470)]⟩,
     ⟨(blockIndex 26), (blockIndex 147), ByShape.mark26, ByShape.mark147, ByShape.template118, [
       (EN.Certificate.SharedKeys.v23301,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove173),
       (EN.Certificate.SharedKeys.v31714,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove471)]⟩,
     ⟨(blockIndex 26), (blockIndex 148), ByShape.mark26, ByShape.mark148, ByShape.template118, [
       (EN.Certificate.SharedKeys.v23294,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove173),
       (EN.Certificate.SharedKeys.v31706,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove471)]⟩,
     ⟨(blockIndex 26), (blockIndex 149), ByShape.mark26, ByShape.mark149, ByShape.template118, [
       (EN.Certificate.SharedKeys.v23323,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove173),
       (EN.Certificate.SharedKeys.v31729,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove470)]⟩,
     ⟨(blockIndex 26), (blockIndex 150), ByShape.mark26, ByShape.mark150, ByShape.template118, [
       (EN.Certificate.SharedKeys.v23322,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove173),
       (EN.Certificate.SharedKeys.v31725,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove471)]⟩,
     ⟨(blockIndex 26), (blockIndex 153), ByShape.mark26, ByShape.mark153, ByShape.template120, [
       (EN.Certificate.SharedKeys.v21773,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove208),
       (EN.Certificate.SharedKeys.v32063,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove525)]⟩,
     ⟨(blockIndex 26), (blockIndex 160), ByShape.mark26, ByShape.mark160, ByShape.template119, [
       (EN.Certificate.SharedKeys.v06127,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove14)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives2144
end

section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives2176


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 26), (blockIndex 161), ByShape.mark26, ByShape.mark161, ByShape.template120, [
      (EN.Certificate.SharedKeys.v21767,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove209),
      (EN.Certificate.SharedKeys.v32058,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove525)]⟩,
     ⟨(blockIndex 26), (blockIndex 162), ByShape.mark26, ByShape.mark162, ByShape.template119, [
       (EN.Certificate.SharedKeys.v06197,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 26), (blockIndex 163), ByShape.mark26, ByShape.mark163, ByShape.template120, [
       (EN.Certificate.SharedKeys.v21776,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove209),
       (EN.Certificate.SharedKeys.v32064,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove525)]⟩,
     ⟨(blockIndex 26), (blockIndex 164), ByShape.mark26, ByShape.mark164, ByShape.template120, [
       (EN.Certificate.SharedKeys.v21772,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove209),
       (EN.Certificate.SharedKeys.v32059,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove525)]⟩,
     ⟨(blockIndex 26), (blockIndex 165), ByShape.mark26, ByShape.mark165, ByShape.template121, [
       (EN.Certificate.SharedKeys.v24178,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove210),
       (EN.Certificate.SharedKeys.v32531,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove526)]⟩,
     ⟨(blockIndex 26), (blockIndex 166), ByShape.mark26, ByShape.mark166, ByShape.template121, [
       (EN.Certificate.SharedKeys.v24197,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove210),
       (EN.Certificate.SharedKeys.v32547,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove526)]⟩,
     ⟨(blockIndex 26), (blockIndex 168), ByShape.mark26, ByShape.mark168, ByShape.template121, [
       (EN.Certificate.SharedKeys.v24196,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove210),
       (EN.Certificate.SharedKeys.v32549,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove526)]⟩,
     ⟨(blockIndex 26), (blockIndex 169), ByShape.mark26, ByShape.mark169, ByShape.template121, [
       (EN.Certificate.SharedKeys.v24198,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove210),
       (EN.Certificate.SharedKeys.v32531,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove527)]⟩,
     ⟨(blockIndex 26), (blockIndex 170), ByShape.mark26, ByShape.mark170, ByShape.template121, [
       (EN.Certificate.SharedKeys.v24185,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove210),
       (EN.Certificate.SharedKeys.v32538,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove526)]⟩,
     ⟨(blockIndex 26), (blockIndex 171), ByShape.mark26, ByShape.mark171, ByShape.template121, [
       (EN.Certificate.SharedKeys.v24200,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove210),
       (EN.Certificate.SharedKeys.v32550,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove526)]⟩,
     ⟨(blockIndex 26), (blockIndex 172), ByShape.mark26, ByShape.mark172, ByShape.template121, [
       (EN.Certificate.SharedKeys.v24199,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove210),
       (EN.Certificate.SharedKeys.v32538,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove527)]⟩,
     ⟨(blockIndex 26), (blockIndex 173), ByShape.mark26, ByShape.mark173, ByShape.template122, [
       (EN.Certificate.SharedKeys.v22119,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove217),
       (EN.Certificate.SharedKeys.v32097,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove536)]⟩,
     ⟨(blockIndex 26), (blockIndex 174), ByShape.mark26, ByShape.mark174, ByShape.template122, [
       (EN.Certificate.SharedKeys.v22136,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove217),
       (EN.Certificate.SharedKeys.v32123,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove536)]⟩,
     ⟨(blockIndex 26), (blockIndex 176), ByShape.mark26, ByShape.mark176, ByShape.template122, [
       (EN.Certificate.SharedKeys.v22134,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove217),
       (EN.Certificate.SharedKeys.v32125,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove536)]⟩,
     ⟨(blockIndex 26), (blockIndex 177), ByShape.mark26, ByShape.mark177, ByShape.template122, [
       (EN.Certificate.SharedKeys.v22112,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove217),
       (EN.Certificate.SharedKeys.v32104,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove536)]⟩,
     ⟨(blockIndex 26), (blockIndex 178), ByShape.mark26, ByShape.mark178, ByShape.template122, [
       (EN.Certificate.SharedKeys.v22125,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove217),
       (EN.Certificate.SharedKeys.v32089,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove536)]⟩,
     ⟨(blockIndex 26), (blockIndex 179), ByShape.mark26, ByShape.mark179, ByShape.template122, [
       (EN.Certificate.SharedKeys.v22137,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove217),
       (EN.Certificate.SharedKeys.v32126,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove536)]⟩,
     ⟨(blockIndex 26), (blockIndex 180), ByShape.mark26, ByShape.mark180, ByShape.template122, [
       (EN.Certificate.SharedKeys.v22135,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove217),
       (EN.Certificate.SharedKeys.v32115,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove536)]⟩,
     ⟨(blockIndex 26), (blockIndex 181), ByShape.mark26, ByShape.mark181, ByShape.template123, [
       (EN.Certificate.SharedKeys.v24297,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove219),
       (EN.Certificate.SharedKeys.v32566,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove539)]⟩,
     ⟨(blockIndex 26), (blockIndex 182), ByShape.mark26, ByShape.mark182, ByShape.template123, [
       (EN.Certificate.SharedKeys.v24314,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove219),
       (EN.Certificate.SharedKeys.v32582,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove539)]⟩,
     ⟨(blockIndex 26), (blockIndex 184), ByShape.mark26, ByShape.mark184, ByShape.template123, [
       (EN.Certificate.SharedKeys.v24318,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove219),
       (EN.Certificate.SharedKeys.v32584,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove539)]⟩,
     ⟨(blockIndex 26), (blockIndex 185), ByShape.mark26, ByShape.mark185, ByShape.template123, [
       (EN.Certificate.SharedKeys.v24319,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove219),
       (EN.Certificate.SharedKeys.v32566,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove540)]⟩,
     ⟨(blockIndex 26), (blockIndex 186), ByShape.mark26, ByShape.mark186, ByShape.template123, [
       (EN.Certificate.SharedKeys.v24304,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove219),
       (EN.Certificate.SharedKeys.v32573,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove539)]⟩,
     ⟨(blockIndex 26), (blockIndex 187), ByShape.mark26, ByShape.mark187, ByShape.template123, [
       (EN.Certificate.SharedKeys.v24305,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove220),
       (EN.Certificate.SharedKeys.v32557,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove539)]⟩,
     ⟨(blockIndex 26), (blockIndex 188), ByShape.mark26, ByShape.mark188, ByShape.template123, [
       (EN.Certificate.SharedKeys.v24320,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove219),
       (EN.Certificate.SharedKeys.v32585,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove539)]⟩,
     ⟨(blockIndex 26), (blockIndex 189), ByShape.mark26, ByShape.mark189, ByShape.template123, [
       (EN.Certificate.SharedKeys.v24321,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove219),
       (EN.Certificate.SharedKeys.v32573,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove540)]⟩,
     ⟨(blockIndex 26), (blockIndex 190), ByShape.mark26, ByShape.mark190, ByShape.template124, [
       (EN.Certificate.SharedKeys.v25744,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove233),
       (EN.Certificate.SharedKeys.v32619,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove555)]⟩,
     ⟨(blockIndex 26), (blockIndex 191), ByShape.mark26, ByShape.mark191, ByShape.template124, [
       (EN.Certificate.SharedKeys.v25765,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove233),
       (EN.Certificate.SharedKeys.v32634,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove555)]⟩,
     ⟨(blockIndex 26), (blockIndex 192), ByShape.mark26, ByShape.mark192, ByShape.template124, [
       (EN.Certificate.SharedKeys.v25778,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove233),
       (EN.Certificate.SharedKeys.v32637,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove555)]⟩,
     ⟨(blockIndex 26), (blockIndex 193), ByShape.mark26, ByShape.mark193, ByShape.template124, [
       (EN.Certificate.SharedKeys.v25777,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove233),
       (EN.Certificate.SharedKeys.v32639,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove555)]⟩,
     ⟨(blockIndex 26), (blockIndex 194), ByShape.mark26, ByShape.mark194, ByShape.template124, [
       (EN.Certificate.SharedKeys.v25752,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove233),
       (EN.Certificate.SharedKeys.v32625,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove555)]⟩,
     ⟨(blockIndex 26), (blockIndex 195), ByShape.mark26, ByShape.mark195, ByShape.template124, [
       (EN.Certificate.SharedKeys.v25774,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove233),
       (EN.Certificate.SharedKeys.v32640,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove555)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives2176
end

section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives2208


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 26), (blockIndex 196), ByShape.mark26, ByShape.mark196, ByShape.template124, [
      (EN.Certificate.SharedKeys.v25770,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove233),
      (EN.Certificate.SharedKeys.v32595,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove555)]⟩,
     ⟨(blockIndex 26), (blockIndex 197), ByShape.mark26, ByShape.mark197, ByShape.template124, [
       (EN.Certificate.SharedKeys.v25779,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove233),
       (EN.Certificate.SharedKeys.v32604,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove555)]⟩,
     ⟨(blockIndex 26), (blockIndex 198), ByShape.mark26, ByShape.mark198, ByShape.template125, [
       (EN.Certificate.SharedKeys.v26547,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove235),
       (EN.Certificate.SharedKeys.v32751,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove558)]⟩,
     ⟨(blockIndex 26), (blockIndex 199), ByShape.mark26, ByShape.mark199, ByShape.template125, [
       (EN.Certificate.SharedKeys.v26571,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove235),
       (EN.Certificate.SharedKeys.v32766,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove558)]⟩,
     ⟨(blockIndex 26), (blockIndex 200), ByShape.mark26, ByShape.mark200, ByShape.template125, [
       (EN.Certificate.SharedKeys.v26583,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove235),
       (EN.Certificate.SharedKeys.v32769,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove558)]⟩,
     ⟨(blockIndex 26), (blockIndex 201), ByShape.mark26, ByShape.mark201, ByShape.template125, [
       (EN.Certificate.SharedKeys.v26582,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove235),
       (EN.Certificate.SharedKeys.v32771,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove558)]⟩,
     ⟨(blockIndex 26), (blockIndex 202), ByShape.mark26, ByShape.mark202, ByShape.template125, [
       (EN.Certificate.SharedKeys.v26577,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove235),
       (EN.Certificate.SharedKeys.v32717,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove558)]⟩,
     ⟨(blockIndex 26), (blockIndex 203), ByShape.mark26, ByShape.mark203, ByShape.template125, [
       (EN.Certificate.SharedKeys.v26556,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove235),
       (EN.Certificate.SharedKeys.v32757,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove558)]⟩,
     ⟨(blockIndex 26), (blockIndex 204), ByShape.mark26, ByShape.mark204, ByShape.template125, [
       (EN.Certificate.SharedKeys.v26585,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove235),
       (EN.Certificate.SharedKeys.v32772,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove558)]⟩,
     ⟨(blockIndex 26), (blockIndex 205), ByShape.mark26, ByShape.mark205, ByShape.template125, [
       (EN.Certificate.SharedKeys.v26584,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove235),
       (EN.Certificate.SharedKeys.v32727,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove558)]⟩,
     ⟨(blockIndex 26), (blockIndex 206), ByShape.mark26, ByShape.mark206, ByShape.template125, [
       (EN.Certificate.SharedKeys.v26586,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove235),
       (EN.Certificate.SharedKeys.v32736,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove558)]⟩,
     ⟨(blockIndex 26), (blockIndex 207), ByShape.mark26, ByShape.mark207, ByShape.template126, [
       (EN.Certificate.SharedKeys.v25870,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove240),
       (EN.Certificate.SharedKeys.v32685,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove563)]⟩,
     ⟨(blockIndex 26), (blockIndex 208), ByShape.mark26, ByShape.mark208, ByShape.template126, [
       (EN.Certificate.SharedKeys.v25900,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove240),
       (EN.Certificate.SharedKeys.v32700,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove563)]⟩,
     ⟨(blockIndex 26), (blockIndex 209), ByShape.mark26, ByShape.mark209, ByShape.template126, [
       (EN.Certificate.SharedKeys.v25906,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove240),
       (EN.Certificate.SharedKeys.v32703,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove563)]⟩,
     ⟨(blockIndex 26), (blockIndex 210), ByShape.mark26, ByShape.mark210, ByShape.template126, [
       (EN.Certificate.SharedKeys.v25905,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove240),
       (EN.Certificate.SharedKeys.v32705,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove563)]⟩,
     ⟨(blockIndex 26), (blockIndex 211), ByShape.mark26, ByShape.mark211, ByShape.template126, [
       (EN.Certificate.SharedKeys.v25887,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove240),
       (EN.Certificate.SharedKeys.v32691,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove563)]⟩,
     ⟨(blockIndex 26), (blockIndex 212), ByShape.mark26, ByShape.mark212, ByShape.template126, [
       (EN.Certificate.SharedKeys.v25879,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove240),
       (EN.Certificate.SharedKeys.v32651,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove563)]⟩,
     ⟨(blockIndex 26), (blockIndex 213), ByShape.mark26, ByShape.mark213, ByShape.template126, [
       (EN.Certificate.SharedKeys.v25908,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove240),
       (EN.Certificate.SharedKeys.v32706,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove563)]⟩,
     ⟨(blockIndex 26), (blockIndex 214), ByShape.mark26, ByShape.mark214, ByShape.template126, [
       (EN.Certificate.SharedKeys.v25907,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove240),
       (EN.Certificate.SharedKeys.v32661,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove563)]⟩,
     ⟨(blockIndex 26), (blockIndex 215), ByShape.mark26, ByShape.mark215, ByShape.template126, [
       (EN.Certificate.SharedKeys.v25909,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove240),
       (EN.Certificate.SharedKeys.v32670,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove563)]⟩,
     ⟨(blockIndex 26), (blockIndex 216), ByShape.mark26, ByShape.mark216, ByShape.template127, [
       (EN.Certificate.SharedKeys.v26779,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove242),
       (EN.Certificate.SharedKeys.v32829,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove566)]⟩,
     ⟨(blockIndex 26), (blockIndex 217), ByShape.mark26, ByShape.mark217, ByShape.template127, [
       (EN.Certificate.SharedKeys.v26813,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove242),
       (EN.Certificate.SharedKeys.v32844,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove566)]⟩,
     ⟨(blockIndex 26), (blockIndex 218), ByShape.mark26, ByShape.mark218, ByShape.template127, [
       (EN.Certificate.SharedKeys.v26825,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove242),
       (EN.Certificate.SharedKeys.v32847,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove566)]⟩,
     ⟨(blockIndex 26), (blockIndex 219), ByShape.mark26, ByShape.mark219, ByShape.template127, [
       (EN.Certificate.SharedKeys.v26824,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove242),
       (EN.Certificate.SharedKeys.v32849,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove566)]⟩,
     ⟨(blockIndex 26), (blockIndex 220), ByShape.mark26, ByShape.mark220, ByShape.template127, [
       (EN.Certificate.SharedKeys.v26819,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove242),
       (EN.Certificate.SharedKeys.v32795,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove566)]⟩,
     ⟨(blockIndex 26), (blockIndex 221), ByShape.mark26, ByShape.mark221, ByShape.template127, [
       (EN.Certificate.SharedKeys.v26798,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove242),
       (EN.Certificate.SharedKeys.v32835,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove566)]⟩,
     ⟨(blockIndex 26), (blockIndex 222), ByShape.mark26, ByShape.mark222, ByShape.template127, [
       (EN.Certificate.SharedKeys.v26789,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove242),
       (EN.Certificate.SharedKeys.v32784,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove566)]⟩,
     ⟨(blockIndex 26), (blockIndex 223), ByShape.mark26, ByShape.mark223, ByShape.template127, [
       (EN.Certificate.SharedKeys.v26827,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove242),
       (EN.Certificate.SharedKeys.v32850,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove566)]⟩,
     ⟨(blockIndex 26), (blockIndex 224), ByShape.mark26, ByShape.mark224, ByShape.template127, [
       (EN.Certificate.SharedKeys.v26826,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove242),
       (EN.Certificate.SharedKeys.v32805,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove566)]⟩,
     ⟨(blockIndex 26), (blockIndex 225), ByShape.mark26, ByShape.mark225, ByShape.template127, [
       (EN.Certificate.SharedKeys.v26828,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove242),
       (EN.Certificate.SharedKeys.v32814,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove566)]⟩,
     ⟨(blockIndex 26), (blockIndex 262), ByShape.mark26, ByShape.mark262, ByShape.template128, [
       (EN.Certificate.SharedKeys.v30421,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove313),
       (EN.Certificate.SharedKeys.v32882,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove623)]⟩,
     ⟨(blockIndex 26), (blockIndex 263), ByShape.mark26, ByShape.mark263, ByShape.template128, [
       (EN.Certificate.SharedKeys.v30440,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove313),
       (EN.Certificate.SharedKeys.v32895,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove623)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives2208
end

section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives2240


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 26), (blockIndex 265), ByShape.mark26, ByShape.mark265, ByShape.template128, [
      (EN.Certificate.SharedKeys.v30445,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove313),
      (EN.Certificate.SharedKeys.v32897,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove623)]⟩,
     ⟨(blockIndex 26), (blockIndex 266), ByShape.mark26, ByShape.mark266, ByShape.template128, [
       (EN.Certificate.SharedKeys.v30428,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove313),
       (EN.Certificate.SharedKeys.v32887,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove623)]⟩,
     ⟨(blockIndex 26), (blockIndex 267), ByShape.mark26, ByShape.mark267, ByShape.template128, [
       (EN.Certificate.SharedKeys.v30448,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove313),
       (EN.Certificate.SharedKeys.v32898,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove623)]⟩,
     ⟨(blockIndex 26), (blockIndex 268), ByShape.mark26, ByShape.mark268, ByShape.template128, [
       (EN.Certificate.SharedKeys.v30446,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove313),
       (EN.Certificate.SharedKeys.v32861,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove623)]⟩,
     ⟨(blockIndex 26), (blockIndex 270), ByShape.mark26, ByShape.mark270, ByShape.template128, [
       (EN.Certificate.SharedKeys.v30447,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove313),
       (EN.Certificate.SharedKeys.v32869,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove623)]⟩,
     ⟨(blockIndex 26), (blockIndex 271), ByShape.mark26, ByShape.mark271, ByShape.template129, [
       (EN.Certificate.SharedKeys.v30896,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v32998,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove627)]⟩,
     ⟨(blockIndex 26), (blockIndex 272), ByShape.mark26, ByShape.mark272, ByShape.template129, [
       (EN.Certificate.SharedKeys.v30923,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v33011,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove627)]⟩,
     ⟨(blockIndex 26), (blockIndex 274), ByShape.mark26, ByShape.mark274, ByShape.template129, [
       (EN.Certificate.SharedKeys.v30928,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v33013,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove627)]⟩,
     ⟨(blockIndex 26), (blockIndex 275), ByShape.mark26, ByShape.mark275, ByShape.template129, [
       (EN.Certificate.SharedKeys.v30917,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v32966,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove627)]⟩,
     ⟨(blockIndex 26), (blockIndex 276), ByShape.mark26, ByShape.mark276, ByShape.template129, [
       (EN.Certificate.SharedKeys.v30904,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v33003,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove627)]⟩,
     ⟨(blockIndex 26), (blockIndex 277), ByShape.mark26, ByShape.mark277, ByShape.template129, [
       (EN.Certificate.SharedKeys.v30931,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v33014,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove627)]⟩,
     ⟨(blockIndex 26), (blockIndex 278), ByShape.mark26, ByShape.mark278, ByShape.template129, [
       (EN.Certificate.SharedKeys.v30929,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v32977,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove627)]⟩,
     ⟨(blockIndex 26), (blockIndex 280), ByShape.mark26, ByShape.mark280, ByShape.template129, [
       (EN.Certificate.SharedKeys.v30930,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v32985,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove627)]⟩,
     ⟨(blockIndex 26), (blockIndex 281), ByShape.mark26, ByShape.mark281, ByShape.template130, [
       (EN.Certificate.SharedKeys.v30461,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove321),
       (EN.Certificate.SharedKeys.v32940,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove639)]⟩,
     ⟨(blockIndex 26), (blockIndex 282), ByShape.mark26, ByShape.mark282, ByShape.template130, [
       (EN.Certificate.SharedKeys.v30476,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove321),
       (EN.Certificate.SharedKeys.v32953,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove639)]⟩,
     ⟨(blockIndex 26), (blockIndex 284), ByShape.mark26, ByShape.mark284, ByShape.template130, [
       (EN.Certificate.SharedKeys.v30481,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove321),
       (EN.Certificate.SharedKeys.v32955,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove639)]⟩,
     ⟨(blockIndex 26), (blockIndex 285), ByShape.mark26, ByShape.mark285, ByShape.template130, [
       (EN.Certificate.SharedKeys.v30468,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove321),
       (EN.Certificate.SharedKeys.v32945,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove639)]⟩,
     ⟨(blockIndex 26), (blockIndex 286), ByShape.mark26, ByShape.mark286, ByShape.template130, [
       (EN.Certificate.SharedKeys.v30463,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove322),
       (EN.Certificate.SharedKeys.v32908,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove639)]⟩,
     ⟨(blockIndex 26), (blockIndex 287), ByShape.mark26, ByShape.mark287, ByShape.template130, [
       (EN.Certificate.SharedKeys.v30483,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove321),
       (EN.Certificate.SharedKeys.v32956,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove639)]⟩,
     ⟨(blockIndex 26), (blockIndex 288), ByShape.mark26, ByShape.mark288, ByShape.template130, [
       (EN.Certificate.SharedKeys.v30479,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove322),
       (EN.Certificate.SharedKeys.v32919,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove639)]⟩,
     ⟨(blockIndex 26), (blockIndex 290), ByShape.mark26, ByShape.mark290, ByShape.template130, [
       (EN.Certificate.SharedKeys.v30482,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove321),
       (EN.Certificate.SharedKeys.v32927,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove639)]⟩,
     ⟨(blockIndex 26), (blockIndex 291), ByShape.mark26, ByShape.mark291, ByShape.template131, [
       (EN.Certificate.SharedKeys.v30945,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove324),
       (EN.Certificate.SharedKeys.v33067,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove645)]⟩,
     ⟨(blockIndex 26), (blockIndex 292), ByShape.mark26, ByShape.mark292, ByShape.template131, [
       (EN.Certificate.SharedKeys.v30966,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove324),
       (EN.Certificate.SharedKeys.v33080,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove645)]⟩,
     ⟨(blockIndex 26), (blockIndex 294), ByShape.mark26, ByShape.mark294, ByShape.template131, [
       (EN.Certificate.SharedKeys.v30971,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove324),
       (EN.Certificate.SharedKeys.v33082,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove645)]⟩,
     ⟨(blockIndex 26), (blockIndex 295), ByShape.mark26, ByShape.mark295, ByShape.template131, [
       (EN.Certificate.SharedKeys.v30962,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove324),
       (EN.Certificate.SharedKeys.v33035,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove645)]⟩,
     ⟨(blockIndex 26), (blockIndex 296), ByShape.mark26, ByShape.mark296, ByShape.template131, [
       (EN.Certificate.SharedKeys.v30953,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove324),
       (EN.Certificate.SharedKeys.v33072,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove645)]⟩,
     ⟨(blockIndex 26), (blockIndex 297), ByShape.mark26, ByShape.mark297, ByShape.template131, [
       (EN.Certificate.SharedKeys.v30947,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove325),
       (EN.Certificate.SharedKeys.v33025,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove645)]⟩,
     ⟨(blockIndex 26), (blockIndex 298), ByShape.mark26, ByShape.mark298, ByShape.template131, [
       (EN.Certificate.SharedKeys.v30973,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove324),
       (EN.Certificate.SharedKeys.v33083,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove645)]⟩,
     ⟨(blockIndex 26), (blockIndex 299), ByShape.mark26, ByShape.mark299, ByShape.template131, [
       (EN.Certificate.SharedKeys.v30969,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove325),
       (EN.Certificate.SharedKeys.v33046,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove645)]⟩,
     ⟨(blockIndex 26), (blockIndex 301), ByShape.mark26, ByShape.mark301, ByShape.template131, [
       (EN.Certificate.SharedKeys.v30972,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove324),
       (EN.Certificate.SharedKeys.v33054,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove645)]⟩,
     ⟨(blockIndex 27), (blockIndex 27), ByShape.mark27, ByShape.mark27, ByShape.template82, [
       (EN.Certificate.SharedKeys.v02495,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove6)]⟩,
     ⟨(blockIndex 27), (blockIndex 28), ByShape.mark27, ByShape.mark28, ByShape.template83, [
       (EN.Certificate.SharedKeys.v06111,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove14)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives2240
end

section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives2272


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 27), (blockIndex 29), ByShape.mark27, ByShape.mark29, ByShape.template83, [
      (EN.Certificate.SharedKeys.v06117,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 27), (blockIndex 30), ByShape.mark27, ByShape.mark30, ByShape.template82, [
       (EN.Certificate.SharedKeys.v02507,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove6)]⟩,
     ⟨(blockIndex 27), (blockIndex 31), ByShape.mark27, ByShape.mark31, ByShape.template83, [
       (EN.Certificate.SharedKeys.v06136,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 27), (blockIndex 32), ByShape.mark27, ByShape.mark32, ByShape.template84, [
       (EN.Certificate.SharedKeys.v07318,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 27), (blockIndex 33), ByShape.mark27, ByShape.mark33, ByShape.template84, [
       (EN.Certificate.SharedKeys.v07348,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 27), (blockIndex 35), ByShape.mark27, ByShape.mark35, ByShape.template84, [
       (EN.Certificate.SharedKeys.v07371,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 27), (blockIndex 36), ByShape.mark27, ByShape.mark36, ByShape.template84, [
       (EN.Certificate.SharedKeys.v07377,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove17)]⟩,
     ⟨(blockIndex 27), (blockIndex 37), ByShape.mark27, ByShape.mark37, ByShape.template84, [
       (EN.Certificate.SharedKeys.v07389,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 27), (blockIndex 38), ByShape.mark27, ByShape.mark38, ByShape.template84, [
       (EN.Certificate.SharedKeys.v07394,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 27), (blockIndex 39), ByShape.mark27, ByShape.mark39, ByShape.template84, [
       (EN.Certificate.SharedKeys.v07400,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 27), (blockIndex 48), ByShape.mark27, ByShape.mark48, ByShape.template85, [
       (EN.Certificate.SharedKeys.v02497,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove7)]⟩,
     ⟨(blockIndex 27), (blockIndex 49), ByShape.mark27, ByShape.mark49, ByShape.template86, [
       (EN.Certificate.SharedKeys.v06204,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 27), (blockIndex 50), ByShape.mark27, ByShape.mark50, ByShape.template85, [
       (EN.Certificate.SharedKeys.v02508,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 27), (blockIndex 51), ByShape.mark27, ByShape.mark51, ByShape.template86, [
       (EN.Certificate.SharedKeys.v06134,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 27), (blockIndex 52), ByShape.mark27, ByShape.mark52, ByShape.template86, [
       (EN.Certificate.SharedKeys.v06159,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 27), (blockIndex 53), ByShape.mark27, ByShape.mark53, ByShape.template87, [
       (EN.Certificate.SharedKeys.v07353,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 27), (blockIndex 54), ByShape.mark27, ByShape.mark54, ByShape.template87, [
       (EN.Certificate.SharedKeys.v07322,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 27), (blockIndex 55), ByShape.mark27, ByShape.mark55, ByShape.template87, [
       (EN.Certificate.SharedKeys.v07382,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 27), (blockIndex 56), ByShape.mark27, ByShape.mark56, ByShape.template87, [
       (EN.Certificate.SharedKeys.v07352,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 27), (blockIndex 57), ByShape.mark27, ByShape.mark57, ByShape.template87, [
       (EN.Certificate.SharedKeys.v07382,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove23)]⟩,
     ⟨(blockIndex 27), (blockIndex 58), ByShape.mark27, ByShape.mark58, ByShape.template87, [
       (EN.Certificate.SharedKeys.v07404,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 27), (blockIndex 59), ByShape.mark27, ByShape.mark59, ByShape.template87, [
       (EN.Certificate.SharedKeys.v07399,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 27), (blockIndex 60), ByShape.mark27, ByShape.mark60, ByShape.template87, [
       (EN.Certificate.SharedKeys.v07399,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove23)]⟩,
     ⟨(blockIndex 27), (blockIndex 61), ByShape.mark27, ByShape.mark61, ByShape.template88, [
       (EN.Certificate.SharedKeys.v09650,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 27), (blockIndex 62), ByShape.mark27, ByShape.mark62, ByShape.template88, [
       (EN.Certificate.SharedKeys.v09663,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove25)]⟩,
     ⟨(blockIndex 27), (blockIndex 63), ByShape.mark27, ByShape.mark63, ByShape.template88, [
       (EN.Certificate.SharedKeys.v09690,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 27), (blockIndex 64), ByShape.mark27, ByShape.mark64, ByShape.template88, [
       (EN.Certificate.SharedKeys.v09703,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove25)]⟩,
     ⟨(blockIndex 27), (blockIndex 65), ByShape.mark27, ByShape.mark65, ByShape.template88, [
       (EN.Certificate.SharedKeys.v09737,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 27), (blockIndex 66), ByShape.mark27, ByShape.mark66, ByShape.template88, [
       (EN.Certificate.SharedKeys.v09718,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 27), (blockIndex 67), ByShape.mark27, ByShape.mark67, ByShape.template88, [
       (EN.Certificate.SharedKeys.v09742,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove25)]⟩,
     ⟨(blockIndex 27), (blockIndex 68), ByShape.mark27, ByShape.mark68, ByShape.template88, [
       (EN.Certificate.SharedKeys.v09729,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove25)]⟩,
     ⟨(blockIndex 27), (blockIndex 69), ByShape.mark27, ByShape.mark69, ByShape.template89, [
       (EN.Certificate.SharedKeys.v10096,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove26)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives2272
end
end
end
