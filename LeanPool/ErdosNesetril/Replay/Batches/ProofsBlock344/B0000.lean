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
public import LeanPool.ErdosNesetril.Replay.Keys.P006
public import LeanPool.ErdosNesetril.Replay.Keys.P011
public import LeanPool.ErdosNesetril.Replay.Keys.P013
public import LeanPool.ErdosNesetril.Replay.Keys.P015
public import LeanPool.ErdosNesetril.Replay.Keys.P018
public import LeanPool.ErdosNesetril.Replay.Keys.P020
public import LeanPool.ErdosNesetril.Replay.Keys.P023
public import LeanPool.ErdosNesetril.Replay.Keys.P016
public import LeanPool.ErdosNesetril.Replay.Keys.P019
public import LeanPool.ErdosNesetril.Replay.Keys.P024
public import LeanPool.ErdosNesetril.Replay.Keys.P025
public import LeanPool.ErdosNesetril.Replay.Keys.P021
public import LeanPool.ErdosNesetril.Replay.Keys.P026
public import LeanPool.ErdosNesetril.Replay.Keys.P027
public import LeanPool.ErdosNesetril.Replay.Keys.P036
public import LeanPool.ErdosNesetril.Replay.Keys.P041
public import LeanPool.ErdosNesetril.Replay.Keys.P049
public import LeanPool.ErdosNesetril.Replay.Keys.P050
public import LeanPool.ErdosNesetril.Replay.Keys.P056
public import LeanPool.ErdosNesetril.Replay.Keys.P059
public import LeanPool.ErdosNesetril.Replay.Keys.P055
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock344MaskMovesPart.B0001
public import LeanPool.ErdosNesetril.Replay.Keys.P060
public import LeanPool.ErdosNesetril.Replay.Keys.P031
public import LeanPool.ErdosNesetril.Replay.Keys.P035
public import LeanPool.ErdosNesetril.Replay.Keys.P042
public import LeanPool.ErdosNesetril.Replay.Keys.P043
public import LeanPool.ErdosNesetril.Replay.Keys.P054
public import LeanPool.ErdosNesetril.Replay.Keys.P046
public import LeanPool.ErdosNesetril.Replay.Keys.P047
public import LeanPool.ErdosNesetril.Replay.Keys.P057
public import LeanPool.ErdosNesetril.Replay.Keys.P058
public import LeanPool.ErdosNesetril.Replay.Keys.P040
public import LeanPool.ErdosNesetril.Replay.Keys.P052
public import LeanPool.ErdosNesetril.Replay.Keys.P061
public import LeanPool.ErdosNesetril.Replay.Keys.P048
public import LeanPool.ErdosNesetril.Replay.Keys.P062
public import LeanPool.ErdosNesetril.Replay.Keys.P063
public import LeanPool.ErdosNesetril.Replay.Keys.P064

/-! Check a batch of rooted flag data and its contribution to the gluing sum. -/

@[expose] public section

/- ENReplay.Batches.ProofsBlock344.B0000 -/
section
section
section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives0000


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 0), (blockIndex 0), ByShape.mark0, ByShape.mark0, ByShape.template0, [
      (EN.Certificate.SharedKeys.v02552,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 1), ByShape.mark0, ByShape.mark1, ByShape.template0, [
       (EN.Certificate.SharedKeys.v02565,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 2), ByShape.mark0, ByShape.mark2, ByShape.template0, [
       (EN.Certificate.SharedKeys.v02586,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 5), ByShape.mark0, ByShape.mark5, ByShape.template0, [
       (EN.Certificate.SharedKeys.v02607,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 6), ByShape.mark0, ByShape.mark6, ByShape.template1, [
       (EN.Certificate.SharedKeys.v02559,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 0), (blockIndex 7), ByShape.mark0, ByShape.mark7, ByShape.template2, [
       (EN.Certificate.SharedKeys.v05490,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 0), (blockIndex 8), ByShape.mark0, ByShape.mark8, ByShape.template1, [
       (EN.Certificate.SharedKeys.v02580,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 9), ByShape.mark0, ByShape.mark9, ByShape.template2, [
       (EN.Certificate.SharedKeys.v05497,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 0), (blockIndex 10), ByShape.mark0, ByShape.mark10, ByShape.template1, [
       (EN.Certificate.SharedKeys.v02601,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 11), ByShape.mark0, ByShape.mark11, ByShape.template2, [
       (EN.Certificate.SharedKeys.v05504,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 0), (blockIndex 12), ByShape.mark0, ByShape.mark12, ByShape.template2, [
       (EN.Certificate.SharedKeys.v05511,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 0), (blockIndex 13), ByShape.mark0, ByShape.mark13, ByShape.template1, [
       (EN.Certificate.SharedKeys.v02575,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 0), (blockIndex 14), ByShape.mark0, ByShape.mark14, ByShape.template2, [
       (EN.Certificate.SharedKeys.v05518,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 0), (blockIndex 15), ByShape.mark0, ByShape.mark15, ByShape.template1, [
       (EN.Certificate.SharedKeys.v02596,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 0), (blockIndex 16), ByShape.mark0, ByShape.mark16, ByShape.template2, [
       (EN.Certificate.SharedKeys.v05525,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 0), (blockIndex 17), ByShape.mark0, ByShape.mark17, ByShape.template1, [
       (EN.Certificate.SharedKeys.v02614,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 0), (blockIndex 18), ByShape.mark0, ByShape.mark18, ByShape.template2, [
       (EN.Certificate.SharedKeys.v05532,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 0), (blockIndex 32), ByShape.mark0, ByShape.mark32, ByShape.template3, [
       (EN.Certificate.SharedKeys.v07627,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 0), (blockIndex 33), ByShape.mark0, ByShape.mark33, ByShape.template3, [
       (EN.Certificate.SharedKeys.v07631,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 0), (blockIndex 34), ByShape.mark0, ByShape.mark34, ByShape.template3, [
       (EN.Certificate.SharedKeys.v07637,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 0), (blockIndex 35), ByShape.mark0, ByShape.mark35, ByShape.template3, [
       (EN.Certificate.SharedKeys.v07637,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 0), (blockIndex 39), ByShape.mark0, ByShape.mark39, ByShape.template3, [
       (EN.Certificate.SharedKeys.v07644,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 0), (blockIndex 40), ByShape.mark0, ByShape.mark40, ByShape.template4, [
       (EN.Certificate.SharedKeys.v02555,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 0), (blockIndex 41), ByShape.mark0, ByShape.mark41, ByShape.template5, [
       (EN.Certificate.SharedKeys.v06333,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 0), (blockIndex 42), ByShape.mark0, ByShape.mark42, ByShape.template4, [
       (EN.Certificate.SharedKeys.v02571,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 43), ByShape.mark0, ByShape.mark43, ByShape.template5, [
       (EN.Certificate.SharedKeys.v06347,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 0), (blockIndex 44), ByShape.mark0, ByShape.mark44, ByShape.template4, [
       (EN.Certificate.SharedKeys.v02592,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 45), ByShape.mark0, ByShape.mark45, ByShape.template5, [
       (EN.Certificate.SharedKeys.v06340,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 0), (blockIndex 46), ByShape.mark0, ByShape.mark46, ByShape.template4, [
       (EN.Certificate.SharedKeys.v02568,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 0), (blockIndex 47), ByShape.mark0, ByShape.mark47, ByShape.template5, [
       (EN.Certificate.SharedKeys.v06228,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 0), (blockIndex 48), ByShape.mark0, ByShape.mark48, ByShape.template4, [
       (EN.Certificate.SharedKeys.v02589,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 0), (blockIndex 49), ByShape.mark0, ByShape.mark49, ByShape.template5, [
       (EN.Certificate.SharedKeys.v06354,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove8)]⟩] (by
       checked_rfl)

/-- The checked representative for flag-pair orbit 0. -/
noncomputable def representative0 : VerifiedFlagAction.Representative block root flagsPresent :=
  representativesPart[0]' (by decide +kernel)

end EN.Certificate.ReplayFlagActions.Block344.Representatives0000
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives0032


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 0), (blockIndex 50), ByShape.mark0, ByShape.mark50, ByShape.template4, [
      (EN.Certificate.SharedKeys.v02610,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 0), (blockIndex 51), ByShape.mark0, ByShape.mark51, ByShape.template5, [
       (EN.Certificate.SharedKeys.v06270,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 0), (blockIndex 52), ByShape.mark0, ByShape.mark52, ByShape.template5, [
       (EN.Certificate.SharedKeys.v06305,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 0), (blockIndex 53), ByShape.mark0, ByShape.mark53, ByShape.template6, [
       (EN.Certificate.SharedKeys.v07711,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 0), (blockIndex 54), ByShape.mark0, ByShape.mark54, ByShape.template6, [
       (EN.Certificate.SharedKeys.v07723,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 0), (blockIndex 55), ByShape.mark0, ByShape.mark55, ByShape.template6, [
       (EN.Certificate.SharedKeys.v07717,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 0), (blockIndex 56), ByShape.mark0, ByShape.mark56, ByShape.template6, [
       (EN.Certificate.SharedKeys.v07723,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove10)]⟩,
     ⟨(blockIndex 0), (blockIndex 57), ByShape.mark0, ByShape.mark57, ByShape.template6, [
       (EN.Certificate.SharedKeys.v07730,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 0), (blockIndex 58), ByShape.mark0, ByShape.mark58, ByShape.template6, [
       (EN.Certificate.SharedKeys.v07743,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 0), (blockIndex 59), ByShape.mark0, ByShape.mark59, ByShape.template6, [
       (EN.Certificate.SharedKeys.v07736,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 0), (blockIndex 60), ByShape.mark0, ByShape.mark60, ByShape.template6, [
       (EN.Certificate.SharedKeys.v07736,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove10)]⟩,
     ⟨(blockIndex 0), (blockIndex 61), ByShape.mark0, ByShape.mark61, ByShape.template7, [
       (EN.Certificate.SharedKeys.v09612,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove11)]⟩,
     ⟨(blockIndex 0), (blockIndex 62), ByShape.mark0, ByShape.mark62, ByShape.template7, [
       (EN.Certificate.SharedKeys.v09638,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove11)]⟩,
     ⟨(blockIndex 0), (blockIndex 63), ByShape.mark0, ByShape.mark63, ByShape.template7, [
       (EN.Certificate.SharedKeys.v09645,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove11)]⟩,
     ⟨(blockIndex 0), (blockIndex 64), ByShape.mark0, ByShape.mark64, ByShape.template7, [
       (EN.Certificate.SharedKeys.v09619,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove11)]⟩,
     ⟨(blockIndex 0), (blockIndex 65), ByShape.mark0, ByShape.mark65, ByShape.template7, [
       (EN.Certificate.SharedKeys.v09631,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove11)]⟩,
     ⟨(blockIndex 0), (blockIndex 66), ByShape.mark0, ByShape.mark66, ByShape.template7, [
       (EN.Certificate.SharedKeys.v09624,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove11)]⟩,
     ⟨(blockIndex 0), (blockIndex 67), ByShape.mark0, ByShape.mark67, ByShape.template7, [
       (EN.Certificate.SharedKeys.v09652,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove11)]⟩,
     ⟨(blockIndex 0), (blockIndex 68), ByShape.mark0, ByShape.mark68, ByShape.template7, [
       (EN.Certificate.SharedKeys.v09659,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove11)]⟩,
     ⟨(blockIndex 0), (blockIndex 69), ByShape.mark0, ByShape.mark69, ByShape.template8, [
       (EN.Certificate.SharedKeys.v10411,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 0), (blockIndex 70), ByShape.mark0, ByShape.mark70, ByShape.template8, [
       (EN.Certificate.SharedKeys.v10425,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 0), (blockIndex 71), ByShape.mark0, ByShape.mark71, ByShape.template8, [
       (EN.Certificate.SharedKeys.v10432,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 0), (blockIndex 72), ByShape.mark0, ByShape.mark72, ByShape.template8, [
       (EN.Certificate.SharedKeys.v10418,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 0), (blockIndex 73), ByShape.mark0, ByShape.mark73, ByShape.template8, [
       (EN.Certificate.SharedKeys.v10439,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 0), (blockIndex 74), ByShape.mark0, ByShape.mark74, ByShape.template8, [
       (EN.Certificate.SharedKeys.v10453,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 0), (blockIndex 75), ByShape.mark0, ByShape.mark75, ByShape.template8, [
       (EN.Certificate.SharedKeys.v10446,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 0), (blockIndex 76), ByShape.mark0, ByShape.mark76, ByShape.template8, [
       (EN.Certificate.SharedKeys.v10467,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 0), (blockIndex 77), ByShape.mark0, ByShape.mark77, ByShape.template8, [
       (EN.Certificate.SharedKeys.v10460,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 0), (blockIndex 116), ByShape.mark0, ByShape.mark116, ByShape.template9, [
       (EN.Certificate.SharedKeys.v12516,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 0), (blockIndex 117), ByShape.mark0, ByShape.mark117, ByShape.template9, [
       (EN.Certificate.SharedKeys.v12521,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 0), (blockIndex 118), ByShape.mark0, ByShape.mark118, ByShape.template9, [
       (EN.Certificate.SharedKeys.v12528,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 0), (blockIndex 121), ByShape.mark0, ByShape.mark121, ByShape.template9, [
       (EN.Certificate.SharedKeys.v12535,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove20)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives0032
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives0064


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 0), (blockIndex 122), ByShape.mark0, ByShape.mark122, ByShape.template9, [
      (EN.Certificate.SharedKeys.v12538,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 0), (blockIndex 124), ByShape.mark0, ByShape.mark124, ByShape.template10, [
       (EN.Certificate.SharedKeys.v12830,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 0), (blockIndex 125), ByShape.mark0, ByShape.mark125, ByShape.template10, [
       (EN.Certificate.SharedKeys.v12836,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 0), (blockIndex 126), ByShape.mark0, ByShape.mark126, ByShape.template10, [
       (EN.Certificate.SharedKeys.v12843,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 0), (blockIndex 127), ByShape.mark0, ByShape.mark127, ByShape.template10, [
       (EN.Certificate.SharedKeys.v12836,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove25)]⟩,
     ⟨(blockIndex 0), (blockIndex 128), ByShape.mark0, ByShape.mark128, ByShape.template10, [
       (EN.Certificate.SharedKeys.v12849,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 0), (blockIndex 129), ByShape.mark0, ByShape.mark129, ByShape.template10, [
       (EN.Certificate.SharedKeys.v12855,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 0), (blockIndex 130), ByShape.mark0, ByShape.mark130, ByShape.template10, [
       (EN.Certificate.SharedKeys.v12861,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 0), (blockIndex 131), ByShape.mark0, ByShape.mark131, ByShape.template10, [
       (EN.Certificate.SharedKeys.v12861,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove25)]⟩,
     ⟨(blockIndex 0), (blockIndex 132), ByShape.mark0, ByShape.mark132, ByShape.template10, [
       (EN.Certificate.SharedKeys.v12868,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 0), (blockIndex 142), ByShape.mark0, ByShape.mark142, ByShape.template11, [
       (EN.Certificate.SharedKeys.v13623,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 0), (blockIndex 143), ByShape.mark0, ByShape.mark143, ByShape.template11, [
       (EN.Certificate.SharedKeys.v13635,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 0), (blockIndex 144), ByShape.mark0, ByShape.mark144, ByShape.template11, [
       (EN.Certificate.SharedKeys.v13642,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 0), (blockIndex 145), ByShape.mark0, ByShape.mark145, ByShape.template11, [
       (EN.Certificate.SharedKeys.v13628,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 0), (blockIndex 149), ByShape.mark0, ByShape.mark149, ByShape.template11, [
       (EN.Certificate.SharedKeys.v13656,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 0), (blockIndex 150), ByShape.mark0, ByShape.mark150, ByShape.template11, [
       (EN.Certificate.SharedKeys.v13649,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 0), (blockIndex 152), ByShape.mark0, ByShape.mark152, ByShape.template12, [
       (EN.Certificate.SharedKeys.v02553,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 153), ByShape.mark0, ByShape.mark153, ByShape.template13, [
       (EN.Certificate.SharedKeys.v08296,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 0), (blockIndex 154), ByShape.mark0, ByShape.mark154, ByShape.template12, [
       (EN.Certificate.SharedKeys.v02566,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 155), ByShape.mark0, ByShape.mark155, ByShape.template13, [
       (EN.Certificate.SharedKeys.v08301,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 0), (blockIndex 156), ByShape.mark0, ByShape.mark156, ByShape.template12, [
       (EN.Certificate.SharedKeys.v02587,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 157), ByShape.mark0, ByShape.mark157, ByShape.template13, [
       (EN.Certificate.SharedKeys.v08246,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 0), (blockIndex 162), ByShape.mark0, ByShape.mark162, ByShape.template12, [
       (EN.Certificate.SharedKeys.v02608,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 163), ByShape.mark0, ByShape.mark163, ByShape.template13, [
       (EN.Certificate.SharedKeys.v08308,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 0), (blockIndex 164), ByShape.mark0, ByShape.mark164, ByShape.template13, [
       (EN.Certificate.SharedKeys.v08279,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 0), (blockIndex 165), ByShape.mark0, ByShape.mark165, ByShape.template14, [
       (EN.Certificate.SharedKeys.v09855,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 0), (blockIndex 166), ByShape.mark0, ByShape.mark166, ByShape.template14, [
       (EN.Certificate.SharedKeys.v09862,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 0), (blockIndex 167), ByShape.mark0, ByShape.mark167, ByShape.template14, [
       (EN.Certificate.SharedKeys.v09806,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 0), (blockIndex 168), ByShape.mark0, ByShape.mark168, ByShape.template14, [
       (EN.Certificate.SharedKeys.v09869,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 0), (blockIndex 169), ByShape.mark0, ByShape.mark169, ByShape.template14, [
       (EN.Certificate.SharedKeys.v09890,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 0), (blockIndex 170), ByShape.mark0, ByShape.mark170, ByShape.template14, [
       (EN.Certificate.SharedKeys.v09876,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 0), (blockIndex 171), ByShape.mark0, ByShape.mark171, ByShape.template14, [
       (EN.Certificate.SharedKeys.v09897,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove32)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives0064
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives0096


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 0), (blockIndex 172), ByShape.mark0, ByShape.mark172, ByShape.template14, [
      (EN.Certificate.SharedKeys.v09883,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 0), (blockIndex 181), ByShape.mark0, ByShape.mark181, ByShape.template15, [
       (EN.Certificate.SharedKeys.v13030,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove34)]⟩,
     ⟨(blockIndex 0), (blockIndex 182), ByShape.mark0, ByShape.mark182, ByShape.template15, [
       (EN.Certificate.SharedKeys.v13041,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove34)]⟩,
     ⟨(blockIndex 0), (blockIndex 183), ByShape.mark0, ByShape.mark183, ByShape.template15, [
       (EN.Certificate.SharedKeys.v13034,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove34)]⟩,
     ⟨(blockIndex 0), (blockIndex 184), ByShape.mark0, ByShape.mark184, ByShape.template15, [
       (EN.Certificate.SharedKeys.v13034,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove35)]⟩,
     ⟨(blockIndex 0), (blockIndex 188), ByShape.mark0, ByShape.mark188, ByShape.template15, [
       (EN.Certificate.SharedKeys.v13047,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove34)]⟩,
     ⟨(blockIndex 0), (blockIndex 189), ByShape.mark0, ByShape.mark189, ByShape.template15, [
       (EN.Certificate.SharedKeys.v13051,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove34)]⟩,
     ⟨(blockIndex 0), (blockIndex 190), ByShape.mark0, ByShape.mark190, ByShape.template16, [
       (EN.Certificate.SharedKeys.v10373,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove38)]⟩,
     ⟨(blockIndex 0), (blockIndex 191), ByShape.mark0, ByShape.mark191, ByShape.template16, [
       (EN.Certificate.SharedKeys.v10380,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove38)]⟩,
     ⟨(blockIndex 0), (blockIndex 192), ByShape.mark0, ByShape.mark192, ByShape.template16, [
       (EN.Certificate.SharedKeys.v10359,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove38)]⟩,
     ⟨(blockIndex 0), (blockIndex 193), ByShape.mark0, ByShape.mark193, ByShape.template16, [
       (EN.Certificate.SharedKeys.v10293,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove38)]⟩,
     ⟨(blockIndex 0), (blockIndex 194), ByShape.mark0, ByShape.mark194, ByShape.template16, [
       (EN.Certificate.SharedKeys.v10387,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove38)]⟩,
     ⟨(blockIndex 0), (blockIndex 195), ByShape.mark0, ByShape.mark195, ByShape.template16, [
       (EN.Certificate.SharedKeys.v10340,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 0), (blockIndex 196), ByShape.mark0, ByShape.mark196, ByShape.template16, [
       (EN.Certificate.SharedKeys.v10326,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove38)]⟩,
     ⟨(blockIndex 0), (blockIndex 197), ByShape.mark0, ByShape.mark197, ByShape.template16, [
       (EN.Certificate.SharedKeys.v10392,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove38)]⟩,
     ⟨(blockIndex 0), (blockIndex 198), ByShape.mark0, ByShape.mark198, ByShape.template17, [
       (EN.Certificate.SharedKeys.v11115,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 0), (blockIndex 199), ByShape.mark0, ByShape.mark199, ByShape.template17, [
       (EN.Certificate.SharedKeys.v11128,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 0), (blockIndex 200), ByShape.mark0, ByShape.mark200, ByShape.template17, [
       (EN.Certificate.SharedKeys.v11082,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 0), (blockIndex 201), ByShape.mark0, ByShape.mark201, ByShape.template17, [
       (EN.Certificate.SharedKeys.v11122,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 0), (blockIndex 202), ByShape.mark0, ByShape.mark202, ByShape.template17, [
       (EN.Certificate.SharedKeys.v11135,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 0), (blockIndex 203), ByShape.mark0, ByShape.mark203, ByShape.template17, [
       (EN.Certificate.SharedKeys.v11156,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 0), (blockIndex 204), ByShape.mark0, ByShape.mark204, ByShape.template17, [
       (EN.Certificate.SharedKeys.v11149,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 0), (blockIndex 205), ByShape.mark0, ByShape.mark205, ByShape.template17, [
       (EN.Certificate.SharedKeys.v11142,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 0), (blockIndex 206), ByShape.mark0, ByShape.mark206, ByShape.template17, [
       (EN.Certificate.SharedKeys.v11163,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 0), (blockIndex 207), ByShape.mark0, ByShape.mark207, ByShape.template18, [
       (EN.Certificate.SharedKeys.v13458,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 0), (blockIndex 208), ByShape.mark0, ByShape.mark208, ByShape.template18, [
       (EN.Certificate.SharedKeys.v13472,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 0), (blockIndex 209), ByShape.mark0, ByShape.mark209, ByShape.template18, [
       (EN.Certificate.SharedKeys.v13465,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 0), (blockIndex 210), ByShape.mark0, ByShape.mark210, ByShape.template18, [
       (EN.Certificate.SharedKeys.v13479,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 0), (blockIndex 211), ByShape.mark0, ByShape.mark211, ByShape.template18, [
       (EN.Certificate.SharedKeys.v13505,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 0), (blockIndex 212), ByShape.mark0, ByShape.mark212, ByShape.template18, [
       (EN.Certificate.SharedKeys.v13498,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 0), (blockIndex 213), ByShape.mark0, ByShape.mark213, ByShape.template18, [
       (EN.Certificate.SharedKeys.v13491,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 0), (blockIndex 214), ByShape.mark0, ByShape.mark214, ByShape.template18, [
       (EN.Certificate.SharedKeys.v13484,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove42)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives0096
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives0128


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 0), (blockIndex 215), ByShape.mark0, ByShape.mark215, ByShape.template18, [
      (EN.Certificate.SharedKeys.v13512,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 0), (blockIndex 216), ByShape.mark0, ByShape.mark216, ByShape.template19, [
       (EN.Certificate.SharedKeys.v13826,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 0), (blockIndex 217), ByShape.mark0, ByShape.mark217, ByShape.template19, [
       (EN.Certificate.SharedKeys.v13846,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 0), (blockIndex 218), ByShape.mark0, ByShape.mark218, ByShape.template19, [
       (EN.Certificate.SharedKeys.v13839,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 0), (blockIndex 219), ByShape.mark0, ByShape.mark219, ByShape.template19, [
       (EN.Certificate.SharedKeys.v13833,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 0), (blockIndex 220), ByShape.mark0, ByShape.mark220, ByShape.template19, [
       (EN.Certificate.SharedKeys.v13853,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 0), (blockIndex 221), ByShape.mark0, ByShape.mark221, ByShape.template19, [
       (EN.Certificate.SharedKeys.v13881,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 0), (blockIndex 222), ByShape.mark0, ByShape.mark222, ByShape.template19, [
       (EN.Certificate.SharedKeys.v13874,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 0), (blockIndex 223), ByShape.mark0, ByShape.mark223, ByShape.template19, [
       (EN.Certificate.SharedKeys.v13867,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 0), (blockIndex 224), ByShape.mark0, ByShape.mark224, ByShape.template19, [
       (EN.Certificate.SharedKeys.v13860,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 0), (blockIndex 225), ByShape.mark0, ByShape.mark225, ByShape.template19, [
       (EN.Certificate.SharedKeys.v13888,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 0), (blockIndex 262), ByShape.mark0, ByShape.mark262, ByShape.template20, [
       (EN.Certificate.SharedKeys.v14649,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove54)]⟩,
     ⟨(blockIndex 0), (blockIndex 263), ByShape.mark0, ByShape.mark263, ByShape.template20, [
       (EN.Certificate.SharedKeys.v14659,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove54)]⟩,
     ⟨(blockIndex 0), (blockIndex 264), ByShape.mark0, ByShape.mark264, ByShape.template20, [
       (EN.Certificate.SharedKeys.v14654,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove55)]⟩,
     ⟨(blockIndex 0), (blockIndex 267), ByShape.mark0, ByShape.mark267, ByShape.template20, [
       (EN.Certificate.SharedKeys.v14675,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove59)]⟩,
     ⟨(blockIndex 0), (blockIndex 268), ByShape.mark0, ByShape.mark268, ByShape.template20, [
       (EN.Certificate.SharedKeys.v14666,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove54)]⟩,
     ⟨(blockIndex 0), (blockIndex 270), ByShape.mark0, ByShape.mark270, ByShape.template20, [
       (EN.Certificate.SharedKeys.v14670,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove54)]⟩,
     ⟨(blockIndex 0), (blockIndex 271), ByShape.mark0, ByShape.mark271, ByShape.template21, [
       (EN.Certificate.SharedKeys.v14720,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 0), (blockIndex 272), ByShape.mark0, ByShape.mark272, ByShape.template21, [
       (EN.Certificate.SharedKeys.v14734,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 0), (blockIndex 273), ByShape.mark0, ByShape.mark273, ByShape.template21, [
       (EN.Certificate.SharedKeys.v14727,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 0), (blockIndex 274), ByShape.mark0, ByShape.mark274, ByShape.template21, [
       (EN.Certificate.SharedKeys.v14688,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 0), (blockIndex 275), ByShape.mark0, ByShape.mark275, ByShape.template21, [
       (EN.Certificate.SharedKeys.v14759,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 0), (blockIndex 276), ByShape.mark0, ByShape.mark276, ByShape.template21, [
       (EN.Certificate.SharedKeys.v14773,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 0), (blockIndex 277), ByShape.mark0, ByShape.mark277, ByShape.template21, [
       (EN.Certificate.SharedKeys.v14766,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 0), (blockIndex 278), ByShape.mark0, ByShape.mark278, ByShape.template21, [
       (EN.Certificate.SharedKeys.v14741,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 0), (blockIndex 279), ByShape.mark0, ByShape.mark279, ByShape.template21, [
       (EN.Certificate.SharedKeys.v14752,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 0), (blockIndex 280), ByShape.mark0, ByShape.mark280, ByShape.template21, [
       (EN.Certificate.SharedKeys.v14745,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 0), (blockIndex 291), ByShape.mark0, ByShape.mark291, ByShape.template22, [
       (EN.Certificate.SharedKeys.v15045,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 0), (blockIndex 292), ByShape.mark0, ByShape.mark292, ByShape.template22, [
       (EN.Certificate.SharedKeys.v15050,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 0), (blockIndex 293), ByShape.mark0, ByShape.mark293, ByShape.template22, [
       (EN.Certificate.SharedKeys.v15057,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 0), (blockIndex 294), ByShape.mark0, ByShape.mark294, ByShape.template22, [
       (EN.Certificate.SharedKeys.v14913,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 0), (blockIndex 298), ByShape.mark0, ByShape.mark298, ByShape.template22, [
       (EN.Certificate.SharedKeys.v15064,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove70)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives0128
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives0160


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 0), (blockIndex 299), ByShape.mark0, ByShape.mark299, ByShape.template22, [
      (EN.Certificate.SharedKeys.v14974,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 0), (blockIndex 301), ByShape.mark0, ByShape.mark301, ByShape.template22, [
       (EN.Certificate.SharedKeys.v15021,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 1), (blockIndex 1), ByShape.mark1, ByShape.mark1, ByShape.template0, [
       (EN.Certificate.SharedKeys.v02620,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 1), (blockIndex 2), ByShape.mark1, ByShape.mark2, ByShape.template0, [
       (EN.Certificate.SharedKeys.v02641,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 1), (blockIndex 3), ByShape.mark1, ByShape.mark3, ByShape.template0, [
       (EN.Certificate.SharedKeys.v02662,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 1), (blockIndex 4), ByShape.mark1, ByShape.mark4, ByShape.template0, [
       (EN.Certificate.SharedKeys.v02675,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 1), (blockIndex 5), ByShape.mark1, ByShape.mark5, ByShape.template0, [
       (EN.Certificate.SharedKeys.v02696,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 1), (blockIndex 6), ByShape.mark1, ByShape.mark6, ByShape.template1, [
       (EN.Certificate.SharedKeys.v02580,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 1), (blockIndex 7), ByShape.mark1, ByShape.mark7, ByShape.template2, [
       (EN.Certificate.SharedKeys.v05497,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 1), (blockIndex 8), ByShape.mark1, ByShape.mark8, ByShape.template1, [
       (EN.Certificate.SharedKeys.v02635,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 1), (blockIndex 9), ByShape.mark1, ByShape.mark9, ByShape.template2, [
       (EN.Certificate.SharedKeys.v05539,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 1), (blockIndex 10), ByShape.mark1, ByShape.mark10, ByShape.template1, [
       (EN.Certificate.SharedKeys.v02656,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 1), (blockIndex 11), ByShape.mark1, ByShape.mark11, ByShape.template2, [
       (EN.Certificate.SharedKeys.v05546,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 1), (blockIndex 12), ByShape.mark1, ByShape.mark12, ByShape.template2, [
       (EN.Certificate.SharedKeys.v05553,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 1), (blockIndex 13), ByShape.mark1, ByShape.mark13, ByShape.template1, [
       (EN.Certificate.SharedKeys.v02669,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 1), (blockIndex 14), ByShape.mark1, ByShape.mark14, ByShape.template2, [
       (EN.Certificate.SharedKeys.v05560,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 1), (blockIndex 15), ByShape.mark1, ByShape.mark15, ByShape.template1, [
       (EN.Certificate.SharedKeys.v02690,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 1), (blockIndex 16), ByShape.mark1, ByShape.mark16, ByShape.template2, [
       (EN.Certificate.SharedKeys.v05567,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 1), (blockIndex 17), ByShape.mark1, ByShape.mark17, ByShape.template1, [
       (EN.Certificate.SharedKeys.v02711,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 1), (blockIndex 18), ByShape.mark1, ByShape.mark18, ByShape.template2, [
       (EN.Certificate.SharedKeys.v05574,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 1), (blockIndex 19), ByShape.mark1, ByShape.mark19, ByShape.template23, [
       (EN.Certificate.SharedKeys.v02575,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 1), (blockIndex 20), ByShape.mark1, ByShape.mark20, ByShape.template24, [
       (EN.Certificate.SharedKeys.v05518,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove3)]⟩,
     ⟨(blockIndex 1), (blockIndex 21), ByShape.mark1, ByShape.mark21, ByShape.template23, [
       (EN.Certificate.SharedKeys.v02630,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 1), (blockIndex 22), ByShape.mark1, ByShape.mark22, ByShape.template24, [
       (EN.Certificate.SharedKeys.v05644,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove3)]⟩,
     ⟨(blockIndex 1), (blockIndex 23), ByShape.mark1, ByShape.mark23, ByShape.template23, [
       (EN.Certificate.SharedKeys.v02651,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 1), (blockIndex 24), ByShape.mark1, ByShape.mark24, ByShape.template24, [
       (EN.Certificate.SharedKeys.v05651,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove3)]⟩,
     ⟨(blockIndex 1), (blockIndex 25), ByShape.mark1, ByShape.mark25, ByShape.template23, [
       (EN.Certificate.SharedKeys.v02669,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 1), (blockIndex 26), ByShape.mark1, ByShape.mark26, ByShape.template24, [
       (EN.Certificate.SharedKeys.v05560,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove3)]⟩,
     ⟨(blockIndex 1), (blockIndex 27), ByShape.mark1, ByShape.mark27, ByShape.template23, [
       (EN.Certificate.SharedKeys.v02685,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 1), (blockIndex 28), ByShape.mark1, ByShape.mark28, ByShape.template24, [
       (EN.Certificate.SharedKeys.v05595,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove3)]⟩,
     ⟨(blockIndex 1), (blockIndex 29), ByShape.mark1, ByShape.mark29, ByShape.template24, [
       (EN.Certificate.SharedKeys.v05623,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove3)]⟩,
     ⟨(blockIndex 1), (blockIndex 30), ByShape.mark1, ByShape.mark30, ByShape.template23, [
       (EN.Certificate.SharedKeys.v02706,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove0)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives0160
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives0192


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 1), (blockIndex 31), ByShape.mark1, ByShape.mark31, ByShape.template24, [
      (EN.Certificate.SharedKeys.v05658,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove3)]⟩,
     ⟨(blockIndex 1), (blockIndex 32), ByShape.mark1, ByShape.mark32, ByShape.template3, [
       (EN.Certificate.SharedKeys.v07631,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 1), (blockIndex 33), ByShape.mark1, ByShape.mark33, ByShape.template3, [
       (EN.Certificate.SharedKeys.v07648,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 1), (blockIndex 34), ByShape.mark1, ByShape.mark34, ByShape.template3, [
       (EN.Certificate.SharedKeys.v07654,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 1), (blockIndex 35), ByShape.mark1, ByShape.mark35, ByShape.template3, [
       (EN.Certificate.SharedKeys.v07654,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 1), (blockIndex 36), ByShape.mark1, ByShape.mark36, ByShape.template3, [
       (EN.Certificate.SharedKeys.v07661,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 1), (blockIndex 37), ByShape.mark1, ByShape.mark37, ByShape.template3, [
       (EN.Certificate.SharedKeys.v07665,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 1), (blockIndex 38), ByShape.mark1, ByShape.mark38, ByShape.template3, [
       (EN.Certificate.SharedKeys.v07665,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 1), (blockIndex 39), ByShape.mark1, ByShape.mark39, ByShape.template3, [
       (EN.Certificate.SharedKeys.v07672,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 1), (blockIndex 40), ByShape.mark1, ByShape.mark40, ByShape.template4, [
       (EN.Certificate.SharedKeys.v02571,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 1), (blockIndex 41), ByShape.mark1, ByShape.mark41, ByShape.template5, [
       (EN.Certificate.SharedKeys.v06347,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 1), (blockIndex 42), ByShape.mark1, ByShape.mark42, ByShape.template4, [
       (EN.Certificate.SharedKeys.v02626,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 1), (blockIndex 43), ByShape.mark1, ByShape.mark43, ByShape.template5, [
       (EN.Certificate.SharedKeys.v06382,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 1), (blockIndex 44), ByShape.mark1, ByShape.mark44, ByShape.template4, [
       (EN.Certificate.SharedKeys.v02647,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 1), (blockIndex 45), ByShape.mark1, ByShape.mark45, ByShape.template5, [
       (EN.Certificate.SharedKeys.v06368,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 1), (blockIndex 46), ByShape.mark1, ByShape.mark46, ByShape.template4, [
       (EN.Certificate.SharedKeys.v02665,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 1), (blockIndex 47), ByShape.mark1, ByShape.mark47, ByShape.template5, [
       (EN.Certificate.SharedKeys.v06242,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 1), (blockIndex 48), ByShape.mark1, ByShape.mark48, ByShape.template4, [
       (EN.Certificate.SharedKeys.v02681,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 1), (blockIndex 49), ByShape.mark1, ByShape.mark49, ByShape.template5, [
       (EN.Certificate.SharedKeys.v06389,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 1), (blockIndex 50), ByShape.mark1, ByShape.mark50, ByShape.template4, [
       (EN.Certificate.SharedKeys.v02702,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 1), (blockIndex 51), ByShape.mark1, ByShape.mark51, ByShape.template5, [
       (EN.Certificate.SharedKeys.v06284,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 1), (blockIndex 52), ByShape.mark1, ByShape.mark52, ByShape.template5, [
       (EN.Certificate.SharedKeys.v06319,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 1), (blockIndex 53), ByShape.mark1, ByShape.mark53, ByShape.template6, [
       (EN.Certificate.SharedKeys.v07723,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 1), (blockIndex 54), ByShape.mark1, ByShape.mark54, ByShape.template6, [
       (EN.Certificate.SharedKeys.v07781,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 1), (blockIndex 55), ByShape.mark1, ByShape.mark55, ByShape.template6, [
       (EN.Certificate.SharedKeys.v07755,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 1), (blockIndex 56), ByShape.mark1, ByShape.mark56, ByShape.template6, [
       (EN.Certificate.SharedKeys.v07788,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 1), (blockIndex 57), ByShape.mark1, ByShape.mark57, ByShape.template6, [
       (EN.Certificate.SharedKeys.v07794,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 1), (blockIndex 58), ByShape.mark1, ByShape.mark58, ByShape.template6, [
       (EN.Certificate.SharedKeys.v07815,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 1), (blockIndex 59), ByShape.mark1, ByShape.mark59, ByShape.template6, [
       (EN.Certificate.SharedKeys.v07801,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 1), (blockIndex 60), ByShape.mark1, ByShape.mark60, ByShape.template6, [
       (EN.Certificate.SharedKeys.v07808,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 1), (blockIndex 61), ByShape.mark1, ByShape.mark61, ByShape.template7, [
       (EN.Certificate.SharedKeys.v09638,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove11)]⟩,
     ⟨(blockIndex 1), (blockIndex 62), ByShape.mark1, ByShape.mark62, ByShape.template7, [
       (EN.Certificate.SharedKeys.v09706,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove11)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives0192
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives0224


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 1), (blockIndex 63), ByShape.mark1, ByShape.mark63, ByShape.template7, [
      (EN.Certificate.SharedKeys.v09713,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove11)]⟩,
     ⟨(blockIndex 1), (blockIndex 64), ByShape.mark1, ByShape.mark64, ByShape.template7, [
       (EN.Certificate.SharedKeys.v09652,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove12)]⟩,
     ⟨(blockIndex 1), (blockIndex 65), ByShape.mark1, ByShape.mark65, ByShape.template7, [
       (EN.Certificate.SharedKeys.v09692,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove12)]⟩,
     ⟨(blockIndex 1), (blockIndex 66), ByShape.mark1, ByShape.mark66, ByShape.template7, [
       (EN.Certificate.SharedKeys.v09678,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove11)]⟩,
     ⟨(blockIndex 1), (blockIndex 67), ByShape.mark1, ByShape.mark67, ByShape.template7, [
       (EN.Certificate.SharedKeys.v09720,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove11)]⟩,
     ⟨(blockIndex 1), (blockIndex 68), ByShape.mark1, ByShape.mark68, ByShape.template7, [
       (EN.Certificate.SharedKeys.v09725,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove11)]⟩,
     ⟨(blockIndex 1), (blockIndex 69), ByShape.mark1, ByShape.mark69, ByShape.template8, [
       (EN.Certificate.SharedKeys.v10425,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 1), (blockIndex 70), ByShape.mark1, ByShape.mark70, ByShape.template8, [
       (EN.Certificate.SharedKeys.v10530,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 1), (blockIndex 71), ByShape.mark1, ByShape.mark71, ByShape.template8, [
       (EN.Certificate.SharedKeys.v10537,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 1), (blockIndex 72), ByShape.mark1, ByShape.mark72, ByShape.template8, [
       (EN.Certificate.SharedKeys.v10481,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 1), (blockIndex 73), ByShape.mark1, ByShape.mark73, ByShape.template8, [
       (EN.Certificate.SharedKeys.v10544,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 1), (blockIndex 74), ByShape.mark1, ByShape.mark74, ByShape.template8, [
       (EN.Certificate.SharedKeys.v10558,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 1), (blockIndex 75), ByShape.mark1, ByShape.mark75, ByShape.template8, [
       (EN.Certificate.SharedKeys.v10551,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 1), (blockIndex 76), ByShape.mark1, ByShape.mark76, ByShape.template8, [
       (EN.Certificate.SharedKeys.v10572,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 1), (blockIndex 77), ByShape.mark1, ByShape.mark77, ByShape.template8, [
       (EN.Certificate.SharedKeys.v10565,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 1), (blockIndex 78), ByShape.mark1, ByShape.mark78, ByShape.template25, [
       (EN.Certificate.SharedKeys.v02568,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 1), (blockIndex 79), ByShape.mark1, ByShape.mark79, ByShape.template26, [
       (EN.Certificate.SharedKeys.v06228,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 1), (blockIndex 80), ByShape.mark1, ByShape.mark80, ByShape.template25, [
       (EN.Certificate.SharedKeys.v02623,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 1), (blockIndex 81), ByShape.mark1, ByShape.mark81, ByShape.template26, [
       (EN.Certificate.SharedKeys.v06207,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 1), (blockIndex 82), ByShape.mark1, ByShape.mark82, ByShape.template25, [
       (EN.Certificate.SharedKeys.v02644,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 1), (blockIndex 83), ByShape.mark1, ByShape.mark83, ByShape.template26, [
       (EN.Certificate.SharedKeys.v06249,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 1), (blockIndex 84), ByShape.mark1, ByShape.mark84, ByShape.template25, [
       (EN.Certificate.SharedKeys.v02665,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 1), (blockIndex 85), ByShape.mark1, ByShape.mark85, ByShape.template26, [
       (EN.Certificate.SharedKeys.v06242,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 1), (blockIndex 86), ByShape.mark1, ByShape.mark86, ByShape.template25, [
       (EN.Certificate.SharedKeys.v02678,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 1), (blockIndex 87), ByShape.mark1, ByShape.mark87, ByShape.template26, [
       (EN.Certificate.SharedKeys.v06235,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 1), (blockIndex 88), ByShape.mark1, ByShape.mark88, ByShape.template25, [
       (EN.Certificate.SharedKeys.v02699,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 1), (blockIndex 89), ByShape.mark1, ByShape.mark89, ByShape.template26, [
       (EN.Certificate.SharedKeys.v06214,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 1), (blockIndex 90), ByShape.mark1, ByShape.mark90, ByShape.template26, [
       (EN.Certificate.SharedKeys.v06221,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 1), (blockIndex 91), ByShape.mark1, ByShape.mark91, ByShape.template27, [
       (EN.Certificate.SharedKeys.v09619,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove15)]⟩,
     ⟨(blockIndex 1), (blockIndex 92), ByShape.mark1, ByShape.mark92, ByShape.template27, [
       (EN.Certificate.SharedKeys.v09612,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 1), (blockIndex 93), ByShape.mark1, ByShape.mark93, ByShape.template27, [
       (EN.Certificate.SharedKeys.v09624,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 1), (blockIndex 94), ByShape.mark1, ByShape.mark94, ByShape.template27, [
       (EN.Certificate.SharedKeys.v09631,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove16)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives0224
end
end

section
section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives0256


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 1), (blockIndex 95), ByShape.mark1, ByShape.mark95, ByShape.template27, [
      (EN.Certificate.SharedKeys.v09652,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 1), (blockIndex 96), ByShape.mark1, ByShape.mark96, ByShape.template27, [
       (EN.Certificate.SharedKeys.v09659,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 1), (blockIndex 97), ByShape.mark1, ByShape.mark97, ByShape.template27, [
       (EN.Certificate.SharedKeys.v09638,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 1), (blockIndex 98), ByShape.mark1, ByShape.mark98, ByShape.template27, [
       (EN.Certificate.SharedKeys.v09645,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 1), (blockIndex 99), ByShape.mark1, ByShape.mark99, ByShape.template28, [
       (EN.Certificate.SharedKeys.v07730,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove17)]⟩,
     ⟨(blockIndex 1), (blockIndex 100), ByShape.mark1, ByShape.mark100, ByShape.template28, [
       (EN.Certificate.SharedKeys.v07822,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove17)]⟩,
     ⟨(blockIndex 1), (blockIndex 101), ByShape.mark1, ByShape.mark101, ByShape.template28, [
       (EN.Certificate.SharedKeys.v07835,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove17)]⟩,
     ⟨(blockIndex 1), (blockIndex 102), ByShape.mark1, ByShape.mark102, ByShape.template28, [
       (EN.Certificate.SharedKeys.v07794,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove17)]⟩,
     ⟨(blockIndex 1), (blockIndex 103), ByShape.mark1, ByShape.mark103, ByShape.template28, [
       (EN.Certificate.SharedKeys.v07762,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove17)]⟩,
     ⟨(blockIndex 1), (blockIndex 104), ByShape.mark1, ByShape.mark104, ByShape.template28, [
       (EN.Certificate.SharedKeys.v07794,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 1), (blockIndex 105), ByShape.mark1, ByShape.mark105, ByShape.template28, [
       (EN.Certificate.SharedKeys.v07828,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove17)]⟩,
     ⟨(blockIndex 1), (blockIndex 106), ByShape.mark1, ByShape.mark106, ByShape.template28, [
       (EN.Certificate.SharedKeys.v07828,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 1), (blockIndex 107), ByShape.mark1, ByShape.mark107, ByShape.template29, [
       (EN.Certificate.SharedKeys.v10439,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 1), (blockIndex 108), ByShape.mark1, ByShape.mark108, ByShape.template29, [
       (EN.Certificate.SharedKeys.v10621,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 1), (blockIndex 109), ByShape.mark1, ByShape.mark109, ByShape.template29, [
       (EN.Certificate.SharedKeys.v10635,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 1), (blockIndex 110), ByShape.mark1, ByShape.mark110, ByShape.template29, [
       (EN.Certificate.SharedKeys.v10628,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 1), (blockIndex 111), ByShape.mark1, ByShape.mark111, ByShape.template29, [
       (EN.Certificate.SharedKeys.v10544,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 1), (blockIndex 112), ByShape.mark1, ByShape.mark112, ByShape.template29, [
       (EN.Certificate.SharedKeys.v10586,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 1), (blockIndex 113), ByShape.mark1, ByShape.mark113, ByShape.template29, [
       (EN.Certificate.SharedKeys.v10495,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 1), (blockIndex 114), ByShape.mark1, ByShape.mark114, ByShape.template29, [
       (EN.Certificate.SharedKeys.v10649,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 1), (blockIndex 115), ByShape.mark1, ByShape.mark115, ByShape.template29, [
       (EN.Certificate.SharedKeys.v10642,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 1), (blockIndex 116), ByShape.mark1, ByShape.mark116, ByShape.template9, [
       (EN.Certificate.SharedKeys.v12521,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 1), (blockIndex 117), ByShape.mark1, ByShape.mark117, ByShape.template9, [
       (EN.Certificate.SharedKeys.v12545,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 1), (blockIndex 118), ByShape.mark1, ByShape.mark118, ByShape.template9, [
       (EN.Certificate.SharedKeys.v12549,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 1), (blockIndex 119), ByShape.mark1, ByShape.mark119, ByShape.template9, [
       (EN.Certificate.SharedKeys.v12556,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 1), (blockIndex 120), ByShape.mark1, ByShape.mark120, ByShape.template9, [
       (EN.Certificate.SharedKeys.v12559,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 1), (blockIndex 121), ByShape.mark1, ByShape.mark121, ByShape.template9, [
       (EN.Certificate.SharedKeys.v12521,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove23)]⟩,
     ⟨(blockIndex 1), (blockIndex 122), ByShape.mark1, ByShape.mark122, ByShape.template9, [
       (EN.Certificate.SharedKeys.v12559,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove23)]⟩,
     ⟨(blockIndex 1), (blockIndex 123), ByShape.mark1, ByShape.mark123, ByShape.template9, [
       (EN.Certificate.SharedKeys.v12549,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove23)]⟩,
     ⟨(blockIndex 1), (blockIndex 124), ByShape.mark1, ByShape.mark124, ByShape.template10, [
       (EN.Certificate.SharedKeys.v12836,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 1), (blockIndex 125), ByShape.mark1, ByShape.mark125, ByShape.template10, [
       (EN.Certificate.SharedKeys.v12874,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 1), (blockIndex 126), ByShape.mark1, ByShape.mark126, ByShape.template10, [
       (EN.Certificate.SharedKeys.v12887,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove24)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives0256
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives0288


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 1), (blockIndex 127), ByShape.mark1, ByShape.mark127, ByShape.template10, [
      (EN.Certificate.SharedKeys.v12881,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 1), (blockIndex 128), ByShape.mark1, ByShape.mark128, ByShape.template10, [
       (EN.Certificate.SharedKeys.v12894,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 1), (blockIndex 129), ByShape.mark1, ByShape.mark129, ByShape.template10, [
       (EN.Certificate.SharedKeys.v12901,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 1), (blockIndex 130), ByShape.mark1, ByShape.mark130, ByShape.template10, [
       (EN.Certificate.SharedKeys.v12908,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 1), (blockIndex 131), ByShape.mark1, ByShape.mark131, ByShape.template10, [
       (EN.Certificate.SharedKeys.v12915,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 1), (blockIndex 132), ByShape.mark1, ByShape.mark132, ByShape.template10, [
       (EN.Certificate.SharedKeys.v12922,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 1), (blockIndex 133), ByShape.mark1, ByShape.mark133, ByShape.template30, [
       (EN.Certificate.SharedKeys.v12849,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 1), (blockIndex 134), ByShape.mark1, ByShape.mark134, ByShape.template30, [
       (EN.Certificate.SharedKeys.v12960,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 1), (blockIndex 135), ByShape.mark1, ByShape.mark135, ByShape.template30, [
       (EN.Certificate.SharedKeys.v12966,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 1), (blockIndex 136), ByShape.mark1, ByShape.mark136, ByShape.template30, [
       (EN.Certificate.SharedKeys.v12894,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 1), (blockIndex 137), ByShape.mark1, ByShape.mark137, ByShape.template30, [
       (EN.Certificate.SharedKeys.v12935,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 1), (blockIndex 138), ByShape.mark1, ByShape.mark138, ByShape.template30, [
       (EN.Certificate.SharedKeys.v12894,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove27)]⟩,
     ⟨(blockIndex 1), (blockIndex 139), ByShape.mark1, ByShape.mark139, ByShape.template30, [
       (EN.Certificate.SharedKeys.v12972,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 1), (blockIndex 140), ByShape.mark1, ByShape.mark140, ByShape.template30, [
       (EN.Certificate.SharedKeys.v12979,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 1), (blockIndex 141), ByShape.mark1, ByShape.mark141, ByShape.template30, [
       (EN.Certificate.SharedKeys.v12972,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove27)]⟩,
     ⟨(blockIndex 1), (blockIndex 142), ByShape.mark1, ByShape.mark142, ByShape.template11, [
       (EN.Certificate.SharedKeys.v13635,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 1), (blockIndex 143), ByShape.mark1, ByShape.mark143, ByShape.template11, [
       (EN.Certificate.SharedKeys.v13722,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 1), (blockIndex 144), ByShape.mark1, ByShape.mark144, ByShape.template11, [
       (EN.Certificate.SharedKeys.v13729,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 1), (blockIndex 145), ByShape.mark1, ByShape.mark145, ByShape.template11, [
       (EN.Certificate.SharedKeys.v13668,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 1), (blockIndex 146), ByShape.mark1, ByShape.mark146, ByShape.template11, [
       (EN.Certificate.SharedKeys.v13736,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 1), (blockIndex 147), ByShape.mark1, ByShape.mark147, ByShape.template11, [
       (EN.Certificate.SharedKeys.v13741,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 1), (blockIndex 148), ByShape.mark1, ByShape.mark148, ByShape.template11, [
       (EN.Certificate.SharedKeys.v13687,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove29)]⟩,
     ⟨(blockIndex 1), (blockIndex 149), ByShape.mark1, ByShape.mark149, ByShape.template11, [
       (EN.Certificate.SharedKeys.v13762,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 1), (blockIndex 150), ByShape.mark1, ByShape.mark150, ByShape.template11, [
       (EN.Certificate.SharedKeys.v13748,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 1), (blockIndex 151), ByShape.mark1, ByShape.mark151, ByShape.template11, [
       (EN.Certificate.SharedKeys.v13755,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 1), (blockIndex 152), ByShape.mark1, ByShape.mark152, ByShape.template12, [
       (EN.Certificate.SharedKeys.v02566,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 1), (blockIndex 153), ByShape.mark1, ByShape.mark153, ByShape.template13, [
       (EN.Certificate.SharedKeys.v08301,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 1), (blockIndex 154), ByShape.mark1, ByShape.mark154, ByShape.template12, [
       (EN.Certificate.SharedKeys.v02621,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 1), (blockIndex 155), ByShape.mark1, ByShape.mark155, ByShape.template13, [
       (EN.Certificate.SharedKeys.v08313,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 1), (blockIndex 156), ByShape.mark1, ByShape.mark156, ByShape.template12, [
       (EN.Certificate.SharedKeys.v02642,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 1), (blockIndex 157), ByShape.mark1, ByShape.mark157, ByShape.template13, [
       (EN.Certificate.SharedKeys.v08253,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 1), (blockIndex 158), ByShape.mark1, ByShape.mark158, ByShape.template12, [
       (EN.Certificate.SharedKeys.v02663,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove0)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives0288
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives0320


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 1), (blockIndex 159), ByShape.mark1, ByShape.mark159, ByShape.template13, [
      (EN.Certificate.SharedKeys.v08320,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 1), (blockIndex 160), ByShape.mark1, ByShape.mark160, ByShape.template12, [
       (EN.Certificate.SharedKeys.v02676,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 1), (blockIndex 161), ByShape.mark1, ByShape.mark161, ByShape.template13, [
       (EN.Certificate.SharedKeys.v08260,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove31)]⟩,
     ⟨(blockIndex 1), (blockIndex 162), ByShape.mark1, ByShape.mark162, ByShape.template12, [
       (EN.Certificate.SharedKeys.v02697,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 1), (blockIndex 163), ByShape.mark1, ByShape.mark163, ByShape.template13, [
       (EN.Certificate.SharedKeys.v08325,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 1), (blockIndex 164), ByShape.mark1, ByShape.mark164, ByShape.template13, [
       (EN.Certificate.SharedKeys.v08284,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 1), (blockIndex 165), ByShape.mark1, ByShape.mark165, ByShape.template14, [
       (EN.Certificate.SharedKeys.v09862,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 1), (blockIndex 166), ByShape.mark1, ByShape.mark166, ByShape.template14, [
       (EN.Certificate.SharedKeys.v09904,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 1), (blockIndex 167), ByShape.mark1, ByShape.mark167, ByShape.template14, [
       (EN.Certificate.SharedKeys.v09813,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 1), (blockIndex 168), ByShape.mark1, ByShape.mark168, ByShape.template14, [
       (EN.Certificate.SharedKeys.v09911,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 1), (blockIndex 169), ByShape.mark1, ByShape.mark169, ByShape.template14, [
       (EN.Certificate.SharedKeys.v09932,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 1), (blockIndex 170), ByShape.mark1, ByShape.mark170, ByShape.template14, [
       (EN.Certificate.SharedKeys.v09918,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 1), (blockIndex 171), ByShape.mark1, ByShape.mark171, ByShape.template14, [
       (EN.Certificate.SharedKeys.v09939,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 1), (blockIndex 172), ByShape.mark1, ByShape.mark172, ByShape.template14, [
       (EN.Certificate.SharedKeys.v09925,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 1), (blockIndex 173), ByShape.mark1, ByShape.mark173, ByShape.template31, [
       (EN.Certificate.SharedKeys.v09890,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove33)]⟩,
     ⟨(blockIndex 1), (blockIndex 174), ByShape.mark1, ByShape.mark174, ByShape.template31, [
       (EN.Certificate.SharedKeys.v10030,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove33)]⟩,
     ⟨(blockIndex 1), (blockIndex 175), ByShape.mark1, ByShape.mark175, ByShape.template31, [
       (EN.Certificate.SharedKeys.v09995,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove33)]⟩,
     ⟨(blockIndex 1), (blockIndex 176), ByShape.mark1, ByShape.mark176, ByShape.template31, [
       (EN.Certificate.SharedKeys.v09932,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove33)]⟩,
     ⟨(blockIndex 1), (blockIndex 177), ByShape.mark1, ByShape.mark177, ByShape.template31, [
       (EN.Certificate.SharedKeys.v09841,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove33)]⟩,
     ⟨(blockIndex 1), (blockIndex 178), ByShape.mark1, ByShape.mark178, ByShape.template31, [
       (EN.Certificate.SharedKeys.v09967,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove33)]⟩,
     ⟨(blockIndex 1), (blockIndex 179), ByShape.mark1, ByShape.mark179, ByShape.template31, [
       (EN.Certificate.SharedKeys.v10037,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove33)]⟩,
     ⟨(blockIndex 1), (blockIndex 180), ByShape.mark1, ByShape.mark180, ByShape.template31, [
       (EN.Certificate.SharedKeys.v10016,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove33)]⟩,
     ⟨(blockIndex 1), (blockIndex 181), ByShape.mark1, ByShape.mark181, ByShape.template15, [
       (EN.Certificate.SharedKeys.v13041,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove34)]⟩,
     ⟨(blockIndex 1), (blockIndex 182), ByShape.mark1, ByShape.mark182, ByShape.template15, [
       (EN.Certificate.SharedKeys.v13105,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove34)]⟩,
     ⟨(blockIndex 1), (blockIndex 183), ByShape.mark1, ByShape.mark183, ByShape.template15, [
       (EN.Certificate.SharedKeys.v13068,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove34)]⟩,
     ⟨(blockIndex 1), (blockIndex 184), ByShape.mark1, ByShape.mark184, ByShape.template15, [
       (EN.Certificate.SharedKeys.v13068,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove35)]⟩,
     ⟨(blockIndex 1), (blockIndex 185), ByShape.mark1, ByShape.mark185, ByShape.template15, [
       (EN.Certificate.SharedKeys.v13111,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove34)]⟩,
     ⟨(blockIndex 1), (blockIndex 186), ByShape.mark1, ByShape.mark186, ByShape.template15, [
       (EN.Certificate.SharedKeys.v13075,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 1), (blockIndex 187), ByShape.mark1, ByShape.mark187, ByShape.template15, [
       (EN.Certificate.SharedKeys.v13075,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 1), (blockIndex 188), ByShape.mark1, ByShape.mark188, ByShape.template15, [
       (EN.Certificate.SharedKeys.v13115,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove34)]⟩,
     ⟨(blockIndex 1), (blockIndex 189), ByShape.mark1, ByShape.mark189, ByShape.template15, [
       (EN.Certificate.SharedKeys.v13121,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove34)]⟩,
     ⟨(blockIndex 1), (blockIndex 190), ByShape.mark1, ByShape.mark190, ByShape.template16, [
       (EN.Certificate.SharedKeys.v10380,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove38)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives0320
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives0352


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 1), (blockIndex 191), ByShape.mark1, ByShape.mark191, ByShape.template16, [
      (EN.Certificate.SharedKeys.v10399,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove38)]⟩,
     ⟨(blockIndex 1), (blockIndex 192), ByShape.mark1, ByShape.mark192, ByShape.template16, [
       (EN.Certificate.SharedKeys.v10366,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove38)]⟩,
     ⟨(blockIndex 1), (blockIndex 193), ByShape.mark1, ByShape.mark193, ByShape.template16, [
       (EN.Certificate.SharedKeys.v10300,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove38)]⟩,
     ⟨(blockIndex 1), (blockIndex 194), ByShape.mark1, ByShape.mark194, ByShape.template16, [
       (EN.Certificate.SharedKeys.v10392,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 1), (blockIndex 195), ByShape.mark1, ByShape.mark195, ByShape.template16, [
       (EN.Certificate.SharedKeys.v10347,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 1), (blockIndex 196), ByShape.mark1, ByShape.mark196, ByShape.template16, [
       (EN.Certificate.SharedKeys.v10333,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove38)]⟩,
     ⟨(blockIndex 1), (blockIndex 197), ByShape.mark1, ByShape.mark197, ByShape.template16, [
       (EN.Certificate.SharedKeys.v10406,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove38)]⟩,
     ⟨(blockIndex 1), (blockIndex 198), ByShape.mark1, ByShape.mark198, ByShape.template17, [
       (EN.Certificate.SharedKeys.v11128,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 1), (blockIndex 199), ByShape.mark1, ByShape.mark199, ByShape.template17, [
       (EN.Certificate.SharedKeys.v11170,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 1), (blockIndex 200), ByShape.mark1, ByShape.mark200, ByShape.template17, [
       (EN.Certificate.SharedKeys.v11089,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 1), (blockIndex 201), ByShape.mark1, ByShape.mark201, ByShape.template17, [
       (EN.Certificate.SharedKeys.v11128,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove41)]⟩,
     ⟨(blockIndex 1), (blockIndex 202), ByShape.mark1, ByShape.mark202, ByShape.template17, [
       (EN.Certificate.SharedKeys.v11176,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 1), (blockIndex 203), ByShape.mark1, ByShape.mark203, ByShape.template17, [
       (EN.Certificate.SharedKeys.v11189,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 1), (blockIndex 204), ByShape.mark1, ByShape.mark204, ByShape.template17, [
       (EN.Certificate.SharedKeys.v11183,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 1), (blockIndex 205), ByShape.mark1, ByShape.mark205, ByShape.template17, [
       (EN.Certificate.SharedKeys.v11176,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove41)]⟩,
     ⟨(blockIndex 1), (blockIndex 206), ByShape.mark1, ByShape.mark206, ByShape.template17, [
       (EN.Certificate.SharedKeys.v11189,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove41)]⟩,
     ⟨(blockIndex 1), (blockIndex 207), ByShape.mark1, ByShape.mark207, ByShape.template18, [
       (EN.Certificate.SharedKeys.v13472,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 1), (blockIndex 208), ByShape.mark1, ByShape.mark208, ByShape.template18, [
       (EN.Certificate.SharedKeys.v13566,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 1), (blockIndex 209), ByShape.mark1, ByShape.mark209, ByShape.template18, [
       (EN.Certificate.SharedKeys.v13526,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 1), (blockIndex 210), ByShape.mark1, ByShape.mark210, ByShape.template18, [
       (EN.Certificate.SharedKeys.v13491,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove43)]⟩,
     ⟨(blockIndex 1), (blockIndex 211), ByShape.mark1, ByShape.mark211, ByShape.template18, [
       (EN.Certificate.SharedKeys.v13585,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 1), (blockIndex 212), ByShape.mark1, ByShape.mark212, ByShape.template18, [
       (EN.Certificate.SharedKeys.v13578,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 1), (blockIndex 213), ByShape.mark1, ByShape.mark213, ByShape.template18, [
       (EN.Certificate.SharedKeys.v13573,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 1), (blockIndex 214), ByShape.mark1, ByShape.mark214, ByShape.template18, [
       (EN.Certificate.SharedKeys.v13538,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove43)]⟩,
     ⟨(blockIndex 1), (blockIndex 215), ByShape.mark1, ByShape.mark215, ByShape.template18, [
       (EN.Certificate.SharedKeys.v13592,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 1), (blockIndex 216), ByShape.mark1, ByShape.mark216, ByShape.template19, [
       (EN.Certificate.SharedKeys.v13846,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 1), (blockIndex 217), ByShape.mark1, ByShape.mark217, ByShape.template19, [
       (EN.Certificate.SharedKeys.v13933,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 1), (blockIndex 218), ByShape.mark1, ByShape.mark218, ByShape.template19, [
       (EN.Certificate.SharedKeys.v13901,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 1), (blockIndex 219), ByShape.mark1, ByShape.mark219, ByShape.template19, [
       (EN.Certificate.SharedKeys.v13846,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove45)]⟩,
     ⟨(blockIndex 1), (blockIndex 220), ByShape.mark1, ByShape.mark220, ByShape.template19, [
       (EN.Certificate.SharedKeys.v13939,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 1), (blockIndex 221), ByShape.mark1, ByShape.mark221, ByShape.template19, [
       (EN.Certificate.SharedKeys.v13958,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 1), (blockIndex 222), ByShape.mark1, ByShape.mark222, ByShape.template19, [
       (EN.Certificate.SharedKeys.v13952,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove44)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives0352
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives0384


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 1), (blockIndex 223), ByShape.mark1, ByShape.mark223, ByShape.template19, [
      (EN.Certificate.SharedKeys.v13946,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 1), (blockIndex 224), ByShape.mark1, ByShape.mark224, ByShape.template19, [
       (EN.Certificate.SharedKeys.v13939,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove45)]⟩,
     ⟨(blockIndex 1), (blockIndex 225), ByShape.mark1, ByShape.mark225, ByShape.template19, [
       (EN.Certificate.SharedKeys.v13958,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove45)]⟩,
     ⟨(blockIndex 1), (blockIndex 226), ByShape.mark1, ByShape.mark226, ByShape.template32, [
       (EN.Certificate.SharedKeys.v10293,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 1), (blockIndex 227), ByShape.mark1, ByShape.mark227, ByShape.template32, [
       (EN.Certificate.SharedKeys.v10276,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 1), (blockIndex 228), ByShape.mark1, ByShape.mark228, ByShape.template32, [
       (EN.Certificate.SharedKeys.v10293,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 1), (blockIndex 229), ByShape.mark1, ByShape.mark229, ByShape.template32, [
       (EN.Certificate.SharedKeys.v10300,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 1), (blockIndex 230), ByShape.mark1, ByShape.mark230, ByShape.template32, [
       (EN.Certificate.SharedKeys.v10288,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 1), (blockIndex 231), ByShape.mark1, ByShape.mark231, ByShape.template32, [
       (EN.Certificate.SharedKeys.v10281,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 1), (blockIndex 232), ByShape.mark1, ByShape.mark232, ByShape.template32, [
       (EN.Certificate.SharedKeys.v10281,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 1), (blockIndex 233), ByShape.mark1, ByShape.mark233, ByShape.template32, [
       (EN.Certificate.SharedKeys.v10300,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 1), (blockIndex 234), ByShape.mark1, ByShape.mark234, ByShape.template33, [
       (EN.Certificate.SharedKeys.v13479,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove48)]⟩,
     ⟨(blockIndex 1), (blockIndex 235), ByShape.mark1, ByShape.mark235, ByShape.template33, [
       (EN.Certificate.SharedKeys.v13458,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove49)]⟩,
     ⟨(blockIndex 1), (blockIndex 236), ByShape.mark1, ByShape.mark236, ByShape.template33, [
       (EN.Certificate.SharedKeys.v13498,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove49)]⟩,
     ⟨(blockIndex 1), (blockIndex 237), ByShape.mark1, ByShape.mark237, ByShape.template33, [
       (EN.Certificate.SharedKeys.v13505,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove49)]⟩,
     ⟨(blockIndex 1), (blockIndex 238), ByShape.mark1, ByShape.mark238, ByShape.template33, [
       (EN.Certificate.SharedKeys.v13491,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove49)]⟩,
     ⟨(blockIndex 1), (blockIndex 239), ByShape.mark1, ByShape.mark239, ByShape.template33, [
       (EN.Certificate.SharedKeys.v13484,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove49)]⟩,
     ⟨(blockIndex 1), (blockIndex 240), ByShape.mark1, ByShape.mark240, ByShape.template33, [
       (EN.Certificate.SharedKeys.v13472,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove49)]⟩,
     ⟨(blockIndex 1), (blockIndex 241), ByShape.mark1, ByShape.mark241, ByShape.template33, [
       (EN.Certificate.SharedKeys.v13465,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove49)]⟩,
     ⟨(blockIndex 1), (blockIndex 242), ByShape.mark1, ByShape.mark242, ByShape.template33, [
       (EN.Certificate.SharedKeys.v13512,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove49)]⟩,
     ⟨(blockIndex 1), (blockIndex 243), ByShape.mark1, ByShape.mark243, ByShape.template34, [
       (EN.Certificate.SharedKeys.v11135,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove50)]⟩,
     ⟨(blockIndex 1), (blockIndex 244), ByShape.mark1, ByShape.mark244, ByShape.template34, [
       (EN.Certificate.SharedKeys.v11196,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove50)]⟩,
     ⟨(blockIndex 1), (blockIndex 245), ByShape.mark1, ByShape.mark245, ByShape.template34, [
       (EN.Certificate.SharedKeys.v11216,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove50)]⟩,
     ⟨(blockIndex 1), (blockIndex 246), ByShape.mark1, ByShape.mark246, ByShape.template34, [
       (EN.Certificate.SharedKeys.v11176,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove50)]⟩,
     ⟨(blockIndex 1), (blockIndex 247), ByShape.mark1, ByShape.mark247, ByShape.template34, [
       (EN.Certificate.SharedKeys.v11095,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove50)]⟩,
     ⟨(blockIndex 1), (blockIndex 248), ByShape.mark1, ByShape.mark248, ByShape.template34, [
       (EN.Certificate.SharedKeys.v11142,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove51)]⟩,
     ⟨(blockIndex 1), (blockIndex 249), ByShape.mark1, ByShape.mark249, ByShape.template34, [
       (EN.Certificate.SharedKeys.v11209,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove50)]⟩,
     ⟨(blockIndex 1), (blockIndex 250), ByShape.mark1, ByShape.mark250, ByShape.template34, [
       (EN.Certificate.SharedKeys.v11203,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove50)]⟩,
     ⟨(blockIndex 1), (blockIndex 251), ByShape.mark1, ByShape.mark251, ByShape.template34, [
       (EN.Certificate.SharedKeys.v11223,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove50)]⟩,
     ⟨(blockIndex 1), (blockIndex 252), ByShape.mark1, ByShape.mark252, ByShape.template35, [
       (EN.Certificate.SharedKeys.v13853,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove52)]⟩,
     ⟨(blockIndex 1), (blockIndex 253), ByShape.mark1, ByShape.mark253, ByShape.template35, [
       (EN.Certificate.SharedKeys.v13965,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove52)]⟩,
     ⟨(blockIndex 1), (blockIndex 254), ByShape.mark1, ByShape.mark254, ByShape.template35, [
       (EN.Certificate.SharedKeys.v13992,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove52)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives0384
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives0416


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 1), (blockIndex 255), ByShape.mark1, ByShape.mark255, ByShape.template35, [
      (EN.Certificate.SharedKeys.v13985,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove52)]⟩,
     ⟨(blockIndex 1), (blockIndex 256), ByShape.mark1, ByShape.mark256, ByShape.template35, [
       (EN.Certificate.SharedKeys.v13939,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove52)]⟩,
     ⟨(blockIndex 1), (blockIndex 257), ByShape.mark1, ByShape.mark257, ByShape.template35, [
       (EN.Certificate.SharedKeys.v13907,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove52)]⟩,
     ⟨(blockIndex 1), (blockIndex 258), ByShape.mark1, ByShape.mark258, ByShape.template35, [
       (EN.Certificate.SharedKeys.v13860,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove53)]⟩,
     ⟨(blockIndex 1), (blockIndex 259), ByShape.mark1, ByShape.mark259, ByShape.template35, [
       (EN.Certificate.SharedKeys.v13978,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove52)]⟩,
     ⟨(blockIndex 1), (blockIndex 260), ByShape.mark1, ByShape.mark260, ByShape.template35, [
       (EN.Certificate.SharedKeys.v13972,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove52)]⟩,
     ⟨(blockIndex 1), (blockIndex 261), ByShape.mark1, ByShape.mark261, ByShape.template35, [
       (EN.Certificate.SharedKeys.v13999,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove52)]⟩,
     ⟨(blockIndex 1), (blockIndex 262), ByShape.mark1, ByShape.mark262, ByShape.template20, [
       (EN.Certificate.SharedKeys.v14659,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove54)]⟩,
     ⟨(blockIndex 1), (blockIndex 263), ByShape.mark1, ByShape.mark263, ByShape.template20, [
       (EN.Certificate.SharedKeys.v14678,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 1), (blockIndex 264), ByShape.mark1, ByShape.mark264, ByShape.template20, [
       (EN.Certificate.SharedKeys.v14659,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove55)]⟩,
     ⟨(blockIndex 1), (blockIndex 265), ByShape.mark1, ByShape.mark265, ByShape.template20, [
       (EN.Certificate.SharedKeys.v14681,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove57)]⟩,
     ⟨(blockIndex 1), (blockIndex 266), ByShape.mark1, ByShape.mark266, ByShape.template20, [
       (EN.Certificate.SharedKeys.v14670,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove63)]⟩,
     ⟨(blockIndex 1), (blockIndex 267), ByShape.mark1, ByShape.mark267, ByShape.template20, [
       (EN.Certificate.SharedKeys.v14659,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 1), (blockIndex 268), ByShape.mark1, ByShape.mark268, ByShape.template20, [
       (EN.Certificate.SharedKeys.v14670,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove57)]⟩,
     ⟨(blockIndex 1), (blockIndex 269), ByShape.mark1, ByShape.mark269, ByShape.template20, [
       (EN.Certificate.SharedKeys.v14659,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove64)]⟩,
     ⟨(blockIndex 1), (blockIndex 270), ByShape.mark1, ByShape.mark270, ByShape.template20, [
       (EN.Certificate.SharedKeys.v14681,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove63)]⟩,
     ⟨(blockIndex 1), (blockIndex 271), ByShape.mark1, ByShape.mark271, ByShape.template21, [
       (EN.Certificate.SharedKeys.v14734,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 1), (blockIndex 272), ByShape.mark1, ByShape.mark272, ByShape.template21, [
       (EN.Certificate.SharedKeys.v14826,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 1), (blockIndex 273), ByShape.mark1, ByShape.mark273, ByShape.template21, [
       (EN.Certificate.SharedKeys.v14787,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 1), (blockIndex 274), ByShape.mark1, ByShape.mark274, ByShape.template21, [
       (EN.Certificate.SharedKeys.v14702,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 1), (blockIndex 275), ByShape.mark1, ByShape.mark275, ByShape.template21, [
       (EN.Certificate.SharedKeys.v14837,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 1), (blockIndex 276), ByShape.mark1, ByShape.mark276, ByShape.template21, [
       (EN.Certificate.SharedKeys.v14851,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 1), (blockIndex 277), ByShape.mark1, ByShape.mark277, ByShape.template21, [
       (EN.Certificate.SharedKeys.v14844,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 1), (blockIndex 278), ByShape.mark1, ByShape.mark278, ByShape.template21, [
       (EN.Certificate.SharedKeys.v14745,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove67)]⟩,
     ⟨(blockIndex 1), (blockIndex 279), ByShape.mark1, ByShape.mark279, ByShape.template21, [
       (EN.Certificate.SharedKeys.v14794,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove67)]⟩,
     ⟨(blockIndex 1), (blockIndex 280), ByShape.mark1, ByShape.mark280, ByShape.template21, [
       (EN.Certificate.SharedKeys.v14833,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 1), (blockIndex 281), ByShape.mark1, ByShape.mark281, ByShape.template36, [
       (EN.Certificate.SharedKeys.v14759,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove69)]⟩,
     ⟨(blockIndex 1), (blockIndex 282), ByShape.mark1, ByShape.mark282, ByShape.template36, [
       (EN.Certificate.SharedKeys.v14858,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove69)]⟩,
     ⟨(blockIndex 1), (blockIndex 283), ByShape.mark1, ByShape.mark283, ByShape.template36, [
       (EN.Certificate.SharedKeys.v14862,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove68)]⟩,
     ⟨(blockIndex 1), (blockIndex 284), ByShape.mark1, ByShape.mark284, ByShape.template36, [
       (EN.Certificate.SharedKeys.v14837,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove69)]⟩,
     ⟨(blockIndex 1), (blockIndex 285), ByShape.mark1, ByShape.mark285, ByShape.template36, [
       (EN.Certificate.SharedKeys.v14805,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove69)]⟩,
     ⟨(blockIndex 1), (blockIndex 286), ByShape.mark1, ByShape.mark286, ByShape.template36, [
       (EN.Certificate.SharedKeys.v14709,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove69)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives0416
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives0448


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 1), (blockIndex 287), ByShape.mark1, ByShape.mark287, ByShape.template36, [
      (EN.Certificate.SharedKeys.v14862,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove69)]⟩,
     ⟨(blockIndex 1), (blockIndex 288), ByShape.mark1, ByShape.mark288, ByShape.template36, [
       (EN.Certificate.SharedKeys.v14805,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove68)]⟩,
     ⟨(blockIndex 1), (blockIndex 289), ByShape.mark1, ByShape.mark289, ByShape.template36, [
       (EN.Certificate.SharedKeys.v14759,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove68)]⟩,
     ⟨(blockIndex 1), (blockIndex 290), ByShape.mark1, ByShape.mark290, ByShape.template36, [
       (EN.Certificate.SharedKeys.v14837,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove68)]⟩,
     ⟨(blockIndex 1), (blockIndex 291), ByShape.mark1, ByShape.mark291, ByShape.template22, [
       (EN.Certificate.SharedKeys.v15050,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 1), (blockIndex 292), ByShape.mark1, ByShape.mark292, ByShape.template22, [
       (EN.Certificate.SharedKeys.v15069,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 1), (blockIndex 293), ByShape.mark1, ByShape.mark293, ByShape.template22, [
       (EN.Certificate.SharedKeys.v15076,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 1), (blockIndex 294), ByShape.mark1, ByShape.mark294, ByShape.template22, [
       (EN.Certificate.SharedKeys.v14920,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 1), (blockIndex 295), ByShape.mark1, ByShape.mark295, ByShape.template22, [
       (EN.Certificate.SharedKeys.v15083,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 1), (blockIndex 296), ByShape.mark1, ByShape.mark296, ByShape.template22, [
       (EN.Certificate.SharedKeys.v15088,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 1), (blockIndex 297), ByShape.mark1, ByShape.mark297, ByShape.template22, [
       (EN.Certificate.SharedKeys.v14934,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 1), (blockIndex 298), ByShape.mark1, ByShape.mark298, ByShape.template22, [
       (EN.Certificate.SharedKeys.v15095,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 1), (blockIndex 299), ByShape.mark1, ByShape.mark299, ByShape.template22, [
       (EN.Certificate.SharedKeys.v14981,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 1), (blockIndex 300), ByShape.mark1, ByShape.mark300, ByShape.template22, [
       (EN.Certificate.SharedKeys.v14995,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 1), (blockIndex 301), ByShape.mark1, ByShape.mark301, ByShape.template22, [
       (EN.Certificate.SharedKeys.v15026,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 2), (blockIndex 2), ByShape.mark2, ByShape.mark2, ByShape.template0, [
       (EN.Certificate.SharedKeys.v02717,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 2), (blockIndex 3), ByShape.mark2, ByShape.mark3, ByShape.template0, [
       (EN.Certificate.SharedKeys.v02675,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 2), (blockIndex 4), ByShape.mark2, ByShape.mark4, ByShape.template0, [
       (EN.Certificate.SharedKeys.v02738,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 2), (blockIndex 5), ByShape.mark2, ByShape.mark5, ByShape.template0, [
       (EN.Certificate.SharedKeys.v02751,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 2), (blockIndex 6), ByShape.mark2, ByShape.mark6, ByShape.template1, [
       (EN.Certificate.SharedKeys.v02601,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 2), (blockIndex 7), ByShape.mark2, ByShape.mark7, ByShape.template2, [
       (EN.Certificate.SharedKeys.v05504,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 2), (blockIndex 8), ByShape.mark2, ByShape.mark8, ByShape.template1, [
       (EN.Certificate.SharedKeys.v02656,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 2), (blockIndex 9), ByShape.mark2, ByShape.mark9, ByShape.template2, [
       (EN.Certificate.SharedKeys.v05546,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 2), (blockIndex 10), ByShape.mark2, ByShape.mark10, ByShape.template1, [
       (EN.Certificate.SharedKeys.v02732,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 2), (blockIndex 11), ByShape.mark2, ByShape.mark11, ByShape.template2, [
       (EN.Certificate.SharedKeys.v05581,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 2), (blockIndex 12), ByShape.mark2, ByShape.mark12, ByShape.template2, [
       (EN.Certificate.SharedKeys.v05588,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 2), (blockIndex 13), ByShape.mark2, ByShape.mark13, ByShape.template1, [
       (EN.Certificate.SharedKeys.v02685,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 2), (blockIndex 14), ByShape.mark2, ByShape.mark14, ByShape.template2, [
       (EN.Certificate.SharedKeys.v05595,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 2), (blockIndex 15), ByShape.mark2, ByShape.mark15, ByShape.template1, [
       (EN.Certificate.SharedKeys.v02745,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 2), (blockIndex 16), ByShape.mark2, ByShape.mark16, ByShape.template2, [
       (EN.Certificate.SharedKeys.v05602,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 2), (blockIndex 17), ByShape.mark2, ByShape.mark17, ByShape.template1, [
       (EN.Certificate.SharedKeys.v02766,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 2), (blockIndex 18), ByShape.mark2, ByShape.mark18, ByShape.template2, [
       (EN.Certificate.SharedKeys.v05609,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives0448
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives0480


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 2), (blockIndex 19), ByShape.mark2, ByShape.mark19, ByShape.template23, [
      (EN.Certificate.SharedKeys.v02596,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 2), (blockIndex 20), ByShape.mark2, ByShape.mark20, ByShape.template24, [
       (EN.Certificate.SharedKeys.v05525,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove3)]⟩,
     ⟨(blockIndex 2), (blockIndex 21), ByShape.mark2, ByShape.mark21, ByShape.template23, [
       (EN.Certificate.SharedKeys.v02651,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 2), (blockIndex 22), ByShape.mark2, ByShape.mark22, ByShape.template24, [
       (EN.Certificate.SharedKeys.v05651,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove3)]⟩,
     ⟨(blockIndex 2), (blockIndex 23), ByShape.mark2, ByShape.mark23, ByShape.template23, [
       (EN.Certificate.SharedKeys.v02727,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 2), (blockIndex 24), ByShape.mark2, ByShape.mark24, ByShape.template24, [
       (EN.Certificate.SharedKeys.v05665,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove3)]⟩,
     ⟨(blockIndex 2), (blockIndex 25), ByShape.mark2, ByShape.mark25, ByShape.template23, [
       (EN.Certificate.SharedKeys.v02690,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 2), (blockIndex 26), ByShape.mark2, ByShape.mark26, ByShape.template24, [
       (EN.Certificate.SharedKeys.v05567,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove3)]⟩,
     ⟨(blockIndex 2), (blockIndex 27), ByShape.mark2, ByShape.mark27, ByShape.template23, [
       (EN.Certificate.SharedKeys.v02745,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 2), (blockIndex 28), ByShape.mark2, ByShape.mark28, ByShape.template24, [
       (EN.Certificate.SharedKeys.v05602,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove3)]⟩,
     ⟨(blockIndex 2), (blockIndex 29), ByShape.mark2, ByShape.mark29, ByShape.template24, [
       (EN.Certificate.SharedKeys.v05630,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove3)]⟩,
     ⟨(blockIndex 2), (blockIndex 30), ByShape.mark2, ByShape.mark30, ByShape.template23, [
       (EN.Certificate.SharedKeys.v02761,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 2), (blockIndex 31), ByShape.mark2, ByShape.mark31, ByShape.template24, [
       (EN.Certificate.SharedKeys.v05672,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove3)]⟩,
     ⟨(blockIndex 2), (blockIndex 32), ByShape.mark2, ByShape.mark32, ByShape.template3, [
       (EN.Certificate.SharedKeys.v07637,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 2), (blockIndex 33), ByShape.mark2, ByShape.mark33, ByShape.template3, [
       (EN.Certificate.SharedKeys.v07654,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 2), (blockIndex 34), ByShape.mark2, ByShape.mark34, ByShape.template3, [
       (EN.Certificate.SharedKeys.v07678,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 2), (blockIndex 35), ByShape.mark2, ByShape.mark35, ByShape.template3, [
       (EN.Certificate.SharedKeys.v07685,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 2), (blockIndex 36), ByShape.mark2, ByShape.mark36, ByShape.template3, [
       (EN.Certificate.SharedKeys.v07665,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove6)]⟩,
     ⟨(blockIndex 2), (blockIndex 37), ByShape.mark2, ByShape.mark37, ByShape.template3, [
       (EN.Certificate.SharedKeys.v07691,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 2), (blockIndex 38), ByShape.mark2, ByShape.mark38, ByShape.template3, [
       (EN.Certificate.SharedKeys.v07696,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 2), (blockIndex 39), ByShape.mark2, ByShape.mark39, ByShape.template3, [
       (EN.Certificate.SharedKeys.v07700,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 2), (blockIndex 40), ByShape.mark2, ByShape.mark40, ByShape.template4, [
       (EN.Certificate.SharedKeys.v02592,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 2), (blockIndex 41), ByShape.mark2, ByShape.mark41, ByShape.template5, [
       (EN.Certificate.SharedKeys.v06340,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 2), (blockIndex 42), ByShape.mark2, ByShape.mark42, ByShape.template4, [
       (EN.Certificate.SharedKeys.v02647,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 2), (blockIndex 43), ByShape.mark2, ByShape.mark43, ByShape.template5, [
       (EN.Certificate.SharedKeys.v06368,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 2), (blockIndex 44), ByShape.mark2, ByShape.mark44, ByShape.template4, [
       (EN.Certificate.SharedKeys.v02723,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 2), (blockIndex 45), ByShape.mark2, ByShape.mark45, ByShape.template5, [
       (EN.Certificate.SharedKeys.v06361,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 2), (blockIndex 46), ByShape.mark2, ByShape.mark46, ByShape.template4, [
       (EN.Certificate.SharedKeys.v02678,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 2), (blockIndex 47), ByShape.mark2, ByShape.mark47, ByShape.template5, [
       (EN.Certificate.SharedKeys.v06235,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 2), (blockIndex 48), ByShape.mark2, ByShape.mark48, ByShape.template4, [
       (EN.Certificate.SharedKeys.v02741,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 2), (blockIndex 49), ByShape.mark2, ByShape.mark49, ByShape.template5, [
       (EN.Certificate.SharedKeys.v06375,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 2), (blockIndex 50), ByShape.mark2, ByShape.mark50, ByShape.template4, [
       (EN.Certificate.SharedKeys.v02757,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove0)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives0480
end
end

section
section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives0512


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 2), (blockIndex 51), ByShape.mark2, ByShape.mark51, ByShape.template5, [
      (EN.Certificate.SharedKeys.v06277,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 2), (blockIndex 52), ByShape.mark2, ByShape.mark52, ByShape.template5, [
       (EN.Certificate.SharedKeys.v06312,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 2), (blockIndex 53), ByShape.mark2, ByShape.mark53, ByShape.template6, [
       (EN.Certificate.SharedKeys.v07717,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 2), (blockIndex 54), ByShape.mark2, ByShape.mark54, ByShape.template6, [
       (EN.Certificate.SharedKeys.v07755,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 2), (blockIndex 55), ByShape.mark2, ByShape.mark55, ByShape.template6, [
       (EN.Certificate.SharedKeys.v07749,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 2), (blockIndex 56), ByShape.mark2, ByShape.mark56, ByShape.template6, [
       (EN.Certificate.SharedKeys.v07755,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove10)]⟩,
     ⟨(blockIndex 2), (blockIndex 57), ByShape.mark2, ByShape.mark57, ByShape.template6, [
       (EN.Certificate.SharedKeys.v07762,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 2), (blockIndex 58), ByShape.mark2, ByShape.mark58, ByShape.template6, [
       (EN.Certificate.SharedKeys.v07775,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 2), (blockIndex 59), ByShape.mark2, ByShape.mark59, ByShape.template6, [
       (EN.Certificate.SharedKeys.v07768,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 2), (blockIndex 60), ByShape.mark2, ByShape.mark60, ByShape.template6, [
       (EN.Certificate.SharedKeys.v07768,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove10)]⟩,
     ⟨(blockIndex 2), (blockIndex 61), ByShape.mark2, ByShape.mark61, ByShape.template7, [
       (EN.Certificate.SharedKeys.v09645,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove11)]⟩,
     ⟨(blockIndex 2), (blockIndex 62), ByShape.mark2, ByShape.mark62, ByShape.template7, [
       (EN.Certificate.SharedKeys.v09713,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove11)]⟩,
     ⟨(blockIndex 2), (blockIndex 63), ByShape.mark2, ByShape.mark63, ByShape.template7, [
       (EN.Certificate.SharedKeys.v09732,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove11)]⟩,
     ⟨(blockIndex 2), (blockIndex 64), ByShape.mark2, ByShape.mark64, ByShape.template7, [
       (EN.Certificate.SharedKeys.v09659,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove12)]⟩,
     ⟨(blockIndex 2), (blockIndex 65), ByShape.mark2, ByShape.mark65, ByShape.template7, [
       (EN.Certificate.SharedKeys.v09699,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove12)]⟩,
     ⟨(blockIndex 2), (blockIndex 66), ByShape.mark2, ByShape.mark66, ByShape.template7, [
       (EN.Certificate.SharedKeys.v09685,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove11)]⟩,
     ⟨(blockIndex 2), (blockIndex 67), ByShape.mark2, ByShape.mark67, ByShape.template7, [
       (EN.Certificate.SharedKeys.v09725,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove12)]⟩,
     ⟨(blockIndex 2), (blockIndex 68), ByShape.mark2, ByShape.mark68, ByShape.template7, [
       (EN.Certificate.SharedKeys.v09739,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove11)]⟩,
     ⟨(blockIndex 2), (blockIndex 69), ByShape.mark2, ByShape.mark69, ByShape.template8, [
       (EN.Certificate.SharedKeys.v10432,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 2), (blockIndex 70), ByShape.mark2, ByShape.mark70, ByShape.template8, [
       (EN.Certificate.SharedKeys.v10537,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 2), (blockIndex 71), ByShape.mark2, ByShape.mark71, ByShape.template8, [
       (EN.Certificate.SharedKeys.v10579,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 2), (blockIndex 72), ByShape.mark2, ByShape.mark72, ByShape.template8, [
       (EN.Certificate.SharedKeys.v10488,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 2), (blockIndex 73), ByShape.mark2, ByShape.mark73, ByShape.template8, [
       (EN.Certificate.SharedKeys.v10586,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 2), (blockIndex 74), ByShape.mark2, ByShape.mark74, ByShape.template8, [
       (EN.Certificate.SharedKeys.v10600,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 2), (blockIndex 75), ByShape.mark2, ByShape.mark75, ByShape.template8, [
       (EN.Certificate.SharedKeys.v10593,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 2), (blockIndex 76), ByShape.mark2, ByShape.mark76, ByShape.template8, [
       (EN.Certificate.SharedKeys.v10614,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 2), (blockIndex 77), ByShape.mark2, ByShape.mark77, ByShape.template8, [
       (EN.Certificate.SharedKeys.v10607,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 2), (blockIndex 78), ByShape.mark2, ByShape.mark78, ByShape.template25, [
       (EN.Certificate.SharedKeys.v02589,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 2), (blockIndex 79), ByShape.mark2, ByShape.mark79, ByShape.template26, [
       (EN.Certificate.SharedKeys.v06354,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 2), (blockIndex 80), ByShape.mark2, ByShape.mark80, ByShape.template25, [
       (EN.Certificate.SharedKeys.v02644,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 2), (blockIndex 81), ByShape.mark2, ByShape.mark81, ByShape.template26, [
       (EN.Certificate.SharedKeys.v06249,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 2), (blockIndex 82), ByShape.mark2, ByShape.mark82, ByShape.template25, [
       (EN.Certificate.SharedKeys.v02720,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove0)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives0512
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives0544


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 2), (blockIndex 83), ByShape.mark2, ByShape.mark83, ByShape.template26, [
      (EN.Certificate.SharedKeys.v06396,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 2), (blockIndex 84), ByShape.mark2, ByShape.mark84, ByShape.template25, [
       (EN.Certificate.SharedKeys.v02681,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 2), (blockIndex 85), ByShape.mark2, ByShape.mark85, ByShape.template26, [
       (EN.Certificate.SharedKeys.v06389,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 2), (blockIndex 86), ByShape.mark2, ByShape.mark86, ByShape.template25, [
       (EN.Certificate.SharedKeys.v02741,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 2), (blockIndex 87), ByShape.mark2, ByShape.mark87, ByShape.template26, [
       (EN.Certificate.SharedKeys.v06375,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 2), (blockIndex 88), ByShape.mark2, ByShape.mark88, ByShape.template25, [
       (EN.Certificate.SharedKeys.v02754,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 2), (blockIndex 89), ByShape.mark2, ByShape.mark89, ByShape.template26, [
       (EN.Certificate.SharedKeys.v06291,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 2), (blockIndex 90), ByShape.mark2, ByShape.mark90, ByShape.template26, [
       (EN.Certificate.SharedKeys.v06326,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 2), (blockIndex 91), ByShape.mark2, ByShape.mark91, ByShape.template27, [
       (EN.Certificate.SharedKeys.v09631,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove15)]⟩,
     ⟨(blockIndex 2), (blockIndex 92), ByShape.mark2, ByShape.mark92, ByShape.template27, [
       (EN.Certificate.SharedKeys.v09624,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 2), (blockIndex 93), ByShape.mark2, ByShape.mark93, ByShape.template27, [
       (EN.Certificate.SharedKeys.v09666,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 2), (blockIndex 94), ByShape.mark2, ByShape.mark94, ByShape.template27, [
       (EN.Certificate.SharedKeys.v09673,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove15)]⟩,
     ⟨(blockIndex 2), (blockIndex 95), ByShape.mark2, ByShape.mark95, ByShape.template27, [
       (EN.Certificate.SharedKeys.v09692,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 2), (blockIndex 96), ByShape.mark2, ByShape.mark96, ByShape.template27, [
       (EN.Certificate.SharedKeys.v09699,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 2), (blockIndex 97), ByShape.mark2, ByShape.mark97, ByShape.template27, [
       (EN.Certificate.SharedKeys.v09678,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 2), (blockIndex 98), ByShape.mark2, ByShape.mark98, ByShape.template27, [
       (EN.Certificate.SharedKeys.v09685,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 2), (blockIndex 99), ByShape.mark2, ByShape.mark99, ByShape.template28, [
       (EN.Certificate.SharedKeys.v07743,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove17)]⟩,
     ⟨(blockIndex 2), (blockIndex 100), ByShape.mark2, ByShape.mark100, ByShape.template28, [
       (EN.Certificate.SharedKeys.v07835,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove17)]⟩,
     ⟨(blockIndex 2), (blockIndex 101), ByShape.mark2, ByShape.mark101, ByShape.template28, [
       (EN.Certificate.SharedKeys.v07861,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove17)]⟩,
     ⟨(blockIndex 2), (blockIndex 102), ByShape.mark2, ByShape.mark102, ByShape.template28, [
       (EN.Certificate.SharedKeys.v07815,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove17)]⟩,
     ⟨(blockIndex 2), (blockIndex 103), ByShape.mark2, ByShape.mark103, ByShape.template28, [
       (EN.Certificate.SharedKeys.v07775,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove17)]⟩,
     ⟨(blockIndex 2), (blockIndex 104), ByShape.mark2, ByShape.mark104, ByShape.template28, [
       (EN.Certificate.SharedKeys.v07815,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 2), (blockIndex 105), ByShape.mark2, ByShape.mark105, ByShape.template28, [
       (EN.Certificate.SharedKeys.v07854,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove17)]⟩,
     ⟨(blockIndex 2), (blockIndex 106), ByShape.mark2, ByShape.mark106, ByShape.template28, [
       (EN.Certificate.SharedKeys.v07854,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 2), (blockIndex 107), ByShape.mark2, ByShape.mark107, ByShape.template29, [
       (EN.Certificate.SharedKeys.v10453,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 2), (blockIndex 108), ByShape.mark2, ByShape.mark108, ByShape.template29, [
       (EN.Certificate.SharedKeys.v10635,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 2), (blockIndex 109), ByShape.mark2, ByShape.mark109, ByShape.template29, [
       (EN.Certificate.SharedKeys.v10684,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 2), (blockIndex 110), ByShape.mark2, ByShape.mark110, ByShape.template29, [
       (EN.Certificate.SharedKeys.v10663,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 2), (blockIndex 111), ByShape.mark2, ByShape.mark111, ByShape.template29, [
       (EN.Certificate.SharedKeys.v10558,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 2), (blockIndex 112), ByShape.mark2, ByShape.mark112, ByShape.template29, [
       (EN.Certificate.SharedKeys.v10600,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 2), (blockIndex 113), ByShape.mark2, ByShape.mark113, ByShape.template29, [
       (EN.Certificate.SharedKeys.v10509,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 2), (blockIndex 114), ByShape.mark2, ByShape.mark114, ByShape.template29, [
       (EN.Certificate.SharedKeys.v10698,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove19)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives0544
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives0576


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 2), (blockIndex 115), ByShape.mark2, ByShape.mark115, ByShape.template29, [
      (EN.Certificate.SharedKeys.v10691,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 2), (blockIndex 116), ByShape.mark2, ByShape.mark116, ByShape.template9, [
       (EN.Certificate.SharedKeys.v12528,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 2), (blockIndex 117), ByShape.mark2, ByShape.mark117, ByShape.template9, [
       (EN.Certificate.SharedKeys.v12549,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 2), (blockIndex 118), ByShape.mark2, ByShape.mark118, ByShape.template9, [
       (EN.Certificate.SharedKeys.v12566,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 2), (blockIndex 119), ByShape.mark2, ByShape.mark119, ByShape.template9, [
       (EN.Certificate.SharedKeys.v12559,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 2), (blockIndex 120), ByShape.mark2, ByShape.mark120, ByShape.template9, [
       (EN.Certificate.SharedKeys.v12573,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 2), (blockIndex 121), ByShape.mark2, ByShape.mark121, ByShape.template9, [
       (EN.Certificate.SharedKeys.v12538,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 2), (blockIndex 122), ByShape.mark2, ByShape.mark122, ByShape.template9, [
       (EN.Certificate.SharedKeys.v12578,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 2), (blockIndex 123), ByShape.mark2, ByShape.mark123, ByShape.template9, [
       (EN.Certificate.SharedKeys.v12582,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 2), (blockIndex 124), ByShape.mark2, ByShape.mark124, ByShape.template10, [
       (EN.Certificate.SharedKeys.v12843,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 2), (blockIndex 125), ByShape.mark2, ByShape.mark125, ByShape.template10, [
       (EN.Certificate.SharedKeys.v12887,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 2), (blockIndex 126), ByShape.mark2, ByShape.mark126, ByShape.template10, [
       (EN.Certificate.SharedKeys.v12929,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 2), (blockIndex 127), ByShape.mark2, ByShape.mark127, ByShape.template10, [
       (EN.Certificate.SharedKeys.v12887,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove25)]⟩,
     ⟨(blockIndex 2), (blockIndex 128), ByShape.mark2, ByShape.mark128, ByShape.template10, [
       (EN.Certificate.SharedKeys.v12935,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 2), (blockIndex 129), ByShape.mark2, ByShape.mark129, ByShape.template10, [
       (EN.Certificate.SharedKeys.v12941,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 2), (blockIndex 130), ByShape.mark2, ByShape.mark130, ByShape.template10, [
       (EN.Certificate.SharedKeys.v12947,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 2), (blockIndex 131), ByShape.mark2, ByShape.mark131, ByShape.template10, [
       (EN.Certificate.SharedKeys.v12947,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove25)]⟩,
     ⟨(blockIndex 2), (blockIndex 132), ByShape.mark2, ByShape.mark132, ByShape.template10, [
       (EN.Certificate.SharedKeys.v12954,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 2), (blockIndex 133), ByShape.mark2, ByShape.mark133, ByShape.template30, [
       (EN.Certificate.SharedKeys.v12855,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 2), (blockIndex 134), ByShape.mark2, ByShape.mark134, ByShape.template30, [
       (EN.Certificate.SharedKeys.v12966,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 2), (blockIndex 135), ByShape.mark2, ByShape.mark135, ByShape.template30, [
       (EN.Certificate.SharedKeys.v12985,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 2), (blockIndex 136), ByShape.mark2, ByShape.mark136, ByShape.template30, [
       (EN.Certificate.SharedKeys.v12901,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 2), (blockIndex 137), ByShape.mark2, ByShape.mark137, ByShape.template30, [
       (EN.Certificate.SharedKeys.v12941,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 2), (blockIndex 138), ByShape.mark2, ByShape.mark138, ByShape.template30, [
       (EN.Certificate.SharedKeys.v12901,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove27)]⟩,
     ⟨(blockIndex 2), (blockIndex 139), ByShape.mark2, ByShape.mark139, ByShape.template30, [
       (EN.Certificate.SharedKeys.v12991,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 2), (blockIndex 140), ByShape.mark2, ByShape.mark140, ByShape.template30, [
       (EN.Certificate.SharedKeys.v12998,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 2), (blockIndex 141), ByShape.mark2, ByShape.mark141, ByShape.template30, [
       (EN.Certificate.SharedKeys.v12991,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove27)]⟩,
     ⟨(blockIndex 2), (blockIndex 142), ByShape.mark2, ByShape.mark142, ByShape.template11, [
       (EN.Certificate.SharedKeys.v13642,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 2), (blockIndex 143), ByShape.mark2, ByShape.mark143, ByShape.template11, [
       (EN.Certificate.SharedKeys.v13729,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 2), (blockIndex 144), ByShape.mark2, ByShape.mark144, ByShape.template11, [
       (EN.Certificate.SharedKeys.v13769,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 2), (blockIndex 145), ByShape.mark2, ByShape.mark145, ByShape.template11, [
       (EN.Certificate.SharedKeys.v13675,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 2), (blockIndex 146), ByShape.mark2, ByShape.mark146, ByShape.template11, [
       (EN.Certificate.SharedKeys.v13741,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove29)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives0576
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives0608


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 2), (blockIndex 147), ByShape.mark2, ByShape.mark147, ByShape.template11, [
      (EN.Certificate.SharedKeys.v13776,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 2), (blockIndex 148), ByShape.mark2, ByShape.mark148, ByShape.template11, [
       (EN.Certificate.SharedKeys.v13694,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove29)]⟩,
     ⟨(blockIndex 2), (blockIndex 149), ByShape.mark2, ByShape.mark149, ByShape.template11, [
       (EN.Certificate.SharedKeys.v13795,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 2), (blockIndex 150), ByShape.mark2, ByShape.mark150, ByShape.template11, [
       (EN.Certificate.SharedKeys.v13781,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 2), (blockIndex 151), ByShape.mark2, ByShape.mark151, ByShape.template11, [
       (EN.Certificate.SharedKeys.v13788,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 2), (blockIndex 152), ByShape.mark2, ByShape.mark152, ByShape.template12, [
       (EN.Certificate.SharedKeys.v02587,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 2), (blockIndex 153), ByShape.mark2, ByShape.mark153, ByShape.template13, [
       (EN.Certificate.SharedKeys.v08246,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 2), (blockIndex 154), ByShape.mark2, ByShape.mark154, ByShape.template12, [
       (EN.Certificate.SharedKeys.v02642,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 2), (blockIndex 155), ByShape.mark2, ByShape.mark155, ByShape.template13, [
       (EN.Certificate.SharedKeys.v08253,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 2), (blockIndex 156), ByShape.mark2, ByShape.mark156, ByShape.template12, [
       (EN.Certificate.SharedKeys.v02718,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 2), (blockIndex 157), ByShape.mark2, ByShape.mark157, ByShape.template13, [
       (EN.Certificate.SharedKeys.v08227,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 2), (blockIndex 158), ByShape.mark2, ByShape.mark158, ByShape.template12, [
       (EN.Certificate.SharedKeys.v02676,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 2), (blockIndex 159), ByShape.mark2, ByShape.mark159, ByShape.template13, [
       (EN.Certificate.SharedKeys.v08260,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 2), (blockIndex 160), ByShape.mark2, ByShape.mark160, ByShape.template12, [
       (EN.Certificate.SharedKeys.v02739,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 2), (blockIndex 161), ByShape.mark2, ByShape.mark161, ByShape.template13, [
       (EN.Certificate.SharedKeys.v08234,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 2), (blockIndex 162), ByShape.mark2, ByShape.mark162, ByShape.template12, [
       (EN.Certificate.SharedKeys.v02752,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 2), (blockIndex 163), ByShape.mark2, ByShape.mark163, ByShape.template13, [
       (EN.Certificate.SharedKeys.v08267,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 2), (blockIndex 164), ByShape.mark2, ByShape.mark164, ByShape.template13, [
       (EN.Certificate.SharedKeys.v08239,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 2), (blockIndex 165), ByShape.mark2, ByShape.mark165, ByShape.template14, [
       (EN.Certificate.SharedKeys.v09806,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 2), (blockIndex 166), ByShape.mark2, ByShape.mark166, ByShape.template14, [
       (EN.Certificate.SharedKeys.v09813,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 2), (blockIndex 167), ByShape.mark2, ByShape.mark167, ByShape.template14, [
       (EN.Certificate.SharedKeys.v09799,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 2), (blockIndex 168), ByShape.mark2, ByShape.mark168, ByShape.template14, [
       (EN.Certificate.SharedKeys.v09820,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 2), (blockIndex 169), ByShape.mark2, ByShape.mark169, ByShape.template14, [
       (EN.Certificate.SharedKeys.v09841,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 2), (blockIndex 170), ByShape.mark2, ByShape.mark170, ByShape.template14, [
       (EN.Certificate.SharedKeys.v09827,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 2), (blockIndex 171), ByShape.mark2, ByShape.mark171, ByShape.template14, [
       (EN.Certificate.SharedKeys.v09848,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 2), (blockIndex 172), ByShape.mark2, ByShape.mark172, ByShape.template14, [
       (EN.Certificate.SharedKeys.v09834,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 2), (blockIndex 173), ByShape.mark2, ByShape.mark173, ByShape.template31, [
       (EN.Certificate.SharedKeys.v09876,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove33)]⟩,
     ⟨(blockIndex 2), (blockIndex 174), ByShape.mark2, ByShape.mark174, ByShape.template31, [
       (EN.Certificate.SharedKeys.v09995,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove33)]⟩,
     ⟨(blockIndex 2), (blockIndex 175), ByShape.mark2, ByShape.mark175, ByShape.template31, [
       (EN.Certificate.SharedKeys.v09981,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove33)]⟩,
     ⟨(blockIndex 2), (blockIndex 176), ByShape.mark2, ByShape.mark176, ByShape.template31, [
       (EN.Certificate.SharedKeys.v09918,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove33)]⟩,
     ⟨(blockIndex 2), (blockIndex 177), ByShape.mark2, ByShape.mark177, ByShape.template31, [
       (EN.Certificate.SharedKeys.v09827,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove33)]⟩,
     ⟨(blockIndex 2), (blockIndex 178), ByShape.mark2, ByShape.mark178, ByShape.template31, [
       (EN.Certificate.SharedKeys.v09953,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove33)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives0608
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives0640


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 2), (blockIndex 179), ByShape.mark2, ByShape.mark179, ByShape.template31, [
      (EN.Certificate.SharedKeys.v10002,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove33)]⟩,
     ⟨(blockIndex 2), (blockIndex 180), ByShape.mark2, ByShape.mark180, ByShape.template31, [
       (EN.Certificate.SharedKeys.v09988,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove33)]⟩,
     ⟨(blockIndex 2), (blockIndex 181), ByShape.mark2, ByShape.mark181, ByShape.template15, [
       (EN.Certificate.SharedKeys.v13034,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove34)]⟩,
     ⟨(blockIndex 2), (blockIndex 182), ByShape.mark2, ByShape.mark182, ByShape.template15, [
       (EN.Certificate.SharedKeys.v13068,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove34)]⟩,
     ⟨(blockIndex 2), (blockIndex 183), ByShape.mark2, ByShape.mark183, ByShape.template15, [
       (EN.Certificate.SharedKeys.v13055,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove34)]⟩,
     ⟨(blockIndex 2), (blockIndex 184), ByShape.mark2, ByShape.mark184, ByShape.template15, [
       (EN.Certificate.SharedKeys.v13062,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove34)]⟩,
     ⟨(blockIndex 2), (blockIndex 185), ByShape.mark2, ByShape.mark185, ByShape.template15, [
       (EN.Certificate.SharedKeys.v13075,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove34)]⟩,
     ⟨(blockIndex 2), (blockIndex 186), ByShape.mark2, ByShape.mark186, ByShape.template15, [
       (EN.Certificate.SharedKeys.v13089,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove34)]⟩,
     ⟨(blockIndex 2), (blockIndex 187), ByShape.mark2, ByShape.mark187, ByShape.template15, [
       (EN.Certificate.SharedKeys.v13094,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove34)]⟩,
     ⟨(blockIndex 2), (blockIndex 188), ByShape.mark2, ByShape.mark188, ByShape.template15, [
       (EN.Certificate.SharedKeys.v13082,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove34)]⟩,
     ⟨(blockIndex 2), (blockIndex 189), ByShape.mark2, ByShape.mark189, ByShape.template15, [
       (EN.Certificate.SharedKeys.v13098,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove34)]⟩,
     ⟨(blockIndex 2), (blockIndex 190), ByShape.mark2, ByShape.mark190, ByShape.template16, [
       (EN.Certificate.SharedKeys.v10359,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove38)]⟩,
     ⟨(blockIndex 2), (blockIndex 191), ByShape.mark2, ByShape.mark191, ByShape.template16, [
       (EN.Certificate.SharedKeys.v10366,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove38)]⟩,
     ⟨(blockIndex 2), (blockIndex 192), ByShape.mark2, ByShape.mark192, ByShape.template16, [
       (EN.Certificate.SharedKeys.v10354,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove38)]⟩,
     ⟨(blockIndex 2), (blockIndex 193), ByShape.mark2, ByShape.mark193, ByShape.template16, [
       (EN.Certificate.SharedKeys.v10288,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove38)]⟩,
     ⟨(blockIndex 2), (blockIndex 194), ByShape.mark2, ByShape.mark194, ByShape.template16, [
       (EN.Certificate.SharedKeys.v10359,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 2), (blockIndex 195), ByShape.mark2, ByShape.mark195, ByShape.template16, [
       (EN.Certificate.SharedKeys.v10319,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 2), (blockIndex 196), ByShape.mark2, ByShape.mark196, ByShape.template16, [
       (EN.Certificate.SharedKeys.v10319,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove38)]⟩,
     ⟨(blockIndex 2), (blockIndex 197), ByShape.mark2, ByShape.mark197, ByShape.template16, [
       (EN.Certificate.SharedKeys.v10366,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 2), (blockIndex 198), ByShape.mark2, ByShape.mark198, ByShape.template17, [
       (EN.Certificate.SharedKeys.v11082,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 2), (blockIndex 199), ByShape.mark2, ByShape.mark199, ByShape.template17, [
       (EN.Certificate.SharedKeys.v11089,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 2), (blockIndex 200), ByShape.mark2, ByShape.mark200, ByShape.template17, [
       (EN.Certificate.SharedKeys.v11076,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 2), (blockIndex 201), ByShape.mark2, ByShape.mark201, ByShape.template17, [
       (EN.Certificate.SharedKeys.v11082,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove41)]⟩,
     ⟨(blockIndex 2), (blockIndex 202), ByShape.mark2, ByShape.mark202, ByShape.template17, [
       (EN.Certificate.SharedKeys.v11095,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 2), (blockIndex 203), ByShape.mark2, ByShape.mark203, ByShape.template17, [
       (EN.Certificate.SharedKeys.v11108,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 2), (blockIndex 204), ByShape.mark2, ByShape.mark204, ByShape.template17, [
       (EN.Certificate.SharedKeys.v11102,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 2), (blockIndex 205), ByShape.mark2, ByShape.mark205, ByShape.template17, [
       (EN.Certificate.SharedKeys.v11095,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove41)]⟩,
     ⟨(blockIndex 2), (blockIndex 206), ByShape.mark2, ByShape.mark206, ByShape.template17, [
       (EN.Certificate.SharedKeys.v11108,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove41)]⟩,
     ⟨(blockIndex 2), (blockIndex 207), ByShape.mark2, ByShape.mark207, ByShape.template18, [
       (EN.Certificate.SharedKeys.v13465,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 2), (blockIndex 208), ByShape.mark2, ByShape.mark208, ByShape.template18, [
       (EN.Certificate.SharedKeys.v13526,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 2), (blockIndex 209), ByShape.mark2, ByShape.mark209, ByShape.template18, [
       (EN.Certificate.SharedKeys.v13519,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 2), (blockIndex 210), ByShape.mark2, ByShape.mark210, ByShape.template18, [
       (EN.Certificate.SharedKeys.v13484,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove43)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives0640
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives0672


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 2), (blockIndex 211), ByShape.mark2, ByShape.mark211, ByShape.template18, [
      (EN.Certificate.SharedKeys.v13552,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 2), (blockIndex 212), ByShape.mark2, ByShape.mark212, ByShape.template18, [
       (EN.Certificate.SharedKeys.v13545,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 2), (blockIndex 213), ByShape.mark2, ByShape.mark213, ByShape.template18, [
       (EN.Certificate.SharedKeys.v13538,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 2), (blockIndex 214), ByShape.mark2, ByShape.mark214, ByShape.template18, [
       (EN.Certificate.SharedKeys.v13533,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 2), (blockIndex 215), ByShape.mark2, ByShape.mark215, ByShape.template18, [
       (EN.Certificate.SharedKeys.v13559,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 2), (blockIndex 216), ByShape.mark2, ByShape.mark216, ByShape.template19, [
       (EN.Certificate.SharedKeys.v13839,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 2), (blockIndex 217), ByShape.mark2, ByShape.mark217, ByShape.template19, [
       (EN.Certificate.SharedKeys.v13901,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 2), (blockIndex 218), ByShape.mark2, ByShape.mark218, ByShape.template19, [
       (EN.Certificate.SharedKeys.v13895,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 2), (blockIndex 219), ByShape.mark2, ByShape.mark219, ByShape.template19, [
       (EN.Certificate.SharedKeys.v13839,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove45)]⟩,
     ⟨(blockIndex 2), (blockIndex 220), ByShape.mark2, ByShape.mark220, ByShape.template19, [
       (EN.Certificate.SharedKeys.v13907,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 2), (blockIndex 221), ByShape.mark2, ByShape.mark221, ByShape.template19, [
       (EN.Certificate.SharedKeys.v13926,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 2), (blockIndex 222), ByShape.mark2, ByShape.mark222, ByShape.template19, [
       (EN.Certificate.SharedKeys.v13920,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 2), (blockIndex 223), ByShape.mark2, ByShape.mark223, ByShape.template19, [
       (EN.Certificate.SharedKeys.v13914,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 2), (blockIndex 224), ByShape.mark2, ByShape.mark224, ByShape.template19, [
       (EN.Certificate.SharedKeys.v13907,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove45)]⟩,
     ⟨(blockIndex 2), (blockIndex 225), ByShape.mark2, ByShape.mark225, ByShape.template19, [
       (EN.Certificate.SharedKeys.v13926,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove45)]⟩,
     ⟨(blockIndex 2), (blockIndex 226), ByShape.mark2, ByShape.mark226, ByShape.template32, [
       (EN.Certificate.SharedKeys.v10387,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 2), (blockIndex 227), ByShape.mark2, ByShape.mark227, ByShape.template32, [
       (EN.Certificate.SharedKeys.v10293,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 2), (blockIndex 228), ByShape.mark2, ByShape.mark228, ByShape.template32, [
       (EN.Certificate.SharedKeys.v10373,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 2), (blockIndex 229), ByShape.mark2, ByShape.mark229, ByShape.template32, [
       (EN.Certificate.SharedKeys.v10392,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 2), (blockIndex 230), ByShape.mark2, ByShape.mark230, ByShape.template32, [
       (EN.Certificate.SharedKeys.v10359,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 2), (blockIndex 231), ByShape.mark2, ByShape.mark231, ByShape.template32, [
       (EN.Certificate.SharedKeys.v10326,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 2), (blockIndex 232), ByShape.mark2, ByShape.mark232, ByShape.template32, [
       (EN.Certificate.SharedKeys.v10340,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 2), (blockIndex 233), ByShape.mark2, ByShape.mark233, ByShape.template32, [
       (EN.Certificate.SharedKeys.v10380,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 2), (blockIndex 234), ByShape.mark2, ByShape.mark234, ByShape.template33, [
       (EN.Certificate.SharedKeys.v13505,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove48)]⟩,
     ⟨(blockIndex 2), (blockIndex 235), ByShape.mark2, ByShape.mark235, ByShape.template33, [
       (EN.Certificate.SharedKeys.v13498,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove49)]⟩,
     ⟨(blockIndex 2), (blockIndex 236), ByShape.mark2, ByShape.mark236, ByShape.template33, [
       (EN.Certificate.SharedKeys.v13599,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove49)]⟩,
     ⟨(blockIndex 2), (blockIndex 237), ByShape.mark2, ByShape.mark237, ByShape.template33, [
       (EN.Certificate.SharedKeys.v13606,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove48)]⟩,
     ⟨(blockIndex 2), (blockIndex 238), ByShape.mark2, ByShape.mark238, ByShape.template33, [
       (EN.Certificate.SharedKeys.v13585,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove48)]⟩,
     ⟨(blockIndex 2), (blockIndex 239), ByShape.mark2, ByShape.mark239, ByShape.template33, [
       (EN.Certificate.SharedKeys.v13552,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove48)]⟩,
     ⟨(blockIndex 2), (blockIndex 240), ByShape.mark2, ByShape.mark240, ByShape.template33, [
       (EN.Certificate.SharedKeys.v13578,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove49)]⟩,
     ⟨(blockIndex 2), (blockIndex 241), ByShape.mark2, ByShape.mark241, ByShape.template33, [
       (EN.Certificate.SharedKeys.v13545,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove49)]⟩,
     ⟨(blockIndex 2), (blockIndex 242), ByShape.mark2, ByShape.mark242, ByShape.template33, [
       (EN.Certificate.SharedKeys.v13611,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove49)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives0672
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives0704


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 2), (blockIndex 243), ByShape.mark2, ByShape.mark243, ByShape.template34, [
      (EN.Certificate.SharedKeys.v11156,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove50)]⟩,
     ⟨(blockIndex 2), (blockIndex 244), ByShape.mark2, ByShape.mark244, ByShape.template34, [
       (EN.Certificate.SharedKeys.v11216,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove50)]⟩,
     ⟨(blockIndex 2), (blockIndex 245), ByShape.mark2, ByShape.mark245, ByShape.template34, [
       (EN.Certificate.SharedKeys.v11243,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove50)]⟩,
     ⟨(blockIndex 2), (blockIndex 246), ByShape.mark2, ByShape.mark246, ByShape.template34, [
       (EN.Certificate.SharedKeys.v11189,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove50)]⟩,
     ⟨(blockIndex 2), (blockIndex 247), ByShape.mark2, ByShape.mark247, ByShape.template34, [
       (EN.Certificate.SharedKeys.v11108,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove50)]⟩,
     ⟨(blockIndex 2), (blockIndex 248), ByShape.mark2, ByShape.mark248, ByShape.template34, [
       (EN.Certificate.SharedKeys.v11163,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove51)]⟩,
     ⟨(blockIndex 2), (blockIndex 249), ByShape.mark2, ByShape.mark249, ByShape.template34, [
       (EN.Certificate.SharedKeys.v11236,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove50)]⟩,
     ⟨(blockIndex 2), (blockIndex 250), ByShape.mark2, ByShape.mark250, ByShape.template34, [
       (EN.Certificate.SharedKeys.v11223,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove51)]⟩,
     ⟨(blockIndex 2), (blockIndex 251), ByShape.mark2, ByShape.mark251, ByShape.template34, [
       (EN.Certificate.SharedKeys.v11250,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove50)]⟩,
     ⟨(blockIndex 2), (blockIndex 252), ByShape.mark2, ByShape.mark252, ByShape.template35, [
       (EN.Certificate.SharedKeys.v13881,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove52)]⟩,
     ⟨(blockIndex 2), (blockIndex 253), ByShape.mark2, ByShape.mark253, ByShape.template35, [
       (EN.Certificate.SharedKeys.v13992,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove52)]⟩,
     ⟨(blockIndex 2), (blockIndex 254), ByShape.mark2, ByShape.mark254, ByShape.template35, [
       (EN.Certificate.SharedKeys.v14038,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove52)]⟩,
     ⟨(blockIndex 2), (blockIndex 255), ByShape.mark2, ByShape.mark255, ByShape.template35, [
       (EN.Certificate.SharedKeys.v14031,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove52)]⟩,
     ⟨(blockIndex 2), (blockIndex 256), ByShape.mark2, ByShape.mark256, ByShape.template35, [
       (EN.Certificate.SharedKeys.v13958,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove52)]⟩,
     ⟨(blockIndex 2), (blockIndex 257), ByShape.mark2, ByShape.mark257, ByShape.template35, [
       (EN.Certificate.SharedKeys.v13926,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove52)]⟩,
     ⟨(blockIndex 2), (blockIndex 258), ByShape.mark2, ByShape.mark258, ByShape.template35, [
       (EN.Certificate.SharedKeys.v13888,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove53)]⟩,
     ⟨(blockIndex 2), (blockIndex 259), ByShape.mark2, ByShape.mark259, ByShape.template35, [
       (EN.Certificate.SharedKeys.v14018,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove52)]⟩,
     ⟨(blockIndex 2), (blockIndex 260), ByShape.mark2, ByShape.mark260, ByShape.template35, [
       (EN.Certificate.SharedKeys.v13999,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove53)]⟩,
     ⟨(blockIndex 2), (blockIndex 261), ByShape.mark2, ByShape.mark261, ByShape.template35, [
       (EN.Certificate.SharedKeys.v14045,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove52)]⟩,
     ⟨(blockIndex 2), (blockIndex 262), ByShape.mark2, ByShape.mark262, ByShape.template20, [
       (EN.Certificate.SharedKeys.v14654,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove55)]⟩,
     ⟨(blockIndex 2), (blockIndex 263), ByShape.mark2, ByShape.mark263, ByShape.template20, [
       (EN.Certificate.SharedKeys.v14659,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove55)]⟩,
     ⟨(blockIndex 2), (blockIndex 264), ByShape.mark2, ByShape.mark264, ByShape.template20, [
       (EN.Certificate.SharedKeys.v14649,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove61)]⟩,
     ⟨(blockIndex 2), (blockIndex 265), ByShape.mark2, ByShape.mark265, ByShape.template20, [
       (EN.Certificate.SharedKeys.v14670,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove61)]⟩,
     ⟨(blockIndex 2), (blockIndex 266), ByShape.mark2, ByShape.mark266, ByShape.template20, [
       (EN.Certificate.SharedKeys.v14654,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove61)]⟩,
     ⟨(blockIndex 2), (blockIndex 267), ByShape.mark2, ByShape.mark267, ByShape.template20, [
       (EN.Certificate.SharedKeys.v14666,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove61)]⟩,
     ⟨(blockIndex 2), (blockIndex 268), ByShape.mark2, ByShape.mark268, ByShape.template20, [
       (EN.Certificate.SharedKeys.v14666,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove57)]⟩,
     ⟨(blockIndex 2), (blockIndex 269), ByShape.mark2, ByShape.mark269, ByShape.template20, [
       (EN.Certificate.SharedKeys.v14675,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove61)]⟩,
     ⟨(blockIndex 2), (blockIndex 270), ByShape.mark2, ByShape.mark270, ByShape.template20, [
       (EN.Certificate.SharedKeys.v14659,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove61)]⟩,
     ⟨(blockIndex 2), (blockIndex 271), ByShape.mark2, ByShape.mark271, ByShape.template21, [
       (EN.Certificate.SharedKeys.v14727,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 2), (blockIndex 272), ByShape.mark2, ByShape.mark272, ByShape.template21, [
       (EN.Certificate.SharedKeys.v14787,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 2), (blockIndex 273), ByShape.mark2, ByShape.mark273, ByShape.template21, [
       (EN.Certificate.SharedKeys.v14780,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 2), (blockIndex 274), ByShape.mark2, ByShape.mark274, ByShape.template21, [
       (EN.Certificate.SharedKeys.v14695,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove66)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives0704
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives0736


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 2), (blockIndex 275), ByShape.mark2, ByShape.mark275, ByShape.template21, [
      (EN.Certificate.SharedKeys.v14805,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 2), (blockIndex 276), ByShape.mark2, ByShape.mark276, ByShape.template21, [
       (EN.Certificate.SharedKeys.v14819,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 2), (blockIndex 277), ByShape.mark2, ByShape.mark277, ByShape.template21, [
       (EN.Certificate.SharedKeys.v14812,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 2), (blockIndex 278), ByShape.mark2, ByShape.mark278, ByShape.template21, [
       (EN.Certificate.SharedKeys.v14752,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove67)]⟩,
     ⟨(blockIndex 2), (blockIndex 279), ByShape.mark2, ByShape.mark279, ByShape.template21, [
       (EN.Certificate.SharedKeys.v14801,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 2), (blockIndex 280), ByShape.mark2, ByShape.mark280, ByShape.template21, [
       (EN.Certificate.SharedKeys.v14794,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 2), (blockIndex 281), ByShape.mark2, ByShape.mark281, ByShape.template36, [
       (EN.Certificate.SharedKeys.v14773,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove69)]⟩,
     ⟨(blockIndex 2), (blockIndex 282), ByShape.mark2, ByShape.mark282, ByShape.template36, [
       (EN.Certificate.SharedKeys.v14862,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove68)]⟩,
     ⟨(blockIndex 2), (blockIndex 283), ByShape.mark2, ByShape.mark283, ByShape.template36, [
       (EN.Certificate.SharedKeys.v14869,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove68)]⟩,
     ⟨(blockIndex 2), (blockIndex 284), ByShape.mark2, ByShape.mark284, ByShape.template36, [
       (EN.Certificate.SharedKeys.v14851,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove69)]⟩,
     ⟨(blockIndex 2), (blockIndex 285), ByShape.mark2, ByShape.mark285, ByShape.template36, [
       (EN.Certificate.SharedKeys.v14819,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove69)]⟩,
     ⟨(blockIndex 2), (blockIndex 286), ByShape.mark2, ByShape.mark286, ByShape.template36, [
       (EN.Certificate.SharedKeys.v14713,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove68)]⟩,
     ⟨(blockIndex 2), (blockIndex 287), ByShape.mark2, ByShape.mark287, ByShape.template36, [
       (EN.Certificate.SharedKeys.v14876,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove69)]⟩,
     ⟨(blockIndex 2), (blockIndex 288), ByShape.mark2, ByShape.mark288, ByShape.template36, [
       (EN.Certificate.SharedKeys.v14812,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove68)]⟩,
     ⟨(blockIndex 2), (blockIndex 289), ByShape.mark2, ByShape.mark289, ByShape.template36, [
       (EN.Certificate.SharedKeys.v14766,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove68)]⟩,
     ⟨(blockIndex 2), (blockIndex 290), ByShape.mark2, ByShape.mark290, ByShape.template36, [
       (EN.Certificate.SharedKeys.v14844,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove68)]⟩,
     ⟨(blockIndex 2), (blockIndex 291), ByShape.mark2, ByShape.mark291, ByShape.template22, [
       (EN.Certificate.SharedKeys.v15057,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 2), (blockIndex 292), ByShape.mark2, ByShape.mark292, ByShape.template22, [
       (EN.Certificate.SharedKeys.v15076,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 2), (blockIndex 293), ByShape.mark2, ByShape.mark293, ByShape.template22, [
       (EN.Certificate.SharedKeys.v15102,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 2), (blockIndex 294), ByShape.mark2, ByShape.mark294, ByShape.template22, [
       (EN.Certificate.SharedKeys.v14927,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 2), (blockIndex 295), ByShape.mark2, ByShape.mark295, ByShape.template22, [
       (EN.Certificate.SharedKeys.v15088,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 2), (blockIndex 296), ByShape.mark2, ByShape.mark296, ByShape.template22, [
       (EN.Certificate.SharedKeys.v15109,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 2), (blockIndex 297), ByShape.mark2, ByShape.mark297, ByShape.template22, [
       (EN.Certificate.SharedKeys.v14941,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 2), (blockIndex 298), ByShape.mark2, ByShape.mark298, ByShape.template22, [
       (EN.Certificate.SharedKeys.v15114,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 2), (blockIndex 299), ByShape.mark2, ByShape.mark299, ByShape.template22, [
       (EN.Certificate.SharedKeys.v14988,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 2), (blockIndex 300), ByShape.mark2, ByShape.mark300, ByShape.template22, [
       (EN.Certificate.SharedKeys.v15002,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 2), (blockIndex 301), ByShape.mark2, ByShape.mark301, ByShape.template22, [
       (EN.Certificate.SharedKeys.v15033,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 5), (blockIndex 5), ByShape.mark5, ByShape.mark5, ByShape.template0, [
       (EN.Certificate.SharedKeys.v02772,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 5), (blockIndex 6), ByShape.mark5, ByShape.mark6, ByShape.template1, [
       (EN.Certificate.SharedKeys.v02614,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 5), (blockIndex 7), ByShape.mark5, ByShape.mark7, ByShape.template2, [
       (EN.Certificate.SharedKeys.v05532,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 5), (blockIndex 8), ByShape.mark5, ByShape.mark8, ByShape.template1, [
       (EN.Certificate.SharedKeys.v02711,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 5), (blockIndex 9), ByShape.mark5, ByShape.mark9, ByShape.template2, [
       (EN.Certificate.SharedKeys.v05574,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives0736
end
end
end

/- ENReplay.Batches.ProofsBlock344.B0003 -/
section
section
section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives0768


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 5), (blockIndex 10), ByShape.mark5, ByShape.mark10, ByShape.template1, [
      (EN.Certificate.SharedKeys.v02766,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 5), (blockIndex 11), ByShape.mark5, ByShape.mark11, ByShape.template2, [
       (EN.Certificate.SharedKeys.v05609,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 5), (blockIndex 12), ByShape.mark5, ByShape.mark12, ByShape.template2, [
       (EN.Certificate.SharedKeys.v05637,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 5), (blockIndex 13), ByShape.mark5, ByShape.mark13, ByShape.template1, [
       (EN.Certificate.SharedKeys.v02706,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 5), (blockIndex 14), ByShape.mark5, ByShape.mark14, ByShape.template2, [
       (EN.Certificate.SharedKeys.v05658,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 5), (blockIndex 15), ByShape.mark5, ByShape.mark15, ByShape.template1, [
       (EN.Certificate.SharedKeys.v02761,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 5), (blockIndex 16), ByShape.mark5, ByShape.mark16, ByShape.template2, [
       (EN.Certificate.SharedKeys.v05672,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 5), (blockIndex 17), ByShape.mark5, ByShape.mark17, ByShape.template1, [
       (EN.Certificate.SharedKeys.v02779,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 5), (blockIndex 18), ByShape.mark5, ByShape.mark18, ByShape.template2, [
       (EN.Certificate.SharedKeys.v05679,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 5), (blockIndex 32), ByShape.mark5, ByShape.mark32, ByShape.template3, [
       (EN.Certificate.SharedKeys.v07644,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 5), (blockIndex 33), ByShape.mark5, ByShape.mark33, ByShape.template3, [
       (EN.Certificate.SharedKeys.v07672,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 5), (blockIndex 34), ByShape.mark5, ByShape.mark34, ByShape.template3, [
       (EN.Certificate.SharedKeys.v07700,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 5), (blockIndex 35), ByShape.mark5, ByShape.mark35, ByShape.template3, [
       (EN.Certificate.SharedKeys.v07700,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 5), (blockIndex 39), ByShape.mark5, ByShape.mark39, ByShape.template3, [
       (EN.Certificate.SharedKeys.v07707,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 5), (blockIndex 40), ByShape.mark5, ByShape.mark40, ByShape.template4, [
       (EN.Certificate.SharedKeys.v02610,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 5), (blockIndex 41), ByShape.mark5, ByShape.mark41, ByShape.template5, [
       (EN.Certificate.SharedKeys.v06270,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 5), (blockIndex 42), ByShape.mark5, ByShape.mark42, ByShape.template4, [
       (EN.Certificate.SharedKeys.v02702,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 5), (blockIndex 43), ByShape.mark5, ByShape.mark43, ByShape.template5, [
       (EN.Certificate.SharedKeys.v06284,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 5), (blockIndex 44), ByShape.mark5, ByShape.mark44, ByShape.template4, [
       (EN.Certificate.SharedKeys.v02757,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 5), (blockIndex 45), ByShape.mark5, ByShape.mark45, ByShape.template5, [
       (EN.Certificate.SharedKeys.v06277,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 5), (blockIndex 46), ByShape.mark5, ByShape.mark46, ByShape.template4, [
       (EN.Certificate.SharedKeys.v02699,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 5), (blockIndex 47), ByShape.mark5, ByShape.mark47, ByShape.template5, [
       (EN.Certificate.SharedKeys.v06214,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 5), (blockIndex 48), ByShape.mark5, ByShape.mark48, ByShape.template4, [
       (EN.Certificate.SharedKeys.v02754,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 5), (blockIndex 49), ByShape.mark5, ByShape.mark49, ByShape.template5, [
       (EN.Certificate.SharedKeys.v06291,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 5), (blockIndex 50), ByShape.mark5, ByShape.mark50, ByShape.template4, [
       (EN.Certificate.SharedKeys.v02775,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 5), (blockIndex 51), ByShape.mark5, ByShape.mark51, ByShape.template5, [
       (EN.Certificate.SharedKeys.v06256,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 5), (blockIndex 52), ByShape.mark5, ByShape.mark52, ByShape.template5, [
       (EN.Certificate.SharedKeys.v06263,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 5), (blockIndex 53), ByShape.mark5, ByShape.mark53, ByShape.template6, [
       (EN.Certificate.SharedKeys.v07736,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 5), (blockIndex 54), ByShape.mark5, ByShape.mark54, ByShape.template6, [
       (EN.Certificate.SharedKeys.v07801,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 5), (blockIndex 55), ByShape.mark5, ByShape.mark55, ByShape.template6, [
       (EN.Certificate.SharedKeys.v07768,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 5), (blockIndex 56), ByShape.mark5, ByShape.mark56, ByShape.template6, [
       (EN.Certificate.SharedKeys.v07808,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove10)]⟩,
     ⟨(blockIndex 5), (blockIndex 57), ByShape.mark5, ByShape.mark57, ByShape.template6, [
       (EN.Certificate.SharedKeys.v07828,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove9)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives0768
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives0800


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 5), (blockIndex 58), ByShape.mark5, ByShape.mark58, ByShape.template6, [
      (EN.Certificate.SharedKeys.v07854,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 5), (blockIndex 59), ByShape.mark5, ByShape.mark59, ByShape.template6, [
       (EN.Certificate.SharedKeys.v07841,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 5), (blockIndex 60), ByShape.mark5, ByShape.mark60, ByShape.template6, [
       (EN.Certificate.SharedKeys.v07848,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 5), (blockIndex 61), ByShape.mark5, ByShape.mark61, ByShape.template7, [
       (EN.Certificate.SharedKeys.v09652,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove11)]⟩,
     ⟨(blockIndex 5), (blockIndex 62), ByShape.mark5, ByShape.mark62, ByShape.template7, [
       (EN.Certificate.SharedKeys.v09720,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove11)]⟩,
     ⟨(blockIndex 5), (blockIndex 63), ByShape.mark5, ByShape.mark63, ByShape.template7, [
       (EN.Certificate.SharedKeys.v09725,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove12)]⟩,
     ⟨(blockIndex 5), (blockIndex 64), ByShape.mark5, ByShape.mark64, ByShape.template7, [
       (EN.Certificate.SharedKeys.v09638,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove12)]⟩,
     ⟨(blockIndex 5), (blockIndex 65), ByShape.mark5, ByShape.mark65, ByShape.template7, [
       (EN.Certificate.SharedKeys.v09678,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove12)]⟩,
     ⟨(blockIndex 5), (blockIndex 66), ByShape.mark5, ByShape.mark66, ByShape.template7, [
       (EN.Certificate.SharedKeys.v09692,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove11)]⟩,
     ⟨(blockIndex 5), (blockIndex 67), ByShape.mark5, ByShape.mark67, ByShape.template7, [
       (EN.Certificate.SharedKeys.v09706,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove12)]⟩,
     ⟨(blockIndex 5), (blockIndex 68), ByShape.mark5, ByShape.mark68, ByShape.template7, [
       (EN.Certificate.SharedKeys.v09713,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove12)]⟩,
     ⟨(blockIndex 5), (blockIndex 69), ByShape.mark5, ByShape.mark69, ByShape.template8, [
       (EN.Certificate.SharedKeys.v10467,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 5), (blockIndex 70), ByShape.mark5, ByShape.mark70, ByShape.template8, [
       (EN.Certificate.SharedKeys.v10572,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 5), (blockIndex 71), ByShape.mark5, ByShape.mark71, ByShape.template8, [
       (EN.Certificate.SharedKeys.v10614,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 5), (blockIndex 72), ByShape.mark5, ByShape.mark72, ByShape.template8, [
       (EN.Certificate.SharedKeys.v10523,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 5), (blockIndex 73), ByShape.mark5, ByShape.mark73, ByShape.template8, [
       (EN.Certificate.SharedKeys.v10649,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 5), (blockIndex 74), ByShape.mark5, ByShape.mark74, ByShape.template8, [
       (EN.Certificate.SharedKeys.v10698,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 5), (blockIndex 75), ByShape.mark5, ByShape.mark75, ByShape.template8, [
       (EN.Certificate.SharedKeys.v10677,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 5), (blockIndex 76), ByShape.mark5, ByShape.mark76, ByShape.template8, [
       (EN.Certificate.SharedKeys.v10719,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 5), (blockIndex 77), ByShape.mark5, ByShape.mark77, ByShape.template8, [
       (EN.Certificate.SharedKeys.v10712,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 5), (blockIndex 116), ByShape.mark5, ByShape.mark116, ByShape.template9, [
       (EN.Certificate.SharedKeys.v12535,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 5), (blockIndex 117), ByShape.mark5, ByShape.mark117, ByShape.template9, [
       (EN.Certificate.SharedKeys.v12521,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove23)]⟩,
     ⟨(blockIndex 5), (blockIndex 118), ByShape.mark5, ByShape.mark118, ByShape.template9, [
       (EN.Certificate.SharedKeys.v12538,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 5), (blockIndex 121), ByShape.mark5, ByShape.mark121, ByShape.template9, [
       (EN.Certificate.SharedKeys.v12516,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 5), (blockIndex 122), ByShape.mark5, ByShape.mark122, ByShape.template9, [
       (EN.Certificate.SharedKeys.v12528,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 5), (blockIndex 124), ByShape.mark5, ByShape.mark124, ByShape.template10, [
       (EN.Certificate.SharedKeys.v12861,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 5), (blockIndex 125), ByShape.mark5, ByShape.mark125, ByShape.template10, [
       (EN.Certificate.SharedKeys.v12908,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 5), (blockIndex 126), ByShape.mark5, ByShape.mark126, ByShape.template10, [
       (EN.Certificate.SharedKeys.v12947,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 5), (blockIndex 127), ByShape.mark5, ByShape.mark127, ByShape.template10, [
       (EN.Certificate.SharedKeys.v12915,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove25)]⟩,
     ⟨(blockIndex 5), (blockIndex 128), ByShape.mark5, ByShape.mark128, ByShape.template10, [
       (EN.Certificate.SharedKeys.v12972,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 5), (blockIndex 129), ByShape.mark5, ByShape.mark129, ByShape.template10, [
       (EN.Certificate.SharedKeys.v12991,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 5), (blockIndex 130), ByShape.mark5, ByShape.mark130, ByShape.template10, [
       (EN.Certificate.SharedKeys.v13004,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove24)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives0800
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives0832


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 5), (blockIndex 131), ByShape.mark5, ByShape.mark131, ByShape.template10, [
      (EN.Certificate.SharedKeys.v13011,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 5), (blockIndex 132), ByShape.mark5, ByShape.mark132, ByShape.template10, [
       (EN.Certificate.SharedKeys.v13017,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 5), (blockIndex 142), ByShape.mark5, ByShape.mark142, ByShape.template11, [
       (EN.Certificate.SharedKeys.v13656,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 5), (blockIndex 143), ByShape.mark5, ByShape.mark143, ByShape.template11, [
       (EN.Certificate.SharedKeys.v13762,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 5), (blockIndex 144), ByShape.mark5, ByShape.mark144, ByShape.template11, [
       (EN.Certificate.SharedKeys.v13795,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 5), (blockIndex 145), ByShape.mark5, ByShape.mark145, ByShape.template11, [
       (EN.Certificate.SharedKeys.v13715,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 5), (blockIndex 149), ByShape.mark5, ByShape.mark149, ByShape.template11, [
       (EN.Certificate.SharedKeys.v13821,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 5), (blockIndex 150), ByShape.mark5, ByShape.mark150, ByShape.template11, [
       (EN.Certificate.SharedKeys.v13814,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 5), (blockIndex 152), ByShape.mark5, ByShape.mark152, ByShape.template12, [
       (EN.Certificate.SharedKeys.v02608,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 5), (blockIndex 153), ByShape.mark5, ByShape.mark153, ByShape.template13, [
       (EN.Certificate.SharedKeys.v08308,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 5), (blockIndex 154), ByShape.mark5, ByShape.mark154, ByShape.template12, [
       (EN.Certificate.SharedKeys.v02697,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 5), (blockIndex 155), ByShape.mark5, ByShape.mark155, ByShape.template13, [
       (EN.Certificate.SharedKeys.v08325,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 5), (blockIndex 156), ByShape.mark5, ByShape.mark156, ByShape.template12, [
       (EN.Certificate.SharedKeys.v02752,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 5), (blockIndex 157), ByShape.mark5, ByShape.mark157, ByShape.template13, [
       (EN.Certificate.SharedKeys.v08267,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 5), (blockIndex 162), ByShape.mark5, ByShape.mark162, ByShape.template12, [
       (EN.Certificate.SharedKeys.v02773,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 5), (blockIndex 163), ByShape.mark5, ByShape.mark163, ByShape.template13, [
       (EN.Certificate.SharedKeys.v08332,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 5), (blockIndex 164), ByShape.mark5, ByShape.mark164, ByShape.template13, [
       (EN.Certificate.SharedKeys.v08291,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 5), (blockIndex 165), ByShape.mark5, ByShape.mark165, ByShape.template14, [
       (EN.Certificate.SharedKeys.v09897,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 5), (blockIndex 166), ByShape.mark5, ByShape.mark166, ByShape.template14, [
       (EN.Certificate.SharedKeys.v09939,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 5), (blockIndex 167), ByShape.mark5, ByShape.mark167, ByShape.template14, [
       (EN.Certificate.SharedKeys.v09848,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 5), (blockIndex 168), ByShape.mark5, ByShape.mark168, ByShape.template14, [
       (EN.Certificate.SharedKeys.v09974,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 5), (blockIndex 169), ByShape.mark5, ByShape.mark169, ByShape.template14, [
       (EN.Certificate.SharedKeys.v10037,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 5), (blockIndex 170), ByShape.mark5, ByShape.mark170, ByShape.template14, [
       (EN.Certificate.SharedKeys.v10002,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 5), (blockIndex 171), ByShape.mark5, ByShape.mark171, ByShape.template14, [
       (EN.Certificate.SharedKeys.v10044,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 5), (blockIndex 172), ByShape.mark5, ByShape.mark172, ByShape.template14, [
       (EN.Certificate.SharedKeys.v10023,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 5), (blockIndex 181), ByShape.mark5, ByShape.mark181, ByShape.template15, [
       (EN.Certificate.SharedKeys.v13047,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove34)]⟩,
     ⟨(blockIndex 5), (blockIndex 182), ByShape.mark5, ByShape.mark182, ByShape.template15, [
       (EN.Certificate.SharedKeys.v13115,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove34)]⟩,
     ⟨(blockIndex 5), (blockIndex 183), ByShape.mark5, ByShape.mark183, ByShape.template15, [
       (EN.Certificate.SharedKeys.v13082,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove34)]⟩,
     ⟨(blockIndex 5), (blockIndex 184), ByShape.mark5, ByShape.mark184, ByShape.template15, [
       (EN.Certificate.SharedKeys.v13082,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove35)]⟩,
     ⟨(blockIndex 5), (blockIndex 188), ByShape.mark5, ByShape.mark188, ByShape.template15, [
       (EN.Certificate.SharedKeys.v13127,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove34)]⟩,
     ⟨(blockIndex 5), (blockIndex 189), ByShape.mark5, ByShape.mark189, ByShape.template15, [
       (EN.Certificate.SharedKeys.v13131,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove34)]⟩,
     ⟨(blockIndex 5), (blockIndex 190), ByShape.mark5, ByShape.mark190, ByShape.template16, [
       (EN.Certificate.SharedKeys.v10340,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove39)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives0832
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives0864


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 5), (blockIndex 191), ByShape.mark5, ByShape.mark191, ByShape.template16, [
      (EN.Certificate.SharedKeys.v10347,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 5), (blockIndex 192), ByShape.mark5, ByShape.mark192, ByShape.template16, [
       (EN.Certificate.SharedKeys.v10319,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 5), (blockIndex 193), ByShape.mark5, ByShape.mark193, ByShape.template16, [
       (EN.Certificate.SharedKeys.v10281,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 5), (blockIndex 194), ByShape.mark5, ByShape.mark194, ByShape.template16, [
       (EN.Certificate.SharedKeys.v10326,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 5), (blockIndex 195), ByShape.mark5, ByShape.mark195, ByShape.template16, [
       (EN.Certificate.SharedKeys.v10307,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 5), (blockIndex 196), ByShape.mark5, ByShape.mark196, ByShape.template16, [
       (EN.Certificate.SharedKeys.v10314,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove38)]⟩,
     ⟨(blockIndex 5), (blockIndex 197), ByShape.mark5, ByShape.mark197, ByShape.template16, [
       (EN.Certificate.SharedKeys.v10333,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 5), (blockIndex 198), ByShape.mark5, ByShape.mark198, ByShape.template17, [
       (EN.Certificate.SharedKeys.v11149,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 5), (blockIndex 199), ByShape.mark5, ByShape.mark199, ByShape.template17, [
       (EN.Certificate.SharedKeys.v11183,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 5), (blockIndex 200), ByShape.mark5, ByShape.mark200, ByShape.template17, [
       (EN.Certificate.SharedKeys.v11102,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 5), (blockIndex 201), ByShape.mark5, ByShape.mark201, ByShape.template17, [
       (EN.Certificate.SharedKeys.v11149,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove41)]⟩,
     ⟨(blockIndex 5), (blockIndex 202), ByShape.mark5, ByShape.mark202, ByShape.template17, [
       (EN.Certificate.SharedKeys.v11209,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 5), (blockIndex 203), ByShape.mark5, ByShape.mark203, ByShape.template17, [
       (EN.Certificate.SharedKeys.v11236,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 5), (blockIndex 204), ByShape.mark5, ByShape.mark204, ByShape.template17, [
       (EN.Certificate.SharedKeys.v11230,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 5), (blockIndex 205), ByShape.mark5, ByShape.mark205, ByShape.template17, [
       (EN.Certificate.SharedKeys.v11209,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove41)]⟩,
     ⟨(blockIndex 5), (blockIndex 206), ByShape.mark5, ByShape.mark206, ByShape.template17, [
       (EN.Certificate.SharedKeys.v11236,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove41)]⟩,
     ⟨(blockIndex 5), (blockIndex 207), ByShape.mark5, ByShape.mark207, ByShape.template18, [
       (EN.Certificate.SharedKeys.v13491,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 5), (blockIndex 208), ByShape.mark5, ByShape.mark208, ByShape.template18, [
       (EN.Certificate.SharedKeys.v13573,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 5), (blockIndex 209), ByShape.mark5, ByShape.mark209, ByShape.template18, [
       (EN.Certificate.SharedKeys.v13538,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 5), (blockIndex 210), ByShape.mark5, ByShape.mark210, ByShape.template18, [
       (EN.Certificate.SharedKeys.v13472,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove43)]⟩,
     ⟨(blockIndex 5), (blockIndex 211), ByShape.mark5, ByShape.mark211, ByShape.template18, [
       (EN.Certificate.SharedKeys.v13578,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove43)]⟩,
     ⟨(blockIndex 5), (blockIndex 212), ByShape.mark5, ByShape.mark212, ByShape.template18, [
       (EN.Certificate.SharedKeys.v13585,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove43)]⟩,
     ⟨(blockIndex 5), (blockIndex 213), ByShape.mark5, ByShape.mark213, ByShape.template18, [
       (EN.Certificate.SharedKeys.v13566,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove43)]⟩,
     ⟨(blockIndex 5), (blockIndex 214), ByShape.mark5, ByShape.mark214, ByShape.template18, [
       (EN.Certificate.SharedKeys.v13526,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove43)]⟩,
     ⟨(blockIndex 5), (blockIndex 215), ByShape.mark5, ByShape.mark215, ByShape.template18, [
       (EN.Certificate.SharedKeys.v13592,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove43)]⟩,
     ⟨(blockIndex 5), (blockIndex 216), ByShape.mark5, ByShape.mark216, ByShape.template19, [
       (EN.Certificate.SharedKeys.v13867,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 5), (blockIndex 217), ByShape.mark5, ByShape.mark217, ByShape.template19, [
       (EN.Certificate.SharedKeys.v13946,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 5), (blockIndex 218), ByShape.mark5, ByShape.mark218, ByShape.template19, [
       (EN.Certificate.SharedKeys.v13914,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 5), (blockIndex 219), ByShape.mark5, ByShape.mark219, ByShape.template19, [
       (EN.Certificate.SharedKeys.v13867,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove45)]⟩,
     ⟨(blockIndex 5), (blockIndex 220), ByShape.mark5, ByShape.mark220, ByShape.template19, [
       (EN.Certificate.SharedKeys.v13978,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 5), (blockIndex 221), ByShape.mark5, ByShape.mark221, ByShape.template19, [
       (EN.Certificate.SharedKeys.v14018,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 5), (blockIndex 222), ByShape.mark5, ByShape.mark222, ByShape.template19, [
       (EN.Certificate.SharedKeys.v14012,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove44)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives0864
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives0896


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 5), (blockIndex 223), ByShape.mark5, ByShape.mark223, ByShape.template19, [
      (EN.Certificate.SharedKeys.v14006,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 5), (blockIndex 224), ByShape.mark5, ByShape.mark224, ByShape.template19, [
       (EN.Certificate.SharedKeys.v13978,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove45)]⟩,
     ⟨(blockIndex 5), (blockIndex 225), ByShape.mark5, ByShape.mark225, ByShape.template19, [
       (EN.Certificate.SharedKeys.v14018,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove45)]⟩,
     ⟨(blockIndex 5), (blockIndex 262), ByShape.mark5, ByShape.mark262, ByShape.template20, [
       (EN.Certificate.SharedKeys.v14675,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove59)]⟩,
     ⟨(blockIndex 5), (blockIndex 263), ByShape.mark5, ByShape.mark263, ByShape.template20, [
       (EN.Certificate.SharedKeys.v14659,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 5), (blockIndex 264), ByShape.mark5, ByShape.mark264, ByShape.template20, [
       (EN.Certificate.SharedKeys.v14666,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove61)]⟩,
     ⟨(blockIndex 5), (blockIndex 267), ByShape.mark5, ByShape.mark267, ByShape.template20, [
       (EN.Certificate.SharedKeys.v14649,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove59)]⟩,
     ⟨(blockIndex 5), (blockIndex 268), ByShape.mark5, ByShape.mark268, ByShape.template20, [
       (EN.Certificate.SharedKeys.v14654,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove59)]⟩,
     ⟨(blockIndex 5), (blockIndex 270), ByShape.mark5, ByShape.mark270, ByShape.template20, [
       (EN.Certificate.SharedKeys.v14670,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove59)]⟩,
     ⟨(blockIndex 5), (blockIndex 271), ByShape.mark5, ByShape.mark271, ByShape.template21, [
       (EN.Certificate.SharedKeys.v14766,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 5), (blockIndex 272), ByShape.mark5, ByShape.mark272, ByShape.template21, [
       (EN.Certificate.SharedKeys.v14844,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 5), (blockIndex 273), ByShape.mark5, ByShape.mark273, ByShape.template21, [
       (EN.Certificate.SharedKeys.v14812,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 5), (blockIndex 274), ByShape.mark5, ByShape.mark274, ByShape.template21, [
       (EN.Certificate.SharedKeys.v14713,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 5), (blockIndex 275), ByShape.mark5, ByShape.mark275, ByShape.template21, [
       (EN.Certificate.SharedKeys.v14862,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 5), (blockIndex 276), ByShape.mark5, ByShape.mark276, ByShape.template21, [
       (EN.Certificate.SharedKeys.v14876,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 5), (blockIndex 277), ByShape.mark5, ByShape.mark277, ByShape.template21, [
       (EN.Certificate.SharedKeys.v14869,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 5), (blockIndex 278), ByShape.mark5, ByShape.mark278, ByShape.template21, [
       (EN.Certificate.SharedKeys.v14773,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove67)]⟩,
     ⟨(blockIndex 5), (blockIndex 279), ByShape.mark5, ByShape.mark279, ByShape.template21, [
       (EN.Certificate.SharedKeys.v14819,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove67)]⟩,
     ⟨(blockIndex 5), (blockIndex 280), ByShape.mark5, ByShape.mark280, ByShape.template21, [
       (EN.Certificate.SharedKeys.v14851,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove67)]⟩,
     ⟨(blockIndex 5), (blockIndex 291), ByShape.mark5, ByShape.mark291, ByShape.template22, [
       (EN.Certificate.SharedKeys.v15064,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 5), (blockIndex 292), ByShape.mark5, ByShape.mark292, ByShape.template22, [
       (EN.Certificate.SharedKeys.v15095,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 5), (blockIndex 293), ByShape.mark5, ByShape.mark293, ByShape.template22, [
       (EN.Certificate.SharedKeys.v15114,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 5), (blockIndex 294), ByShape.mark5, ByShape.mark294, ByShape.template22, [
       (EN.Certificate.SharedKeys.v14948,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 5), (blockIndex 298), ByShape.mark5, ByShape.mark298, ByShape.template22, [
       (EN.Certificate.SharedKeys.v15121,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 5), (blockIndex 299), ByShape.mark5, ByShape.mark299, ByShape.template22, [
       (EN.Certificate.SharedKeys.v15009,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 5), (blockIndex 301), ByShape.mark5, ByShape.mark301, ByShape.template22, [
       (EN.Certificate.SharedKeys.v15040,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 6), (blockIndex 6), ByShape.mark6, ByShape.mark6, ByShape.template37, [
       (EN.Certificate.SharedKeys.v02563,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 6), (blockIndex 7), ByShape.mark6, ByShape.mark7, ByShape.template38, [
       (EN.Certificate.SharedKeys.v05496,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 6), (blockIndex 8), ByShape.mark6, ByShape.mark8, ByShape.template37, [
       (EN.Certificate.SharedKeys.v02585,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 6), (blockIndex 9), ByShape.mark6, ByShape.mark9, ByShape.template38, [
       (EN.Certificate.SharedKeys.v05503,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 6), (blockIndex 10), ByShape.mark6, ByShape.mark10, ByShape.template37, [
       (EN.Certificate.SharedKeys.v02606,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 6), (blockIndex 11), ByShape.mark6, ByShape.mark11, ByShape.template38, [
       (EN.Certificate.SharedKeys.v05510,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives0896
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives0928


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 6), (blockIndex 12), ByShape.mark6, ByShape.mark12, ByShape.template38, [
      (EN.Certificate.SharedKeys.v05517,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 6), (blockIndex 13), ByShape.mark6, ByShape.mark13, ByShape.template37, [
       (EN.Certificate.SharedKeys.v02579,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 6), (blockIndex 14), ByShape.mark6, ByShape.mark14, ByShape.template38, [
       (EN.Certificate.SharedKeys.v05524,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 6), (blockIndex 15), ByShape.mark6, ByShape.mark15, ByShape.template37, [
       (EN.Certificate.SharedKeys.v02600,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 6), (blockIndex 16), ByShape.mark6, ByShape.mark16, ByShape.template38, [
       (EN.Certificate.SharedKeys.v05531,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 6), (blockIndex 17), ByShape.mark6, ByShape.mark17, ByShape.template37, [
       (EN.Certificate.SharedKeys.v02618,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 6), (blockIndex 18), ByShape.mark6, ByShape.mark18, ByShape.template38, [
       (EN.Certificate.SharedKeys.v05538,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 6), (blockIndex 19), ByShape.mark6, ByShape.mark19, ByShape.template39, [
       (EN.Certificate.SharedKeys.v02564,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 6), (blockIndex 20), ByShape.mark6, ByShape.mark20, ByShape.template40, [
       (EN.Certificate.SharedKeys.v05495,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove3)]⟩,
     ⟨(blockIndex 6), (blockIndex 21), ByShape.mark6, ByShape.mark21, ByShape.template39, [
       (EN.Certificate.SharedKeys.v02584,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 6), (blockIndex 22), ByShape.mark6, ByShape.mark22, ByShape.template40, [
       (EN.Certificate.SharedKeys.v05523,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove3)]⟩,
     ⟨(blockIndex 6), (blockIndex 23), ByShape.mark6, ByShape.mark23, ByShape.template39, [
       (EN.Certificate.SharedKeys.v02605,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 6), (blockIndex 24), ByShape.mark6, ByShape.mark24, ByShape.template40, [
       (EN.Certificate.SharedKeys.v05530,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove3)]⟩,
     ⟨(blockIndex 6), (blockIndex 25), ByShape.mark6, ByShape.mark25, ByShape.template39, [
       (EN.Certificate.SharedKeys.v02584,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 6), (blockIndex 26), ByShape.mark6, ByShape.mark26, ByShape.template40, [
       (EN.Certificate.SharedKeys.v05502,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove3)]⟩,
     ⟨(blockIndex 6), (blockIndex 27), ByShape.mark6, ByShape.mark27, ByShape.template39, [
       (EN.Certificate.SharedKeys.v02605,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 6), (blockIndex 28), ByShape.mark6, ByShape.mark28, ByShape.template40, [
       (EN.Certificate.SharedKeys.v05509,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove3)]⟩,
     ⟨(blockIndex 6), (blockIndex 29), ByShape.mark6, ByShape.mark29, ByShape.template40, [
       (EN.Certificate.SharedKeys.v05516,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove3)]⟩,
     ⟨(blockIndex 6), (blockIndex 30), ByShape.mark6, ByShape.mark30, ByShape.template39, [
       (EN.Certificate.SharedKeys.v02619,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 6), (blockIndex 31), ByShape.mark6, ByShape.mark31, ByShape.template40, [
       (EN.Certificate.SharedKeys.v05537,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove3)]⟩,
     ⟨(blockIndex 6), (blockIndex 32), ByShape.mark6, ByShape.mark32, ByShape.template41, [
       (EN.Certificate.SharedKeys.v07630,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove6)]⟩,
     ⟨(blockIndex 6), (blockIndex 33), ByShape.mark6, ByShape.mark33, ByShape.template41, [
       (EN.Certificate.SharedKeys.v07636,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 6), (blockIndex 34), ByShape.mark6, ByShape.mark34, ByShape.template41, [
       (EN.Certificate.SharedKeys.v07643,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 6), (blockIndex 35), ByShape.mark6, ByShape.mark35, ByShape.template41, [
       (EN.Certificate.SharedKeys.v07643,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 6), (blockIndex 36), ByShape.mark6, ByShape.mark36, ByShape.template41, [
       (EN.Certificate.SharedKeys.v07635,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove6)]⟩,
     ⟨(blockIndex 6), (blockIndex 37), ByShape.mark6, ByShape.mark37, ByShape.template41, [
       (EN.Certificate.SharedKeys.v07642,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove6)]⟩,
     ⟨(blockIndex 6), (blockIndex 38), ByShape.mark6, ByShape.mark38, ByShape.template41, [
       (EN.Certificate.SharedKeys.v07642,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove7)]⟩,
     ⟨(blockIndex 6), (blockIndex 39), ByShape.mark6, ByShape.mark39, ByShape.template41, [
       (EN.Certificate.SharedKeys.v07647,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove6)]⟩,
     ⟨(blockIndex 6), (blockIndex 40), ByShape.mark6, ByShape.mark40, ByShape.template42, [
       (EN.Certificate.SharedKeys.v02561,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 6), (blockIndex 41), ByShape.mark6, ByShape.mark41, ByShape.template43, [
       (EN.Certificate.SharedKeys.v06338,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 6), (blockIndex 42), ByShape.mark6, ByShape.mark42, ByShape.template42, [
       (EN.Certificate.SharedKeys.v02583,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 6), (blockIndex 43), ByShape.mark6, ByShape.mark43, ByShape.template43, [
       (EN.Certificate.SharedKeys.v06352,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove8)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives0928
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives0960


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 6), (blockIndex 44), ByShape.mark6, ByShape.mark44, ByShape.template42, [
      (EN.Certificate.SharedKeys.v02604,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 6), (blockIndex 45), ByShape.mark6, ByShape.mark45, ByShape.template43, [
       (EN.Certificate.SharedKeys.v06345,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 6), (blockIndex 46), ByShape.mark6, ByShape.mark46, ByShape.template42, [
       (EN.Certificate.SharedKeys.v02577,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 6), (blockIndex 47), ByShape.mark6, ByShape.mark47, ByShape.template43, [
       (EN.Certificate.SharedKeys.v06233,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 6), (blockIndex 48), ByShape.mark6, ByShape.mark48, ByShape.template42, [
       (EN.Certificate.SharedKeys.v02598,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 6), (blockIndex 49), ByShape.mark6, ByShape.mark49, ByShape.template43, [
       (EN.Certificate.SharedKeys.v06359,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 6), (blockIndex 50), ByShape.mark6, ByShape.mark50, ByShape.template42, [
       (EN.Certificate.SharedKeys.v02616,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 6), (blockIndex 51), ByShape.mark6, ByShape.mark51, ByShape.template43, [
       (EN.Certificate.SharedKeys.v06275,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 6), (blockIndex 52), ByShape.mark6, ByShape.mark52, ByShape.template43, [
       (EN.Certificate.SharedKeys.v06310,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 6), (blockIndex 53), ByShape.mark6, ByShape.mark53, ByShape.template44, [
       (EN.Certificate.SharedKeys.v07716,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 6), (blockIndex 54), ByShape.mark6, ByShape.mark54, ByShape.template44, [
       (EN.Certificate.SharedKeys.v07729,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 6), (blockIndex 55), ByShape.mark6, ByShape.mark55, ByShape.template44, [
       (EN.Certificate.SharedKeys.v07722,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 6), (blockIndex 56), ByShape.mark6, ByShape.mark56, ByShape.template44, [
       (EN.Certificate.SharedKeys.v07729,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove10)]⟩,
     ⟨(blockIndex 6), (blockIndex 57), ByShape.mark6, ByShape.mark57, ByShape.template44, [
       (EN.Certificate.SharedKeys.v07735,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 6), (blockIndex 58), ByShape.mark6, ByShape.mark58, ByShape.template44, [
       (EN.Certificate.SharedKeys.v07748,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 6), (blockIndex 59), ByShape.mark6, ByShape.mark59, ByShape.template44, [
       (EN.Certificate.SharedKeys.v07742,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 6), (blockIndex 60), ByShape.mark6, ByShape.mark60, ByShape.template44, [
       (EN.Certificate.SharedKeys.v07742,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove10)]⟩,
     ⟨(blockIndex 6), (blockIndex 61), ByShape.mark6, ByShape.mark61, ByShape.template45, [
       (EN.Certificate.SharedKeys.v09617,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove11)]⟩,
     ⟨(blockIndex 6), (blockIndex 62), ByShape.mark6, ByShape.mark62, ByShape.template45, [
       (EN.Certificate.SharedKeys.v09643,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove11)]⟩,
     ⟨(blockIndex 6), (blockIndex 63), ByShape.mark6, ByShape.mark63, ByShape.template45, [
       (EN.Certificate.SharedKeys.v09650,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove11)]⟩,
     ⟨(blockIndex 6), (blockIndex 64), ByShape.mark6, ByShape.mark64, ByShape.template45, [
       (EN.Certificate.SharedKeys.v09622,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove12)]⟩,
     ⟨(blockIndex 6), (blockIndex 65), ByShape.mark6, ByShape.mark65, ByShape.template45, [
       (EN.Certificate.SharedKeys.v09636,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove11)]⟩,
     ⟨(blockIndex 6), (blockIndex 66), ByShape.mark6, ByShape.mark66, ByShape.template45, [
       (EN.Certificate.SharedKeys.v09629,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove11)]⟩,
     ⟨(blockIndex 6), (blockIndex 67), ByShape.mark6, ByShape.mark67, ByShape.template45, [
       (EN.Certificate.SharedKeys.v09657,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove11)]⟩,
     ⟨(blockIndex 6), (blockIndex 68), ByShape.mark6, ByShape.mark68, ByShape.template45, [
       (EN.Certificate.SharedKeys.v09664,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove11)]⟩,
     ⟨(blockIndex 6), (blockIndex 69), ByShape.mark6, ByShape.mark69, ByShape.template46, [
       (EN.Certificate.SharedKeys.v10417,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 6), (blockIndex 70), ByShape.mark6, ByShape.mark70, ByShape.template46, [
       (EN.Certificate.SharedKeys.v10431,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 6), (blockIndex 71), ByShape.mark6, ByShape.mark71, ByShape.template46, [
       (EN.Certificate.SharedKeys.v10438,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 6), (blockIndex 72), ByShape.mark6, ByShape.mark72, ByShape.template46, [
       (EN.Certificate.SharedKeys.v10424,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 6), (blockIndex 73), ByShape.mark6, ByShape.mark73, ByShape.template46, [
       (EN.Certificate.SharedKeys.v10445,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 6), (blockIndex 74), ByShape.mark6, ByShape.mark74, ByShape.template46, [
       (EN.Certificate.SharedKeys.v10459,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 6), (blockIndex 75), ByShape.mark6, ByShape.mark75, ByShape.template46, [
       (EN.Certificate.SharedKeys.v10452,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives0960
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives0992


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 6), (blockIndex 76), ByShape.mark6, ByShape.mark76, ByShape.template46, [
      (EN.Certificate.SharedKeys.v10473,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 6), (blockIndex 77), ByShape.mark6, ByShape.mark77, ByShape.template46, [
       (EN.Certificate.SharedKeys.v10466,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 6), (blockIndex 78), ByShape.mark6, ByShape.mark78, ByShape.template47, [
       (EN.Certificate.SharedKeys.v02562,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 6), (blockIndex 79), ByShape.mark6, ByShape.mark79, ByShape.template48, [
       (EN.Certificate.SharedKeys.v06337,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 6), (blockIndex 80), ByShape.mark6, ByShape.mark80, ByShape.template47, [
       (EN.Certificate.SharedKeys.v02582,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 6), (blockIndex 81), ByShape.mark6, ByShape.mark81, ByShape.template48, [
       (EN.Certificate.SharedKeys.v06232,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 6), (blockIndex 82), ByShape.mark6, ByShape.mark82, ByShape.template47, [
       (EN.Certificate.SharedKeys.v02603,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 6), (blockIndex 83), ByShape.mark6, ByShape.mark83, ByShape.template48, [
       (EN.Certificate.SharedKeys.v06358,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 6), (blockIndex 84), ByShape.mark6, ByShape.mark84, ByShape.template47, [
       (EN.Certificate.SharedKeys.v02578,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 6), (blockIndex 85), ByShape.mark6, ByShape.mark85, ByShape.template48, [
       (EN.Certificate.SharedKeys.v06351,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 6), (blockIndex 86), ByShape.mark6, ByShape.mark86, ByShape.template47, [
       (EN.Certificate.SharedKeys.v02599,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 6), (blockIndex 87), ByShape.mark6, ByShape.mark87, ByShape.template48, [
       (EN.Certificate.SharedKeys.v06344,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 6), (blockIndex 88), ByShape.mark6, ByShape.mark88, ByShape.template47, [
       (EN.Certificate.SharedKeys.v02617,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 6), (blockIndex 89), ByShape.mark6, ByShape.mark89, ByShape.template48, [
       (EN.Certificate.SharedKeys.v06274,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 6), (blockIndex 90), ByShape.mark6, ByShape.mark90, ByShape.template48, [
       (EN.Certificate.SharedKeys.v06309,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 6), (blockIndex 91), ByShape.mark6, ByShape.mark91, ByShape.template49, [
       (EN.Certificate.SharedKeys.v09618,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove15)]⟩,
     ⟨(blockIndex 6), (blockIndex 92), ByShape.mark6, ByShape.mark92, ByShape.template49, [
       (EN.Certificate.SharedKeys.v09623,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove15)]⟩,
     ⟨(blockIndex 6), (blockIndex 93), ByShape.mark6, ByShape.mark93, ByShape.template49, [
       (EN.Certificate.SharedKeys.v09637,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove15)]⟩,
     ⟨(blockIndex 6), (blockIndex 94), ByShape.mark6, ByShape.mark94, ByShape.template49, [
       (EN.Certificate.SharedKeys.v09630,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove15)]⟩,
     ⟨(blockIndex 6), (blockIndex 95), ByShape.mark6, ByShape.mark95, ByShape.template49, [
       (EN.Certificate.SharedKeys.v09644,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove15)]⟩,
     ⟨(blockIndex 6), (blockIndex 96), ByShape.mark6, ByShape.mark96, ByShape.template49, [
       (EN.Certificate.SharedKeys.v09651,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove15)]⟩,
     ⟨(blockIndex 6), (blockIndex 97), ByShape.mark6, ByShape.mark97, ByShape.template49, [
       (EN.Certificate.SharedKeys.v09658,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove15)]⟩,
     ⟨(blockIndex 6), (blockIndex 98), ByShape.mark6, ByShape.mark98, ByShape.template49, [
       (EN.Certificate.SharedKeys.v09665,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove15)]⟩,
     ⟨(blockIndex 6), (blockIndex 99), ByShape.mark6, ByShape.mark99, ByShape.template50, [
       (EN.Certificate.SharedKeys.v07714,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove17)]⟩,
     ⟨(blockIndex 6), (blockIndex 100), ByShape.mark6, ByShape.mark100, ByShape.template50, [
       (EN.Certificate.SharedKeys.v07733,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove17)]⟩,
     ⟨(blockIndex 6), (blockIndex 101), ByShape.mark6, ByShape.mark101, ByShape.template50, [
       (EN.Certificate.SharedKeys.v07746,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove17)]⟩,
     ⟨(blockIndex 6), (blockIndex 102), ByShape.mark6, ByShape.mark102, ByShape.template50, [
       (EN.Certificate.SharedKeys.v07727,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove17)]⟩,
     ⟨(blockIndex 6), (blockIndex 103), ByShape.mark6, ByShape.mark103, ByShape.template50, [
       (EN.Certificate.SharedKeys.v07720,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove17)]⟩,
     ⟨(blockIndex 6), (blockIndex 104), ByShape.mark6, ByShape.mark104, ByShape.template50, [
       (EN.Certificate.SharedKeys.v07727,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 6), (blockIndex 105), ByShape.mark6, ByShape.mark105, ByShape.template50, [
       (EN.Certificate.SharedKeys.v07740,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove17)]⟩,
     ⟨(blockIndex 6), (blockIndex 106), ByShape.mark6, ByShape.mark106, ByShape.template50, [
       (EN.Certificate.SharedKeys.v07740,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 6), (blockIndex 107), ByShape.mark6, ByShape.mark107, ByShape.template51, [
       (EN.Certificate.SharedKeys.v10416,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove19)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives0992
end
end

section
section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives10016


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 56), (blockIndex 198), ByShape.mark56, ByShape.mark198, ByShape.template52, [
      (EN.Certificate.SharedKeys.v20698,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove300),
      (EN.Certificate.SharedKeys.v30091,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove901)]⟩,
     ⟨(blockIndex 56), (blockIndex 199), ByShape.mark56, ByShape.mark199, ByShape.template52, [
       (EN.Certificate.SharedKeys.v20705,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove299),
       (EN.Certificate.SharedKeys.v30101,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove901)]⟩,
     ⟨(blockIndex 56), (blockIndex 200), ByShape.mark56, ByShape.mark200, ByShape.template52, [
       (EN.Certificate.SharedKeys.v20692,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove300),
       (EN.Certificate.SharedKeys.v30081,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove901)]⟩,
     ⟨(blockIndex 56), (blockIndex 201), ByShape.mark56, ByShape.mark201, ByShape.template52, [
       (EN.Certificate.SharedKeys.v20698,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove302),
       (EN.Certificate.SharedKeys.v30070,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove901)]⟩,
     ⟨(blockIndex 56), (blockIndex 202), ByShape.mark56, ByShape.mark202, ByShape.template52, [
       (EN.Certificate.SharedKeys.v20706,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove300),
       (EN.Certificate.SharedKeys.v30103,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove901)]⟩,
     ⟨(blockIndex 56), (blockIndex 203), ByShape.mark56, ByShape.mark203, ByShape.template52, [
       (EN.Certificate.SharedKeys.v20709,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove300),
       (EN.Certificate.SharedKeys.v30108,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove901)]⟩,
     ⟨(blockIndex 56), (blockIndex 204), ByShape.mark56, ByShape.mark204, ByShape.template52, [
       (EN.Certificate.SharedKeys.v20708,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove300),
       (EN.Certificate.SharedKeys.v30105,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove901)]⟩,
     ⟨(blockIndex 56), (blockIndex 205), ByShape.mark56, ByShape.mark205, ByShape.template52, [
       (EN.Certificate.SharedKeys.v20706,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove302),
       (EN.Certificate.SharedKeys.v30102,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove901)]⟩,
     ⟨(blockIndex 56), (blockIndex 206), ByShape.mark56, ByShape.mark206, ByShape.template52, [
       (EN.Certificate.SharedKeys.v20709,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove302),
       (EN.Certificate.SharedKeys.v30106,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove901)]⟩,
     ⟨(blockIndex 56), (blockIndex 207), ByShape.mark56, ByShape.mark207, ByShape.template53, [
       (EN.Certificate.SharedKeys.v23958,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove310),
       (EN.Certificate.SharedKeys.v34028,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove912)]⟩,
     ⟨(blockIndex 56), (blockIndex 208), ByShape.mark56, ByShape.mark208, ByShape.template53, [
       (EN.Certificate.SharedKeys.v23973,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove309),
       (EN.Certificate.SharedKeys.v34050,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove912)]⟩,
     ⟨(blockIndex 56), (blockIndex 209), ByShape.mark56, ByShape.mark209, ByShape.template53, [
       (EN.Certificate.SharedKeys.v23966,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove310),
       (EN.Certificate.SharedKeys.v34039,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove912)]⟩,
     ⟨(blockIndex 56), (blockIndex 210), ByShape.mark56, ByShape.mark210, ByShape.template53, [
       (EN.Certificate.SharedKeys.v23961,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove312),
       (EN.Certificate.SharedKeys.v34052,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove912)]⟩,
     ⟨(blockIndex 56), (blockIndex 211), ByShape.mark56, ByShape.mark211, ByShape.template53, [
       (EN.Certificate.SharedKeys.v23977,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove310),
       (EN.Certificate.SharedKeys.v34058,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove912)]⟩,
     ⟨(blockIndex 56), (blockIndex 212), ByShape.mark56, ByShape.mark212, ByShape.template53, [
       (EN.Certificate.SharedKeys.v23976,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove310),
       (EN.Certificate.SharedKeys.v34055,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove912)]⟩,
     ⟨(blockIndex 56), (blockIndex 213), ByShape.mark56, ByShape.mark213, ByShape.template53, [
       (EN.Certificate.SharedKeys.v23975,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove310),
       (EN.Certificate.SharedKeys.v34054,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove912)]⟩,
     ⟨(blockIndex 56), (blockIndex 214), ByShape.mark56, ByShape.mark214, ByShape.template53, [
       (EN.Certificate.SharedKeys.v23968,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove312),
       (EN.Certificate.SharedKeys.v34051,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove912)]⟩,
     ⟨(blockIndex 56), (blockIndex 215), ByShape.mark56, ByShape.mark215, ByShape.template53, [
       (EN.Certificate.SharedKeys.v23978,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove310),
       (EN.Certificate.SharedKeys.v34056,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove912)]⟩,
     ⟨(blockIndex 56), (blockIndex 216), ByShape.mark56, ByShape.mark216, ByShape.template54, [
       (EN.Certificate.SharedKeys.v24019,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v34210,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove914)]⟩,
     ⟨(blockIndex 56), (blockIndex 217), ByShape.mark56, ByShape.mark217, ByShape.template54, [
       (EN.Certificate.SharedKeys.v24033,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v34232,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove914)]⟩,
     ⟨(blockIndex 56), (blockIndex 218), ByShape.mark56, ByShape.mark218, ByShape.template54, [
       (EN.Certificate.SharedKeys.v24027,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v34221,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove914)]⟩,
     ⟨(blockIndex 56), (blockIndex 219), ByShape.mark56, ByShape.mark219, ByShape.template54, [
       (EN.Certificate.SharedKeys.v24019,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove318),
       (EN.Certificate.SharedKeys.v34198,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove914)]⟩,
     ⟨(blockIndex 56), (blockIndex 220), ByShape.mark56, ByShape.mark220, ByShape.template54, [
       (EN.Certificate.SharedKeys.v24034,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v34234,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove914)]⟩,
     ⟨(blockIndex 56), (blockIndex 221), ByShape.mark56, ByShape.mark221, ByShape.template54, [
       (EN.Certificate.SharedKeys.v24038,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v34240,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove914)]⟩,
     ⟨(blockIndex 56), (blockIndex 222), ByShape.mark56, ByShape.mark222, ByShape.template54, [
       (EN.Certificate.SharedKeys.v24037,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v34237,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove914)]⟩,
     ⟨(blockIndex 56), (blockIndex 223), ByShape.mark56, ByShape.mark223, ByShape.template54, [
       (EN.Certificate.SharedKeys.v24036,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v34236,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove914)]⟩,
     ⟨(blockIndex 56), (blockIndex 224), ByShape.mark56, ByShape.mark224, ByShape.template54, [
       (EN.Certificate.SharedKeys.v24034,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove318),
       (EN.Certificate.SharedKeys.v34233,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove914)]⟩,
     ⟨(blockIndex 56), (blockIndex 225), ByShape.mark56, ByShape.mark225, ByShape.template54, [
       (EN.Certificate.SharedKeys.v24038,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove318),
       (EN.Certificate.SharedKeys.v34238,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove914)]⟩,
     ⟨(blockIndex 56), (blockIndex 226), ByShape.mark56, ByShape.mark226, ByShape.template55, [
       (EN.Certificate.SharedKeys.v29719,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove386),
       (EN.Certificate.SharedKeys.v36142,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove988)]⟩,
     ⟨(blockIndex 56), (blockIndex 227), ByShape.mark56, ByShape.mark227, ByShape.template55, [
       (EN.Certificate.SharedKeys.v29711,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove386),
       (EN.Certificate.SharedKeys.v36149,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove989)]⟩,
     ⟨(blockIndex 56), (blockIndex 228), ByShape.mark56, ByShape.mark228, ByShape.template55, [
       (EN.Certificate.SharedKeys.v29702,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove386),
       (EN.Certificate.SharedKeys.v36142,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove990)]⟩,
     ⟨(blockIndex 56), (blockIndex 229), ByShape.mark56, ByShape.mark229, ByShape.template55, [
       (EN.Certificate.SharedKeys.v29728,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove386),
       (EN.Certificate.SharedKeys.v36150,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove990)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives10016
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives10048


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 56), (blockIndex 230), ByShape.mark56, ByShape.mark230, ByShape.template55, [
      (EN.Certificate.SharedKeys.v29731,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove386),
      (EN.Certificate.SharedKeys.v36153,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove990)]⟩,
     ⟨(blockIndex 56), (blockIndex 231), ByShape.mark56, ByShape.mark231, ByShape.template55, [
       (EN.Certificate.SharedKeys.v29727,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove386),
       (EN.Certificate.SharedKeys.v36152,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove990)]⟩,
     ⟨(blockIndex 56), (blockIndex 232), ByShape.mark56, ByShape.mark232, ByShape.template55, [
       (EN.Certificate.SharedKeys.v29732,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove386),
       (EN.Certificate.SharedKeys.v36152,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove988)]⟩,
     ⟨(blockIndex 56), (blockIndex 233), ByShape.mark56, ByShape.mark233, ByShape.template55, [
       (EN.Certificate.SharedKeys.v29730,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove386),
       (EN.Certificate.SharedKeys.v36150,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove988)]⟩,
     ⟨(blockIndex 56), (blockIndex 234), ByShape.mark56, ByShape.mark234, ByShape.template56, [
       (EN.Certificate.SharedKeys.v29833,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove389),
       (EN.Certificate.SharedKeys.v36176,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove993)]⟩,
     ⟨(blockIndex 56), (blockIndex 235), ByShape.mark56, ByShape.mark235, ByShape.template56, [
       (EN.Certificate.SharedKeys.v29833,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove390),
       (EN.Certificate.SharedKeys.v36190,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove992)]⟩,
     ⟨(blockIndex 56), (blockIndex 236), ByShape.mark56, ByShape.mark236, ByShape.template56, [
       (EN.Certificate.SharedKeys.v29824,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove390),
       (EN.Certificate.SharedKeys.v36183,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove993)]⟩,
     ⟨(blockIndex 56), (blockIndex 237), ByShape.mark56, ByShape.mark237, ByShape.template56, [
       (EN.Certificate.SharedKeys.v29824,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove389),
       (EN.Certificate.SharedKeys.v36168,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove993)]⟩,
     ⟨(blockIndex 56), (blockIndex 238), ByShape.mark56, ByShape.mark238, ByShape.template56, [
       (EN.Certificate.SharedKeys.v29841,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove389),
       (EN.Certificate.SharedKeys.v36194,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove993)]⟩,
     ⟨(blockIndex 56), (blockIndex 239), ByShape.mark56, ByShape.mark239, ByShape.template56, [
       (EN.Certificate.SharedKeys.v29844,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove390),
       (EN.Certificate.SharedKeys.v36197,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove993)]⟩,
     ⟨(blockIndex 56), (blockIndex 240), ByShape.mark56, ByShape.mark240, ByShape.template56, [
       (EN.Certificate.SharedKeys.v29841,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove390),
       (EN.Certificate.SharedKeys.v36196,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove993)]⟩,
     ⟨(blockIndex 56), (blockIndex 241), ByShape.mark56, ByShape.mark241, ByShape.template56, [
       (EN.Certificate.SharedKeys.v29844,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove389),
       (EN.Certificate.SharedKeys.v36193,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove993)]⟩,
     ⟨(blockIndex 56), (blockIndex 242), ByShape.mark56, ByShape.mark242, ByShape.template56, [
       (EN.Certificate.SharedKeys.v29843,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove390),
       (EN.Certificate.SharedKeys.v36191,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove993)]⟩,
     ⟨(blockIndex 56), (blockIndex 243), ByShape.mark56, ByShape.mark243, ByShape.template57, [
       (EN.Certificate.SharedKeys.v33521,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove397),
       (EN.Certificate.SharedKeys.v36387,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1004)]⟩,
     ⟨(blockIndex 56), (blockIndex 244), ByShape.mark56, ByShape.mark244, ByShape.template57, [
       (EN.Certificate.SharedKeys.v33540,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove397),
       (EN.Certificate.SharedKeys.v36402,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1003)]⟩,
     ⟨(blockIndex 56), (blockIndex 245), ByShape.mark56, ByShape.mark245, ByShape.template57, [
       (EN.Certificate.SharedKeys.v33531,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove397),
       (EN.Certificate.SharedKeys.v36395,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1004)]⟩,
     ⟨(blockIndex 56), (blockIndex 246), ByShape.mark56, ByShape.mark246, ByShape.template57, [
       (EN.Certificate.SharedKeys.v33549,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove397),
       (EN.Certificate.SharedKeys.v36405,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1004)]⟩,
     ⟨(blockIndex 56), (blockIndex 247), ByShape.mark56, ByShape.mark247, ByShape.template57, [
       (EN.Certificate.SharedKeys.v33555,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove397),
       (EN.Certificate.SharedKeys.v36408,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1004)]⟩,
     ⟨(blockIndex 56), (blockIndex 248), ByShape.mark56, ByShape.mark248, ByShape.template57, [
       (EN.Certificate.SharedKeys.v33552,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove397),
       (EN.Certificate.SharedKeys.v36390,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1006)]⟩,
     ⟨(blockIndex 56), (blockIndex 249), ByShape.mark56, ByShape.mark249, ByShape.template57, [
       (EN.Certificate.SharedKeys.v33550,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove397),
       (EN.Certificate.SharedKeys.v36407,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1004)]⟩,
     ⟨(blockIndex 56), (blockIndex 250), ByShape.mark56, ByShape.mark250, ByShape.template57, [
       (EN.Certificate.SharedKeys.v33554,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove397),
       (EN.Certificate.SharedKeys.v36404,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1004)]⟩,
     ⟨(blockIndex 56), (blockIndex 251), ByShape.mark56, ByShape.mark251, ByShape.template57, [
       (EN.Certificate.SharedKeys.v33553,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove397),
       (EN.Certificate.SharedKeys.v36397,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1006)]⟩,
     ⟨(blockIndex 56), (blockIndex 252), ByShape.mark56, ByShape.mark252, ByShape.template58, [
       (EN.Certificate.SharedKeys.v33677,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove400),
       (EN.Certificate.SharedKeys.v36425,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1009)]⟩,
     ⟨(blockIndex 56), (blockIndex 253), ByShape.mark56, ByShape.mark253, ByShape.template58, [
       (EN.Certificate.SharedKeys.v33696,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove400),
       (EN.Certificate.SharedKeys.v36440,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1008)]⟩,
     ⟨(blockIndex 56), (blockIndex 254), ByShape.mark56, ByShape.mark254, ByShape.template58, [
       (EN.Certificate.SharedKeys.v33687,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove400),
       (EN.Certificate.SharedKeys.v36433,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1009)]⟩,
     ⟨(blockIndex 56), (blockIndex 255), ByShape.mark56, ByShape.mark255, ByShape.template58, [
       (EN.Certificate.SharedKeys.v33666,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove400),
       (EN.Certificate.SharedKeys.v36419,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1009)]⟩,
     ⟨(blockIndex 56), (blockIndex 256), ByShape.mark56, ByShape.mark256, ByShape.template58, [
       (EN.Certificate.SharedKeys.v33705,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove400),
       (EN.Certificate.SharedKeys.v36443,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1009)]⟩,
     ⟨(blockIndex 56), (blockIndex 257), ByShape.mark56, ByShape.mark257, ByShape.template58, [
       (EN.Certificate.SharedKeys.v33711,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove400),
       (EN.Certificate.SharedKeys.v36446,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1009)]⟩,
     ⟨(blockIndex 56), (blockIndex 258), ByShape.mark56, ByShape.mark258, ByShape.template58, [
       (EN.Certificate.SharedKeys.v33708,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove400),
       (EN.Certificate.SharedKeys.v36428,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1011)]⟩,
     ⟨(blockIndex 56), (blockIndex 259), ByShape.mark56, ByShape.mark259, ByShape.template58, [
       (EN.Certificate.SharedKeys.v33706,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove400),
       (EN.Certificate.SharedKeys.v36445,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1009)]⟩,
     ⟨(blockIndex 56), (blockIndex 260), ByShape.mark56, ByShape.mark260, ByShape.template58, [
       (EN.Certificate.SharedKeys.v33710,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove400),
       (EN.Certificate.SharedKeys.v36442,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1009)]⟩,
     ⟨(blockIndex 56), (blockIndex 261), ByShape.mark56, ByShape.mark261, ByShape.template58, [
       (EN.Certificate.SharedKeys.v33709,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove400),
       (EN.Certificate.SharedKeys.v36435,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1011)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives10048
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives10080


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 56), (blockIndex 262), ByShape.mark56, ByShape.mark262, ByShape.template59, [
      (EN.Certificate.SharedKeys.v30001,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove421),
      (EN.Certificate.SharedKeys.v36253,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1040)]⟩,
     ⟨(blockIndex 56), (blockIndex 263), ByShape.mark56, ByShape.mark263, ByShape.template59, [
       (EN.Certificate.SharedKeys.v30009,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove421),
       (EN.Certificate.SharedKeys.v36261,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1041)]⟩,
     ⟨(blockIndex 56), (blockIndex 264), ByShape.mark56, ByShape.mark264, ByShape.template59, [
       (EN.Certificate.SharedKeys.v29991,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove421),
       (EN.Certificate.SharedKeys.v36253,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1042)]⟩,
     ⟨(blockIndex 56), (blockIndex 265), ByShape.mark56, ByShape.mark265, ByShape.template59, [
       (EN.Certificate.SharedKeys.v30011,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove422),
       (EN.Certificate.SharedKeys.v36263,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1042)]⟩,
     ⟨(blockIndex 56), (blockIndex 266), ByShape.mark56, ByShape.mark266, ByShape.template59, [
       (EN.Certificate.SharedKeys.v30019,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove421),
       (EN.Certificate.SharedKeys.v36266,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1042)]⟩,
     ⟨(blockIndex 56), (blockIndex 267), ByShape.mark56, ByShape.mark267, ByShape.template59, [
       (EN.Certificate.SharedKeys.v30004,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove422),
       (EN.Certificate.SharedKeys.v36265,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1042)]⟩,
     ⟨(blockIndex 56), (blockIndex 268), ByShape.mark56, ByShape.mark268, ByShape.template59, [
       (EN.Certificate.SharedKeys.v29995,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove422),
       (EN.Certificate.SharedKeys.v36262,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1042)]⟩,
     ⟨(blockIndex 56), (blockIndex 269), ByShape.mark56, ByShape.mark269, ByShape.template59, [
       (EN.Certificate.SharedKeys.v30018,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove421),
       (EN.Certificate.SharedKeys.v36265,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1040)]⟩,
     ⟨(blockIndex 56), (blockIndex 270), ByShape.mark56, ByShape.mark270, ByShape.template59, [
       (EN.Certificate.SharedKeys.v30017,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove421),
       (EN.Certificate.SharedKeys.v36263,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1040)]⟩,
     ⟨(blockIndex 56), (blockIndex 271), ByShape.mark56, ByShape.mark271, ByShape.template60, [
       (EN.Certificate.SharedKeys.v30092,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove424),
       (EN.Certificate.SharedKeys.v36294,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1045)]⟩,
     ⟨(blockIndex 56), (blockIndex 272), ByShape.mark56, ByShape.mark272, ByShape.template60, [
       (EN.Certificate.SharedKeys.v30101,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove424),
       (EN.Certificate.SharedKeys.v36310,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1044)]⟩,
     ⟨(blockIndex 56), (blockIndex 273), ByShape.mark56, ByShape.mark273, ByShape.template60, [
       (EN.Certificate.SharedKeys.v30082,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove424),
       (EN.Certificate.SharedKeys.v36302,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1045)]⟩,
     ⟨(blockIndex 56), (blockIndex 274), ByShape.mark56, ByShape.mark274, ByShape.template60, [
       (EN.Certificate.SharedKeys.v30071,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove424),
       (EN.Certificate.SharedKeys.v36285,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1045)]⟩,
     ⟨(blockIndex 56), (blockIndex 275), ByShape.mark56, ByShape.mark275, ByShape.template60, [
       (EN.Certificate.SharedKeys.v30111,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove424),
       (EN.Certificate.SharedKeys.v36315,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1045)]⟩,
     ⟨(blockIndex 56), (blockIndex 276), ByShape.mark56, ByShape.mark276, ByShape.template60, [
       (EN.Certificate.SharedKeys.v30116,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove424),
       (EN.Certificate.SharedKeys.v36318,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1045)]⟩,
     ⟨(blockIndex 56), (blockIndex 277), ByShape.mark56, ByShape.mark277, ByShape.template60, [
       (EN.Certificate.SharedKeys.v30112,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove424),
       (EN.Certificate.SharedKeys.v36317,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1045)]⟩,
     ⟨(blockIndex 56), (blockIndex 278), ByShape.mark56, ByShape.mark278, ByShape.template60, [
       (EN.Certificate.SharedKeys.v30110,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove424),
       (EN.Certificate.SharedKeys.v36311,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1045)]⟩,
     ⟨(blockIndex 56), (blockIndex 279), ByShape.mark56, ByShape.mark279, ByShape.template60, [
       (EN.Certificate.SharedKeys.v30115,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove424),
       (EN.Certificate.SharedKeys.v36314,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1045)]⟩,
     ⟨(blockIndex 56), (blockIndex 280), ByShape.mark56, ByShape.mark280, ByShape.template60, [
       (EN.Certificate.SharedKeys.v30114,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove424),
       (EN.Certificate.SharedKeys.v36312,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1045)]⟩,
     ⟨(blockIndex 56), (blockIndex 281), ByShape.mark56, ByShape.mark281, ByShape.template61, [
       (EN.Certificate.SharedKeys.v34029,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove435),
       (EN.Certificate.SharedKeys.v36493,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1055)]⟩,
     ⟨(blockIndex 56), (blockIndex 282), ByShape.mark56, ByShape.mark282, ByShape.template61, [
       (EN.Certificate.SharedKeys.v34050,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove435),
       (EN.Certificate.SharedKeys.v36503,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1054)]⟩,
     ⟨(blockIndex 56), (blockIndex 283), ByShape.mark56, ByShape.mark283, ByShape.template61, [
       (EN.Certificate.SharedKeys.v34040,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove435),
       (EN.Certificate.SharedKeys.v36498,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1055)]⟩,
     ⟨(blockIndex 56), (blockIndex 284), ByShape.mark56, ByShape.mark284, ByShape.template61, [
       (EN.Certificate.SharedKeys.v34061,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove435),
       (EN.Certificate.SharedKeys.v36504,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1055)]⟩,
     ⟨(blockIndex 56), (blockIndex 285), ByShape.mark56, ByShape.mark285, ByShape.template61, [
       (EN.Certificate.SharedKeys.v34067,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove435),
       (EN.Certificate.SharedKeys.v36507,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1055)]⟩,
     ⟨(blockIndex 56), (blockIndex 286), ByShape.mark56, ByShape.mark286, ByShape.template61, [
       (EN.Certificate.SharedKeys.v34064,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove435),
       (EN.Certificate.SharedKeys.v36469,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1055)]⟩,
     ⟨(blockIndex 56), (blockIndex 287), ByShape.mark56, ByShape.mark287, ByShape.template61, [
       (EN.Certificate.SharedKeys.v34062,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove435),
       (EN.Certificate.SharedKeys.v36506,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1055)]⟩,
     ⟨(blockIndex 56), (blockIndex 288), ByShape.mark56, ByShape.mark288, ByShape.template61, [
       (EN.Certificate.SharedKeys.v34060,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove435),
       (EN.Certificate.SharedKeys.v36460,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1055)]⟩,
     ⟨(blockIndex 56), (blockIndex 289), ByShape.mark56, ByShape.mark289, ByShape.template61, [
       (EN.Certificate.SharedKeys.v34066,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove435),
       (EN.Certificate.SharedKeys.v36486,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1054)]⟩,
     ⟨(blockIndex 56), (blockIndex 290), ByShape.mark56, ByShape.mark290, ByShape.template61, [
       (EN.Certificate.SharedKeys.v34065,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove435),
       (EN.Certificate.SharedKeys.v36477,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1055)]⟩,
     ⟨(blockIndex 56), (blockIndex 291), ByShape.mark56, ByShape.mark291, ByShape.template62, [
       (EN.Certificate.SharedKeys.v34211,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove437),
       (EN.Certificate.SharedKeys.v36565,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1058)]⟩,
     ⟨(blockIndex 56), (blockIndex 292), ByShape.mark56, ByShape.mark292, ByShape.template62, [
       (EN.Certificate.SharedKeys.v34232,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove437),
       (EN.Certificate.SharedKeys.v36575,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1057)]⟩,
     ⟨(blockIndex 56), (blockIndex 293), ByShape.mark56, ByShape.mark293, ByShape.template62, [
       (EN.Certificate.SharedKeys.v34222,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove437),
       (EN.Certificate.SharedKeys.v36570,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1058)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives10080
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives10112


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 56), (blockIndex 294), ByShape.mark56, ByShape.mark294, ByShape.template62, [
      (EN.Certificate.SharedKeys.v34199,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove437),
      (EN.Certificate.SharedKeys.v36522,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1058)]⟩,
     ⟨(blockIndex 56), (blockIndex 295), ByShape.mark56, ByShape.mark295, ByShape.template62, [
       (EN.Certificate.SharedKeys.v34243,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove437),
       (EN.Certificate.SharedKeys.v36576,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1058)]⟩,
     ⟨(blockIndex 56), (blockIndex 296), ByShape.mark56, ByShape.mark296, ByShape.template62, [
       (EN.Certificate.SharedKeys.v34249,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove437),
       (EN.Certificate.SharedKeys.v36579,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1058)]⟩,
     ⟨(blockIndex 56), (blockIndex 297), ByShape.mark56, ByShape.mark297, ByShape.template62, [
       (EN.Certificate.SharedKeys.v34246,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove437),
       (EN.Certificate.SharedKeys.v36541,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1058)]⟩,
     ⟨(blockIndex 56), (blockIndex 298), ByShape.mark56, ByShape.mark298, ByShape.template62, [
       (EN.Certificate.SharedKeys.v34244,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove437),
       (EN.Certificate.SharedKeys.v36578,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1058)]⟩,
     ⟨(blockIndex 56), (blockIndex 299), ByShape.mark56, ByShape.mark299, ByShape.template62, [
       (EN.Certificate.SharedKeys.v34242,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove437),
       (EN.Certificate.SharedKeys.v36532,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1058)]⟩,
     ⟨(blockIndex 56), (blockIndex 300), ByShape.mark56, ByShape.mark300, ByShape.template62, [
       (EN.Certificate.SharedKeys.v34248,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove437),
       (EN.Certificate.SharedKeys.v36558,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1057)]⟩,
     ⟨(blockIndex 56), (blockIndex 301), ByShape.mark56, ByShape.mark301, ByShape.template62, [
       (EN.Certificate.SharedKeys.v34247,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove437),
       (EN.Certificate.SharedKeys.v36549,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1058)]⟩,
     ⟨(blockIndex 57), (blockIndex 57), ByShape.mark57, ByShape.mark57, ByShape.template63, [
       (EN.Certificate.SharedKeys.v17585,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove107),
       (EN.Certificate.SharedKeys.v25512,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove709)]⟩,
     ⟨(blockIndex 57), (blockIndex 58), ByShape.mark57, ByShape.mark58, ByShape.template63, [
       (EN.Certificate.SharedKeys.v17587,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove107),
       (EN.Certificate.SharedKeys.v25515,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove709)]⟩,
     ⟨(blockIndex 57), (blockIndex 59), ByShape.mark57, ByShape.mark59, ByShape.template63, [
       (EN.Certificate.SharedKeys.v17586,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove107),
       (EN.Certificate.SharedKeys.v25514,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove709)]⟩,
     ⟨(blockIndex 57), (blockIndex 60), ByShape.mark57, ByShape.mark60, ByShape.template63, [
       (EN.Certificate.SharedKeys.v17586,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove110),
       (EN.Certificate.SharedKeys.v25513,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove710)]⟩,
     ⟨(blockIndex 57), (blockIndex 61), ByShape.mark57, ByShape.mark61, ByShape.template64, [
       (EN.Certificate.SharedKeys.v20417,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove114),
       (EN.Certificate.SharedKeys.v29207,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove712)]⟩,
     ⟨(blockIndex 57), (blockIndex 62), ByShape.mark57, ByShape.mark62, ByShape.template64, [
       (EN.Certificate.SharedKeys.v20419,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove116),
       (EN.Certificate.SharedKeys.v29234,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove712)]⟩,
     ⟨(blockIndex 57), (blockIndex 63), ByShape.mark57, ByShape.mark63, ByShape.template64, [
       (EN.Certificate.SharedKeys.v20418,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove116),
       (EN.Certificate.SharedKeys.v29226,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove712)]⟩,
     ⟨(blockIndex 57), (blockIndex 64), ByShape.mark57, ByShape.mark64, ByShape.template64, [
       (EN.Certificate.SharedKeys.v20414,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove116),
       (EN.Certificate.SharedKeys.v29241,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove712)]⟩,
     ⟨(blockIndex 57), (blockIndex 65), ByShape.mark57, ByShape.mark65, ByShape.template64, [
       (EN.Certificate.SharedKeys.v20420,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove116),
       (EN.Certificate.SharedKeys.v29246,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove712)]⟩,
     ⟨(blockIndex 57), (blockIndex 66), ByShape.mark57, ByShape.mark66, ByShape.template64, [
       (EN.Certificate.SharedKeys.v20421,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove116),
       (EN.Certificate.SharedKeys.v29245,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove712)]⟩,
     ⟨(blockIndex 57), (blockIndex 67), ByShape.mark57, ByShape.mark67, ByShape.template64, [
       (EN.Certificate.SharedKeys.v20416,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove116),
       (EN.Certificate.SharedKeys.v29244,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove712)]⟩,
     ⟨(blockIndex 57), (blockIndex 68), ByShape.mark57, ByShape.mark68, ByShape.template64, [
       (EN.Certificate.SharedKeys.v20415,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove116),
       (EN.Certificate.SharedKeys.v29242,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove712)]⟩,
     ⟨(blockIndex 57), (blockIndex 69), ByShape.mark57, ByShape.mark69, ByShape.template65, [
       (EN.Certificate.SharedKeys.v20554,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove119),
       (EN.Certificate.SharedKeys.v29496,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove715)]⟩,
     ⟨(blockIndex 57), (blockIndex 70), ByShape.mark57, ByShape.mark70, ByShape.template65, [
       (EN.Certificate.SharedKeys.v20576,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove119),
       (EN.Certificate.SharedKeys.v29534,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove715)]⟩,
     ⟨(blockIndex 57), (blockIndex 71), ByShape.mark57, ByShape.mark71, ByShape.template65, [
       (EN.Certificate.SharedKeys.v20569,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove119),
       (EN.Certificate.SharedKeys.v29526,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove715)]⟩,
     ⟨(blockIndex 57), (blockIndex 72), ByShape.mark57, ByShape.mark72, ByShape.template65, [
       (EN.Certificate.SharedKeys.v20562,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove119),
       (EN.Certificate.SharedKeys.v29507,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove715)]⟩,
     ⟨(blockIndex 57), (blockIndex 73), ByShape.mark57, ByShape.mark73, ByShape.template65, [
       (EN.Certificate.SharedKeys.v20582,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove119),
       (EN.Certificate.SharedKeys.v29541,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove715)]⟩,
     ⟨(blockIndex 57), (blockIndex 74), ByShape.mark57, ByShape.mark74, ByShape.template65, [
       (EN.Certificate.SharedKeys.v20586,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove119),
       (EN.Certificate.SharedKeys.v29546,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove715)]⟩,
     ⟨(blockIndex 57), (blockIndex 75), ByShape.mark57, ByShape.mark75, ByShape.template65, [
       (EN.Certificate.SharedKeys.v20585,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove119),
       (EN.Certificate.SharedKeys.v29545,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove715)]⟩,
     ⟨(blockIndex 57), (blockIndex 76), ByShape.mark57, ByShape.mark76, ByShape.template65, [
       (EN.Certificate.SharedKeys.v20584,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove119),
       (EN.Certificate.SharedKeys.v29544,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove715)]⟩,
     ⟨(blockIndex 57), (blockIndex 77), ByShape.mark57, ByShape.mark77, ByShape.template65, [
       (EN.Certificate.SharedKeys.v20583,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove119),
       (EN.Certificate.SharedKeys.v29542,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove715)]⟩,
     ⟨(blockIndex 57), (blockIndex 78), ByShape.mark57, ByShape.mark78, ByShape.template66, [
       (EN.Certificate.SharedKeys.v07731,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove10)]⟩,
     ⟨(blockIndex 57), (blockIndex 79), ByShape.mark57, ByShape.mark79, ByShape.template67, [
       (EN.Certificate.SharedKeys.v24769,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove145),
       (EN.Certificate.SharedKeys.v33111,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove732)]⟩,
     ⟨(blockIndex 57), (blockIndex 80), ByShape.mark57, ByShape.mark80, ByShape.template66, [
       (EN.Certificate.SharedKeys.v07796,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove9)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives10112
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives10144


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 57), (blockIndex 81), ByShape.mark57, ByShape.mark81, ByShape.template67, [
      (EN.Certificate.SharedKeys.v24761,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove145),
      (EN.Certificate.SharedKeys.v33093,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove732)]⟩,
     ⟨(blockIndex 57), (blockIndex 82), ByShape.mark57, ByShape.mark82, ByShape.template66, [
       (EN.Certificate.SharedKeys.v07763,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove10)]⟩,
     ⟨(blockIndex 57), (blockIndex 83), ByShape.mark57, ByShape.mark83, ByShape.template67, [
       (EN.Certificate.SharedKeys.v24776,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove145),
       (EN.Certificate.SharedKeys.v33117,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove732)]⟩,
     ⟨(blockIndex 57), (blockIndex 84), ByShape.mark57, ByShape.mark84, ByShape.template66, [
       (EN.Certificate.SharedKeys.v07823,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove10)]⟩,
     ⟨(blockIndex 57), (blockIndex 85), ByShape.mark57, ByShape.mark85, ByShape.template67, [
       (EN.Certificate.SharedKeys.v24791,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove145),
       (EN.Certificate.SharedKeys.v33116,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove732)]⟩,
     ⟨(blockIndex 57), (blockIndex 86), ByShape.mark57, ByShape.mark86, ByShape.template66, [
       (EN.Certificate.SharedKeys.v07836,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove10)]⟩,
     ⟨(blockIndex 57), (blockIndex 87), ByShape.mark57, ByShape.mark87, ByShape.template67, [
       (EN.Certificate.SharedKeys.v24794,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove145),
       (EN.Certificate.SharedKeys.v33114,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove732)]⟩,
     ⟨(blockIndex 57), (blockIndex 88), ByShape.mark57, ByShape.mark88, ByShape.template66, [
       (EN.Certificate.SharedKeys.v07830,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 57), (blockIndex 89), ByShape.mark57, ByShape.mark89, ByShape.template67, [
       (EN.Certificate.SharedKeys.v24787,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove145),
       (EN.Certificate.SharedKeys.v33101,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove732)]⟩,
     ⟨(blockIndex 57), (blockIndex 90), ByShape.mark57, ByShape.mark90, ByShape.template67, [
       (EN.Certificate.SharedKeys.v24793,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove145),
       (EN.Certificate.SharedKeys.v33107,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove732)]⟩,
     ⟨(blockIndex 57), (blockIndex 91), ByShape.mark57, ByShape.mark91, ByShape.template68, [
       (EN.Certificate.SharedKeys.v24991,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove148),
       (EN.Certificate.SharedKeys.v35056,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove735)]⟩,
     ⟨(blockIndex 57), (blockIndex 92), ByShape.mark57, ByShape.mark92, ByShape.template68, [
       (EN.Certificate.SharedKeys.v24992,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove149),
       (EN.Certificate.SharedKeys.v35068,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove735)]⟩,
     ⟨(blockIndex 57), (blockIndex 93), ByShape.mark57, ByShape.mark93, ByShape.template68, [
       (EN.Certificate.SharedKeys.v25000,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove149),
       (EN.Certificate.SharedKeys.v35062,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove735)]⟩,
     ⟨(blockIndex 57), (blockIndex 94), ByShape.mark57, ByShape.mark94, ByShape.template68, [
       (EN.Certificate.SharedKeys.v24999,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove148),
       (EN.Certificate.SharedKeys.v35049,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove735)]⟩,
     ⟨(blockIndex 57), (blockIndex 95), ByShape.mark57, ByShape.mark95, ByShape.template68, [
       (EN.Certificate.SharedKeys.v25008,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove148),
       (EN.Certificate.SharedKeys.v35074,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove735)]⟩,
     ⟨(blockIndex 57), (blockIndex 96), ByShape.mark57, ByShape.mark96, ByShape.template68, [
       (EN.Certificate.SharedKeys.v25011,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove148),
       (EN.Certificate.SharedKeys.v35077,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove735)]⟩,
     ⟨(blockIndex 57), (blockIndex 97), ByShape.mark57, ByShape.mark97, ByShape.template68, [
       (EN.Certificate.SharedKeys.v25009,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove148),
       (EN.Certificate.SharedKeys.v35075,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove735)]⟩,
     ⟨(blockIndex 57), (blockIndex 98), ByShape.mark57, ByShape.mark98, ByShape.template68, [
       (EN.Certificate.SharedKeys.v25012,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove148),
       (EN.Certificate.SharedKeys.v35076,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove735)]⟩,
     ⟨(blockIndex 57), (blockIndex 99), ByShape.mark57, ByShape.mark99, ByShape.template69, [
       (EN.Certificate.SharedKeys.v27783,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove158),
       (EN.Certificate.SharedKeys.v35759,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove750)]⟩,
     ⟨(blockIndex 57), (blockIndex 100), ByShape.mark57, ByShape.mark100, ByShape.template69, [
       (EN.Certificate.SharedKeys.v27791,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove157),
       (EN.Certificate.SharedKeys.v35768,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove750)]⟩,
     ⟨(blockIndex 57), (blockIndex 101), ByShape.mark57, ByShape.mark101, ByShape.template69, [
       (EN.Certificate.SharedKeys.v27793,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove158),
       (EN.Certificate.SharedKeys.v35763,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove746)]⟩,
     ⟨(blockIndex 57), (blockIndex 102), ByShape.mark57, ByShape.mark102, ByShape.template69, [
       (EN.Certificate.SharedKeys.v27788,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove158),
       (EN.Certificate.SharedKeys.v35766,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove750)]⟩,
     ⟨(blockIndex 57), (blockIndex 103), ByShape.mark57, ByShape.mark103, ByShape.template69, [
       (EN.Certificate.SharedKeys.v27790,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove158),
       (EN.Certificate.SharedKeys.v35762,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove750)]⟩,
     ⟨(blockIndex 57), (blockIndex 104), ByShape.mark57, ByShape.mark104, ByShape.template69, [
       (EN.Certificate.SharedKeys.v27789,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove158),
       (EN.Certificate.SharedKeys.v35767,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove750)]⟩,
     ⟨(blockIndex 57), (blockIndex 105), ByShape.mark57, ByShape.mark105, ByShape.template69, [
       (EN.Certificate.SharedKeys.v27794,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove158),
       (EN.Certificate.SharedKeys.v35769,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove750)]⟩,
     ⟨(blockIndex 57), (blockIndex 106), ByShape.mark57, ByShape.mark106, ByShape.template69, [
       (EN.Certificate.SharedKeys.v27795,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove158),
       (EN.Certificate.SharedKeys.v35770,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove750)]⟩,
     ⟨(blockIndex 57), (blockIndex 107), ByShape.mark57, ByShape.mark107, ByShape.template70, [
       (EN.Certificate.SharedKeys.v27970,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove160),
       (EN.Certificate.SharedKeys.v35788,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove755)]⟩,
     ⟨(blockIndex 57), (blockIndex 108), ByShape.mark57, ByShape.mark108, ByShape.template70, [
       (EN.Certificate.SharedKeys.v27980,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove160),
       (EN.Certificate.SharedKeys.v35803,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove755)]⟩,
     ⟨(blockIndex 57), (blockIndex 109), ByShape.mark57, ByShape.mark109, ByShape.template70, [
       (EN.Certificate.SharedKeys.v28004,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove160),
       (EN.Certificate.SharedKeys.v35795,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove755)]⟩,
     ⟨(blockIndex 57), (blockIndex 110), ByShape.mark57, ByShape.mark110, ByShape.template70, [
       (EN.Certificate.SharedKeys.v27989,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove160),
       (EN.Certificate.SharedKeys.v35780,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove755)]⟩,
     ⟨(blockIndex 57), (blockIndex 111), ByShape.mark57, ByShape.mark111, ByShape.template70, [
       (EN.Certificate.SharedKeys.v28010,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove160),
       (EN.Certificate.SharedKeys.v35818,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove755)]⟩,
     ⟨(blockIndex 57), (blockIndex 112), ByShape.mark57, ByShape.mark112, ByShape.template70, [
       (EN.Certificate.SharedKeys.v28012,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove160),
       (EN.Certificate.SharedKeys.v35820,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove755)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives10144
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives10176


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 57), (blockIndex 113), ByShape.mark57, ByShape.mark113, ByShape.template70, [
      (EN.Certificate.SharedKeys.v28011,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove160),
      (EN.Certificate.SharedKeys.v35809,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove755)]⟩,
     ⟨(blockIndex 57), (blockIndex 114), ByShape.mark57, ByShape.mark114, ByShape.template70, [
       (EN.Certificate.SharedKeys.v28013,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove160),
       (EN.Certificate.SharedKeys.v35819,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove755)]⟩,
     ⟨(blockIndex 57), (blockIndex 115), ByShape.mark57, ByShape.mark115, ByShape.template70, [
       (EN.Certificate.SharedKeys.v28015,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove160),
       (EN.Certificate.SharedKeys.v35814,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove755)]⟩,
     ⟨(blockIndex 57), (blockIndex 116), ByShape.mark57, ByShape.mark116, ByShape.template71, [
       (EN.Certificate.SharedKeys.v25366,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove190),
       (EN.Certificate.SharedKeys.v35254,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove775)]⟩,
     ⟨(blockIndex 57), (blockIndex 117), ByShape.mark57, ByShape.mark117, ByShape.template71, [
       (EN.Certificate.SharedKeys.v25375,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove190),
       (EN.Certificate.SharedKeys.v35268,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove775)]⟩,
     ⟨(blockIndex 57), (blockIndex 118), ByShape.mark57, ByShape.mark118, ByShape.template71, [
       (EN.Certificate.SharedKeys.v25376,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove191),
       (EN.Certificate.SharedKeys.v35261,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove775)]⟩,
     ⟨(blockIndex 57), (blockIndex 119), ByShape.mark57, ByShape.mark119, ByShape.template71, [
       (EN.Certificate.SharedKeys.v25372,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove191),
       (EN.Certificate.SharedKeys.v35279,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove775)]⟩,
     ⟨(blockIndex 57), (blockIndex 120), ByShape.mark57, ByShape.mark120, ByShape.template71, [
       (EN.Certificate.SharedKeys.v25379,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove191),
       (EN.Certificate.SharedKeys.v35282,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove775)]⟩,
     ⟨(blockIndex 57), (blockIndex 121), ByShape.mark57, ByShape.mark121, ByShape.template71, [
       (EN.Certificate.SharedKeys.v25363,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove191),
       (EN.Certificate.SharedKeys.v35280,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove775)]⟩,
     ⟨(blockIndex 57), (blockIndex 122), ByShape.mark57, ByShape.mark122, ByShape.template71, [
       (EN.Certificate.SharedKeys.v25373,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove191),
       (EN.Certificate.SharedKeys.v35275,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove775)]⟩,
     ⟨(blockIndex 57), (blockIndex 123), ByShape.mark57, ByShape.mark123, ByShape.template71, [
       (EN.Certificate.SharedKeys.v25378,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove191),
       (EN.Certificate.SharedKeys.v35281,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove775)]⟩,
     ⟨(blockIndex 57), (blockIndex 124), ByShape.mark57, ByShape.mark124, ByShape.template72, [
       (EN.Certificate.SharedKeys.v25484,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove194),
       (EN.Certificate.SharedKeys.v35356,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove778)]⟩,
     ⟨(blockIndex 57), (blockIndex 125), ByShape.mark57, ByShape.mark125, ByShape.template72, [
       (EN.Certificate.SharedKeys.v25493,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove194),
       (EN.Certificate.SharedKeys.v35370,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove778)]⟩,
     ⟨(blockIndex 57), (blockIndex 126), ByShape.mark57, ByShape.mark126, ByShape.template72, [
       (EN.Certificate.SharedKeys.v25501,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove194),
       (EN.Certificate.SharedKeys.v35363,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove778)]⟩,
     ⟨(blockIndex 57), (blockIndex 127), ByShape.mark57, ByShape.mark127, ByShape.template72, [
       (EN.Certificate.SharedKeys.v25493,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove195),
       (EN.Certificate.SharedKeys.v35348,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove778)]⟩,
     ⟨(blockIndex 57), (blockIndex 128), ByShape.mark57, ByShape.mark128, ByShape.template72, [
       (EN.Certificate.SharedKeys.v25512,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove194),
       (EN.Certificate.SharedKeys.v35381,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove778)]⟩,
     ⟨(blockIndex 57), (blockIndex 129), ByShape.mark57, ByShape.mark129, ByShape.template72, [
       (EN.Certificate.SharedKeys.v25515,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove194),
       (EN.Certificate.SharedKeys.v35384,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove778)]⟩,
     ⟨(blockIndex 57), (blockIndex 130), ByShape.mark57, ByShape.mark130, ByShape.template72, [
       (EN.Certificate.SharedKeys.v25513,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove194),
       (EN.Certificate.SharedKeys.v35382,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove778)]⟩,
     ⟨(blockIndex 57), (blockIndex 131), ByShape.mark57, ByShape.mark131, ByShape.template72, [
       (EN.Certificate.SharedKeys.v25513,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove195),
       (EN.Certificate.SharedKeys.v35377,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove778)]⟩,
     ⟨(blockIndex 57), (blockIndex 132), ByShape.mark57, ByShape.mark132, ByShape.template72, [
       (EN.Certificate.SharedKeys.v25516,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove194),
       (EN.Certificate.SharedKeys.v35383,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove778)]⟩,
     ⟨(blockIndex 57), (blockIndex 133), ByShape.mark57, ByShape.mark133, ByShape.template73, [
       (EN.Certificate.SharedKeys.v29207,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v36002,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove787)]⟩,
     ⟨(blockIndex 57), (blockIndex 134), ByShape.mark57, ByShape.mark134, ByShape.template73, [
       (EN.Certificate.SharedKeys.v29217,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v36014,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove787)]⟩,
     ⟨(blockIndex 57), (blockIndex 135), ByShape.mark57, ByShape.mark135, ByShape.template73, [
       (EN.Certificate.SharedKeys.v29226,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v36008,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove787)]⟩,
     ⟨(blockIndex 57), (blockIndex 136), ByShape.mark57, ByShape.mark136, ByShape.template73, [
       (EN.Certificate.SharedKeys.v29241,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v36022,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove787)]⟩,
     ⟨(blockIndex 57), (blockIndex 137), ByShape.mark57, ByShape.mark137, ByShape.template73, [
       (EN.Certificate.SharedKeys.v29246,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v36026,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove787)]⟩,
     ⟨(blockIndex 57), (blockIndex 138), ByShape.mark57, ByShape.mark138, ByShape.template73, [
       (EN.Certificate.SharedKeys.v29245,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v36024,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove787)]⟩,
     ⟨(blockIndex 57), (blockIndex 139), ByShape.mark57, ByShape.mark139, ByShape.template73, [
       (EN.Certificate.SharedKeys.v29243,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v36023,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove787)]⟩,
     ⟨(blockIndex 57), (blockIndex 140), ByShape.mark57, ByShape.mark140, ByShape.template73, [
       (EN.Certificate.SharedKeys.v29242,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v36019,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove787)]⟩,
     ⟨(blockIndex 57), (blockIndex 141), ByShape.mark57, ByShape.mark141, ByShape.template73, [
       (EN.Certificate.SharedKeys.v29247,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v36025,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove787)]⟩,
     ⟨(blockIndex 57), (blockIndex 142), ByShape.mark57, ByShape.mark142, ByShape.template74, [
       (EN.Certificate.SharedKeys.v29496,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove208),
       (EN.Certificate.SharedKeys.v36049,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove792)]⟩,
     ⟨(blockIndex 57), (blockIndex 143), ByShape.mark57, ByShape.mark143, ByShape.template74, [
       (EN.Certificate.SharedKeys.v29517,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove208),
       (EN.Certificate.SharedKeys.v36066,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove792)]⟩,
     ⟨(blockIndex 57), (blockIndex 144), ByShape.mark57, ByShape.mark144, ByShape.template74, [
       (EN.Certificate.SharedKeys.v29526,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove208),
       (EN.Certificate.SharedKeys.v36057,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove792)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives10176
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives10208


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 57), (blockIndex 145), ByShape.mark57, ByShape.mark145, ByShape.template74, [
      (EN.Certificate.SharedKeys.v29507,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove208),
      (EN.Certificate.SharedKeys.v36040,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove792)]⟩,
     ⟨(blockIndex 57), (blockIndex 146), ByShape.mark57, ByShape.mark146, ByShape.template74, [
       (EN.Certificate.SharedKeys.v29541,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove208),
       (EN.Certificate.SharedKeys.v36087,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove792)]⟩,
     ⟨(blockIndex 57), (blockIndex 147), ByShape.mark57, ByShape.mark147, ByShape.template74, [
       (EN.Certificate.SharedKeys.v29546,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove208),
       (EN.Certificate.SharedKeys.v36089,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove792)]⟩,
     ⟨(blockIndex 57), (blockIndex 148), ByShape.mark57, ByShape.mark148, ByShape.template74, [
       (EN.Certificate.SharedKeys.v29545,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove208),
       (EN.Certificate.SharedKeys.v36078,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove792)]⟩,
     ⟨(blockIndex 57), (blockIndex 149), ByShape.mark57, ByShape.mark149, ByShape.template74, [
       (EN.Certificate.SharedKeys.v29543,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove208),
       (EN.Certificate.SharedKeys.v36088,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove792)]⟩,
     ⟨(blockIndex 57), (blockIndex 150), ByShape.mark57, ByShape.mark150, ByShape.template74, [
       (EN.Certificate.SharedKeys.v29542,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove208),
       (EN.Certificate.SharedKeys.v36073,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove792)]⟩,
     ⟨(blockIndex 57), (blockIndex 151), ByShape.mark57, ByShape.mark151, ByShape.template74, [
       (EN.Certificate.SharedKeys.v29547,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove208),
       (EN.Certificate.SharedKeys.v36083,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove792)]⟩,
     ⟨(blockIndex 57), (blockIndex 152), ByShape.mark57, ByShape.mark152, ByShape.template75, [
       (EN.Certificate.SharedKeys.v07732,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 57), (blockIndex 153), ByShape.mark57, ByShape.mark153, ByShape.template76, [
       (EN.Certificate.SharedKeys.v20042,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove259),
       (EN.Certificate.SharedKeys.v29721,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove856)]⟩,
     ⟨(blockIndex 57), (blockIndex 154), ByShape.mark57, ByShape.mark154, ByShape.template75, [
       (EN.Certificate.SharedKeys.v07797,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 57), (blockIndex 155), ByShape.mark57, ByShape.mark155, ByShape.template76, [
       (EN.Certificate.SharedKeys.v20048,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove259),
       (EN.Certificate.SharedKeys.v29728,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove856)]⟩,
     ⟨(blockIndex 57), (blockIndex 156), ByShape.mark57, ByShape.mark156, ByShape.template75, [
       (EN.Certificate.SharedKeys.v07764,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 57), (blockIndex 157), ByShape.mark57, ByShape.mark157, ByShape.template76, [
       (EN.Certificate.SharedKeys.v20036,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove259),
       (EN.Certificate.SharedKeys.v29704,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove856)]⟩,
     ⟨(blockIndex 57), (blockIndex 158), ByShape.mark57, ByShape.mark158, ByShape.template75, [
       (EN.Certificate.SharedKeys.v07824,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 57), (blockIndex 159), ByShape.mark57, ByShape.mark159, ByShape.template76, [
       (EN.Certificate.SharedKeys.v20053,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove259),
       (EN.Certificate.SharedKeys.v29739,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove856)]⟩,
     ⟨(blockIndex 57), (blockIndex 160), ByShape.mark57, ByShape.mark160, ByShape.template75, [
       (EN.Certificate.SharedKeys.v07837,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 57), (blockIndex 161), ByShape.mark57, ByShape.mark161, ByShape.template76, [
       (EN.Certificate.SharedKeys.v20055,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove259),
       (EN.Certificate.SharedKeys.v29742,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove856)]⟩,
     ⟨(blockIndex 57), (blockIndex 162), ByShape.mark57, ByShape.mark162, ByShape.template75, [
       (EN.Certificate.SharedKeys.v07831,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 57), (blockIndex 163), ByShape.mark57, ByShape.mark163, ByShape.template76, [
       (EN.Certificate.SharedKeys.v20054,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove259),
       (EN.Certificate.SharedKeys.v29740,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove856)]⟩,
     ⟨(blockIndex 57), (blockIndex 164), ByShape.mark57, ByShape.mark164, ByShape.template76, [
       (EN.Certificate.SharedKeys.v20056,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove259),
       (EN.Certificate.SharedKeys.v29741,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove856)]⟩,
     ⟨(blockIndex 57), (blockIndex 165), ByShape.mark57, ByShape.mark165, ByShape.template77, [
       (EN.Certificate.SharedKeys.v20286,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove262),
       (EN.Certificate.SharedKeys.v29834,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove858)]⟩,
     ⟨(blockIndex 57), (blockIndex 166), ByShape.mark57, ByShape.mark166, ByShape.template77, [
       (EN.Certificate.SharedKeys.v20298,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove262),
       (EN.Certificate.SharedKeys.v29841,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove858)]⟩,
     ⟨(blockIndex 57), (blockIndex 167), ByShape.mark57, ByShape.mark167, ByShape.template77, [
       (EN.Certificate.SharedKeys.v20279,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove262),
       (EN.Certificate.SharedKeys.v29826,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove859)]⟩,
     ⟨(blockIndex 57), (blockIndex 168), ByShape.mark57, ByShape.mark168, ByShape.template77, [
       (EN.Certificate.SharedKeys.v20292,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove262),
       (EN.Certificate.SharedKeys.v29825,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove858)]⟩,
     ⟨(blockIndex 57), (blockIndex 169), ByShape.mark57, ByShape.mark169, ByShape.template77, [
       (EN.Certificate.SharedKeys.v20303,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove262),
       (EN.Certificate.SharedKeys.v29845,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove858)]⟩,
     ⟨(blockIndex 57), (blockIndex 170), ByShape.mark57, ByShape.mark170, ByShape.template77, [
       (EN.Certificate.SharedKeys.v20305,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove262),
       (EN.Certificate.SharedKeys.v29850,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove858)]⟩,
     ⟨(blockIndex 57), (blockIndex 171), ByShape.mark57, ByShape.mark171, ByShape.template77, [
       (EN.Certificate.SharedKeys.v20304,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove262),
       (EN.Certificate.SharedKeys.v29847,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove858)]⟩,
     ⟨(blockIndex 57), (blockIndex 172), ByShape.mark57, ByShape.mark172, ByShape.template77, [
       (EN.Certificate.SharedKeys.v20306,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove262),
       (EN.Certificate.SharedKeys.v29848,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove858)]⟩,
     ⟨(blockIndex 57), (blockIndex 173), ByShape.mark57, ByShape.mark173, ByShape.template78, [
       (EN.Certificate.SharedKeys.v23692,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove269),
       (EN.Certificate.SharedKeys.v33522,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove871)]⟩,
     ⟨(blockIndex 57), (blockIndex 174), ByShape.mark57, ByShape.mark174, ByShape.template78, [
       (EN.Certificate.SharedKeys.v23706,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove269),
       (EN.Certificate.SharedKeys.v33549,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove871)]⟩,
     ⟨(blockIndex 57), (blockIndex 175), ByShape.mark57, ByShape.mark175, ByShape.template78, [
       (EN.Certificate.SharedKeys.v23699,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove269),
       (EN.Certificate.SharedKeys.v33532,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove871)]⟩,
     ⟨(blockIndex 57), (blockIndex 176), ByShape.mark57, ByShape.mark176, ByShape.template78, [
       (EN.Certificate.SharedKeys.v23712,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove269),
       (EN.Certificate.SharedKeys.v33556,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove871)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives10208
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives1024


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 6), (blockIndex 108), ByShape.mark6, ByShape.mark108, ByShape.template51, [
      (EN.Certificate.SharedKeys.v10444,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 6), (blockIndex 109), ByShape.mark6, ByShape.mark109, ByShape.template51, [
       (EN.Certificate.SharedKeys.v10458,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 6), (blockIndex 110), ByShape.mark6, ByShape.mark110, ByShape.template51, [
       (EN.Certificate.SharedKeys.v10451,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 6), (blockIndex 111), ByShape.mark6, ByShape.mark111, ByShape.template51, [
       (EN.Certificate.SharedKeys.v10430,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 6), (blockIndex 112), ByShape.mark6, ByShape.mark112, ByShape.template51, [
       (EN.Certificate.SharedKeys.v10437,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 6), (blockIndex 113), ByShape.mark6, ByShape.mark113, ByShape.template51, [
       (EN.Certificate.SharedKeys.v10423,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 6), (blockIndex 114), ByShape.mark6, ByShape.mark114, ByShape.template51, [
       (EN.Certificate.SharedKeys.v10472,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 6), (blockIndex 115), ByShape.mark6, ByShape.mark115, ByShape.template51, [
       (EN.Certificate.SharedKeys.v10465,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 6), (blockIndex 116), ByShape.mark6, ByShape.mark116, ByShape.template79, [
       (EN.Certificate.SharedKeys.v12520,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 6), (blockIndex 117), ByShape.mark6, ByShape.mark117, ByShape.template79, [
       (EN.Certificate.SharedKeys.v12527,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 6), (blockIndex 118), ByShape.mark6, ByShape.mark118, ByShape.template79, [
       (EN.Certificate.SharedKeys.v12534,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 6), (blockIndex 119), ByShape.mark6, ByShape.mark119, ByShape.template79, [
       (EN.Certificate.SharedKeys.v12526,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 6), (blockIndex 120), ByShape.mark6, ByShape.mark120, ByShape.template79, [
       (EN.Certificate.SharedKeys.v12533,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 6), (blockIndex 121), ByShape.mark6, ByShape.mark121, ByShape.template79, [
       (EN.Certificate.SharedKeys.v12537,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove23)]⟩,
     ⟨(blockIndex 6), (blockIndex 122), ByShape.mark6, ByShape.mark122, ByShape.template79, [
       (EN.Certificate.SharedKeys.v12544,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 6), (blockIndex 123), ByShape.mark6, ByShape.mark123, ByShape.template79, [
       (EN.Certificate.SharedKeys.v12543,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 6), (blockIndex 124), ByShape.mark6, ByShape.mark124, ByShape.template80, [
       (EN.Certificate.SharedKeys.v12835,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 6), (blockIndex 125), ByShape.mark6, ByShape.mark125, ByShape.template80, [
       (EN.Certificate.SharedKeys.v12842,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 6), (blockIndex 126), ByShape.mark6, ByShape.mark126, ByShape.template80, [
       (EN.Certificate.SharedKeys.v12848,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 6), (blockIndex 127), ByShape.mark6, ByShape.mark127, ByShape.template80, [
       (EN.Certificate.SharedKeys.v12842,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove25)]⟩,
     ⟨(blockIndex 6), (blockIndex 128), ByShape.mark6, ByShape.mark128, ByShape.template80, [
       (EN.Certificate.SharedKeys.v12854,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 6), (blockIndex 129), ByShape.mark6, ByShape.mark129, ByShape.template80, [
       (EN.Certificate.SharedKeys.v12860,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 6), (blockIndex 130), ByShape.mark6, ByShape.mark130, ByShape.template80, [
       (EN.Certificate.SharedKeys.v12867,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 6), (blockIndex 131), ByShape.mark6, ByShape.mark131, ByShape.template80, [
       (EN.Certificate.SharedKeys.v12867,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove25)]⟩,
     ⟨(blockIndex 6), (blockIndex 132), ByShape.mark6, ByShape.mark132, ByShape.template80, [
       (EN.Certificate.SharedKeys.v12873,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 6), (blockIndex 133), ByShape.mark6, ByShape.mark133, ByShape.template81, [
       (EN.Certificate.SharedKeys.v12834,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 6), (blockIndex 134), ByShape.mark6, ByShape.mark134, ByShape.template81, [
       (EN.Certificate.SharedKeys.v12853,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 6), (blockIndex 135), ByShape.mark6, ByShape.mark135, ByShape.template81, [
       (EN.Certificate.SharedKeys.v12859,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 6), (blockIndex 136), ByShape.mark6, ByShape.mark136, ByShape.template81, [
       (EN.Certificate.SharedKeys.v12841,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 6), (blockIndex 137), ByShape.mark6, ByShape.mark137, ByShape.template81, [
       (EN.Certificate.SharedKeys.v12847,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 6), (blockIndex 138), ByShape.mark6, ByShape.mark138, ByShape.template81, [
       (EN.Certificate.SharedKeys.v12841,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove27)]⟩,
     ⟨(blockIndex 6), (blockIndex 139), ByShape.mark6, ByShape.mark139, ByShape.template81, [
       (EN.Certificate.SharedKeys.v12866,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove26)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives1024
end
end

section
section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives10240


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 57), (blockIndex 177), ByShape.mark57, ByShape.mark177, ByShape.template78, [
      (EN.Certificate.SharedKeys.v23714,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove269),
      (EN.Certificate.SharedKeys.v33562,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove871)]⟩,
     ⟨(blockIndex 57), (blockIndex 178), ByShape.mark57, ByShape.mark178, ByShape.template78, [
       (EN.Certificate.SharedKeys.v23715,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove269),
       (EN.Certificate.SharedKeys.v33559,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove871)]⟩,
     ⟨(blockIndex 57), (blockIndex 179), ByShape.mark57, ByShape.mark179, ByShape.template78, [
       (EN.Certificate.SharedKeys.v23713,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove269),
       (EN.Certificate.SharedKeys.v33558,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove871)]⟩,
     ⟨(blockIndex 57), (blockIndex 180), ByShape.mark57, ByShape.mark180, ByShape.template78, [
       (EN.Certificate.SharedKeys.v23716,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove269),
       (EN.Certificate.SharedKeys.v33560,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove871)]⟩,
     ⟨(blockIndex 57), (blockIndex 181), ByShape.mark57, ByShape.mark181, ByShape.template82, [
       (EN.Certificate.SharedKeys.v23840,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove273),
       (EN.Certificate.SharedKeys.v33678,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove874)]⟩,
     ⟨(blockIndex 57), (blockIndex 182), ByShape.mark57, ByShape.mark182, ByShape.template82, [
       (EN.Certificate.SharedKeys.v23854,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove273),
       (EN.Certificate.SharedKeys.v33705,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove874)]⟩,
     ⟨(blockIndex 57), (blockIndex 183), ByShape.mark57, ByShape.mark183, ByShape.template82, [
       (EN.Certificate.SharedKeys.v23847,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove273),
       (EN.Certificate.SharedKeys.v33688,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove874)]⟩,
     ⟨(blockIndex 57), (blockIndex 184), ByShape.mark57, ByShape.mark184, ByShape.template82, [
       (EN.Certificate.SharedKeys.v23847,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove274),
       (EN.Certificate.SharedKeys.v33667,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove874)]⟩,
     ⟨(blockIndex 57), (blockIndex 185), ByShape.mark57, ByShape.mark185, ByShape.template82, [
       (EN.Certificate.SharedKeys.v23859,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove273),
       (EN.Certificate.SharedKeys.v33712,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove874)]⟩,
     ⟨(blockIndex 57), (blockIndex 186), ByShape.mark57, ByShape.mark186, ByShape.template82, [
       (EN.Certificate.SharedKeys.v23861,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove273),
       (EN.Certificate.SharedKeys.v33718,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove874)]⟩,
     ⟨(blockIndex 57), (blockIndex 187), ByShape.mark57, ByShape.mark187, ByShape.template82, [
       (EN.Certificate.SharedKeys.v23861,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove274),
       (EN.Certificate.SharedKeys.v33715,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove874)]⟩,
     ⟨(blockIndex 57), (blockIndex 188), ByShape.mark57, ByShape.mark188, ByShape.template82, [
       (EN.Certificate.SharedKeys.v23860,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove273),
       (EN.Certificate.SharedKeys.v33714,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove874)]⟩,
     ⟨(blockIndex 57), (blockIndex 189), ByShape.mark57, ByShape.mark189, ByShape.template82, [
       (EN.Certificate.SharedKeys.v23862,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove273),
       (EN.Certificate.SharedKeys.v33716,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove874)]⟩,
     ⟨(blockIndex 57), (blockIndex 190), ByShape.mark57, ByShape.mark190, ByShape.template83, [
       (EN.Certificate.SharedKeys.v20467,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove295),
       (EN.Certificate.SharedKeys.v30002,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove898)]⟩,
     ⟨(blockIndex 57), (blockIndex 191), ByShape.mark57, ByShape.mark191, ByShape.template83, [
       (EN.Certificate.SharedKeys.v20468,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove295),
       (EN.Certificate.SharedKeys.v30011,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove899)]⟩,
     ⟨(blockIndex 57), (blockIndex 192), ByShape.mark57, ByShape.mark192, ByShape.template83, [
       (EN.Certificate.SharedKeys.v20466,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove295),
       (EN.Certificate.SharedKeys.v29993,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove898)]⟩,
     ⟨(blockIndex 57), (blockIndex 193), ByShape.mark57, ByShape.mark193, ByShape.template83, [
       (EN.Certificate.SharedKeys.v20463,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove295),
       (EN.Certificate.SharedKeys.v30008,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove899)]⟩,
     ⟨(blockIndex 57), (blockIndex 194), ByShape.mark57, ByShape.mark194, ByShape.template83, [
       (EN.Certificate.SharedKeys.v20469,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove295),
       (EN.Certificate.SharedKeys.v30013,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove899)]⟩,
     ⟨(blockIndex 57), (blockIndex 195), ByShape.mark57, ByShape.mark195, ByShape.template83, [
       (EN.Certificate.SharedKeys.v20465,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove295),
       (EN.Certificate.SharedKeys.v30009,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove899)]⟩,
     ⟨(blockIndex 57), (blockIndex 196), ByShape.mark57, ByShape.mark196, ByShape.template83, [
       (EN.Certificate.SharedKeys.v20464,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove295),
       (EN.Certificate.SharedKeys.v29990,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove899)]⟩,
     ⟨(blockIndex 57), (blockIndex 197), ByShape.mark57, ByShape.mark197, ByShape.template83, [
       (EN.Certificate.SharedKeys.v20470,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove295),
       (EN.Certificate.SharedKeys.v30012,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove899)]⟩,
     ⟨(blockIndex 57), (blockIndex 198), ByShape.mark57, ByShape.mark198, ByShape.template52, [
       (EN.Certificate.SharedKeys.v20699,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove299),
       (EN.Certificate.SharedKeys.v30094,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove901)]⟩,
     ⟨(blockIndex 57), (blockIndex 199), ByShape.mark57, ByShape.mark199, ByShape.template52, [
       (EN.Certificate.SharedKeys.v20706,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove299),
       (EN.Certificate.SharedKeys.v30111,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove901)]⟩,
     ⟨(blockIndex 57), (blockIndex 200), ByShape.mark57, ByShape.mark200, ByShape.template52, [
       (EN.Certificate.SharedKeys.v20693,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove299),
       (EN.Certificate.SharedKeys.v30084,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove901)]⟩,
     ⟨(blockIndex 57), (blockIndex 201), ByShape.mark57, ByShape.mark201, ByShape.template52, [
       (EN.Certificate.SharedKeys.v20700,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove301),
       (EN.Certificate.SharedKeys.v30073,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove901)]⟩,
     ⟨(blockIndex 57), (blockIndex 202), ByShape.mark57, ByShape.mark202, ByShape.template52, [
       (EN.Certificate.SharedKeys.v20710,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove299),
       (EN.Certificate.SharedKeys.v30124,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove901)]⟩,
     ⟨(blockIndex 57), (blockIndex 203), ByShape.mark57, ByShape.mark203, ByShape.template52, [
       (EN.Certificate.SharedKeys.v20713,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove299),
       (EN.Certificate.SharedKeys.v30129,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove901)]⟩,
     ⟨(blockIndex 57), (blockIndex 204), ByShape.mark57, ByShape.mark204, ByShape.template52, [
       (EN.Certificate.SharedKeys.v20712,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove299),
       (EN.Certificate.SharedKeys.v30126,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove901)]⟩,
     ⟨(blockIndex 57), (blockIndex 205), ByShape.mark57, ByShape.mark205, ByShape.template52, [
       (EN.Certificate.SharedKeys.v20711,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove299),
       (EN.Certificate.SharedKeys.v30118,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove901)]⟩,
     ⟨(blockIndex 57), (blockIndex 206), ByShape.mark57, ByShape.mark206, ByShape.template52, [
       (EN.Certificate.SharedKeys.v20714,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove299),
       (EN.Certificate.SharedKeys.v30127,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove901)]⟩,
     ⟨(blockIndex 57), (blockIndex 207), ByShape.mark57, ByShape.mark207, ByShape.template53, [
       (EN.Certificate.SharedKeys.v23959,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove309),
       (EN.Certificate.SharedKeys.v34031,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove912)]⟩,
     ⟨(blockIndex 57), (blockIndex 208), ByShape.mark57, ByShape.mark208, ByShape.template53, [
       (EN.Certificate.SharedKeys.v23961,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove311),
       (EN.Certificate.SharedKeys.v34061,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove912)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives10240
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives10272


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 57), (blockIndex 209), ByShape.mark57, ByShape.mark209, ByShape.template53, [
      (EN.Certificate.SharedKeys.v23960,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove311),
      (EN.Certificate.SharedKeys.v34042,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove912)]⟩,
     ⟨(blockIndex 57), (blockIndex 210), ByShape.mark57, ByShape.mark210, ByShape.template53, [
       (EN.Certificate.SharedKeys.v23956,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove311),
       (EN.Certificate.SharedKeys.v34076,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove912)]⟩,
     ⟨(blockIndex 57), (blockIndex 211), ByShape.mark57, ByShape.mark211, ByShape.template53, [
       (EN.Certificate.SharedKeys.v23962,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove311),
       (EN.Certificate.SharedKeys.v34082,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove912)]⟩,
     ⟨(blockIndex 57), (blockIndex 212), ByShape.mark57, ByShape.mark212, ByShape.template53, [
       (EN.Certificate.SharedKeys.v23963,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove311),
       (EN.Certificate.SharedKeys.v34079,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove912)]⟩,
     ⟨(blockIndex 57), (blockIndex 213), ByShape.mark57, ByShape.mark213, ByShape.template53, [
       (EN.Certificate.SharedKeys.v23958,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove311),
       (EN.Certificate.SharedKeys.v34078,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove912)]⟩,
     ⟨(blockIndex 57), (blockIndex 214), ByShape.mark57, ByShape.mark214, ByShape.template53, [
       (EN.Certificate.SharedKeys.v23957,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove311),
       (EN.Certificate.SharedKeys.v34069,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove912)]⟩,
     ⟨(blockIndex 57), (blockIndex 215), ByShape.mark57, ByShape.mark215, ByShape.template53, [
       (EN.Certificate.SharedKeys.v23964,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove311),
       (EN.Certificate.SharedKeys.v34080,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove912)]⟩,
     ⟨(blockIndex 57), (blockIndex 216), ByShape.mark57, ByShape.mark216, ByShape.template54, [
       (EN.Certificate.SharedKeys.v24020,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v34213,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove914)]⟩,
     ⟨(blockIndex 57), (blockIndex 217), ByShape.mark57, ByShape.mark217, ByShape.template54, [
       (EN.Certificate.SharedKeys.v24034,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v34243,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove914)]⟩,
     ⟨(blockIndex 57), (blockIndex 218), ByShape.mark57, ByShape.mark218, ByShape.template54, [
       (EN.Certificate.SharedKeys.v24028,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v34224,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove914)]⟩,
     ⟨(blockIndex 57), (blockIndex 219), ByShape.mark57, ByShape.mark219, ByShape.template54, [
       (EN.Certificate.SharedKeys.v24021,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove317),
       (EN.Certificate.SharedKeys.v34201,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove914)]⟩,
     ⟨(blockIndex 57), (blockIndex 220), ByShape.mark57, ByShape.mark220, ByShape.template54, [
       (EN.Certificate.SharedKeys.v24039,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v34258,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove914)]⟩,
     ⟨(blockIndex 57), (blockIndex 221), ByShape.mark57, ByShape.mark221, ByShape.template54, [
       (EN.Certificate.SharedKeys.v24043,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v34264,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove914)]⟩,
     ⟨(blockIndex 57), (blockIndex 222), ByShape.mark57, ByShape.mark222, ByShape.template54, [
       (EN.Certificate.SharedKeys.v24042,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v34261,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove914)]⟩,
     ⟨(blockIndex 57), (blockIndex 223), ByShape.mark57, ByShape.mark223, ByShape.template54, [
       (EN.Certificate.SharedKeys.v24041,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v34260,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove914)]⟩,
     ⟨(blockIndex 57), (blockIndex 224), ByShape.mark57, ByShape.mark224, ByShape.template54, [
       (EN.Certificate.SharedKeys.v24040,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v34251,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove914)]⟩,
     ⟨(blockIndex 57), (blockIndex 225), ByShape.mark57, ByShape.mark225, ByShape.template54, [
       (EN.Certificate.SharedKeys.v24044,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v34262,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove914)]⟩,
     ⟨(blockIndex 57), (blockIndex 226), ByShape.mark57, ByShape.mark226, ByShape.template55, [
       (EN.Certificate.SharedKeys.v29721,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove386),
       (EN.Certificate.SharedKeys.v36145,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove987)]⟩,
     ⟨(blockIndex 57), (blockIndex 227), ByShape.mark57, ByShape.mark227, ByShape.template55, [
       (EN.Certificate.SharedKeys.v29713,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove386),
       (EN.Certificate.SharedKeys.v36150,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove989)]⟩,
     ⟨(blockIndex 57), (blockIndex 228), ByShape.mark57, ByShape.mark228, ByShape.template55, [
       (EN.Certificate.SharedKeys.v29704,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove386),
       (EN.Certificate.SharedKeys.v36143,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove989)]⟩,
     ⟨(blockIndex 57), (blockIndex 229), ByShape.mark57, ByShape.mark229, ByShape.template55, [
       (EN.Certificate.SharedKeys.v29739,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove386),
       (EN.Certificate.SharedKeys.v36154,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove989)]⟩,
     ⟨(blockIndex 57), (blockIndex 230), ByShape.mark57, ByShape.mark230, ByShape.template55, [
       (EN.Certificate.SharedKeys.v29742,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove386),
       (EN.Certificate.SharedKeys.v36158,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove989)]⟩,
     ⟨(blockIndex 57), (blockIndex 231), ByShape.mark57, ByShape.mark231, ByShape.template55, [
       (EN.Certificate.SharedKeys.v29734,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove386),
       (EN.Certificate.SharedKeys.v36155,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove989)]⟩,
     ⟨(blockIndex 57), (blockIndex 232), ByShape.mark57, ByShape.mark232, ByShape.template55, [
       (EN.Certificate.SharedKeys.v29743,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove386),
       (EN.Certificate.SharedKeys.v36157,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove989)]⟩,
     ⟨(blockIndex 57), (blockIndex 233), ByShape.mark57, ByShape.mark233, ByShape.template55, [
       (EN.Certificate.SharedKeys.v29741,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove386),
       (EN.Certificate.SharedKeys.v36156,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove989)]⟩,
     ⟨(blockIndex 57), (blockIndex 234), ByShape.mark57, ByShape.mark234, ByShape.template56, [
       (EN.Certificate.SharedKeys.v29834,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove389),
       (EN.Certificate.SharedKeys.v36179,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove992)]⟩,
     ⟨(blockIndex 57), (blockIndex 235), ByShape.mark57, ByShape.mark235, ByShape.template56, [
       (EN.Certificate.SharedKeys.v29835,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove390),
       (EN.Certificate.SharedKeys.v36194,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove992)]⟩,
     ⟨(blockIndex 57), (blockIndex 236), ByShape.mark57, ByShape.mark236, ByShape.template56, [
       (EN.Certificate.SharedKeys.v29826,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove390),
       (EN.Certificate.SharedKeys.v36186,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove992)]⟩,
     ⟨(blockIndex 57), (blockIndex 237), ByShape.mark57, ByShape.mark237, ByShape.template56, [
       (EN.Certificate.SharedKeys.v29825,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove389),
       (EN.Certificate.SharedKeys.v36171,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove992)]⟩,
     ⟨(blockIndex 57), (blockIndex 238), ByShape.mark57, ByShape.mark238, ByShape.template56, [
       (EN.Certificate.SharedKeys.v29845,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove389),
       (EN.Certificate.SharedKeys.v36209,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove992)]⟩,
     ⟨(blockIndex 57), (blockIndex 239), ByShape.mark57, ByShape.mark239, ByShape.template56, [
       (EN.Certificate.SharedKeys.v29850,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove389),
       (EN.Certificate.SharedKeys.v36211,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove992)]⟩,
     ⟨(blockIndex 57), (blockIndex 240), ByShape.mark57, ByShape.mark240, ByShape.template56, [
       (EN.Certificate.SharedKeys.v29846,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove390),
       (EN.Certificate.SharedKeys.v36210,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove992)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives10272
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives10304


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 57), (blockIndex 241), ByShape.mark57, ByShape.mark241, ByShape.template56, [
      (EN.Certificate.SharedKeys.v29849,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove389),
      (EN.Certificate.SharedKeys.v36205,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove992)]⟩,
     ⟨(blockIndex 57), (blockIndex 242), ByShape.mark57, ByShape.mark242, ByShape.template56, [
       (EN.Certificate.SharedKeys.v29848,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove389),
       (EN.Certificate.SharedKeys.v36200,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove992)]⟩,
     ⟨(blockIndex 57), (blockIndex 243), ByShape.mark57, ByShape.mark243, ByShape.template57, [
       (EN.Certificate.SharedKeys.v33522,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove397),
       (EN.Certificate.SharedKeys.v36391,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1003)]⟩,
     ⟨(blockIndex 57), (blockIndex 244), ByShape.mark57, ByShape.mark244, ByShape.template57, [
       (EN.Certificate.SharedKeys.v33541,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove397),
       (EN.Certificate.SharedKeys.v36405,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1003)]⟩,
     ⟨(blockIndex 57), (blockIndex 245), ByShape.mark57, ByShape.mark245, ByShape.template57, [
       (EN.Certificate.SharedKeys.v33532,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove397),
       (EN.Certificate.SharedKeys.v36398,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1003)]⟩,
     ⟨(blockIndex 57), (blockIndex 246), ByShape.mark57, ByShape.mark246, ByShape.template57, [
       (EN.Certificate.SharedKeys.v33556,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove397),
       (EN.Certificate.SharedKeys.v36409,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1003)]⟩,
     ⟨(blockIndex 57), (blockIndex 247), ByShape.mark57, ByShape.mark247, ByShape.template57, [
       (EN.Certificate.SharedKeys.v33562,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove397),
       (EN.Certificate.SharedKeys.v36411,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1003)]⟩,
     ⟨(blockIndex 57), (blockIndex 248), ByShape.mark57, ByShape.mark248, ByShape.template57, [
       (EN.Certificate.SharedKeys.v33559,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove397),
       (EN.Certificate.SharedKeys.v36391,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1005)]⟩,
     ⟨(blockIndex 57), (blockIndex 249), ByShape.mark57, ByShape.mark249, ByShape.template57, [
       (EN.Certificate.SharedKeys.v33557,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove397),
       (EN.Certificate.SharedKeys.v36410,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1003)]⟩,
     ⟨(blockIndex 57), (blockIndex 250), ByShape.mark57, ByShape.mark250, ByShape.template57, [
       (EN.Certificate.SharedKeys.v33561,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove397),
       (EN.Certificate.SharedKeys.v36405,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1005)]⟩,
     ⟨(blockIndex 57), (blockIndex 251), ByShape.mark57, ByShape.mark251, ByShape.template57, [
       (EN.Certificate.SharedKeys.v33560,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove397),
       (EN.Certificate.SharedKeys.v36398,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1005)]⟩,
     ⟨(blockIndex 57), (blockIndex 252), ByShape.mark57, ByShape.mark252, ByShape.template58, [
       (EN.Certificate.SharedKeys.v33678,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove400),
       (EN.Certificate.SharedKeys.v36429,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1008)]⟩,
     ⟨(blockIndex 57), (blockIndex 253), ByShape.mark57, ByShape.mark253, ByShape.template58, [
       (EN.Certificate.SharedKeys.v33697,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove400),
       (EN.Certificate.SharedKeys.v36443,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1008)]⟩,
     ⟨(blockIndex 57), (blockIndex 254), ByShape.mark57, ByShape.mark254, ByShape.template58, [
       (EN.Certificate.SharedKeys.v33688,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove400),
       (EN.Certificate.SharedKeys.v36436,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1008)]⟩,
     ⟨(blockIndex 57), (blockIndex 255), ByShape.mark57, ByShape.mark255, ByShape.template58, [
       (EN.Certificate.SharedKeys.v33667,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove400),
       (EN.Certificate.SharedKeys.v36420,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1008)]⟩,
     ⟨(blockIndex 57), (blockIndex 256), ByShape.mark57, ByShape.mark256, ByShape.template58, [
       (EN.Certificate.SharedKeys.v33712,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove400),
       (EN.Certificate.SharedKeys.v36447,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1008)]⟩,
     ⟨(blockIndex 57), (blockIndex 257), ByShape.mark57, ByShape.mark257, ByShape.template58, [
       (EN.Certificate.SharedKeys.v33718,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove400),
       (EN.Certificate.SharedKeys.v36449,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1008)]⟩,
     ⟨(blockIndex 57), (blockIndex 258), ByShape.mark57, ByShape.mark258, ByShape.template58, [
       (EN.Certificate.SharedKeys.v33715,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove400),
       (EN.Certificate.SharedKeys.v36429,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1010)]⟩,
     ⟨(blockIndex 57), (blockIndex 259), ByShape.mark57, ByShape.mark259, ByShape.template58, [
       (EN.Certificate.SharedKeys.v33713,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove400),
       (EN.Certificate.SharedKeys.v36448,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1008)]⟩,
     ⟨(blockIndex 57), (blockIndex 260), ByShape.mark57, ByShape.mark260, ByShape.template58, [
       (EN.Certificate.SharedKeys.v33717,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove400),
       (EN.Certificate.SharedKeys.v36443,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1010)]⟩,
     ⟨(blockIndex 57), (blockIndex 261), ByShape.mark57, ByShape.mark261, ByShape.template58, [
       (EN.Certificate.SharedKeys.v33716,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove400),
       (EN.Certificate.SharedKeys.v36436,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1010)]⟩,
     ⟨(blockIndex 57), (blockIndex 262), ByShape.mark57, ByShape.mark262, ByShape.template59, [
       (EN.Certificate.SharedKeys.v30002,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove421),
       (EN.Certificate.SharedKeys.v36257,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1039)]⟩,
     ⟨(blockIndex 57), (blockIndex 263), ByShape.mark57, ByShape.mark263, ByShape.template59, [
       (EN.Certificate.SharedKeys.v30010,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove421),
       (EN.Certificate.SharedKeys.v36263,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1041)]⟩,
     ⟨(blockIndex 57), (blockIndex 264), ByShape.mark57, ByShape.mark264, ByShape.template59, [
       (EN.Certificate.SharedKeys.v29993,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove421),
       (EN.Certificate.SharedKeys.v36255,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1041)]⟩,
     ⟨(blockIndex 57), (blockIndex 265), ByShape.mark57, ByShape.mark265, ByShape.template59, [
       (EN.Certificate.SharedKeys.v30008,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove422),
       (EN.Certificate.SharedKeys.v36271,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1041)]⟩,
     ⟨(blockIndex 57), (blockIndex 266), ByShape.mark57, ByShape.mark266, ByShape.template59, [
       (EN.Certificate.SharedKeys.v30013,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove422),
       (EN.Certificate.SharedKeys.v36275,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1041)]⟩,
     ⟨(blockIndex 57), (blockIndex 267), ByShape.mark57, ByShape.mark267, ByShape.template59, [
       (EN.Certificate.SharedKeys.v30000,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove422),
       (EN.Certificate.SharedKeys.v36272,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1041)]⟩,
     ⟨(blockIndex 57), (blockIndex 268), ByShape.mark57, ByShape.mark268, ByShape.template59, [
       (EN.Certificate.SharedKeys.v29990,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove422),
       (EN.Certificate.SharedKeys.v36268,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1041)]⟩,
     ⟨(blockIndex 57), (blockIndex 269), ByShape.mark57, ByShape.mark269, ByShape.template59, [
       (EN.Certificate.SharedKeys.v30014,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove422),
       (EN.Certificate.SharedKeys.v36274,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1041)]⟩,
     ⟨(blockIndex 57), (blockIndex 270), ByShape.mark57, ByShape.mark270, ByShape.template59, [
       (EN.Certificate.SharedKeys.v30012,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove422),
       (EN.Certificate.SharedKeys.v36273,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1041)]⟩,
     ⟨(blockIndex 57), (blockIndex 271), ByShape.mark57, ByShape.mark271, ByShape.template60, [
       (EN.Certificate.SharedKeys.v30094,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove424),
       (EN.Certificate.SharedKeys.v36298,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1044)]⟩,
     ⟨(blockIndex 57), (blockIndex 272), ByShape.mark57, ByShape.mark272, ByShape.template60, [
       (EN.Certificate.SharedKeys.v30103,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove424),
       (EN.Certificate.SharedKeys.v36315,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1044)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives10304
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives10336


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 57), (blockIndex 273), ByShape.mark57, ByShape.mark273, ByShape.template60, [
      (EN.Certificate.SharedKeys.v30084,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove424),
      (EN.Certificate.SharedKeys.v36306,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1044)]⟩,
     ⟨(blockIndex 57), (blockIndex 274), ByShape.mark57, ByShape.mark274, ByShape.template60, [
       (EN.Certificate.SharedKeys.v30073,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove424),
       (EN.Certificate.SharedKeys.v36289,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1044)]⟩,
     ⟨(blockIndex 57), (blockIndex 275), ByShape.mark57, ByShape.mark275, ByShape.template60, [
       (EN.Certificate.SharedKeys.v30124,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove424),
       (EN.Certificate.SharedKeys.v36336,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1044)]⟩,
     ⟨(blockIndex 57), (blockIndex 276), ByShape.mark57, ByShape.mark276, ByShape.template60, [
       (EN.Certificate.SharedKeys.v30129,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove424),
       (EN.Certificate.SharedKeys.v36338,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1044)]⟩,
     ⟨(blockIndex 57), (blockIndex 277), ByShape.mark57, ByShape.mark277, ByShape.template60, [
       (EN.Certificate.SharedKeys.v30125,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove424),
       (EN.Certificate.SharedKeys.v36337,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1044)]⟩,
     ⟨(blockIndex 57), (blockIndex 278), ByShape.mark57, ByShape.mark278, ByShape.template60, [
       (EN.Certificate.SharedKeys.v30118,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove424),
       (EN.Certificate.SharedKeys.v36322,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1044)]⟩,
     ⟨(blockIndex 57), (blockIndex 279), ByShape.mark57, ByShape.mark279, ByShape.template60, [
       (EN.Certificate.SharedKeys.v30128,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove424),
       (EN.Certificate.SharedKeys.v36332,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1044)]⟩,
     ⟨(blockIndex 57), (blockIndex 280), ByShape.mark57, ByShape.mark280, ByShape.template60, [
       (EN.Certificate.SharedKeys.v30127,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove424),
       (EN.Certificate.SharedKeys.v36327,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1044)]⟩,
     ⟨(blockIndex 57), (blockIndex 281), ByShape.mark57, ByShape.mark281, ByShape.template61, [
       (EN.Certificate.SharedKeys.v34031,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove435),
       (EN.Certificate.SharedKeys.v36494,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1054)]⟩,
     ⟨(blockIndex 57), (blockIndex 282), ByShape.mark57, ByShape.mark282, ByShape.template61, [
       (EN.Certificate.SharedKeys.v34052,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove435),
       (EN.Certificate.SharedKeys.v36504,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1054)]⟩,
     ⟨(blockIndex 57), (blockIndex 283), ByShape.mark57, ByShape.mark283, ByShape.template61, [
       (EN.Certificate.SharedKeys.v34042,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove435),
       (EN.Certificate.SharedKeys.v36499,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1054)]⟩,
     ⟨(blockIndex 57), (blockIndex 284), ByShape.mark57, ByShape.mark284, ByShape.template61, [
       (EN.Certificate.SharedKeys.v34076,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove435),
       (EN.Certificate.SharedKeys.v36508,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1054)]⟩,
     ⟨(blockIndex 57), (blockIndex 285), ByShape.mark57, ByShape.mark285, ByShape.template61, [
       (EN.Certificate.SharedKeys.v34082,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove435),
       (EN.Certificate.SharedKeys.v36510,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1054)]⟩,
     ⟨(blockIndex 57), (blockIndex 286), ByShape.mark57, ByShape.mark286, ByShape.template61, [
       (EN.Certificate.SharedKeys.v34079,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove435),
       (EN.Certificate.SharedKeys.v36470,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1054)]⟩,
     ⟨(blockIndex 57), (blockIndex 287), ByShape.mark57, ByShape.mark287, ByShape.template61, [
       (EN.Certificate.SharedKeys.v34077,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove435),
       (EN.Certificate.SharedKeys.v36509,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1054)]⟩,
     ⟨(blockIndex 57), (blockIndex 288), ByShape.mark57, ByShape.mark288, ByShape.template61, [
       (EN.Certificate.SharedKeys.v34069,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove435),
       (EN.Certificate.SharedKeys.v36461,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1054)]⟩,
     ⟨(blockIndex 57), (blockIndex 289), ByShape.mark57, ByShape.mark289, ByShape.template61, [
       (EN.Certificate.SharedKeys.v34081,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove435),
       (EN.Certificate.SharedKeys.v36487,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1054)]⟩,
     ⟨(blockIndex 57), (blockIndex 290), ByShape.mark57, ByShape.mark290, ByShape.template61, [
       (EN.Certificate.SharedKeys.v34080,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove435),
       (EN.Certificate.SharedKeys.v36478,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1054)]⟩,
     ⟨(blockIndex 57), (blockIndex 291), ByShape.mark57, ByShape.mark291, ByShape.template62, [
       (EN.Certificate.SharedKeys.v34213,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove437),
       (EN.Certificate.SharedKeys.v36566,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1057)]⟩,
     ⟨(blockIndex 57), (blockIndex 292), ByShape.mark57, ByShape.mark292, ByShape.template62, [
       (EN.Certificate.SharedKeys.v34234,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove437),
       (EN.Certificate.SharedKeys.v36576,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1057)]⟩,
     ⟨(blockIndex 57), (blockIndex 293), ByShape.mark57, ByShape.mark293, ByShape.template62, [
       (EN.Certificate.SharedKeys.v34224,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove437),
       (EN.Certificate.SharedKeys.v36571,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1057)]⟩,
     ⟨(blockIndex 57), (blockIndex 294), ByShape.mark57, ByShape.mark294, ByShape.template62, [
       (EN.Certificate.SharedKeys.v34201,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove437),
       (EN.Certificate.SharedKeys.v36523,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1057)]⟩,
     ⟨(blockIndex 57), (blockIndex 295), ByShape.mark57, ByShape.mark295, ByShape.template62, [
       (EN.Certificate.SharedKeys.v34258,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove437),
       (EN.Certificate.SharedKeys.v36580,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1057)]⟩,
     ⟨(blockIndex 57), (blockIndex 296), ByShape.mark57, ByShape.mark296, ByShape.template62, [
       (EN.Certificate.SharedKeys.v34264,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove437),
       (EN.Certificate.SharedKeys.v36582,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1057)]⟩,
     ⟨(blockIndex 57), (blockIndex 297), ByShape.mark57, ByShape.mark297, ByShape.template62, [
       (EN.Certificate.SharedKeys.v34261,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove437),
       (EN.Certificate.SharedKeys.v36542,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1057)]⟩,
     ⟨(blockIndex 57), (blockIndex 298), ByShape.mark57, ByShape.mark298, ByShape.template62, [
       (EN.Certificate.SharedKeys.v34259,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove437),
       (EN.Certificate.SharedKeys.v36581,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1057)]⟩,
     ⟨(blockIndex 57), (blockIndex 299), ByShape.mark57, ByShape.mark299, ByShape.template62, [
       (EN.Certificate.SharedKeys.v34251,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove437),
       (EN.Certificate.SharedKeys.v36533,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1057)]⟩,
     ⟨(blockIndex 57), (blockIndex 300), ByShape.mark57, ByShape.mark300, ByShape.template62, [
       (EN.Certificate.SharedKeys.v34263,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove437),
       (EN.Certificate.SharedKeys.v36559,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1057)]⟩,
     ⟨(blockIndex 57), (blockIndex 301), ByShape.mark57, ByShape.mark301, ByShape.template62, [
       (EN.Certificate.SharedKeys.v34262,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove437),
       (EN.Certificate.SharedKeys.v36550,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1057)]⟩,
     ⟨(blockIndex 58), (blockIndex 58), ByShape.mark58, ByShape.mark58, ByShape.template63, [
       (EN.Certificate.SharedKeys.v17591,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove107),
       (EN.Certificate.SharedKeys.v25525,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove709)]⟩,
     ⟨(blockIndex 58), (blockIndex 59), ByShape.mark58, ByShape.mark59, ByShape.template63, [
       (EN.Certificate.SharedKeys.v17590,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove107),
       (EN.Certificate.SharedKeys.v25523,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove709)]⟩,
     ⟨(blockIndex 58), (blockIndex 60), ByShape.mark58, ByShape.mark60, ByShape.template63, [
       (EN.Certificate.SharedKeys.v17590,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove110),
       (EN.Certificate.SharedKeys.v25520,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove710)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives10336
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives10368


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 58), (blockIndex 61), ByShape.mark58, ByShape.mark61, ByShape.template64, [
      (EN.Certificate.SharedKeys.v20421,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove114),
      (EN.Certificate.SharedKeys.v29212,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove712)]⟩,
     ⟨(blockIndex 58), (blockIndex 62), ByShape.mark58, ByShape.mark62, ByShape.template64, [
       (EN.Certificate.SharedKeys.v20433,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove114),
       (EN.Certificate.SharedKeys.v29239,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove712)]⟩,
     ⟨(blockIndex 58), (blockIndex 63), ByShape.mark58, ByShape.mark63, ByShape.template64, [
       (EN.Certificate.SharedKeys.v20427,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove114),
       (EN.Certificate.SharedKeys.v29231,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove712)]⟩,
     ⟨(blockIndex 58), (blockIndex 64), ByShape.mark58, ByShape.mark64, ByShape.template64, [
       (EN.Certificate.SharedKeys.v20420,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove116),
       (EN.Certificate.SharedKeys.v29246,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove712)]⟩,
     ⟨(blockIndex 58), (blockIndex 65), ByShape.mark58, ByShape.mark65, ByShape.template64, [
       (EN.Certificate.SharedKeys.v20434,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove116),
       (EN.Certificate.SharedKeys.v29266,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove712)]⟩,
     ⟨(blockIndex 58), (blockIndex 66), ByShape.mark58, ByShape.mark66, ByShape.template64, [
       (EN.Certificate.SharedKeys.v20435,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove114),
       (EN.Certificate.SharedKeys.v29264,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove712)]⟩,
     ⟨(blockIndex 58), (blockIndex 67), ByShape.mark58, ByShape.mark67, ByShape.template64, [
       (EN.Certificate.SharedKeys.v20432,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove116),
       (EN.Certificate.SharedKeys.v29261,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove712)]⟩,
     ⟨(blockIndex 58), (blockIndex 68), ByShape.mark58, ByShape.mark68, ByShape.template64, [
       (EN.Certificate.SharedKeys.v20426,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove116),
       (EN.Certificate.SharedKeys.v29252,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove712)]⟩,
     ⟨(blockIndex 58), (blockIndex 69), ByShape.mark58, ByShape.mark69, ByShape.template65, [
       (EN.Certificate.SharedKeys.v20558,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove119),
       (EN.Certificate.SharedKeys.v29501,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove715)]⟩,
     ⟨(blockIndex 58), (blockIndex 70), ByShape.mark58, ByShape.mark70, ByShape.template65, [
       (EN.Certificate.SharedKeys.v20581,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove119),
       (EN.Certificate.SharedKeys.v29539,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove715)]⟩,
     ⟨(blockIndex 58), (blockIndex 71), ByShape.mark58, ByShape.mark71, ByShape.template65, [
       (EN.Certificate.SharedKeys.v20573,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove119),
       (EN.Certificate.SharedKeys.v29531,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove715)]⟩,
     ⟨(blockIndex 58), (blockIndex 72), ByShape.mark58, ByShape.mark72, ByShape.template65, [
       (EN.Certificate.SharedKeys.v20566,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove119),
       (EN.Certificate.SharedKeys.v29512,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove715)]⟩,
     ⟨(blockIndex 58), (blockIndex 73), ByShape.mark58, ByShape.mark73, ByShape.template65, [
       (EN.Certificate.SharedKeys.v20586,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove119),
       (EN.Certificate.SharedKeys.v29546,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove715)]⟩,
     ⟨(blockIndex 58), (blockIndex 74), ByShape.mark58, ByShape.mark74, ByShape.template65, [
       (EN.Certificate.SharedKeys.v20597,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove119),
       (EN.Certificate.SharedKeys.v29566,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove715)]⟩,
     ⟨(blockIndex 58), (blockIndex 75), ByShape.mark58, ByShape.mark75, ByShape.template65, [
       (EN.Certificate.SharedKeys.v20596,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove119),
       (EN.Certificate.SharedKeys.v29564,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove715)]⟩,
     ⟨(blockIndex 58), (blockIndex 76), ByShape.mark58, ByShape.mark76, ByShape.template65, [
       (EN.Certificate.SharedKeys.v20594,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove119),
       (EN.Certificate.SharedKeys.v29561,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove715)]⟩,
     ⟨(blockIndex 58), (blockIndex 77), ByShape.mark58, ByShape.mark77, ByShape.template65, [
       (EN.Certificate.SharedKeys.v20590,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove119),
       (EN.Certificate.SharedKeys.v29552,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove715)]⟩,
     ⟨(blockIndex 58), (blockIndex 78), ByShape.mark58, ByShape.mark78, ByShape.template66, [
       (EN.Certificate.SharedKeys.v07744,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove10)]⟩,
     ⟨(blockIndex 58), (blockIndex 79), ByShape.mark58, ByShape.mark79, ByShape.template67, [
       (EN.Certificate.SharedKeys.v24772,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove145),
       (EN.Certificate.SharedKeys.v33110,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove732)]⟩,
     ⟨(blockIndex 58), (blockIndex 80), ByShape.mark58, ByShape.mark80, ByShape.template66, [
       (EN.Certificate.SharedKeys.v07817,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 58), (blockIndex 81), ByShape.mark58, ByShape.mark81, ByShape.template67, [
       (EN.Certificate.SharedKeys.v24764,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove145),
       (EN.Certificate.SharedKeys.v33092,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove732)]⟩,
     ⟨(blockIndex 58), (blockIndex 82), ByShape.mark58, ByShape.mark82, ByShape.template66, [
       (EN.Certificate.SharedKeys.v07776,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove10)]⟩,
     ⟨(blockIndex 58), (blockIndex 83), ByShape.mark58, ByShape.mark83, ByShape.template67, [
       (EN.Certificate.SharedKeys.v24779,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove145),
       (EN.Certificate.SharedKeys.v33115,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove732)]⟩,
     ⟨(blockIndex 58), (blockIndex 84), ByShape.mark58, ByShape.mark84, ByShape.template66, [
       (EN.Certificate.SharedKeys.v07836,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove10)]⟩,
     ⟨(blockIndex 58), (blockIndex 85), ByShape.mark58, ByShape.mark85, ByShape.template67, [
       (EN.Certificate.SharedKeys.v24794,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove145),
       (EN.Certificate.SharedKeys.v33114,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove732)]⟩,
     ⟨(blockIndex 58), (blockIndex 86), ByShape.mark58, ByShape.mark86, ByShape.template66, [
       (EN.Certificate.SharedKeys.v07862,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove10)]⟩,
     ⟨(blockIndex 58), (blockIndex 87), ByShape.mark58, ByShape.mark87, ByShape.template67, [
       (EN.Certificate.SharedKeys.v24800,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove145),
       (EN.Certificate.SharedKeys.v33113,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove732)]⟩,
     ⟨(blockIndex 58), (blockIndex 88), ByShape.mark58, ByShape.mark88, ByShape.template66, [
       (EN.Certificate.SharedKeys.v07856,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 58), (blockIndex 89), ByShape.mark58, ByShape.mark89, ByShape.template67, [
       (EN.Certificate.SharedKeys.v24790,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove145),
       (EN.Certificate.SharedKeys.v33100,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove732)]⟩,
     ⟨(blockIndex 58), (blockIndex 90), ByShape.mark58, ByShape.mark90, ByShape.template67, [
       (EN.Certificate.SharedKeys.v24799,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove145),
       (EN.Certificate.SharedKeys.v33106,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove732)]⟩,
     ⟨(blockIndex 58), (blockIndex 91), ByShape.mark58, ByShape.mark91, ByShape.template68, [
       (EN.Certificate.SharedKeys.v24994,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove148),
       (EN.Certificate.SharedKeys.v35059,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove735)]⟩,
     ⟨(blockIndex 58), (blockIndex 92), ByShape.mark58, ByShape.mark92, ByShape.template68, [
       (EN.Certificate.SharedKeys.v24995,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove149),
       (EN.Certificate.SharedKeys.v35073,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove735)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives10368
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives10400


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 58), (blockIndex 93), ByShape.mark58, ByShape.mark93, ByShape.template68, [
      (EN.Certificate.SharedKeys.v25003,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove149),
      (EN.Certificate.SharedKeys.v35065,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove735)]⟩,
     ⟨(blockIndex 58), (blockIndex 94), ByShape.mark58, ByShape.mark94, ByShape.template68, [
       (EN.Certificate.SharedKeys.v25002,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove148),
       (EN.Certificate.SharedKeys.v35052,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove735)]⟩,
     ⟨(blockIndex 58), (blockIndex 95), ByShape.mark58, ByShape.mark95, ByShape.template68, [
       (EN.Certificate.SharedKeys.v25011,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove148),
       (EN.Certificate.SharedKeys.v35077,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove735)]⟩,
     ⟨(blockIndex 58), (blockIndex 96), ByShape.mark58, ByShape.mark96, ByShape.template68, [
       (EN.Certificate.SharedKeys.v25015,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove148),
       (EN.Certificate.SharedKeys.v35086,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove735)]⟩,
     ⟨(blockIndex 58), (blockIndex 97), ByShape.mark58, ByShape.mark97, ByShape.template68, [
       (EN.Certificate.SharedKeys.v25012,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove149),
       (EN.Certificate.SharedKeys.v35082,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove735)]⟩,
     ⟨(blockIndex 58), (blockIndex 98), ByShape.mark58, ByShape.mark98, ByShape.template68, [
       (EN.Certificate.SharedKeys.v25016,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove148),
       (EN.Certificate.SharedKeys.v35085,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove735)]⟩,
     ⟨(blockIndex 58), (blockIndex 99), ByShape.mark58, ByShape.mark99, ByShape.template69, [
       (EN.Certificate.SharedKeys.v27785,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove158),
       (EN.Certificate.SharedKeys.v35758,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove750)]⟩,
     ⟨(blockIndex 58), (blockIndex 100), ByShape.mark58, ByShape.mark100, ByShape.template69, [
       (EN.Certificate.SharedKeys.v27793,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove157),
       (EN.Certificate.SharedKeys.v35763,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove750)]⟩,
     ⟨(blockIndex 58), (blockIndex 101), ByShape.mark58, ByShape.mark101, ByShape.template69, [
       (EN.Certificate.SharedKeys.v27805,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove157),
       (EN.Certificate.SharedKeys.v35765,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove750)]⟩,
     ⟨(blockIndex 58), (blockIndex 102), ByShape.mark58, ByShape.mark102, ByShape.template69, [
       (EN.Certificate.SharedKeys.v27790,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove158),
       (EN.Certificate.SharedKeys.v35762,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove750)]⟩,
     ⟨(blockIndex 58), (blockIndex 103), ByShape.mark58, ByShape.mark103, ByShape.template69, [
       (EN.Certificate.SharedKeys.v27804,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove158),
       (EN.Certificate.SharedKeys.v35761,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove750)]⟩,
     ⟨(blockIndex 58), (blockIndex 104), ByShape.mark58, ByShape.mark104, ByShape.template69, [
       (EN.Certificate.SharedKeys.v27798,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove158),
       (EN.Certificate.SharedKeys.v35762,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove752)]⟩,
     ⟨(blockIndex 58), (blockIndex 105), ByShape.mark58, ByShape.mark105, ByShape.template69, [
       (EN.Certificate.SharedKeys.v27806,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove158),
       (EN.Certificate.SharedKeys.v35764,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove750)]⟩,
     ⟨(blockIndex 58), (blockIndex 106), ByShape.mark58, ByShape.mark106, ByShape.template69, [
       (EN.Certificate.SharedKeys.v27807,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove158),
       (EN.Certificate.SharedKeys.v35764,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove752)]⟩,
     ⟨(blockIndex 58), (blockIndex 107), ByShape.mark58, ByShape.mark107, ByShape.template70, [
       (EN.Certificate.SharedKeys.v27972,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove160),
       (EN.Certificate.SharedKeys.v35790,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove755)]⟩,
     ⟨(blockIndex 58), (blockIndex 108), ByShape.mark58, ByShape.mark108, ByShape.template70, [
       (EN.Certificate.SharedKeys.v27982,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove160),
       (EN.Certificate.SharedKeys.v35806,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove755)]⟩,
     ⟨(blockIndex 58), (blockIndex 109), ByShape.mark58, ByShape.mark109, ByShape.template70, [
       (EN.Certificate.SharedKeys.v28006,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove160),
       (EN.Certificate.SharedKeys.v35797,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove755)]⟩,
     ⟨(blockIndex 58), (blockIndex 110), ByShape.mark58, ByShape.mark110, ByShape.template70, [
       (EN.Certificate.SharedKeys.v27991,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove160),
       (EN.Certificate.SharedKeys.v35782,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove755)]⟩,
     ⟨(blockIndex 58), (blockIndex 111), ByShape.mark58, ByShape.mark111, ByShape.template70, [
       (EN.Certificate.SharedKeys.v28012,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove160),
       (EN.Certificate.SharedKeys.v35820,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove755)]⟩,
     ⟨(blockIndex 58), (blockIndex 112), ByShape.mark58, ByShape.mark112, ByShape.template70, [
       (EN.Certificate.SharedKeys.v28021,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove160),
       (EN.Certificate.SharedKeys.v35824,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove755)]⟩,
     ⟨(blockIndex 58), (blockIndex 113), ByShape.mark58, ByShape.mark113, ByShape.template70, [
       (EN.Certificate.SharedKeys.v28017,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove160),
       (EN.Certificate.SharedKeys.v35811,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove755)]⟩,
     ⟨(blockIndex 58), (blockIndex 114), ByShape.mark58, ByShape.mark114, ByShape.template70, [
       (EN.Certificate.SharedKeys.v28022,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove160),
       (EN.Certificate.SharedKeys.v35823,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove755)]⟩,
     ⟨(blockIndex 58), (blockIndex 115), ByShape.mark58, ByShape.mark115, ByShape.template70, [
       (EN.Certificate.SharedKeys.v28024,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove160),
       (EN.Certificate.SharedKeys.v35817,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove755)]⟩,
     ⟨(blockIndex 58), (blockIndex 116), ByShape.mark58, ByShape.mark116, ByShape.template71, [
       (EN.Certificate.SharedKeys.v25370,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove190),
       (EN.Certificate.SharedKeys.v35257,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove775)]⟩,
     ⟨(blockIndex 58), (blockIndex 117), ByShape.mark58, ByShape.mark117, ByShape.template71, [
       (EN.Certificate.SharedKeys.v25378,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove190),
       (EN.Certificate.SharedKeys.v35273,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove775)]⟩,
     ⟨(blockIndex 58), (blockIndex 118), ByShape.mark58, ByShape.mark118, ByShape.template71, [
       (EN.Certificate.SharedKeys.v25384,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove190),
       (EN.Certificate.SharedKeys.v35264,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove775)]⟩,
     ⟨(blockIndex 58), (blockIndex 119), ByShape.mark58, ByShape.mark119, ByShape.template71, [
       (EN.Certificate.SharedKeys.v25379,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove191),
       (EN.Certificate.SharedKeys.v35282,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove775)]⟩,
     ⟨(blockIndex 58), (blockIndex 120), ByShape.mark58, ByShape.mark120, ByShape.template71, [
       (EN.Certificate.SharedKeys.v25390,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove190),
       (EN.Certificate.SharedKeys.v35291,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove775)]⟩,
     ⟨(blockIndex 58), (blockIndex 121), ByShape.mark58, ByShape.mark121, ByShape.template71, [
       (EN.Certificate.SharedKeys.v25371,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove191),
       (EN.Certificate.SharedKeys.v35287,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove775)]⟩,
     ⟨(blockIndex 58), (blockIndex 122), ByShape.mark58, ByShape.mark122, ByShape.template71, [
       (EN.Certificate.SharedKeys.v25385,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove191),
       (EN.Certificate.SharedKeys.v35278,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove775)]⟩,
     ⟨(blockIndex 58), (blockIndex 123), ByShape.mark58, ByShape.mark123, ByShape.template71, [
       (EN.Certificate.SharedKeys.v25391,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove190),
       (EN.Certificate.SharedKeys.v35290,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove775)]⟩,
     ⟨(blockIndex 58), (blockIndex 124), ByShape.mark58, ByShape.mark124, ByShape.template72, [
       (EN.Certificate.SharedKeys.v25487,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove194),
       (EN.Certificate.SharedKeys.v35359,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove778)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives10400
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives10432


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 58), (blockIndex 125), ByShape.mark58, ByShape.mark125, ByShape.template72, [
      (EN.Certificate.SharedKeys.v25497,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove194),
      (EN.Certificate.SharedKeys.v35375,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove778)]⟩,
     ⟨(blockIndex 58), (blockIndex 126), ByShape.mark58, ByShape.mark126, ByShape.template72, [
       (EN.Certificate.SharedKeys.v25504,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove194),
       (EN.Certificate.SharedKeys.v35366,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove778)]⟩,
     ⟨(blockIndex 58), (blockIndex 127), ByShape.mark58, ByShape.mark127, ByShape.template72, [
       (EN.Certificate.SharedKeys.v25497,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove195),
       (EN.Certificate.SharedKeys.v35351,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove778)]⟩,
     ⟨(blockIndex 58), (blockIndex 128), ByShape.mark58, ByShape.mark128, ByShape.template72, [
       (EN.Certificate.SharedKeys.v25515,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove194),
       (EN.Certificate.SharedKeys.v35384,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove778)]⟩,
     ⟨(blockIndex 58), (blockIndex 129), ByShape.mark58, ByShape.mark129, ByShape.template72, [
       (EN.Certificate.SharedKeys.v25525,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove194),
       (EN.Certificate.SharedKeys.v35393,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove778)]⟩,
     ⟨(blockIndex 58), (blockIndex 130), ByShape.mark58, ByShape.mark130, ByShape.template72, [
       (EN.Certificate.SharedKeys.v25520,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove194),
       (EN.Certificate.SharedKeys.v35389,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove778)]⟩,
     ⟨(blockIndex 58), (blockIndex 131), ByShape.mark58, ByShape.mark131, ByShape.template72, [
       (EN.Certificate.SharedKeys.v25520,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove195),
       (EN.Certificate.SharedKeys.v35380,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove778)]⟩,
     ⟨(blockIndex 58), (blockIndex 132), ByShape.mark58, ByShape.mark132, ByShape.template72, [
       (EN.Certificate.SharedKeys.v25526,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove194),
       (EN.Certificate.SharedKeys.v35392,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove778)]⟩,
     ⟨(blockIndex 58), (blockIndex 133), ByShape.mark58, ByShape.mark133, ByShape.template73, [
       (EN.Certificate.SharedKeys.v29212,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v36004,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove787)]⟩,
     ⟨(blockIndex 58), (blockIndex 134), ByShape.mark58, ByShape.mark134, ByShape.template73, [
       (EN.Certificate.SharedKeys.v29222,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v36017,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove787)]⟩,
     ⟨(blockIndex 58), (blockIndex 135), ByShape.mark58, ByShape.mark135, ByShape.template73, [
       (EN.Certificate.SharedKeys.v29231,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v36010,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove787)]⟩,
     ⟨(blockIndex 58), (blockIndex 136), ByShape.mark58, ByShape.mark136, ByShape.template73, [
       (EN.Certificate.SharedKeys.v29246,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v36026,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove787)]⟩,
     ⟨(blockIndex 58), (blockIndex 137), ByShape.mark58, ByShape.mark137, ByShape.template73, [
       (EN.Certificate.SharedKeys.v29266,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v36032,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove787)]⟩,
     ⟨(blockIndex 58), (blockIndex 138), ByShape.mark58, ByShape.mark138, ByShape.template73, [
       (EN.Certificate.SharedKeys.v29264,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v36026,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove789)]⟩,
     ⟨(blockIndex 58), (blockIndex 139), ByShape.mark58, ByShape.mark139, ByShape.template73, [
       (EN.Certificate.SharedKeys.v29257,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v36031,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove787)]⟩,
     ⟨(blockIndex 58), (blockIndex 140), ByShape.mark58, ByShape.mark140, ByShape.template73, [
       (EN.Certificate.SharedKeys.v29252,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v36021,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove787)]⟩,
     ⟨(blockIndex 58), (blockIndex 141), ByShape.mark58, ByShape.mark141, ByShape.template73, [
       (EN.Certificate.SharedKeys.v29267,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v36031,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove789)]⟩,
     ⟨(blockIndex 58), (blockIndex 142), ByShape.mark58, ByShape.mark142, ByShape.template74, [
       (EN.Certificate.SharedKeys.v29501,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove208),
       (EN.Certificate.SharedKeys.v36051,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove792)]⟩,
     ⟨(blockIndex 58), (blockIndex 143), ByShape.mark58, ByShape.mark143, ByShape.template74, [
       (EN.Certificate.SharedKeys.v29522,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove208),
       (EN.Certificate.SharedKeys.v36069,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove792)]⟩,
     ⟨(blockIndex 58), (blockIndex 144), ByShape.mark58, ByShape.mark144, ByShape.template74, [
       (EN.Certificate.SharedKeys.v29531,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove208),
       (EN.Certificate.SharedKeys.v36059,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove792)]⟩,
     ⟨(blockIndex 58), (blockIndex 145), ByShape.mark58, ByShape.mark145, ByShape.template74, [
       (EN.Certificate.SharedKeys.v29512,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove208),
       (EN.Certificate.SharedKeys.v36042,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove792)]⟩,
     ⟨(blockIndex 58), (blockIndex 146), ByShape.mark58, ByShape.mark146, ByShape.template74, [
       (EN.Certificate.SharedKeys.v29546,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove208),
       (EN.Certificate.SharedKeys.v36089,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove792)]⟩,
     ⟨(blockIndex 58), (blockIndex 147), ByShape.mark58, ByShape.mark147, ByShape.template74, [
       (EN.Certificate.SharedKeys.v29566,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove208),
       (EN.Certificate.SharedKeys.v36093,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove792)]⟩,
     ⟨(blockIndex 58), (blockIndex 148), ByShape.mark58, ByShape.mark148, ByShape.template74, [
       (EN.Certificate.SharedKeys.v29564,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove208),
       (EN.Certificate.SharedKeys.v36080,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove792)]⟩,
     ⟨(blockIndex 58), (blockIndex 149), ByShape.mark58, ByShape.mark149, ByShape.template74, [
       (EN.Certificate.SharedKeys.v29557,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove208),
       (EN.Certificate.SharedKeys.v36092,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove792)]⟩,
     ⟨(blockIndex 58), (blockIndex 150), ByShape.mark58, ByShape.mark150, ByShape.template74, [
       (EN.Certificate.SharedKeys.v29552,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove208),
       (EN.Certificate.SharedKeys.v36075,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove792)]⟩,
     ⟨(blockIndex 58), (blockIndex 151), ByShape.mark58, ByShape.mark151, ByShape.template74, [
       (EN.Certificate.SharedKeys.v29567,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove208),
       (EN.Certificate.SharedKeys.v36086,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove792)]⟩,
     ⟨(blockIndex 58), (blockIndex 152), ByShape.mark58, ByShape.mark152, ByShape.template75, [
       (EN.Certificate.SharedKeys.v07745,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 58), (blockIndex 153), ByShape.mark58, ByShape.mark153, ByShape.template76, [
       (EN.Certificate.SharedKeys.v20044,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove259),
       (EN.Certificate.SharedKeys.v29724,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove856)]⟩,
     ⟨(blockIndex 58), (blockIndex 154), ByShape.mark58, ByShape.mark154, ByShape.template75, [
       (EN.Certificate.SharedKeys.v07818,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 58), (blockIndex 155), ByShape.mark58, ByShape.mark155, ByShape.template76, [
       (EN.Certificate.SharedKeys.v20051,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove259),
       (EN.Certificate.SharedKeys.v29731,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove856)]⟩,
     ⟨(blockIndex 58), (blockIndex 156), ByShape.mark58, ByShape.mark156, ByShape.template75, [
       (EN.Certificate.SharedKeys.v07777,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove9)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives10432
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives10464


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 58), (blockIndex 157), ByShape.mark58, ByShape.mark157, ByShape.template76, [
      (EN.Certificate.SharedKeys.v20038,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove259),
      (EN.Certificate.SharedKeys.v29707,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove856)]⟩,
     ⟨(blockIndex 58), (blockIndex 158), ByShape.mark58, ByShape.mark158, ByShape.template75, [
       (EN.Certificate.SharedKeys.v07837,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 58), (blockIndex 159), ByShape.mark58, ByShape.mark159, ByShape.template76, [
       (EN.Certificate.SharedKeys.v20055,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove259),
       (EN.Certificate.SharedKeys.v29742,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove856)]⟩,
     ⟨(blockIndex 58), (blockIndex 160), ByShape.mark58, ByShape.mark160, ByShape.template75, [
       (EN.Certificate.SharedKeys.v07863,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 58), (blockIndex 161), ByShape.mark58, ByShape.mark161, ByShape.template76, [
       (EN.Certificate.SharedKeys.v20061,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove259),
       (EN.Certificate.SharedKeys.v29751,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove856)]⟩,
     ⟨(blockIndex 58), (blockIndex 162), ByShape.mark58, ByShape.mark162, ByShape.template75, [
       (EN.Certificate.SharedKeys.v07857,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 58), (blockIndex 163), ByShape.mark58, ByShape.mark163, ByShape.template76, [
       (EN.Certificate.SharedKeys.v20059,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove259),
       (EN.Certificate.SharedKeys.v29746,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove856)]⟩,
     ⟨(blockIndex 58), (blockIndex 164), ByShape.mark58, ByShape.mark164, ByShape.template76, [
       (EN.Certificate.SharedKeys.v20062,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove259),
       (EN.Certificate.SharedKeys.v29749,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove856)]⟩,
     ⟨(blockIndex 58), (blockIndex 165), ByShape.mark58, ByShape.mark165, ByShape.template77, [
       (EN.Certificate.SharedKeys.v20288,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove262),
       (EN.Certificate.SharedKeys.v29839,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove858)]⟩,
     ⟨(blockIndex 58), (blockIndex 166), ByShape.mark58, ByShape.mark166, ByShape.template77, [
       (EN.Certificate.SharedKeys.v20301,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove262),
       (EN.Certificate.SharedKeys.v29844,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove859)]⟩,
     ⟨(blockIndex 58), (blockIndex 167), ByShape.mark58, ByShape.mark167, ByShape.template77, [
       (EN.Certificate.SharedKeys.v20281,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove262),
       (EN.Certificate.SharedKeys.v29829,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove859)]⟩,
     ⟨(blockIndex 58), (blockIndex 168), ByShape.mark58, ByShape.mark168, ByShape.template77, [
       (EN.Certificate.SharedKeys.v20294,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove262),
       (EN.Certificate.SharedKeys.v29830,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove858)]⟩,
     ⟨(blockIndex 58), (blockIndex 169), ByShape.mark58, ByShape.mark169, ByShape.template77, [
       (EN.Certificate.SharedKeys.v20305,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove262),
       (EN.Certificate.SharedKeys.v29850,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove858)]⟩,
     ⟨(blockIndex 58), (blockIndex 170), ByShape.mark58, ByShape.mark170, ByShape.template77, [
       (EN.Certificate.SharedKeys.v20311,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove262),
       (EN.Certificate.SharedKeys.v29856,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove859)]⟩,
     ⟨(blockIndex 58), (blockIndex 171), ByShape.mark58, ByShape.mark171, ByShape.template77, [
       (EN.Certificate.SharedKeys.v20309,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove262),
       (EN.Certificate.SharedKeys.v29853,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove859)]⟩,
     ⟨(blockIndex 58), (blockIndex 172), ByShape.mark58, ByShape.mark172, ByShape.template77, [
       (EN.Certificate.SharedKeys.v20312,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove262),
       (EN.Certificate.SharedKeys.v29855,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove859)]⟩,
     ⟨(blockIndex 58), (blockIndex 173), ByShape.mark58, ByShape.mark173, ByShape.template78, [
       (EN.Certificate.SharedKeys.v23694,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove269),
       (EN.Certificate.SharedKeys.v33528,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove871)]⟩,
     ⟨(blockIndex 58), (blockIndex 174), ByShape.mark58, ByShape.mark174, ByShape.template78, [
       (EN.Certificate.SharedKeys.v23709,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove269),
       (EN.Certificate.SharedKeys.v33555,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove871)]⟩,
     ⟨(blockIndex 58), (blockIndex 175), ByShape.mark58, ByShape.mark175, ByShape.template78, [
       (EN.Certificate.SharedKeys.v23701,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove269),
       (EN.Certificate.SharedKeys.v33538,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove871)]⟩,
     ⟨(blockIndex 58), (blockIndex 176), ByShape.mark58, ByShape.mark176, ByShape.template78, [
       (EN.Certificate.SharedKeys.v23714,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove269),
       (EN.Certificate.SharedKeys.v33562,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove871)]⟩,
     ⟨(blockIndex 58), (blockIndex 177), ByShape.mark58, ByShape.mark177, ByShape.template78, [
       (EN.Certificate.SharedKeys.v23722,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove269),
       (EN.Certificate.SharedKeys.v33583,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove871)]⟩,
     ⟨(blockIndex 58), (blockIndex 178), ByShape.mark58, ByShape.mark178, ByShape.template78, [
       (EN.Certificate.SharedKeys.v23723,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove269),
       (EN.Certificate.SharedKeys.v33577,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove871)]⟩,
     ⟨(blockIndex 58), (blockIndex 179), ByShape.mark58, ByShape.mark179, ByShape.template78, [
       (EN.Certificate.SharedKeys.v23719,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove269),
       (EN.Certificate.SharedKeys.v33573,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove871)]⟩,
     ⟨(blockIndex 58), (blockIndex 180), ByShape.mark58, ByShape.mark180, ByShape.template78, [
       (EN.Certificate.SharedKeys.v23724,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove269),
       (EN.Certificate.SharedKeys.v33580,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove871)]⟩,
     ⟨(blockIndex 58), (blockIndex 181), ByShape.mark58, ByShape.mark181, ByShape.template82, [
       (EN.Certificate.SharedKeys.v23842,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove273),
       (EN.Certificate.SharedKeys.v33684,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove874)]⟩,
     ⟨(blockIndex 58), (blockIndex 182), ByShape.mark58, ByShape.mark182, ByShape.template82, [
       (EN.Certificate.SharedKeys.v23857,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove273),
       (EN.Certificate.SharedKeys.v33711,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove874)]⟩,
     ⟨(blockIndex 58), (blockIndex 183), ByShape.mark58, ByShape.mark183, ByShape.template82, [
       (EN.Certificate.SharedKeys.v23849,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove273),
       (EN.Certificate.SharedKeys.v33694,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove874)]⟩,
     ⟨(blockIndex 58), (blockIndex 184), ByShape.mark58, ByShape.mark184, ByShape.template82, [
       (EN.Certificate.SharedKeys.v23850,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove274),
       (EN.Certificate.SharedKeys.v33673,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove874)]⟩,
     ⟨(blockIndex 58), (blockIndex 185), ByShape.mark58, ByShape.mark185, ByShape.template82, [
       (EN.Certificate.SharedKeys.v23861,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove273),
       (EN.Certificate.SharedKeys.v33718,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove874)]⟩,
     ⟨(blockIndex 58), (blockIndex 186), ByShape.mark58, ByShape.mark186, ByShape.template82, [
       (EN.Certificate.SharedKeys.v23867,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove273),
       (EN.Certificate.SharedKeys.v33739,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove874)]⟩,
     ⟨(blockIndex 58), (blockIndex 187), ByShape.mark58, ByShape.mark187, ByShape.template82, [
       (EN.Certificate.SharedKeys.v23868,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove273),
       (EN.Certificate.SharedKeys.v33733,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove874)]⟩,
     ⟨(blockIndex 58), (blockIndex 188), ByShape.mark58, ByShape.mark188, ByShape.template82, [
       (EN.Certificate.SharedKeys.v23865,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove273),
       (EN.Certificate.SharedKeys.v33729,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove874)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives10464
end
end
end

/- ENReplay.Batches.ProofsBlock344.B0006 -/
section
section
section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives10496


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 58), (blockIndex 189), ByShape.mark58, ByShape.mark189, ByShape.template82, [
      (EN.Certificate.SharedKeys.v23869,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove273),
      (EN.Certificate.SharedKeys.v33736,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove874)]⟩,
     ⟨(blockIndex 58), (blockIndex 190), ByShape.mark58, ByShape.mark190, ByShape.template83, [
       (EN.Certificate.SharedKeys.v20493,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove295),
       (EN.Certificate.SharedKeys.v30007,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove898)]⟩,
     ⟨(blockIndex 58), (blockIndex 191), ByShape.mark58, ByShape.mark191, ByShape.template83, [
       (EN.Certificate.SharedKeys.v20497,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove295),
       (EN.Certificate.SharedKeys.v30019,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove898)]⟩,
     ⟨(blockIndex 58), (blockIndex 192), ByShape.mark58, ByShape.mark192, ByShape.template83, [
       (EN.Certificate.SharedKeys.v20489,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove295),
       (EN.Certificate.SharedKeys.v29998,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove898)]⟩,
     ⟨(blockIndex 58), (blockIndex 193), ByShape.mark58, ByShape.mark193, ByShape.template83, [
       (EN.Certificate.SharedKeys.v20469,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove295),
       (EN.Certificate.SharedKeys.v30013,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove899)]⟩,
     ⟨(blockIndex 58), (blockIndex 194), ByShape.mark58, ByShape.mark194, ByShape.template83, [
       (EN.Certificate.SharedKeys.v20499,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove295),
       (EN.Certificate.SharedKeys.v30022,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove899)]⟩,
     ⟨(blockIndex 58), (blockIndex 195), ByShape.mark58, ByShape.mark195, ByShape.template83, [
       (EN.Certificate.SharedKeys.v20484,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove295),
       (EN.Certificate.SharedKeys.v30018,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove899)]⟩,
     ⟨(blockIndex 58), (blockIndex 196), ByShape.mark58, ByShape.mark196, ByShape.template83, [
       (EN.Certificate.SharedKeys.v20476,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove295),
       (EN.Certificate.SharedKeys.v29997,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove899)]⟩,
     ⟨(blockIndex 58), (blockIndex 197), ByShape.mark58, ByShape.mark197, ByShape.template83, [
       (EN.Certificate.SharedKeys.v20500,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove295),
       (EN.Certificate.SharedKeys.v30021,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove899)]⟩,
     ⟨(blockIndex 58), (blockIndex 198), ByShape.mark58, ByShape.mark198, ByShape.template52, [
       (EN.Certificate.SharedKeys.v20702,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove299),
       (EN.Certificate.SharedKeys.v30099,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove901)]⟩,
     ⟨(blockIndex 58), (blockIndex 199), ByShape.mark58, ByShape.mark199, ByShape.template52, [
       (EN.Certificate.SharedKeys.v20709,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove299),
       (EN.Certificate.SharedKeys.v30116,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove901)]⟩,
     ⟨(blockIndex 58), (blockIndex 200), ByShape.mark58, ByShape.mark200, ByShape.template52, [
       (EN.Certificate.SharedKeys.v20695,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove299),
       (EN.Certificate.SharedKeys.v30089,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove901)]⟩,
     ⟨(blockIndex 58), (blockIndex 201), ByShape.mark58, ByShape.mark201, ByShape.template52, [
       (EN.Certificate.SharedKeys.v20703,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove301),
       (EN.Certificate.SharedKeys.v30078,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove901)]⟩,
     ⟨(blockIndex 58), (blockIndex 202), ByShape.mark58, ByShape.mark202, ByShape.template52, [
       (EN.Certificate.SharedKeys.v20713,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove299),
       (EN.Certificate.SharedKeys.v30129,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove901)]⟩,
     ⟨(blockIndex 58), (blockIndex 203), ByShape.mark58, ByShape.mark203, ByShape.template52, [
       (EN.Certificate.SharedKeys.v20718,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove299),
       (EN.Certificate.SharedKeys.v30144,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove901)]⟩,
     ⟨(blockIndex 58), (blockIndex 204), ByShape.mark58, ByShape.mark204, ByShape.template52, [
       (EN.Certificate.SharedKeys.v20717,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove299),
       (EN.Certificate.SharedKeys.v30138,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove901)]⟩,
     ⟨(blockIndex 58), (blockIndex 205), ByShape.mark58, ByShape.mark205, ByShape.template52, [
       (EN.Certificate.SharedKeys.v20714,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove301),
       (EN.Certificate.SharedKeys.v30123,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove901)]⟩,
     ⟨(blockIndex 58), (blockIndex 206), ByShape.mark58, ByShape.mark206, ByShape.template52, [
       (EN.Certificate.SharedKeys.v20719,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove299),
       (EN.Certificate.SharedKeys.v30141,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove901)]⟩,
     ⟨(blockIndex 58), (blockIndex 207), ByShape.mark58, ByShape.mark207, ByShape.template53, [
       (EN.Certificate.SharedKeys.v23963,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove309),
       (EN.Certificate.SharedKeys.v34037,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove912)]⟩,
     ⟨(blockIndex 58), (blockIndex 208), ByShape.mark58, ByShape.mark208, ByShape.template53, [
       (EN.Certificate.SharedKeys.v23977,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove309),
       (EN.Certificate.SharedKeys.v34067,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove912)]⟩,
     ⟨(blockIndex 58), (blockIndex 209), ByShape.mark58, ByShape.mark209, ByShape.template53, [
       (EN.Certificate.SharedKeys.v23970,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove309),
       (EN.Certificate.SharedKeys.v34048,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove912)]⟩,
     ⟨(blockIndex 58), (blockIndex 210), ByShape.mark58, ByShape.mark210, ByShape.template53, [
       (EN.Certificate.SharedKeys.v23962,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove311),
       (EN.Certificate.SharedKeys.v34082,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove912)]⟩,
     ⟨(blockIndex 58), (blockIndex 211), ByShape.mark58, ByShape.mark211, ByShape.template53, [
       (EN.Certificate.SharedKeys.v23979,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove311),
       (EN.Certificate.SharedKeys.v34103,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove912)]⟩,
     ⟨(blockIndex 58), (blockIndex 212), ByShape.mark58, ByShape.mark212, ByShape.template53, [
       (EN.Certificate.SharedKeys.v23980,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove309),
       (EN.Certificate.SharedKeys.v34097,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove912)]⟩,
     ⟨(blockIndex 58), (blockIndex 213), ByShape.mark58, ByShape.mark213, ByShape.template53, [
       (EN.Certificate.SharedKeys.v23976,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove311),
       (EN.Certificate.SharedKeys.v34093,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove912)]⟩,
     ⟨(blockIndex 58), (blockIndex 214), ByShape.mark58, ByShape.mark214, ByShape.template53, [
       (EN.Certificate.SharedKeys.v23969,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove311),
       (EN.Certificate.SharedKeys.v34075,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove912)]⟩,
     ⟨(blockIndex 58), (blockIndex 215), ByShape.mark58, ByShape.mark215, ByShape.template53, [
       (EN.Certificate.SharedKeys.v23981,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove311),
       (EN.Certificate.SharedKeys.v34100,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove912)]⟩,
     ⟨(blockIndex 58), (blockIndex 216), ByShape.mark58, ByShape.mark216, ByShape.template54, [
       (EN.Certificate.SharedKeys.v24024,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v34219,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove914)]⟩,
     ⟨(blockIndex 58), (blockIndex 217), ByShape.mark58, ByShape.mark217, ByShape.template54, [
       (EN.Certificate.SharedKeys.v24038,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v34249,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove914)]⟩,
     ⟨(blockIndex 58), (blockIndex 218), ByShape.mark58, ByShape.mark218, ByShape.template54, [
       (EN.Certificate.SharedKeys.v24031,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v34230,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove914)]⟩,
     ⟨(blockIndex 58), (blockIndex 219), ByShape.mark58, ByShape.mark219, ByShape.template54, [
       (EN.Certificate.SharedKeys.v24025,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove317),
       (EN.Certificate.SharedKeys.v34207,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove914)]⟩,
     ⟨(blockIndex 58), (blockIndex 220), ByShape.mark58, ByShape.mark220, ByShape.template54, [
       (EN.Certificate.SharedKeys.v24043,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v34264,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove914)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives10496
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives10528


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 58), (blockIndex 221), ByShape.mark58, ByShape.mark221, ByShape.template54, [
      (EN.Certificate.SharedKeys.v24051,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove315),
      (EN.Certificate.SharedKeys.v34285,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove914)]⟩,
     ⟨(blockIndex 58), (blockIndex 222), ByShape.mark58, ByShape.mark222, ByShape.template54, [
       (EN.Certificate.SharedKeys.v24050,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v34279,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove914)]⟩,
     ⟨(blockIndex 58), (blockIndex 223), ByShape.mark58, ByShape.mark223, ByShape.template54, [
       (EN.Certificate.SharedKeys.v24048,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v34275,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove914)]⟩,
     ⟨(blockIndex 58), (blockIndex 224), ByShape.mark58, ByShape.mark224, ByShape.template54, [
       (EN.Certificate.SharedKeys.v24044,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove317),
       (EN.Certificate.SharedKeys.v34257,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove914)]⟩,
     ⟨(blockIndex 58), (blockIndex 225), ByShape.mark58, ByShape.mark225, ByShape.template54, [
       (EN.Certificate.SharedKeys.v24052,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v34282,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove914)]⟩,
     ⟨(blockIndex 58), (blockIndex 226), ByShape.mark58, ByShape.mark226, ByShape.template55, [
       (EN.Certificate.SharedKeys.v29724,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove386),
       (EN.Certificate.SharedKeys.v36147,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove987)]⟩,
     ⟨(blockIndex 58), (blockIndex 227), ByShape.mark58, ByShape.mark227, ByShape.template55, [
       (EN.Certificate.SharedKeys.v29716,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove386),
       (EN.Certificate.SharedKeys.v36153,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove989)]⟩,
     ⟨(blockIndex 58), (blockIndex 228), ByShape.mark58, ByShape.mark228, ByShape.template55, [
       (EN.Certificate.SharedKeys.v29707,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove386),
       (EN.Certificate.SharedKeys.v36147,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove989)]⟩,
     ⟨(blockIndex 58), (blockIndex 229), ByShape.mark58, ByShape.mark229, ByShape.template55, [
       (EN.Certificate.SharedKeys.v29742,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove386),
       (EN.Certificate.SharedKeys.v36158,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove989)]⟩,
     ⟨(blockIndex 58), (blockIndex 230), ByShape.mark58, ByShape.mark230, ByShape.template55, [
       (EN.Certificate.SharedKeys.v29751,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove386),
       (EN.Certificate.SharedKeys.v36164,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove989)]⟩,
     ⟨(blockIndex 58), (blockIndex 231), ByShape.mark58, ByShape.mark231, ByShape.template55, [
       (EN.Certificate.SharedKeys.v29737,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove386),
       (EN.Certificate.SharedKeys.v36163,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove989)]⟩,
     ⟨(blockIndex 58), (blockIndex 232), ByShape.mark58, ByShape.mark232, ByShape.template55, [
       (EN.Certificate.SharedKeys.v29752,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove386),
       (EN.Certificate.SharedKeys.v36163,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove987)]⟩,
     ⟨(blockIndex 58), (blockIndex 233), ByShape.mark58, ByShape.mark233, ByShape.template55, [
       (EN.Certificate.SharedKeys.v29749,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove386),
       (EN.Certificate.SharedKeys.v36158,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove987)]⟩,
     ⟨(blockIndex 58), (blockIndex 234), ByShape.mark58, ByShape.mark234, ByShape.template56, [
       (EN.Certificate.SharedKeys.v29839,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove389),
       (EN.Certificate.SharedKeys.v36181,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove992)]⟩,
     ⟨(blockIndex 58), (blockIndex 235), ByShape.mark58, ByShape.mark235, ByShape.template56, [
       (EN.Certificate.SharedKeys.v29838,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove390),
       (EN.Certificate.SharedKeys.v36197,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove992)]⟩,
     ⟨(blockIndex 58), (blockIndex 236), ByShape.mark58, ByShape.mark236, ByShape.template56, [
       (EN.Certificate.SharedKeys.v29829,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove390),
       (EN.Certificate.SharedKeys.v36188,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove992)]⟩,
     ⟨(blockIndex 58), (blockIndex 237), ByShape.mark58, ByShape.mark237, ByShape.template56, [
       (EN.Certificate.SharedKeys.v29830,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove389),
       (EN.Certificate.SharedKeys.v36173,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove992)]⟩,
     ⟨(blockIndex 58), (blockIndex 238), ByShape.mark58, ByShape.mark238, ByShape.template56, [
       (EN.Certificate.SharedKeys.v29850,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove389),
       (EN.Certificate.SharedKeys.v36211,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove992)]⟩,
     ⟨(blockIndex 58), (blockIndex 239), ByShape.mark58, ByShape.mark239, ByShape.template56, [
       (EN.Certificate.SharedKeys.v29856,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove390),
       (EN.Certificate.SharedKeys.v36215,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove992)]⟩,
     ⟨(blockIndex 58), (blockIndex 240), ByShape.mark58, ByShape.mark240, ByShape.template56, [
       (EN.Certificate.SharedKeys.v29849,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove390),
       (EN.Certificate.SharedKeys.v36214,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove992)]⟩,
     ⟨(blockIndex 58), (blockIndex 241), ByShape.mark58, ByShape.mark241, ByShape.template56, [
       (EN.Certificate.SharedKeys.v29857,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove390),
       (EN.Certificate.SharedKeys.v36208,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove992)]⟩,
     ⟨(blockIndex 58), (blockIndex 242), ByShape.mark58, ByShape.mark242, ByShape.template56, [
       (EN.Certificate.SharedKeys.v29855,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove390),
       (EN.Certificate.SharedKeys.v36202,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove992)]⟩,
     ⟨(blockIndex 58), (blockIndex 243), ByShape.mark58, ByShape.mark243, ByShape.template57, [
       (EN.Certificate.SharedKeys.v33528,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove397),
       (EN.Certificate.SharedKeys.v36393,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1003)]⟩,
     ⟨(blockIndex 58), (blockIndex 244), ByShape.mark58, ByShape.mark244, ByShape.template57, [
       (EN.Certificate.SharedKeys.v33547,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove397),
       (EN.Certificate.SharedKeys.v36408,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1003)]⟩,
     ⟨(blockIndex 58), (blockIndex 245), ByShape.mark58, ByShape.mark245, ByShape.template57, [
       (EN.Certificate.SharedKeys.v33538,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove397),
       (EN.Certificate.SharedKeys.v36400,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1003)]⟩,
     ⟨(blockIndex 58), (blockIndex 246), ByShape.mark58, ByShape.mark246, ByShape.template57, [
       (EN.Certificate.SharedKeys.v33562,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove397),
       (EN.Certificate.SharedKeys.v36411,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1003)]⟩,
     ⟨(blockIndex 58), (blockIndex 247), ByShape.mark58, ByShape.mark247, ByShape.template57, [
       (EN.Certificate.SharedKeys.v33583,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove397),
       (EN.Certificate.SharedKeys.v36415,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1003)]⟩,
     ⟨(blockIndex 58), (blockIndex 248), ByShape.mark58, ByShape.mark248, ByShape.template57, [
       (EN.Certificate.SharedKeys.v33577,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove397),
       (EN.Certificate.SharedKeys.v36393,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1005)]⟩,
     ⟨(blockIndex 58), (blockIndex 249), ByShape.mark58, ByShape.mark249, ByShape.template57, [
       (EN.Certificate.SharedKeys.v33568,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove397),
       (EN.Certificate.SharedKeys.v36414,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1003)]⟩,
     ⟨(blockIndex 58), (blockIndex 250), ByShape.mark58, ByShape.mark250, ByShape.template57, [
       (EN.Certificate.SharedKeys.v33582,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove397),
       (EN.Certificate.SharedKeys.v36408,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1005)]⟩,
     ⟨(blockIndex 58), (blockIndex 251), ByShape.mark58, ByShape.mark251, ByShape.template57, [
       (EN.Certificate.SharedKeys.v33580,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove397),
       (EN.Certificate.SharedKeys.v36400,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1005)]⟩,
     ⟨(blockIndex 58), (blockIndex 252), ByShape.mark58, ByShape.mark252, ByShape.template58, [
       (EN.Certificate.SharedKeys.v33684,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove400),
       (EN.Certificate.SharedKeys.v36431,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1008)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives10528
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives1056


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 6), (blockIndex 140), ByShape.mark6, ByShape.mark140, ByShape.template81, [
      (EN.Certificate.SharedKeys.v12872,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 6), (blockIndex 141), ByShape.mark6, ByShape.mark141, ByShape.template81, [
       (EN.Certificate.SharedKeys.v12866,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove27)]⟩,
     ⟨(blockIndex 6), (blockIndex 142), ByShape.mark6, ByShape.mark142, ByShape.template84, [
       (EN.Certificate.SharedKeys.v13627,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove29)]⟩,
     ⟨(blockIndex 6), (blockIndex 143), ByShape.mark6, ByShape.mark143, ByShape.template84, [
       (EN.Certificate.SharedKeys.v13641,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 6), (blockIndex 144), ByShape.mark6, ByShape.mark144, ByShape.template84, [
       (EN.Certificate.SharedKeys.v13648,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 6), (blockIndex 145), ByShape.mark6, ByShape.mark145, ByShape.template84, [
       (EN.Certificate.SharedKeys.v13634,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 6), (blockIndex 146), ByShape.mark6, ByShape.mark146, ByShape.template84, [
       (EN.Certificate.SharedKeys.v13640,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove29)]⟩,
     ⟨(blockIndex 6), (blockIndex 147), ByShape.mark6, ByShape.mark147, ByShape.template84, [
       (EN.Certificate.SharedKeys.v13647,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove29)]⟩,
     ⟨(blockIndex 6), (blockIndex 148), ByShape.mark6, ByShape.mark148, ByShape.template84, [
       (EN.Certificate.SharedKeys.v13633,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove29)]⟩,
     ⟨(blockIndex 6), (blockIndex 149), ByShape.mark6, ByShape.mark149, ByShape.template84, [
       (EN.Certificate.SharedKeys.v13660,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove29)]⟩,
     ⟨(blockIndex 6), (blockIndex 150), ByShape.mark6, ByShape.mark150, ByShape.template84, [
       (EN.Certificate.SharedKeys.v13655,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 6), (blockIndex 151), ByShape.mark6, ByShape.mark151, ByShape.template84, [
       (EN.Certificate.SharedKeys.v13654,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove29)]⟩,
     ⟨(blockIndex 6), (blockIndex 152), ByShape.mark6, ByShape.mark152, ByShape.template85, [
       (EN.Certificate.SharedKeys.v02560,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 6), (blockIndex 153), ByShape.mark6, ByShape.mark153, ByShape.template86, [
       (EN.Certificate.SharedKeys.v08299,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove31)]⟩,
     ⟨(blockIndex 6), (blockIndex 154), ByShape.mark6, ByShape.mark154, ByShape.template85, [
       (EN.Certificate.SharedKeys.v02581,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 6), (blockIndex 155), ByShape.mark6, ByShape.mark155, ByShape.template86, [
       (EN.Certificate.SharedKeys.v08306,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 6), (blockIndex 156), ByShape.mark6, ByShape.mark156, ByShape.template85, [
       (EN.Certificate.SharedKeys.v02602,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 6), (blockIndex 157), ByShape.mark6, ByShape.mark157, ByShape.template86, [
       (EN.Certificate.SharedKeys.v08251,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 6), (blockIndex 158), ByShape.mark6, ByShape.mark158, ByShape.template85, [
       (EN.Certificate.SharedKeys.v02576,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 6), (blockIndex 159), ByShape.mark6, ByShape.mark159, ByShape.template86, [
       (EN.Certificate.SharedKeys.v08304,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove31)]⟩,
     ⟨(blockIndex 6), (blockIndex 160), ByShape.mark6, ByShape.mark160, ByShape.template85, [
       (EN.Certificate.SharedKeys.v02597,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 6), (blockIndex 161), ByShape.mark6, ByShape.mark161, ByShape.template86, [
       (EN.Certificate.SharedKeys.v08249,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove31)]⟩,
     ⟨(blockIndex 6), (blockIndex 162), ByShape.mark6, ByShape.mark162, ByShape.template85, [
       (EN.Certificate.SharedKeys.v02615,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 6), (blockIndex 163), ByShape.mark6, ByShape.mark163, ByShape.template86, [
       (EN.Certificate.SharedKeys.v08311,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove31)]⟩,
     ⟨(blockIndex 6), (blockIndex 164), ByShape.mark6, ByShape.mark164, ByShape.template86, [
       (EN.Certificate.SharedKeys.v08282,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove31)]⟩,
     ⟨(blockIndex 6), (blockIndex 165), ByShape.mark6, ByShape.mark165, ByShape.template87, [
       (EN.Certificate.SharedKeys.v09861,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 6), (blockIndex 166), ByShape.mark6, ByShape.mark166, ByShape.template87, [
       (EN.Certificate.SharedKeys.v09868,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 6), (blockIndex 167), ByShape.mark6, ByShape.mark167, ByShape.template87, [
       (EN.Certificate.SharedKeys.v09812,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 6), (blockIndex 168), ByShape.mark6, ByShape.mark168, ByShape.template87, [
       (EN.Certificate.SharedKeys.v09875,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 6), (blockIndex 169), ByShape.mark6, ByShape.mark169, ByShape.template87, [
       (EN.Certificate.SharedKeys.v09896,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 6), (blockIndex 170), ByShape.mark6, ByShape.mark170, ByShape.template87, [
       (EN.Certificate.SharedKeys.v09882,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 6), (blockIndex 171), ByShape.mark6, ByShape.mark171, ByShape.template87, [
       (EN.Certificate.SharedKeys.v09903,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove32)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives1056
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives10560


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 58), (blockIndex 253), ByShape.mark58, ByShape.mark253, ByShape.template58, [
      (EN.Certificate.SharedKeys.v33703,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove400),
      (EN.Certificate.SharedKeys.v36446,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1008)]⟩,
     ⟨(blockIndex 58), (blockIndex 254), ByShape.mark58, ByShape.mark254, ByShape.template58, [
       (EN.Certificate.SharedKeys.v33694,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove400),
       (EN.Certificate.SharedKeys.v36438,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1008)]⟩,
     ⟨(blockIndex 58), (blockIndex 255), ByShape.mark58, ByShape.mark255, ByShape.template58, [
       (EN.Certificate.SharedKeys.v33673,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove400),
       (EN.Certificate.SharedKeys.v36422,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1008)]⟩,
     ⟨(blockIndex 58), (blockIndex 256), ByShape.mark58, ByShape.mark256, ByShape.template58, [
       (EN.Certificate.SharedKeys.v33718,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove400),
       (EN.Certificate.SharedKeys.v36449,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1008)]⟩,
     ⟨(blockIndex 58), (blockIndex 257), ByShape.mark58, ByShape.mark257, ByShape.template58, [
       (EN.Certificate.SharedKeys.v33739,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove400),
       (EN.Certificate.SharedKeys.v36453,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1008)]⟩,
     ⟨(blockIndex 58), (blockIndex 258), ByShape.mark58, ByShape.mark258, ByShape.template58, [
       (EN.Certificate.SharedKeys.v33733,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove400),
       (EN.Certificate.SharedKeys.v36431,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1010)]⟩,
     ⟨(blockIndex 58), (blockIndex 259), ByShape.mark58, ByShape.mark259, ByShape.template58, [
       (EN.Certificate.SharedKeys.v33724,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove400),
       (EN.Certificate.SharedKeys.v36452,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1008)]⟩,
     ⟨(blockIndex 58), (blockIndex 260), ByShape.mark58, ByShape.mark260, ByShape.template58, [
       (EN.Certificate.SharedKeys.v33738,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove400),
       (EN.Certificate.SharedKeys.v36446,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1010)]⟩,
     ⟨(blockIndex 58), (blockIndex 261), ByShape.mark58, ByShape.mark261, ByShape.template58, [
       (EN.Certificate.SharedKeys.v33736,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove400),
       (EN.Certificate.SharedKeys.v36438,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1010)]⟩,
     ⟨(blockIndex 58), (blockIndex 262), ByShape.mark58, ByShape.mark262, ByShape.template59, [
       (EN.Certificate.SharedKeys.v30007,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove421),
       (EN.Certificate.SharedKeys.v36259,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1039)]⟩,
     ⟨(blockIndex 58), (blockIndex 263), ByShape.mark58, ByShape.mark263, ByShape.template59, [
       (EN.Certificate.SharedKeys.v30014,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove421),
       (EN.Certificate.SharedKeys.v36266,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1041)]⟩,
     ⟨(blockIndex 58), (blockIndex 264), ByShape.mark58, ByShape.mark264, ByShape.template59, [
       (EN.Certificate.SharedKeys.v29998,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove421),
       (EN.Certificate.SharedKeys.v36259,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1041)]⟩,
     ⟨(blockIndex 58), (blockIndex 265), ByShape.mark58, ByShape.mark265, ByShape.template59, [
       (EN.Certificate.SharedKeys.v30013,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove422),
       (EN.Certificate.SharedKeys.v36275,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1041)]⟩,
     ⟨(blockIndex 58), (blockIndex 266), ByShape.mark58, ByShape.mark266, ByShape.template59, [
       (EN.Certificate.SharedKeys.v30022,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove422),
       (EN.Certificate.SharedKeys.v36281,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1041)]⟩,
     ⟨(blockIndex 58), (blockIndex 267), ByShape.mark58, ByShape.mark267, ByShape.template59, [
       (EN.Certificate.SharedKeys.v30006,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove422),
       (EN.Certificate.SharedKeys.v36280,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1041)]⟩,
     ⟨(blockIndex 58), (blockIndex 268), ByShape.mark58, ByShape.mark268, ByShape.template59, [
       (EN.Certificate.SharedKeys.v29997,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove422),
       (EN.Certificate.SharedKeys.v36270,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1041)]⟩,
     ⟨(blockIndex 58), (blockIndex 269), ByShape.mark58, ByShape.mark269, ByShape.template59, [
       (EN.Certificate.SharedKeys.v30023,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove421),
       (EN.Certificate.SharedKeys.v36280,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1039)]⟩,
     ⟨(blockIndex 58), (blockIndex 270), ByShape.mark58, ByShape.mark270, ByShape.template59, [
       (EN.Certificate.SharedKeys.v30021,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove422),
       (EN.Certificate.SharedKeys.v36275,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1039)]⟩,
     ⟨(blockIndex 58), (blockIndex 271), ByShape.mark58, ByShape.mark271, ByShape.template60, [
       (EN.Certificate.SharedKeys.v30099,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove424),
       (EN.Certificate.SharedKeys.v36300,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1044)]⟩,
     ⟨(blockIndex 58), (blockIndex 272), ByShape.mark58, ByShape.mark272, ByShape.template60, [
       (EN.Certificate.SharedKeys.v30108,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove424),
       (EN.Certificate.SharedKeys.v36318,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1044)]⟩,
     ⟨(blockIndex 58), (blockIndex 273), ByShape.mark58, ByShape.mark273, ByShape.template60, [
       (EN.Certificate.SharedKeys.v30089,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove424),
       (EN.Certificate.SharedKeys.v36308,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1044)]⟩,
     ⟨(blockIndex 58), (blockIndex 274), ByShape.mark58, ByShape.mark274, ByShape.template60, [
       (EN.Certificate.SharedKeys.v30078,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove424),
       (EN.Certificate.SharedKeys.v36291,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1044)]⟩,
     ⟨(blockIndex 58), (blockIndex 275), ByShape.mark58, ByShape.mark275, ByShape.template60, [
       (EN.Certificate.SharedKeys.v30129,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove424),
       (EN.Certificate.SharedKeys.v36338,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1044)]⟩,
     ⟨(blockIndex 58), (blockIndex 276), ByShape.mark58, ByShape.mark276, ByShape.template60, [
       (EN.Certificate.SharedKeys.v30144,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove424),
       (EN.Certificate.SharedKeys.v36342,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1044)]⟩,
     ⟨(blockIndex 58), (blockIndex 277), ByShape.mark58, ByShape.mark277, ByShape.template60, [
       (EN.Certificate.SharedKeys.v30134,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove424),
       (EN.Certificate.SharedKeys.v36341,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1044)]⟩,
     ⟨(blockIndex 58), (blockIndex 278), ByShape.mark58, ByShape.mark278, ByShape.template60, [
       (EN.Certificate.SharedKeys.v30123,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove424),
       (EN.Certificate.SharedKeys.v36324,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1044)]⟩,
     ⟨(blockIndex 58), (blockIndex 279), ByShape.mark58, ByShape.mark279, ByShape.template60, [
       (EN.Certificate.SharedKeys.v30143,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove424),
       (EN.Certificate.SharedKeys.v36335,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1044)]⟩,
     ⟨(blockIndex 58), (blockIndex 280), ByShape.mark58, ByShape.mark280, ByShape.template60, [
       (EN.Certificate.SharedKeys.v30141,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove424),
       (EN.Certificate.SharedKeys.v36329,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1044)]⟩,
     ⟨(blockIndex 58), (blockIndex 281), ByShape.mark58, ByShape.mark281, ByShape.template61, [
       (EN.Certificate.SharedKeys.v34037,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove435),
       (EN.Certificate.SharedKeys.v36496,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1054)]⟩,
     ⟨(blockIndex 58), (blockIndex 282), ByShape.mark58, ByShape.mark282, ByShape.template61, [
       (EN.Certificate.SharedKeys.v34058,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove435),
       (EN.Certificate.SharedKeys.v36507,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1054)]⟩,
     ⟨(blockIndex 58), (blockIndex 283), ByShape.mark58, ByShape.mark283, ByShape.template61, [
       (EN.Certificate.SharedKeys.v34048,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove435),
       (EN.Certificate.SharedKeys.v36501,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1054)]⟩,
     ⟨(blockIndex 58), (blockIndex 284), ByShape.mark58, ByShape.mark284, ByShape.template61, [
       (EN.Certificate.SharedKeys.v34082,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove435),
       (EN.Certificate.SharedKeys.v36510,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1054)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives10560
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives10592


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 58), (blockIndex 285), ByShape.mark58, ByShape.mark285, ByShape.template61, [
      (EN.Certificate.SharedKeys.v34103,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove435),
      (EN.Certificate.SharedKeys.v36514,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1054)]⟩,
     ⟨(blockIndex 58), (blockIndex 286), ByShape.mark58, ByShape.mark286, ByShape.template61, [
       (EN.Certificate.SharedKeys.v34097,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove435),
       (EN.Certificate.SharedKeys.v36472,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1054)]⟩,
     ⟨(blockIndex 58), (blockIndex 287), ByShape.mark58, ByShape.mark287, ByShape.template61, [
       (EN.Certificate.SharedKeys.v34088,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove435),
       (EN.Certificate.SharedKeys.v36513,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1054)]⟩,
     ⟨(blockIndex 58), (blockIndex 288), ByShape.mark58, ByShape.mark288, ByShape.template61, [
       (EN.Certificate.SharedKeys.v34075,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove435),
       (EN.Certificate.SharedKeys.v36463,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1054)]⟩,
     ⟨(blockIndex 58), (blockIndex 289), ByShape.mark58, ByShape.mark289, ByShape.template61, [
       (EN.Certificate.SharedKeys.v34102,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove435),
       (EN.Certificate.SharedKeys.v36490,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1054)]⟩,
     ⟨(blockIndex 58), (blockIndex 290), ByShape.mark58, ByShape.mark290, ByShape.template61, [
       (EN.Certificate.SharedKeys.v34100,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove435),
       (EN.Certificate.SharedKeys.v36480,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1054)]⟩,
     ⟨(blockIndex 58), (blockIndex 291), ByShape.mark58, ByShape.mark291, ByShape.template62, [
       (EN.Certificate.SharedKeys.v34219,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove437),
       (EN.Certificate.SharedKeys.v36568,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1057)]⟩,
     ⟨(blockIndex 58), (blockIndex 292), ByShape.mark58, ByShape.mark292, ByShape.template62, [
       (EN.Certificate.SharedKeys.v34240,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove437),
       (EN.Certificate.SharedKeys.v36579,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1057)]⟩,
     ⟨(blockIndex 58), (blockIndex 293), ByShape.mark58, ByShape.mark293, ByShape.template62, [
       (EN.Certificate.SharedKeys.v34230,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove437),
       (EN.Certificate.SharedKeys.v36573,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1057)]⟩,
     ⟨(blockIndex 58), (blockIndex 294), ByShape.mark58, ByShape.mark294, ByShape.template62, [
       (EN.Certificate.SharedKeys.v34207,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove437),
       (EN.Certificate.SharedKeys.v36525,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1057)]⟩,
     ⟨(blockIndex 58), (blockIndex 295), ByShape.mark58, ByShape.mark295, ByShape.template62, [
       (EN.Certificate.SharedKeys.v34264,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove437),
       (EN.Certificate.SharedKeys.v36582,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1057)]⟩,
     ⟨(blockIndex 58), (blockIndex 296), ByShape.mark58, ByShape.mark296, ByShape.template62, [
       (EN.Certificate.SharedKeys.v34285,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove437),
       (EN.Certificate.SharedKeys.v36586,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1057)]⟩,
     ⟨(blockIndex 58), (blockIndex 297), ByShape.mark58, ByShape.mark297, ByShape.template62, [
       (EN.Certificate.SharedKeys.v34279,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove437),
       (EN.Certificate.SharedKeys.v36544,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1057)]⟩,
     ⟨(blockIndex 58), (blockIndex 298), ByShape.mark58, ByShape.mark298, ByShape.template62, [
       (EN.Certificate.SharedKeys.v34270,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove437),
       (EN.Certificate.SharedKeys.v36585,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1057)]⟩,
     ⟨(blockIndex 58), (blockIndex 299), ByShape.mark58, ByShape.mark299, ByShape.template62, [
       (EN.Certificate.SharedKeys.v34257,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove437),
       (EN.Certificate.SharedKeys.v36535,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1057)]⟩,
     ⟨(blockIndex 58), (blockIndex 300), ByShape.mark58, ByShape.mark300, ByShape.template62, [
       (EN.Certificate.SharedKeys.v34284,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove437),
       (EN.Certificate.SharedKeys.v36562,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1057)]⟩,
     ⟨(blockIndex 58), (blockIndex 301), ByShape.mark58, ByShape.mark301, ByShape.template62, [
       (EN.Certificate.SharedKeys.v34282,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove437),
       (EN.Certificate.SharedKeys.v36552,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1057)]⟩,
     ⟨(blockIndex 59), (blockIndex 59), ByShape.mark59, ByShape.mark59, ByShape.template63, [
       (EN.Certificate.SharedKeys.v17588,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove107),
       (EN.Certificate.SharedKeys.v25522,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove709)]⟩,
     ⟨(blockIndex 59), (blockIndex 60), ByShape.mark59, ByShape.mark60, ByShape.template63, [
       (EN.Certificate.SharedKeys.v17589,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove108),
       (EN.Certificate.SharedKeys.v25519,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove710)]⟩,
     ⟨(blockIndex 59), (blockIndex 61), ByShape.mark59, ByShape.mark61, ByShape.template64, [
       (EN.Certificate.SharedKeys.v20419,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove114),
       (EN.Certificate.SharedKeys.v29210,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove712)]⟩,
     ⟨(blockIndex 59), (blockIndex 62), ByShape.mark59, ByShape.mark62, ByShape.template64, [
       (EN.Certificate.SharedKeys.v20430,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove114),
       (EN.Certificate.SharedKeys.v29237,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove712)]⟩,
     ⟨(blockIndex 59), (blockIndex 63), ByShape.mark59, ByShape.mark63, ByShape.template64, [
       (EN.Certificate.SharedKeys.v20425,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove114),
       (EN.Certificate.SharedKeys.v29229,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove712)]⟩,
     ⟨(blockIndex 59), (blockIndex 64), ByShape.mark59, ByShape.mark64, ByShape.template64, [
       (EN.Certificate.SharedKeys.v20416,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove116),
       (EN.Certificate.SharedKeys.v29244,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove712)]⟩,
     ⟨(blockIndex 59), (blockIndex 65), ByShape.mark59, ByShape.mark65, ByShape.template64, [
       (EN.Certificate.SharedKeys.v20432,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove116),
       (EN.Certificate.SharedKeys.v29261,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove712)]⟩,
     ⟨(blockIndex 59), (blockIndex 66), ByShape.mark59, ByShape.mark66, ByShape.template64, [
       (EN.Certificate.SharedKeys.v20433,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove116),
       (EN.Certificate.SharedKeys.v29260,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove712)]⟩,
     ⟨(blockIndex 59), (blockIndex 67), ByShape.mark59, ByShape.mark67, ByShape.template64, [
       (EN.Certificate.SharedKeys.v20428,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove116),
       (EN.Certificate.SharedKeys.v29259,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove712)]⟩,
     ⟨(blockIndex 59), (blockIndex 68), ByShape.mark59, ByShape.mark68, ByShape.template64, [
       (EN.Certificate.SharedKeys.v20423,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove116),
       (EN.Certificate.SharedKeys.v29250,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove712)]⟩,
     ⟨(blockIndex 59), (blockIndex 69), ByShape.mark59, ByShape.mark69, ByShape.template65, [
       (EN.Certificate.SharedKeys.v20556,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove119),
       (EN.Certificate.SharedKeys.v29499,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove715)]⟩,
     ⟨(blockIndex 59), (blockIndex 70), ByShape.mark59, ByShape.mark70, ByShape.template65, [
       (EN.Certificate.SharedKeys.v20578,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove119),
       (EN.Certificate.SharedKeys.v29537,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove715)]⟩,
     ⟨(blockIndex 59), (blockIndex 71), ByShape.mark59, ByShape.mark71, ByShape.template65, [
       (EN.Certificate.SharedKeys.v20571,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove119),
       (EN.Certificate.SharedKeys.v29529,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove715)]⟩,
     ⟨(blockIndex 59), (blockIndex 72), ByShape.mark59, ByShape.mark72, ByShape.template65, [
       (EN.Certificate.SharedKeys.v20564,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove119),
       (EN.Certificate.SharedKeys.v29510,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove715)]⟩,
     ⟨(blockIndex 59), (blockIndex 73), ByShape.mark59, ByShape.mark73, ByShape.template65, [
       (EN.Certificate.SharedKeys.v20584,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove119),
       (EN.Certificate.SharedKeys.v29544,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove715)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives10592
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives10624


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 59), (blockIndex 74), ByShape.mark59, ByShape.mark74, ByShape.template65, [
      (EN.Certificate.SharedKeys.v20594,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove119),
      (EN.Certificate.SharedKeys.v29561,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove715)]⟩,
     ⟨(blockIndex 59), (blockIndex 75), ByShape.mark59, ByShape.mark75, ByShape.template65, [
       (EN.Certificate.SharedKeys.v20593,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove119),
       (EN.Certificate.SharedKeys.v29560,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove715)]⟩,
     ⟨(blockIndex 59), (blockIndex 76), ByShape.mark59, ByShape.mark76, ByShape.template65, [
       (EN.Certificate.SharedKeys.v20591,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove119),
       (EN.Certificate.SharedKeys.v29559,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove715)]⟩,
     ⟨(blockIndex 59), (blockIndex 77), ByShape.mark59, ByShape.mark77, ByShape.template65, [
       (EN.Certificate.SharedKeys.v20588,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove119),
       (EN.Certificate.SharedKeys.v29550,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove715)]⟩,
     ⟨(blockIndex 59), (blockIndex 78), ByShape.mark59, ByShape.mark78, ByShape.template66, [
       (EN.Certificate.SharedKeys.v07738,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 59), (blockIndex 79), ByShape.mark59, ByShape.mark79, ByShape.template67, [
       (EN.Certificate.SharedKeys.v24768,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove145),
       (EN.Certificate.SharedKeys.v33099,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove732)]⟩,
     ⟨(blockIndex 59), (blockIndex 80), ByShape.mark59, ByShape.mark80, ByShape.template66, [
       (EN.Certificate.SharedKeys.v07803,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 59), (blockIndex 81), ByShape.mark59, ByShape.mark81, ByShape.template67, [
       (EN.Certificate.SharedKeys.v24760,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove145),
       (EN.Certificate.SharedKeys.v33086,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove732)]⟩,
     ⟨(blockIndex 59), (blockIndex 82), ByShape.mark59, ByShape.mark82, ByShape.template66, [
       (EN.Certificate.SharedKeys.v07770,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 59), (blockIndex 83), ByShape.mark59, ByShape.mark83, ByShape.template67, [
       (EN.Certificate.SharedKeys.v24775,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove145),
       (EN.Certificate.SharedKeys.v33102,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove732)]⟩,
     ⟨(blockIndex 59), (blockIndex 84), ByShape.mark59, ByShape.mark84, ByShape.template66, [
       (EN.Certificate.SharedKeys.v07830,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 59), (blockIndex 85), ByShape.mark59, ByShape.mark85, ByShape.template67, [
       (EN.Certificate.SharedKeys.v24787,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove145),
       (EN.Certificate.SharedKeys.v33101,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove732)]⟩,
     ⟨(blockIndex 59), (blockIndex 86), ByShape.mark59, ByShape.mark86, ByShape.template66, [
       (EN.Certificate.SharedKeys.v07856,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 59), (blockIndex 87), ByShape.mark59, ByShape.mark87, ByShape.template67, [
       (EN.Certificate.SharedKeys.v24790,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove145),
       (EN.Certificate.SharedKeys.v33100,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove732)]⟩,
     ⟨(blockIndex 59), (blockIndex 88), ByShape.mark59, ByShape.mark88, ByShape.template66, [
       (EN.Certificate.SharedKeys.v07843,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 59), (blockIndex 89), ByShape.mark59, ByShape.mark89, ByShape.template67, [
       (EN.Certificate.SharedKeys.v24786,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove145),
       (EN.Certificate.SharedKeys.v33095,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove732)]⟩,
     ⟨(blockIndex 59), (blockIndex 90), ByShape.mark59, ByShape.mark90, ByShape.template67, [
       (EN.Certificate.SharedKeys.v24789,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove145),
       (EN.Certificate.SharedKeys.v33096,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove732)]⟩,
     ⟨(blockIndex 59), (blockIndex 91), ByShape.mark59, ByShape.mark91, ByShape.template68, [
       (EN.Certificate.SharedKeys.v24992,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove148),
       (EN.Certificate.SharedKeys.v35057,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove735)]⟩,
     ⟨(blockIndex 59), (blockIndex 92), ByShape.mark59, ByShape.mark92, ByShape.template68, [
       (EN.Certificate.SharedKeys.v24991,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove149),
       (EN.Certificate.SharedKeys.v35069,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove735)]⟩,
     ⟨(blockIndex 59), (blockIndex 93), ByShape.mark59, ByShape.mark93, ByShape.template68, [
       (EN.Certificate.SharedKeys.v24999,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove149),
       (EN.Certificate.SharedKeys.v35063,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove735)]⟩,
     ⟨(blockIndex 59), (blockIndex 94), ByShape.mark59, ByShape.mark94, ByShape.template68, [
       (EN.Certificate.SharedKeys.v25000,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove148),
       (EN.Certificate.SharedKeys.v35050,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove735)]⟩,
     ⟨(blockIndex 59), (blockIndex 95), ByShape.mark59, ByShape.mark95, ByShape.template68, [
       (EN.Certificate.SharedKeys.v25009,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove148),
       (EN.Certificate.SharedKeys.v35075,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove735)]⟩,
     ⟨(blockIndex 59), (blockIndex 96), ByShape.mark59, ByShape.mark96, ByShape.template68, [
       (EN.Certificate.SharedKeys.v25012,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove149),
       (EN.Certificate.SharedKeys.v35082,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove735)]⟩,
     ⟨(blockIndex 59), (blockIndex 97), ByShape.mark59, ByShape.mark97, ByShape.template68, [
       (EN.Certificate.SharedKeys.v25008,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove149),
       (EN.Certificate.SharedKeys.v35078,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove735)]⟩,
     ⟨(blockIndex 59), (blockIndex 98), ByShape.mark59, ByShape.mark98, ByShape.template68, [
       (EN.Certificate.SharedKeys.v25011,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove149),
       (EN.Certificate.SharedKeys.v35080,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove735)]⟩,
     ⟨(blockIndex 59), (blockIndex 99), ByShape.mark59, ByShape.mark99, ByShape.template69, [
       (EN.Certificate.SharedKeys.v27786,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove157),
       (EN.Certificate.SharedKeys.v35760,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove750)]⟩,
     ⟨(blockIndex 59), (blockIndex 100), ByShape.mark59, ByShape.mark100, ByShape.template69, [
       (EN.Certificate.SharedKeys.v27794,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove157),
       (EN.Certificate.SharedKeys.v35769,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove746)]⟩,
     ⟨(blockIndex 59), (blockIndex 101), ByShape.mark59, ByShape.mark101, ByShape.template69, [
       (EN.Certificate.SharedKeys.v27806,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove157),
       (EN.Certificate.SharedKeys.v35764,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove746)]⟩,
     ⟨(blockIndex 59), (blockIndex 102), ByShape.mark59, ByShape.mark102, ByShape.template69, [
       (EN.Certificate.SharedKeys.v27794,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove158),
       (EN.Certificate.SharedKeys.v35769,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove750)]⟩,
     ⟨(blockIndex 59), (blockIndex 103), ByShape.mark59, ByShape.mark103, ByShape.template69, [
       (EN.Certificate.SharedKeys.v27806,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove158),
       (EN.Certificate.SharedKeys.v35764,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove750)]⟩,
     ⟨(blockIndex 59), (blockIndex 104), ByShape.mark59, ByShape.mark104, ByShape.template69, [
       (EN.Certificate.SharedKeys.v27801,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove158),
       (EN.Certificate.SharedKeys.v35770,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove752)]⟩,
     ⟨(blockIndex 59), (blockIndex 105), ByShape.mark59, ByShape.mark105, ByShape.template69, [
       (EN.Certificate.SharedKeys.v27809,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove157),
       (EN.Certificate.SharedKeys.v35771,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove750)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives10624
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives10656


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 59), (blockIndex 106), ByShape.mark59, ByShape.mark106, ByShape.template69, [
      (EN.Certificate.SharedKeys.v27810,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove158),
      (EN.Certificate.SharedKeys.v35772,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove750)]⟩,
     ⟨(blockIndex 59), (blockIndex 107), ByShape.mark59, ByShape.mark107, ByShape.template70, [
       (EN.Certificate.SharedKeys.v27973,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove160),
       (EN.Certificate.SharedKeys.v35789,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove755)]⟩,
     ⟨(blockIndex 59), (blockIndex 108), ByShape.mark59, ByShape.mark108, ByShape.template70, [
       (EN.Certificate.SharedKeys.v27983,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove160),
       (EN.Certificate.SharedKeys.v35804,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove755)]⟩,
     ⟨(blockIndex 59), (blockIndex 109), ByShape.mark59, ByShape.mark109, ByShape.template70, [
       (EN.Certificate.SharedKeys.v28007,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove160),
       (EN.Certificate.SharedKeys.v35796,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove755)]⟩,
     ⟨(blockIndex 59), (blockIndex 110), ByShape.mark59, ByShape.mark110, ByShape.template70, [
       (EN.Certificate.SharedKeys.v27992,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove160),
       (EN.Certificate.SharedKeys.v35781,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove755)]⟩,
     ⟨(blockIndex 59), (blockIndex 111), ByShape.mark59, ByShape.mark111, ByShape.template70, [
       (EN.Certificate.SharedKeys.v28013,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove160),
       (EN.Certificate.SharedKeys.v35819,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove755)]⟩,
     ⟨(blockIndex 59), (blockIndex 112), ByShape.mark59, ByShape.mark112, ByShape.template70, [
       (EN.Certificate.SharedKeys.v28022,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove160),
       (EN.Certificate.SharedKeys.v35823,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove755)]⟩,
     ⟨(blockIndex 59), (blockIndex 113), ByShape.mark59, ByShape.mark113, ByShape.template70, [
       (EN.Certificate.SharedKeys.v28018,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove160),
       (EN.Certificate.SharedKeys.v35810,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove755)]⟩,
     ⟨(blockIndex 59), (blockIndex 114), ByShape.mark59, ByShape.mark114, ByShape.template70, [
       (EN.Certificate.SharedKeys.v28025,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove160),
       (EN.Certificate.SharedKeys.v35821,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove755)]⟩,
     ⟨(blockIndex 59), (blockIndex 115), ByShape.mark59, ByShape.mark115, ByShape.template70, [
       (EN.Certificate.SharedKeys.v28027,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove160),
       (EN.Certificate.SharedKeys.v35815,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove755)]⟩,
     ⟨(blockIndex 59), (blockIndex 116), ByShape.mark59, ByShape.mark116, ByShape.template71, [
       (EN.Certificate.SharedKeys.v25367,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove190),
       (EN.Certificate.SharedKeys.v35255,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove775)]⟩,
     ⟨(blockIndex 59), (blockIndex 117), ByShape.mark59, ByShape.mark117, ByShape.template71, [
       (EN.Certificate.SharedKeys.v25366,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove191),
       (EN.Certificate.SharedKeys.v35269,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove775)]⟩,
     ⟨(blockIndex 59), (blockIndex 118), ByShape.mark59, ByShape.mark118, ByShape.template71, [
       (EN.Certificate.SharedKeys.v25368,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove191),
       (EN.Certificate.SharedKeys.v35262,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove775)]⟩,
     ⟨(blockIndex 59), (blockIndex 119), ByShape.mark59, ByShape.mark119, ByShape.template71, [
       (EN.Certificate.SharedKeys.v25363,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove191),
       (EN.Certificate.SharedKeys.v35280,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove775)]⟩,
     ⟨(blockIndex 59), (blockIndex 120), ByShape.mark59, ByShape.mark120, ByShape.template71, [
       (EN.Certificate.SharedKeys.v25371,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove191),
       (EN.Certificate.SharedKeys.v35287,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove775)]⟩,
     ⟨(blockIndex 59), (blockIndex 121), ByShape.mark59, ByShape.mark121, ByShape.template71, [
       (EN.Certificate.SharedKeys.v25362,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove191),
       (EN.Certificate.SharedKeys.v35283,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove775)]⟩,
     ⟨(blockIndex 59), (blockIndex 122), ByShape.mark59, ByShape.mark122, ByShape.template71, [
       (EN.Certificate.SharedKeys.v25364,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove191),
       (EN.Certificate.SharedKeys.v35276,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove775)]⟩,
     ⟨(blockIndex 59), (blockIndex 123), ByShape.mark59, ByShape.mark123, ByShape.template71, [
       (EN.Certificate.SharedKeys.v25370,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove191),
       (EN.Certificate.SharedKeys.v35285,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove775)]⟩,
     ⟨(blockIndex 59), (blockIndex 124), ByShape.mark59, ByShape.mark124, ByShape.template72, [
       (EN.Certificate.SharedKeys.v25485,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove194),
       (EN.Certificate.SharedKeys.v35357,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove778)]⟩,
     ⟨(blockIndex 59), (blockIndex 125), ByShape.mark59, ByShape.mark125, ByShape.template72, [
       (EN.Certificate.SharedKeys.v25494,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove194),
       (EN.Certificate.SharedKeys.v35371,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove778)]⟩,
     ⟨(blockIndex 59), (blockIndex 126), ByShape.mark59, ByShape.mark126, ByShape.template72, [
       (EN.Certificate.SharedKeys.v25502,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove194),
       (EN.Certificate.SharedKeys.v35364,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove778)]⟩,
     ⟨(blockIndex 59), (blockIndex 127), ByShape.mark59, ByShape.mark127, ByShape.template72, [
       (EN.Certificate.SharedKeys.v25495,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove195),
       (EN.Certificate.SharedKeys.v35349,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove778)]⟩,
     ⟨(blockIndex 59), (blockIndex 128), ByShape.mark59, ByShape.mark128, ByShape.template72, [
       (EN.Certificate.SharedKeys.v25513,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove194),
       (EN.Certificate.SharedKeys.v35382,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove778)]⟩,
     ⟨(blockIndex 59), (blockIndex 129), ByShape.mark59, ByShape.mark129, ByShape.template72, [
       (EN.Certificate.SharedKeys.v25520,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove194),
       (EN.Certificate.SharedKeys.v35389,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove778)]⟩,
     ⟨(blockIndex 59), (blockIndex 130), ByShape.mark59, ByShape.mark130, ByShape.template72, [
       (EN.Certificate.SharedKeys.v25517,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove194),
       (EN.Certificate.SharedKeys.v35385,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove778)]⟩,
     ⟨(blockIndex 59), (blockIndex 131), ByShape.mark59, ByShape.mark131, ByShape.template72, [
       (EN.Certificate.SharedKeys.v25518,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove194),
       (EN.Certificate.SharedKeys.v35378,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove778)]⟩,
     ⟨(blockIndex 59), (blockIndex 132), ByShape.mark59, ByShape.mark132, ByShape.template72, [
       (EN.Certificate.SharedKeys.v25521,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove194),
       (EN.Certificate.SharedKeys.v35387,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove778)]⟩,
     ⟨(blockIndex 59), (blockIndex 133), ByShape.mark59, ByShape.mark133, ByShape.template73, [
       (EN.Certificate.SharedKeys.v29209,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v36003,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove787)]⟩,
     ⟨(blockIndex 59), (blockIndex 134), ByShape.mark59, ByShape.mark134, ByShape.template73, [
       (EN.Certificate.SharedKeys.v29219,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v36015,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove787)]⟩,
     ⟨(blockIndex 59), (blockIndex 135), ByShape.mark59, ByShape.mark135, ByShape.template73, [
       (EN.Certificate.SharedKeys.v29228,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v36009,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove787)]⟩,
     ⟨(blockIndex 59), (blockIndex 136), ByShape.mark59, ByShape.mark136, ByShape.template73, [
       (EN.Certificate.SharedKeys.v29243,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v36023,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove787)]⟩,
     ⟨(blockIndex 59), (blockIndex 137), ByShape.mark59, ByShape.mark137, ByShape.template73, [
       (EN.Certificate.SharedKeys.v29257,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v36031,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove787)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives10656
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives10688


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 59), (blockIndex 138), ByShape.mark59, ByShape.mark138, ByShape.template73, [
      (EN.Certificate.SharedKeys.v29256,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove206),
      (EN.Certificate.SharedKeys.v36025,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove789)]⟩,
     ⟨(blockIndex 59), (blockIndex 139), ByShape.mark59, ByShape.mark139, ByShape.template73, [
       (EN.Certificate.SharedKeys.v29254,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v36027,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove787)]⟩,
     ⟨(blockIndex 59), (blockIndex 140), ByShape.mark59, ByShape.mark140, ByShape.template73, [
       (EN.Certificate.SharedKeys.v29249,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v36020,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove787)]⟩,
     ⟨(blockIndex 59), (blockIndex 141), ByShape.mark59, ByShape.mark141, ByShape.template73, [
       (EN.Certificate.SharedKeys.v29258,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v36029,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove787)]⟩,
     ⟨(blockIndex 59), (blockIndex 142), ByShape.mark59, ByShape.mark142, ByShape.template74, [
       (EN.Certificate.SharedKeys.v29498,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove208),
       (EN.Certificate.SharedKeys.v36050,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove792)]⟩,
     ⟨(blockIndex 59), (blockIndex 143), ByShape.mark59, ByShape.mark143, ByShape.template74, [
       (EN.Certificate.SharedKeys.v29519,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove208),
       (EN.Certificate.SharedKeys.v36067,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove792)]⟩,
     ⟨(blockIndex 59), (blockIndex 144), ByShape.mark59, ByShape.mark144, ByShape.template74, [
       (EN.Certificate.SharedKeys.v29528,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove208),
       (EN.Certificate.SharedKeys.v36058,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove792)]⟩,
     ⟨(blockIndex 59), (blockIndex 145), ByShape.mark59, ByShape.mark145, ByShape.template74, [
       (EN.Certificate.SharedKeys.v29509,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove208),
       (EN.Certificate.SharedKeys.v36041,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove792)]⟩,
     ⟨(blockIndex 59), (blockIndex 146), ByShape.mark59, ByShape.mark146, ByShape.template74, [
       (EN.Certificate.SharedKeys.v29543,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove208),
       (EN.Certificate.SharedKeys.v36088,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove792)]⟩,
     ⟨(blockIndex 59), (blockIndex 147), ByShape.mark59, ByShape.mark147, ByShape.template74, [
       (EN.Certificate.SharedKeys.v29557,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove208),
       (EN.Certificate.SharedKeys.v36092,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove792)]⟩,
     ⟨(blockIndex 59), (blockIndex 148), ByShape.mark59, ByShape.mark148, ByShape.template74, [
       (EN.Certificate.SharedKeys.v29556,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove208),
       (EN.Certificate.SharedKeys.v36079,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove792)]⟩,
     ⟨(blockIndex 59), (blockIndex 149), ByShape.mark59, ByShape.mark149, ByShape.template74, [
       (EN.Certificate.SharedKeys.v29554,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove208),
       (EN.Certificate.SharedKeys.v36090,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove792)]⟩,
     ⟨(blockIndex 59), (blockIndex 150), ByShape.mark59, ByShape.mark150, ByShape.template74, [
       (EN.Certificate.SharedKeys.v29549,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove208),
       (EN.Certificate.SharedKeys.v36074,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove792)]⟩,
     ⟨(blockIndex 59), (blockIndex 151), ByShape.mark59, ByShape.mark151, ByShape.template74, [
       (EN.Certificate.SharedKeys.v29558,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove208),
       (EN.Certificate.SharedKeys.v36084,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove792)]⟩,
     ⟨(blockIndex 59), (blockIndex 152), ByShape.mark59, ByShape.mark152, ByShape.template75, [
       (EN.Certificate.SharedKeys.v07739,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 59), (blockIndex 153), ByShape.mark59, ByShape.mark153, ByShape.template76, [
       (EN.Certificate.SharedKeys.v20043,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove259),
       (EN.Certificate.SharedKeys.v29722,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove856)]⟩,
     ⟨(blockIndex 59), (blockIndex 154), ByShape.mark59, ByShape.mark154, ByShape.template75, [
       (EN.Certificate.SharedKeys.v07804,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 59), (blockIndex 155), ByShape.mark59, ByShape.mark155, ByShape.template76, [
       (EN.Certificate.SharedKeys.v20049,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove259),
       (EN.Certificate.SharedKeys.v29729,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove856)]⟩,
     ⟨(blockIndex 59), (blockIndex 156), ByShape.mark59, ByShape.mark156, ByShape.template75, [
       (EN.Certificate.SharedKeys.v07771,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 59), (blockIndex 157), ByShape.mark59, ByShape.mark157, ByShape.template76, [
       (EN.Certificate.SharedKeys.v20037,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove259),
       (EN.Certificate.SharedKeys.v29705,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove856)]⟩,
     ⟨(blockIndex 59), (blockIndex 158), ByShape.mark59, ByShape.mark158, ByShape.template75, [
       (EN.Certificate.SharedKeys.v07831,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 59), (blockIndex 159), ByShape.mark59, ByShape.mark159, ByShape.template76, [
       (EN.Certificate.SharedKeys.v20054,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove259),
       (EN.Certificate.SharedKeys.v29740,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove856)]⟩,
     ⟨(blockIndex 59), (blockIndex 160), ByShape.mark59, ByShape.mark160, ByShape.template75, [
       (EN.Certificate.SharedKeys.v07857,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 59), (blockIndex 161), ByShape.mark59, ByShape.mark161, ByShape.template76, [
       (EN.Certificate.SharedKeys.v20059,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove259),
       (EN.Certificate.SharedKeys.v29746,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove856)]⟩,
     ⟨(blockIndex 59), (blockIndex 162), ByShape.mark59, ByShape.mark162, ByShape.template75, [
       (EN.Certificate.SharedKeys.v07844,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 59), (blockIndex 163), ByShape.mark59, ByShape.mark163, ByShape.template76, [
       (EN.Certificate.SharedKeys.v20057,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove259),
       (EN.Certificate.SharedKeys.v29744,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove856)]⟩,
     ⟨(blockIndex 59), (blockIndex 164), ByShape.mark59, ByShape.mark164, ByShape.template76, [
       (EN.Certificate.SharedKeys.v20060,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove259),
       (EN.Certificate.SharedKeys.v29745,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove856)]⟩,
     ⟨(blockIndex 59), (blockIndex 165), ByShape.mark59, ByShape.mark165, ByShape.template77, [
       (EN.Certificate.SharedKeys.v20287,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove262),
       (EN.Certificate.SharedKeys.v29836,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove858)]⟩,
     ⟨(blockIndex 59), (blockIndex 166), ByShape.mark59, ByShape.mark166, ByShape.template77, [
       (EN.Certificate.SharedKeys.v20299,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove262),
       (EN.Certificate.SharedKeys.v29842,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove859)]⟩,
     ⟨(blockIndex 59), (blockIndex 167), ByShape.mark59, ByShape.mark167, ByShape.template77, [
       (EN.Certificate.SharedKeys.v20280,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove262),
       (EN.Certificate.SharedKeys.v29827,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove859)]⟩,
     ⟨(blockIndex 59), (blockIndex 168), ByShape.mark59, ByShape.mark168, ByShape.template77, [
       (EN.Certificate.SharedKeys.v20293,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove262),
       (EN.Certificate.SharedKeys.v29827,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove858)]⟩,
     ⟨(blockIndex 59), (blockIndex 169), ByShape.mark59, ByShape.mark169, ByShape.template77, [
       (EN.Certificate.SharedKeys.v20304,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove262),
       (EN.Certificate.SharedKeys.v29847,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove858)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives10688
end
end

section
section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives10720


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 59), (blockIndex 170), ByShape.mark59, ByShape.mark170, ByShape.template77, [
      (EN.Certificate.SharedKeys.v20309,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove262),
      (EN.Certificate.SharedKeys.v29853,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove859)]⟩,
     ⟨(blockIndex 59), (blockIndex 171), ByShape.mark59, ByShape.mark171, ByShape.template77, [
       (EN.Certificate.SharedKeys.v20307,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove262),
       (EN.Certificate.SharedKeys.v29851,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove859)]⟩,
     ⟨(blockIndex 59), (blockIndex 172), ByShape.mark59, ByShape.mark172, ByShape.template77, [
       (EN.Certificate.SharedKeys.v20310,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove262),
       (EN.Certificate.SharedKeys.v29852,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove859)]⟩,
     ⟨(blockIndex 59), (blockIndex 173), ByShape.mark59, ByShape.mark173, ByShape.template78, [
       (EN.Certificate.SharedKeys.v23693,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove269),
       (EN.Certificate.SharedKeys.v33524,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove871)]⟩,
     ⟨(blockIndex 59), (blockIndex 174), ByShape.mark59, ByShape.mark174, ByShape.template78, [
       (EN.Certificate.SharedKeys.v23707,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove269),
       (EN.Certificate.SharedKeys.v33551,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove871)]⟩,
     ⟨(blockIndex 59), (blockIndex 175), ByShape.mark59, ByShape.mark175, ByShape.template78, [
       (EN.Certificate.SharedKeys.v23700,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove269),
       (EN.Certificate.SharedKeys.v33534,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove871)]⟩,
     ⟨(blockIndex 59), (blockIndex 176), ByShape.mark59, ByShape.mark176, ByShape.template78, [
       (EN.Certificate.SharedKeys.v23713,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove269),
       (EN.Certificate.SharedKeys.v33558,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove871)]⟩,
     ⟨(blockIndex 59), (blockIndex 177), ByShape.mark59, ByShape.mark177, ByShape.template78, [
       (EN.Certificate.SharedKeys.v23719,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove269),
       (EN.Certificate.SharedKeys.v33573,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove871)]⟩,
     ⟨(blockIndex 59), (blockIndex 178), ByShape.mark59, ByShape.mark178, ByShape.template78, [
       (EN.Certificate.SharedKeys.v23720,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove269),
       (EN.Certificate.SharedKeys.v33570,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove871)]⟩,
     ⟨(blockIndex 59), (blockIndex 179), ByShape.mark59, ByShape.mark179, ByShape.template78, [
       (EN.Certificate.SharedKeys.v23717,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove269),
       (EN.Certificate.SharedKeys.v33569,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove871)]⟩,
     ⟨(blockIndex 59), (blockIndex 180), ByShape.mark59, ByShape.mark180, ByShape.template78, [
       (EN.Certificate.SharedKeys.v23721,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove269),
       (EN.Certificate.SharedKeys.v33571,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove871)]⟩,
     ⟨(blockIndex 59), (blockIndex 181), ByShape.mark59, ByShape.mark181, ByShape.template82, [
       (EN.Certificate.SharedKeys.v23841,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove273),
       (EN.Certificate.SharedKeys.v33680,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove874)]⟩,
     ⟨(blockIndex 59), (blockIndex 182), ByShape.mark59, ByShape.mark182, ByShape.template82, [
       (EN.Certificate.SharedKeys.v23855,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove273),
       (EN.Certificate.SharedKeys.v33707,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove874)]⟩,
     ⟨(blockIndex 59), (blockIndex 183), ByShape.mark59, ByShape.mark183, ByShape.template82, [
       (EN.Certificate.SharedKeys.v23848,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove273),
       (EN.Certificate.SharedKeys.v33690,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove874)]⟩,
     ⟨(blockIndex 59), (blockIndex 184), ByShape.mark59, ByShape.mark184, ByShape.template82, [
       (EN.Certificate.SharedKeys.v23848,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove274),
       (EN.Certificate.SharedKeys.v33669,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove874)]⟩,
     ⟨(blockIndex 59), (blockIndex 185), ByShape.mark59, ByShape.mark185, ByShape.template82, [
       (EN.Certificate.SharedKeys.v23860,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove273),
       (EN.Certificate.SharedKeys.v33714,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove874)]⟩,
     ⟨(blockIndex 59), (blockIndex 186), ByShape.mark59, ByShape.mark186, ByShape.template82, [
       (EN.Certificate.SharedKeys.v23865,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove273),
       (EN.Certificate.SharedKeys.v33729,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove874)]⟩,
     ⟨(blockIndex 59), (blockIndex 187), ByShape.mark59, ByShape.mark187, ByShape.template82, [
       (EN.Certificate.SharedKeys.v23865,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove274),
       (EN.Certificate.SharedKeys.v33726,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove874)]⟩,
     ⟨(blockIndex 59), (blockIndex 188), ByShape.mark59, ByShape.mark188, ByShape.template82, [
       (EN.Certificate.SharedKeys.v23863,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove273),
       (EN.Certificate.SharedKeys.v33725,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove874)]⟩,
     ⟨(blockIndex 59), (blockIndex 189), ByShape.mark59, ByShape.mark189, ByShape.template82, [
       (EN.Certificate.SharedKeys.v23866,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove273),
       (EN.Certificate.SharedKeys.v33727,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove874)]⟩,
     ⟨(blockIndex 59), (blockIndex 190), ByShape.mark59, ByShape.mark190, ByShape.template83, [
       (EN.Certificate.SharedKeys.v20481,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove295),
       (EN.Certificate.SharedKeys.v30004,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove898)]⟩,
     ⟨(blockIndex 59), (blockIndex 191), ByShape.mark59, ByShape.mark191, ByShape.template83, [
       (EN.Certificate.SharedKeys.v20482,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove295),
       (EN.Certificate.SharedKeys.v30016,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove898)]⟩,
     ⟨(blockIndex 59), (blockIndex 192), ByShape.mark59, ByShape.mark192, ByShape.template83, [
       (EN.Certificate.SharedKeys.v20480,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove295),
       (EN.Certificate.SharedKeys.v29995,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove898)]⟩,
     ⟨(blockIndex 59), (blockIndex 193), ByShape.mark59, ByShape.mark193, ByShape.template83, [
       (EN.Certificate.SharedKeys.v20465,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove295),
       (EN.Certificate.SharedKeys.v30009,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove899)]⟩,
     ⟨(blockIndex 59), (blockIndex 194), ByShape.mark59, ByShape.mark194, ByShape.template83, [
       (EN.Certificate.SharedKeys.v20484,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove295),
       (EN.Certificate.SharedKeys.v30018,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove899)]⟩,
     ⟨(blockIndex 59), (blockIndex 195), ByShape.mark59, ByShape.mark195, ByShape.template83, [
       (EN.Certificate.SharedKeys.v20478,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove295),
       (EN.Certificate.SharedKeys.v30015,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove899)]⟩,
     ⟨(blockIndex 59), (blockIndex 196), ByShape.mark59, ByShape.mark196, ByShape.template83, [
       (EN.Certificate.SharedKeys.v20472,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove295),
       (EN.Certificate.SharedKeys.v29991,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove899)]⟩,
     ⟨(blockIndex 59), (blockIndex 197), ByShape.mark59, ByShape.mark197, ByShape.template83, [
       (EN.Certificate.SharedKeys.v20485,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove295),
       (EN.Certificate.SharedKeys.v30017,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove899)]⟩,
     ⟨(blockIndex 59), (blockIndex 198), ByShape.mark59, ByShape.mark198, ByShape.template52, [
       (EN.Certificate.SharedKeys.v20701,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove299),
       (EN.Certificate.SharedKeys.v30096,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove901)]⟩,
     ⟨(blockIndex 59), (blockIndex 199), ByShape.mark59, ByShape.mark199, ByShape.template52, [
       (EN.Certificate.SharedKeys.v20707,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove299),
       (EN.Certificate.SharedKeys.v30113,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove901)]⟩,
     ⟨(blockIndex 59), (blockIndex 200), ByShape.mark59, ByShape.mark200, ByShape.template52, [
       (EN.Certificate.SharedKeys.v20694,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove299),
       (EN.Certificate.SharedKeys.v30086,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove901)]⟩,
     ⟨(blockIndex 59), (blockIndex 201), ByShape.mark59, ByShape.mark201, ByShape.template52, [
       (EN.Certificate.SharedKeys.v20701,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove301),
       (EN.Certificate.SharedKeys.v30075,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove901)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives10720
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives10752


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 59), (blockIndex 202), ByShape.mark59, ByShape.mark202, ByShape.template52, [
      (EN.Certificate.SharedKeys.v20712,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove299),
      (EN.Certificate.SharedKeys.v30126,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove901)]⟩,
     ⟨(blockIndex 59), (blockIndex 203), ByShape.mark59, ByShape.mark203, ByShape.template52, [
       (EN.Certificate.SharedKeys.v20717,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove299),
       (EN.Certificate.SharedKeys.v30138,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove901)]⟩,
     ⟨(blockIndex 59), (blockIndex 204), ByShape.mark59, ByShape.mark204, ByShape.template52, [
       (EN.Certificate.SharedKeys.v20715,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove299),
       (EN.Certificate.SharedKeys.v30135,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove901)]⟩,
     ⟨(blockIndex 59), (blockIndex 205), ByShape.mark59, ByShape.mark205, ByShape.template52, [
       (EN.Certificate.SharedKeys.v20712,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove301),
       (EN.Certificate.SharedKeys.v30120,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove901)]⟩,
     ⟨(blockIndex 59), (blockIndex 206), ByShape.mark59, ByShape.mark206, ByShape.template52, [
       (EN.Certificate.SharedKeys.v20717,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove301),
       (EN.Certificate.SharedKeys.v30136,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove901)]⟩,
     ⟨(blockIndex 59), (blockIndex 207), ByShape.mark59, ByShape.mark207, ByShape.template53, [
       (EN.Certificate.SharedKeys.v23961,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove309),
       (EN.Certificate.SharedKeys.v34033,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove912)]⟩,
     ⟨(blockIndex 59), (blockIndex 208), ByShape.mark59, ByShape.mark208, ByShape.template53, [
       (EN.Certificate.SharedKeys.v23974,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove309),
       (EN.Certificate.SharedKeys.v34063,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove912)]⟩,
     ⟨(blockIndex 59), (blockIndex 209), ByShape.mark59, ByShape.mark209, ByShape.template53, [
       (EN.Certificate.SharedKeys.v23968,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove309),
       (EN.Certificate.SharedKeys.v34044,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove912)]⟩,
     ⟨(blockIndex 59), (blockIndex 210), ByShape.mark59, ByShape.mark210, ByShape.template53, [
       (EN.Certificate.SharedKeys.v23958,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove311),
       (EN.Certificate.SharedKeys.v34078,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove912)]⟩,
     ⟨(blockIndex 59), (blockIndex 211), ByShape.mark59, ByShape.mark211, ByShape.template53, [
       (EN.Certificate.SharedKeys.v23976,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove311),
       (EN.Certificate.SharedKeys.v34093,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove912)]⟩,
     ⟨(blockIndex 59), (blockIndex 212), ByShape.mark59, ByShape.mark212, ByShape.template53, [
       (EN.Certificate.SharedKeys.v23977,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove311),
       (EN.Certificate.SharedKeys.v34090,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove912)]⟩,
     ⟨(blockIndex 59), (blockIndex 213), ByShape.mark59, ByShape.mark213, ByShape.template53, [
       (EN.Certificate.SharedKeys.v23972,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove311),
       (EN.Certificate.SharedKeys.v34089,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove912)]⟩,
     ⟨(blockIndex 59), (blockIndex 214), ByShape.mark59, ByShape.mark214, ByShape.template53, [
       (EN.Certificate.SharedKeys.v23966,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove311),
       (EN.Certificate.SharedKeys.v34071,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove912)]⟩,
     ⟨(blockIndex 59), (blockIndex 215), ByShape.mark59, ByShape.mark215, ByShape.template53, [
       (EN.Certificate.SharedKeys.v23978,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove311),
       (EN.Certificate.SharedKeys.v34091,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove912)]⟩,
     ⟨(blockIndex 59), (blockIndex 216), ByShape.mark59, ByShape.mark216, ByShape.template54, [
       (EN.Certificate.SharedKeys.v24022,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v34215,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove914)]⟩,
     ⟨(blockIndex 59), (blockIndex 217), ByShape.mark59, ByShape.mark217, ByShape.template54, [
       (EN.Certificate.SharedKeys.v24035,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v34245,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove914)]⟩,
     ⟨(blockIndex 59), (blockIndex 218), ByShape.mark59, ByShape.mark218, ByShape.template54, [
       (EN.Certificate.SharedKeys.v24029,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v34226,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove914)]⟩,
     ⟨(blockIndex 59), (blockIndex 219), ByShape.mark59, ByShape.mark219, ByShape.template54, [
       (EN.Certificate.SharedKeys.v24022,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove317),
       (EN.Certificate.SharedKeys.v34203,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove914)]⟩,
     ⟨(blockIndex 59), (blockIndex 220), ByShape.mark59, ByShape.mark220, ByShape.template54, [
       (EN.Certificate.SharedKeys.v24041,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v34260,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove914)]⟩,
     ⟨(blockIndex 59), (blockIndex 221), ByShape.mark59, ByShape.mark221, ByShape.template54, [
       (EN.Certificate.SharedKeys.v24048,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v34275,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove914)]⟩,
     ⟨(blockIndex 59), (blockIndex 222), ByShape.mark59, ByShape.mark222, ByShape.template54, [
       (EN.Certificate.SharedKeys.v24047,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v34272,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove914)]⟩,
     ⟨(blockIndex 59), (blockIndex 223), ByShape.mark59, ByShape.mark223, ByShape.template54, [
       (EN.Certificate.SharedKeys.v24045,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v34271,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove914)]⟩,
     ⟨(blockIndex 59), (blockIndex 224), ByShape.mark59, ByShape.mark224, ByShape.template54, [
       (EN.Certificate.SharedKeys.v24041,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove317),
       (EN.Certificate.SharedKeys.v34253,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove914)]⟩,
     ⟨(blockIndex 59), (blockIndex 225), ByShape.mark59, ByShape.mark225, ByShape.template54, [
       (EN.Certificate.SharedKeys.v24048,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove317),
       (EN.Certificate.SharedKeys.v34273,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove914)]⟩,
     ⟨(blockIndex 59), (blockIndex 226), ByShape.mark59, ByShape.mark226, ByShape.template55, [
       (EN.Certificate.SharedKeys.v29720,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove386),
       (EN.Certificate.SharedKeys.v36146,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove987)]⟩,
     ⟨(blockIndex 59), (blockIndex 227), ByShape.mark59, ByShape.mark227, ByShape.template55, [
       (EN.Certificate.SharedKeys.v29712,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove386),
       (EN.Certificate.SharedKeys.v36151,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove989)]⟩,
     ⟨(blockIndex 59), (blockIndex 228), ByShape.mark59, ByShape.mark228, ByShape.template55, [
       (EN.Certificate.SharedKeys.v29703,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove386),
       (EN.Certificate.SharedKeys.v36144,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove989)]⟩,
     ⟨(blockIndex 59), (blockIndex 229), ByShape.mark59, ByShape.mark229, ByShape.template55, [
       (EN.Certificate.SharedKeys.v29734,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove386),
       (EN.Certificate.SharedKeys.v36155,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove989)]⟩,
     ⟨(blockIndex 59), (blockIndex 230), ByShape.mark59, ByShape.mark230, ByShape.template55, [
       (EN.Certificate.SharedKeys.v29737,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove386),
       (EN.Certificate.SharedKeys.v36163,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove989)]⟩,
     ⟨(blockIndex 59), (blockIndex 231), ByShape.mark59, ByShape.mark231, ByShape.template55, [
       (EN.Certificate.SharedKeys.v29733,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove386),
       (EN.Certificate.SharedKeys.v36159,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove989)]⟩,
     ⟨(blockIndex 59), (blockIndex 232), ByShape.mark59, ByShape.mark232, ByShape.template55, [
       (EN.Certificate.SharedKeys.v29738,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove386),
       (EN.Certificate.SharedKeys.v36161,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove989)]⟩,
     ⟨(blockIndex 59), (blockIndex 233), ByShape.mark59, ByShape.mark233, ByShape.template55, [
       (EN.Certificate.SharedKeys.v29736,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove386),
       (EN.Certificate.SharedKeys.v36157,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove987)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives10752
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives10784


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 59), (blockIndex 234), ByShape.mark59, ByShape.mark234, ByShape.template56, [
      (EN.Certificate.SharedKeys.v29835,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove389),
      (EN.Certificate.SharedKeys.v36180,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove992)]⟩,
     ⟨(blockIndex 59), (blockIndex 235), ByShape.mark59, ByShape.mark235, ByShape.template56, [
       (EN.Certificate.SharedKeys.v29834,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove390),
       (EN.Certificate.SharedKeys.v36195,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove992)]⟩,
     ⟨(blockIndex 59), (blockIndex 236), ByShape.mark59, ByShape.mark236, ByShape.template56, [
       (EN.Certificate.SharedKeys.v29825,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove390),
       (EN.Certificate.SharedKeys.v36187,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove992)]⟩,
     ⟨(blockIndex 59), (blockIndex 237), ByShape.mark59, ByShape.mark237, ByShape.template56, [
       (EN.Certificate.SharedKeys.v29826,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove389),
       (EN.Certificate.SharedKeys.v36172,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove992)]⟩,
     ⟨(blockIndex 59), (blockIndex 238), ByShape.mark59, ByShape.mark238, ByShape.template56, [
       (EN.Certificate.SharedKeys.v29846,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove390),
       (EN.Certificate.SharedKeys.v36210,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove992)]⟩,
     ⟨(blockIndex 59), (blockIndex 239), ByShape.mark59, ByShape.mark239, ByShape.template56, [
       (EN.Certificate.SharedKeys.v29849,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove390),
       (EN.Certificate.SharedKeys.v36214,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove992)]⟩,
     ⟨(blockIndex 59), (blockIndex 240), ByShape.mark59, ByShape.mark240, ByShape.template56, [
       (EN.Certificate.SharedKeys.v29845,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove390),
       (EN.Certificate.SharedKeys.v36212,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove992)]⟩,
     ⟨(blockIndex 59), (blockIndex 241), ByShape.mark59, ByShape.mark241, ByShape.template56, [
       (EN.Certificate.SharedKeys.v29850,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove390),
       (EN.Certificate.SharedKeys.v36206,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove992)]⟩,
     ⟨(blockIndex 59), (blockIndex 242), ByShape.mark59, ByShape.mark242, ByShape.template56, [
       (EN.Certificate.SharedKeys.v29848,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove390),
       (EN.Certificate.SharedKeys.v36201,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove992)]⟩,
     ⟨(blockIndex 59), (blockIndex 243), ByShape.mark59, ByShape.mark243, ByShape.template57, [
       (EN.Certificate.SharedKeys.v33523,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove397),
       (EN.Certificate.SharedKeys.v36392,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1003)]⟩,
     ⟨(blockIndex 59), (blockIndex 244), ByShape.mark59, ByShape.mark244, ByShape.template57, [
       (EN.Certificate.SharedKeys.v33542,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove397),
       (EN.Certificate.SharedKeys.v36406,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1003)]⟩,
     ⟨(blockIndex 59), (blockIndex 245), ByShape.mark59, ByShape.mark245, ByShape.template57, [
       (EN.Certificate.SharedKeys.v33533,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove397),
       (EN.Certificate.SharedKeys.v36399,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1003)]⟩,
     ⟨(blockIndex 59), (blockIndex 246), ByShape.mark59, ByShape.mark246, ByShape.template57, [
       (EN.Certificate.SharedKeys.v33557,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove397),
       (EN.Certificate.SharedKeys.v36410,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1003)]⟩,
     ⟨(blockIndex 59), (blockIndex 247), ByShape.mark59, ByShape.mark247, ByShape.template57, [
       (EN.Certificate.SharedKeys.v33568,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove397),
       (EN.Certificate.SharedKeys.v36414,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1003)]⟩,
     ⟨(blockIndex 59), (blockIndex 248), ByShape.mark59, ByShape.mark248, ByShape.template57, [
       (EN.Certificate.SharedKeys.v33565,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove397),
       (EN.Certificate.SharedKeys.v36392,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1005)]⟩,
     ⟨(blockIndex 59), (blockIndex 249), ByShape.mark59, ByShape.mark249, ByShape.template57, [
       (EN.Certificate.SharedKeys.v33563,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove397),
       (EN.Certificate.SharedKeys.v36412,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1003)]⟩,
     ⟨(blockIndex 59), (blockIndex 250), ByShape.mark59, ByShape.mark250, ByShape.template57, [
       (EN.Certificate.SharedKeys.v33567,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove397),
       (EN.Certificate.SharedKeys.v36406,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1005)]⟩,
     ⟨(blockIndex 59), (blockIndex 251), ByShape.mark59, ByShape.mark251, ByShape.template57, [
       (EN.Certificate.SharedKeys.v33566,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove397),
       (EN.Certificate.SharedKeys.v36399,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1005)]⟩,
     ⟨(blockIndex 59), (blockIndex 252), ByShape.mark59, ByShape.mark252, ByShape.template58, [
       (EN.Certificate.SharedKeys.v33679,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove400),
       (EN.Certificate.SharedKeys.v36430,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1008)]⟩,
     ⟨(blockIndex 59), (blockIndex 253), ByShape.mark59, ByShape.mark253, ByShape.template58, [
       (EN.Certificate.SharedKeys.v33698,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove400),
       (EN.Certificate.SharedKeys.v36444,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1008)]⟩,
     ⟨(blockIndex 59), (blockIndex 254), ByShape.mark59, ByShape.mark254, ByShape.template58, [
       (EN.Certificate.SharedKeys.v33689,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove400),
       (EN.Certificate.SharedKeys.v36437,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1008)]⟩,
     ⟨(blockIndex 59), (blockIndex 255), ByShape.mark59, ByShape.mark255, ByShape.template58, [
       (EN.Certificate.SharedKeys.v33668,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove400),
       (EN.Certificate.SharedKeys.v36421,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1008)]⟩,
     ⟨(blockIndex 59), (blockIndex 256), ByShape.mark59, ByShape.mark256, ByShape.template58, [
       (EN.Certificate.SharedKeys.v33713,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove400),
       (EN.Certificate.SharedKeys.v36448,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1008)]⟩,
     ⟨(blockIndex 59), (blockIndex 257), ByShape.mark59, ByShape.mark257, ByShape.template58, [
       (EN.Certificate.SharedKeys.v33724,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove400),
       (EN.Certificate.SharedKeys.v36452,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1008)]⟩,
     ⟨(blockIndex 59), (blockIndex 258), ByShape.mark59, ByShape.mark258, ByShape.template58, [
       (EN.Certificate.SharedKeys.v33721,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove400),
       (EN.Certificate.SharedKeys.v36430,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1010)]⟩,
     ⟨(blockIndex 59), (blockIndex 259), ByShape.mark59, ByShape.mark259, ByShape.template58, [
       (EN.Certificate.SharedKeys.v33719,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove400),
       (EN.Certificate.SharedKeys.v36450,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1008)]⟩,
     ⟨(blockIndex 59), (blockIndex 260), ByShape.mark59, ByShape.mark260, ByShape.template58, [
       (EN.Certificate.SharedKeys.v33723,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove400),
       (EN.Certificate.SharedKeys.v36444,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1010)]⟩,
     ⟨(blockIndex 59), (blockIndex 261), ByShape.mark59, ByShape.mark261, ByShape.template58, [
       (EN.Certificate.SharedKeys.v33722,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove400),
       (EN.Certificate.SharedKeys.v36437,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1010)]⟩,
     ⟨(blockIndex 59), (blockIndex 262), ByShape.mark59, ByShape.mark262, ByShape.template59, [
       (EN.Certificate.SharedKeys.v30003,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove421),
       (EN.Certificate.SharedKeys.v36258,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1039)]⟩,
     ⟨(blockIndex 59), (blockIndex 263), ByShape.mark59, ByShape.mark263, ByShape.template59, [
       (EN.Certificate.SharedKeys.v30002,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove422),
       (EN.Certificate.SharedKeys.v36264,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1041)]⟩,
     ⟨(blockIndex 59), (blockIndex 264), ByShape.mark59, ByShape.mark264, ByShape.template59, [
       (EN.Certificate.SharedKeys.v29994,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove421),
       (EN.Certificate.SharedKeys.v36256,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1041)]⟩,
     ⟨(blockIndex 59), (blockIndex 265), ByShape.mark59, ByShape.mark265, ByShape.template59, [
       (EN.Certificate.SharedKeys.v30000,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove422),
       (EN.Certificate.SharedKeys.v36272,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1041)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives10784
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives10816


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 59), (blockIndex 266), ByShape.mark59, ByShape.mark266, ByShape.template59, [
      (EN.Certificate.SharedKeys.v30006,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove422),
      (EN.Certificate.SharedKeys.v36280,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1041)]⟩,
     ⟨(blockIndex 59), (blockIndex 267), ByShape.mark59, ByShape.mark267, ByShape.template59, [
       (EN.Certificate.SharedKeys.v29999,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove422),
       (EN.Certificate.SharedKeys.v36276,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1041)]⟩,
     ⟨(blockIndex 59), (blockIndex 268), ByShape.mark59, ByShape.mark268, ByShape.template59, [
       (EN.Certificate.SharedKeys.v29989,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove422),
       (EN.Certificate.SharedKeys.v36269,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1041)]⟩,
     ⟨(blockIndex 59), (blockIndex 269), ByShape.mark59, ByShape.mark269, ByShape.template59, [
       (EN.Certificate.SharedKeys.v30007,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove422),
       (EN.Certificate.SharedKeys.v36278,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1041)]⟩,
     ⟨(blockIndex 59), (blockIndex 270), ByShape.mark59, ByShape.mark270, ByShape.template59, [
       (EN.Certificate.SharedKeys.v30005,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove422),
       (EN.Certificate.SharedKeys.v36274,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1039)]⟩,
     ⟨(blockIndex 59), (blockIndex 271), ByShape.mark59, ByShape.mark271, ByShape.template60, [
       (EN.Certificate.SharedKeys.v30095,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove424),
       (EN.Certificate.SharedKeys.v36299,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1044)]⟩,
     ⟨(blockIndex 59), (blockIndex 272), ByShape.mark59, ByShape.mark272, ByShape.template60, [
       (EN.Certificate.SharedKeys.v30104,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove424),
       (EN.Certificate.SharedKeys.v36316,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1044)]⟩,
     ⟨(blockIndex 59), (blockIndex 273), ByShape.mark59, ByShape.mark273, ByShape.template60, [
       (EN.Certificate.SharedKeys.v30085,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove424),
       (EN.Certificate.SharedKeys.v36307,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1044)]⟩,
     ⟨(blockIndex 59), (blockIndex 274), ByShape.mark59, ByShape.mark274, ByShape.template60, [
       (EN.Certificate.SharedKeys.v30074,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove424),
       (EN.Certificate.SharedKeys.v36290,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1044)]⟩,
     ⟨(blockIndex 59), (blockIndex 275), ByShape.mark59, ByShape.mark275, ByShape.template60, [
       (EN.Certificate.SharedKeys.v30125,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove424),
       (EN.Certificate.SharedKeys.v36337,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1044)]⟩,
     ⟨(blockIndex 59), (blockIndex 276), ByShape.mark59, ByShape.mark276, ByShape.template60, [
       (EN.Certificate.SharedKeys.v30134,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove424),
       (EN.Certificate.SharedKeys.v36341,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1044)]⟩,
     ⟨(blockIndex 59), (blockIndex 277), ByShape.mark59, ByShape.mark277, ByShape.template60, [
       (EN.Certificate.SharedKeys.v30130,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove424),
       (EN.Certificate.SharedKeys.v36339,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1044)]⟩,
     ⟨(blockIndex 59), (blockIndex 278), ByShape.mark59, ByShape.mark278, ByShape.template60, [
       (EN.Certificate.SharedKeys.v30119,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove424),
       (EN.Certificate.SharedKeys.v36323,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1044)]⟩,
     ⟨(blockIndex 59), (blockIndex 279), ByShape.mark59, ByShape.mark279, ByShape.template60, [
       (EN.Certificate.SharedKeys.v30133,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove424),
       (EN.Certificate.SharedKeys.v36333,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1044)]⟩,
     ⟨(blockIndex 59), (blockIndex 280), ByShape.mark59, ByShape.mark280, ByShape.template60, [
       (EN.Certificate.SharedKeys.v30132,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove424),
       (EN.Certificate.SharedKeys.v36328,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1044)]⟩,
     ⟨(blockIndex 59), (blockIndex 281), ByShape.mark59, ByShape.mark281, ByShape.template61, [
       (EN.Certificate.SharedKeys.v34032,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove435),
       (EN.Certificate.SharedKeys.v36495,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1054)]⟩,
     ⟨(blockIndex 59), (blockIndex 282), ByShape.mark59, ByShape.mark282, ByShape.template61, [
       (EN.Certificate.SharedKeys.v34053,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove435),
       (EN.Certificate.SharedKeys.v36505,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1054)]⟩,
     ⟨(blockIndex 59), (blockIndex 283), ByShape.mark59, ByShape.mark283, ByShape.template61, [
       (EN.Certificate.SharedKeys.v34043,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove435),
       (EN.Certificate.SharedKeys.v36500,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1054)]⟩,
     ⟨(blockIndex 59), (blockIndex 284), ByShape.mark59, ByShape.mark284, ByShape.template61, [
       (EN.Certificate.SharedKeys.v34077,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove435),
       (EN.Certificate.SharedKeys.v36509,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1054)]⟩,
     ⟨(blockIndex 59), (blockIndex 285), ByShape.mark59, ByShape.mark285, ByShape.template61, [
       (EN.Certificate.SharedKeys.v34088,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove435),
       (EN.Certificate.SharedKeys.v36513,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1054)]⟩,
     ⟨(blockIndex 59), (blockIndex 286), ByShape.mark59, ByShape.mark286, ByShape.template61, [
       (EN.Certificate.SharedKeys.v34085,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove435),
       (EN.Certificate.SharedKeys.v36471,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1054)]⟩,
     ⟨(blockIndex 59), (blockIndex 287), ByShape.mark59, ByShape.mark287, ByShape.template61, [
       (EN.Certificate.SharedKeys.v34083,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove435),
       (EN.Certificate.SharedKeys.v36511,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1054)]⟩,
     ⟨(blockIndex 59), (blockIndex 288), ByShape.mark59, ByShape.mark288, ByShape.template61, [
       (EN.Certificate.SharedKeys.v34070,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove435),
       (EN.Certificate.SharedKeys.v36462,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1054)]⟩,
     ⟨(blockIndex 59), (blockIndex 289), ByShape.mark59, ByShape.mark289, ByShape.template61, [
       (EN.Certificate.SharedKeys.v34087,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove435),
       (EN.Certificate.SharedKeys.v36488,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1054)]⟩,
     ⟨(blockIndex 59), (blockIndex 290), ByShape.mark59, ByShape.mark290, ByShape.template61, [
       (EN.Certificate.SharedKeys.v34086,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove435),
       (EN.Certificate.SharedKeys.v36479,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1054)]⟩,
     ⟨(blockIndex 59), (blockIndex 291), ByShape.mark59, ByShape.mark291, ByShape.template62, [
       (EN.Certificate.SharedKeys.v34214,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove437),
       (EN.Certificate.SharedKeys.v36567,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1057)]⟩,
     ⟨(blockIndex 59), (blockIndex 292), ByShape.mark59, ByShape.mark292, ByShape.template62, [
       (EN.Certificate.SharedKeys.v34235,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove437),
       (EN.Certificate.SharedKeys.v36577,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1057)]⟩,
     ⟨(blockIndex 59), (blockIndex 293), ByShape.mark59, ByShape.mark293, ByShape.template62, [
       (EN.Certificate.SharedKeys.v34225,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove437),
       (EN.Certificate.SharedKeys.v36572,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1057)]⟩,
     ⟨(blockIndex 59), (blockIndex 294), ByShape.mark59, ByShape.mark294, ByShape.template62, [
       (EN.Certificate.SharedKeys.v34202,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove437),
       (EN.Certificate.SharedKeys.v36524,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1057)]⟩,
     ⟨(blockIndex 59), (blockIndex 295), ByShape.mark59, ByShape.mark295, ByShape.template62, [
       (EN.Certificate.SharedKeys.v34259,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove437),
       (EN.Certificate.SharedKeys.v36581,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1057)]⟩,
     ⟨(blockIndex 59), (blockIndex 296), ByShape.mark59, ByShape.mark296, ByShape.template62, [
       (EN.Certificate.SharedKeys.v34270,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove437),
       (EN.Certificate.SharedKeys.v36585,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1057)]⟩,
     ⟨(blockIndex 59), (blockIndex 297), ByShape.mark59, ByShape.mark297, ByShape.template62, [
       (EN.Certificate.SharedKeys.v34267,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove437),
       (EN.Certificate.SharedKeys.v36543,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1057)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives10816
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives10848


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 59), (blockIndex 298), ByShape.mark59, ByShape.mark298, ByShape.template62, [
      (EN.Certificate.SharedKeys.v34265,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove437),
      (EN.Certificate.SharedKeys.v36583,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1057)]⟩,
     ⟨(blockIndex 59), (blockIndex 299), ByShape.mark59, ByShape.mark299, ByShape.template62, [
       (EN.Certificate.SharedKeys.v34252,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove437),
       (EN.Certificate.SharedKeys.v36534,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1057)]⟩,
     ⟨(blockIndex 59), (blockIndex 300), ByShape.mark59, ByShape.mark300, ByShape.template62, [
       (EN.Certificate.SharedKeys.v34269,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove437),
       (EN.Certificate.SharedKeys.v36560,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1057)]⟩,
     ⟨(blockIndex 59), (blockIndex 301), ByShape.mark59, ByShape.mark301, ByShape.template62, [
       (EN.Certificate.SharedKeys.v34268,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove437),
       (EN.Certificate.SharedKeys.v36551,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1057)]⟩,
     ⟨(blockIndex 60), (blockIndex 60), ByShape.mark60, ByShape.mark60, ByShape.template63, [
       (EN.Certificate.SharedKeys.v17589,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove112),
       (EN.Certificate.SharedKeys.v25518,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove709)]⟩,
     ⟨(blockIndex 60), (blockIndex 61), ByShape.mark60, ByShape.mark61, ByShape.template64, [
       (EN.Certificate.SharedKeys.v20419,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove115),
       (EN.Certificate.SharedKeys.v29209,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove712)]⟩,
     ⟨(blockIndex 60), (blockIndex 62), ByShape.mark60, ByShape.mark62, ByShape.template64, [
       (EN.Certificate.SharedKeys.v20431,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove114),
       (EN.Certificate.SharedKeys.v29236,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove712)]⟩,
     ⟨(blockIndex 60), (blockIndex 63), ByShape.mark60, ByShape.mark63, ByShape.template64, [
       (EN.Certificate.SharedKeys.v20425,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove115),
       (EN.Certificate.SharedKeys.v29228,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove712)]⟩,
     ⟨(blockIndex 60), (blockIndex 64), ByShape.mark60, ByShape.mark64, ByShape.template64, [
       (EN.Certificate.SharedKeys.v20416,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove117),
       (EN.Certificate.SharedKeys.v29243,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove712)]⟩,
     ⟨(blockIndex 60), (blockIndex 65), ByShape.mark60, ByShape.mark65, ByShape.template64, [
       (EN.Certificate.SharedKeys.v20432,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove117),
       (EN.Certificate.SharedKeys.v29257,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove712)]⟩,
     ⟨(blockIndex 60), (blockIndex 66), ByShape.mark60, ByShape.mark66, ByShape.template64, [
       (EN.Certificate.SharedKeys.v20433,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove117),
       (EN.Certificate.SharedKeys.v29256,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove712)]⟩,
     ⟨(blockIndex 60), (blockIndex 67), ByShape.mark60, ByShape.mark67, ByShape.template64, [
       (EN.Certificate.SharedKeys.v20429,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove116),
       (EN.Certificate.SharedKeys.v29255,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove712)]⟩,
     ⟨(blockIndex 60), (blockIndex 68), ByShape.mark60, ByShape.mark68, ByShape.template64, [
       (EN.Certificate.SharedKeys.v20423,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove117),
       (EN.Certificate.SharedKeys.v29249,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove712)]⟩,
     ⟨(blockIndex 60), (blockIndex 69), ByShape.mark60, ByShape.mark69, ByShape.template65, [
       (EN.Certificate.SharedKeys.v20556,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove120),
       (EN.Certificate.SharedKeys.v29498,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove715)]⟩,
     ⟨(blockIndex 60), (blockIndex 70), ByShape.mark60, ByShape.mark70, ByShape.template65, [
       (EN.Certificate.SharedKeys.v20579,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove119),
       (EN.Certificate.SharedKeys.v29536,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove715)]⟩,
     ⟨(blockIndex 60), (blockIndex 71), ByShape.mark60, ByShape.mark71, ByShape.template65, [
       (EN.Certificate.SharedKeys.v20571,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove120),
       (EN.Certificate.SharedKeys.v29528,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove715)]⟩,
     ⟨(blockIndex 60), (blockIndex 72), ByShape.mark60, ByShape.mark72, ByShape.template65, [
       (EN.Certificate.SharedKeys.v20564,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove120),
       (EN.Certificate.SharedKeys.v29509,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove715)]⟩,
     ⟨(blockIndex 60), (blockIndex 73), ByShape.mark60, ByShape.mark73, ByShape.template65, [
       (EN.Certificate.SharedKeys.v20584,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove120),
       (EN.Certificate.SharedKeys.v29543,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove715)]⟩,
     ⟨(blockIndex 60), (blockIndex 74), ByShape.mark60, ByShape.mark74, ByShape.template65, [
       (EN.Certificate.SharedKeys.v20594,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove120),
       (EN.Certificate.SharedKeys.v29557,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove715)]⟩,
     ⟨(blockIndex 60), (blockIndex 75), ByShape.mark60, ByShape.mark75, ByShape.template65, [
       (EN.Certificate.SharedKeys.v20593,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove120),
       (EN.Certificate.SharedKeys.v29556,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove715)]⟩,
     ⟨(blockIndex 60), (blockIndex 76), ByShape.mark60, ByShape.mark76, ByShape.template65, [
       (EN.Certificate.SharedKeys.v20592,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove119),
       (EN.Certificate.SharedKeys.v29555,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove715)]⟩,
     ⟨(blockIndex 60), (blockIndex 77), ByShape.mark60, ByShape.mark77, ByShape.template65, [
       (EN.Certificate.SharedKeys.v20588,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove120),
       (EN.Certificate.SharedKeys.v29549,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove715)]⟩,
     ⟨(blockIndex 60), (blockIndex 78), ByShape.mark60, ByShape.mark78, ByShape.template66, [
       (EN.Certificate.SharedKeys.v07737,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove10)]⟩,
     ⟨(blockIndex 60), (blockIndex 79), ByShape.mark60, ByShape.mark79, ByShape.template67, [
       (EN.Certificate.SharedKeys.v24770,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove145),
       (EN.Certificate.SharedKeys.v33099,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove733)]⟩,
     ⟨(blockIndex 60), (blockIndex 80), ByShape.mark60, ByShape.mark80, ByShape.template66, [
       (EN.Certificate.SharedKeys.v07810,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 60), (blockIndex 81), ByShape.mark60, ByShape.mark81, ByShape.template67, [
       (EN.Certificate.SharedKeys.v24762,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove145),
       (EN.Certificate.SharedKeys.v33089,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove732)]⟩,
     ⟨(blockIndex 60), (blockIndex 82), ByShape.mark60, ByShape.mark82, ByShape.template66, [
       (EN.Certificate.SharedKeys.v07769,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove10)]⟩,
     ⟨(blockIndex 60), (blockIndex 83), ByShape.mark60, ByShape.mark83, ByShape.template67, [
       (EN.Certificate.SharedKeys.v24777,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove145),
       (EN.Certificate.SharedKeys.v33102,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove733)]⟩,
     ⟨(blockIndex 60), (blockIndex 84), ByShape.mark60, ByShape.mark84, ByShape.template66, [
       (EN.Certificate.SharedKeys.v07829,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove10)]⟩,
     ⟨(blockIndex 60), (blockIndex 85), ByShape.mark60, ByShape.mark85, ByShape.template67, [
       (EN.Certificate.SharedKeys.v24792,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove145),
       (EN.Certificate.SharedKeys.v33101,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove733)]⟩,
     ⟨(blockIndex 60), (blockIndex 86), ByShape.mark60, ByShape.mark86, ByShape.template66, [
       (EN.Certificate.SharedKeys.v07855,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove10)]⟩,
     ⟨(blockIndex 60), (blockIndex 87), ByShape.mark60, ByShape.mark87, ByShape.template67, [
       (EN.Certificate.SharedKeys.v24797,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove145),
       (EN.Certificate.SharedKeys.v33100,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove733)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives10848
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives1088


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 6), (blockIndex 172), ByShape.mark6, ByShape.mark172, ByShape.template87, [
      (EN.Certificate.SharedKeys.v09889,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 6), (blockIndex 173), ByShape.mark6, ByShape.mark173, ByShape.template88, [
       (EN.Certificate.SharedKeys.v09858,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove33)]⟩,
     ⟨(blockIndex 6), (blockIndex 174), ByShape.mark6, ByShape.mark174, ByShape.template88, [
       (EN.Certificate.SharedKeys.v09893,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove33)]⟩,
     ⟨(blockIndex 6), (blockIndex 175), ByShape.mark6, ByShape.mark175, ByShape.template88, [
       (EN.Certificate.SharedKeys.v09879,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove33)]⟩,
     ⟨(blockIndex 6), (blockIndex 176), ByShape.mark6, ByShape.mark176, ByShape.template88, [
       (EN.Certificate.SharedKeys.v09865,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove33)]⟩,
     ⟨(blockIndex 6), (blockIndex 177), ByShape.mark6, ByShape.mark177, ByShape.template88, [
       (EN.Certificate.SharedKeys.v09809,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove33)]⟩,
     ⟨(blockIndex 6), (blockIndex 178), ByShape.mark6, ByShape.mark178, ByShape.template88, [
       (EN.Certificate.SharedKeys.v09872,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove33)]⟩,
     ⟨(blockIndex 6), (blockIndex 179), ByShape.mark6, ByShape.mark179, ByShape.template88, [
       (EN.Certificate.SharedKeys.v09900,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove33)]⟩,
     ⟨(blockIndex 6), (blockIndex 180), ByShape.mark6, ByShape.mark180, ByShape.template88, [
       (EN.Certificate.SharedKeys.v09886,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove33)]⟩,
     ⟨(blockIndex 6), (blockIndex 181), ByShape.mark6, ByShape.mark181, ByShape.template89, [
       (EN.Certificate.SharedKeys.v13033,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 6), (blockIndex 182), ByShape.mark6, ByShape.mark182, ByShape.template89, [
       (EN.Certificate.SharedKeys.v13046,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove34)]⟩,
     ⟨(blockIndex 6), (blockIndex 183), ByShape.mark6, ByShape.mark183, ByShape.template89, [
       (EN.Certificate.SharedKeys.v13040,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove34)]⟩,
     ⟨(blockIndex 6), (blockIndex 184), ByShape.mark6, ByShape.mark184, ByShape.template89, [
       (EN.Certificate.SharedKeys.v13040,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove35)]⟩,
     ⟨(blockIndex 6), (blockIndex 185), ByShape.mark6, ByShape.mark185, ByShape.template89, [
       (EN.Certificate.SharedKeys.v13044,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 6), (blockIndex 186), ByShape.mark6, ByShape.mark186, ByShape.template89, [
       (EN.Certificate.SharedKeys.v13038,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 6), (blockIndex 187), ByShape.mark6, ByShape.mark187, ByShape.template89, [
       (EN.Certificate.SharedKeys.v13038,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 6), (blockIndex 188), ByShape.mark6, ByShape.mark188, ByShape.template89, [
       (EN.Certificate.SharedKeys.v13050,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 6), (blockIndex 189), ByShape.mark6, ByShape.mark189, ByShape.template89, [
       (EN.Certificate.SharedKeys.v13054,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 6), (blockIndex 190), ByShape.mark6, ByShape.mark190, ByShape.template90, [
       (EN.Certificate.SharedKeys.v10378,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove38)]⟩,
     ⟨(blockIndex 6), (blockIndex 191), ByShape.mark6, ByShape.mark191, ByShape.template90, [
       (EN.Certificate.SharedKeys.v10385,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove38)]⟩,
     ⟨(blockIndex 6), (blockIndex 192), ByShape.mark6, ByShape.mark192, ByShape.template90, [
       (EN.Certificate.SharedKeys.v10364,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove38)]⟩,
     ⟨(blockIndex 6), (blockIndex 193), ByShape.mark6, ByShape.mark193, ByShape.template90, [
       (EN.Certificate.SharedKeys.v10298,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove38)]⟩,
     ⟨(blockIndex 6), (blockIndex 194), ByShape.mark6, ByShape.mark194, ByShape.template90, [
       (EN.Certificate.SharedKeys.v10390,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 6), (blockIndex 195), ByShape.mark6, ByShape.mark195, ByShape.template90, [
       (EN.Certificate.SharedKeys.v10344,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 6), (blockIndex 196), ByShape.mark6, ByShape.mark196, ByShape.template90, [
       (EN.Certificate.SharedKeys.v10331,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove38)]⟩,
     ⟨(blockIndex 6), (blockIndex 197), ByShape.mark6, ByShape.mark197, ByShape.template90, [
       (EN.Certificate.SharedKeys.v10397,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove38)]⟩,
     ⟨(blockIndex 6), (blockIndex 198), ByShape.mark6, ByShape.mark198, ByShape.template91, [
       (EN.Certificate.SharedKeys.v11121,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 6), (blockIndex 199), ByShape.mark6, ByShape.mark199, ByShape.template91, [
       (EN.Certificate.SharedKeys.v11134,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 6), (blockIndex 200), ByShape.mark6, ByShape.mark200, ByShape.template91, [
       (EN.Certificate.SharedKeys.v11088,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 6), (blockIndex 201), ByShape.mark6, ByShape.mark201, ByShape.template91, [
       (EN.Certificate.SharedKeys.v11127,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 6), (blockIndex 202), ByShape.mark6, ByShape.mark202, ByShape.template91, [
       (EN.Certificate.SharedKeys.v11141,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 6), (blockIndex 203), ByShape.mark6, ByShape.mark203, ByShape.template91, [
       (EN.Certificate.SharedKeys.v11162,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove40)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives1088
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives10880


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 60), (blockIndex 88), ByShape.mark60, ByShape.mark88, ByShape.template66, [
      (EN.Certificate.SharedKeys.v07849,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove10)]⟩,
     ⟨(blockIndex 60), (blockIndex 89), ByShape.mark60, ByShape.mark89, ByShape.template67, [
       (EN.Certificate.SharedKeys.v24788,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove145),
       (EN.Certificate.SharedKeys.v33097,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove732)]⟩,
     ⟨(blockIndex 60), (blockIndex 90), ByShape.mark60, ByShape.mark90, ByShape.template67, [
       (EN.Certificate.SharedKeys.v24796,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove145),
       (EN.Certificate.SharedKeys.v33098,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove733)]⟩,
     ⟨(blockIndex 60), (blockIndex 91), ByShape.mark60, ByShape.mark91, ByShape.template68, [
       (EN.Certificate.SharedKeys.v24993,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove148),
       (EN.Certificate.SharedKeys.v35057,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove736)]⟩,
     ⟨(blockIndex 60), (blockIndex 92), ByShape.mark60, ByShape.mark92, ByShape.template68, [
       (EN.Certificate.SharedKeys.v24993,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove149),
       (EN.Certificate.SharedKeys.v35070,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove735)]⟩,
     ⟨(blockIndex 60), (blockIndex 93), ByShape.mark60, ByShape.mark93, ByShape.template68, [
       (EN.Certificate.SharedKeys.v25001,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove149),
       (EN.Certificate.SharedKeys.v35063,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove736)]⟩,
     ⟨(blockIndex 60), (blockIndex 94), ByShape.mark60, ByShape.mark94, ByShape.template68, [
       (EN.Certificate.SharedKeys.v25001,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove148),
       (EN.Certificate.SharedKeys.v35050,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove736)]⟩,
     ⟨(blockIndex 60), (blockIndex 95), ByShape.mark60, ByShape.mark95, ByShape.template68, [
       (EN.Certificate.SharedKeys.v25010,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove148),
       (EN.Certificate.SharedKeys.v35075,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove736)]⟩,
     ⟨(blockIndex 60), (blockIndex 96), ByShape.mark60, ByShape.mark96, ByShape.template68, [
       (EN.Certificate.SharedKeys.v25014,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove148),
       (EN.Certificate.SharedKeys.v35082,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove736)]⟩,
     ⟨(blockIndex 60), (blockIndex 97), ByShape.mark60, ByShape.mark97, ByShape.template68, [
       (EN.Certificate.SharedKeys.v25010,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove149),
       (EN.Certificate.SharedKeys.v35079,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove735)]⟩,
     ⟨(blockIndex 60), (blockIndex 98), ByShape.mark60, ByShape.mark98, ByShape.template68, [
       (EN.Certificate.SharedKeys.v25014,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove149),
       (EN.Certificate.SharedKeys.v35081,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove736)]⟩,
     ⟨(blockIndex 60), (blockIndex 99), ByShape.mark60, ByShape.mark99, ByShape.template69, [
       (EN.Certificate.SharedKeys.v27787,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove157),
       (EN.Certificate.SharedKeys.v35760,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove751)]⟩,
     ⟨(blockIndex 60), (blockIndex 100), ByShape.mark60, ByShape.mark100, ByShape.template69, [
       (EN.Certificate.SharedKeys.v27795,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove157),
       (EN.Certificate.SharedKeys.v35770,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove746)]⟩,
     ⟨(blockIndex 60), (blockIndex 101), ByShape.mark60, ByShape.mark101, ByShape.template69, [
       (EN.Certificate.SharedKeys.v27807,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove157),
       (EN.Certificate.SharedKeys.v35764,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove747)]⟩,
     ⟨(blockIndex 60), (blockIndex 102), ByShape.mark60, ByShape.mark102, ByShape.template69, [
       (EN.Certificate.SharedKeys.v27796,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove158),
       (EN.Certificate.SharedKeys.v35769,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove751)]⟩,
     ⟨(blockIndex 60), (blockIndex 103), ByShape.mark60, ByShape.mark103, ByShape.template69, [
       (EN.Certificate.SharedKeys.v27808,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove158),
       (EN.Certificate.SharedKeys.v35764,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove751)]⟩,
     ⟨(blockIndex 60), (blockIndex 104), ByShape.mark60, ByShape.mark104, ByShape.template69, [
       (EN.Certificate.SharedKeys.v27803,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove158),
       (EN.Certificate.SharedKeys.v35770,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove753)]⟩,
     ⟨(blockIndex 60), (blockIndex 105), ByShape.mark60, ByShape.mark105, ByShape.template69, [
       (EN.Certificate.SharedKeys.v27810,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove157),
       (EN.Certificate.SharedKeys.v35772,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove746)]⟩,
     ⟨(blockIndex 60), (blockIndex 106), ByShape.mark60, ByShape.mark106, ByShape.template69, [
       (EN.Certificate.SharedKeys.v27812,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove157),
       (EN.Certificate.SharedKeys.v35773,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove752)]⟩,
     ⟨(blockIndex 60), (blockIndex 107), ByShape.mark60, ByShape.mark107, ByShape.template70, [
       (EN.Certificate.SharedKeys.v27974,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove160),
       (EN.Certificate.SharedKeys.v35789,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove756)]⟩,
     ⟨(blockIndex 60), (blockIndex 108), ByShape.mark60, ByShape.mark108, ByShape.template70, [
       (EN.Certificate.SharedKeys.v27984,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove160),
       (EN.Certificate.SharedKeys.v35805,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove755)]⟩,
     ⟨(blockIndex 60), (blockIndex 109), ByShape.mark60, ByShape.mark109, ByShape.template70, [
       (EN.Certificate.SharedKeys.v28008,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove160),
       (EN.Certificate.SharedKeys.v35796,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove756)]⟩,
     ⟨(blockIndex 60), (blockIndex 110), ByShape.mark60, ByShape.mark110, ByShape.template70, [
       (EN.Certificate.SharedKeys.v27993,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove160),
       (EN.Certificate.SharedKeys.v35781,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove756)]⟩,
     ⟨(blockIndex 60), (blockIndex 111), ByShape.mark60, ByShape.mark111, ByShape.template70, [
       (EN.Certificate.SharedKeys.v28014,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove160),
       (EN.Certificate.SharedKeys.v35819,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove756)]⟩,
     ⟨(blockIndex 60), (blockIndex 112), ByShape.mark60, ByShape.mark112, ByShape.template70, [
       (EN.Certificate.SharedKeys.v28023,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove160),
       (EN.Certificate.SharedKeys.v35823,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove756)]⟩,
     ⟨(blockIndex 60), (blockIndex 113), ByShape.mark60, ByShape.mark113, ByShape.template70, [
       (EN.Certificate.SharedKeys.v28019,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove160),
       (EN.Certificate.SharedKeys.v35810,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove756)]⟩,
     ⟨(blockIndex 60), (blockIndex 114), ByShape.mark60, ByShape.mark114, ByShape.template70, [
       (EN.Certificate.SharedKeys.v28026,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove160),
       (EN.Certificate.SharedKeys.v35822,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove755)]⟩,
     ⟨(blockIndex 60), (blockIndex 115), ByShape.mark60, ByShape.mark115, ByShape.template70, [
       (EN.Certificate.SharedKeys.v28029,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove160),
       (EN.Certificate.SharedKeys.v35816,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove755)]⟩,
     ⟨(blockIndex 60), (blockIndex 116), ByShape.mark60, ByShape.mark116, ByShape.template71, [
       (EN.Certificate.SharedKeys.v25369,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove190),
       (EN.Certificate.SharedKeys.v35255,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove776)]⟩,
     ⟨(blockIndex 60), (blockIndex 117), ByShape.mark60, ByShape.mark117, ByShape.template71, [
       (EN.Certificate.SharedKeys.v25377,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove190),
       (EN.Certificate.SharedKeys.v35270,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove775)]⟩,
     ⟨(blockIndex 60), (blockIndex 118), ByShape.mark60, ByShape.mark118, ByShape.template71, [
       (EN.Certificate.SharedKeys.v25383,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove190),
       (EN.Certificate.SharedKeys.v35262,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove776)]⟩,
     ⟨(blockIndex 60), (blockIndex 119), ByShape.mark60, ByShape.mark119, ByShape.template71, [
       (EN.Certificate.SharedKeys.v25374,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove191),
       (EN.Certificate.SharedKeys.v35280,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove776)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives10880
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives10912


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 60), (blockIndex 120), ByShape.mark60, ByShape.mark120, ByShape.template71, [
      (EN.Certificate.SharedKeys.v25389,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove191),
      (EN.Certificate.SharedKeys.v35287,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove776)]⟩,
     ⟨(blockIndex 60), (blockIndex 121), ByShape.mark60, ByShape.mark121, ByShape.template71, [
       (EN.Certificate.SharedKeys.v25365,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove191),
       (EN.Certificate.SharedKeys.v35284,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove775)]⟩,
     ⟨(blockIndex 60), (blockIndex 122), ByShape.mark60, ByShape.mark122, ByShape.template71, [
       (EN.Certificate.SharedKeys.v25381,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove191),
       (EN.Certificate.SharedKeys.v35276,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove776)]⟩,
     ⟨(blockIndex 60), (blockIndex 123), ByShape.mark60, ByShape.mark123, ByShape.template71, [
       (EN.Certificate.SharedKeys.v25388,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove191),
       (EN.Certificate.SharedKeys.v35286,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove776)]⟩,
     ⟨(blockIndex 60), (blockIndex 124), ByShape.mark60, ByShape.mark124, ByShape.template72, [
       (EN.Certificate.SharedKeys.v25486,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove194),
       (EN.Certificate.SharedKeys.v35357,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove779)]⟩,
     ⟨(blockIndex 60), (blockIndex 125), ByShape.mark60, ByShape.mark125, ByShape.template72, [
       (EN.Certificate.SharedKeys.v25496,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove194),
       (EN.Certificate.SharedKeys.v35372,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove778)]⟩,
     ⟨(blockIndex 60), (blockIndex 126), ByShape.mark60, ByShape.mark126, ByShape.template72, [
       (EN.Certificate.SharedKeys.v25503,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove194),
       (EN.Certificate.SharedKeys.v35364,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove779)]⟩,
     ⟨(blockIndex 60), (blockIndex 127), ByShape.mark60, ByShape.mark127, ByShape.template72, [
       (EN.Certificate.SharedKeys.v25496,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove195),
       (EN.Certificate.SharedKeys.v35349,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove779)]⟩,
     ⟨(blockIndex 60), (blockIndex 128), ByShape.mark60, ByShape.mark128, ByShape.template72, [
       (EN.Certificate.SharedKeys.v25514,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove194),
       (EN.Certificate.SharedKeys.v35382,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove779)]⟩,
     ⟨(blockIndex 60), (blockIndex 129), ByShape.mark60, ByShape.mark129, ByShape.template72, [
       (EN.Certificate.SharedKeys.v25523,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove194),
       (EN.Certificate.SharedKeys.v35389,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove779)]⟩,
     ⟨(blockIndex 60), (blockIndex 130), ByShape.mark60, ByShape.mark130, ByShape.template72, [
       (EN.Certificate.SharedKeys.v25519,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove194),
       (EN.Certificate.SharedKeys.v35386,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove778)]⟩,
     ⟨(blockIndex 60), (blockIndex 131), ByShape.mark60, ByShape.mark131, ByShape.template72, [
       (EN.Certificate.SharedKeys.v25519,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove195),
       (EN.Certificate.SharedKeys.v35378,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove779)]⟩,
     ⟨(blockIndex 60), (blockIndex 132), ByShape.mark60, ByShape.mark132, ByShape.template72, [
       (EN.Certificate.SharedKeys.v25524,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove194),
       (EN.Certificate.SharedKeys.v35388,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove779)]⟩,
     ⟨(blockIndex 60), (blockIndex 133), ByShape.mark60, ByShape.mark133, ByShape.template73, [
       (EN.Certificate.SharedKeys.v29210,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v36003,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove788)]⟩,
     ⟨(blockIndex 60), (blockIndex 134), ByShape.mark60, ByShape.mark134, ByShape.template73, [
       (EN.Certificate.SharedKeys.v29220,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v36016,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove787)]⟩,
     ⟨(blockIndex 60), (blockIndex 135), ByShape.mark60, ByShape.mark135, ByShape.template73, [
       (EN.Certificate.SharedKeys.v29229,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v36009,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove788)]⟩,
     ⟨(blockIndex 60), (blockIndex 136), ByShape.mark60, ByShape.mark136, ByShape.template73, [
       (EN.Certificate.SharedKeys.v29244,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v36023,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove788)]⟩,
     ⟨(blockIndex 60), (blockIndex 137), ByShape.mark60, ByShape.mark137, ByShape.template73, [
       (EN.Certificate.SharedKeys.v29261,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v36031,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove788)]⟩,
     ⟨(blockIndex 60), (blockIndex 138), ByShape.mark60, ByShape.mark138, ByShape.template73, [
       (EN.Certificate.SharedKeys.v29260,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v36025,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove790)]⟩,
     ⟨(blockIndex 60), (blockIndex 139), ByShape.mark60, ByShape.mark139, ByShape.template73, [
       (EN.Certificate.SharedKeys.v29255,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v36028,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove787)]⟩,
     ⟨(blockIndex 60), (blockIndex 140), ByShape.mark60, ByShape.mark140, ByShape.template73, [
       (EN.Certificate.SharedKeys.v29250,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v36020,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove788)]⟩,
     ⟨(blockIndex 60), (blockIndex 141), ByShape.mark60, ByShape.mark141, ByShape.template73, [
       (EN.Certificate.SharedKeys.v29262,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove206),
       (EN.Certificate.SharedKeys.v36030,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove788)]⟩,
     ⟨(blockIndex 60), (blockIndex 142), ByShape.mark60, ByShape.mark142, ByShape.template74, [
       (EN.Certificate.SharedKeys.v29499,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove208),
       (EN.Certificate.SharedKeys.v36050,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove793)]⟩,
     ⟨(blockIndex 60), (blockIndex 143), ByShape.mark60, ByShape.mark143, ByShape.template74, [
       (EN.Certificate.SharedKeys.v29520,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove208),
       (EN.Certificate.SharedKeys.v36068,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove792)]⟩,
     ⟨(blockIndex 60), (blockIndex 144), ByShape.mark60, ByShape.mark144, ByShape.template74, [
       (EN.Certificate.SharedKeys.v29529,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove208),
       (EN.Certificate.SharedKeys.v36058,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove793)]⟩,
     ⟨(blockIndex 60), (blockIndex 145), ByShape.mark60, ByShape.mark145, ByShape.template74, [
       (EN.Certificate.SharedKeys.v29510,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove208),
       (EN.Certificate.SharedKeys.v36041,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove793)]⟩,
     ⟨(blockIndex 60), (blockIndex 146), ByShape.mark60, ByShape.mark146, ByShape.template74, [
       (EN.Certificate.SharedKeys.v29544,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove208),
       (EN.Certificate.SharedKeys.v36088,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove793)]⟩,
     ⟨(blockIndex 60), (blockIndex 147), ByShape.mark60, ByShape.mark147, ByShape.template74, [
       (EN.Certificate.SharedKeys.v29561,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove208),
       (EN.Certificate.SharedKeys.v36092,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove793)]⟩,
     ⟨(blockIndex 60), (blockIndex 148), ByShape.mark60, ByShape.mark148, ByShape.template74, [
       (EN.Certificate.SharedKeys.v29560,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove208),
       (EN.Certificate.SharedKeys.v36079,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove793)]⟩,
     ⟨(blockIndex 60), (blockIndex 149), ByShape.mark60, ByShape.mark149, ByShape.template74, [
       (EN.Certificate.SharedKeys.v29555,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove208),
       (EN.Certificate.SharedKeys.v36091,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove792)]⟩,
     ⟨(blockIndex 60), (blockIndex 150), ByShape.mark60, ByShape.mark150, ByShape.template74, [
       (EN.Certificate.SharedKeys.v29550,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove208),
       (EN.Certificate.SharedKeys.v36074,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove793)]⟩,
     ⟨(blockIndex 60), (blockIndex 151), ByShape.mark60, ByShape.mark151, ByShape.template74, [
       (EN.Certificate.SharedKeys.v29562,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove208),
       (EN.Certificate.SharedKeys.v36085,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove792)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives10912
end
end

section
section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives10944


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 60), (blockIndex 152), ByShape.mark60, ByShape.mark152, ByShape.template75, [
      (EN.Certificate.SharedKeys.v07739,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove10)]⟩,
     ⟨(blockIndex 60), (blockIndex 153), ByShape.mark60, ByShape.mark153, ByShape.template76, [
       (EN.Certificate.SharedKeys.v20043,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove260),
       (EN.Certificate.SharedKeys.v29720,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove856)]⟩,
     ⟨(blockIndex 60), (blockIndex 154), ByShape.mark60, ByShape.mark154, ByShape.template75, [
       (EN.Certificate.SharedKeys.v07811,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 60), (blockIndex 155), ByShape.mark60, ByShape.mark155, ByShape.template76, [
       (EN.Certificate.SharedKeys.v20050,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove259),
       (EN.Certificate.SharedKeys.v29727,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove856)]⟩,
     ⟨(blockIndex 60), (blockIndex 156), ByShape.mark60, ByShape.mark156, ByShape.template75, [
       (EN.Certificate.SharedKeys.v07771,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove10)]⟩,
     ⟨(blockIndex 60), (blockIndex 157), ByShape.mark60, ByShape.mark157, ByShape.template76, [
       (EN.Certificate.SharedKeys.v20037,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove260),
       (EN.Certificate.SharedKeys.v29703,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove856)]⟩,
     ⟨(blockIndex 60), (blockIndex 158), ByShape.mark60, ByShape.mark158, ByShape.template75, [
       (EN.Certificate.SharedKeys.v07831,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove10)]⟩,
     ⟨(blockIndex 60), (blockIndex 159), ByShape.mark60, ByShape.mark159, ByShape.template76, [
       (EN.Certificate.SharedKeys.v20054,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove260),
       (EN.Certificate.SharedKeys.v29734,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove856)]⟩,
     ⟨(blockIndex 60), (blockIndex 160), ByShape.mark60, ByShape.mark160, ByShape.template75, [
       (EN.Certificate.SharedKeys.v07857,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove10)]⟩,
     ⟨(blockIndex 60), (blockIndex 161), ByShape.mark60, ByShape.mark161, ByShape.template76, [
       (EN.Certificate.SharedKeys.v20059,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove260),
       (EN.Certificate.SharedKeys.v29737,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove856)]⟩,
     ⟨(blockIndex 60), (blockIndex 162), ByShape.mark60, ByShape.mark162, ByShape.template75, [
       (EN.Certificate.SharedKeys.v07850,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 60), (blockIndex 163), ByShape.mark60, ByShape.mark163, ByShape.template76, [
       (EN.Certificate.SharedKeys.v20058,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove259),
       (EN.Certificate.SharedKeys.v29735,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove856)]⟩,
     ⟨(blockIndex 60), (blockIndex 164), ByShape.mark60, ByShape.mark164, ByShape.template76, [
       (EN.Certificate.SharedKeys.v20060,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove260),
       (EN.Certificate.SharedKeys.v29736,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove856)]⟩,
     ⟨(blockIndex 60), (blockIndex 165), ByShape.mark60, ByShape.mark165, ByShape.template77, [
       (EN.Certificate.SharedKeys.v20287,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove263),
       (EN.Certificate.SharedKeys.v29835,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove858)]⟩,
     ⟨(blockIndex 60), (blockIndex 166), ByShape.mark60, ByShape.mark166, ByShape.template77, [
       (EN.Certificate.SharedKeys.v20300,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove262),
       (EN.Certificate.SharedKeys.v29841,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove859)]⟩,
     ⟨(blockIndex 60), (blockIndex 167), ByShape.mark60, ByShape.mark167, ByShape.template77, [
       (EN.Certificate.SharedKeys.v20280,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove263),
       (EN.Certificate.SharedKeys.v29825,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove859)]⟩,
     ⟨(blockIndex 60), (blockIndex 168), ByShape.mark60, ByShape.mark168, ByShape.template77, [
       (EN.Certificate.SharedKeys.v20293,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove263),
       (EN.Certificate.SharedKeys.v29826,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove858)]⟩,
     ⟨(blockIndex 60), (blockIndex 169), ByShape.mark60, ByShape.mark169, ByShape.template77, [
       (EN.Certificate.SharedKeys.v20304,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove263),
       (EN.Certificate.SharedKeys.v29846,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove859)]⟩,
     ⟨(blockIndex 60), (blockIndex 170), ByShape.mark60, ByShape.mark170, ByShape.template77, [
       (EN.Certificate.SharedKeys.v20309,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove263),
       (EN.Certificate.SharedKeys.v29849,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove859)]⟩,
     ⟨(blockIndex 60), (blockIndex 171), ByShape.mark60, ByShape.mark171, ByShape.template77, [
       (EN.Certificate.SharedKeys.v20308,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove262),
       (EN.Certificate.SharedKeys.v29847,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove859)]⟩,
     ⟨(blockIndex 60), (blockIndex 172), ByShape.mark60, ByShape.mark172, ByShape.template77, [
       (EN.Certificate.SharedKeys.v20310,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove263),
       (EN.Certificate.SharedKeys.v29848,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove859)]⟩,
     ⟨(blockIndex 60), (blockIndex 173), ByShape.mark60, ByShape.mark173, ByShape.template78, [
       (EN.Certificate.SharedKeys.v23693,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove270),
       (EN.Certificate.SharedKeys.v33523,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove871)]⟩,
     ⟨(blockIndex 60), (blockIndex 174), ByShape.mark60, ByShape.mark174, ByShape.template78, [
       (EN.Certificate.SharedKeys.v23708,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove269),
       (EN.Certificate.SharedKeys.v33550,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove871)]⟩,
     ⟨(blockIndex 60), (blockIndex 175), ByShape.mark60, ByShape.mark175, ByShape.template78, [
       (EN.Certificate.SharedKeys.v23700,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove270),
       (EN.Certificate.SharedKeys.v33533,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove871)]⟩,
     ⟨(blockIndex 60), (blockIndex 176), ByShape.mark60, ByShape.mark176, ByShape.template78, [
       (EN.Certificate.SharedKeys.v23713,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove270),
       (EN.Certificate.SharedKeys.v33557,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove871)]⟩,
     ⟨(blockIndex 60), (blockIndex 177), ByShape.mark60, ByShape.mark177, ByShape.template78, [
       (EN.Certificate.SharedKeys.v23719,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove270),
       (EN.Certificate.SharedKeys.v33568,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove871)]⟩,
     ⟨(blockIndex 60), (blockIndex 178), ByShape.mark60, ByShape.mark178, ByShape.template78, [
       (EN.Certificate.SharedKeys.v23720,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove270),
       (EN.Certificate.SharedKeys.v33565,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove871)]⟩,
     ⟨(blockIndex 60), (blockIndex 179), ByShape.mark60, ByShape.mark179, ByShape.template78, [
       (EN.Certificate.SharedKeys.v23718,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove269),
       (EN.Certificate.SharedKeys.v33564,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove871)]⟩,
     ⟨(blockIndex 60), (blockIndex 180), ByShape.mark60, ByShape.mark180, ByShape.template78, [
       (EN.Certificate.SharedKeys.v23721,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove270),
       (EN.Certificate.SharedKeys.v33566,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove871)]⟩,
     ⟨(blockIndex 60), (blockIndex 181), ByShape.mark60, ByShape.mark181, ByShape.template82, [
       (EN.Certificate.SharedKeys.v23841,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove275),
       (EN.Certificate.SharedKeys.v33679,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove874)]⟩,
     ⟨(blockIndex 60), (blockIndex 182), ByShape.mark60, ByShape.mark182, ByShape.template82, [
       (EN.Certificate.SharedKeys.v23856,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove273),
       (EN.Certificate.SharedKeys.v33706,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove874)]⟩,
     ⟨(blockIndex 60), (blockIndex 183), ByShape.mark60, ByShape.mark183, ByShape.template82, [
       (EN.Certificate.SharedKeys.v23848,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove275),
       (EN.Certificate.SharedKeys.v33689,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove874)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives10944
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives10976


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 60), (blockIndex 184), ByShape.mark60, ByShape.mark184, ByShape.template82, [
      (EN.Certificate.SharedKeys.v23848,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove276),
      (EN.Certificate.SharedKeys.v33668,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove874)]⟩,
     ⟨(blockIndex 60), (blockIndex 185), ByShape.mark60, ByShape.mark185, ByShape.template82, [
       (EN.Certificate.SharedKeys.v23860,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove275),
       (EN.Certificate.SharedKeys.v33713,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove874)]⟩,
     ⟨(blockIndex 60), (blockIndex 186), ByShape.mark60, ByShape.mark186, ByShape.template82, [
       (EN.Certificate.SharedKeys.v23865,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove275),
       (EN.Certificate.SharedKeys.v33724,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove874)]⟩,
     ⟨(blockIndex 60), (blockIndex 187), ByShape.mark60, ByShape.mark187, ByShape.template82, [
       (EN.Certificate.SharedKeys.v23865,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove276),
       (EN.Certificate.SharedKeys.v33721,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove874)]⟩,
     ⟨(blockIndex 60), (blockIndex 188), ByShape.mark60, ByShape.mark188, ByShape.template82, [
       (EN.Certificate.SharedKeys.v23864,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove273),
       (EN.Certificate.SharedKeys.v33720,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove874)]⟩,
     ⟨(blockIndex 60), (blockIndex 189), ByShape.mark60, ByShape.mark189, ByShape.template82, [
       (EN.Certificate.SharedKeys.v23866,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove275),
       (EN.Certificate.SharedKeys.v33722,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove874)]⟩,
     ⟨(blockIndex 60), (blockIndex 190), ByShape.mark60, ByShape.mark190, ByShape.template83, [
       (EN.Certificate.SharedKeys.v20481,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove296),
       (EN.Certificate.SharedKeys.v30003,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove898)]⟩,
     ⟨(blockIndex 60), (blockIndex 191), ByShape.mark60, ByShape.mark191, ByShape.template83, [
       (EN.Certificate.SharedKeys.v20483,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove296),
       (EN.Certificate.SharedKeys.v30004,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove899)]⟩,
     ⟨(blockIndex 60), (blockIndex 192), ByShape.mark60, ByShape.mark192, ByShape.template83, [
       (EN.Certificate.SharedKeys.v20480,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove296),
       (EN.Certificate.SharedKeys.v29994,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove898)]⟩,
     ⟨(blockIndex 60), (blockIndex 193), ByShape.mark60, ByShape.mark193, ByShape.template83, [
       (EN.Certificate.SharedKeys.v20465,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove296),
       (EN.Certificate.SharedKeys.v30000,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove899)]⟩,
     ⟨(blockIndex 60), (blockIndex 194), ByShape.mark60, ByShape.mark194, ByShape.template83, [
       (EN.Certificate.SharedKeys.v20484,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove296),
       (EN.Certificate.SharedKeys.v30006,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove899)]⟩,
     ⟨(blockIndex 60), (blockIndex 195), ByShape.mark60, ByShape.mark195, ByShape.template83, [
       (EN.Certificate.SharedKeys.v20479,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove295),
       (EN.Certificate.SharedKeys.v30001,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove899)]⟩,
     ⟨(blockIndex 60), (blockIndex 196), ByShape.mark60, ByShape.mark196, ByShape.template83, [
       (EN.Certificate.SharedKeys.v20472,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove296),
       (EN.Certificate.SharedKeys.v29989,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove899)]⟩,
     ⟨(blockIndex 60), (blockIndex 197), ByShape.mark60, ByShape.mark197, ByShape.template83, [
       (EN.Certificate.SharedKeys.v20485,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove296),
       (EN.Certificate.SharedKeys.v30005,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove899)]⟩,
     ⟨(blockIndex 60), (blockIndex 198), ByShape.mark60, ByShape.mark198, ByShape.template52, [
       (EN.Certificate.SharedKeys.v20701,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove300),
       (EN.Certificate.SharedKeys.v30095,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove901)]⟩,
     ⟨(blockIndex 60), (blockIndex 199), ByShape.mark60, ByShape.mark199, ByShape.template52, [
       (EN.Certificate.SharedKeys.v20708,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove299),
       (EN.Certificate.SharedKeys.v30112,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove901)]⟩,
     ⟨(blockIndex 60), (blockIndex 200), ByShape.mark60, ByShape.mark200, ByShape.template52, [
       (EN.Certificate.SharedKeys.v20694,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove300),
       (EN.Certificate.SharedKeys.v30085,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove901)]⟩,
     ⟨(blockIndex 60), (blockIndex 201), ByShape.mark60, ByShape.mark201, ByShape.template52, [
       (EN.Certificate.SharedKeys.v20701,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove302),
       (EN.Certificate.SharedKeys.v30074,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove901)]⟩,
     ⟨(blockIndex 60), (blockIndex 202), ByShape.mark60, ByShape.mark202, ByShape.template52, [
       (EN.Certificate.SharedKeys.v20712,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove300),
       (EN.Certificate.SharedKeys.v30125,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove901)]⟩,
     ⟨(blockIndex 60), (blockIndex 203), ByShape.mark60, ByShape.mark203, ByShape.template52, [
       (EN.Certificate.SharedKeys.v20717,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove300),
       (EN.Certificate.SharedKeys.v30134,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove901)]⟩,
     ⟨(blockIndex 60), (blockIndex 204), ByShape.mark60, ByShape.mark204, ByShape.template52, [
       (EN.Certificate.SharedKeys.v20716,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove299),
       (EN.Certificate.SharedKeys.v30131,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove901)]⟩,
     ⟨(blockIndex 60), (blockIndex 205), ByShape.mark60, ByShape.mark205, ByShape.template52, [
       (EN.Certificate.SharedKeys.v20712,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove302),
       (EN.Certificate.SharedKeys.v30119,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove901)]⟩,
     ⟨(blockIndex 60), (blockIndex 206), ByShape.mark60, ByShape.mark206, ByShape.template52, [
       (EN.Certificate.SharedKeys.v20717,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove302),
       (EN.Certificate.SharedKeys.v30132,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove901)]⟩,
     ⟨(blockIndex 60), (blockIndex 207), ByShape.mark60, ByShape.mark207, ByShape.template53, [
       (EN.Certificate.SharedKeys.v23961,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove310),
       (EN.Certificate.SharedKeys.v34032,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove912)]⟩,
     ⟨(blockIndex 60), (blockIndex 208), ByShape.mark60, ByShape.mark208, ByShape.template53, [
       (EN.Certificate.SharedKeys.v23975,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove309),
       (EN.Certificate.SharedKeys.v34062,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove912)]⟩,
     ⟨(blockIndex 60), (blockIndex 209), ByShape.mark60, ByShape.mark209, ByShape.template53, [
       (EN.Certificate.SharedKeys.v23968,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove310),
       (EN.Certificate.SharedKeys.v34043,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove912)]⟩,
     ⟨(blockIndex 60), (blockIndex 210), ByShape.mark60, ByShape.mark210, ByShape.template53, [
       (EN.Certificate.SharedKeys.v23958,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove312),
       (EN.Certificate.SharedKeys.v34077,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove912)]⟩,
     ⟨(blockIndex 60), (blockIndex 211), ByShape.mark60, ByShape.mark211, ByShape.template53, [
       (EN.Certificate.SharedKeys.v23976,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove312),
       (EN.Certificate.SharedKeys.v34088,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove912)]⟩,
     ⟨(blockIndex 60), (blockIndex 212), ByShape.mark60, ByShape.mark212, ByShape.template53, [
       (EN.Certificate.SharedKeys.v23977,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove312),
       (EN.Certificate.SharedKeys.v34085,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove912)]⟩,
     ⟨(blockIndex 60), (blockIndex 213), ByShape.mark60, ByShape.mark213, ByShape.template53, [
       (EN.Certificate.SharedKeys.v23973,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove311),
       (EN.Certificate.SharedKeys.v34084,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove912)]⟩,
     ⟨(blockIndex 60), (blockIndex 214), ByShape.mark60, ByShape.mark214, ByShape.template53, [
       (EN.Certificate.SharedKeys.v23966,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove312),
       (EN.Certificate.SharedKeys.v34070,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove912)]⟩,
     ⟨(blockIndex 60), (blockIndex 215), ByShape.mark60, ByShape.mark215, ByShape.template53, [
       (EN.Certificate.SharedKeys.v23978,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove312),
       (EN.Certificate.SharedKeys.v34086,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove912)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives10976
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives11008


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 60), (blockIndex 216), ByShape.mark60, ByShape.mark216, ByShape.template54, [
      (EN.Certificate.SharedKeys.v24022,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove316),
      (EN.Certificate.SharedKeys.v34214,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove914)]⟩,
     ⟨(blockIndex 60), (blockIndex 217), ByShape.mark60, ByShape.mark217, ByShape.template54, [
       (EN.Certificate.SharedKeys.v24036,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v34244,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove914)]⟩,
     ⟨(blockIndex 60), (blockIndex 218), ByShape.mark60, ByShape.mark218, ByShape.template54, [
       (EN.Certificate.SharedKeys.v24029,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v34225,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove914)]⟩,
     ⟨(blockIndex 60), (blockIndex 219), ByShape.mark60, ByShape.mark219, ByShape.template54, [
       (EN.Certificate.SharedKeys.v24022,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove318),
       (EN.Certificate.SharedKeys.v34202,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove914)]⟩,
     ⟨(blockIndex 60), (blockIndex 220), ByShape.mark60, ByShape.mark220, ByShape.template54, [
       (EN.Certificate.SharedKeys.v24041,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v34259,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove914)]⟩,
     ⟨(blockIndex 60), (blockIndex 221), ByShape.mark60, ByShape.mark221, ByShape.template54, [
       (EN.Certificate.SharedKeys.v24048,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v34270,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove914)]⟩,
     ⟨(blockIndex 60), (blockIndex 222), ByShape.mark60, ByShape.mark222, ByShape.template54, [
       (EN.Certificate.SharedKeys.v24047,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v34267,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove914)]⟩,
     ⟨(blockIndex 60), (blockIndex 223), ByShape.mark60, ByShape.mark223, ByShape.template54, [
       (EN.Certificate.SharedKeys.v24046,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v34266,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove914)]⟩,
     ⟨(blockIndex 60), (blockIndex 224), ByShape.mark60, ByShape.mark224, ByShape.template54, [
       (EN.Certificate.SharedKeys.v24041,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove318),
       (EN.Certificate.SharedKeys.v34252,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove914)]⟩,
     ⟨(blockIndex 60), (blockIndex 225), ByShape.mark60, ByShape.mark225, ByShape.template54, [
       (EN.Certificate.SharedKeys.v24048,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove318),
       (EN.Certificate.SharedKeys.v34268,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove914)]⟩,
     ⟨(blockIndex 60), (blockIndex 226), ByShape.mark60, ByShape.mark226, ByShape.template55, [
       (EN.Certificate.SharedKeys.v29722,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove386),
       (EN.Certificate.SharedKeys.v36146,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove988)]⟩,
     ⟨(blockIndex 60), (blockIndex 227), ByShape.mark60, ByShape.mark227, ByShape.template55, [
       (EN.Certificate.SharedKeys.v29714,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove386),
       (EN.Certificate.SharedKeys.v36152,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove989)]⟩,
     ⟨(blockIndex 60), (blockIndex 228), ByShape.mark60, ByShape.mark228, ByShape.template55, [
       (EN.Certificate.SharedKeys.v29705,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove386),
       (EN.Certificate.SharedKeys.v36144,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove990)]⟩,
     ⟨(blockIndex 60), (blockIndex 229), ByShape.mark60, ByShape.mark229, ByShape.template55, [
       (EN.Certificate.SharedKeys.v29740,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove386),
       (EN.Certificate.SharedKeys.v36155,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove990)]⟩,
     ⟨(blockIndex 60), (blockIndex 230), ByShape.mark60, ByShape.mark230, ByShape.template55, [
       (EN.Certificate.SharedKeys.v29746,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove386),
       (EN.Certificate.SharedKeys.v36163,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove990)]⟩,
     ⟨(blockIndex 60), (blockIndex 231), ByShape.mark60, ByShape.mark231, ByShape.template55, [
       (EN.Certificate.SharedKeys.v29735,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove386),
       (EN.Certificate.SharedKeys.v36160,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove989)]⟩,
     ⟨(blockIndex 60), (blockIndex 232), ByShape.mark60, ByShape.mark232, ByShape.template55, [
       (EN.Certificate.SharedKeys.v29747,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove386),
       (EN.Certificate.SharedKeys.v36162,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove990)]⟩,
     ⟨(blockIndex 60), (blockIndex 233), ByShape.mark60, ByShape.mark233, ByShape.template55, [
       (EN.Certificate.SharedKeys.v29745,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove386),
       (EN.Certificate.SharedKeys.v36157,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove988)]⟩,
     ⟨(blockIndex 60), (blockIndex 234), ByShape.mark60, ByShape.mark234, ByShape.template56, [
       (EN.Certificate.SharedKeys.v29836,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove389),
       (EN.Certificate.SharedKeys.v36180,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove993)]⟩,
     ⟨(blockIndex 60), (blockIndex 235), ByShape.mark60, ByShape.mark235, ByShape.template56, [
       (EN.Certificate.SharedKeys.v29836,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove390),
       (EN.Certificate.SharedKeys.v36196,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove992)]⟩,
     ⟨(blockIndex 60), (blockIndex 236), ByShape.mark60, ByShape.mark236, ByShape.template56, [
       (EN.Certificate.SharedKeys.v29827,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove390),
       (EN.Certificate.SharedKeys.v36187,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove993)]⟩,
     ⟨(blockIndex 60), (blockIndex 237), ByShape.mark60, ByShape.mark237, ByShape.template56, [
       (EN.Certificate.SharedKeys.v29827,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove389),
       (EN.Certificate.SharedKeys.v36172,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove993)]⟩,
     ⟨(blockIndex 60), (blockIndex 238), ByShape.mark60, ByShape.mark238, ByShape.template56, [
       (EN.Certificate.SharedKeys.v29847,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove389),
       (EN.Certificate.SharedKeys.v36210,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove993)]⟩,
     ⟨(blockIndex 60), (blockIndex 239), ByShape.mark60, ByShape.mark239, ByShape.template56, [
       (EN.Certificate.SharedKeys.v29853,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove390),
       (EN.Certificate.SharedKeys.v36214,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove993)]⟩,
     ⟨(blockIndex 60), (blockIndex 240), ByShape.mark60, ByShape.mark240, ByShape.template56, [
       (EN.Certificate.SharedKeys.v29847,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove390),
       (EN.Certificate.SharedKeys.v36213,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove992)]⟩,
     ⟨(blockIndex 60), (blockIndex 241), ByShape.mark60, ByShape.mark241, ByShape.template56, [
       (EN.Certificate.SharedKeys.v29853,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove389),
       (EN.Certificate.SharedKeys.v36207,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove992)]⟩,
     ⟨(blockIndex 60), (blockIndex 242), ByShape.mark60, ByShape.mark242, ByShape.template56, [
       (EN.Certificate.SharedKeys.v29852,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove390),
       (EN.Certificate.SharedKeys.v36201,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove993)]⟩,
     ⟨(blockIndex 60), (blockIndex 243), ByShape.mark60, ByShape.mark243, ByShape.template57, [
       (EN.Certificate.SharedKeys.v33524,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove397),
       (EN.Certificate.SharedKeys.v36392,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1004)]⟩,
     ⟨(blockIndex 60), (blockIndex 244), ByShape.mark60, ByShape.mark244, ByShape.template57, [
       (EN.Certificate.SharedKeys.v33543,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove397),
       (EN.Certificate.SharedKeys.v36407,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1003)]⟩,
     ⟨(blockIndex 60), (blockIndex 245), ByShape.mark60, ByShape.mark245, ByShape.template57, [
       (EN.Certificate.SharedKeys.v33534,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove397),
       (EN.Certificate.SharedKeys.v36399,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1004)]⟩,
     ⟨(blockIndex 60), (blockIndex 246), ByShape.mark60, ByShape.mark246, ByShape.template57, [
       (EN.Certificate.SharedKeys.v33558,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove397),
       (EN.Certificate.SharedKeys.v36410,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1004)]⟩,
     ⟨(blockIndex 60), (blockIndex 247), ByShape.mark60, ByShape.mark247, ByShape.template57, [
       (EN.Certificate.SharedKeys.v33573,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove397),
       (EN.Certificate.SharedKeys.v36414,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1004)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives11008
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives11040


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 60), (blockIndex 248), ByShape.mark60, ByShape.mark248, ByShape.template57, [
      (EN.Certificate.SharedKeys.v33570,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove397),
      (EN.Certificate.SharedKeys.v36392,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1006)]⟩,
     ⟨(blockIndex 60), (blockIndex 249), ByShape.mark60, ByShape.mark249, ByShape.template57, [
       (EN.Certificate.SharedKeys.v33564,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove397),
       (EN.Certificate.SharedKeys.v36413,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1003)]⟩,
     ⟨(blockIndex 60), (blockIndex 250), ByShape.mark60, ByShape.mark250, ByShape.template57, [
       (EN.Certificate.SharedKeys.v33572,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove397),
       (EN.Certificate.SharedKeys.v36407,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1005)]⟩,
     ⟨(blockIndex 60), (blockIndex 251), ByShape.mark60, ByShape.mark251, ByShape.template57, [
       (EN.Certificate.SharedKeys.v33571,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove397),
       (EN.Certificate.SharedKeys.v36399,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1006)]⟩,
     ⟨(blockIndex 60), (blockIndex 252), ByShape.mark60, ByShape.mark252, ByShape.template58, [
       (EN.Certificate.SharedKeys.v33680,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove400),
       (EN.Certificate.SharedKeys.v36430,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1009)]⟩,
     ⟨(blockIndex 60), (blockIndex 253), ByShape.mark60, ByShape.mark253, ByShape.template58, [
       (EN.Certificate.SharedKeys.v33699,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove400),
       (EN.Certificate.SharedKeys.v36445,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1008)]⟩,
     ⟨(blockIndex 60), (blockIndex 254), ByShape.mark60, ByShape.mark254, ByShape.template58, [
       (EN.Certificate.SharedKeys.v33690,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove400),
       (EN.Certificate.SharedKeys.v36437,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1009)]⟩,
     ⟨(blockIndex 60), (blockIndex 255), ByShape.mark60, ByShape.mark255, ByShape.template58, [
       (EN.Certificate.SharedKeys.v33669,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove400),
       (EN.Certificate.SharedKeys.v36421,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1009)]⟩,
     ⟨(blockIndex 60), (blockIndex 256), ByShape.mark60, ByShape.mark256, ByShape.template58, [
       (EN.Certificate.SharedKeys.v33714,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove400),
       (EN.Certificate.SharedKeys.v36448,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1009)]⟩,
     ⟨(blockIndex 60), (blockIndex 257), ByShape.mark60, ByShape.mark257, ByShape.template58, [
       (EN.Certificate.SharedKeys.v33729,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove400),
       (EN.Certificate.SharedKeys.v36452,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1009)]⟩,
     ⟨(blockIndex 60), (blockIndex 258), ByShape.mark60, ByShape.mark258, ByShape.template58, [
       (EN.Certificate.SharedKeys.v33726,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove400),
       (EN.Certificate.SharedKeys.v36430,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1011)]⟩,
     ⟨(blockIndex 60), (blockIndex 259), ByShape.mark60, ByShape.mark259, ByShape.template58, [
       (EN.Certificate.SharedKeys.v33720,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove400),
       (EN.Certificate.SharedKeys.v36451,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1008)]⟩,
     ⟨(blockIndex 60), (blockIndex 260), ByShape.mark60, ByShape.mark260, ByShape.template58, [
       (EN.Certificate.SharedKeys.v33728,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove400),
       (EN.Certificate.SharedKeys.v36445,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1010)]⟩,
     ⟨(blockIndex 60), (blockIndex 261), ByShape.mark60, ByShape.mark261, ByShape.template58, [
       (EN.Certificate.SharedKeys.v33727,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove400),
       (EN.Certificate.SharedKeys.v36437,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1011)]⟩,
     ⟨(blockIndex 60), (blockIndex 262), ByShape.mark60, ByShape.mark262, ByShape.template59, [
       (EN.Certificate.SharedKeys.v30004,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove421),
       (EN.Certificate.SharedKeys.v36258,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1040)]⟩,
     ⟨(blockIndex 60), (blockIndex 263), ByShape.mark60, ByShape.mark263, ByShape.template59, [
       (EN.Certificate.SharedKeys.v30011,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove421),
       (EN.Certificate.SharedKeys.v36265,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1041)]⟩,
     ⟨(blockIndex 60), (blockIndex 264), ByShape.mark60, ByShape.mark264, ByShape.template59, [
       (EN.Certificate.SharedKeys.v29995,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove421),
       (EN.Certificate.SharedKeys.v36256,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1042)]⟩,
     ⟨(blockIndex 60), (blockIndex 265), ByShape.mark60, ByShape.mark265, ByShape.template59, [
       (EN.Certificate.SharedKeys.v30009,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove422),
       (EN.Certificate.SharedKeys.v36272,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1042)]⟩,
     ⟨(blockIndex 60), (blockIndex 266), ByShape.mark60, ByShape.mark266, ByShape.template59, [
       (EN.Certificate.SharedKeys.v30018,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove422),
       (EN.Certificate.SharedKeys.v36280,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1042)]⟩,
     ⟨(blockIndex 60), (blockIndex 267), ByShape.mark60, ByShape.mark267, ByShape.template59, [
       (EN.Certificate.SharedKeys.v30001,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove422),
       (EN.Certificate.SharedKeys.v36277,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1041)]⟩,
     ⟨(blockIndex 60), (blockIndex 268), ByShape.mark60, ByShape.mark268, ByShape.template59, [
       (EN.Certificate.SharedKeys.v29991,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove422),
       (EN.Certificate.SharedKeys.v36269,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1042)]⟩,
     ⟨(blockIndex 60), (blockIndex 269), ByShape.mark60, ByShape.mark269, ByShape.template59, [
       (EN.Certificate.SharedKeys.v30019,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove422),
       (EN.Certificate.SharedKeys.v36279,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1042)]⟩,
     ⟨(blockIndex 60), (blockIndex 270), ByShape.mark60, ByShape.mark270, ByShape.template59, [
       (EN.Certificate.SharedKeys.v30017,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove422),
       (EN.Certificate.SharedKeys.v36274,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1040)]⟩,
     ⟨(blockIndex 60), (blockIndex 271), ByShape.mark60, ByShape.mark271, ByShape.template60, [
       (EN.Certificate.SharedKeys.v30096,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove424),
       (EN.Certificate.SharedKeys.v36299,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1045)]⟩,
     ⟨(blockIndex 60), (blockIndex 272), ByShape.mark60, ByShape.mark272, ByShape.template60, [
       (EN.Certificate.SharedKeys.v30105,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove424),
       (EN.Certificate.SharedKeys.v36317,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1044)]⟩,
     ⟨(blockIndex 60), (blockIndex 273), ByShape.mark60, ByShape.mark273, ByShape.template60, [
       (EN.Certificate.SharedKeys.v30086,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove424),
       (EN.Certificate.SharedKeys.v36307,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1045)]⟩,
     ⟨(blockIndex 60), (blockIndex 274), ByShape.mark60, ByShape.mark274, ByShape.template60, [
       (EN.Certificate.SharedKeys.v30075,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove424),
       (EN.Certificate.SharedKeys.v36290,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1045)]⟩,
     ⟨(blockIndex 60), (blockIndex 275), ByShape.mark60, ByShape.mark275, ByShape.template60, [
       (EN.Certificate.SharedKeys.v30126,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove424),
       (EN.Certificate.SharedKeys.v36337,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1045)]⟩,
     ⟨(blockIndex 60), (blockIndex 276), ByShape.mark60, ByShape.mark276, ByShape.template60, [
       (EN.Certificate.SharedKeys.v30138,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove424),
       (EN.Certificate.SharedKeys.v36341,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1045)]⟩,
     ⟨(blockIndex 60), (blockIndex 277), ByShape.mark60, ByShape.mark277, ByShape.template60, [
       (EN.Certificate.SharedKeys.v30131,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove424),
       (EN.Certificate.SharedKeys.v36340,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1044)]⟩,
     ⟨(blockIndex 60), (blockIndex 278), ByShape.mark60, ByShape.mark278, ByShape.template60, [
       (EN.Certificate.SharedKeys.v30120,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove424),
       (EN.Certificate.SharedKeys.v36323,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1045)]⟩,
     ⟨(blockIndex 60), (blockIndex 279), ByShape.mark60, ByShape.mark279, ByShape.template60, [
       (EN.Certificate.SharedKeys.v30137,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove424),
       (EN.Certificate.SharedKeys.v36334,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1044)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives11040
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives11072


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 60), (blockIndex 280), ByShape.mark60, ByShape.mark280, ByShape.template60, [
      (EN.Certificate.SharedKeys.v30136,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove424),
      (EN.Certificate.SharedKeys.v36328,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1045)]⟩,
     ⟨(blockIndex 60), (blockIndex 281), ByShape.mark60, ByShape.mark281, ByShape.template61, [
       (EN.Certificate.SharedKeys.v34033,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove435),
       (EN.Certificate.SharedKeys.v36495,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1055)]⟩,
     ⟨(blockIndex 60), (blockIndex 282), ByShape.mark60, ByShape.mark282, ByShape.template61, [
       (EN.Certificate.SharedKeys.v34054,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove435),
       (EN.Certificate.SharedKeys.v36506,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1054)]⟩,
     ⟨(blockIndex 60), (blockIndex 283), ByShape.mark60, ByShape.mark283, ByShape.template61, [
       (EN.Certificate.SharedKeys.v34044,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove435),
       (EN.Certificate.SharedKeys.v36500,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1055)]⟩,
     ⟨(blockIndex 60), (blockIndex 284), ByShape.mark60, ByShape.mark284, ByShape.template61, [
       (EN.Certificate.SharedKeys.v34078,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove435),
       (EN.Certificate.SharedKeys.v36509,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1055)]⟩,
     ⟨(blockIndex 60), (blockIndex 285), ByShape.mark60, ByShape.mark285, ByShape.template61, [
       (EN.Certificate.SharedKeys.v34093,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove435),
       (EN.Certificate.SharedKeys.v36513,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1055)]⟩,
     ⟨(blockIndex 60), (blockIndex 286), ByShape.mark60, ByShape.mark286, ByShape.template61, [
       (EN.Certificate.SharedKeys.v34090,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove435),
       (EN.Certificate.SharedKeys.v36471,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1055)]⟩,
     ⟨(blockIndex 60), (blockIndex 287), ByShape.mark60, ByShape.mark287, ByShape.template61, [
       (EN.Certificate.SharedKeys.v34084,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove435),
       (EN.Certificate.SharedKeys.v36512,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1054)]⟩,
     ⟨(blockIndex 60), (blockIndex 288), ByShape.mark60, ByShape.mark288, ByShape.template61, [
       (EN.Certificate.SharedKeys.v34071,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove435),
       (EN.Certificate.SharedKeys.v36462,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1055)]⟩,
     ⟨(blockIndex 60), (blockIndex 289), ByShape.mark60, ByShape.mark289, ByShape.template61, [
       (EN.Certificate.SharedKeys.v34092,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove435),
       (EN.Certificate.SharedKeys.v36489,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1054)]⟩,
     ⟨(blockIndex 60), (blockIndex 290), ByShape.mark60, ByShape.mark290, ByShape.template61, [
       (EN.Certificate.SharedKeys.v34091,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove435),
       (EN.Certificate.SharedKeys.v36479,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1055)]⟩,
     ⟨(blockIndex 60), (blockIndex 291), ByShape.mark60, ByShape.mark291, ByShape.template62, [
       (EN.Certificate.SharedKeys.v34215,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove437),
       (EN.Certificate.SharedKeys.v36567,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1058)]⟩,
     ⟨(blockIndex 60), (blockIndex 292), ByShape.mark60, ByShape.mark292, ByShape.template62, [
       (EN.Certificate.SharedKeys.v34236,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove437),
       (EN.Certificate.SharedKeys.v36578,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1057)]⟩,
     ⟨(blockIndex 60), (blockIndex 293), ByShape.mark60, ByShape.mark293, ByShape.template62, [
       (EN.Certificate.SharedKeys.v34226,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove437),
       (EN.Certificate.SharedKeys.v36572,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1058)]⟩,
     ⟨(blockIndex 60), (blockIndex 294), ByShape.mark60, ByShape.mark294, ByShape.template62, [
       (EN.Certificate.SharedKeys.v34203,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove437),
       (EN.Certificate.SharedKeys.v36524,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1058)]⟩,
     ⟨(blockIndex 60), (blockIndex 295), ByShape.mark60, ByShape.mark295, ByShape.template62, [
       (EN.Certificate.SharedKeys.v34260,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove437),
       (EN.Certificate.SharedKeys.v36581,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1058)]⟩,
     ⟨(blockIndex 60), (blockIndex 296), ByShape.mark60, ByShape.mark296, ByShape.template62, [
       (EN.Certificate.SharedKeys.v34275,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove437),
       (EN.Certificate.SharedKeys.v36585,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1058)]⟩,
     ⟨(blockIndex 60), (blockIndex 297), ByShape.mark60, ByShape.mark297, ByShape.template62, [
       (EN.Certificate.SharedKeys.v34272,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove437),
       (EN.Certificate.SharedKeys.v36543,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1058)]⟩,
     ⟨(blockIndex 60), (blockIndex 298), ByShape.mark60, ByShape.mark298, ByShape.template62, [
       (EN.Certificate.SharedKeys.v34266,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove437),
       (EN.Certificate.SharedKeys.v36584,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1057)]⟩,
     ⟨(blockIndex 60), (blockIndex 299), ByShape.mark60, ByShape.mark299, ByShape.template62, [
       (EN.Certificate.SharedKeys.v34253,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove437),
       (EN.Certificate.SharedKeys.v36534,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1058)]⟩,
     ⟨(blockIndex 60), (blockIndex 300), ByShape.mark60, ByShape.mark300, ByShape.template62, [
       (EN.Certificate.SharedKeys.v34274,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove437),
       (EN.Certificate.SharedKeys.v36561,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1057)]⟩,
     ⟨(blockIndex 60), (blockIndex 301), ByShape.mark60, ByShape.mark301, ByShape.template62, [
       (EN.Certificate.SharedKeys.v34273,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove437),
       (EN.Certificate.SharedKeys.v36551,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1058)]⟩,
     ⟨(blockIndex 61), (blockIndex 61), ByShape.mark61, ByShape.mark61, ByShape.template92, [
       (EN.Certificate.SharedKeys.v20174,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove121),
       (EN.Certificate.SharedKeys.v31650,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove716)]⟩,
     ⟨(blockIndex 61), (blockIndex 62), ByShape.mark61, ByShape.mark62, ByShape.template92, [
       (EN.Certificate.SharedKeys.v20179,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove121),
       (EN.Certificate.SharedKeys.v31651,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove716)]⟩,
     ⟨(blockIndex 61), (blockIndex 63), ByShape.mark61, ByShape.mark63, ByShape.template92, [
       (EN.Certificate.SharedKeys.v20180,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove121),
       (EN.Certificate.SharedKeys.v31652,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove716)]⟩,
     ⟨(blockIndex 61), (blockIndex 64), ByShape.mark61, ByShape.mark64, ByShape.template92, [
       (EN.Certificate.SharedKeys.v20167,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove121),
       (EN.Certificate.SharedKeys.v31653,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove716)]⟩,
     ⟨(blockIndex 61), (blockIndex 65), ByShape.mark61, ByShape.mark65, ByShape.template92, [
       (EN.Certificate.SharedKeys.v20175,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove121),
       (EN.Certificate.SharedKeys.v31655,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove716)]⟩,
     ⟨(blockIndex 61), (blockIndex 66), ByShape.mark61, ByShape.mark66, ByShape.template92, [
       (EN.Certificate.SharedKeys.v20176,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove122),
       (EN.Certificate.SharedKeys.v31654,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove717)]⟩,
     ⟨(blockIndex 61), (blockIndex 67), ByShape.mark61, ByShape.mark67, ByShape.template92, [
       (EN.Certificate.SharedKeys.v20177,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove121),
       (EN.Certificate.SharedKeys.v31657,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove716)]⟩,
     ⟨(blockIndex 61), (blockIndex 68), ByShape.mark61, ByShape.mark68, ByShape.template92, [
       (EN.Certificate.SharedKeys.v20178,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove122),
       (EN.Certificate.SharedKeys.v31656,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove717)]⟩,
     ⟨(blockIndex 61), (blockIndex 69), ByShape.mark61, ByShape.mark69, ByShape.template93, [
       (EN.Certificate.SharedKeys.v21131,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove123),
       (EN.Certificate.SharedKeys.v31769,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove718)]⟩,
     ⟨(blockIndex 61), (blockIndex 70), ByShape.mark61, ByShape.mark70, ByShape.template93, [
       (EN.Certificate.SharedKeys.v21137,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove123),
       (EN.Certificate.SharedKeys.v31771,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove718)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives11072
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives11104


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 61), (blockIndex 71), ByShape.mark61, ByShape.mark71, ByShape.template93, [
      (EN.Certificate.SharedKeys.v21138,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove123),
      (EN.Certificate.SharedKeys.v31772,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove718)]⟩,
     ⟨(blockIndex 61), (blockIndex 72), ByShape.mark61, ByShape.mark72, ByShape.template93, [
       (EN.Certificate.SharedKeys.v21136,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove123),
       (EN.Certificate.SharedKeys.v31770,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove718)]⟩,
     ⟨(blockIndex 61), (blockIndex 73), ByShape.mark61, ByShape.mark73, ByShape.template93, [
       (EN.Certificate.SharedKeys.v21132,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove123),
       (EN.Certificate.SharedKeys.v31773,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove718)]⟩,
     ⟨(blockIndex 61), (blockIndex 74), ByShape.mark61, ByShape.mark74, ByShape.template93, [
       (EN.Certificate.SharedKeys.v21135,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove123),
       (EN.Certificate.SharedKeys.v31776,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove718)]⟩,
     ⟨(blockIndex 61), (blockIndex 75), ByShape.mark61, ByShape.mark75, ByShape.template93, [
       (EN.Certificate.SharedKeys.v21133,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove123),
       (EN.Certificate.SharedKeys.v31774,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove718)]⟩,
     ⟨(blockIndex 61), (blockIndex 76), ByShape.mark61, ByShape.mark76, ByShape.template93, [
       (EN.Certificate.SharedKeys.v21140,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove123),
       (EN.Certificate.SharedKeys.v31779,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove718)]⟩,
     ⟨(blockIndex 61), (blockIndex 77), ByShape.mark61, ByShape.mark77, ByShape.template93, [
       (EN.Certificate.SharedKeys.v21139,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove123),
       (EN.Certificate.SharedKeys.v31777,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove718)]⟩,
     ⟨(blockIndex 61), (blockIndex 78), ByShape.mark61, ByShape.mark78, ByShape.template94, [
       (EN.Certificate.SharedKeys.v09615,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove11)]⟩,
     ⟨(blockIndex 61), (blockIndex 79), ByShape.mark61, ByShape.mark79, ByShape.template95, [
       (EN.Certificate.SharedKeys.v24225,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove150),
       (EN.Certificate.SharedKeys.v32632,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove737)]⟩,
     ⟨(blockIndex 61), (blockIndex 80), ByShape.mark61, ByShape.mark80, ByShape.template94, [
       (EN.Certificate.SharedKeys.v09641,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove11)]⟩,
     ⟨(blockIndex 61), (blockIndex 81), ByShape.mark61, ByShape.mark81, ByShape.template95, [
       (EN.Certificate.SharedKeys.v24215,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove150),
       (EN.Certificate.SharedKeys.v32593,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove737)]⟩,
     ⟨(blockIndex 61), (blockIndex 82), ByShape.mark61, ByShape.mark82, ByShape.template94, [
       (EN.Certificate.SharedKeys.v09648,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove11)]⟩,
     ⟨(blockIndex 61), (blockIndex 83), ByShape.mark61, ByShape.mark83, ByShape.template95, [
       (EN.Certificate.SharedKeys.v24229,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove150),
       (EN.Certificate.SharedKeys.v32635,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove737)]⟩,
     ⟨(blockIndex 61), (blockIndex 84), ByShape.mark61, ByShape.mark84, ByShape.template94, [
       (EN.Certificate.SharedKeys.v09621,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove11)]⟩,
     ⟨(blockIndex 61), (blockIndex 85), ByShape.mark61, ByShape.mark85, ByShape.template95, [
       (EN.Certificate.SharedKeys.v24226,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove150),
       (EN.Certificate.SharedKeys.v32634,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove737)]⟩,
     ⟨(blockIndex 61), (blockIndex 86), ByShape.mark61, ByShape.mark86, ByShape.template94, [
       (EN.Certificate.SharedKeys.v09634,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove11)]⟩,
     ⟨(blockIndex 61), (blockIndex 87), ByShape.mark61, ByShape.mark87, ByShape.template95, [
       (EN.Certificate.SharedKeys.v24228,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove150),
       (EN.Certificate.SharedKeys.v32633,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove737)]⟩,
     ⟨(blockIndex 61), (blockIndex 88), ByShape.mark61, ByShape.mark88, ByShape.template94, [
       (EN.Certificate.SharedKeys.v09655,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove11)]⟩,
     ⟨(blockIndex 61), (blockIndex 89), ByShape.mark61, ByShape.mark89, ByShape.template95, [
       (EN.Certificate.SharedKeys.v24216,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove151),
       (EN.Certificate.SharedKeys.v32602,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove737)]⟩,
     ⟨(blockIndex 61), (blockIndex 90), ByShape.mark61, ByShape.mark90, ByShape.template95, [
       (EN.Certificate.SharedKeys.v24222,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove150),
       (EN.Certificate.SharedKeys.v32610,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove737)]⟩,
     ⟨(blockIndex 61), (blockIndex 91), ByShape.mark61, ByShape.mark91, ByShape.template96, [
       (EN.Certificate.SharedKeys.v28281,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove154),
       (EN.Certificate.SharedKeys.v37225,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove742)]⟩,
     ⟨(blockIndex 61), (blockIndex 92), ByShape.mark61, ByShape.mark92, ByShape.template96, [
       (EN.Certificate.SharedKeys.v28282,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove153),
       (EN.Certificate.SharedKeys.v37226,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove740)]⟩,
     ⟨(blockIndex 61), (blockIndex 93), ByShape.mark61, ByShape.mark93, ByShape.template96, [
       (EN.Certificate.SharedKeys.v28284,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove153),
       (EN.Certificate.SharedKeys.v37227,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove740)]⟩,
     ⟨(blockIndex 61), (blockIndex 94), ByShape.mark61, ByShape.mark94, ByShape.template96, [
       (EN.Certificate.SharedKeys.v28283,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove153),
       (EN.Certificate.SharedKeys.v37226,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove739)]⟩,
     ⟨(blockIndex 61), (blockIndex 95), ByShape.mark61, ByShape.mark95, ByShape.template96, [
       (EN.Certificate.SharedKeys.v28282,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove154),
       (EN.Certificate.SharedKeys.v37226,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove741)]⟩,
     ⟨(blockIndex 61), (blockIndex 96), ByShape.mark61, ByShape.mark96, ByShape.template96, [
       (EN.Certificate.SharedKeys.v28284,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove154),
       (EN.Certificate.SharedKeys.v37227,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove742)]⟩,
     ⟨(blockIndex 61), (blockIndex 97), ByShape.mark61, ByShape.mark97, ByShape.template96, [
       (EN.Certificate.SharedKeys.v28285,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove154),
       (EN.Certificate.SharedKeys.v37229,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove742)]⟩,
     ⟨(blockIndex 61), (blockIndex 98), ByShape.mark61, ByShape.mark98, ByShape.template96, [
       (EN.Certificate.SharedKeys.v28286,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove153),
       (EN.Certificate.SharedKeys.v37228,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove742)]⟩,
     ⟨(blockIndex 61), (blockIndex 99), ByShape.mark61, ByShape.mark99, ByShape.template97, [
       (EN.Certificate.SharedKeys.v24986,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove161),
       (EN.Certificate.SharedKeys.v35053,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove757)]⟩,
     ⟨(blockIndex 61), (blockIndex 100), ByShape.mark61, ByShape.mark100, ByShape.template97, [
       (EN.Certificate.SharedKeys.v24991,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove161),
       (EN.Certificate.SharedKeys.v35056,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove757)]⟩,
     ⟨(blockIndex 61), (blockIndex 101), ByShape.mark61, ByShape.mark101, ByShape.template97, [
       (EN.Certificate.SharedKeys.v24994,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove161),
       (EN.Certificate.SharedKeys.v35059,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove757)]⟩,
     ⟨(blockIndex 61), (blockIndex 102), ByShape.mark61, ByShape.mark102, ByShape.template97, [
       (EN.Certificate.SharedKeys.v24987,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove161),
       (EN.Certificate.SharedKeys.v35055,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove757)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives11104
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives11136


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 61), (blockIndex 103), ByShape.mark61, ByShape.mark103, ByShape.template97, [
      (EN.Certificate.SharedKeys.v24989,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove161),
      (EN.Certificate.SharedKeys.v35054,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove757)]⟩,
     ⟨(blockIndex 61), (blockIndex 104), ByShape.mark61, ByShape.mark104, ByShape.template97, [
       (EN.Certificate.SharedKeys.v24990,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove161),
       (EN.Certificate.SharedKeys.v35055,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove758)]⟩,
     ⟨(blockIndex 61), (blockIndex 105), ByShape.mark61, ByShape.mark105, ByShape.template97, [
       (EN.Certificate.SharedKeys.v24992,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove161),
       (EN.Certificate.SharedKeys.v35057,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove757)]⟩,
     ⟨(blockIndex 61), (blockIndex 106), ByShape.mark61, ByShape.mark106, ByShape.template97, [
       (EN.Certificate.SharedKeys.v24993,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove161),
       (EN.Certificate.SharedKeys.v35057,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove758)]⟩,
     ⟨(blockIndex 61), (blockIndex 107), ByShape.mark61, ByShape.mark107, ByShape.template98, [
       (EN.Certificate.SharedKeys.v28588,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v37316,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove761)]⟩,
     ⟨(blockIndex 61), (blockIndex 108), ByShape.mark61, ByShape.mark108, ByShape.template98, [
       (EN.Certificate.SharedKeys.v28593,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v37322,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove761)]⟩,
     ⟨(blockIndex 61), (blockIndex 109), ByShape.mark61, ByShape.mark109, ByShape.template98, [
       (EN.Certificate.SharedKeys.v28595,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v37323,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove761)]⟩,
     ⟨(blockIndex 61), (blockIndex 110), ByShape.mark61, ByShape.mark110, ByShape.template98, [
       (EN.Certificate.SharedKeys.v28594,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v37321,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove761)]⟩,
     ⟨(blockIndex 61), (blockIndex 111), ByShape.mark61, ByShape.mark111, ByShape.template98, [
       (EN.Certificate.SharedKeys.v28589,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v37318,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove761)]⟩,
     ⟨(blockIndex 61), (blockIndex 112), ByShape.mark61, ByShape.mark112, ByShape.template98, [
       (EN.Certificate.SharedKeys.v28592,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v37320,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove761)]⟩,
     ⟨(blockIndex 61), (blockIndex 113), ByShape.mark61, ByShape.mark113, ByShape.template98, [
       (EN.Certificate.SharedKeys.v28590,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v37317,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove761)]⟩,
     ⟨(blockIndex 61), (blockIndex 114), ByShape.mark61, ByShape.mark114, ByShape.template98, [
       (EN.Certificate.SharedKeys.v28596,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v37326,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove761)]⟩,
     ⟨(blockIndex 61), (blockIndex 115), ByShape.mark61, ByShape.mark115, ByShape.template98, [
       (EN.Certificate.SharedKeys.v28598,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v37324,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove761)]⟩,
     ⟨(blockIndex 61), (blockIndex 116), ByShape.mark61, ByShape.mark116, ByShape.template99, [
       (EN.Certificate.SharedKeys.v28287,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove196),
       (EN.Certificate.SharedKeys.v38287,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove780)]⟩,
     ⟨(blockIndex 61), (blockIndex 117), ByShape.mark61, ByShape.mark117, ByShape.template99, [
       (EN.Certificate.SharedKeys.v28293,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove196),
       (EN.Certificate.SharedKeys.v38291,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove780)]⟩,
     ⟨(blockIndex 61), (blockIndex 118), ByShape.mark61, ByShape.mark118, ByShape.template99, [
       (EN.Certificate.SharedKeys.v28294,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove196),
       (EN.Certificate.SharedKeys.v38292,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove780)]⟩,
     ⟨(blockIndex 61), (blockIndex 119), ByShape.mark61, ByShape.mark119, ByShape.template99, [
       (EN.Certificate.SharedKeys.v28282,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove196),
       (EN.Certificate.SharedKeys.v38288,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove780)]⟩,
     ⟨(blockIndex 61), (blockIndex 120), ByShape.mark61, ByShape.mark120, ByShape.template99, [
       (EN.Certificate.SharedKeys.v28288,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove196),
       (EN.Certificate.SharedKeys.v38290,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove780)]⟩,
     ⟨(blockIndex 61), (blockIndex 121), ByShape.mark61, ByShape.mark121, ByShape.template99, [
       (EN.Certificate.SharedKeys.v28290,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove196),
       (EN.Certificate.SharedKeys.v38294,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove780)]⟩,
     ⟨(blockIndex 61), (blockIndex 122), ByShape.mark61, ByShape.mark122, ByShape.template99, [
       (EN.Certificate.SharedKeys.v28291,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove196),
       (EN.Certificate.SharedKeys.v38293,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove780)]⟩,
     ⟨(blockIndex 61), (blockIndex 123), ByShape.mark61, ByShape.mark123, ByShape.template99, [
       (EN.Certificate.SharedKeys.v28295,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove196),
       (EN.Certificate.SharedKeys.v38296,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove780)]⟩,
     ⟨(blockIndex 61), (blockIndex 124), ByShape.mark61, ByShape.mark124, ByShape.template100, [
       (EN.Certificate.SharedKeys.v31349,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove199),
       (EN.Certificate.SharedKeys.v38911,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove783)]⟩,
     ⟨(blockIndex 61), (blockIndex 125), ByShape.mark61, ByShape.mark125, ByShape.template100, [
       (EN.Certificate.SharedKeys.v31353,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove199),
       (EN.Certificate.SharedKeys.v38913,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove782)]⟩,
     ⟨(blockIndex 61), (blockIndex 126), ByShape.mark61, ByShape.mark126, ByShape.template100, [
       (EN.Certificate.SharedKeys.v31354,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove199),
       (EN.Certificate.SharedKeys.v38914,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove782)]⟩,
     ⟨(blockIndex 61), (blockIndex 127), ByShape.mark61, ByShape.mark127, ByShape.template100, [
       (EN.Certificate.SharedKeys.v31353,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove200),
       (EN.Certificate.SharedKeys.v38912,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove782)]⟩,
     ⟨(blockIndex 61), (blockIndex 128), ByShape.mark61, ByShape.mark128, ByShape.template100, [
       (EN.Certificate.SharedKeys.v31350,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove199),
       (EN.Certificate.SharedKeys.v38912,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove783)]⟩,
     ⟨(blockIndex 61), (blockIndex 129), ByShape.mark61, ByShape.mark129, ByShape.template100, [
       (EN.Certificate.SharedKeys.v31352,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove199),
       (EN.Certificate.SharedKeys.v38914,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove783)]⟩,
     ⟨(blockIndex 61), (blockIndex 130), ByShape.mark61, ByShape.mark130, ByShape.template100, [
       (EN.Certificate.SharedKeys.v31355,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove199),
       (EN.Certificate.SharedKeys.v38917,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove782)]⟩,
     ⟨(blockIndex 61), (blockIndex 131), ByShape.mark61, ByShape.mark131, ByShape.template100, [
       (EN.Certificate.SharedKeys.v31355,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove200),
       (EN.Certificate.SharedKeys.v38915,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove783)]⟩,
     ⟨(blockIndex 61), (blockIndex 132), ByShape.mark61, ByShape.mark132, ByShape.template100, [
       (EN.Certificate.SharedKeys.v31357,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove199),
       (EN.Certificate.SharedKeys.v38916,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove783)]⟩,
     ⟨(blockIndex 61), (blockIndex 133), ByShape.mark61, ByShape.mark133, ByShape.template101, [
       (EN.Certificate.SharedKeys.v28599,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove209),
       (EN.Certificate.SharedKeys.v38395,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove794)]⟩,
     ⟨(blockIndex 61), (blockIndex 134), ByShape.mark61, ByShape.mark134, ByShape.template101, [
       (EN.Certificate.SharedKeys.v28606,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove209),
       (EN.Certificate.SharedKeys.v38399,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove794)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives11136
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives11168


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 61), (blockIndex 135), ByShape.mark61, ByShape.mark135, ByShape.template101, [
      (EN.Certificate.SharedKeys.v28607,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove209),
      (EN.Certificate.SharedKeys.v38400,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove794)]⟩,
     ⟨(blockIndex 61), (blockIndex 136), ByShape.mark61, ByShape.mark136, ByShape.template101, [
       (EN.Certificate.SharedKeys.v28589,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove209),
       (EN.Certificate.SharedKeys.v38396,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove794)]⟩,
     ⟨(blockIndex 61), (blockIndex 137), ByShape.mark61, ByShape.mark137, ByShape.template101, [
       (EN.Certificate.SharedKeys.v28601,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove209),
       (EN.Certificate.SharedKeys.v38398,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove794)]⟩,
     ⟨(blockIndex 61), (blockIndex 138), ByShape.mark61, ByShape.mark138, ByShape.template101, [
       (EN.Certificate.SharedKeys.v28600,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove209),
       (EN.Certificate.SharedKeys.v38396,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove795)]⟩,
     ⟨(blockIndex 61), (blockIndex 139), ByShape.mark61, ByShape.mark139, ByShape.template101, [
       (EN.Certificate.SharedKeys.v28603,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove209),
       (EN.Certificate.SharedKeys.v38402,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove794)]⟩,
     ⟨(blockIndex 61), (blockIndex 140), ByShape.mark61, ByShape.mark140, ByShape.template101, [
       (EN.Certificate.SharedKeys.v28604,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove209),
       (EN.Certificate.SharedKeys.v38401,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove794)]⟩,
     ⟨(blockIndex 61), (blockIndex 141), ByShape.mark61, ByShape.mark141, ByShape.template101, [
       (EN.Certificate.SharedKeys.v28608,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove209),
       (EN.Certificate.SharedKeys.v38402,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove795)]⟩,
     ⟨(blockIndex 61), (blockIndex 142), ByShape.mark61, ByShape.mark142, ByShape.template102, [
       (EN.Certificate.SharedKeys.v31473,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove211),
       (EN.Certificate.SharedKeys.v39032,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove798)]⟩,
     ⟨(blockIndex 61), (blockIndex 143), ByShape.mark61, ByShape.mark143, ByShape.template102, [
       (EN.Certificate.SharedKeys.v31479,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove211),
       (EN.Certificate.SharedKeys.v39038,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove798)]⟩,
     ⟨(blockIndex 61), (blockIndex 144), ByShape.mark61, ByShape.mark144, ByShape.template102, [
       (EN.Certificate.SharedKeys.v31480,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove211),
       (EN.Certificate.SharedKeys.v39039,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove798)]⟩,
     ⟨(blockIndex 61), (blockIndex 145), ByShape.mark61, ByShape.mark145, ByShape.template102, [
       (EN.Certificate.SharedKeys.v31478,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove211),
       (EN.Certificate.SharedKeys.v39037,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove798)]⟩,
     ⟨(blockIndex 61), (blockIndex 146), ByShape.mark61, ByShape.mark146, ByShape.template102, [
       (EN.Certificate.SharedKeys.v31474,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove211),
       (EN.Certificate.SharedKeys.v39034,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove798)]⟩,
     ⟨(blockIndex 61), (blockIndex 147), ByShape.mark61, ByShape.mark147, ByShape.template102, [
       (EN.Certificate.SharedKeys.v31477,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove211),
       (EN.Certificate.SharedKeys.v39036,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove798)]⟩,
     ⟨(blockIndex 61), (blockIndex 148), ByShape.mark61, ByShape.mark148, ByShape.template102, [
       (EN.Certificate.SharedKeys.v31475,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove211),
       (EN.Certificate.SharedKeys.v39033,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove798)]⟩,
     ⟨(blockIndex 61), (blockIndex 149), ByShape.mark61, ByShape.mark149, ByShape.template102, [
       (EN.Certificate.SharedKeys.v31482,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove211),
       (EN.Certificate.SharedKeys.v39043,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove798)]⟩,
     ⟨(blockIndex 61), (blockIndex 150), ByShape.mark61, ByShape.mark150, ByShape.template102, [
       (EN.Certificate.SharedKeys.v31481,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove211),
       (EN.Certificate.SharedKeys.v39040,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove798)]⟩,
     ⟨(blockIndex 61), (blockIndex 151), ByShape.mark61, ByShape.mark151, ByShape.template102, [
       (EN.Certificate.SharedKeys.v31484,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove211),
       (EN.Certificate.SharedKeys.v39041,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove798)]⟩,
     ⟨(blockIndex 61), (blockIndex 152), ByShape.mark61, ByShape.mark152, ByShape.template103, [
       (EN.Certificate.SharedKeys.v09613,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove11)]⟩,
     ⟨(blockIndex 61), (blockIndex 153), ByShape.mark61, ByShape.mark153, ByShape.template104, [
       (EN.Certificate.SharedKeys.v25777,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove264),
       (EN.Certificate.SharedKeys.v37043,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove860)]⟩,
     ⟨(blockIndex 61), (blockIndex 154), ByShape.mark61, ByShape.mark154, ByShape.template103, [
       (EN.Certificate.SharedKeys.v09639,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove11)]⟩,
     ⟨(blockIndex 61), (blockIndex 155), ByShape.mark61, ByShape.mark155, ByShape.template104, [
       (EN.Certificate.SharedKeys.v25779,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove264),
       (EN.Certificate.SharedKeys.v37044,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove860)]⟩,
     ⟨(blockIndex 61), (blockIndex 156), ByShape.mark61, ByShape.mark156, ByShape.template103, [
       (EN.Certificate.SharedKeys.v09646,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove11)]⟩,
     ⟨(blockIndex 61), (blockIndex 157), ByShape.mark61, ByShape.mark157, ByShape.template104, [
       (EN.Certificate.SharedKeys.v25752,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove264),
       (EN.Certificate.SharedKeys.v37038,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove860)]⟩,
     ⟨(blockIndex 61), (blockIndex 158), ByShape.mark61, ByShape.mark158, ByShape.template103, [
       (EN.Certificate.SharedKeys.v09620,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove11)]⟩,
     ⟨(blockIndex 61), (blockIndex 159), ByShape.mark61, ByShape.mark159, ByShape.template104, [
       (EN.Certificate.SharedKeys.v25765,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove264),
       (EN.Certificate.SharedKeys.v37045,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove860)]⟩,
     ⟨(blockIndex 61), (blockIndex 160), ByShape.mark61, ByShape.mark160, ByShape.template103, [
       (EN.Certificate.SharedKeys.v09632,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove11)]⟩,
     ⟨(blockIndex 61), (blockIndex 161), ByShape.mark61, ByShape.mark161, ByShape.template104, [
       (EN.Certificate.SharedKeys.v25744,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove264),
       (EN.Certificate.SharedKeys.v37049,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove860)]⟩,
     ⟨(blockIndex 61), (blockIndex 162), ByShape.mark61, ByShape.mark162, ByShape.template103, [
       (EN.Certificate.SharedKeys.v09653,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove11)]⟩,
     ⟨(blockIndex 61), (blockIndex 163), ByShape.mark61, ByShape.mark163, ByShape.template104, [
       (EN.Certificate.SharedKeys.v25770,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove264),
       (EN.Certificate.SharedKeys.v37046,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove860)]⟩,
     ⟨(blockIndex 61), (blockIndex 164), ByShape.mark61, ByShape.mark164, ByShape.template104, [
       (EN.Certificate.SharedKeys.v25759,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove264),
       (EN.Certificate.SharedKeys.v37050,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove860)]⟩,
     ⟨(blockIndex 61), (blockIndex 165), ByShape.mark61, ByShape.mark165, ByShape.template105, [
       (EN.Certificate.SharedKeys.v28322,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove266),
       (EN.Certificate.SharedKeys.v37250,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove866)]⟩,
     ⟨(blockIndex 61), (blockIndex 166), ByShape.mark61, ByShape.mark166, ByShape.template105, [
       (EN.Certificate.SharedKeys.v28324,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove266),
       (EN.Certificate.SharedKeys.v37253,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove866)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives11168
end
end
end
