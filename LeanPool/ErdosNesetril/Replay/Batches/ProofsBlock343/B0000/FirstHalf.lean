/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Replay.FlagShapes.ShapePage338345
public import LeanPool.ErdosNesetril.Replay.FlagShapes.Block343
meta import LeanPool.ErdosNesetril.Replay.KernelRfl
public import LeanPool.ErdosNesetril.Certificate.ReplayRepresentativeBuilders
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions.Block343.Actions
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions.Block343.Targets
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingMaskMoves
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock343MaskMovesPart.B0000
public import LeanPool.ErdosNesetril.Replay.Keys.P006
public import LeanPool.ErdosNesetril.Replay.Keys.P011
public import LeanPool.ErdosNesetril.Replay.Keys.P015
public import LeanPool.ErdosNesetril.Replay.Keys.P018
public import LeanPool.ErdosNesetril.Replay.Keys.P019
public import LeanPool.ErdosNesetril.Replay.Keys.P023
public import LeanPool.ErdosNesetril.Replay.Keys.P025
public import LeanPool.ErdosNesetril.Replay.Keys.P026
public import LeanPool.ErdosNesetril.Replay.Keys.P029
public import LeanPool.ErdosNesetril.Replay.Keys.P030
public import LeanPool.ErdosNesetril.Replay.Keys.P041
public import LeanPool.ErdosNesetril.Replay.Keys.P042
public import LeanPool.ErdosNesetril.Replay.Keys.P032
public import LeanPool.ErdosNesetril.Replay.Keys.P033
public import LeanPool.ErdosNesetril.Replay.Keys.P046
public import LeanPool.ErdosNesetril.Replay.Keys.P038
public import LeanPool.ErdosNesetril.Replay.Keys.P039
public import LeanPool.ErdosNesetril.Replay.Keys.P047
public import LeanPool.ErdosNesetril.Replay.Keys.P048
public import LeanPool.ErdosNesetril.Replay.Keys.P043
public import LeanPool.ErdosNesetril.Replay.Keys.P044
public import LeanPool.ErdosNesetril.Replay.Keys.P049
public import LeanPool.ErdosNesetril.Replay.Keys.P045
public import LeanPool.ErdosNesetril.Replay.Keys.P050
public import LeanPool.ErdosNesetril.Replay.Keys.P031
public import LeanPool.ErdosNesetril.Replay.Keys.P034
public import LeanPool.ErdosNesetril.Replay.Keys.P035
public import LeanPool.ErdosNesetril.Replay.Keys.P040
public import LeanPool.ErdosNesetril.Replay.Keys.P055
public import LeanPool.ErdosNesetril.Replay.Keys.P056
public import LeanPool.ErdosNesetril.Replay.Keys.P057
public import LeanPool.ErdosNesetril.Replay.Keys.P058
public import LeanPool.ErdosNesetril.Replay.Keys.P059
public import LeanPool.ErdosNesetril.Replay.Keys.P036
public import LeanPool.ErdosNesetril.Replay.Keys.P052
public import LeanPool.ErdosNesetril.Replay.Keys.P061
public import LeanPool.ErdosNesetril.Replay.Keys.P062
public import LeanPool.ErdosNesetril.Replay.Keys.P063
public import LeanPool.ErdosNesetril.Replay.Keys.P054
public import LeanPool.ErdosNesetril.Replay.Keys.P064
public import LeanPool.ErdosNesetril.Replay.Keys.P066
public import LeanPool.ErdosNesetril.Replay.Keys.P060
public import LeanPool.ErdosNesetril.Replay.Keys.P067

/-! Check a batch of rooted flag data and its contribution to the gluing sum. -/

@[expose] public section

/- ENReplay.Batches.ProofsBlock343.B0000 -/
section
section
section
namespace EN.Certificate.ReplayFlagActions.Block343.Representatives0000


open EN.Certificate.ReplayGluingRows.Block343

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 0), (blockIndex 0), ByShape.mark0, ByShape.mark0, ByShape.template0, [
      (EN.Certificate.SharedKeys.v02513,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 1), ByShape.mark0, ByShape.mark1, ByShape.template0, [
       (EN.Certificate.SharedKeys.v02526,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 2), ByShape.mark0, ByShape.mark2, ByShape.template0, [
       (EN.Certificate.SharedKeys.v02539,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 5), ByShape.mark0, ByShape.mark5, ByShape.template1, [
       (EN.Certificate.SharedKeys.v02516,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove6)]⟩,
     ⟨(blockIndex 0), (blockIndex 6), ByShape.mark0, ByShape.mark6, ByShape.template2, [
       (EN.Certificate.SharedKeys.v05409,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove10)]⟩,
     ⟨(blockIndex 0), (blockIndex 7), ByShape.mark0, ByShape.mark7, ByShape.template1, [
       (EN.Certificate.SharedKeys.v02535,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 8), ByShape.mark0, ByShape.mark8, ByShape.template2, [
       (EN.Certificate.SharedKeys.v05416,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove10)]⟩,
     ⟨(blockIndex 0), (blockIndex 9), ByShape.mark0, ByShape.mark9, ByShape.template2, [
       (EN.Certificate.SharedKeys.v05421,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove10)]⟩,
     ⟨(blockIndex 0), (blockIndex 10), ByShape.mark0, ByShape.mark10, ByShape.template1, [
       (EN.Certificate.SharedKeys.v02546,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 0), (blockIndex 11), ByShape.mark0, ByShape.mark11, ByShape.template2, [
       (EN.Certificate.SharedKeys.v05428,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove10)]⟩,
     ⟨(blockIndex 0), (blockIndex 12), ByShape.mark0, ByShape.mark12, ByShape.template1, [
       (EN.Certificate.SharedKeys.v02542,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove6)]⟩,
     ⟨(blockIndex 0), (blockIndex 13), ByShape.mark0, ByShape.mark13, ByShape.template2, [
       (EN.Certificate.SharedKeys.v05435,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove10)]⟩,
     ⟨(blockIndex 0), (blockIndex 14), ByShape.mark0, ByShape.mark14, ByShape.template1, [
       (EN.Certificate.SharedKeys.v02527,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 0), (blockIndex 15), ByShape.mark0, ByShape.mark15, ByShape.template2, [
       (EN.Certificate.SharedKeys.v05442,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove10)]⟩,
     ⟨(blockIndex 0), (blockIndex 16), ByShape.mark0, ByShape.mark16, ByShape.template3, [
       (EN.Certificate.SharedKeys.v02521,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 17), ByShape.mark0, ByShape.mark17, ByShape.template4, [
       (EN.Certificate.SharedKeys.v05466,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove12)]⟩,
     ⟨(blockIndex 0), (blockIndex 18), ByShape.mark0, ByShape.mark18, ByShape.template3, [
       (EN.Certificate.SharedKeys.v02530,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 0), (blockIndex 19), ByShape.mark0, ByShape.mark19, ByShape.template4, [
       (EN.Certificate.SharedKeys.v05471,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove12)]⟩,
     ⟨(blockIndex 0), (blockIndex 20), ByShape.mark0, ByShape.mark20, ByShape.template3, [
       (EN.Certificate.SharedKeys.v02546,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 21), ByShape.mark0, ByShape.mark21, ByShape.template4, [
       (EN.Certificate.SharedKeys.v05428,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove12)]⟩,
     ⟨(blockIndex 0), (blockIndex 24), ByShape.mark0, ByShape.mark24, ByShape.template4, [
       (EN.Certificate.SharedKeys.v05454,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove12)]⟩,
     ⟨(blockIndex 0), (blockIndex 27), ByShape.mark0, ByShape.mark27, ByShape.template5, [
       (EN.Certificate.SharedKeys.v07564,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 0), (blockIndex 28), ByShape.mark0, ByShape.mark28, ByShape.template5, [
       (EN.Certificate.SharedKeys.v07570,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 0), (blockIndex 29), ByShape.mark0, ByShape.mark29, ByShape.template5, [
       (EN.Certificate.SharedKeys.v07570,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove15)]⟩,
     ⟨(blockIndex 0), (blockIndex 30), ByShape.mark0, ByShape.mark30, ByShape.template5, [
       (EN.Certificate.SharedKeys.v07577,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 0), (blockIndex 31), ByShape.mark0, ByShape.mark31, ByShape.template5, [
       (EN.Certificate.SharedKeys.v07581,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 0), (blockIndex 32), ByShape.mark0, ByShape.mark32, ByShape.template5, [
       (EN.Certificate.SharedKeys.v07581,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove15)]⟩,
     ⟨(blockIndex 0), (blockIndex 33), ByShape.mark0, ByShape.mark33, ByShape.template5, [
       (EN.Certificate.SharedKeys.v07588,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 0), (blockIndex 34), ByShape.mark0, ByShape.mark34, ByShape.template6, [
       (EN.Certificate.SharedKeys.v02514,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove6)]⟩,
     ⟨(blockIndex 0), (blockIndex 35), ByShape.mark0, ByShape.mark35, ByShape.template7, [
       (EN.Certificate.SharedKeys.v05478,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 0), (blockIndex 36), ByShape.mark0, ByShape.mark36, ByShape.template6, [
       (EN.Certificate.SharedKeys.v02530,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 37), ByShape.mark0, ByShape.mark37, ByShape.template7, [
       (EN.Certificate.SharedKeys.v05471,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove18)]⟩] (by
       checked_rfl)

/-- The checked representative for flag-pair orbit 0. -/
noncomputable def representative0 : VerifiedFlagAction.Representative block root flagsPresent :=
  representativesPart[0]' (by decide +kernel)

end EN.Certificate.ReplayFlagActions.Block343.Representatives0000
end

section
namespace EN.Certificate.ReplayFlagActions.Block343.Representatives0032


open EN.Certificate.ReplayGluingRows.Block343

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 0), (blockIndex 38), ByShape.mark0, ByShape.mark38, ByShape.template6, [
      (EN.Certificate.SharedKeys.v02542,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 0), (blockIndex 39), ByShape.mark0, ByShape.mark39, ByShape.template7, [
       (EN.Certificate.SharedKeys.v05435,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 0), (blockIndex 40), ByShape.mark0, ByShape.mark40, ByShape.template6, [
       (EN.Certificate.SharedKeys.v02540,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 0), (blockIndex 41), ByShape.mark0, ByShape.mark41, ByShape.template7, [
       (EN.Certificate.SharedKeys.v05485,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 0), (blockIndex 42), ByShape.mark0, ByShape.mark42, ByShape.template6, [
       (EN.Certificate.SharedKeys.v02527,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove6)]⟩,
     ⟨(blockIndex 0), (blockIndex 43), ByShape.mark0, ByShape.mark43, ByShape.template7, [
       (EN.Certificate.SharedKeys.v05442,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 0), (blockIndex 44), ByShape.mark0, ByShape.mark44, ByShape.template7, [
       (EN.Certificate.SharedKeys.v05459,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 0), (blockIndex 45), ByShape.mark0, ByShape.mark45, ByShape.template8, [
       (EN.Certificate.SharedKeys.v07594,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 0), (blockIndex 46), ByShape.mark0, ByShape.mark46, ByShape.template8, [
       (EN.Certificate.SharedKeys.v07570,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 0), (blockIndex 47), ByShape.mark0, ByShape.mark47, ByShape.template8, [
       (EN.Certificate.SharedKeys.v07601,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 0), (blockIndex 48), ByShape.mark0, ByShape.mark48, ByShape.template8, [
       (EN.Certificate.SharedKeys.v07581,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 0), (blockIndex 49), ByShape.mark0, ByShape.mark49, ByShape.template8, [
       (EN.Certificate.SharedKeys.v07616,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 0), (blockIndex 50), ByShape.mark0, ByShape.mark50, ByShape.template8, [
       (EN.Certificate.SharedKeys.v07607,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 0), (blockIndex 51), ByShape.mark0, ByShape.mark51, ByShape.template8, [
       (EN.Certificate.SharedKeys.v07612,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 0), (blockIndex 52), ByShape.mark0, ByShape.mark52, ByShape.template9, [
       (EN.Certificate.SharedKeys.v09600,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 0), (blockIndex 53), ByShape.mark0, ByShape.mark53, ByShape.template9, [
       (EN.Certificate.SharedKeys.v09607,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 0), (blockIndex 54), ByShape.mark0, ByShape.mark54, ByShape.template9, [
       (EN.Certificate.SharedKeys.v09527,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 0), (blockIndex 55), ByShape.mark0, ByShape.mark55, ByShape.template9, [
       (EN.Certificate.SharedKeys.v09560,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 0), (blockIndex 56), ByShape.mark0, ByShape.mark56, ByShape.template9, [
       (EN.Certificate.SharedKeys.v09586,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 0), (blockIndex 57), ByShape.mark0, ByShape.mark57, ByShape.template9, [
       (EN.Certificate.SharedKeys.v09567,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove25)]⟩,
     ⟨(blockIndex 0), (blockIndex 58), ByShape.mark0, ByShape.mark58, ByShape.template9, [
       (EN.Certificate.SharedKeys.v09593,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove25)]⟩,
     ⟨(blockIndex 0), (blockIndex 59), ByShape.mark0, ByShape.mark59, ByShape.template10, [
       (EN.Certificate.SharedKeys.v10307,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 0), (blockIndex 60), ByShape.mark0, ByShape.mark60, ByShape.template10, [
       (EN.Certificate.SharedKeys.v10314,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 0), (blockIndex 61), ByShape.mark0, ByShape.mark61, ByShape.template10, [
       (EN.Certificate.SharedKeys.v10281,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 0), (blockIndex 62), ByShape.mark0, ByShape.mark62, ByShape.template10, [
       (EN.Certificate.SharedKeys.v10319,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 0), (blockIndex 63), ByShape.mark0, ByShape.mark63, ByShape.template10, [
       (EN.Certificate.SharedKeys.v10333,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 0), (blockIndex 64), ByShape.mark0, ByShape.mark64, ByShape.template10, [
       (EN.Certificate.SharedKeys.v10326,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 0), (blockIndex 65), ByShape.mark0, ByShape.mark65, ByShape.template10, [
       (EN.Certificate.SharedKeys.v10347,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 0), (blockIndex 66), ByShape.mark0, ByShape.mark66, ByShape.template10, [
       (EN.Certificate.SharedKeys.v10340,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 0), (blockIndex 78), ByShape.mark0, ByShape.mark78, ByShape.template11, [
       (EN.Certificate.SharedKeys.v09508,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 0), (blockIndex 79), ByShape.mark0, ByShape.mark79, ByShape.template11, [
       (EN.Certificate.SharedKeys.v09513,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 0), (blockIndex 80), ByShape.mark0, ByShape.mark80, ByShape.template11, [
       (EN.Certificate.SharedKeys.v09520,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove30)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block343.Representatives0032
end

section
namespace EN.Certificate.ReplayFlagActions.Block343.Representatives0064


open EN.Certificate.ReplayGluingRows.Block343

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 0), (blockIndex 81), ByShape.mark0, ByShape.mark81, ByShape.template11, [
      (EN.Certificate.SharedKeys.v09527,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 0), (blockIndex 92), ByShape.mark0, ByShape.mark92, ByShape.template12, [
       (EN.Certificate.SharedKeys.v10354,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 0), (blockIndex 93), ByShape.mark0, ByShape.mark93, ByShape.template12, [
       (EN.Certificate.SharedKeys.v10366,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 0), (blockIndex 94), ByShape.mark0, ByShape.mark94, ByShape.template12, [
       (EN.Certificate.SharedKeys.v10359,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 0), (blockIndex 95), ByShape.mark0, ByShape.mark95, ByShape.template12, [
       (EN.Certificate.SharedKeys.v10319,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 0), (blockIndex 97), ByShape.mark0, ByShape.mark97, ByShape.template12, [
       (EN.Certificate.SharedKeys.v10288,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 0), (blockIndex 100), ByShape.mark0, ByShape.mark100, ByShape.template13, [
       (EN.Certificate.SharedKeys.v09534,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 0), (blockIndex 101), ByShape.mark0, ByShape.mark101, ByShape.template13, [
       (EN.Certificate.SharedKeys.v09567,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 0), (blockIndex 102), ByShape.mark0, ByShape.mark102, ByShape.template13, [
       (EN.Certificate.SharedKeys.v09548,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove38)]⟩,
     ⟨(blockIndex 0), (blockIndex 103), ByShape.mark0, ByShape.mark103, ByShape.template13, [
       (EN.Certificate.SharedKeys.v09560,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 0), (blockIndex 104), ByShape.mark0, ByShape.mark104, ByShape.template13, [
       (EN.Certificate.SharedKeys.v09513,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 0), (blockIndex 105), ByShape.mark0, ByShape.mark105, ByShape.template13, [
       (EN.Certificate.SharedKeys.v09553,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 0), (blockIndex 106), ByShape.mark0, ByShape.mark106, ByShape.template13, [
       (EN.Certificate.SharedKeys.v09541,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 0), (blockIndex 107), ByShape.mark0, ByShape.mark107, ByShape.template14, [
       (EN.Certificate.SharedKeys.v12746,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 0), (blockIndex 108), ByShape.mark0, ByShape.mark108, ByShape.template14, [
       (EN.Certificate.SharedKeys.v12759,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 0), (blockIndex 109), ByShape.mark0, ByShape.mark109, ByShape.template14, [
       (EN.Certificate.SharedKeys.v12753,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 0), (blockIndex 110), ByShape.mark0, ByShape.mark110, ByShape.template14, [
       (EN.Certificate.SharedKeys.v12766,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 0), (blockIndex 111), ByShape.mark0, ByShape.mark111, ByShape.template14, [
       (EN.Certificate.SharedKeys.v12773,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 0), (blockIndex 112), ByShape.mark0, ByShape.mark112, ByShape.template14, [
       (EN.Certificate.SharedKeys.v12780,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 0), (blockIndex 113), ByShape.mark0, ByShape.mark113, ByShape.template14, [
       (EN.Certificate.SharedKeys.v12785,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 0), (blockIndex 114), ByShape.mark0, ByShape.mark114, ByShape.template14, [
       (EN.Certificate.SharedKeys.v12789,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 0), (blockIndex 115), ByShape.mark0, ByShape.mark115, ByShape.template15, [
       (EN.Certificate.SharedKeys.v12796,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 0), (blockIndex 116), ByShape.mark0, ByShape.mark116, ByShape.template15, [
       (EN.Certificate.SharedKeys.v12806,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 0), (blockIndex 117), ByShape.mark0, ByShape.mark117, ByShape.template15, [
       (EN.Certificate.SharedKeys.v12766,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 0), (blockIndex 118), ByShape.mark0, ByShape.mark118, ByShape.template15, [
       (EN.Certificate.SharedKeys.v12802,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 0), (blockIndex 119), ByShape.mark0, ByShape.mark119, ByShape.template15, [
       (EN.Certificate.SharedKeys.v12766,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove45)]⟩,
     ⟨(blockIndex 0), (blockIndex 120), ByShape.mark0, ByShape.mark120, ByShape.template15, [
       (EN.Certificate.SharedKeys.v12759,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 0), (blockIndex 121), ByShape.mark0, ByShape.mark121, ByShape.template15, [
       (EN.Certificate.SharedKeys.v12812,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 0), (blockIndex 122), ByShape.mark0, ByShape.mark122, ByShape.template15, [
       (EN.Certificate.SharedKeys.v12759,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 0), (blockIndex 123), ByShape.mark0, ByShape.mark123, ByShape.template16, [
       (EN.Certificate.SharedKeys.v13519,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove48)]⟩,
     ⟨(blockIndex 0), (blockIndex 124), ByShape.mark0, ByShape.mark124, ByShape.template16, [
       (EN.Certificate.SharedKeys.v13526,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove48)]⟩,
     ⟨(blockIndex 0), (blockIndex 125), ByShape.mark0, ByShape.mark125, ByShape.template16, [
       (EN.Certificate.SharedKeys.v13465,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove48)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block343.Representatives0064
end

section
namespace EN.Certificate.ReplayFlagActions.Block343.Representatives0096


open EN.Certificate.ReplayGluingRows.Block343

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 0), (blockIndex 126), ByShape.mark0, ByShape.mark126, ByShape.template16, [
      (EN.Certificate.SharedKeys.v13533,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove48)]⟩,
     ⟨(blockIndex 0), (blockIndex 127), ByShape.mark0, ByShape.mark127, ByShape.template16, [
       (EN.Certificate.SharedKeys.v13538,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove48)]⟩,
     ⟨(blockIndex 0), (blockIndex 128), ByShape.mark0, ByShape.mark128, ByShape.template16, [
       (EN.Certificate.SharedKeys.v13484,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove49)]⟩,
     ⟨(blockIndex 0), (blockIndex 129), ByShape.mark0, ByShape.mark129, ByShape.template16, [
       (EN.Certificate.SharedKeys.v13559,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove48)]⟩,
     ⟨(blockIndex 0), (blockIndex 130), ByShape.mark0, ByShape.mark130, ByShape.template16, [
       (EN.Certificate.SharedKeys.v13545,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove48)]⟩,
     ⟨(blockIndex 0), (blockIndex 131), ByShape.mark0, ByShape.mark131, ByShape.template16, [
       (EN.Certificate.SharedKeys.v13552,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove48)]⟩,
     ⟨(blockIndex 0), (blockIndex 165), ByShape.mark0, ByShape.mark165, ByShape.template17, [
       (EN.Certificate.SharedKeys.v07623,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 0), (blockIndex 166), ByShape.mark0, ByShape.mark166, ByShape.template17, [
       (EN.Certificate.SharedKeys.v07588,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove62)]⟩,
     ⟨(blockIndex 0), (blockIndex 167), ByShape.mark0, ByShape.mark167, ByShape.template17, [
       (EN.Certificate.SharedKeys.v07616,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 0), (blockIndex 170), ByShape.mark0, ByShape.mark170, ByShape.template17, [
       (EN.Certificate.SharedKeys.v07616,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove61)]⟩,
     ⟨(blockIndex 0), (blockIndex 172), ByShape.mark0, ByShape.mark172, ByShape.template18, [
       (EN.Certificate.SharedKeys.v10399,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove64)]⟩,
     ⟨(blockIndex 0), (blockIndex 173), ByShape.mark0, ByShape.mark173, ByShape.template18, [
       (EN.Certificate.SharedKeys.v10366,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove64)]⟩,
     ⟨(blockIndex 0), (blockIndex 174), ByShape.mark0, ByShape.mark174, ByShape.template18, [
       (EN.Certificate.SharedKeys.v10380,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove64)]⟩,
     ⟨(blockIndex 0), (blockIndex 175), ByShape.mark0, ByShape.mark175, ByShape.template18, [
       (EN.Certificate.SharedKeys.v10333,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove64)]⟩,
     ⟨(blockIndex 0), (blockIndex 176), ByShape.mark0, ByShape.mark176, ByShape.template18, [
       (EN.Certificate.SharedKeys.v10406,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove64)]⟩,
     ⟨(blockIndex 0), (blockIndex 177), ByShape.mark0, ByShape.mark177, ByShape.template18, [
       (EN.Certificate.SharedKeys.v10347,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 0), (blockIndex 178), ByShape.mark0, ByShape.mark178, ByShape.template18, [
       (EN.Certificate.SharedKeys.v10300,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove64)]⟩,
     ⟨(blockIndex 0), (blockIndex 179), ByShape.mark0, ByShape.mark179, ByShape.template18, [
       (EN.Certificate.SharedKeys.v10392,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 0), (blockIndex 180), ByShape.mark0, ByShape.mark180, ByShape.template19, [
       (EN.Certificate.SharedKeys.v12818,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 0), (blockIndex 181), ByShape.mark0, ByShape.mark181, ByShape.template19, [
       (EN.Certificate.SharedKeys.v12806,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove68)]⟩,
     ⟨(blockIndex 0), (blockIndex 182), ByShape.mark0, ByShape.mark182, ByShape.template19, [
       (EN.Certificate.SharedKeys.v12773,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 0), (blockIndex 184), ByShape.mark0, ByShape.mark184, ByShape.template19, [
       (EN.Certificate.SharedKeys.v12822,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 0), (blockIndex 186), ByShape.mark0, ByShape.mark186, ByShape.template19, [
       (EN.Certificate.SharedKeys.v12773,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove67)]⟩,
     ⟨(blockIndex 0), (blockIndex 188), ByShape.mark0, ByShape.mark188, ByShape.template20, [
       (EN.Certificate.SharedKeys.v13566,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 0), (blockIndex 189), ByShape.mark0, ByShape.mark189, ByShape.template20, [
       (EN.Certificate.SharedKeys.v13526,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 0), (blockIndex 190), ByShape.mark0, ByShape.mark190, ByShape.template20, [
       (EN.Certificate.SharedKeys.v13472,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 0), (blockIndex 191), ByShape.mark0, ByShape.mark191, ByShape.template20, [
       (EN.Certificate.SharedKeys.v13538,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 0), (blockIndex 192), ByShape.mark0, ByShape.mark192, ByShape.template20, [
       (EN.Certificate.SharedKeys.v13592,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 0), (blockIndex 193), ByShape.mark0, ByShape.mark193, ByShape.template20, [
       (EN.Certificate.SharedKeys.v13578,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 0), (blockIndex 194), ByShape.mark0, ByShape.mark194, ByShape.template20, [
       (EN.Certificate.SharedKeys.v13573,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 0), (blockIndex 195), ByShape.mark0, ByShape.mark195, ByShape.template20, [
       (EN.Certificate.SharedKeys.v13491,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 0), (blockIndex 196), ByShape.mark0, ByShape.mark196, ByShape.template20, [
       (EN.Certificate.SharedKeys.v13585,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove70)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block343.Representatives0096
end

section
namespace EN.Certificate.ReplayFlagActions.Block343.Representatives0128


open EN.Certificate.ReplayGluingRows.Block343

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 0), (blockIndex 237), ByShape.mark0, ByShape.mark237, ByShape.template21, [
      (EN.Certificate.SharedKeys.v13618,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove86)]⟩,
     ⟨(blockIndex 0), (blockIndex 238), ByShape.mark0, ByShape.mark238, ByShape.template21, [
       (EN.Certificate.SharedKeys.v13559,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove87)]⟩,
     ⟨(blockIndex 0), (blockIndex 239), ByShape.mark0, ByShape.mark239, ByShape.template21, [
       (EN.Certificate.SharedKeys.v13611,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove86)]⟩,
     ⟨(blockIndex 0), (blockIndex 240), ByShape.mark0, ByShape.mark240, ByShape.template21, [
       (EN.Certificate.SharedKeys.v13592,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove86)]⟩,
     ⟨(blockIndex 0), (blockIndex 243), ByShape.mark0, ByShape.mark243, ByShape.template21, [
       (EN.Certificate.SharedKeys.v13512,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove86)]⟩,
     ⟨(blockIndex 0), (blockIndex 255), ByShape.mark0, ByShape.mark255, ByShape.template22, [
       (EN.Certificate.SharedKeys.v14634,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove90)]⟩,
     ⟨(blockIndex 0), (blockIndex 256), ByShape.mark0, ByShape.mark256, ByShape.template22, [
       (EN.Certificate.SharedKeys.v14639,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove90)]⟩,
     ⟨(blockIndex 0), (blockIndex 257), ByShape.mark0, ByShape.mark257, ByShape.template22, [
       (EN.Certificate.SharedKeys.v14615,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove90)]⟩,
     ⟨(blockIndex 0), (blockIndex 258), ByShape.mark0, ByShape.mark258, ByShape.template22, [
       (EN.Certificate.SharedKeys.v14644,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove90)]⟩,
     ⟨(blockIndex 0), (blockIndex 260), ByShape.mark0, ByShape.mark260, ByShape.template22, [
       (EN.Certificate.SharedKeys.v14622,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove91)]⟩,
     ⟨(blockIndex 0), (blockIndex 262), ByShape.mark0, ByShape.mark262, ByShape.template22, [
       (EN.Certificate.SharedKeys.v14627,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove92)]⟩,
     ⟨(blockIndex 5), (blockIndex 5), ByShape.mark5, ByShape.mark5, ByShape.template23, [
       (EN.Certificate.SharedKeys.v02518,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove6)]⟩,
     ⟨(blockIndex 5), (blockIndex 6), ByShape.mark5, ByShape.mark6, ByShape.template24, [
       (EN.Certificate.SharedKeys.v05415,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove10)]⟩,
     ⟨(blockIndex 5), (blockIndex 7), ByShape.mark5, ByShape.mark7, ByShape.template23, [
       (EN.Certificate.SharedKeys.v02538,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 5), (blockIndex 8), ByShape.mark5, ByShape.mark8, ByShape.template24, [
       (EN.Certificate.SharedKeys.v05420,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove10)]⟩,
     ⟨(blockIndex 5), (blockIndex 9), ByShape.mark5, ByShape.mark9, ByShape.template24, [
       (EN.Certificate.SharedKeys.v05427,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove10)]⟩,
     ⟨(blockIndex 5), (blockIndex 10), ByShape.mark5, ByShape.mark10, ByShape.template23, [
       (EN.Certificate.SharedKeys.v02550,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 5), (blockIndex 11), ByShape.mark5, ByShape.mark11, ByShape.template24, [
       (EN.Certificate.SharedKeys.v05434,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove10)]⟩,
     ⟨(blockIndex 5), (blockIndex 12), ByShape.mark5, ByShape.mark12, ByShape.template23, [
       (EN.Certificate.SharedKeys.v02544,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove6)]⟩,
     ⟨(blockIndex 5), (blockIndex 13), ByShape.mark5, ByShape.mark13, ByShape.template24, [
       (EN.Certificate.SharedKeys.v05441,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove10)]⟩,
     ⟨(blockIndex 5), (blockIndex 14), ByShape.mark5, ByShape.mark14, ByShape.template23, [
       (EN.Certificate.SharedKeys.v02528,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 5), (blockIndex 15), ByShape.mark5, ByShape.mark15, ByShape.template24, [
       (EN.Certificate.SharedKeys.v05448,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove10)]⟩,
     ⟨(blockIndex 5), (blockIndex 16), ByShape.mark5, ByShape.mark16, ByShape.template25, [
       (EN.Certificate.SharedKeys.v02523,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove6)]⟩,
     ⟨(blockIndex 5), (blockIndex 17), ByShape.mark5, ByShape.mark17, ByShape.template26, [
       (EN.Certificate.SharedKeys.v05469,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 5), (blockIndex 18), ByShape.mark5, ByShape.mark18, ByShape.template25, [
       (EN.Certificate.SharedKeys.v02537,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 5), (blockIndex 19), ByShape.mark5, ByShape.mark19, ByShape.template26, [
       (EN.Certificate.SharedKeys.v05476,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove12)]⟩,
     ⟨(blockIndex 5), (blockIndex 20), ByShape.mark5, ByShape.mark20, ByShape.template25, [
       (EN.Certificate.SharedKeys.v02551,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 5), (blockIndex 21), ByShape.mark5, ByShape.mark21, ByShape.template26, [
       (EN.Certificate.SharedKeys.v05433,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove12)]⟩,
     ⟨(blockIndex 5), (blockIndex 22), ByShape.mark5, ByShape.mark22, ByShape.template25, [
       (EN.Certificate.SharedKeys.v02548,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove6)]⟩,
     ⟨(blockIndex 5), (blockIndex 23), ByShape.mark5, ByShape.mark23, ByShape.template26, [
       (EN.Certificate.SharedKeys.v05432,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 5), (blockIndex 24), ByShape.mark5, ByShape.mark24, ByShape.template26, [
       (EN.Certificate.SharedKeys.v05457,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 5), (blockIndex 25), ByShape.mark5, ByShape.mark25, ByShape.template25, [
       (EN.Certificate.SharedKeys.v02531,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove8)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block343.Representatives0128
end

section
namespace EN.Certificate.ReplayFlagActions.Block343.Representatives0160


open EN.Certificate.ReplayGluingRows.Block343

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 5), (blockIndex 26), ByShape.mark5, ByShape.mark26, ByShape.template26, [
      (EN.Certificate.SharedKeys.v05475,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 5), (blockIndex 27), ByShape.mark5, ByShape.mark27, ByShape.template27, [
       (EN.Certificate.SharedKeys.v07569,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 5), (blockIndex 28), ByShape.mark5, ByShape.mark28, ByShape.template27, [
       (EN.Certificate.SharedKeys.v07576,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 5), (blockIndex 29), ByShape.mark5, ByShape.mark29, ByShape.template27, [
       (EN.Certificate.SharedKeys.v07576,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove15)]⟩,
     ⟨(blockIndex 5), (blockIndex 30), ByShape.mark5, ByShape.mark30, ByShape.template27, [
       (EN.Certificate.SharedKeys.v07580,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 5), (blockIndex 31), ByShape.mark5, ByShape.mark31, ByShape.template27, [
       (EN.Certificate.SharedKeys.v07587,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 5), (blockIndex 32), ByShape.mark5, ByShape.mark32, ByShape.template27, [
       (EN.Certificate.SharedKeys.v07587,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove15)]⟩,
     ⟨(blockIndex 5), (blockIndex 33), ByShape.mark5, ByShape.mark33, ByShape.template27, [
       (EN.Certificate.SharedKeys.v07593,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 5), (blockIndex 34), ByShape.mark5, ByShape.mark34, ByShape.template28, [
       (EN.Certificate.SharedKeys.v02517,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove6)]⟩,
     ⟨(blockIndex 5), (blockIndex 35), ByShape.mark5, ByShape.mark35, ByShape.template29, [
       (EN.Certificate.SharedKeys.v05483,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 5), (blockIndex 36), ByShape.mark5, ByShape.mark36, ByShape.template28, [
       (EN.Certificate.SharedKeys.v02537,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 5), (blockIndex 37), ByShape.mark5, ByShape.mark37, ByShape.template29, [
       (EN.Certificate.SharedKeys.v05476,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 5), (blockIndex 39), ByShape.mark5, ByShape.mark39, ByShape.template29, [
       (EN.Certificate.SharedKeys.v05440,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 5), (blockIndex 40), ByShape.mark5, ByShape.mark40, ByShape.template28, [
       (EN.Certificate.SharedKeys.v02543,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove6)]⟩,
     ⟨(blockIndex 5), (blockIndex 41), ByShape.mark5, ByShape.mark41, ByShape.template29, [
       (EN.Certificate.SharedKeys.v05488,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 5), (blockIndex 42), ByShape.mark5, ByShape.mark42, ByShape.template28, [
       (EN.Certificate.SharedKeys.v02529,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove6)]⟩,
     ⟨(blockIndex 5), (blockIndex 43), ByShape.mark5, ByShape.mark43, ByShape.template29, [
       (EN.Certificate.SharedKeys.v05446,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 5), (blockIndex 44), ByShape.mark5, ByShape.mark44, ByShape.template29, [
       (EN.Certificate.SharedKeys.v05464,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 5), (blockIndex 45), ByShape.mark5, ByShape.mark45, ByShape.template30, [
       (EN.Certificate.SharedKeys.v07600,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 5), (blockIndex 46), ByShape.mark5, ByShape.mark46, ByShape.template30, [
       (EN.Certificate.SharedKeys.v07576,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 5), (blockIndex 47), ByShape.mark5, ByShape.mark47, ByShape.template30, [
       (EN.Certificate.SharedKeys.v07606,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 5), (blockIndex 48), ByShape.mark5, ByShape.mark48, ByShape.template30, [
       (EN.Certificate.SharedKeys.v07586,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 5), (blockIndex 49), ByShape.mark5, ByShape.mark49, ByShape.template30, [
       (EN.Certificate.SharedKeys.v07622,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 5), (blockIndex 50), ByShape.mark5, ByShape.mark50, ByShape.template30, [
       (EN.Certificate.SharedKeys.v07611,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 5), (blockIndex 51), ByShape.mark5, ByShape.mark51, ByShape.template30, [
       (EN.Certificate.SharedKeys.v07615,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove23)]⟩,
     ⟨(blockIndex 5), (blockIndex 52), ByShape.mark5, ByShape.mark52, ByShape.template31, [
       (EN.Certificate.SharedKeys.v09604,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 5), (blockIndex 53), ByShape.mark5, ByShape.mark53, ByShape.template31, [
       (EN.Certificate.SharedKeys.v09610,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 5), (blockIndex 54), ByShape.mark5, ByShape.mark54, ByShape.template31, [
       (EN.Certificate.SharedKeys.v09531,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 5), (blockIndex 55), ByShape.mark5, ByShape.mark55, ByShape.template31, [
       (EN.Certificate.SharedKeys.v09564,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 5), (blockIndex 56), ByShape.mark5, ByShape.mark56, ByShape.template31, [
       (EN.Certificate.SharedKeys.v09590,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 5), (blockIndex 57), ByShape.mark5, ByShape.mark57, ByShape.template31, [
       (EN.Certificate.SharedKeys.v09571,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove25)]⟩,
     ⟨(blockIndex 5), (blockIndex 58), ByShape.mark5, ByShape.mark58, ByShape.template31, [
       (EN.Certificate.SharedKeys.v09597,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove25)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block343.Representatives0160
end

section
namespace EN.Certificate.ReplayFlagActions.Block343.Representatives0192


open EN.Certificate.ReplayGluingRows.Block343

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 5), (blockIndex 59), ByShape.mark5, ByShape.mark59, ByShape.template32, [
      (EN.Certificate.SharedKeys.v10313,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 5), (blockIndex 60), ByShape.mark5, ByShape.mark60, ByShape.template32, [
       (EN.Certificate.SharedKeys.v10318,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 5), (blockIndex 61), ByShape.mark5, ByShape.mark61, ByShape.template32, [
       (EN.Certificate.SharedKeys.v10287,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 5), (blockIndex 62), ByShape.mark5, ByShape.mark62, ByShape.template32, [
       (EN.Certificate.SharedKeys.v10325,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 5), (blockIndex 63), ByShape.mark5, ByShape.mark63, ByShape.template32, [
       (EN.Certificate.SharedKeys.v10339,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 5), (blockIndex 64), ByShape.mark5, ByShape.mark64, ByShape.template32, [
       (EN.Certificate.SharedKeys.v10332,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 5), (blockIndex 65), ByShape.mark5, ByShape.mark65, ByShape.template32, [
       (EN.Certificate.SharedKeys.v10353,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 5), (blockIndex 66), ByShape.mark5, ByShape.mark66, ByShape.template32, [
       (EN.Certificate.SharedKeys.v10346,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 5), (blockIndex 67), ByShape.mark5, ByShape.mark67, ByShape.template33, [
       (EN.Certificate.SharedKeys.v02525,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 5), (blockIndex 68), ByShape.mark5, ByShape.mark68, ByShape.template34, [
       (EN.Certificate.SharedKeys.v05412,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 5), (blockIndex 69), ByShape.mark5, ByShape.mark69, ByShape.template33, [
       (EN.Certificate.SharedKeys.v02536,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 5), (blockIndex 70), ByShape.mark5, ByShape.mark70, ByShape.template34, [
       (EN.Certificate.SharedKeys.v05445,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 5), (blockIndex 71), ByShape.mark5, ByShape.mark71, ByShape.template33, [
       (EN.Certificate.SharedKeys.v02549,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 5), (blockIndex 72), ByShape.mark5, ByShape.mark72, ByShape.template34, [
       (EN.Certificate.SharedKeys.v05438,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 5), (blockIndex 73), ByShape.mark5, ByShape.mark73, ByShape.template33, [
       (EN.Certificate.SharedKeys.v02549,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 5), (blockIndex 74), ByShape.mark5, ByShape.mark74, ByShape.template34, [
       (EN.Certificate.SharedKeys.v05431,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 5), (blockIndex 75), ByShape.mark5, ByShape.mark75, ByShape.template33, [
       (EN.Certificate.SharedKeys.v02536,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 5), (blockIndex 76), ByShape.mark5, ByShape.mark76, ByShape.template34, [
       (EN.Certificate.SharedKeys.v05418,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove29)]⟩,
     ⟨(blockIndex 5), (blockIndex 77), ByShape.mark5, ByShape.mark77, ByShape.template34, [
       (EN.Certificate.SharedKeys.v05424,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 5), (blockIndex 78), ByShape.mark5, ByShape.mark78, ByShape.template35, [
       (EN.Certificate.SharedKeys.v09512,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove31)]⟩,
     ⟨(blockIndex 5), (blockIndex 79), ByShape.mark5, ByShape.mark79, ByShape.template35, [
       (EN.Certificate.SharedKeys.v09519,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 5), (blockIndex 80), ByShape.mark5, ByShape.mark80, ByShape.template35, [
       (EN.Certificate.SharedKeys.v09526,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 5), (blockIndex 81), ByShape.mark5, ByShape.mark81, ByShape.template35, [
       (EN.Certificate.SharedKeys.v09533,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 5), (blockIndex 82), ByShape.mark5, ByShape.mark82, ByShape.template35, [
       (EN.Certificate.SharedKeys.v09532,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove31)]⟩,
     ⟨(blockIndex 5), (blockIndex 83), ByShape.mark5, ByShape.mark83, ByShape.template35, [
       (EN.Certificate.SharedKeys.v09518,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove31)]⟩,
     ⟨(blockIndex 5), (blockIndex 84), ByShape.mark5, ByShape.mark84, ByShape.template35, [
       (EN.Certificate.SharedKeys.v09525,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove31)]⟩,
     ⟨(blockIndex 5), (blockIndex 85), ByShape.mark5, ByShape.mark85, ByShape.template36, [
       (EN.Certificate.SharedKeys.v07566,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove34)]⟩,
     ⟨(blockIndex 5), (blockIndex 86), ByShape.mark5, ByShape.mark86, ByShape.template36, [
       (EN.Certificate.SharedKeys.v07590,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove34)]⟩,
     ⟨(blockIndex 5), (blockIndex 87), ByShape.mark5, ByShape.mark87, ByShape.template36, [
       (EN.Certificate.SharedKeys.v07584,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove34)]⟩,
     ⟨(blockIndex 5), (blockIndex 88), ByShape.mark5, ByShape.mark88, ByShape.template36, [
       (EN.Certificate.SharedKeys.v07579,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove34)]⟩,
     ⟨(blockIndex 5), (blockIndex 89), ByShape.mark5, ByShape.mark89, ByShape.template36, [
       (EN.Certificate.SharedKeys.v07584,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove35)]⟩,
     ⟨(blockIndex 5), (blockIndex 90), ByShape.mark5, ByShape.mark90, ByShape.template36, [
       (EN.Certificate.SharedKeys.v07573,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove34)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block343.Representatives0192
end

section
namespace EN.Certificate.ReplayFlagActions.Block343.Representatives0224


open EN.Certificate.ReplayGluingRows.Block343

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 5), (blockIndex 91), ByShape.mark5, ByShape.mark91, ByShape.template36, [
      (EN.Certificate.SharedKeys.v07573,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove35)]⟩,
     ⟨(blockIndex 5), (blockIndex 92), ByShape.mark5, ByShape.mark92, ByShape.template37, [
       (EN.Certificate.SharedKeys.v10357,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 5), (blockIndex 93), ByShape.mark5, ByShape.mark93, ByShape.template37, [
       (EN.Certificate.SharedKeys.v10371,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 5), (blockIndex 94), ByShape.mark5, ByShape.mark94, ByShape.template37, [
       (EN.Certificate.SharedKeys.v10364,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 5), (blockIndex 95), ByShape.mark5, ByShape.mark95, ByShape.template37, [
       (EN.Certificate.SharedKeys.v10324,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 5), (blockIndex 96), ByShape.mark5, ByShape.mark96, ByShape.template37, [
       (EN.Certificate.SharedKeys.v10323,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 5), (blockIndex 97), ByShape.mark5, ByShape.mark97, ByShape.template37, [
       (EN.Certificate.SharedKeys.v10291,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 5), (blockIndex 98), ByShape.mark5, ByShape.mark98, ByShape.template37, [
       (EN.Certificate.SharedKeys.v10370,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 5), (blockIndex 99), ByShape.mark5, ByShape.mark99, ByShape.template37, [
       (EN.Certificate.SharedKeys.v10363,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 5), (blockIndex 100), ByShape.mark5, ByShape.mark100, ByShape.template38, [
       (EN.Certificate.SharedKeys.v09536,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 5), (blockIndex 101), ByShape.mark5, ByShape.mark101, ByShape.template38, [
       (EN.Certificate.SharedKeys.v09569,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 5), (blockIndex 102), ByShape.mark5, ByShape.mark102, ByShape.template38, [
       (EN.Certificate.SharedKeys.v09550,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 5), (blockIndex 103), ByShape.mark5, ByShape.mark103, ByShape.template38, [
       (EN.Certificate.SharedKeys.v09562,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 5), (blockIndex 104), ByShape.mark5, ByShape.mark104, ByShape.template38, [
       (EN.Certificate.SharedKeys.v09515,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 5), (blockIndex 105), ByShape.mark5, ByShape.mark105, ByShape.template38, [
       (EN.Certificate.SharedKeys.v09555,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 5), (blockIndex 106), ByShape.mark5, ByShape.mark106, ByShape.template38, [
       (EN.Certificate.SharedKeys.v09543,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 5), (blockIndex 107), ByShape.mark5, ByShape.mark107, ByShape.template39, [
       (EN.Certificate.SharedKeys.v12752,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 5), (blockIndex 108), ByShape.mark5, ByShape.mark108, ByShape.template39, [
       (EN.Certificate.SharedKeys.v12765,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 5), (blockIndex 109), ByShape.mark5, ByShape.mark109, ByShape.template39, [
       (EN.Certificate.SharedKeys.v12758,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 5), (blockIndex 110), ByShape.mark5, ByShape.mark110, ByShape.template39, [
       (EN.Certificate.SharedKeys.v12772,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 5), (blockIndex 111), ByShape.mark5, ByShape.mark111, ByShape.template39, [
       (EN.Certificate.SharedKeys.v12779,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 5), (blockIndex 112), ByShape.mark5, ByShape.mark112, ByShape.template39, [
       (EN.Certificate.SharedKeys.v12784,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 5), (blockIndex 113), ByShape.mark5, ByShape.mark113, ByShape.template39, [
       (EN.Certificate.SharedKeys.v12788,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove43)]⟩,
     ⟨(blockIndex 5), (blockIndex 114), ByShape.mark5, ByShape.mark114, ByShape.template39, [
       (EN.Certificate.SharedKeys.v12795,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 5), (blockIndex 115), ByShape.mark5, ByShape.mark115, ByShape.template40, [
       (EN.Certificate.SharedKeys.v12797,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 5), (blockIndex 116), ByShape.mark5, ByShape.mark116, ByShape.template40, [
       (EN.Certificate.SharedKeys.v12807,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 5), (blockIndex 117), ByShape.mark5, ByShape.mark117, ByShape.template40, [
       (EN.Certificate.SharedKeys.v12771,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 5), (blockIndex 118), ByShape.mark5, ByShape.mark118, ByShape.template40, [
       (EN.Certificate.SharedKeys.v12803,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 5), (blockIndex 119), ByShape.mark5, ByShape.mark119, ByShape.template40, [
       (EN.Certificate.SharedKeys.v12771,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove45)]⟩,
     ⟨(blockIndex 5), (blockIndex 120), ByShape.mark5, ByShape.mark120, ByShape.template40, [
       (EN.Certificate.SharedKeys.v12760,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 5), (blockIndex 121), ByShape.mark5, ByShape.mark121, ByShape.template40, [
       (EN.Certificate.SharedKeys.v12813,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 5), (blockIndex 122), ByShape.mark5, ByShape.mark122, ByShape.template40, [
       (EN.Certificate.SharedKeys.v12760,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove47)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block343.Representatives0224
end
end

section
section
namespace EN.Certificate.ReplayFlagActions.Block343.Representatives0256


open EN.Certificate.ReplayGluingRows.Block343

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 5), (blockIndex 123), ByShape.mark5, ByShape.mark123, ByShape.template41, [
      (EN.Certificate.SharedKeys.v13525,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove48)]⟩,
     ⟨(blockIndex 5), (blockIndex 124), ByShape.mark5, ByShape.mark124, ByShape.template41, [
       (EN.Certificate.SharedKeys.v13532,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove48)]⟩,
     ⟨(blockIndex 5), (blockIndex 125), ByShape.mark5, ByShape.mark125, ByShape.template41, [
       (EN.Certificate.SharedKeys.v13471,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove48)]⟩,
     ⟨(blockIndex 5), (blockIndex 126), ByShape.mark5, ByShape.mark126, ByShape.template41, [
       (EN.Certificate.SharedKeys.v13537,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove49)]⟩,
     ⟨(blockIndex 5), (blockIndex 127), ByShape.mark5, ByShape.mark127, ByShape.template41, [
       (EN.Certificate.SharedKeys.v13544,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove48)]⟩,
     ⟨(blockIndex 5), (blockIndex 128), ByShape.mark5, ByShape.mark128, ByShape.template41, [
       (EN.Certificate.SharedKeys.v13489,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove49)]⟩,
     ⟨(blockIndex 5), (blockIndex 129), ByShape.mark5, ByShape.mark129, ByShape.template41, [
       (EN.Certificate.SharedKeys.v13565,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove48)]⟩,
     ⟨(blockIndex 5), (blockIndex 130), ByShape.mark5, ByShape.mark130, ByShape.template41, [
       (EN.Certificate.SharedKeys.v13551,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove48)]⟩,
     ⟨(blockIndex 5), (blockIndex 131), ByShape.mark5, ByShape.mark131, ByShape.template41, [
       (EN.Certificate.SharedKeys.v13558,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove48)]⟩,
     ⟨(blockIndex 5), (blockIndex 132), ByShape.mark5, ByShape.mark132, ByShape.template42, [
       (EN.Certificate.SharedKeys.v02520,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove6)]⟩,
     ⟨(blockIndex 5), (blockIndex 133), ByShape.mark5, ByShape.mark133, ByShape.template43, [
       (EN.Certificate.SharedKeys.v05480,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove51)]⟩,
     ⟨(blockIndex 5), (blockIndex 135), ByShape.mark5, ByShape.mark135, ByShape.template43, [
       (EN.Certificate.SharedKeys.v05445,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove50)]⟩,
     ⟨(blockIndex 5), (blockIndex 136), ByShape.mark5, ByShape.mark136, ByShape.template42, [
       (EN.Certificate.SharedKeys.v02547,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 5), (blockIndex 137), ByShape.mark5, ByShape.mark137, ByShape.template43, [
       (EN.Certificate.SharedKeys.v05487,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove51)]⟩,
     ⟨(blockIndex 5), (blockIndex 138), ByShape.mark5, ByShape.mark138, ByShape.template42, [
       (EN.Certificate.SharedKeys.v02545,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 5), (blockIndex 139), ByShape.mark5, ByShape.mark139, ByShape.template43, [
       (EN.Certificate.SharedKeys.v05437,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove51)]⟩,
     ⟨(blockIndex 5), (blockIndex 140), ByShape.mark5, ByShape.mark140, ByShape.template42, [
       (EN.Certificate.SharedKeys.v02532,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove6)]⟩,
     ⟨(blockIndex 5), (blockIndex 141), ByShape.mark5, ByShape.mark141, ByShape.template43, [
       (EN.Certificate.SharedKeys.v05473,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove51)]⟩,
     ⟨(blockIndex 5), (blockIndex 142), ByShape.mark5, ByShape.mark142, ByShape.template43, [
       (EN.Certificate.SharedKeys.v05461,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove51)]⟩,
     ⟨(blockIndex 5), (blockIndex 143), ByShape.mark5, ByShape.mark143, ByShape.template44, [
       (EN.Certificate.SharedKeys.v09540,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove52)]⟩,
     ⟨(blockIndex 5), (blockIndex 144), ByShape.mark5, ByShape.mark144, ByShape.template44, [
       (EN.Certificate.SharedKeys.v09519,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove52)]⟩,
     ⟨(blockIndex 5), (blockIndex 145), ByShape.mark5, ByShape.mark145, ByShape.template44, [
       (EN.Certificate.SharedKeys.v09547,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove52)]⟩,
     ⟨(blockIndex 5), (blockIndex 146), ByShape.mark5, ByShape.mark146, ByShape.template44, [
       (EN.Certificate.SharedKeys.v09566,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove52)]⟩,
     ⟨(blockIndex 5), (blockIndex 147), ByShape.mark5, ByShape.mark147, ByShape.template44, [
       (EN.Certificate.SharedKeys.v09552,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove53)]⟩,
     ⟨(blockIndex 5), (blockIndex 148), ByShape.mark5, ByShape.mark148, ByShape.template44, [
       (EN.Certificate.SharedKeys.v09573,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove52)]⟩,
     ⟨(blockIndex 5), (blockIndex 149), ByShape.mark5, ByShape.mark149, ByShape.template44, [
       (EN.Certificate.SharedKeys.v09559,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove52)]⟩,
     ⟨(blockIndex 5), (blockIndex 150), ByShape.mark5, ByShape.mark150, ByShape.template45, [
       (EN.Certificate.SharedKeys.v09603,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove54)]⟩,
     ⟨(blockIndex 5), (blockIndex 151), ByShape.mark5, ByShape.mark151, ByShape.template45, [
       (EN.Certificate.SharedKeys.v09569,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove55)]⟩,
     ⟨(blockIndex 5), (blockIndex 152), ByShape.mark5, ByShape.mark152, ByShape.template45, [
       (EN.Certificate.SharedKeys.v09563,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove54)]⟩,
     ⟨(blockIndex 5), (blockIndex 153), ByShape.mark5, ByShape.mark153, ByShape.template45, [
       (EN.Certificate.SharedKeys.v09530,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove54)]⟩,
     ⟨(blockIndex 5), (blockIndex 154), ByShape.mark5, ByShape.mark154, ByShape.template45, [
       (EN.Certificate.SharedKeys.v09589,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove54)]⟩,
     ⟨(blockIndex 5), (blockIndex 155), ByShape.mark5, ByShape.mark155, ByShape.template45, [
       (EN.Certificate.SharedKeys.v09609,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove55)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block343.Representatives0256
end

section
namespace EN.Certificate.ReplayFlagActions.Block343.Representatives0288


open EN.Certificate.ReplayGluingRows.Block343

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 5), (blockIndex 156), ByShape.mark5, ByShape.mark156, ByShape.template45, [
      (EN.Certificate.SharedKeys.v09595,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove55)]⟩,
     ⟨(blockIndex 5), (blockIndex 157), ByShape.mark5, ByShape.mark157, ByShape.template46, [
       (EN.Certificate.SharedKeys.v12801,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove56)]⟩,
     ⟨(blockIndex 5), (blockIndex 158), ByShape.mark5, ByShape.mark158, ByShape.template46, [
       (EN.Certificate.SharedKeys.v12765,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove56)]⟩,
     ⟨(blockIndex 5), (blockIndex 159), ByShape.mark5, ByShape.mark159, ByShape.template46, [
       (EN.Certificate.SharedKeys.v12765,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove57)]⟩,
     ⟨(blockIndex 5), (blockIndex 160), ByShape.mark5, ByShape.mark160, ByShape.template46, [
       (EN.Certificate.SharedKeys.v12805,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove58)]⟩,
     ⟨(blockIndex 5), (blockIndex 161), ByShape.mark5, ByShape.mark161, ByShape.template46, [
       (EN.Certificate.SharedKeys.v12770,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove58)]⟩,
     ⟨(blockIndex 5), (blockIndex 162), ByShape.mark5, ByShape.mark162, ByShape.template46, [
       (EN.Certificate.SharedKeys.v12770,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove59)]⟩,
     ⟨(blockIndex 5), (blockIndex 163), ByShape.mark5, ByShape.mark163, ByShape.template46, [
       (EN.Certificate.SharedKeys.v12811,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove56)]⟩,
     ⟨(blockIndex 5), (blockIndex 164), ByShape.mark5, ByShape.mark164, ByShape.template46, [
       (EN.Certificate.SharedKeys.v12817,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove56)]⟩,
     ⟨(blockIndex 5), (blockIndex 165), ByShape.mark5, ByShape.mark165, ByShape.template47, [
       (EN.Certificate.SharedKeys.v07625,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove62)]⟩,
     ⟨(blockIndex 5), (blockIndex 166), ByShape.mark5, ByShape.mark166, ByShape.template47, [
       (EN.Certificate.SharedKeys.v07590,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove62)]⟩,
     ⟨(blockIndex 5), (blockIndex 167), ByShape.mark5, ByShape.mark167, ByShape.template47, [
       (EN.Certificate.SharedKeys.v07620,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 5), (blockIndex 168), ByShape.mark5, ByShape.mark168, ByShape.template47, [
       (EN.Certificate.SharedKeys.v07619,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove62)]⟩,
     ⟨(blockIndex 5), (blockIndex 169), ByShape.mark5, ByShape.mark169, ByShape.template47, [
       (EN.Certificate.SharedKeys.v07591,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 5), (blockIndex 170), ByShape.mark5, ByShape.mark170, ByShape.template47, [
       (EN.Certificate.SharedKeys.v07620,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove61)]⟩,
     ⟨(blockIndex 5), (blockIndex 171), ByShape.mark5, ByShape.mark171, ByShape.template47, [
       (EN.Certificate.SharedKeys.v07619,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove63)]⟩,
     ⟨(blockIndex 5), (blockIndex 172), ByShape.mark5, ByShape.mark172, ByShape.template48, [
       (EN.Certificate.SharedKeys.v10404,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove64)]⟩,
     ⟨(blockIndex 5), (blockIndex 173), ByShape.mark5, ByShape.mark173, ByShape.template48, [
       (EN.Certificate.SharedKeys.v10371,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove64)]⟩,
     ⟨(blockIndex 5), (blockIndex 174), ByShape.mark5, ByShape.mark174, ByShape.template48, [
       (EN.Certificate.SharedKeys.v10385,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove64)]⟩,
     ⟨(blockIndex 5), (blockIndex 175), ByShape.mark5, ByShape.mark175, ByShape.template48, [
       (EN.Certificate.SharedKeys.v10338,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove64)]⟩,
     ⟨(blockIndex 5), (blockIndex 176), ByShape.mark5, ByShape.mark176, ByShape.template48, [
       (EN.Certificate.SharedKeys.v10409,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 5), (blockIndex 177), ByShape.mark5, ByShape.mark177, ByShape.template48, [
       (EN.Certificate.SharedKeys.v10351,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 5), (blockIndex 178), ByShape.mark5, ByShape.mark178, ByShape.template48, [
       (EN.Certificate.SharedKeys.v10305,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove64)]⟩,
     ⟨(blockIndex 5), (blockIndex 179), ByShape.mark5, ByShape.mark179, ByShape.template48, [
       (EN.Certificate.SharedKeys.v10396,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 5), (blockIndex 180), ByShape.mark5, ByShape.mark180, ByShape.template49, [
       (EN.Certificate.SharedKeys.v12819,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove68)]⟩,
     ⟨(blockIndex 5), (blockIndex 181), ByShape.mark5, ByShape.mark181, ByShape.template49, [
       (EN.Certificate.SharedKeys.v12807,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove68)]⟩,
     ⟨(blockIndex 5), (blockIndex 182), ByShape.mark5, ByShape.mark182, ByShape.template49, [
       (EN.Certificate.SharedKeys.v12778,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 5), (blockIndex 183), ByShape.mark5, ByShape.mark183, ByShape.template49, [
       (EN.Certificate.SharedKeys.v12774,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove68)]⟩,
     ⟨(blockIndex 5), (blockIndex 184), ByShape.mark5, ByShape.mark184, ByShape.template49, [
       (EN.Certificate.SharedKeys.v12823,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove68)]⟩,
     ⟨(blockIndex 5), (blockIndex 185), ByShape.mark5, ByShape.mark185, ByShape.template49, [
       (EN.Certificate.SharedKeys.v12810,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 5), (blockIndex 186), ByShape.mark5, ByShape.mark186, ByShape.template49, [
       (EN.Certificate.SharedKeys.v12778,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove67)]⟩,
     ⟨(blockIndex 5), (blockIndex 187), ByShape.mark5, ByShape.mark187, ByShape.template49, [
       (EN.Certificate.SharedKeys.v12774,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove69)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block343.Representatives0288
end

section
namespace EN.Certificate.ReplayFlagActions.Block343.Representatives0320


open EN.Certificate.ReplayGluingRows.Block343

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 5), (blockIndex 188), ByShape.mark5, ByShape.mark188, ByShape.template50, [
      (EN.Certificate.SharedKeys.v13572,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 5), (blockIndex 189), ByShape.mark5, ByShape.mark189, ByShape.template50, [
       (EN.Certificate.SharedKeys.v13532,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 5), (blockIndex 190), ByShape.mark5, ByShape.mark190, ByShape.template50, [
       (EN.Certificate.SharedKeys.v13478,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 5), (blockIndex 191), ByShape.mark5, ByShape.mark191, ByShape.template50, [
       (EN.Certificate.SharedKeys.v13543,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 5), (blockIndex 192), ByShape.mark5, ByShape.mark192, ByShape.template50, [
       (EN.Certificate.SharedKeys.v13598,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 5), (blockIndex 193), ByShape.mark5, ByShape.mark193, ByShape.template50, [
       (EN.Certificate.SharedKeys.v13584,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 5), (blockIndex 194), ByShape.mark5, ByShape.mark194, ByShape.template50, [
       (EN.Certificate.SharedKeys.v13577,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 5), (blockIndex 195), ByShape.mark5, ByShape.mark195, ByShape.template50, [
       (EN.Certificate.SharedKeys.v13496,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 5), (blockIndex 196), ByShape.mark5, ByShape.mark196, ByShape.template50, [
       (EN.Certificate.SharedKeys.v13591,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 5), (blockIndex 197), ByShape.mark5, ByShape.mark197, ByShape.template51, [
       (EN.Certificate.SharedKeys.v07596,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove72)]⟩,
     ⟨(blockIndex 5), (blockIndex 198), ByShape.mark5, ByShape.mark198, ByShape.template51, [
       (EN.Certificate.SharedKeys.v07609,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove72)]⟩,
     ⟨(blockIndex 5), (blockIndex 199), ByShape.mark5, ByShape.mark199, ByShape.template51, [
       (EN.Certificate.SharedKeys.v07618,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove72)]⟩,
     ⟨(blockIndex 5), (blockIndex 200), ByShape.mark5, ByShape.mark200, ByShape.template51, [
       (EN.Certificate.SharedKeys.v07583,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove73)]⟩,
     ⟨(blockIndex 5), (blockIndex 201), ByShape.mark5, ByShape.mark201, ByShape.template51, [
       (EN.Certificate.SharedKeys.v07572,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove72)]⟩,
     ⟨(blockIndex 5), (blockIndex 202), ByShape.mark5, ByShape.mark202, ByShape.template51, [
       (EN.Certificate.SharedKeys.v07602,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove74)]⟩,
     ⟨(blockIndex 5), (blockIndex 203), ByShape.mark5, ByShape.mark203, ByShape.template51, [
       (EN.Certificate.SharedKeys.v07613,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove75)]⟩,
     ⟨(blockIndex 5), (blockIndex 204), ByShape.mark5, ByShape.mark204, ByShape.template52, [
       (EN.Certificate.SharedKeys.v12749,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove76)]⟩,
     ⟨(blockIndex 5), (blockIndex 205), ByShape.mark5, ByShape.mark205, ByShape.template52, [
       (EN.Certificate.SharedKeys.v12783,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove76)]⟩,
     ⟨(blockIndex 5), (blockIndex 206), ByShape.mark5, ByShape.mark206, ByShape.template52, [
       (EN.Certificate.SharedKeys.v12792,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove76)]⟩,
     ⟨(blockIndex 5), (blockIndex 207), ByShape.mark5, ByShape.mark207, ByShape.template52, [
       (EN.Certificate.SharedKeys.v12776,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove76)]⟩,
     ⟨(blockIndex 5), (blockIndex 208), ByShape.mark5, ByShape.mark208, ByShape.template52, [
       (EN.Certificate.SharedKeys.v12769,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove76)]⟩,
     ⟨(blockIndex 5), (blockIndex 209), ByShape.mark5, ByShape.mark209, ByShape.template52, [
       (EN.Certificate.SharedKeys.v12762,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove76)]⟩,
     ⟨(blockIndex 5), (blockIndex 210), ByShape.mark5, ByShape.mark210, ByShape.template52, [
       (EN.Certificate.SharedKeys.v12755,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove78)]⟩,
     ⟨(blockIndex 5), (blockIndex 211), ByShape.mark5, ByShape.mark211, ByShape.template52, [
       (EN.Certificate.SharedKeys.v12787,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove79)]⟩,
     ⟨(blockIndex 5), (blockIndex 212), ByShape.mark5, ByShape.mark212, ByShape.template53, [
       (EN.Certificate.SharedKeys.v10309,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove80)]⟩,
     ⟨(blockIndex 5), (blockIndex 213), ByShape.mark5, ByShape.mark213, ByShape.template53, [
       (EN.Certificate.SharedKeys.v10349,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove80)]⟩,
     ⟨(blockIndex 5), (blockIndex 214), ByShape.mark5, ByShape.mark214, ByShape.template53, [
       (EN.Certificate.SharedKeys.v10335,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove80)]⟩,
     ⟨(blockIndex 5), (blockIndex 215), ByShape.mark5, ByShape.mark215, ByShape.template53, [
       (EN.Certificate.SharedKeys.v10321,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove80)]⟩,
     ⟨(blockIndex 5), (blockIndex 216), ByShape.mark5, ByShape.mark216, ByShape.template53, [
       (EN.Certificate.SharedKeys.v10328,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove80)]⟩,
     ⟨(blockIndex 5), (blockIndex 217), ByShape.mark5, ByShape.mark217, ByShape.template53, [
       (EN.Certificate.SharedKeys.v10315,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove81)]⟩,
     ⟨(blockIndex 5), (blockIndex 218), ByShape.mark5, ByShape.mark218, ByShape.template53, [
       (EN.Certificate.SharedKeys.v10283,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove80)]⟩,
     ⟨(blockIndex 5), (blockIndex 219), ByShape.mark5, ByShape.mark219, ByShape.template53, [
       (EN.Certificate.SharedKeys.v10342,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove80)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block343.Representatives0320
end

section
namespace EN.Certificate.ReplayFlagActions.Block343.Representatives0352


open EN.Certificate.ReplayGluingRows.Block343

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 5), (blockIndex 220), ByShape.mark5, ByShape.mark220, ByShape.template54, [
      (EN.Certificate.SharedKeys.v13521,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove83)]⟩,
     ⟨(blockIndex 5), (blockIndex 221), ByShape.mark5, ByShape.mark221, ByShape.template54, [
       (EN.Certificate.SharedKeys.v13561,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove83)]⟩,
     ⟨(blockIndex 5), (blockIndex 222), ByShape.mark5, ByShape.mark222, ByShape.template54, [
       (EN.Certificate.SharedKeys.v13554,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove83)]⟩,
     ⟨(blockIndex 5), (blockIndex 223), ByShape.mark5, ByShape.mark223, ByShape.template54, [
       (EN.Certificate.SharedKeys.v13540,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove83)]⟩,
     ⟨(blockIndex 5), (blockIndex 224), ByShape.mark5, ByShape.mark224, ByShape.template54, [
       (EN.Certificate.SharedKeys.v13535,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove83)]⟩,
     ⟨(blockIndex 5), (blockIndex 225), ByShape.mark5, ByShape.mark225, ByShape.template54, [
       (EN.Certificate.SharedKeys.v13487,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove82)]⟩,
     ⟨(blockIndex 5), (blockIndex 226), ByShape.mark5, ByShape.mark226, ByShape.template54, [
       (EN.Certificate.SharedKeys.v13528,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove83)]⟩,
     ⟨(blockIndex 5), (blockIndex 227), ByShape.mark5, ByShape.mark227, ByShape.template54, [
       (EN.Certificate.SharedKeys.v13467,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove83)]⟩,
     ⟨(blockIndex 5), (blockIndex 228), ByShape.mark5, ByShape.mark228, ByShape.template54, [
       (EN.Certificate.SharedKeys.v13547,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove83)]⟩,
     ⟨(blockIndex 5), (blockIndex 229), ByShape.mark5, ByShape.mark229, ByShape.template55, [
       (EN.Certificate.SharedKeys.v10400,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove85)]⟩,
     ⟨(blockIndex 5), (blockIndex 230), ByShape.mark5, ByShape.mark230, ByShape.template55, [
       (EN.Certificate.SharedKeys.v10349,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove84)]⟩,
     ⟨(blockIndex 5), (blockIndex 231), ByShape.mark5, ByShape.mark231, ByShape.template55, [
       (EN.Certificate.SharedKeys.v10407,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove85)]⟩,
     ⟨(blockIndex 5), (blockIndex 232), ByShape.mark5, ByShape.mark232, ByShape.template55, [
       (EN.Certificate.SharedKeys.v10334,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove85)]⟩,
     ⟨(blockIndex 5), (blockIndex 233), ByShape.mark5, ByShape.mark233, ByShape.template55, [
       (EN.Certificate.SharedKeys.v10367,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove85)]⟩,
     ⟨(blockIndex 5), (blockIndex 234), ByShape.mark5, ByShape.mark234, ByShape.template55, [
       (EN.Certificate.SharedKeys.v10394,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove84)]⟩,
     ⟨(blockIndex 5), (blockIndex 235), ByShape.mark5, ByShape.mark235, ByShape.template55, [
       (EN.Certificate.SharedKeys.v10381,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove85)]⟩,
     ⟨(blockIndex 5), (blockIndex 236), ByShape.mark5, ByShape.mark236, ByShape.template55, [
       (EN.Certificate.SharedKeys.v10301,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove85)]⟩,
     ⟨(blockIndex 5), (blockIndex 237), ByShape.mark5, ByShape.mark237, ByShape.template56, [
       (EN.Certificate.SharedKeys.v13620,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove87)]⟩,
     ⟨(blockIndex 5), (blockIndex 238), ByShape.mark5, ByShape.mark238, ByShape.template56, [
       (EN.Certificate.SharedKeys.v13561,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove87)]⟩,
     ⟨(blockIndex 5), (blockIndex 239), ByShape.mark5, ByShape.mark239, ByShape.template56, [
       (EN.Certificate.SharedKeys.v13614,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove86)]⟩,
     ⟨(blockIndex 5), (blockIndex 240), ByShape.mark5, ByShape.mark240, ByShape.template56, [
       (EN.Certificate.SharedKeys.v13595,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove86)]⟩,
     ⟨(blockIndex 5), (blockIndex 241), ByShape.mark5, ByShape.mark241, ByShape.template56, [
       (EN.Certificate.SharedKeys.v13594,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove87)]⟩,
     ⟨(blockIndex 5), (blockIndex 242), ByShape.mark5, ByShape.mark242, ByShape.template56, [
       (EN.Certificate.SharedKeys.v13562,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove86)]⟩,
     ⟨(blockIndex 5), (blockIndex 243), ByShape.mark5, ByShape.mark243, ByShape.template56, [
       (EN.Certificate.SharedKeys.v13515,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove86)]⟩,
     ⟨(blockIndex 5), (blockIndex 244), ByShape.mark5, ByShape.mark244, ByShape.template56, [
       (EN.Certificate.SharedKeys.v13613,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove87)]⟩,
     ⟨(blockIndex 5), (blockIndex 245), ByShape.mark5, ByShape.mark245, ByShape.template56, [
       (EN.Certificate.SharedKeys.v13514,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove87)]⟩,
     ⟨(blockIndex 5), (blockIndex 246), ByShape.mark5, ByShape.mark246, ByShape.template57, [
       (EN.Certificate.SharedKeys.v13567,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove88)]⟩,
     ⟨(blockIndex 5), (blockIndex 247), ByShape.mark5, ByShape.mark247, ByShape.template57, [
       (EN.Certificate.SharedKeys.v13574,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove88)]⟩,
     ⟨(blockIndex 5), (blockIndex 248), ByShape.mark5, ByShape.mark248, ByShape.template57, [
       (EN.Certificate.SharedKeys.v13593,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove88)]⟩,
     ⟨(blockIndex 5), (blockIndex 249), ByShape.mark5, ByShape.mark249, ByShape.template57, [
       (EN.Certificate.SharedKeys.v13539,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove89)]⟩,
     ⟨(blockIndex 5), (blockIndex 250), ByShape.mark5, ByShape.mark250, ByShape.template57, [
       (EN.Certificate.SharedKeys.v13579,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove88)]⟩,
     ⟨(blockIndex 5), (blockIndex 251), ByShape.mark5, ByShape.mark251, ByShape.template57, [
       (EN.Certificate.SharedKeys.v13527,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove88)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block343.Representatives0352
end

section
namespace EN.Certificate.ReplayFlagActions.Block343.Representatives0384


open EN.Certificate.ReplayGluingRows.Block343

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 5), (blockIndex 252), ByShape.mark5, ByShape.mark252, ByShape.template57, [
      (EN.Certificate.SharedKeys.v13586,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove88)]⟩,
     ⟨(blockIndex 5), (blockIndex 253), ByShape.mark5, ByShape.mark253, ByShape.template57, [
       (EN.Certificate.SharedKeys.v13473,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove88)]⟩,
     ⟨(blockIndex 5), (blockIndex 254), ByShape.mark5, ByShape.mark254, ByShape.template57, [
       (EN.Certificate.SharedKeys.v13492,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove89)]⟩,
     ⟨(blockIndex 5), (blockIndex 255), ByShape.mark5, ByShape.mark255, ByShape.template58, [
       (EN.Certificate.SharedKeys.v14636,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove95)]⟩,
     ⟨(blockIndex 5), (blockIndex 256), ByShape.mark5, ByShape.mark256, ByShape.template58, [
       (EN.Certificate.SharedKeys.v14642,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove90)]⟩,
     ⟨(blockIndex 5), (blockIndex 257), ByShape.mark5, ByShape.mark257, ByShape.template58, [
       (EN.Certificate.SharedKeys.v14620,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove90)]⟩,
     ⟨(blockIndex 5), (blockIndex 258), ByShape.mark5, ByShape.mark258, ByShape.template58, [
       (EN.Certificate.SharedKeys.v14647,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove91)]⟩,
     ⟨(blockIndex 5), (blockIndex 259), ByShape.mark5, ByShape.mark259, ByShape.template58, [
       (EN.Certificate.SharedKeys.v14646,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove95)]⟩,
     ⟨(blockIndex 5), (blockIndex 260), ByShape.mark5, ByShape.mark260, ByShape.template58, [
       (EN.Certificate.SharedKeys.v14624,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove93)]⟩,
     ⟨(blockIndex 5), (blockIndex 261), ByShape.mark5, ByShape.mark261, ByShape.template58, [
       (EN.Certificate.SharedKeys.v14640,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove96)]⟩,
     ⟨(blockIndex 5), (blockIndex 262), ByShape.mark5, ByShape.mark262, ByShape.template58, [
       (EN.Certificate.SharedKeys.v14631,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove92)]⟩,
     ⟨(blockIndex 5), (blockIndex 263), ByShape.mark5, ByShape.mark263, ByShape.template58, [
       (EN.Certificate.SharedKeys.v14617,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove95)]⟩,
     ⟨(blockIndex 5), (blockIndex 264), ByShape.mark5, ByShape.mark264, ByShape.template58, [
       (EN.Certificate.SharedKeys.v14628,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove97)]⟩,
     ⟨(blockIndex 6), (blockIndex 6), ByShape.mark6, ByShape.mark6, ByShape.template59, [
       (EN.Certificate.SharedKeys.v16333,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove98),
       (EN.Certificate.SharedKeys.v24549,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove332)]⟩,
     ⟨(blockIndex 6), (blockIndex 8), ByShape.mark6, ByShape.mark8, ByShape.template59, [
       (EN.Certificate.SharedKeys.v16334,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove98),
       (EN.Certificate.SharedKeys.v24550,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove332)]⟩,
     ⟨(blockIndex 6), (blockIndex 9), ByShape.mark6, ByShape.mark9, ByShape.template59, [
       (EN.Certificate.SharedKeys.v16335,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove99),
       (EN.Certificate.SharedKeys.v24545,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove333)]⟩,
     ⟨(blockIndex 6), (blockIndex 10), ByShape.mark6, ByShape.mark10, ByShape.template60, [
       (EN.Certificate.SharedKeys.v05434,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove10)]⟩,
     ⟨(blockIndex 6), (blockIndex 11), ByShape.mark6, ByShape.mark11, ByShape.template59, [
       (EN.Certificate.SharedKeys.v16336,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove98),
       (EN.Certificate.SharedKeys.v24551,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove332)]⟩,
     ⟨(blockIndex 6), (blockIndex 12), ByShape.mark6, ByShape.mark12, ByShape.template60, [
       (EN.Certificate.SharedKeys.v05441,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove10)]⟩,
     ⟨(blockIndex 6), (blockIndex 13), ByShape.mark6, ByShape.mark13, ByShape.template59, [
       (EN.Certificate.SharedKeys.v16337,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove98),
       (EN.Certificate.SharedKeys.v24552,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove332)]⟩,
     ⟨(blockIndex 6), (blockIndex 14), ByShape.mark6, ByShape.mark14, ByShape.template60, [
       (EN.Certificate.SharedKeys.v05448,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove10)]⟩,
     ⟨(blockIndex 6), (blockIndex 15), ByShape.mark6, ByShape.mark15, ByShape.template59, [
       (EN.Certificate.SharedKeys.v16338,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove98),
       (EN.Certificate.SharedKeys.v24553,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove332)]⟩,
     ⟨(blockIndex 6), (blockIndex 16), ByShape.mark6, ByShape.mark16, ByShape.template61, [
       (EN.Certificate.SharedKeys.v05414,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove10)]⟩,
     ⟨(blockIndex 6), (blockIndex 17), ByShape.mark6, ByShape.mark17, ByShape.template62, [
       (EN.Certificate.SharedKeys.v16896,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove100),
       (EN.Certificate.SharedKeys.v24856,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove335)]⟩,
     ⟨(blockIndex 6), (blockIndex 18), ByShape.mark6, ByShape.mark18, ByShape.template61, [
       (EN.Certificate.SharedKeys.v05419,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove11)]⟩,
     ⟨(blockIndex 6), (blockIndex 19), ByShape.mark6, ByShape.mark19, ByShape.template62, [
       (EN.Certificate.SharedKeys.v16897,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove100),
       (EN.Certificate.SharedKeys.v24858,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove335)]⟩,
     ⟨(blockIndex 6), (blockIndex 21), ByShape.mark6, ByShape.mark21, ByShape.template62, [
       (EN.Certificate.SharedKeys.v16899,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove100),
       (EN.Certificate.SharedKeys.v24860,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove335)]⟩,
     ⟨(blockIndex 6), (blockIndex 23), ByShape.mark6, ByShape.mark23, ByShape.template62, [
       (EN.Certificate.SharedKeys.v16900,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove100),
       (EN.Certificate.SharedKeys.v24861,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove335)]⟩,
     ⟨(blockIndex 6), (blockIndex 24), ByShape.mark6, ByShape.mark24, ByShape.template62, [
       (EN.Certificate.SharedKeys.v16901,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove100),
       (EN.Certificate.SharedKeys.v24859,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove335)]⟩,
     ⟨(blockIndex 6), (blockIndex 25), ByShape.mark6, ByShape.mark25, ByShape.template61, [
       (EN.Certificate.SharedKeys.v05447,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove10)]⟩,
     ⟨(blockIndex 6), (blockIndex 26), ByShape.mark6, ByShape.mark26, ByShape.template62, [
       (EN.Certificate.SharedKeys.v16902,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove100),
       (EN.Certificate.SharedKeys.v24863,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove335)]⟩,
     ⟨(blockIndex 6), (blockIndex 27), ByShape.mark6, ByShape.mark27, ByShape.template63, [
       (EN.Certificate.SharedKeys.v17111,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove102),
       (EN.Certificate.SharedKeys.v24895,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove338)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block343.Representatives0384
end

section
namespace EN.Certificate.ReplayFlagActions.Block343.Representatives0416


open EN.Certificate.ReplayGluingRows.Block343

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 6), (blockIndex 28), ByShape.mark6, ByShape.mark28, ByShape.template63, [
      (EN.Certificate.SharedKeys.v17112,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove102),
      (EN.Certificate.SharedKeys.v24897,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove338)]⟩,
     ⟨(blockIndex 6), (blockIndex 29), ByShape.mark6, ByShape.mark29, ByShape.template63, [
       (EN.Certificate.SharedKeys.v17112,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove103),
       (EN.Certificate.SharedKeys.v24887,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove338)]⟩,
     ⟨(blockIndex 6), (blockIndex 30), ByShape.mark6, ByShape.mark30, ByShape.template63, [
       (EN.Certificate.SharedKeys.v17114,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove102),
       (EN.Certificate.SharedKeys.v24899,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove338)]⟩,
     ⟨(blockIndex 6), (blockIndex 31), ByShape.mark6, ByShape.mark31, ByShape.template63, [
       (EN.Certificate.SharedKeys.v17115,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove102),
       (EN.Certificate.SharedKeys.v24900,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove338)]⟩,
     ⟨(blockIndex 6), (blockIndex 32), ByShape.mark6, ByShape.mark32, ByShape.template63, [
       (EN.Certificate.SharedKeys.v17115,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove103),
       (EN.Certificate.SharedKeys.v24898,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove338)]⟩,
     ⟨(blockIndex 6), (blockIndex 33), ByShape.mark6, ByShape.mark33, ByShape.template63, [
       (EN.Certificate.SharedKeys.v17116,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove102),
       (EN.Certificate.SharedKeys.v24902,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove338)]⟩,
     ⟨(blockIndex 6), (blockIndex 34), ByShape.mark6, ByShape.mark34, ByShape.template64, [
       (EN.Certificate.SharedKeys.v05413,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove10)]⟩,
     ⟨(blockIndex 6), (blockIndex 35), ByShape.mark6, ByShape.mark35, ByShape.template65, [
       (EN.Certificate.SharedKeys.v16903,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove110),
       (EN.Certificate.SharedKeys.v24864,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove342)]⟩,
     ⟨(blockIndex 6), (blockIndex 36), ByShape.mark6, ByShape.mark36, ByShape.template64, [
       (EN.Certificate.SharedKeys.v05419,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove10)]⟩,
     ⟨(blockIndex 6), (blockIndex 37), ByShape.mark6, ByShape.mark37, ByShape.template65, [
       (EN.Certificate.SharedKeys.v16897,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove110),
       (EN.Certificate.SharedKeys.v24858,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove343)]⟩,
     ⟨(blockIndex 6), (blockIndex 40), ByShape.mark6, ByShape.mark40, ByShape.template64, [
       (EN.Certificate.SharedKeys.v05439,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove10)]⟩,
     ⟨(blockIndex 6), (blockIndex 41), ByShape.mark6, ByShape.mark41, ByShape.template65, [
       (EN.Certificate.SharedKeys.v16907,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove110),
       (EN.Certificate.SharedKeys.v24866,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove342)]⟩,
     ⟨(blockIndex 6), (blockIndex 43), ByShape.mark6, ByShape.mark43, ByShape.template65, [
       (EN.Certificate.SharedKeys.v16905,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove110),
       (EN.Certificate.SharedKeys.v24865,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove342)]⟩,
     ⟨(blockIndex 6), (blockIndex 44), ByShape.mark6, ByShape.mark44, ByShape.template65, [
       (EN.Certificate.SharedKeys.v16906,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove110),
       (EN.Certificate.SharedKeys.v24861,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove344)]⟩,
     ⟨(blockIndex 6), (blockIndex 45), ByShape.mark6, ByShape.mark45, ByShape.template66, [
       (EN.Certificate.SharedKeys.v17117,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove111),
       (EN.Certificate.SharedKeys.v24910,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove345)]⟩,
     ⟨(blockIndex 6), (blockIndex 46), ByShape.mark6, ByShape.mark46, ByShape.template66, [
       (EN.Certificate.SharedKeys.v17112,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove111),
       (EN.Certificate.SharedKeys.v24897,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove345)]⟩,
     ⟨(blockIndex 6), (blockIndex 47), ByShape.mark6, ByShape.mark47, ByShape.template66, [
       (EN.Certificate.SharedKeys.v17118,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove111),
       (EN.Certificate.SharedKeys.v24889,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove345)]⟩,
     ⟨(blockIndex 6), (blockIndex 48), ByShape.mark6, ByShape.mark48, ByShape.template66, [
       (EN.Certificate.SharedKeys.v17120,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove111),
       (EN.Certificate.SharedKeys.v24912,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove345)]⟩,
     ⟨(blockIndex 6), (blockIndex 49), ByShape.mark6, ByShape.mark49, ByShape.template66, [
       (EN.Certificate.SharedKeys.v17123,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove111),
       (EN.Certificate.SharedKeys.v24915,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove345)]⟩,
     ⟨(blockIndex 6), (blockIndex 50), ByShape.mark6, ByShape.mark50, ByShape.template66, [
       (EN.Certificate.SharedKeys.v17121,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove111),
       (EN.Certificate.SharedKeys.v24913,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove345)]⟩,
     ⟨(blockIndex 6), (blockIndex 51), ByShape.mark6, ByShape.mark51, ByShape.template66, [
       (EN.Certificate.SharedKeys.v17122,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove111),
       (EN.Certificate.SharedKeys.v24911,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove345)]⟩,
     ⟨(blockIndex 6), (blockIndex 52), ByShape.mark6, ByShape.mark52, ByShape.template67, [
       (EN.Certificate.SharedKeys.v18612,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove120),
       (EN.Certificate.SharedKeys.v27290,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove349)]⟩,
     ⟨(blockIndex 6), (blockIndex 53), ByShape.mark6, ByShape.mark53, ByShape.template67, [
       (EN.Certificate.SharedKeys.v18613,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove120),
       (EN.Certificate.SharedKeys.v27291,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove350)]⟩,
     ⟨(blockIndex 6), (blockIndex 54), ByShape.mark6, ByShape.mark54, ByShape.template67, [
       (EN.Certificate.SharedKeys.v18615,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove120),
       (EN.Certificate.SharedKeys.v27293,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove349)]⟩,
     ⟨(blockIndex 6), (blockIndex 55), ByShape.mark6, ByShape.mark55, ByShape.template67, [
       (EN.Certificate.SharedKeys.v18617,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove120),
       (EN.Certificate.SharedKeys.v27294,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove349)]⟩,
     ⟨(blockIndex 6), (blockIndex 56), ByShape.mark6, ByShape.mark56, ByShape.template67, [
       (EN.Certificate.SharedKeys.v18616,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove120),
       (EN.Certificate.SharedKeys.v27292,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove349)]⟩,
     ⟨(blockIndex 6), (blockIndex 57), ByShape.mark6, ByShape.mark57, ByShape.template67, [
       (EN.Certificate.SharedKeys.v18619,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove120),
       (EN.Certificate.SharedKeys.v27295,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove349)]⟩,
     ⟨(blockIndex 6), (blockIndex 58), ByShape.mark6, ByShape.mark58, ByShape.template67, [
       (EN.Certificate.SharedKeys.v18618,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove120),
       (EN.Certificate.SharedKeys.v27293,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove350)]⟩,
     ⟨(blockIndex 6), (blockIndex 59), ByShape.mark6, ByShape.mark59, ByShape.template68, [
       (EN.Certificate.SharedKeys.v18715,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove122),
       (EN.Certificate.SharedKeys.v27309,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove352)]⟩,
     ⟨(blockIndex 6), (blockIndex 60), ByShape.mark6, ByShape.mark60, ByShape.template68, [
       (EN.Certificate.SharedKeys.v18716,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove122),
       (EN.Certificate.SharedKeys.v27310,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove352)]⟩,
     ⟨(blockIndex 6), (blockIndex 61), ByShape.mark6, ByShape.mark61, ByShape.template68, [
       (EN.Certificate.SharedKeys.v18710,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove122),
       (EN.Certificate.SharedKeys.v27303,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove352)]⟩,
     ⟨(blockIndex 6), (blockIndex 62), ByShape.mark6, ByShape.mark62, ByShape.template68, [
       (EN.Certificate.SharedKeys.v18718,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove122),
       (EN.Certificate.SharedKeys.v27315,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove352)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block343.Representatives0416
end

section
namespace EN.Certificate.ReplayFlagActions.Block343.Representatives0448


open EN.Certificate.ReplayGluingRows.Block343

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 6), (blockIndex 63), ByShape.mark6, ByShape.mark63, ByShape.template68, [
      (EN.Certificate.SharedKeys.v18720,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove122),
      (EN.Certificate.SharedKeys.v27316,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove352)]⟩,
     ⟨(blockIndex 6), (blockIndex 64), ByShape.mark6, ByShape.mark64, ByShape.template68, [
       (EN.Certificate.SharedKeys.v18719,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove122),
       (EN.Certificate.SharedKeys.v27312,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove352)]⟩,
     ⟨(blockIndex 6), (blockIndex 65), ByShape.mark6, ByShape.mark65, ByShape.template68, [
       (EN.Certificate.SharedKeys.v18722,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove122),
       (EN.Certificate.SharedKeys.v27317,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove352)]⟩,
     ⟨(blockIndex 6), (blockIndex 66), ByShape.mark6, ByShape.mark66, ByShape.template68, [
       (EN.Certificate.SharedKeys.v18721,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove122),
       (EN.Certificate.SharedKeys.v27313,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove352)]⟩,
     ⟨(blockIndex 6), (blockIndex 68), ByShape.mark6, ByShape.mark68, ByShape.template69, [
       (EN.Certificate.SharedKeys.v17975,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove137),
       (EN.Certificate.SharedKeys.v27444,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove365)]⟩,
     ⟨(blockIndex 6), (blockIndex 69), ByShape.mark6, ByShape.mark69, ByShape.template70, [
       (EN.Certificate.SharedKeys.v05418,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove11)]⟩,
     ⟨(blockIndex 6), (blockIndex 70), ByShape.mark6, ByShape.mark70, ByShape.template69, [
       (EN.Certificate.SharedKeys.v17976,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove137),
       (EN.Certificate.SharedKeys.v27446,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove364)]⟩,
     ⟨(blockIndex 6), (blockIndex 71), ByShape.mark6, ByShape.mark71, ByShape.template70, [
       (EN.Certificate.SharedKeys.v05431,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove10)]⟩,
     ⟨(blockIndex 6), (blockIndex 72), ByShape.mark6, ByShape.mark72, ByShape.template69, [
       (EN.Certificate.SharedKeys.v17978,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove137),
       (EN.Certificate.SharedKeys.v27447,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove364)]⟩,
     ⟨(blockIndex 6), (blockIndex 73), ByShape.mark6, ByShape.mark73, ByShape.template70, [
       (EN.Certificate.SharedKeys.v05438,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove10)]⟩,
     ⟨(blockIndex 6), (blockIndex 74), ByShape.mark6, ByShape.mark74, ByShape.template69, [
       (EN.Certificate.SharedKeys.v17978,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove138),
       (EN.Certificate.SharedKeys.v27447,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove365)]⟩,
     ⟨(blockIndex 6), (blockIndex 76), ByShape.mark6, ByShape.mark76, ByShape.template69, [
       (EN.Certificate.SharedKeys.v17976,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove138),
       (EN.Certificate.SharedKeys.v27446,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove365)]⟩,
     ⟨(blockIndex 6), (blockIndex 77), ByShape.mark6, ByShape.mark77, ByShape.template69, [
       (EN.Certificate.SharedKeys.v17977,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove138),
       (EN.Certificate.SharedKeys.v27445,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove365)]⟩,
     ⟨(blockIndex 6), (blockIndex 78), ByShape.mark6, ByShape.mark78, ByShape.template71, [
       (EN.Certificate.SharedKeys.v18216,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove139),
       (EN.Certificate.SharedKeys.v27519,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove366)]⟩,
     ⟨(blockIndex 6), (blockIndex 79), ByShape.mark6, ByShape.mark79, ByShape.template71, [
       (EN.Certificate.SharedKeys.v18217,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove139),
       (EN.Certificate.SharedKeys.v27521,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove366)]⟩,
     ⟨(blockIndex 6), (blockIndex 80), ByShape.mark6, ByShape.mark80, ByShape.template71, [
       (EN.Certificate.SharedKeys.v18218,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove139),
       (EN.Certificate.SharedKeys.v27511,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove366)]⟩,
     ⟨(blockIndex 6), (blockIndex 81), ByShape.mark6, ByShape.mark81, ByShape.template71, [
       (EN.Certificate.SharedKeys.v18222,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove139),
       (EN.Certificate.SharedKeys.v27522,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove366)]⟩,
     ⟨(blockIndex 6), (blockIndex 82), ByShape.mark6, ByShape.mark82, ByShape.template71, [
       (EN.Certificate.SharedKeys.v18223,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove139),
       (EN.Certificate.SharedKeys.v27523,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove366)]⟩,
     ⟨(blockIndex 6), (blockIndex 83), ByShape.mark6, ByShape.mark83, ByShape.template71, [
       (EN.Certificate.SharedKeys.v18220,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove139),
       (EN.Certificate.SharedKeys.v27526,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove366)]⟩,
     ⟨(blockIndex 6), (blockIndex 84), ByShape.mark6, ByShape.mark84, ByShape.template71, [
       (EN.Certificate.SharedKeys.v18221,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove139),
       (EN.Certificate.SharedKeys.v27524,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove366)]⟩,
     ⟨(blockIndex 6), (blockIndex 85), ByShape.mark6, ByShape.mark85, ByShape.template72, [
       (EN.Certificate.SharedKeys.v18962,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove142),
       (EN.Certificate.SharedKeys.v27757,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove368)]⟩,
     ⟨(blockIndex 6), (blockIndex 86), ByShape.mark6, ByShape.mark86, ByShape.template72, [
       (EN.Certificate.SharedKeys.v18963,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove142),
       (EN.Certificate.SharedKeys.v27759,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove368)]⟩,
     ⟨(blockIndex 6), (blockIndex 87), ByShape.mark6, ByShape.mark87, ByShape.template72, [
       (EN.Certificate.SharedKeys.v18965,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove142),
       (EN.Certificate.SharedKeys.v27761,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove368)]⟩,
     ⟨(blockIndex 6), (blockIndex 88), ByShape.mark6, ByShape.mark88, ByShape.template72, [
       (EN.Certificate.SharedKeys.v18966,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove142),
       (EN.Certificate.SharedKeys.v27762,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove368)]⟩,
     ⟨(blockIndex 6), (blockIndex 89), ByShape.mark6, ByShape.mark89, ByShape.template72, [
       (EN.Certificate.SharedKeys.v18965,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove143),
       (EN.Certificate.SharedKeys.v27760,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove368)]⟩,
     ⟨(blockIndex 6), (blockIndex 90), ByShape.mark6, ByShape.mark90, ByShape.template72, [
       (EN.Certificate.SharedKeys.v18967,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove142),
       (EN.Certificate.SharedKeys.v27765,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove368)]⟩,
     ⟨(blockIndex 6), (blockIndex 91), ByShape.mark6, ByShape.mark91, ByShape.template72, [
       (EN.Certificate.SharedKeys.v18967,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove143),
       (EN.Certificate.SharedKeys.v27763,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove368)]⟩,
     ⟨(blockIndex 6), (blockIndex 92), ByShape.mark6, ByShape.mark92, ByShape.template73, [
       (EN.Certificate.SharedKeys.v19098,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove144),
       (EN.Certificate.SharedKeys.v27823,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove370)]⟩,
     ⟨(blockIndex 6), (blockIndex 93), ByShape.mark6, ByShape.mark93, ByShape.template73, [
       (EN.Certificate.SharedKeys.v19100,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove144),
       (EN.Certificate.SharedKeys.v27825,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove370)]⟩,
     ⟨(blockIndex 6), (blockIndex 94), ByShape.mark6, ByShape.mark94, ByShape.template73, [
       (EN.Certificate.SharedKeys.v19099,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove144),
       (EN.Certificate.SharedKeys.v27814,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove370)]⟩,
     ⟨(blockIndex 6), (blockIndex 95), ByShape.mark6, ByShape.mark95, ByShape.template73, [
       (EN.Certificate.SharedKeys.v19103,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove144),
       (EN.Certificate.SharedKeys.v27827,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove370)]⟩,
     ⟨(blockIndex 6), (blockIndex 96), ByShape.mark6, ByShape.mark96, ByShape.template73, [
       (EN.Certificate.SharedKeys.v19104,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove144),
       (EN.Certificate.SharedKeys.v27828,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove370)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block343.Representatives0448
end

section
namespace EN.Certificate.ReplayFlagActions.Block343.Representatives0480


open EN.Certificate.ReplayGluingRows.Block343

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 6), (blockIndex 97), ByShape.mark6, ByShape.mark97, ByShape.template73, [
      (EN.Certificate.SharedKeys.v19102,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove144),
      (EN.Certificate.SharedKeys.v27826,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove370)]⟩,
     ⟨(blockIndex 6), (blockIndex 98), ByShape.mark6, ByShape.mark98, ByShape.template73, [
       (EN.Certificate.SharedKeys.v19106,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove144),
       (EN.Certificate.SharedKeys.v27831,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove370)]⟩,
     ⟨(blockIndex 6), (blockIndex 99), ByShape.mark6, ByShape.mark99, ByShape.template73, [
       (EN.Certificate.SharedKeys.v19105,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove144),
       (EN.Certificate.SharedKeys.v27829,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove370)]⟩,
     ⟨(blockIndex 6), (blockIndex 100), ByShape.mark6, ByShape.mark100, ByShape.template74, [
       (EN.Certificate.SharedKeys.v22145,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove157),
       (EN.Certificate.SharedKeys.v28433,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove381)]⟩,
     ⟨(blockIndex 6), (blockIndex 101), ByShape.mark6, ByShape.mark101, ByShape.template74, [
       (EN.Certificate.SharedKeys.v22146,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove157),
       (EN.Certificate.SharedKeys.v28434,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove381)]⟩,
     ⟨(blockIndex 6), (blockIndex 102), ByShape.mark6, ByShape.mark102, ByShape.template74, [
       (EN.Certificate.SharedKeys.v22148,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove157),
       (EN.Certificate.SharedKeys.v28439,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove381)]⟩,
     ⟨(blockIndex 6), (blockIndex 103), ByShape.mark6, ByShape.mark103, ByShape.template74, [
       (EN.Certificate.SharedKeys.v22149,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove157),
       (EN.Certificate.SharedKeys.v28440,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove381)]⟩,
     ⟨(blockIndex 6), (blockIndex 104), ByShape.mark6, ByShape.mark104, ByShape.template74, [
       (EN.Certificate.SharedKeys.v22150,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove157),
       (EN.Certificate.SharedKeys.v28441,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove381)]⟩,
     ⟨(blockIndex 6), (blockIndex 105), ByShape.mark6, ByShape.mark105, ByShape.template74, [
       (EN.Certificate.SharedKeys.v22151,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove157),
       (EN.Certificate.SharedKeys.v28436,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove381)]⟩,
     ⟨(blockIndex 6), (blockIndex 106), ByShape.mark6, ByShape.mark106, ByShape.template74, [
       (EN.Certificate.SharedKeys.v22152,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove157),
       (EN.Certificate.SharedKeys.v28437,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove381)]⟩,
     ⟨(blockIndex 6), (blockIndex 107), ByShape.mark6, ByShape.mark107, ByShape.template75, [
       (EN.Certificate.SharedKeys.v22326,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove158),
       (EN.Certificate.SharedKeys.v28488,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove382)]⟩,
     ⟨(blockIndex 6), (blockIndex 108), ByShape.mark6, ByShape.mark108, ByShape.template75, [
       (EN.Certificate.SharedKeys.v22328,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove158),
       (EN.Certificate.SharedKeys.v28489,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove382)]⟩,
     ⟨(blockIndex 6), (blockIndex 109), ByShape.mark6, ByShape.mark109, ByShape.template75, [
       (EN.Certificate.SharedKeys.v22327,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove158),
       (EN.Certificate.SharedKeys.v28479,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove382)]⟩,
     ⟨(blockIndex 6), (blockIndex 110), ByShape.mark6, ByShape.mark110, ByShape.template75, [
       (EN.Certificate.SharedKeys.v22330,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove158),
       (EN.Certificate.SharedKeys.v28494,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove382)]⟩,
     ⟨(blockIndex 6), (blockIndex 111), ByShape.mark6, ByShape.mark111, ByShape.template75, [
       (EN.Certificate.SharedKeys.v22331,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove158),
       (EN.Certificate.SharedKeys.v28495,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove382)]⟩,
     ⟨(blockIndex 6), (blockIndex 112), ByShape.mark6, ByShape.mark112, ByShape.template75, [
       (EN.Certificate.SharedKeys.v22332,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove158),
       (EN.Certificate.SharedKeys.v28496,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove382)]⟩,
     ⟨(blockIndex 6), (blockIndex 113), ByShape.mark6, ByShape.mark113, ByShape.template75, [
       (EN.Certificate.SharedKeys.v22333,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove158),
       (EN.Certificate.SharedKeys.v28491,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove382)]⟩,
     ⟨(blockIndex 6), (blockIndex 114), ByShape.mark6, ByShape.mark114, ByShape.template75, [
       (EN.Certificate.SharedKeys.v22334,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove158),
       (EN.Certificate.SharedKeys.v28492,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove382)]⟩,
     ⟨(blockIndex 6), (blockIndex 115), ByShape.mark6, ByShape.mark115, ByShape.template76, [
       (EN.Certificate.SharedKeys.v22885,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove168),
       (EN.Certificate.SharedKeys.v29082,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove386)]⟩,
     ⟨(blockIndex 6), (blockIndex 116), ByShape.mark6, ByShape.mark116, ByShape.template76, [
       (EN.Certificate.SharedKeys.v22886,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove168),
       (EN.Certificate.SharedKeys.v29083,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove386)]⟩,
     ⟨(blockIndex 6), (blockIndex 117), ByShape.mark6, ByShape.mark117, ByShape.template76, [
       (EN.Certificate.SharedKeys.v22888,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove168),
       (EN.Certificate.SharedKeys.v29089,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove386)]⟩,
     ⟨(blockIndex 6), (blockIndex 118), ByShape.mark6, ByShape.mark118, ByShape.template76, [
       (EN.Certificate.SharedKeys.v22889,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove168),
       (EN.Certificate.SharedKeys.v29090,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove386)]⟩,
     ⟨(blockIndex 6), (blockIndex 119), ByShape.mark6, ByShape.mark119, ByShape.template76, [
       (EN.Certificate.SharedKeys.v22888,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove169),
       (EN.Certificate.SharedKeys.v29085,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove386)]⟩,
     ⟨(blockIndex 6), (blockIndex 120), ByShape.mark6, ByShape.mark120, ByShape.template76, [
       (EN.Certificate.SharedKeys.v22891,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove168),
       (EN.Certificate.SharedKeys.v29091,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove386)]⟩,
     ⟨(blockIndex 6), (blockIndex 121), ByShape.mark6, ByShape.mark121, ByShape.template76, [
       (EN.Certificate.SharedKeys.v22890,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove168),
       (EN.Certificate.SharedKeys.v29086,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove386)]⟩,
     ⟨(blockIndex 6), (blockIndex 122), ByShape.mark6, ByShape.mark122, ByShape.template76, [
       (EN.Certificate.SharedKeys.v22891,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove169),
       (EN.Certificate.SharedKeys.v29087,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove386)]⟩,
     ⟨(blockIndex 6), (blockIndex 123), ByShape.mark6, ByShape.mark123, ByShape.template77, [
       (EN.Certificate.SharedKeys.v22965,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v29148,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove387)]⟩,
     ⟨(blockIndex 6), (blockIndex 124), ByShape.mark6, ByShape.mark124, ByShape.template77, [
       (EN.Certificate.SharedKeys.v22966,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v29149,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove387)]⟩,
     ⟨(blockIndex 6), (blockIndex 125), ByShape.mark6, ByShape.mark125, ByShape.template77, [
       (EN.Certificate.SharedKeys.v22956,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v29138,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove387)]⟩,
     ⟨(blockIndex 6), (blockIndex 126), ByShape.mark6, ByShape.mark126, ByShape.template77, [
       (EN.Certificate.SharedKeys.v22969,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v29155,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove387)]⟩,
     ⟨(blockIndex 6), (blockIndex 127), ByShape.mark6, ByShape.mark127, ByShape.template77, [
       (EN.Certificate.SharedKeys.v22970,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v29156,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove387)]⟩,
     ⟨(blockIndex 6), (blockIndex 128), ByShape.mark6, ByShape.mark128, ByShape.template77, [
       (EN.Certificate.SharedKeys.v22968,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v29151,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove387)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block343.Representatives0480
end
end

section
section
namespace EN.Certificate.ReplayFlagActions.Block343.Representatives0512


open EN.Certificate.ReplayGluingRows.Block343

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 6), (blockIndex 129), ByShape.mark6, ByShape.mark129, ByShape.template77, [
      (EN.Certificate.SharedKeys.v22973,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove170),
      (EN.Certificate.SharedKeys.v29157,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove387)]⟩,
     ⟨(blockIndex 6), (blockIndex 130), ByShape.mark6, ByShape.mark130, ByShape.template77, [
       (EN.Certificate.SharedKeys.v22971,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v29152,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove387)]⟩,
     ⟨(blockIndex 6), (blockIndex 131), ByShape.mark6, ByShape.mark131, ByShape.template77, [
       (EN.Certificate.SharedKeys.v22972,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v29153,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove387)]⟩,
     ⟨(blockIndex 6), (blockIndex 132), ByShape.mark6, ByShape.mark132, ByShape.template78, [
       (EN.Certificate.SharedKeys.v05411,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove10)]⟩,
     ⟨(blockIndex 6), (blockIndex 133), ByShape.mark6, ByShape.mark133, ByShape.template79, [
       (EN.Certificate.SharedKeys.v17979,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove197),
       (EN.Certificate.SharedKeys.v27456,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove420)]⟩,
     ⟨(blockIndex 6), (blockIndex 136), ByShape.mark6, ByShape.mark136, ByShape.template78, [
       (EN.Certificate.SharedKeys.v05430,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove10)]⟩,
     ⟨(blockIndex 6), (blockIndex 137), ByShape.mark6, ByShape.mark137, ByShape.template79, [
       (EN.Certificate.SharedKeys.v17983,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove197),
       (EN.Certificate.SharedKeys.v27457,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove420)]⟩,
     ⟨(blockIndex 6), (blockIndex 139), ByShape.mark6, ByShape.mark139, ByShape.template79, [
       (EN.Certificate.SharedKeys.v17981,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove197),
       (EN.Certificate.SharedKeys.v27460,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove421)]⟩,
     ⟨(blockIndex 6), (blockIndex 140), ByShape.mark6, ByShape.mark140, ByShape.template78, [
       (EN.Certificate.SharedKeys.v05444,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove10)]⟩,
     ⟨(blockIndex 6), (blockIndex 141), ByShape.mark6, ByShape.mark141, ByShape.template79, [
       (EN.Certificate.SharedKeys.v17984,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove197),
       (EN.Certificate.SharedKeys.v27458,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove420)]⟩,
     ⟨(blockIndex 6), (blockIndex 142), ByShape.mark6, ByShape.mark142, ByShape.template79, [
       (EN.Certificate.SharedKeys.v17982,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove197),
       (EN.Certificate.SharedKeys.v27455,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove421)]⟩,
     ⟨(blockIndex 6), (blockIndex 143), ByShape.mark6, ByShape.mark143, ByShape.template80, [
       (EN.Certificate.SharedKeys.v18224,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove198),
       (EN.Certificate.SharedKeys.v27534,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove422)]⟩,
     ⟨(blockIndex 6), (blockIndex 144), ByShape.mark6, ByShape.mark144, ByShape.template80, [
       (EN.Certificate.SharedKeys.v18217,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove198),
       (EN.Certificate.SharedKeys.v27521,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove422)]⟩,
     ⟨(blockIndex 6), (blockIndex 145), ByShape.mark6, ByShape.mark145, ByShape.template80, [
       (EN.Certificate.SharedKeys.v18225,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove198),
       (EN.Certificate.SharedKeys.v27513,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove422)]⟩,
     ⟨(blockIndex 6), (blockIndex 146), ByShape.mark6, ByShape.mark146, ByShape.template80, [
       (EN.Certificate.SharedKeys.v18229,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove198),
       (EN.Certificate.SharedKeys.v27535,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove422)]⟩,
     ⟨(blockIndex 6), (blockIndex 147), ByShape.mark6, ByShape.mark147, ByShape.template80, [
       (EN.Certificate.SharedKeys.v18227,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove198),
       (EN.Certificate.SharedKeys.v27539,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove422)]⟩,
     ⟨(blockIndex 6), (blockIndex 148), ByShape.mark6, ByShape.mark148, ByShape.template80, [
       (EN.Certificate.SharedKeys.v18230,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove198),
       (EN.Certificate.SharedKeys.v27536,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove422)]⟩,
     ⟨(blockIndex 6), (blockIndex 149), ByShape.mark6, ByShape.mark149, ByShape.template80, [
       (EN.Certificate.SharedKeys.v18228,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove198),
       (EN.Certificate.SharedKeys.v27537,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove422)]⟩,
     ⟨(blockIndex 6), (blockIndex 150), ByShape.mark6, ByShape.mark150, ByShape.template81, [
       (EN.Certificate.SharedKeys.v22153,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove200),
       (EN.Certificate.SharedKeys.v28442,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove425)]⟩,
     ⟨(blockIndex 6), (blockIndex 151), ByShape.mark6, ByShape.mark151, ByShape.template81, [
       (EN.Certificate.SharedKeys.v22146,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove200),
       (EN.Certificate.SharedKeys.v28434,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove425)]⟩,
     ⟨(blockIndex 6), (blockIndex 152), ByShape.mark6, ByShape.mark152, ByShape.template81, [
       (EN.Certificate.SharedKeys.v22155,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove200),
       (EN.Certificate.SharedKeys.v28447,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove425)]⟩,
     ⟨(blockIndex 6), (blockIndex 153), ByShape.mark6, ByShape.mark153, ByShape.template81, [
       (EN.Certificate.SharedKeys.v22157,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove200),
       (EN.Certificate.SharedKeys.v28449,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove425)]⟩,
     ⟨(blockIndex 6), (blockIndex 154), ByShape.mark6, ByShape.mark154, ByShape.template81, [
       (EN.Certificate.SharedKeys.v22158,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove200),
       (EN.Certificate.SharedKeys.v28444,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove425)]⟩,
     ⟨(blockIndex 6), (blockIndex 155), ByShape.mark6, ByShape.mark155, ByShape.template81, [
       (EN.Certificate.SharedKeys.v22156,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove200),
       (EN.Certificate.SharedKeys.v28448,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove425)]⟩,
     ⟨(blockIndex 6), (blockIndex 156), ByShape.mark6, ByShape.mark156, ByShape.template81, [
       (EN.Certificate.SharedKeys.v22159,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove200),
       (EN.Certificate.SharedKeys.v28445,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove425)]⟩,
     ⟨(blockIndex 6), (blockIndex 157), ByShape.mark6, ByShape.mark157, ByShape.template82, [
       (EN.Certificate.SharedKeys.v22335,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove201),
       (EN.Certificate.SharedKeys.v28497,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove426)]⟩,
     ⟨(blockIndex 6), (blockIndex 158), ByShape.mark6, ByShape.mark158, ByShape.template82, [
       (EN.Certificate.SharedKeys.v22328,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove201),
       (EN.Certificate.SharedKeys.v28489,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove426)]⟩,
     ⟨(blockIndex 6), (blockIndex 159), ByShape.mark6, ByShape.mark159, ByShape.template82, [
       (EN.Certificate.SharedKeys.v22328,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove202),
       (EN.Certificate.SharedKeys.v28480,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove426)]⟩,
     ⟨(blockIndex 6), (blockIndex 160), ByShape.mark6, ByShape.mark160, ByShape.template82, [
       (EN.Certificate.SharedKeys.v22337,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove201),
       (EN.Certificate.SharedKeys.v28502,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove426)]⟩,
     ⟨(blockIndex 6), (blockIndex 161), ByShape.mark6, ByShape.mark161, ByShape.template82, [
       (EN.Certificate.SharedKeys.v22339,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove201),
       (EN.Certificate.SharedKeys.v28504,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove426)]⟩,
     ⟨(blockIndex 6), (blockIndex 162), ByShape.mark6, ByShape.mark162, ByShape.template82, [
       (EN.Certificate.SharedKeys.v22339,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove202),
       (EN.Certificate.SharedKeys.v28499,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove426)]⟩,
     ⟨(blockIndex 6), (blockIndex 163), ByShape.mark6, ByShape.mark163, ByShape.template82, [
       (EN.Certificate.SharedKeys.v22338,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove201),
       (EN.Certificate.SharedKeys.v28503,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove426)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block343.Representatives0512
end

section
namespace EN.Certificate.ReplayFlagActions.Block343.Representatives0544


open EN.Certificate.ReplayGluingRows.Block343

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 6), (blockIndex 164), ByShape.mark6, ByShape.mark164, ByShape.template82, [
      (EN.Certificate.SharedKeys.v22340,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove201),
      (EN.Certificate.SharedKeys.v28500,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove426)]⟩,
     ⟨(blockIndex 6), (blockIndex 165), ByShape.mark6, ByShape.mark165, ByShape.template83, [
       (EN.Certificate.SharedKeys.v18968,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove216),
       (EN.Certificate.SharedKeys.v27773,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove441)]⟩,
     ⟨(blockIndex 6), (blockIndex 166), ByShape.mark6, ByShape.mark166, ByShape.template83, [
       (EN.Certificate.SharedKeys.v18963,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove216),
       (EN.Certificate.SharedKeys.v27759,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove441)]⟩,
     ⟨(blockIndex 6), (blockIndex 167), ByShape.mark6, ByShape.mark167, ByShape.template83, [
       (EN.Certificate.SharedKeys.v18970,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove216),
       (EN.Certificate.SharedKeys.v27769,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove442)]⟩,
     ⟨(blockIndex 6), (blockIndex 168), ByShape.mark6, ByShape.mark168, ByShape.template83, [
       (EN.Certificate.SharedKeys.v18972,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove216),
       (EN.Certificate.SharedKeys.v27777,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove441)]⟩,
     ⟨(blockIndex 6), (blockIndex 169), ByShape.mark6, ByShape.mark169, ByShape.template83, [
       (EN.Certificate.SharedKeys.v18971,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove216),
       (EN.Certificate.SharedKeys.v27774,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove441)]⟩,
     ⟨(blockIndex 6), (blockIndex 170), ByShape.mark6, ByShape.mark170, ByShape.template83, [
       (EN.Certificate.SharedKeys.v18970,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove217),
       (EN.Certificate.SharedKeys.v27762,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove442)]⟩,
     ⟨(blockIndex 6), (blockIndex 171), ByShape.mark6, ByShape.mark171, ByShape.template83, [
       (EN.Certificate.SharedKeys.v18972,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove217),
       (EN.Certificate.SharedKeys.v27775,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove441)]⟩,
     ⟨(blockIndex 6), (blockIndex 172), ByShape.mark6, ByShape.mark172, ByShape.template84, [
       (EN.Certificate.SharedKeys.v19115,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove218),
       (EN.Certificate.SharedKeys.v27840,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove443)]⟩,
     ⟨(blockIndex 6), (blockIndex 173), ByShape.mark6, ByShape.mark173, ByShape.template84, [
       (EN.Certificate.SharedKeys.v19100,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove218),
       (EN.Certificate.SharedKeys.v27825,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove443)]⟩,
     ⟨(blockIndex 6), (blockIndex 174), ByShape.mark6, ByShape.mark174, ByShape.template84, [
       (EN.Certificate.SharedKeys.v19108,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove218),
       (EN.Certificate.SharedKeys.v27816,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove443)]⟩,
     ⟨(blockIndex 6), (blockIndex 175), ByShape.mark6, ByShape.mark175, ByShape.template84, [
       (EN.Certificate.SharedKeys.v19118,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove218),
       (EN.Certificate.SharedKeys.v27842,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove443)]⟩,
     ⟨(blockIndex 6), (blockIndex 176), ByShape.mark6, ByShape.mark176, ByShape.template84, [
       (EN.Certificate.SharedKeys.v19121,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove218),
       (EN.Certificate.SharedKeys.v27846,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove443)]⟩,
     ⟨(blockIndex 6), (blockIndex 177), ByShape.mark6, ByShape.mark177, ByShape.template84, [
       (EN.Certificate.SharedKeys.v19119,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove218),
       (EN.Certificate.SharedKeys.v27843,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove443)]⟩,
     ⟨(blockIndex 6), (blockIndex 178), ByShape.mark6, ByShape.mark178, ByShape.template84, [
       (EN.Certificate.SharedKeys.v19117,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove218),
       (EN.Certificate.SharedKeys.v27841,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove443)]⟩,
     ⟨(blockIndex 6), (blockIndex 179), ByShape.mark6, ByShape.mark179, ByShape.template84, [
       (EN.Certificate.SharedKeys.v19120,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove218),
       (EN.Certificate.SharedKeys.v27844,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove443)]⟩,
     ⟨(blockIndex 6), (blockIndex 180), ByShape.mark6, ByShape.mark180, ByShape.template85, [
       (EN.Certificate.SharedKeys.v22892,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove223),
       (EN.Certificate.SharedKeys.v29092,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove452)]⟩,
     ⟨(blockIndex 6), (blockIndex 181), ByShape.mark6, ByShape.mark181, ByShape.template85, [
       (EN.Certificate.SharedKeys.v22886,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove223),
       (EN.Certificate.SharedKeys.v29083,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove452)]⟩,
     ⟨(blockIndex 6), (blockIndex 182), ByShape.mark6, ByShape.mark182, ByShape.template85, [
       (EN.Certificate.SharedKeys.v22894,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove223),
       (EN.Certificate.SharedKeys.v29098,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove452)]⟩,
     ⟨(blockIndex 6), (blockIndex 183), ByShape.mark6, ByShape.mark183, ByShape.template85, [
       (EN.Certificate.SharedKeys.v22897,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove223),
       (EN.Certificate.SharedKeys.v29100,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove452)]⟩,
     ⟨(blockIndex 6), (blockIndex 184), ByShape.mark6, ByShape.mark184, ByShape.template85, [
       (EN.Certificate.SharedKeys.v22896,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove223),
       (EN.Certificate.SharedKeys.v29095,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove452)]⟩,
     ⟨(blockIndex 6), (blockIndex 185), ByShape.mark6, ByShape.mark185, ByShape.template85, [
       (EN.Certificate.SharedKeys.v22895,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove223),
       (EN.Certificate.SharedKeys.v29099,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove452)]⟩,
     ⟨(blockIndex 6), (blockIndex 186), ByShape.mark6, ByShape.mark186, ByShape.template85, [
       (EN.Certificate.SharedKeys.v22894,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove224),
       (EN.Certificate.SharedKeys.v29094,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove452)]⟩,
     ⟨(blockIndex 6), (blockIndex 187), ByShape.mark6, ByShape.mark187, ByShape.template85, [
       (EN.Certificate.SharedKeys.v22897,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove224),
       (EN.Certificate.SharedKeys.v29096,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove452)]⟩,
     ⟨(blockIndex 6), (blockIndex 188), ByShape.mark6, ByShape.mark188, ByShape.template86, [
       (EN.Certificate.SharedKeys.v22974,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove225),
       (EN.Certificate.SharedKeys.v29158,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove453)]⟩,
     ⟨(blockIndex 6), (blockIndex 189), ByShape.mark6, ByShape.mark189, ByShape.template86, [
       (EN.Certificate.SharedKeys.v22966,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove225),
       (EN.Certificate.SharedKeys.v29149,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove453)]⟩,
     ⟨(blockIndex 6), (blockIndex 190), ByShape.mark6, ByShape.mark190, ByShape.template86, [
       (EN.Certificate.SharedKeys.v22957,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove225),
       (EN.Certificate.SharedKeys.v29139,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove453)]⟩,
     ⟨(blockIndex 6), (blockIndex 191), ByShape.mark6, ByShape.mark191, ByShape.template86, [
       (EN.Certificate.SharedKeys.v22977,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove225),
       (EN.Certificate.SharedKeys.v29164,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove453)]⟩,
     ⟨(blockIndex 6), (blockIndex 192), ByShape.mark6, ByShape.mark192, ByShape.template86, [
       (EN.Certificate.SharedKeys.v22981,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove225),
       (EN.Certificate.SharedKeys.v29166,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove453)]⟩,
     ⟨(blockIndex 6), (blockIndex 193), ByShape.mark6, ByShape.mark193, ByShape.template86, [
       (EN.Certificate.SharedKeys.v22979,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove225),
       (EN.Certificate.SharedKeys.v29161,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove453)]⟩,
     ⟨(blockIndex 6), (blockIndex 194), ByShape.mark6, ByShape.mark194, ByShape.template86, [
       (EN.Certificate.SharedKeys.v22978,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove225),
       (EN.Certificate.SharedKeys.v29165,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove453)]⟩,
     ⟨(blockIndex 6), (blockIndex 195), ByShape.mark6, ByShape.mark195, ByShape.template86, [
       (EN.Certificate.SharedKeys.v22976,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove225),
       (EN.Certificate.SharedKeys.v29160,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove453)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block343.Representatives0544
end

section
namespace EN.Certificate.ReplayFlagActions.Block343.Representatives0576


open EN.Certificate.ReplayGluingRows.Block343

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 6), (blockIndex 196), ByShape.mark6, ByShape.mark196, ByShape.template86, [
      (EN.Certificate.SharedKeys.v22980,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove225),
      (EN.Certificate.SharedKeys.v29162,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove453)]⟩,
     ⟨(blockIndex 6), (blockIndex 197), ByShape.mark6, ByShape.mark197, ByShape.template87, [
       (EN.Certificate.SharedKeys.v24627,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove253),
       (EN.Certificate.SharedKeys.v29660,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove477)]⟩,
     ⟨(blockIndex 6), (blockIndex 198), ByShape.mark6, ByShape.mark198, ByShape.template87, [
       (EN.Certificate.SharedKeys.v24630,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove253),
       (EN.Certificate.SharedKeys.v29661,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove477)]⟩,
     ⟨(blockIndex 6), (blockIndex 199), ByShape.mark6, ByShape.mark199, ByShape.template87, [
       (EN.Certificate.SharedKeys.v24634,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove253),
       (EN.Certificate.SharedKeys.v29666,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove477)]⟩,
     ⟨(blockIndex 6), (blockIndex 200), ByShape.mark6, ByShape.mark200, ByShape.template87, [
       (EN.Certificate.SharedKeys.v24631,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove253),
       (EN.Certificate.SharedKeys.v29667,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove477)]⟩,
     ⟨(blockIndex 6), (blockIndex 201), ByShape.mark6, ByShape.mark201, ByShape.template87, [
       (EN.Certificate.SharedKeys.v24628,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove253),
       (EN.Certificate.SharedKeys.v29668,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove477)]⟩,
     ⟨(blockIndex 6), (blockIndex 202), ByShape.mark6, ByShape.mark202, ByShape.template87, [
       (EN.Certificate.SharedKeys.v24629,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove253),
       (EN.Certificate.SharedKeys.v29663,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove477)]⟩,
     ⟨(blockIndex 6), (blockIndex 203), ByShape.mark6, ByShape.mark203, ByShape.template87, [
       (EN.Certificate.SharedKeys.v24632,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove253),
       (EN.Certificate.SharedKeys.v29664,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove477)]⟩,
     ⟨(blockIndex 6), (blockIndex 204), ByShape.mark6, ByShape.mark204, ByShape.template88, [
       (EN.Certificate.SharedKeys.v25668,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove255),
       (EN.Certificate.SharedKeys.v29682,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove481)]⟩,
     ⟨(blockIndex 6), (blockIndex 205), ByShape.mark6, ByShape.mark205, ByShape.template88, [
       (EN.Certificate.SharedKeys.v25669,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove255),
       (EN.Certificate.SharedKeys.v29683,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove481)]⟩,
     ⟨(blockIndex 6), (blockIndex 206), ByShape.mark6, ByShape.mark206, ByShape.template88, [
       (EN.Certificate.SharedKeys.v25670,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove255),
       (EN.Certificate.SharedKeys.v29678,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove481)]⟩,
     ⟨(blockIndex 6), (blockIndex 207), ByShape.mark6, ByShape.mark207, ByShape.template88, [
       (EN.Certificate.SharedKeys.v25675,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove255),
       (EN.Certificate.SharedKeys.v29688,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove481)]⟩,
     ⟨(blockIndex 6), (blockIndex 208), ByShape.mark6, ByShape.mark208, ByShape.template88, [
       (EN.Certificate.SharedKeys.v25674,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove255),
       (EN.Certificate.SharedKeys.v29689,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove481)]⟩,
     ⟨(blockIndex 6), (blockIndex 209), ByShape.mark6, ByShape.mark209, ByShape.template88, [
       (EN.Certificate.SharedKeys.v25673,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove255),
       (EN.Certificate.SharedKeys.v29690,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove481)]⟩,
     ⟨(blockIndex 6), (blockIndex 210), ByShape.mark6, ByShape.mark210, ByShape.template88, [
       (EN.Certificate.SharedKeys.v25672,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove255),
       (EN.Certificate.SharedKeys.v29685,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove481)]⟩,
     ⟨(blockIndex 6), (blockIndex 211), ByShape.mark6, ByShape.mark211, ByShape.template88, [
       (EN.Certificate.SharedKeys.v25676,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove255),
       (EN.Certificate.SharedKeys.v29686,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove481)]⟩,
     ⟨(blockIndex 6), (blockIndex 212), ByShape.mark6, ByShape.mark212, ByShape.template89, [
       (EN.Certificate.SharedKeys.v26061,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove260),
       (EN.Certificate.SharedKeys.v29733,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove493)]⟩,
     ⟨(blockIndex 6), (blockIndex 213), ByShape.mark6, ByShape.mark213, ByShape.template89, [
       (EN.Certificate.SharedKeys.v26062,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove260),
       (EN.Certificate.SharedKeys.v29734,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove493)]⟩,
     ⟨(blockIndex 6), (blockIndex 214), ByShape.mark6, ByShape.mark214, ByShape.template89, [
       (EN.Certificate.SharedKeys.v26065,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove260),
       (EN.Certificate.SharedKeys.v29736,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove493)]⟩,
     ⟨(blockIndex 6), (blockIndex 215), ByShape.mark6, ByShape.mark215, ByShape.template89, [
       (EN.Certificate.SharedKeys.v26066,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove260),
       (EN.Certificate.SharedKeys.v29737,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove493)]⟩,
     ⟨(blockIndex 6), (blockIndex 216), ByShape.mark6, ByShape.mark216, ByShape.template89, [
       (EN.Certificate.SharedKeys.v26064,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove260),
       (EN.Certificate.SharedKeys.v29703,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove493)]⟩,
     ⟨(blockIndex 6), (blockIndex 217), ByShape.mark6, ByShape.mark217, ByShape.template89, [
       (EN.Certificate.SharedKeys.v26069,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove260),
       (EN.Certificate.SharedKeys.v29738,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove493)]⟩,
     ⟨(blockIndex 6), (blockIndex 218), ByShape.mark6, ByShape.mark218, ByShape.template89, [
       (EN.Certificate.SharedKeys.v26067,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove260),
       (EN.Certificate.SharedKeys.v29712,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove493)]⟩,
     ⟨(blockIndex 6), (blockIndex 219), ByShape.mark6, ByShape.mark219, ByShape.template89, [
       (EN.Certificate.SharedKeys.v26068,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove260),
       (EN.Certificate.SharedKeys.v29720,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove493)]⟩,
     ⟨(blockIndex 6), (blockIndex 220), ByShape.mark6, ByShape.mark220, ByShape.template90, [
       (EN.Certificate.SharedKeys.v26171,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove261),
       (EN.Certificate.SharedKeys.v29799,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove494)]⟩,
     ⟨(blockIndex 6), (blockIndex 221), ByShape.mark6, ByShape.mark221, ByShape.template90, [
       (EN.Certificate.SharedKeys.v26172,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove261),
       (EN.Certificate.SharedKeys.v29800,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove494)]⟩,
     ⟨(blockIndex 6), (blockIndex 222), ByShape.mark6, ByShape.mark222, ByShape.template90, [
       (EN.Certificate.SharedKeys.v26162,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove261),
       (EN.Certificate.SharedKeys.v29759,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove494)]⟩,
     ⟨(blockIndex 6), (blockIndex 223), ByShape.mark6, ByShape.mark223, ByShape.template90, [
       (EN.Certificate.SharedKeys.v26175,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove261),
       (EN.Certificate.SharedKeys.v29802,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove494)]⟩,
     ⟨(blockIndex 6), (blockIndex 224), ByShape.mark6, ByShape.mark224, ByShape.template90, [
       (EN.Certificate.SharedKeys.v26176,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove261),
       (EN.Certificate.SharedKeys.v29803,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove494)]⟩,
     ⟨(blockIndex 6), (blockIndex 225), ByShape.mark6, ByShape.mark225, ByShape.template90, [
       (EN.Certificate.SharedKeys.v26174,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove261),
       (EN.Certificate.SharedKeys.v29769,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove494)]⟩,
     ⟨(blockIndex 6), (blockIndex 226), ByShape.mark6, ByShape.mark226, ByShape.template90, [
       (EN.Certificate.SharedKeys.v26179,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove261),
       (EN.Certificate.SharedKeys.v29804,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove494)]⟩,
     ⟨(blockIndex 6), (blockIndex 227), ByShape.mark6, ByShape.mark227, ByShape.template90, [
       (EN.Certificate.SharedKeys.v26177,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove261),
       (EN.Certificate.SharedKeys.v29778,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove494)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block343.Representatives0576
end

section
namespace EN.Certificate.ReplayFlagActions.Block343.Representatives0608


open EN.Certificate.ReplayGluingRows.Block343

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 6), (blockIndex 228), ByShape.mark6, ByShape.mark228, ByShape.template90, [
      (EN.Certificate.SharedKeys.v26178,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove261),
      (EN.Certificate.SharedKeys.v29786,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove494)]⟩,
     ⟨(blockIndex 6), (blockIndex 229), ByShape.mark6, ByShape.mark229, ByShape.template91, [
       (EN.Certificate.SharedKeys.v26070,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v29739,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove510)]⟩,
     ⟨(blockIndex 6), (blockIndex 230), ByShape.mark6, ByShape.mark230, ByShape.template91, [
       (EN.Certificate.SharedKeys.v26062,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v29734,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove510)]⟩,
     ⟨(blockIndex 6), (blockIndex 231), ByShape.mark6, ByShape.mark231, ByShape.template91, [
       (EN.Certificate.SharedKeys.v26073,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v29741,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove510)]⟩,
     ⟨(blockIndex 6), (blockIndex 232), ByShape.mark6, ByShape.mark232, ByShape.template91, [
       (EN.Certificate.SharedKeys.v26077,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v29743,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove510)]⟩,
     ⟨(blockIndex 6), (blockIndex 233), ByShape.mark6, ByShape.mark233, ByShape.template91, [
       (EN.Certificate.SharedKeys.v26074,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v29742,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove510)]⟩,
     ⟨(blockIndex 6), (blockIndex 234), ByShape.mark6, ByShape.mark234, ByShape.template91, [
       (EN.Certificate.SharedKeys.v26072,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v29704,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove510)]⟩,
     ⟨(blockIndex 6), (blockIndex 235), ByShape.mark6, ByShape.mark235, ByShape.template91, [
       (EN.Certificate.SharedKeys.v26076,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v29721,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove510)]⟩,
     ⟨(blockIndex 6), (blockIndex 236), ByShape.mark6, ByShape.mark236, ByShape.template91, [
       (EN.Certificate.SharedKeys.v26075,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v29713,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove510)]⟩,
     ⟨(blockIndex 6), (blockIndex 237), ByShape.mark6, ByShape.mark237, ByShape.template92, [
       (EN.Certificate.SharedKeys.v26180,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v29805,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove511)]⟩,
     ⟨(blockIndex 6), (blockIndex 238), ByShape.mark6, ByShape.mark238, ByShape.template92, [
       (EN.Certificate.SharedKeys.v26172,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v29800,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove511)]⟩,
     ⟨(blockIndex 6), (blockIndex 239), ByShape.mark6, ByShape.mark239, ByShape.template92, [
       (EN.Certificate.SharedKeys.v26163,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v29760,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove511)]⟩,
     ⟨(blockIndex 6), (blockIndex 240), ByShape.mark6, ByShape.mark240, ByShape.template92, [
       (EN.Certificate.SharedKeys.v26183,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v29807,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove511)]⟩,
     ⟨(blockIndex 6), (blockIndex 241), ByShape.mark6, ByShape.mark241, ByShape.template92, [
       (EN.Certificate.SharedKeys.v26187,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v29809,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove511)]⟩,
     ⟨(blockIndex 6), (blockIndex 242), ByShape.mark6, ByShape.mark242, ByShape.template92, [
       (EN.Certificate.SharedKeys.v26184,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v29808,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove511)]⟩,
     ⟨(blockIndex 6), (blockIndex 243), ByShape.mark6, ByShape.mark243, ByShape.template92, [
       (EN.Certificate.SharedKeys.v26182,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v29770,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove511)]⟩,
     ⟨(blockIndex 6), (blockIndex 244), ByShape.mark6, ByShape.mark244, ByShape.template92, [
       (EN.Certificate.SharedKeys.v26186,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v29787,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove511)]⟩,
     ⟨(blockIndex 6), (blockIndex 245), ByShape.mark6, ByShape.mark245, ByShape.template92, [
       (EN.Certificate.SharedKeys.v26185,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v29779,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove511)]⟩,
     ⟨(blockIndex 6), (blockIndex 246), ByShape.mark6, ByShape.mark246, ByShape.template93, [
       (EN.Certificate.SharedKeys.v26983,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove282),
       (EN.Certificate.SharedKeys.v29845,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove518)]⟩,
     ⟨(blockIndex 6), (blockIndex 247), ByShape.mark6, ByShape.mark247, ByShape.template93, [
       (EN.Certificate.SharedKeys.v26984,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove282),
       (EN.Certificate.SharedKeys.v29846,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove518)]⟩,
     ⟨(blockIndex 6), (blockIndex 248), ByShape.mark6, ByShape.mark248, ByShape.template93, [
       (EN.Certificate.SharedKeys.v26990,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove282),
       (EN.Certificate.SharedKeys.v29848,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove518)]⟩,
     ⟨(blockIndex 6), (blockIndex 249), ByShape.mark6, ByShape.mark249, ByShape.template93, [
       (EN.Certificate.SharedKeys.v26991,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove282),
       (EN.Certificate.SharedKeys.v29849,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove518)]⟩,
     ⟨(blockIndex 6), (blockIndex 250), ByShape.mark6, ByShape.mark250, ByShape.template93, [
       (EN.Certificate.SharedKeys.v26986,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove282),
       (EN.Certificate.SharedKeys.v29825,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove518)]⟩,
     ⟨(blockIndex 6), (blockIndex 251), ByShape.mark6, ByShape.mark251, ByShape.template93, [
       (EN.Certificate.SharedKeys.v26992,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove282),
       (EN.Certificate.SharedKeys.v29850,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove518)]⟩,
     ⟨(blockIndex 6), (blockIndex 252), ByShape.mark6, ByShape.mark252, ByShape.template93, [
       (EN.Certificate.SharedKeys.v26987,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove282),
       (EN.Certificate.SharedKeys.v29826,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove519)]⟩,
     ⟨(blockIndex 6), (blockIndex 253), ByShape.mark6, ByShape.mark253, ByShape.template93, [
       (EN.Certificate.SharedKeys.v26988,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove282),
       (EN.Certificate.SharedKeys.v29834,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove518)]⟩,
     ⟨(blockIndex 6), (blockIndex 254), ByShape.mark6, ByShape.mark254, ByShape.template93, [
       (EN.Certificate.SharedKeys.v26989,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove282),
       (EN.Certificate.SharedKeys.v29835,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove519)]⟩,
     ⟨(blockIndex 6), (blockIndex 255), ByShape.mark6, ByShape.mark255, ByShape.template94, [
       (EN.Certificate.SharedKeys.v27021,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove284),
       (EN.Certificate.SharedKeys.v29891,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove520)]⟩,
     ⟨(blockIndex 6), (blockIndex 256), ByShape.mark6, ByShape.mark256, ByShape.template94, [
       (EN.Certificate.SharedKeys.v27022,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove284),
       (EN.Certificate.SharedKeys.v29892,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove520)]⟩,
     ⟨(blockIndex 6), (blockIndex 257), ByShape.mark6, ByShape.mark257, ByShape.template94, [
       (EN.Certificate.SharedKeys.v27015,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove284),
       (EN.Certificate.SharedKeys.v29862,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove520)]⟩,
     ⟨(blockIndex 6), (blockIndex 258), ByShape.mark6, ByShape.mark258, ByShape.template94, [
       (EN.Certificate.SharedKeys.v27028,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove284),
       (EN.Certificate.SharedKeys.v29894,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove520)]⟩,
     ⟨(blockIndex 6), (blockIndex 259), ByShape.mark6, ByShape.mark259, ByShape.template94, [
       (EN.Certificate.SharedKeys.v27029,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove284),
       (EN.Certificate.SharedKeys.v29895,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove520)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block343.Representatives0608
end

section
namespace EN.Certificate.ReplayFlagActions.Block343.Representatives0640


open EN.Certificate.ReplayGluingRows.Block343

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 6), (blockIndex 260), ByShape.mark6, ByShape.mark260, ByShape.template94, [
      (EN.Certificate.SharedKeys.v27024,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove284),
      (EN.Certificate.SharedKeys.v29871,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove520)]⟩,
     ⟨(blockIndex 6), (blockIndex 261), ByShape.mark6, ByShape.mark261, ByShape.template94, [
       (EN.Certificate.SharedKeys.v27030,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove284),
       (EN.Certificate.SharedKeys.v29896,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove520)]⟩,
     ⟨(blockIndex 6), (blockIndex 262), ByShape.mark6, ByShape.mark262, ByShape.template94, [
       (EN.Certificate.SharedKeys.v27025,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove284),
       (EN.Certificate.SharedKeys.v29872,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove521)]⟩,
     ⟨(blockIndex 6), (blockIndex 263), ByShape.mark6, ByShape.mark263, ByShape.template94, [
       (EN.Certificate.SharedKeys.v27026,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove284),
       (EN.Certificate.SharedKeys.v29880,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove520)]⟩,
     ⟨(blockIndex 6), (blockIndex 264), ByShape.mark6, ByShape.mark264, ByShape.template94, [
       (EN.Certificate.SharedKeys.v27027,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove284),
       (EN.Certificate.SharedKeys.v29881,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove521)]⟩,
     ⟨(blockIndex 9), (blockIndex 9), ByShape.mark9, ByShape.mark9, ByShape.template59, [
       (EN.Certificate.SharedKeys.v16340,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove98),
       (EN.Certificate.SharedKeys.v24544,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove332)]⟩,
     ⟨(blockIndex 9), (blockIndex 10), ByShape.mark9, ByShape.mark10, ByShape.template60, [
       (EN.Certificate.SharedKeys.v05458,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove10)]⟩,
     ⟨(blockIndex 9), (blockIndex 11), ByShape.mark9, ByShape.mark11, ByShape.template59, [
       (EN.Certificate.SharedKeys.v16341,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove98),
       (EN.Certificate.SharedKeys.v24546,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove332)]⟩,
     ⟨(blockIndex 9), (blockIndex 12), ByShape.mark9, ByShape.mark12, ByShape.template60, [
       (EN.Certificate.SharedKeys.v05465,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove10)]⟩,
     ⟨(blockIndex 9), (blockIndex 13), ByShape.mark9, ByShape.mark13, ByShape.template59, [
       (EN.Certificate.SharedKeys.v16342,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove98),
       (EN.Certificate.SharedKeys.v24547,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove332)]⟩,
     ⟨(blockIndex 9), (blockIndex 16), ByShape.mark9, ByShape.mark16, ByShape.template61, [
       (EN.Certificate.SharedKeys.v05426,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove10)]⟩,
     ⟨(blockIndex 9), (blockIndex 17), ByShape.mark9, ByShape.mark17, ByShape.template62, [
       (EN.Certificate.SharedKeys.v16898,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove100),
       (EN.Certificate.SharedKeys.v24857,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove334)]⟩,
     ⟨(blockIndex 9), (blockIndex 18), ByShape.mark9, ByShape.mark18, ByShape.template61, [
       (EN.Certificate.SharedKeys.v05425,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove11)]⟩,
     ⟨(blockIndex 9), (blockIndex 19), ByShape.mark9, ByShape.mark19, ByShape.template62, [
       (EN.Certificate.SharedKeys.v16904,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove100),
       (EN.Certificate.SharedKeys.v24858,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove334)]⟩,
     ⟨(blockIndex 9), (blockIndex 24), ByShape.mark9, ByShape.mark24, ByShape.template62, [
       (EN.Certificate.SharedKeys.v16909,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove100),
       (EN.Certificate.SharedKeys.v24860,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove334)]⟩,
     ⟨(blockIndex 9), (blockIndex 25), ByShape.mark9, ByShape.mark25, ByShape.template61, [
       (EN.Certificate.SharedKeys.v05463,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove11)]⟩,
     ⟨(blockIndex 9), (blockIndex 26), ByShape.mark9, ByShape.mark26, ByShape.template62, [
       (EN.Certificate.SharedKeys.v16910,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove100),
       (EN.Certificate.SharedKeys.v24862,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove334)]⟩,
     ⟨(blockIndex 9), (blockIndex 27), ByShape.mark9, ByShape.mark27, ByShape.template63, [
       (EN.Certificate.SharedKeys.v17113,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove102),
       (EN.Certificate.SharedKeys.v24896,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove338)]⟩,
     ⟨(blockIndex 9), (blockIndex 28), ByShape.mark9, ByShape.mark28, ByShape.template63, [
       (EN.Certificate.SharedKeys.v17119,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove102),
       (EN.Certificate.SharedKeys.v24904,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove338)]⟩,
     ⟨(blockIndex 9), (blockIndex 29), ByShape.mark9, ByShape.mark29, ByShape.template63, [
       (EN.Certificate.SharedKeys.v17119,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove103),
       (EN.Certificate.SharedKeys.v24888,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove338)]⟩,
     ⟨(blockIndex 9), (blockIndex 30), ByShape.mark9, ByShape.mark30, ByShape.template63, [
       (EN.Certificate.SharedKeys.v17125,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove102),
       (EN.Certificate.SharedKeys.v24906,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove338)]⟩,
     ⟨(blockIndex 9), (blockIndex 31), ByShape.mark9, ByShape.mark31, ByShape.template63, [
       (EN.Certificate.SharedKeys.v17126,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove102),
       (EN.Certificate.SharedKeys.v24907,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove338)]⟩,
     ⟨(blockIndex 9), (blockIndex 32), ByShape.mark9, ByShape.mark32, ByShape.template63, [
       (EN.Certificate.SharedKeys.v17126,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove103),
       (EN.Certificate.SharedKeys.v24905,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove338)]⟩,
     ⟨(blockIndex 9), (blockIndex 33), ByShape.mark9, ByShape.mark33, ByShape.template63, [
       (EN.Certificate.SharedKeys.v17127,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove102),
       (EN.Certificate.SharedKeys.v24909,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove338)]⟩,
     ⟨(blockIndex 9), (blockIndex 52), ByShape.mark9, ByShape.mark52, ByShape.template67, [
       (EN.Certificate.SharedKeys.v18614,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove120),
       (EN.Certificate.SharedKeys.v27291,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove348)]⟩,
     ⟨(blockIndex 9), (blockIndex 54), ByShape.mark9, ByShape.mark54, ByShape.template67, [
       (EN.Certificate.SharedKeys.v18621,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove120),
       (EN.Certificate.SharedKeys.v27292,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove348)]⟩,
     ⟨(blockIndex 9), (blockIndex 55), ByShape.mark9, ByShape.mark55, ByShape.template67, [
       (EN.Certificate.SharedKeys.v18623,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove120),
       (EN.Certificate.SharedKeys.v27294,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove348)]⟩,
     ⟨(blockIndex 9), (blockIndex 56), ByShape.mark9, ByShape.mark56, ByShape.template67, [
       (EN.Certificate.SharedKeys.v18622,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove120),
       (EN.Certificate.SharedKeys.v27293,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove348)]⟩,
     ⟨(blockIndex 9), (blockIndex 59), ByShape.mark9, ByShape.mark59, ByShape.template68, [
       (EN.Certificate.SharedKeys.v18717,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove122),
       (EN.Certificate.SharedKeys.v27311,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove352)]⟩,
     ⟨(blockIndex 9), (blockIndex 61), ByShape.mark9, ByShape.mark61, ByShape.template68, [
       (EN.Certificate.SharedKeys.v18711,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove122),
       (EN.Certificate.SharedKeys.v27304,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove352)]⟩,
     ⟨(blockIndex 9), (blockIndex 62), ByShape.mark9, ByShape.mark62, ByShape.template68, [
       (EN.Certificate.SharedKeys.v18724,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove122),
       (EN.Certificate.SharedKeys.v27321,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove352)]⟩,
     ⟨(blockIndex 9), (blockIndex 63), ByShape.mark9, ByShape.mark63, ByShape.template68, [
       (EN.Certificate.SharedKeys.v18726,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove122),
       (EN.Certificate.SharedKeys.v27322,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove352)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block343.Representatives0640
end

section
namespace EN.Certificate.ReplayFlagActions.Block343.Representatives0672


open EN.Certificate.ReplayGluingRows.Block343

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 9), (blockIndex 64), ByShape.mark9, ByShape.mark64, ByShape.template68, [
      (EN.Certificate.SharedKeys.v18725,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove122),
      (EN.Certificate.SharedKeys.v27319,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove352)]⟩,
     ⟨(blockIndex 9), (blockIndex 69), ByShape.mark9, ByShape.mark69, ByShape.template70, [
       (EN.Certificate.SharedKeys.v05423,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove11)]⟩,
     ⟨(blockIndex 9), (blockIndex 70), ByShape.mark9, ByShape.mark70, ByShape.template69, [
       (EN.Certificate.SharedKeys.v17980,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove137),
       (EN.Certificate.SharedKeys.v27450,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove364)]⟩,
     ⟨(blockIndex 9), (blockIndex 71), ByShape.mark9, ByShape.mark71, ByShape.template70, [
       (EN.Certificate.SharedKeys.v05456,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove11)]⟩,
     ⟨(blockIndex 9), (blockIndex 72), ByShape.mark9, ByShape.mark72, ByShape.template69, [
       (EN.Certificate.SharedKeys.v17987,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove137),
       (EN.Certificate.SharedKeys.v27451,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove364)]⟩,
     ⟨(blockIndex 9), (blockIndex 73), ByShape.mark9, ByShape.mark73, ByShape.template70, [
       (EN.Certificate.SharedKeys.v05462,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove10)]⟩,
     ⟨(blockIndex 9), (blockIndex 74), ByShape.mark9, ByShape.mark74, ByShape.template69, [
       (EN.Certificate.SharedKeys.v17988,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove137),
       (EN.Certificate.SharedKeys.v27452,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove364)]⟩,
     ⟨(blockIndex 9), (blockIndex 77), ByShape.mark9, ByShape.mark77, ByShape.template69, [
       (EN.Certificate.SharedKeys.v17986,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove137),
       (EN.Certificate.SharedKeys.v27453,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove365)]⟩,
     ⟨(blockIndex 9), (blockIndex 78), ByShape.mark9, ByShape.mark78, ByShape.template71, [
       (EN.Certificate.SharedKeys.v18219,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove139),
       (EN.Certificate.SharedKeys.v27520,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove366)]⟩,
     ⟨(blockIndex 9), (blockIndex 79), ByShape.mark9, ByShape.mark79, ByShape.template71, [
       (EN.Certificate.SharedKeys.v18226,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove139),
       (EN.Certificate.SharedKeys.v27528,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove366)]⟩,
     ⟨(blockIndex 9), (blockIndex 80), ByShape.mark9, ByShape.mark80, ByShape.template71, [
       (EN.Certificate.SharedKeys.v18232,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove139),
       (EN.Certificate.SharedKeys.v27512,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove366)]⟩,
     ⟨(blockIndex 9), (blockIndex 81), ByShape.mark9, ByShape.mark81, ByShape.template71, [
       (EN.Certificate.SharedKeys.v18240,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove139),
       (EN.Certificate.SharedKeys.v27529,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove366)]⟩,
     ⟨(blockIndex 9), (blockIndex 82), ByShape.mark9, ByShape.mark82, ByShape.template71, [
       (EN.Certificate.SharedKeys.v18241,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove139),
       (EN.Certificate.SharedKeys.v27530,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove366)]⟩,
     ⟨(blockIndex 9), (blockIndex 83), ByShape.mark9, ByShape.mark83, ByShape.template71, [
       (EN.Certificate.SharedKeys.v18238,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove139),
       (EN.Certificate.SharedKeys.v27533,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove366)]⟩,
     ⟨(blockIndex 9), (blockIndex 84), ByShape.mark9, ByShape.mark84, ByShape.template71, [
       (EN.Certificate.SharedKeys.v18239,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove139),
       (EN.Certificate.SharedKeys.v27531,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove366)]⟩,
     ⟨(blockIndex 9), (blockIndex 85), ByShape.mark9, ByShape.mark85, ByShape.template72, [
       (EN.Certificate.SharedKeys.v18964,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove142),
       (EN.Certificate.SharedKeys.v27758,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove368)]⟩,
     ⟨(blockIndex 9), (blockIndex 86), ByShape.mark9, ByShape.mark86, ByShape.template72, [
       (EN.Certificate.SharedKeys.v18969,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove142),
       (EN.Certificate.SharedKeys.v27767,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove368)]⟩,
     ⟨(blockIndex 9), (blockIndex 87), ByShape.mark9, ByShape.mark87, ByShape.template72, [
       (EN.Certificate.SharedKeys.v18974,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove142),
       (EN.Certificate.SharedKeys.v27768,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove368)]⟩,
     ⟨(blockIndex 9), (blockIndex 88), ByShape.mark9, ByShape.mark88, ByShape.template72, [
       (EN.Certificate.SharedKeys.v18975,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove142),
       (EN.Certificate.SharedKeys.v27769,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove368)]⟩,
     ⟨(blockIndex 9), (blockIndex 89), ByShape.mark9, ByShape.mark89, ByShape.template72, [
       (EN.Certificate.SharedKeys.v18974,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove143),
       (EN.Certificate.SharedKeys.v27761,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove369)]⟩,
     ⟨(blockIndex 9), (blockIndex 90), ByShape.mark9, ByShape.mark90, ByShape.template72, [
       (EN.Certificate.SharedKeys.v18976,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove142),
       (EN.Certificate.SharedKeys.v27772,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove368)]⟩,
     ⟨(blockIndex 9), (blockIndex 91), ByShape.mark9, ByShape.mark91, ByShape.template72, [
       (EN.Certificate.SharedKeys.v18976,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove143),
       (EN.Certificate.SharedKeys.v27770,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove368)]⟩,
     ⟨(blockIndex 9), (blockIndex 92), ByShape.mark9, ByShape.mark92, ByShape.template73, [
       (EN.Certificate.SharedKeys.v19101,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove144),
       (EN.Certificate.SharedKeys.v27824,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove370)]⟩,
     ⟨(blockIndex 9), (blockIndex 93), ByShape.mark9, ByShape.mark93, ByShape.template73, [
       (EN.Certificate.SharedKeys.v19116,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove144),
       (EN.Certificate.SharedKeys.v27833,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove370)]⟩,
     ⟨(blockIndex 9), (blockIndex 94), ByShape.mark9, ByShape.mark94, ByShape.template73, [
       (EN.Certificate.SharedKeys.v19109,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove144),
       (EN.Certificate.SharedKeys.v27815,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove370)]⟩,
     ⟨(blockIndex 9), (blockIndex 95), ByShape.mark9, ByShape.mark95, ByShape.template73, [
       (EN.Certificate.SharedKeys.v19124,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove144),
       (EN.Certificate.SharedKeys.v27835,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove370)]⟩,
     ⟨(blockIndex 9), (blockIndex 96), ByShape.mark9, ByShape.mark96, ByShape.template73, [
       (EN.Certificate.SharedKeys.v19125,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove144),
       (EN.Certificate.SharedKeys.v27836,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove370)]⟩,
     ⟨(blockIndex 9), (blockIndex 97), ByShape.mark9, ByShape.mark97, ByShape.template73, [
       (EN.Certificate.SharedKeys.v19123,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove144),
       (EN.Certificate.SharedKeys.v27834,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove370)]⟩,
     ⟨(blockIndex 9), (blockIndex 98), ByShape.mark9, ByShape.mark98, ByShape.template73, [
       (EN.Certificate.SharedKeys.v19127,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove144),
       (EN.Certificate.SharedKeys.v27839,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove370)]⟩,
     ⟨(blockIndex 9), (blockIndex 99), ByShape.mark9, ByShape.mark99, ByShape.template73, [
       (EN.Certificate.SharedKeys.v19126,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove144),
       (EN.Certificate.SharedKeys.v27837,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove370)]⟩,
     ⟨(blockIndex 9), (blockIndex 100), ByShape.mark9, ByShape.mark100, ByShape.template74, [
       (EN.Certificate.SharedKeys.v22147,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove157),
       (EN.Certificate.SharedKeys.v28435,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove381)]⟩,
     ⟨(blockIndex 9), (blockIndex 101), ByShape.mark9, ByShape.mark101, ByShape.template74, [
       (EN.Certificate.SharedKeys.v22154,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove157),
       (EN.Certificate.SharedKeys.v28443,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove381)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block343.Representatives0672
end

section
namespace EN.Certificate.ReplayFlagActions.Block343.Representatives0704


open EN.Certificate.ReplayGluingRows.Block343

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 9), (blockIndex 102), ByShape.mark9, ByShape.mark102, ByShape.template74, [
      (EN.Certificate.SharedKeys.v22161,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove157),
      (EN.Certificate.SharedKeys.v28454,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove381)]⟩,
     ⟨(blockIndex 9), (blockIndex 103), ByShape.mark9, ByShape.mark103, ByShape.template74, [
       (EN.Certificate.SharedKeys.v22162,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove157),
       (EN.Certificate.SharedKeys.v28455,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove381)]⟩,
     ⟨(blockIndex 9), (blockIndex 104), ByShape.mark9, ByShape.mark104, ByShape.template74, [
       (EN.Certificate.SharedKeys.v22163,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove157),
       (EN.Certificate.SharedKeys.v28456,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove381)]⟩,
     ⟨(blockIndex 9), (blockIndex 105), ByShape.mark9, ByShape.mark105, ByShape.template74, [
       (EN.Certificate.SharedKeys.v22164,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove157),
       (EN.Certificate.SharedKeys.v28451,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove381)]⟩,
     ⟨(blockIndex 9), (blockIndex 106), ByShape.mark9, ByShape.mark106, ByShape.template74, [
       (EN.Certificate.SharedKeys.v22165,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove157),
       (EN.Certificate.SharedKeys.v28452,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove381)]⟩,
     ⟨(blockIndex 9), (blockIndex 107), ByShape.mark9, ByShape.mark107, ByShape.template75, [
       (EN.Certificate.SharedKeys.v22329,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove158),
       (EN.Certificate.SharedKeys.v28490,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove382)]⟩,
     ⟨(blockIndex 9), (blockIndex 108), ByShape.mark9, ByShape.mark108, ByShape.template75, [
       (EN.Certificate.SharedKeys.v22336,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove158),
       (EN.Certificate.SharedKeys.v28498,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove382)]⟩,
     ⟨(blockIndex 9), (blockIndex 109), ByShape.mark9, ByShape.mark109, ByShape.template75, [
       (EN.Certificate.SharedKeys.v22329,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove159),
       (EN.Certificate.SharedKeys.v28481,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove382)]⟩,
     ⟨(blockIndex 9), (blockIndex 110), ByShape.mark9, ByShape.mark110, ByShape.template75, [
       (EN.Certificate.SharedKeys.v22342,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove158),
       (EN.Certificate.SharedKeys.v28509,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove382)]⟩,
     ⟨(blockIndex 9), (blockIndex 111), ByShape.mark9, ByShape.mark111, ByShape.template75, [
       (EN.Certificate.SharedKeys.v22343,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove158),
       (EN.Certificate.SharedKeys.v28510,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove382)]⟩,
     ⟨(blockIndex 9), (blockIndex 112), ByShape.mark9, ByShape.mark112, ByShape.template75, [
       (EN.Certificate.SharedKeys.v22344,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove158),
       (EN.Certificate.SharedKeys.v28511,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove382)]⟩,
     ⟨(blockIndex 9), (blockIndex 113), ByShape.mark9, ByShape.mark113, ByShape.template75, [
       (EN.Certificate.SharedKeys.v22344,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove159),
       (EN.Certificate.SharedKeys.v28506,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove382)]⟩,
     ⟨(blockIndex 9), (blockIndex 114), ByShape.mark9, ByShape.mark114, ByShape.template75, [
       (EN.Certificate.SharedKeys.v22345,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove158),
       (EN.Certificate.SharedKeys.v28507,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove382)]⟩,
     ⟨(blockIndex 9), (blockIndex 115), ByShape.mark9, ByShape.mark115, ByShape.template76, [
       (EN.Certificate.SharedKeys.v22887,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove168),
       (EN.Certificate.SharedKeys.v29084,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove386)]⟩,
     ⟨(blockIndex 9), (blockIndex 116), ByShape.mark9, ByShape.mark116, ByShape.template76, [
       (EN.Certificate.SharedKeys.v22893,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove168),
       (EN.Certificate.SharedKeys.v29093,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove386)]⟩,
     ⟨(blockIndex 9), (blockIndex 117), ByShape.mark9, ByShape.mark117, ByShape.template76, [
       (EN.Certificate.SharedKeys.v22899,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove168),
       (EN.Certificate.SharedKeys.v29106,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove386)]⟩,
     ⟨(blockIndex 9), (blockIndex 118), ByShape.mark9, ByShape.mark118, ByShape.template76, [
       (EN.Certificate.SharedKeys.v22900,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove168),
       (EN.Certificate.SharedKeys.v29107,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove386)]⟩,
     ⟨(blockIndex 9), (blockIndex 119), ByShape.mark9, ByShape.mark119, ByShape.template76, [
       (EN.Certificate.SharedKeys.v22899,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove169),
       (EN.Certificate.SharedKeys.v29102,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove386)]⟩,
     ⟨(blockIndex 9), (blockIndex 120), ByShape.mark9, ByShape.mark120, ByShape.template76, [
       (EN.Certificate.SharedKeys.v22902,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove168),
       (EN.Certificate.SharedKeys.v29108,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove386)]⟩,
     ⟨(blockIndex 9), (blockIndex 121), ByShape.mark9, ByShape.mark121, ByShape.template76, [
       (EN.Certificate.SharedKeys.v22901,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove168),
       (EN.Certificate.SharedKeys.v29103,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove386)]⟩,
     ⟨(blockIndex 9), (blockIndex 122), ByShape.mark9, ByShape.mark122, ByShape.template76, [
       (EN.Certificate.SharedKeys.v22902,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove169),
       (EN.Certificate.SharedKeys.v29104,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove386)]⟩,
     ⟨(blockIndex 9), (blockIndex 123), ByShape.mark9, ByShape.mark123, ByShape.template77, [
       (EN.Certificate.SharedKeys.v22967,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v29150,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove387)]⟩,
     ⟨(blockIndex 9), (blockIndex 124), ByShape.mark9, ByShape.mark124, ByShape.template77, [
       (EN.Certificate.SharedKeys.v22975,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v29159,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove387)]⟩,
     ⟨(blockIndex 9), (blockIndex 125), ByShape.mark9, ByShape.mark125, ByShape.template77, [
       (EN.Certificate.SharedKeys.v22958,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v29140,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove387)]⟩,
     ⟨(blockIndex 9), (blockIndex 126), ByShape.mark9, ByShape.mark126, ByShape.template77, [
       (EN.Certificate.SharedKeys.v22984,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v29172,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove387)]⟩,
     ⟨(blockIndex 9), (blockIndex 127), ByShape.mark9, ByShape.mark127, ByShape.template77, [
       (EN.Certificate.SharedKeys.v22985,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v29173,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove387)]⟩,
     ⟨(blockIndex 9), (blockIndex 128), ByShape.mark9, ByShape.mark128, ByShape.template77, [
       (EN.Certificate.SharedKeys.v22983,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v29168,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove387)]⟩,
     ⟨(blockIndex 9), (blockIndex 129), ByShape.mark9, ByShape.mark129, ByShape.template77, [
       (EN.Certificate.SharedKeys.v22988,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v29174,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove387)]⟩,
     ⟨(blockIndex 9), (blockIndex 130), ByShape.mark9, ByShape.mark130, ByShape.template77, [
       (EN.Certificate.SharedKeys.v22986,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v29169,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove387)]⟩,
     ⟨(blockIndex 9), (blockIndex 131), ByShape.mark9, ByShape.mark131, ByShape.template77, [
       (EN.Certificate.SharedKeys.v22987,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v29170,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove387)]⟩,
     ⟨(blockIndex 9), (blockIndex 197), ByShape.mark9, ByShape.mark197, ByShape.template87, [
       (EN.Certificate.SharedKeys.v24633,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove253),
       (EN.Certificate.SharedKeys.v29662,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove477)]⟩,
     ⟨(blockIndex 9), (blockIndex 199), ByShape.mark9, ByShape.mark199, ByShape.template87, [
       (EN.Certificate.SharedKeys.v24646,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove253),
       (EN.Certificate.SharedKeys.v29671,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove477)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block343.Representatives0704
end

section
namespace EN.Certificate.ReplayFlagActions.Block343.Representatives0736


open EN.Certificate.ReplayGluingRows.Block343

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 9), (blockIndex 200), ByShape.mark9, ByShape.mark200, ByShape.template87, [
      (EN.Certificate.SharedKeys.v24639,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove254),
      (EN.Certificate.SharedKeys.v29672,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove477)]⟩,
     ⟨(blockIndex 9), (blockIndex 202), ByShape.mark9, ByShape.mark202, ByShape.template87, [
       (EN.Certificate.SharedKeys.v24643,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove253),
       (EN.Certificate.SharedKeys.v29665,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove479)]⟩,
     ⟨(blockIndex 9), (blockIndex 204), ByShape.mark9, ByShape.mark204, ByShape.template88, [
       (EN.Certificate.SharedKeys.v25671,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove255),
       (EN.Certificate.SharedKeys.v29684,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove481)]⟩,
     ⟨(blockIndex 9), (blockIndex 206), ByShape.mark9, ByShape.mark206, ByShape.template88, [
       (EN.Certificate.SharedKeys.v25678,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove255),
       (EN.Certificate.SharedKeys.v29679,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove481)]⟩,
     ⟨(blockIndex 9), (blockIndex 207), ByShape.mark9, ByShape.mark207, ByShape.template88, [
       (EN.Certificate.SharedKeys.v25685,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove255),
       (EN.Certificate.SharedKeys.v29693,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove481)]⟩,
     ⟨(blockIndex 9), (blockIndex 208), ByShape.mark9, ByShape.mark208, ByShape.template88, [
       (EN.Certificate.SharedKeys.v25684,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove256),
       (EN.Certificate.SharedKeys.v29694,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove481)]⟩,
     ⟨(blockIndex 9), (blockIndex 210), ByShape.mark9, ByShape.mark210, ByShape.template88, [
       (EN.Certificate.SharedKeys.v25683,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove255),
       (EN.Certificate.SharedKeys.v29687,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove483)]⟩,
     ⟨(blockIndex 9), (blockIndex 212), ByShape.mark9, ByShape.mark212, ByShape.template89, [
       (EN.Certificate.SharedKeys.v26063,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove260),
       (EN.Certificate.SharedKeys.v29735,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove493)]⟩,
     ⟨(blockIndex 9), (blockIndex 213), ByShape.mark9, ByShape.mark213, ByShape.template89, [
       (EN.Certificate.SharedKeys.v26071,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove260),
       (EN.Certificate.SharedKeys.v29740,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove493)]⟩,
     ⟨(blockIndex 9), (blockIndex 214), ByShape.mark9, ByShape.mark214, ByShape.template89, [
       (EN.Certificate.SharedKeys.v26080,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove260),
       (EN.Certificate.SharedKeys.v29745,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove493)]⟩,
     ⟨(blockIndex 9), (blockIndex 215), ByShape.mark9, ByShape.mark215, ByShape.template89, [
       (EN.Certificate.SharedKeys.v26081,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove260),
       (EN.Certificate.SharedKeys.v29746,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove493)]⟩,
     ⟨(blockIndex 9), (blockIndex 216), ByShape.mark9, ByShape.mark216, ByShape.template89, [
       (EN.Certificate.SharedKeys.v26079,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove260),
       (EN.Certificate.SharedKeys.v29705,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove493)]⟩,
     ⟨(blockIndex 9), (blockIndex 217), ByShape.mark9, ByShape.mark217, ByShape.template89, [
       (EN.Certificate.SharedKeys.v26084,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove260),
       (EN.Certificate.SharedKeys.v29747,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove493)]⟩,
     ⟨(blockIndex 9), (blockIndex 218), ByShape.mark9, ByShape.mark218, ByShape.template89, [
       (EN.Certificate.SharedKeys.v26082,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove260),
       (EN.Certificate.SharedKeys.v29714,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove493)]⟩,
     ⟨(blockIndex 9), (blockIndex 219), ByShape.mark9, ByShape.mark219, ByShape.template89, [
       (EN.Certificate.SharedKeys.v26083,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove260),
       (EN.Certificate.SharedKeys.v29722,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove493)]⟩,
     ⟨(blockIndex 9), (blockIndex 220), ByShape.mark9, ByShape.mark220, ByShape.template90, [
       (EN.Certificate.SharedKeys.v26173,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove261),
       (EN.Certificate.SharedKeys.v29801,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove494)]⟩,
     ⟨(blockIndex 9), (blockIndex 221), ByShape.mark9, ByShape.mark221, ByShape.template90, [
       (EN.Certificate.SharedKeys.v26181,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove261),
       (EN.Certificate.SharedKeys.v29806,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove494)]⟩,
     ⟨(blockIndex 9), (blockIndex 222), ByShape.mark9, ByShape.mark222, ByShape.template90, [
       (EN.Certificate.SharedKeys.v26164,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove261),
       (EN.Certificate.SharedKeys.v29761,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove494)]⟩,
     ⟨(blockIndex 9), (blockIndex 223), ByShape.mark9, ByShape.mark223, ByShape.template90, [
       (EN.Certificate.SharedKeys.v26190,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove261),
       (EN.Certificate.SharedKeys.v29811,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove494)]⟩,
     ⟨(blockIndex 9), (blockIndex 224), ByShape.mark9, ByShape.mark224, ByShape.template90, [
       (EN.Certificate.SharedKeys.v26191,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove261),
       (EN.Certificate.SharedKeys.v29812,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove494)]⟩,
     ⟨(blockIndex 9), (blockIndex 225), ByShape.mark9, ByShape.mark225, ByShape.template90, [
       (EN.Certificate.SharedKeys.v26189,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove261),
       (EN.Certificate.SharedKeys.v29771,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove494)]⟩,
     ⟨(blockIndex 9), (blockIndex 226), ByShape.mark9, ByShape.mark226, ByShape.template90, [
       (EN.Certificate.SharedKeys.v26194,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove261),
       (EN.Certificate.SharedKeys.v29813,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove494)]⟩,
     ⟨(blockIndex 9), (blockIndex 227), ByShape.mark9, ByShape.mark227, ByShape.template90, [
       (EN.Certificate.SharedKeys.v26192,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove261),
       (EN.Certificate.SharedKeys.v29780,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove494)]⟩,
     ⟨(blockIndex 9), (blockIndex 228), ByShape.mark9, ByShape.mark228, ByShape.template90, [
       (EN.Certificate.SharedKeys.v26193,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove261),
       (EN.Certificate.SharedKeys.v29788,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove494)]⟩,
     ⟨(blockIndex 9), (blockIndex 246), ByShape.mark9, ByShape.mark246, ByShape.template93, [
       (EN.Certificate.SharedKeys.v26985,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove282),
       (EN.Certificate.SharedKeys.v29847,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove518)]⟩,
     ⟨(blockIndex 9), (blockIndex 248), ByShape.mark9, ByShape.mark248, ByShape.template93, [
       (EN.Certificate.SharedKeys.v26996,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove282),
       (EN.Certificate.SharedKeys.v29852,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove518)]⟩,
     ⟨(blockIndex 9), (blockIndex 249), ByShape.mark9, ByShape.mark249, ByShape.template93, [
       (EN.Certificate.SharedKeys.v26997,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove282),
       (EN.Certificate.SharedKeys.v29853,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove518)]⟩,
     ⟨(blockIndex 9), (blockIndex 250), ByShape.mark9, ByShape.mark250, ByShape.template93, [
       (EN.Certificate.SharedKeys.v26994,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove282),
       (EN.Certificate.SharedKeys.v29827,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove518)]⟩,
     ⟨(blockIndex 9), (blockIndex 253), ByShape.mark9, ByShape.mark253, ByShape.template93, [
       (EN.Certificate.SharedKeys.v26995,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove282),
       (EN.Certificate.SharedKeys.v29836,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove518)]⟩,
     ⟨(blockIndex 9), (blockIndex 255), ByShape.mark9, ByShape.mark255, ByShape.template94, [
       (EN.Certificate.SharedKeys.v27023,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove284),
       (EN.Certificate.SharedKeys.v29893,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove520)]⟩,
     ⟨(blockIndex 9), (blockIndex 257), ByShape.mark9, ByShape.mark257, ByShape.template94, [
       (EN.Certificate.SharedKeys.v27016,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove284),
       (EN.Certificate.SharedKeys.v29863,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove520)]⟩,
     ⟨(blockIndex 9), (blockIndex 258), ByShape.mark9, ByShape.mark258, ByShape.template94, [
       (EN.Certificate.SharedKeys.v27034,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove284),
       (EN.Certificate.SharedKeys.v29898,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove520)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block343.Representatives0736
end
end
end

/- ENReplay.Batches.ProofsBlock343.B0003 -/
section
section
section
namespace EN.Certificate.ReplayFlagActions.Block343.Representatives0768


open EN.Certificate.ReplayGluingRows.Block343

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 9), (blockIndex 259), ByShape.mark9, ByShape.mark259, ByShape.template94, [
      (EN.Certificate.SharedKeys.v27035,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove284),
      (EN.Certificate.SharedKeys.v29899,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove520)]⟩,
     ⟨(blockIndex 9), (blockIndex 260), ByShape.mark9, ByShape.mark260, ByShape.template94, [
       (EN.Certificate.SharedKeys.v27032,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove284),
       (EN.Certificate.SharedKeys.v29873,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove520)]⟩,
     ⟨(blockIndex 9), (blockIndex 263), ByShape.mark9, ByShape.mark263, ByShape.template94, [
       (EN.Certificate.SharedKeys.v27033,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove284),
       (EN.Certificate.SharedKeys.v29882,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove520)]⟩,
     ⟨(blockIndex 10), (blockIndex 10), ByShape.mark10, ByShape.mark10, ByShape.template23, [
       (EN.Certificate.SharedKeys.v02524,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 10), (blockIndex 11), ByShape.mark10, ByShape.mark11, ByShape.template24, [
       (EN.Certificate.SharedKeys.v05470,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove10)]⟩,
     ⟨(blockIndex 10), (blockIndex 12), ByShape.mark10, ByShape.mark12, ByShape.template23, [
       (EN.Certificate.SharedKeys.v02533,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 10), (blockIndex 13), ByShape.mark10, ByShape.mark13, ByShape.template24, [
       (EN.Certificate.SharedKeys.v05477,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove10)]⟩,
     ⟨(blockIndex 10), (blockIndex 16), ByShape.mark10, ByShape.mark16, ByShape.template25, [
       (EN.Certificate.SharedKeys.v02551,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 10), (blockIndex 17), ByShape.mark10, ByShape.mark17, ByShape.template26, [
       (EN.Certificate.SharedKeys.v05433,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove12)]⟩,
     ⟨(blockIndex 10), (blockIndex 18), ByShape.mark10, ByShape.mark18, ByShape.template25, [
       (EN.Certificate.SharedKeys.v02548,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove3)]⟩,
     ⟨(blockIndex 10), (blockIndex 19), ByShape.mark10, ByShape.mark19, ByShape.template26, [
       (EN.Certificate.SharedKeys.v05440,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove12)]⟩,
     ⟨(blockIndex 10), (blockIndex 25), ByShape.mark10, ByShape.mark25, ByShape.template25, [
       (EN.Certificate.SharedKeys.v02531,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 10), (blockIndex 26), ByShape.mark10, ByShape.mark26, ByShape.template26, [
       (EN.Certificate.SharedKeys.v05447,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove12)]⟩,
     ⟨(blockIndex 10), (blockIndex 27), ByShape.mark10, ByShape.mark27, ByShape.template27, [
       (EN.Certificate.SharedKeys.v07580,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 10), (blockIndex 28), ByShape.mark10, ByShape.mark28, ByShape.template27, [
       (EN.Certificate.SharedKeys.v07586,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 10), (blockIndex 29), ByShape.mark10, ByShape.mark29, ByShape.template27, [
       (EN.Certificate.SharedKeys.v07586,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove17)]⟩,
     ⟨(blockIndex 10), (blockIndex 30), ByShape.mark10, ByShape.mark30, ByShape.template27, [
       (EN.Certificate.SharedKeys.v07568,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 10), (blockIndex 31), ByShape.mark10, ByShape.mark31, ByShape.template27, [
       (EN.Certificate.SharedKeys.v07575,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 10), (blockIndex 32), ByShape.mark10, ByShape.mark32, ByShape.template27, [
       (EN.Certificate.SharedKeys.v07575,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove17)]⟩,
     ⟨(blockIndex 10), (blockIndex 33), ByShape.mark10, ByShape.mark33, ByShape.template27, [
       (EN.Certificate.SharedKeys.v07592,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 10), (blockIndex 52), ByShape.mark10, ByShape.mark52, ByShape.template31, [
       (EN.Certificate.SharedKeys.v09531,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 10), (blockIndex 54), ByShape.mark10, ByShape.mark54, ByShape.template31, [
       (EN.Certificate.SharedKeys.v09511,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 10), (blockIndex 55), ByShape.mark10, ByShape.mark55, ByShape.template31, [
       (EN.Certificate.SharedKeys.v09517,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 10), (blockIndex 56), ByShape.mark10, ByShape.mark56, ByShape.template31, [
       (EN.Certificate.SharedKeys.v09524,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 10), (blockIndex 59), ByShape.mark10, ByShape.mark59, ByShape.template32, [
       (EN.Certificate.SharedKeys.v10325,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 10), (blockIndex 61), ByShape.mark10, ByShape.mark61, ByShape.template32, [
       (EN.Certificate.SharedKeys.v10292,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 10), (blockIndex 62), ByShape.mark10, ByShape.mark62, ByShape.template32, [
       (EN.Certificate.SharedKeys.v10358,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 10), (blockIndex 63), ByShape.mark10, ByShape.mark63, ByShape.template32, [
       (EN.Certificate.SharedKeys.v10372,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 10), (blockIndex 64), ByShape.mark10, ByShape.mark64, ByShape.template32, [
       (EN.Certificate.SharedKeys.v10365,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 10), (blockIndex 69), ByShape.mark10, ByShape.mark69, ByShape.template33, [
       (EN.Certificate.SharedKeys.v02547,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove3)]⟩,
     ⟨(blockIndex 10), (blockIndex 70), ByShape.mark10, ByShape.mark70, ByShape.template34, [
       (EN.Certificate.SharedKeys.v05487,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove29)]⟩,
     ⟨(blockIndex 10), (blockIndex 71), ByShape.mark10, ByShape.mark71, ByShape.template33, [
       (EN.Certificate.SharedKeys.v02522,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove3)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block343.Representatives0768
end

section
namespace EN.Certificate.ReplayFlagActions.Block343.Representatives0800


open EN.Certificate.ReplayGluingRows.Block343

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 10), (blockIndex 72), ByShape.mark10, ByShape.mark72, ByShape.template34, [
      (EN.Certificate.SharedKeys.v05481,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 10), (blockIndex 73), ByShape.mark10, ByShape.mark73, ByShape.template33, [
       (EN.Certificate.SharedKeys.v02534,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 10), (blockIndex 74), ByShape.mark10, ByShape.mark74, ByShape.template34, [
       (EN.Certificate.SharedKeys.v05474,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 10), (blockIndex 78), ByShape.mark10, ByShape.mark78, ByShape.template35, [
       (EN.Certificate.SharedKeys.v09533,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 10), (blockIndex 79), ByShape.mark10, ByShape.mark79, ByShape.template35, [
       (EN.Certificate.SharedKeys.v09566,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 10), (blockIndex 80), ByShape.mark10, ByShape.mark80, ByShape.template35, [
       (EN.Certificate.SharedKeys.v09592,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 10), (blockIndex 81), ByShape.mark10, ByShape.mark81, ByShape.template35, [
       (EN.Certificate.SharedKeys.v09606,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 10), (blockIndex 82), ByShape.mark10, ByShape.mark82, ByShape.template35, [
       (EN.Certificate.SharedKeys.v09611,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove31)]⟩,
     ⟨(blockIndex 10), (blockIndex 83), ByShape.mark10, ByShape.mark83, ByShape.template35, [
       (EN.Certificate.SharedKeys.v09572,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove31)]⟩,
     ⟨(blockIndex 10), (blockIndex 84), ByShape.mark10, ByShape.mark84, ByShape.template35, [
       (EN.Certificate.SharedKeys.v09598,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove31)]⟩,
     ⟨(blockIndex 10), (blockIndex 85), ByShape.mark10, ByShape.mark85, ByShape.template36, [
       (EN.Certificate.SharedKeys.v07584,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove34)]⟩,
     ⟨(blockIndex 10), (blockIndex 86), ByShape.mark10, ByShape.mark86, ByShape.template36, [
       (EN.Certificate.SharedKeys.v07620,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 10), (blockIndex 87), ByShape.mark10, ByShape.mark87, ByShape.template36, [
       (EN.Certificate.SharedKeys.v07598,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 10), (blockIndex 88), ByShape.mark10, ByShape.mark88, ByShape.template36, [
       (EN.Certificate.SharedKeys.v07574,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 10), (blockIndex 89), ByShape.mark10, ByShape.mark89, ByShape.template36, [
       (EN.Certificate.SharedKeys.v07604,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 10), (blockIndex 90), ByShape.mark10, ByShape.mark90, ByShape.template36, [
       (EN.Certificate.SharedKeys.v07610,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove34)]⟩,
     ⟨(blockIndex 10), (blockIndex 91), ByShape.mark10, ByShape.mark91, ByShape.template36, [
       (EN.Certificate.SharedKeys.v07614,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove35)]⟩,
     ⟨(blockIndex 10), (blockIndex 92), ByShape.mark10, ByShape.mark92, ByShape.template37, [
       (EN.Certificate.SharedKeys.v10324,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 10), (blockIndex 93), ByShape.mark10, ByShape.mark93, ByShape.template37, [
       (EN.Certificate.SharedKeys.v10338,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 10), (blockIndex 94), ByShape.mark10, ByShape.mark94, ByShape.template37, [
       (EN.Certificate.SharedKeys.v10331,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 10), (blockIndex 95), ByShape.mark10, ByShape.mark95, ByShape.template37, [
       (EN.Certificate.SharedKeys.v10312,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 10), (blockIndex 96), ByShape.mark10, ByShape.mark96, ByShape.template37, [
       (EN.Certificate.SharedKeys.v10317,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 10), (blockIndex 97), ByShape.mark10, ByShape.mark97, ByShape.template37, [
       (EN.Certificate.SharedKeys.v10286,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 10), (blockIndex 98), ByShape.mark10, ByShape.mark98, ByShape.template37, [
       (EN.Certificate.SharedKeys.v10352,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 10), (blockIndex 99), ByShape.mark10, ByShape.mark99, ByShape.template37, [
       (EN.Certificate.SharedKeys.v10345,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 10), (blockIndex 100), ByShape.mark10, ByShape.mark100, ByShape.template38, [
       (EN.Certificate.SharedKeys.v09550,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 10), (blockIndex 101), ByShape.mark10, ByShape.mark101, ByShape.template38, [
       (EN.Certificate.SharedKeys.v09563,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove38)]⟩,
     ⟨(blockIndex 10), (blockIndex 102), ByShape.mark10, ByShape.mark102, ByShape.template38, [
       (EN.Certificate.SharedKeys.v09537,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove38)]⟩,
     ⟨(blockIndex 10), (blockIndex 103), ByShape.mark10, ByShape.mark103, ByShape.template38, [
       (EN.Certificate.SharedKeys.v09570,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove38)]⟩,
     ⟨(blockIndex 10), (blockIndex 104), ByShape.mark10, ByShape.mark104, ByShape.template38, [
       (EN.Certificate.SharedKeys.v09516,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove38)]⟩,
     ⟨(blockIndex 10), (blockIndex 105), ByShape.mark10, ByShape.mark105, ByShape.template38, [
       (EN.Certificate.SharedKeys.v09544,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove38)]⟩,
     ⟨(blockIndex 10), (blockIndex 106), ByShape.mark10, ByShape.mark106, ByShape.template38, [
       (EN.Certificate.SharedKeys.v09556,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove38)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block343.Representatives0800
end

section
namespace EN.Certificate.ReplayFlagActions.Block343.Representatives0832


open EN.Certificate.ReplayGluingRows.Block343

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 10), (blockIndex 107), ByShape.mark10, ByShape.mark107, ByShape.template39, [
      (EN.Certificate.SharedKeys.v12772,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 10), (blockIndex 108), ByShape.mark10, ByShape.mark108, ByShape.template39, [
       (EN.Certificate.SharedKeys.v12805,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 10), (blockIndex 109), ByShape.mark10, ByShape.mark109, ByShape.template39, [
       (EN.Certificate.SharedKeys.v12772,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove41)]⟩,
     ⟨(blockIndex 10), (blockIndex 110), ByShape.mark10, ByShape.mark110, ByShape.template39, [
       (EN.Certificate.SharedKeys.v12799,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 10), (blockIndex 111), ByShape.mark10, ByShape.mark111, ByShape.template39, [
       (EN.Certificate.SharedKeys.v12809,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 10), (blockIndex 112), ByShape.mark10, ByShape.mark112, ByShape.template39, [
       (EN.Certificate.SharedKeys.v12763,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 10), (blockIndex 113), ByShape.mark10, ByShape.mark113, ByShape.template39, [
       (EN.Certificate.SharedKeys.v12763,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove43)]⟩,
     ⟨(blockIndex 10), (blockIndex 114), ByShape.mark10, ByShape.mark114, ByShape.template39, [
       (EN.Certificate.SharedKeys.v12815,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 10), (blockIndex 115), ByShape.mark10, ByShape.mark115, ByShape.template40, [
       (EN.Certificate.SharedKeys.v12771,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 10), (blockIndex 116), ByShape.mark10, ByShape.mark116, ByShape.template40, [
       (EN.Certificate.SharedKeys.v12778,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 10), (blockIndex 117), ByShape.mark10, ByShape.mark117, ByShape.template40, [
       (EN.Certificate.SharedKeys.v12751,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 10), (blockIndex 118), ByShape.mark10, ByShape.mark118, ByShape.template40, [
       (EN.Certificate.SharedKeys.v12764,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 10), (blockIndex 119), ByShape.mark10, ByShape.mark119, ByShape.template40, [
       (EN.Certificate.SharedKeys.v12757,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 10), (blockIndex 120), ByShape.mark10, ByShape.mark120, ByShape.template40, [
       (EN.Certificate.SharedKeys.v12781,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 10), (blockIndex 121), ByShape.mark10, ByShape.mark121, ByShape.template40, [
       (EN.Certificate.SharedKeys.v12794,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 10), (blockIndex 122), ByShape.mark10, ByShape.mark122, ByShape.template40, [
       (EN.Certificate.SharedKeys.v12786,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 10), (blockIndex 123), ByShape.mark10, ByShape.mark123, ByShape.template41, [
       (EN.Certificate.SharedKeys.v13537,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove49)]⟩,
     ⟨(blockIndex 10), (blockIndex 124), ByShape.mark10, ByShape.mark124, ByShape.template41, [
       (EN.Certificate.SharedKeys.v13543,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove49)]⟩,
     ⟨(blockIndex 10), (blockIndex 125), ByShape.mark10, ByShape.mark125, ByShape.template41, [
       (EN.Certificate.SharedKeys.v13490,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove48)]⟩,
     ⟨(blockIndex 10), (blockIndex 126), ByShape.mark10, ByShape.mark126, ByShape.template41, [
       (EN.Certificate.SharedKeys.v13524,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove49)]⟩,
     ⟨(blockIndex 10), (blockIndex 127), ByShape.mark10, ByShape.mark127, ByShape.template41, [
       (EN.Certificate.SharedKeys.v13531,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove49)]⟩,
     ⟨(blockIndex 10), (blockIndex 128), ByShape.mark10, ByShape.mark128, ByShape.template41, [
       (EN.Certificate.SharedKeys.v13470,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove49)]⟩,
     ⟨(blockIndex 10), (blockIndex 129), ByShape.mark10, ByShape.mark129, ByShape.template41, [
       (EN.Certificate.SharedKeys.v13564,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove49)]⟩,
     ⟨(blockIndex 10), (blockIndex 130), ByShape.mark10, ByShape.mark130, ByShape.template41, [
       (EN.Certificate.SharedKeys.v13557,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove49)]⟩,
     ⟨(blockIndex 10), (blockIndex 131), ByShape.mark10, ByShape.mark131, ByShape.template41, [
       (EN.Certificate.SharedKeys.v13550,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove49)]⟩,
     ⟨(blockIndex 10), (blockIndex 197), ByShape.mark10, ByShape.mark197, ByShape.template51, [
       (EN.Certificate.SharedKeys.v07618,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove72)]⟩,
     ⟨(blockIndex 10), (blockIndex 199), ByShape.mark10, ByShape.mark199, ByShape.template51, [
       (EN.Certificate.SharedKeys.v07624,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove74)]⟩,
     ⟨(blockIndex 10), (blockIndex 200), ByShape.mark10, ByShape.mark200, ByShape.template51, [
       (EN.Certificate.SharedKeys.v07589,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove75)]⟩,
     ⟨(blockIndex 10), (blockIndex 202), ByShape.mark10, ByShape.mark202, ByShape.template51, [
       (EN.Certificate.SharedKeys.v07617,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove74)]⟩,
     ⟨(blockIndex 10), (blockIndex 204), ByShape.mark10, ByShape.mark204, ByShape.template52, [
       (EN.Certificate.SharedKeys.v12776,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove76)]⟩,
     ⟨(blockIndex 10), (blockIndex 206), ByShape.mark10, ByShape.mark206, ByShape.template52, [
       (EN.Certificate.SharedKeys.v12824,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove78)]⟩,
     ⟨(blockIndex 10), (blockIndex 207), ByShape.mark10, ByShape.mark207, ByShape.template52, [
       (EN.Certificate.SharedKeys.v12820,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove78)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block343.Representatives0832
end

section
namespace EN.Certificate.ReplayFlagActions.Block343.Representatives0864


open EN.Certificate.ReplayGluingRows.Block343

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 10), (blockIndex 208), ByShape.mark10, ByShape.mark208, ByShape.template52, [
      (EN.Certificate.SharedKeys.v12808,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove79)]⟩,
     ⟨(blockIndex 10), (blockIndex 210), ByShape.mark10, ByShape.mark210, ByShape.template52, [
       (EN.Certificate.SharedKeys.v12775,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove78)]⟩,
     ⟨(blockIndex 10), (blockIndex 212), ByShape.mark10, ByShape.mark212, ByShape.template53, [
       (EN.Certificate.SharedKeys.v10335,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove80)]⟩,
     ⟨(blockIndex 10), (blockIndex 213), ByShape.mark10, ByShape.mark213, ByShape.template53, [
       (EN.Certificate.SharedKeys.v10407,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove81)]⟩,
     ⟨(blockIndex 10), (blockIndex 214), ByShape.mark10, ByShape.mark214, ByShape.template53, [
       (EN.Certificate.SharedKeys.v10401,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove80)]⟩,
     ⟨(blockIndex 10), (blockIndex 215), ByShape.mark10, ByShape.mark215, ByShape.template53, [
       (EN.Certificate.SharedKeys.v10368,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove80)]⟩,
     ⟨(blockIndex 10), (blockIndex 216), ByShape.mark10, ByShape.mark216, ByShape.template53, [
       (EN.Certificate.SharedKeys.v10382,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove80)]⟩,
     ⟨(blockIndex 10), (blockIndex 217), ByShape.mark10, ByShape.mark217, ByShape.template53, [
       (EN.Certificate.SharedKeys.v10348,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove81)]⟩,
     ⟨(blockIndex 10), (blockIndex 218), ByShape.mark10, ByShape.mark218, ByShape.template53, [
       (EN.Certificate.SharedKeys.v10302,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove80)]⟩,
     ⟨(blockIndex 10), (blockIndex 219), ByShape.mark10, ByShape.mark219, ByShape.template53, [
       (EN.Certificate.SharedKeys.v10393,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove81)]⟩,
     ⟨(blockIndex 10), (blockIndex 220), ByShape.mark10, ByShape.mark220, ByShape.template54, [
       (EN.Certificate.SharedKeys.v13540,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove83)]⟩,
     ⟨(blockIndex 10), (blockIndex 221), ByShape.mark10, ByShape.mark221, ByShape.template54, [
       (EN.Certificate.SharedKeys.v13595,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove82)]⟩,
     ⟨(blockIndex 10), (blockIndex 222), ByShape.mark10, ByShape.mark222, ByShape.template54, [
       (EN.Certificate.SharedKeys.v13581,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove82)]⟩,
     ⟨(blockIndex 10), (blockIndex 223), ByShape.mark10, ByShape.mark223, ByShape.template54, [
       (EN.Certificate.SharedKeys.v13569,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove82)]⟩,
     ⟨(blockIndex 10), (blockIndex 224), ByShape.mark10, ByShape.mark224, ByShape.template54, [
       (EN.Certificate.SharedKeys.v13529,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove82)]⟩,
     ⟨(blockIndex 10), (blockIndex 225), ByShape.mark10, ByShape.mark225, ByShape.template54, [
       (EN.Certificate.SharedKeys.v13475,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove82)]⟩,
     ⟨(blockIndex 10), (blockIndex 226), ByShape.mark10, ByShape.mark226, ByShape.template54, [
       (EN.Certificate.SharedKeys.v13575,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove83)]⟩,
     ⟨(blockIndex 10), (blockIndex 227), ByShape.mark10, ByShape.mark227, ByShape.template54, [
       (EN.Certificate.SharedKeys.v13493,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove83)]⟩,
     ⟨(blockIndex 10), (blockIndex 228), ByShape.mark10, ByShape.mark228, ByShape.template54, [
       (EN.Certificate.SharedKeys.v13588,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove82)]⟩,
     ⟨(blockIndex 10), (blockIndex 246), ByShape.mark10, ByShape.mark246, ByShape.template57, [
       (EN.Certificate.SharedKeys.v13593,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove88)]⟩,
     ⟨(blockIndex 10), (blockIndex 248), ByShape.mark10, ByShape.mark248, ByShape.template57, [
       (EN.Certificate.SharedKeys.v13619,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove88)]⟩,
     ⟨(blockIndex 10), (blockIndex 249), ByShape.mark10, ByShape.mark249, ByShape.template57, [
       (EN.Certificate.SharedKeys.v13560,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove89)]⟩,
     ⟨(blockIndex 10), (blockIndex 250), ByShape.mark10, ByShape.mark250, ByShape.template57, [
       (EN.Certificate.SharedKeys.v13612,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove88)]⟩,
     ⟨(blockIndex 10), (blockIndex 253), ByShape.mark10, ByShape.mark253, ByShape.template57, [
       (EN.Certificate.SharedKeys.v13513,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove88)]⟩,
     ⟨(blockIndex 10), (blockIndex 255), ByShape.mark10, ByShape.mark255, ByShape.template58, [
       (EN.Certificate.SharedKeys.v14647,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove91)]⟩,
     ⟨(blockIndex 10), (blockIndex 257), ByShape.mark10, ByShape.mark257, ByShape.template58, [
       (EN.Certificate.SharedKeys.v14625,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove90)]⟩,
     ⟨(blockIndex 10), (blockIndex 258), ByShape.mark10, ByShape.mark258, ByShape.template58, [
       (EN.Certificate.SharedKeys.v14637,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove91)]⟩,
     ⟨(blockIndex 10), (blockIndex 259), ByShape.mark10, ByShape.mark259, ByShape.template58, [
       (EN.Certificate.SharedKeys.v14641,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove93)]⟩,
     ⟨(blockIndex 10), (blockIndex 260), ByShape.mark10, ByShape.mark260, ByShape.template58, [
       (EN.Certificate.SharedKeys.v14619,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove91)]⟩,
     ⟨(blockIndex 10), (blockIndex 263), ByShape.mark10, ByShape.mark263, ByShape.template58, [
       (EN.Certificate.SharedKeys.v14629,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove95)]⟩,
     ⟨(blockIndex 11), (blockIndex 11), ByShape.mark11, ByShape.mark11, ByShape.template59, [
       (EN.Certificate.SharedKeys.v16343,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove98),
       (EN.Certificate.SharedKeys.v24555,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove332)]⟩,
     ⟨(blockIndex 11), (blockIndex 12), ByShape.mark11, ByShape.mark12, ByShape.template60, [
       (EN.Certificate.SharedKeys.v05477,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove10)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block343.Representatives0864
end

section
namespace EN.Certificate.ReplayFlagActions.Block343.Representatives0896


open EN.Certificate.ReplayGluingRows.Block343

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 11), (blockIndex 13), ByShape.mark11, ByShape.mark13, ByShape.template59, [
      (EN.Certificate.SharedKeys.v16344,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove98),
      (EN.Certificate.SharedKeys.v24556,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove332)]⟩,
     ⟨(blockIndex 11), (blockIndex 17), ByShape.mark11, ByShape.mark17, ByShape.template62, [
       (EN.Certificate.SharedKeys.v16899,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove100),
       (EN.Certificate.SharedKeys.v24860,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove335)]⟩,
     ⟨(blockIndex 11), (blockIndex 18), ByShape.mark11, ByShape.mark18, ByShape.template61, [
       (EN.Certificate.SharedKeys.v05432,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove11)]⟩,
     ⟨(blockIndex 11), (blockIndex 19), ByShape.mark11, ByShape.mark19, ByShape.template62, [
       (EN.Certificate.SharedKeys.v16900,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove101),
       (EN.Certificate.SharedKeys.v24861,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove336)]⟩,
     ⟨(blockIndex 11), (blockIndex 25), ByShape.mark11, ByShape.mark25, ByShape.template61, [
       (EN.Certificate.SharedKeys.v05475,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove11)]⟩,
     ⟨(blockIndex 11), (blockIndex 26), ByShape.mark11, ByShape.mark26, ByShape.template62, [
       (EN.Certificate.SharedKeys.v16902,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove101),
       (EN.Certificate.SharedKeys.v24863,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove336)]⟩,
     ⟨(blockIndex 11), (blockIndex 27), ByShape.mark11, ByShape.mark27, ByShape.template63, [
       (EN.Certificate.SharedKeys.v17114,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove102),
       (EN.Certificate.SharedKeys.v24899,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove338)]⟩,
     ⟨(blockIndex 11), (blockIndex 28), ByShape.mark11, ByShape.mark28, ByShape.template63, [
       (EN.Certificate.SharedKeys.v17120,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove102),
       (EN.Certificate.SharedKeys.v24912,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove338)]⟩,
     ⟨(blockIndex 11), (blockIndex 29), ByShape.mark11, ByShape.mark29, ByShape.template63, [
       (EN.Certificate.SharedKeys.v17120,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove103),
       (EN.Certificate.SharedKeys.v24891,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove338)]⟩,
     ⟨(blockIndex 11), (blockIndex 30), ByShape.mark11, ByShape.mark30, ByShape.template63, [
       (EN.Certificate.SharedKeys.v17128,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove102),
       (EN.Certificate.SharedKeys.v24921,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove338)]⟩,
     ⟨(blockIndex 11), (blockIndex 31), ByShape.mark11, ByShape.mark31, ByShape.template63, [
       (EN.Certificate.SharedKeys.v17129,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove102),
       (EN.Certificate.SharedKeys.v24922,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove338)]⟩,
     ⟨(blockIndex 11), (blockIndex 32), ByShape.mark11, ByShape.mark32, ByShape.template63, [
       (EN.Certificate.SharedKeys.v17129,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove103),
       (EN.Certificate.SharedKeys.v24917,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove338)]⟩,
     ⟨(blockIndex 11), (blockIndex 33), ByShape.mark11, ByShape.mark33, ByShape.template63, [
       (EN.Certificate.SharedKeys.v17130,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove102),
       (EN.Certificate.SharedKeys.v24924,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove338)]⟩,
     ⟨(blockIndex 11), (blockIndex 52), ByShape.mark11, ByShape.mark52, ByShape.template67, [
       (EN.Certificate.SharedKeys.v18615,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove120),
       (EN.Certificate.SharedKeys.v27293,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove349)]⟩,
     ⟨(blockIndex 11), (blockIndex 54), ByShape.mark11, ByShape.mark54, ByShape.template67, [
       (EN.Certificate.SharedKeys.v18624,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove120),
       (EN.Certificate.SharedKeys.v27296,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove348)]⟩,
     ⟨(blockIndex 11), (blockIndex 55), ByShape.mark11, ByShape.mark55, ByShape.template67, [
       (EN.Certificate.SharedKeys.v18626,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove120),
       (EN.Certificate.SharedKeys.v27298,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove348)]⟩,
     ⟨(blockIndex 11), (blockIndex 56), ByShape.mark11, ByShape.mark56, ByShape.template67, [
       (EN.Certificate.SharedKeys.v18625,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove120),
       (EN.Certificate.SharedKeys.v27297,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove348)]⟩,
     ⟨(blockIndex 11), (blockIndex 59), ByShape.mark11, ByShape.mark59, ByShape.template68, [
       (EN.Certificate.SharedKeys.v18718,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove122),
       (EN.Certificate.SharedKeys.v27315,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove352)]⟩,
     ⟨(blockIndex 11), (blockIndex 61), ByShape.mark11, ByShape.mark61, ByShape.template68, [
       (EN.Certificate.SharedKeys.v18712,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove122),
       (EN.Certificate.SharedKeys.v27307,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove352)]⟩,
     ⟨(blockIndex 11), (blockIndex 62), ByShape.mark11, ByShape.mark62, ByShape.template68, [
       (EN.Certificate.SharedKeys.v18727,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove122),
       (EN.Certificate.SharedKeys.v27332,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove352)]⟩,
     ⟨(blockIndex 11), (blockIndex 63), ByShape.mark11, ByShape.mark63, ByShape.template68, [
       (EN.Certificate.SharedKeys.v18729,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove122),
       (EN.Certificate.SharedKeys.v27333,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove352)]⟩,
     ⟨(blockIndex 11), (blockIndex 64), ByShape.mark11, ByShape.mark64, ByShape.template68, [
       (EN.Certificate.SharedKeys.v18728,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove122),
       (EN.Certificate.SharedKeys.v27326,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove352)]⟩,
     ⟨(blockIndex 11), (blockIndex 69), ByShape.mark11, ByShape.mark69, ByShape.template70, [
       (EN.Certificate.SharedKeys.v05430,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove11)]⟩,
     ⟨(blockIndex 11), (blockIndex 70), ByShape.mark11, ByShape.mark70, ByShape.template69, [
       (EN.Certificate.SharedKeys.v17983,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove137),
       (EN.Certificate.SharedKeys.v27457,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove364)]⟩,
     ⟨(blockIndex 11), (blockIndex 71), ByShape.mark11, ByShape.mark71, ByShape.template70, [
       (EN.Certificate.SharedKeys.v05468,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove11)]⟩,
     ⟨(blockIndex 11), (blockIndex 72), ByShape.mark11, ByShape.mark72, ByShape.template69, [
       (EN.Certificate.SharedKeys.v17989,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove137),
       (EN.Certificate.SharedKeys.v27461,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove364)]⟩,
     ⟨(blockIndex 11), (blockIndex 74), ByShape.mark11, ByShape.mark74, ByShape.template69, [
       (EN.Certificate.SharedKeys.v17990,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove137),
       (EN.Certificate.SharedKeys.v27462,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove365)]⟩,
     ⟨(blockIndex 11), (blockIndex 78), ByShape.mark11, ByShape.mark78, ByShape.template71, [
       (EN.Certificate.SharedKeys.v18222,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove139),
       (EN.Certificate.SharedKeys.v27522,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove366)]⟩,
     ⟨(blockIndex 11), (blockIndex 79), ByShape.mark11, ByShape.mark79, ByShape.template71, [
       (EN.Certificate.SharedKeys.v18229,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove139),
       (EN.Certificate.SharedKeys.v27535,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove366)]⟩,
     ⟨(blockIndex 11), (blockIndex 80), ByShape.mark11, ByShape.mark80, ByShape.template71, [
       (EN.Certificate.SharedKeys.v18235,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove139),
       (EN.Certificate.SharedKeys.v27514,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove366)]⟩,
     ⟨(blockIndex 11), (blockIndex 81), ByShape.mark11, ByShape.mark81, ByShape.template71, [
       (EN.Certificate.SharedKeys.v18249,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove139),
       (EN.Certificate.SharedKeys.v27540,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove366)]⟩,
     ⟨(blockIndex 11), (blockIndex 82), ByShape.mark11, ByShape.mark82, ByShape.template71, [
       (EN.Certificate.SharedKeys.v18250,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove139),
       (EN.Certificate.SharedKeys.v27541,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove366)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block343.Representatives0896
end

section
namespace EN.Certificate.ReplayFlagActions.Block343.Representatives0928


open EN.Certificate.ReplayGluingRows.Block343

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 11), (blockIndex 83), ByShape.mark11, ByShape.mark83, ByShape.template71, [
      (EN.Certificate.SharedKeys.v18244,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove139),
      (EN.Certificate.SharedKeys.v27544,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove366)]⟩,
     ⟨(blockIndex 11), (blockIndex 84), ByShape.mark11, ByShape.mark84, ByShape.template71, [
       (EN.Certificate.SharedKeys.v18247,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove139),
       (EN.Certificate.SharedKeys.v27542,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove366)]⟩,
     ⟨(blockIndex 11), (blockIndex 85), ByShape.mark11, ByShape.mark85, ByShape.template72, [
       (EN.Certificate.SharedKeys.v18965,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove142),
       (EN.Certificate.SharedKeys.v27761,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove368)]⟩,
     ⟨(blockIndex 11), (blockIndex 86), ByShape.mark11, ByShape.mark86, ByShape.template72, [
       (EN.Certificate.SharedKeys.v18970,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove142),
       (EN.Certificate.SharedKeys.v27769,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove369)]⟩,
     ⟨(blockIndex 11), (blockIndex 87), ByShape.mark11, ByShape.mark87, ByShape.template72, [
       (EN.Certificate.SharedKeys.v18977,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove142),
       (EN.Certificate.SharedKeys.v27766,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove369)]⟩,
     ⟨(blockIndex 11), (blockIndex 88), ByShape.mark11, ByShape.mark88, ByShape.template72, [
       (EN.Certificate.SharedKeys.v18979,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove142),
       (EN.Certificate.SharedKeys.v27767,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove369)]⟩,
     ⟨(blockIndex 11), (blockIndex 89), ByShape.mark11, ByShape.mark89, ByShape.template72, [
       (EN.Certificate.SharedKeys.v18978,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove142),
       (EN.Certificate.SharedKeys.v27758,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove369)]⟩,
     ⟨(blockIndex 11), (blockIndex 90), ByShape.mark11, ByShape.mark90, ByShape.template72, [
       (EN.Certificate.SharedKeys.v18980,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove142),
       (EN.Certificate.SharedKeys.v27771,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove369)]⟩,
     ⟨(blockIndex 11), (blockIndex 91), ByShape.mark11, ByShape.mark91, ByShape.template72, [
       (EN.Certificate.SharedKeys.v18981,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove142),
       (EN.Certificate.SharedKeys.v27770,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove369)]⟩,
     ⟨(blockIndex 11), (blockIndex 92), ByShape.mark11, ByShape.mark92, ByShape.template73, [
       (EN.Certificate.SharedKeys.v19103,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove144),
       (EN.Certificate.SharedKeys.v27827,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove370)]⟩,
     ⟨(blockIndex 11), (blockIndex 93), ByShape.mark11, ByShape.mark93, ByShape.template73, [
       (EN.Certificate.SharedKeys.v19118,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove144),
       (EN.Certificate.SharedKeys.v27842,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove370)]⟩,
     ⟨(blockIndex 11), (blockIndex 94), ByShape.mark11, ByShape.mark94, ByShape.template73, [
       (EN.Certificate.SharedKeys.v19111,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove144),
       (EN.Certificate.SharedKeys.v27818,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove370)]⟩,
     ⟨(blockIndex 11), (blockIndex 95), ByShape.mark11, ByShape.mark95, ByShape.template73, [
       (EN.Certificate.SharedKeys.v19133,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove144),
       (EN.Certificate.SharedKeys.v27853,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove370)]⟩,
     ⟨(blockIndex 11), (blockIndex 96), ByShape.mark11, ByShape.mark96, ByShape.template73, [
       (EN.Certificate.SharedKeys.v19134,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove144),
       (EN.Certificate.SharedKeys.v27854,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove370)]⟩,
     ⟨(blockIndex 11), (blockIndex 97), ByShape.mark11, ByShape.mark97, ByShape.template73, [
       (EN.Certificate.SharedKeys.v19129,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove144),
       (EN.Certificate.SharedKeys.v27848,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove370)]⟩,
     ⟨(blockIndex 11), (blockIndex 98), ByShape.mark11, ByShape.mark98, ByShape.template73, [
       (EN.Certificate.SharedKeys.v19136,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove144),
       (EN.Certificate.SharedKeys.v27857,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove370)]⟩,
     ⟨(blockIndex 11), (blockIndex 99), ByShape.mark11, ByShape.mark99, ByShape.template73, [
       (EN.Certificate.SharedKeys.v19135,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove144),
       (EN.Certificate.SharedKeys.v27855,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove370)]⟩,
     ⟨(blockIndex 11), (blockIndex 100), ByShape.mark11, ByShape.mark100, ByShape.template74, [
       (EN.Certificate.SharedKeys.v22148,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove157),
       (EN.Certificate.SharedKeys.v28439,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove381)]⟩,
     ⟨(blockIndex 11), (blockIndex 101), ByShape.mark11, ByShape.mark101, ByShape.template74, [
       (EN.Certificate.SharedKeys.v22155,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove157),
       (EN.Certificate.SharedKeys.v28447,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove381)]⟩,
     ⟨(blockIndex 11), (blockIndex 102), ByShape.mark11, ByShape.mark102, ByShape.template74, [
       (EN.Certificate.SharedKeys.v22166,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove157),
       (EN.Certificate.SharedKeys.v28472,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove381)]⟩,
     ⟨(blockIndex 11), (blockIndex 103), ByShape.mark11, ByShape.mark103, ByShape.template74, [
       (EN.Certificate.SharedKeys.v22167,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove157),
       (EN.Certificate.SharedKeys.v28473,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove381)]⟩,
     ⟨(blockIndex 11), (blockIndex 104), ByShape.mark11, ByShape.mark104, ByShape.template74, [
       (EN.Certificate.SharedKeys.v22168,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove157),
       (EN.Certificate.SharedKeys.v28474,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove381)]⟩,
     ⟨(blockIndex 11), (blockIndex 105), ByShape.mark11, ByShape.mark105, ByShape.template74, [
       (EN.Certificate.SharedKeys.v22169,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove157),
       (EN.Certificate.SharedKeys.v28460,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove381)]⟩,
     ⟨(blockIndex 11), (blockIndex 106), ByShape.mark11, ByShape.mark106, ByShape.template74, [
       (EN.Certificate.SharedKeys.v22170,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove157),
       (EN.Certificate.SharedKeys.v28465,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove381)]⟩,
     ⟨(blockIndex 11), (blockIndex 107), ByShape.mark11, ByShape.mark107, ByShape.template75, [
       (EN.Certificate.SharedKeys.v22330,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove158),
       (EN.Certificate.SharedKeys.v28494,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove382)]⟩,
     ⟨(blockIndex 11), (blockIndex 108), ByShape.mark11, ByShape.mark108, ByShape.template75, [
       (EN.Certificate.SharedKeys.v22337,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove158),
       (EN.Certificate.SharedKeys.v28502,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove382)]⟩,
     ⟨(blockIndex 11), (blockIndex 109), ByShape.mark11, ByShape.mark109, ByShape.template75, [
       (EN.Certificate.SharedKeys.v22330,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove159),
       (EN.Certificate.SharedKeys.v28485,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove382)]⟩,
     ⟨(blockIndex 11), (blockIndex 110), ByShape.mark11, ByShape.mark110, ByShape.template75, [
       (EN.Certificate.SharedKeys.v22346,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove158),
       (EN.Certificate.SharedKeys.v28527,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove382)]⟩,
     ⟨(blockIndex 11), (blockIndex 111), ByShape.mark11, ByShape.mark111, ByShape.template75, [
       (EN.Certificate.SharedKeys.v22347,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove158),
       (EN.Certificate.SharedKeys.v28528,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove382)]⟩,
     ⟨(blockIndex 11), (blockIndex 112), ByShape.mark11, ByShape.mark112, ByShape.template75, [
       (EN.Certificate.SharedKeys.v22348,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove158),
       (EN.Certificate.SharedKeys.v28529,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove382)]⟩,
     ⟨(blockIndex 11), (blockIndex 113), ByShape.mark11, ByShape.mark113, ByShape.template75, [
       (EN.Certificate.SharedKeys.v22348,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove159),
       (EN.Certificate.SharedKeys.v28515,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove382)]⟩,
     ⟨(blockIndex 11), (blockIndex 114), ByShape.mark11, ByShape.mark114, ByShape.template75, [
       (EN.Certificate.SharedKeys.v22349,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove158),
       (EN.Certificate.SharedKeys.v28520,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove382)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block343.Representatives0928
end

section
namespace EN.Certificate.ReplayFlagActions.Block343.Representatives0960


open EN.Certificate.ReplayGluingRows.Block343

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 11), (blockIndex 115), ByShape.mark11, ByShape.mark115, ByShape.template76, [
      (EN.Certificate.SharedKeys.v22888,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove168),
      (EN.Certificate.SharedKeys.v29089,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove386)]⟩,
     ⟨(blockIndex 11), (blockIndex 116), ByShape.mark11, ByShape.mark116, ByShape.template76, [
       (EN.Certificate.SharedKeys.v22894,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove168),
       (EN.Certificate.SharedKeys.v29098,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove386)]⟩,
     ⟨(blockIndex 11), (blockIndex 117), ByShape.mark11, ByShape.mark117, ByShape.template76, [
       (EN.Certificate.SharedKeys.v22903,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove168),
       (EN.Certificate.SharedKeys.v29131,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove386)]⟩,
     ⟨(blockIndex 11), (blockIndex 118), ByShape.mark11, ByShape.mark118, ByShape.template76, [
       (EN.Certificate.SharedKeys.v22905,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove168),
       (EN.Certificate.SharedKeys.v29132,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove386)]⟩,
     ⟨(blockIndex 11), (blockIndex 119), ByShape.mark11, ByShape.mark119, ByShape.template76, [
       (EN.Certificate.SharedKeys.v22904,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove168),
       (EN.Certificate.SharedKeys.v29113,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove386)]⟩,
     ⟨(blockIndex 11), (blockIndex 120), ByShape.mark11, ByShape.mark120, ByShape.template76, [
       (EN.Certificate.SharedKeys.v22907,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove168),
       (EN.Certificate.SharedKeys.v29133,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove386)]⟩,
     ⟨(blockIndex 11), (blockIndex 121), ByShape.mark11, ByShape.mark121, ByShape.template76, [
       (EN.Certificate.SharedKeys.v22906,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove168),
       (EN.Certificate.SharedKeys.v29119,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove386)]⟩,
     ⟨(blockIndex 11), (blockIndex 122), ByShape.mark11, ByShape.mark122, ByShape.template76, [
       (EN.Certificate.SharedKeys.v22908,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove168),
       (EN.Certificate.SharedKeys.v29124,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove386)]⟩,
     ⟨(blockIndex 11), (blockIndex 123), ByShape.mark11, ByShape.mark123, ByShape.template77, [
       (EN.Certificate.SharedKeys.v22969,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v29155,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove387)]⟩,
     ⟨(blockIndex 11), (blockIndex 124), ByShape.mark11, ByShape.mark124, ByShape.template77, [
       (EN.Certificate.SharedKeys.v22977,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v29164,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove387)]⟩,
     ⟨(blockIndex 11), (blockIndex 125), ByShape.mark11, ByShape.mark125, ByShape.template77, [
       (EN.Certificate.SharedKeys.v22960,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v29145,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove387)]⟩,
     ⟨(blockIndex 11), (blockIndex 126), ByShape.mark11, ByShape.mark126, ByShape.template77, [
       (EN.Certificate.SharedKeys.v22995,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v29197,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove387)]⟩,
     ⟨(blockIndex 11), (blockIndex 127), ByShape.mark11, ByShape.mark127, ByShape.template77, [
       (EN.Certificate.SharedKeys.v22996,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v29198,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove387)]⟩,
     ⟨(blockIndex 11), (blockIndex 128), ByShape.mark11, ByShape.mark128, ByShape.template77, [
       (EN.Certificate.SharedKeys.v22990,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v29179,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove387)]⟩,
     ⟨(blockIndex 11), (blockIndex 129), ByShape.mark11, ByShape.mark129, ByShape.template77, [
       (EN.Certificate.SharedKeys.v22999,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v29199,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove387)]⟩,
     ⟨(blockIndex 11), (blockIndex 130), ByShape.mark11, ByShape.mark130, ByShape.template77, [
       (EN.Certificate.SharedKeys.v22997,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v29185,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove387)]⟩,
     ⟨(blockIndex 11), (blockIndex 131), ByShape.mark11, ByShape.mark131, ByShape.template77, [
       (EN.Certificate.SharedKeys.v22998,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v29190,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove387)]⟩,
     ⟨(blockIndex 11), (blockIndex 197), ByShape.mark11, ByShape.mark197, ByShape.template87, [
       (EN.Certificate.SharedKeys.v24634,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove253),
       (EN.Certificate.SharedKeys.v29666,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove477)]⟩,
     ⟨(blockIndex 11), (blockIndex 199), ByShape.mark11, ByShape.mark199, ByShape.template87, [
       (EN.Certificate.SharedKeys.v24647,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove253),
       (EN.Certificate.SharedKeys.v29673,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove477)]⟩,
     ⟨(blockIndex 11), (blockIndex 200), ByShape.mark11, ByShape.mark200, ByShape.template87, [
       (EN.Certificate.SharedKeys.v24640,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove254),
       (EN.Certificate.SharedKeys.v29674,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove477)]⟩,
     ⟨(blockIndex 11), (blockIndex 202), ByShape.mark11, ByShape.mark202, ByShape.template87, [
       (EN.Certificate.SharedKeys.v24644,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove253),
       (EN.Certificate.SharedKeys.v29666,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove479)]⟩,
     ⟨(blockIndex 11), (blockIndex 204), ByShape.mark11, ByShape.mark204, ByShape.template88, [
       (EN.Certificate.SharedKeys.v25675,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove255),
       (EN.Certificate.SharedKeys.v29688,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove481)]⟩,
     ⟨(blockIndex 11), (blockIndex 206), ByShape.mark11, ByShape.mark206, ByShape.template88, [
       (EN.Certificate.SharedKeys.v25681,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove255),
       (EN.Certificate.SharedKeys.v29680,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove481)]⟩,
     ⟨(blockIndex 11), (blockIndex 207), ByShape.mark11, ByShape.mark207, ByShape.template88, [
       (EN.Certificate.SharedKeys.v25694,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove255),
       (EN.Certificate.SharedKeys.v29695,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove481)]⟩,
     ⟨(blockIndex 11), (blockIndex 208), ByShape.mark11, ByShape.mark208, ByShape.template88, [
       (EN.Certificate.SharedKeys.v25693,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove256),
       (EN.Certificate.SharedKeys.v29696,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove481)]⟩,
     ⟨(blockIndex 11), (blockIndex 210), ByShape.mark11, ByShape.mark210, ByShape.template88, [
       (EN.Certificate.SharedKeys.v25689,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove255),
       (EN.Certificate.SharedKeys.v29688,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove483)]⟩,
     ⟨(blockIndex 11), (blockIndex 212), ByShape.mark11, ByShape.mark212, ByShape.template89, [
       (EN.Certificate.SharedKeys.v26065,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove260),
       (EN.Certificate.SharedKeys.v29736,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove493)]⟩,
     ⟨(blockIndex 11), (blockIndex 213), ByShape.mark11, ByShape.mark213, ByShape.template89, [
       (EN.Certificate.SharedKeys.v26073,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove260),
       (EN.Certificate.SharedKeys.v29741,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove493)]⟩,
     ⟨(blockIndex 11), (blockIndex 214), ByShape.mark11, ByShape.mark214, ByShape.template89, [
       (EN.Certificate.SharedKeys.v26091,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove260),
       (EN.Certificate.SharedKeys.v29748,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove493)]⟩,
     ⟨(blockIndex 11), (blockIndex 215), ByShape.mark11, ByShape.mark215, ByShape.template89, [
       (EN.Certificate.SharedKeys.v26092,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove260),
       (EN.Certificate.SharedKeys.v29749,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove493)]⟩,
     ⟨(blockIndex 11), (blockIndex 216), ByShape.mark11, ByShape.mark216, ByShape.template89, [
       (EN.Certificate.SharedKeys.v26086,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove260),
       (EN.Certificate.SharedKeys.v29706,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove493)]⟩,
     ⟨(blockIndex 11), (blockIndex 217), ByShape.mark11, ByShape.mark217, ByShape.template89, [
       (EN.Certificate.SharedKeys.v26095,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove260),
       (EN.Certificate.SharedKeys.v29750,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove493)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block343.Representatives0960
end

section
namespace EN.Certificate.ReplayFlagActions.Block343.Representatives0992


open EN.Certificate.ReplayGluingRows.Block343

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 11), (blockIndex 218), ByShape.mark11, ByShape.mark218, ByShape.template89, [
      (EN.Certificate.SharedKeys.v26093,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove260),
      (EN.Certificate.SharedKeys.v29715,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove493)]⟩,
     ⟨(blockIndex 11), (blockIndex 219), ByShape.mark11, ByShape.mark219, ByShape.template89, [
       (EN.Certificate.SharedKeys.v26094,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove260),
       (EN.Certificate.SharedKeys.v29723,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove493)]⟩,
     ⟨(blockIndex 11), (blockIndex 220), ByShape.mark11, ByShape.mark220, ByShape.template90, [
       (EN.Certificate.SharedKeys.v26175,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove261),
       (EN.Certificate.SharedKeys.v29802,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove494)]⟩,
     ⟨(blockIndex 11), (blockIndex 221), ByShape.mark11, ByShape.mark221, ByShape.template90, [
       (EN.Certificate.SharedKeys.v26183,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove261),
       (EN.Certificate.SharedKeys.v29807,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove494)]⟩,
     ⟨(blockIndex 11), (blockIndex 222), ByShape.mark11, ByShape.mark222, ByShape.template90, [
       (EN.Certificate.SharedKeys.v26166,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove261),
       (EN.Certificate.SharedKeys.v29762,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove494)]⟩,
     ⟨(blockIndex 11), (blockIndex 223), ByShape.mark11, ByShape.mark223, ByShape.template90, [
       (EN.Certificate.SharedKeys.v26201,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove261),
       (EN.Certificate.SharedKeys.v29814,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove494)]⟩,
     ⟨(blockIndex 11), (blockIndex 224), ByShape.mark11, ByShape.mark224, ByShape.template90, [
       (EN.Certificate.SharedKeys.v26202,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove261),
       (EN.Certificate.SharedKeys.v29815,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove494)]⟩,
     ⟨(blockIndex 11), (blockIndex 225), ByShape.mark11, ByShape.mark225, ByShape.template90, [
       (EN.Certificate.SharedKeys.v26196,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove261),
       (EN.Certificate.SharedKeys.v29772,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove494)]⟩,
     ⟨(blockIndex 11), (blockIndex 226), ByShape.mark11, ByShape.mark226, ByShape.template90, [
       (EN.Certificate.SharedKeys.v26205,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove261),
       (EN.Certificate.SharedKeys.v29816,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove494)]⟩,
     ⟨(blockIndex 11), (blockIndex 227), ByShape.mark11, ByShape.mark227, ByShape.template90, [
       (EN.Certificate.SharedKeys.v26203,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove261),
       (EN.Certificate.SharedKeys.v29781,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove494)]⟩,
     ⟨(blockIndex 11), (blockIndex 228), ByShape.mark11, ByShape.mark228, ByShape.template90, [
       (EN.Certificate.SharedKeys.v26204,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove261),
       (EN.Certificate.SharedKeys.v29789,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0003.maskMove494)]⟩,
     ⟨(blockIndex 11), (blockIndex 246), ByShape.mark11, ByShape.mark246, ByShape.template93, [
       (EN.Certificate.SharedKeys.v26990,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove282),
       (EN.Certificate.SharedKeys.v29848,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove518)]⟩,
     ⟨(blockIndex 11), (blockIndex 248), ByShape.mark11, ByShape.mark248, ByShape.template93, [
       (EN.Certificate.SharedKeys.v27010,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove282),
       (EN.Certificate.SharedKeys.v29854,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove518)]⟩,
     ⟨(blockIndex 11), (blockIndex 249), ByShape.mark11, ByShape.mark249, ByShape.template93, [
       (EN.Certificate.SharedKeys.v27011,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove282),
       (EN.Certificate.SharedKeys.v29855,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove518)]⟩,
     ⟨(blockIndex 11), (blockIndex 250), ByShape.mark11, ByShape.mark250, ByShape.template93, [
       (EN.Certificate.SharedKeys.v27002,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove282),
       (EN.Certificate.SharedKeys.v29828,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove518)]⟩,
     ⟨(blockIndex 11), (blockIndex 253), ByShape.mark11, ByShape.mark253, ByShape.template93, [
       (EN.Certificate.SharedKeys.v27007,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove282),
       (EN.Certificate.SharedKeys.v29837,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove518)]⟩,
     ⟨(blockIndex 11), (blockIndex 255), ByShape.mark11, ByShape.mark255, ByShape.template94, [
       (EN.Certificate.SharedKeys.v27028,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove284),
       (EN.Certificate.SharedKeys.v29894,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove520)]⟩,
     ⟨(blockIndex 11), (blockIndex 257), ByShape.mark11, ByShape.mark257, ByShape.template94, [
       (EN.Certificate.SharedKeys.v27019,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove284),
       (EN.Certificate.SharedKeys.v29864,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove520)]⟩,
     ⟨(blockIndex 11), (blockIndex 258), ByShape.mark11, ByShape.mark258, ByShape.template94, [
       (EN.Certificate.SharedKeys.v27048,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove284),
       (EN.Certificate.SharedKeys.v29900,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove520)]⟩,
     ⟨(blockIndex 11), (blockIndex 259), ByShape.mark11, ByShape.mark259, ByShape.template94, [
       (EN.Certificate.SharedKeys.v27049,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove284),
       (EN.Certificate.SharedKeys.v29901,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove520)]⟩,
     ⟨(blockIndex 11), (blockIndex 260), ByShape.mark11, ByShape.mark260, ByShape.template94, [
       (EN.Certificate.SharedKeys.v27040,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove284),
       (EN.Certificate.SharedKeys.v29874,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove520)]⟩,
     ⟨(blockIndex 11), (blockIndex 263), ByShape.mark11, ByShape.mark263, ByShape.template94, [
       (EN.Certificate.SharedKeys.v27045,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove284),
       (EN.Certificate.SharedKeys.v29883,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0004.maskMove520)]⟩,
     ⟨(blockIndex 12), (blockIndex 12), ByShape.mark12, ByShape.mark12, ByShape.template23, [
       (EN.Certificate.SharedKeys.v02515,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 12), (blockIndex 13), ByShape.mark12, ByShape.mark13, ByShape.template24, [
       (EN.Certificate.SharedKeys.v05484,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove10)]⟩,
     ⟨(blockIndex 12), (blockIndex 14), ByShape.mark12, ByShape.mark14, ByShape.template23, [
       (EN.Certificate.SharedKeys.v02541,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 12), (blockIndex 15), ByShape.mark12, ByShape.mark15, ByShape.template24, [
       (EN.Certificate.SharedKeys.v05489,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove10)]⟩,
     ⟨(blockIndex 12), (blockIndex 18), ByShape.mark12, ByShape.mark18, ByShape.template25, [
       (EN.Certificate.SharedKeys.v02529,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove7)]⟩,
     ⟨(blockIndex 12), (blockIndex 19), ByShape.mark12, ByShape.mark19, ByShape.template26, [
       (EN.Certificate.SharedKeys.v05446,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 12), (blockIndex 25), ByShape.mark12, ByShape.mark25, ByShape.template25, [
       (EN.Certificate.SharedKeys.v02543,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 12), (blockIndex 26), ByShape.mark12, ByShape.mark26, ByShape.template26, [
       (EN.Certificate.SharedKeys.v05439,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 12), (blockIndex 27), ByShape.mark12, ByShape.mark27, ByShape.template27, [
       (EN.Certificate.SharedKeys.v07587,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 12), (blockIndex 28), ByShape.mark12, ByShape.mark28, ByShape.template27, [
       (EN.Certificate.SharedKeys.v07611,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove16)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block343.Representatives0992
end
end

section
section
namespace EN.Certificate.ReplayFlagActions.Block343.Representatives1024


open EN.Certificate.ReplayGluingRows.Block343

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 12), (blockIndex 29), ByShape.mark12, ByShape.mark29, ByShape.template27, [
      (EN.Certificate.SharedKeys.v07615,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 12), (blockIndex 30), ByShape.mark12, ByShape.mark30, ByShape.template27, [
       (EN.Certificate.SharedKeys.v07575,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 12), (blockIndex 31), ByShape.mark12, ByShape.mark31, ByShape.template27, [
       (EN.Certificate.SharedKeys.v07599,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 12), (blockIndex 32), ByShape.mark12, ByShape.mark32, ByShape.template27, [
       (EN.Certificate.SharedKeys.v07605,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 12), (blockIndex 33), ByShape.mark12, ByShape.mark33, ByShape.template27, [
       (EN.Certificate.SharedKeys.v07621,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 12), (blockIndex 35), ByShape.mark12, ByShape.mark35, ByShape.template29, [
       (EN.Certificate.SharedKeys.v05488,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 12), (blockIndex 40), ByShape.mark12, ByShape.mark40, ByShape.template28, [
       (EN.Certificate.SharedKeys.v02519,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 12), (blockIndex 41), ByShape.mark12, ByShape.mark41, ByShape.template29, [
       (EN.Certificate.SharedKeys.v05482,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 12), (blockIndex 45), ByShape.mark12, ByShape.mark45, ByShape.template30, [
       (EN.Certificate.SharedKeys.v07622,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 12), (blockIndex 46), ByShape.mark12, ByShape.mark46, ByShape.template30, [
       (EN.Certificate.SharedKeys.v07593,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 12), (blockIndex 47), ByShape.mark12, ByShape.mark47, ByShape.template30, [
       (EN.Certificate.SharedKeys.v07622,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 12), (blockIndex 48), ByShape.mark12, ByShape.mark48, ByShape.template30, [
       (EN.Certificate.SharedKeys.v07592,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 12), (blockIndex 49), ByShape.mark12, ByShape.mark49, ByShape.template30, [
       (EN.Certificate.SharedKeys.v07626,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 12), (blockIndex 50), ByShape.mark12, ByShape.mark50, ByShape.template30, [
       (EN.Certificate.SharedKeys.v07621,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 12), (blockIndex 51), ByShape.mark12, ByShape.mark51, ByShape.template30, [
       (EN.Certificate.SharedKeys.v07621,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove23)]⟩,
     ⟨(blockIndex 12), (blockIndex 52), ByShape.mark12, ByShape.mark52, ByShape.template31, [
       (EN.Certificate.SharedKeys.v09564,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 12), (blockIndex 53), ByShape.mark12, ByShape.mark53, ByShape.template31, [
       (EN.Certificate.SharedKeys.v09571,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 12), (blockIndex 54), ByShape.mark12, ByShape.mark54, ByShape.template31, [
       (EN.Certificate.SharedKeys.v09517,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 12), (blockIndex 55), ByShape.mark12, ByShape.mark55, ByShape.template31, [
       (EN.Certificate.SharedKeys.v09538,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 12), (blockIndex 56), ByShape.mark12, ByShape.mark56, ByShape.template31, [
       (EN.Certificate.SharedKeys.v09545,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 12), (blockIndex 57), ByShape.mark12, ByShape.mark57, ByShape.template31, [
       (EN.Certificate.SharedKeys.v09551,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 12), (blockIndex 58), ByShape.mark12, ByShape.mark58, ByShape.template31, [
       (EN.Certificate.SharedKeys.v09557,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 12), (blockIndex 59), ByShape.mark12, ByShape.mark59, ByShape.template32, [
       (EN.Certificate.SharedKeys.v10339,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 12), (blockIndex 60), ByShape.mark12, ByShape.mark60, ByShape.template32, [
       (EN.Certificate.SharedKeys.v10353,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove27)]⟩,
     ⟨(blockIndex 12), (blockIndex 61), ByShape.mark12, ByShape.mark61, ByShape.template32, [
       (EN.Certificate.SharedKeys.v10306,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 12), (blockIndex 62), ByShape.mark12, ByShape.mark62, ByShape.template32, [
       (EN.Certificate.SharedKeys.v10372,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 12), (blockIndex 63), ByShape.mark12, ByShape.mark63, ByShape.template32, [
       (EN.Certificate.SharedKeys.v10405,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 12), (blockIndex 64), ByShape.mark12, ByShape.mark64, ByShape.template32, [
       (EN.Certificate.SharedKeys.v10386,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 12), (blockIndex 65), ByShape.mark12, ByShape.mark65, ByShape.template32, [
       (EN.Certificate.SharedKeys.v10410,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 12), (blockIndex 66), ByShape.mark12, ByShape.mark66, ByShape.template32, [
       (EN.Certificate.SharedKeys.v10398,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove27)]⟩,
     ⟨(blockIndex 12), (blockIndex 69), ByShape.mark12, ByShape.mark69, ByShape.template33, [
       (EN.Certificate.SharedKeys.v02532,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove7)]⟩,
     ⟨(blockIndex 12), (blockIndex 70), ByShape.mark12, ByShape.mark70, ByShape.template34, [
       (EN.Certificate.SharedKeys.v05473,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove29)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block343.Representatives1024
end

section
namespace EN.Certificate.ReplayFlagActions.Block343.Representatives1056


open EN.Certificate.ReplayGluingRows.Block343

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 12), (blockIndex 71), ByShape.mark12, ByShape.mark71, ByShape.template33, [
      (EN.Certificate.SharedKeys.v02534,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 12), (blockIndex 72), ByShape.mark12, ByShape.mark72, ByShape.template34, [
       (EN.Certificate.SharedKeys.v05474,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 12), (blockIndex 78), ByShape.mark12, ByShape.mark78, ByShape.template35, [
       (EN.Certificate.SharedKeys.v09532,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove31)]⟩,
     ⟨(blockIndex 12), (blockIndex 79), ByShape.mark12, ByShape.mark79, ByShape.template35, [
       (EN.Certificate.SharedKeys.v09573,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 12), (blockIndex 80), ByShape.mark12, ByShape.mark80, ByShape.template35, [
       (EN.Certificate.SharedKeys.v09599,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 12), (blockIndex 81), ByShape.mark12, ByShape.mark81, ByShape.template35, [
       (EN.Certificate.SharedKeys.v09611,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove31)]⟩,
     ⟨(blockIndex 12), (blockIndex 82), ByShape.mark12, ByShape.mark82, ByShape.template35, [
       (EN.Certificate.SharedKeys.v09605,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove31)]⟩,
     ⟨(blockIndex 12), (blockIndex 83), ByShape.mark12, ByShape.mark83, ByShape.template35, [
       (EN.Certificate.SharedKeys.v09565,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove31)]⟩,
     ⟨(blockIndex 12), (blockIndex 84), ByShape.mark12, ByShape.mark84, ByShape.template35, [
       (EN.Certificate.SharedKeys.v09591,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove31)]⟩,
     ⟨(blockIndex 12), (blockIndex 85), ByShape.mark12, ByShape.mark85, ByShape.template36, [
       (EN.Certificate.SharedKeys.v07579,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove34)]⟩,
     ⟨(blockIndex 12), (blockIndex 86), ByShape.mark12, ByShape.mark86, ByShape.template36, [
       (EN.Certificate.SharedKeys.v07591,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 12), (blockIndex 87), ByShape.mark12, ByShape.mark87, ByShape.template36, [
       (EN.Certificate.SharedKeys.v07574,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 12), (blockIndex 88), ByShape.mark12, ByShape.mark88, ByShape.template36, [
       (EN.Certificate.SharedKeys.v07567,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 12), (blockIndex 89), ByShape.mark12, ByShape.mark89, ByShape.template36, [
       (EN.Certificate.SharedKeys.v07574,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove33)]⟩,
     ⟨(blockIndex 12), (blockIndex 90), ByShape.mark12, ByShape.mark90, ByShape.template36, [
       (EN.Certificate.SharedKeys.v07585,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 12), (blockIndex 91), ByShape.mark12, ByShape.mark91, ByShape.template36, [
       (EN.Certificate.SharedKeys.v07585,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove33)]⟩,
     ⟨(blockIndex 12), (blockIndex 92), ByShape.mark12, ByShape.mark92, ByShape.template37, [
       (EN.Certificate.SharedKeys.v10323,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 12), (blockIndex 93), ByShape.mark12, ByShape.mark93, ByShape.template37, [
       (EN.Certificate.SharedKeys.v10351,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 12), (blockIndex 94), ByShape.mark12, ByShape.mark94, ByShape.template37, [
       (EN.Certificate.SharedKeys.v10344,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 12), (blockIndex 95), ByShape.mark12, ByShape.mark95, ByShape.template37, [
       (EN.Certificate.SharedKeys.v10317,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 12), (blockIndex 96), ByShape.mark12, ByShape.mark96, ByShape.template37, [
       (EN.Certificate.SharedKeys.v10311,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 12), (blockIndex 97), ByShape.mark12, ByShape.mark97, ByShape.template37, [
       (EN.Certificate.SharedKeys.v10285,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 12), (blockIndex 98), ByShape.mark12, ByShape.mark98, ByShape.template37, [
       (EN.Certificate.SharedKeys.v10337,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 12), (blockIndex 99), ByShape.mark12, ByShape.mark99, ByShape.template37, [
       (EN.Certificate.SharedKeys.v10330,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 12), (blockIndex 100), ByShape.mark12, ByShape.mark100, ByShape.template38, [
       (EN.Certificate.SharedKeys.v09562,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 12), (blockIndex 101), ByShape.mark12, ByShape.mark101, ByShape.template38, [
       (EN.Certificate.SharedKeys.v09609,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 12), (blockIndex 102), ByShape.mark12, ByShape.mark102, ByShape.template38, [
       (EN.Certificate.SharedKeys.v09570,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove38)]⟩,
     ⟨(blockIndex 12), (blockIndex 103), ByShape.mark12, ByShape.mark103, ByShape.template38, [
       (EN.Certificate.SharedKeys.v09602,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 12), (blockIndex 104), ByShape.mark12, ByShape.mark104, ByShape.template38, [
       (EN.Certificate.SharedKeys.v09529,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 12), (blockIndex 105), ByShape.mark12, ByShape.mark105, ByShape.template38, [
       (EN.Certificate.SharedKeys.v09596,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove38)]⟩,
     ⟨(blockIndex 12), (blockIndex 106), ByShape.mark12, ByShape.mark106, ByShape.template38, [
       (EN.Certificate.SharedKeys.v09588,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 12), (blockIndex 107), ByShape.mark12, ByShape.mark107, ByShape.template39, [
       (EN.Certificate.SharedKeys.v12779,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove40)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block343.Representatives1056
end

section
namespace EN.Certificate.ReplayFlagActions.Block343.Representatives1088


open EN.Certificate.ReplayGluingRows.Block343

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 12), (blockIndex 108), ByShape.mark12, ByShape.mark108, ByShape.template39, [
      (EN.Certificate.SharedKeys.v12811,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 12), (blockIndex 109), ByShape.mark12, ByShape.mark109, ByShape.template39, [
       (EN.Certificate.SharedKeys.v12779,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove41)]⟩,
     ⟨(blockIndex 12), (blockIndex 110), ByShape.mark12, ByShape.mark110, ByShape.template39, [
       (EN.Certificate.SharedKeys.v12809,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 12), (blockIndex 111), ByShape.mark12, ByShape.mark111, ByShape.template39, [
       (EN.Certificate.SharedKeys.v12821,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 12), (blockIndex 112), ByShape.mark12, ByShape.mark112, ByShape.template39, [
       (EN.Certificate.SharedKeys.v12777,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 12), (blockIndex 113), ByShape.mark12, ByShape.mark113, ByShape.template39, [
       (EN.Certificate.SharedKeys.v12777,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove43)]⟩,
     ⟨(blockIndex 12), (blockIndex 114), ByShape.mark12, ByShape.mark114, ByShape.template39, [
       (EN.Certificate.SharedKeys.v12825,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 12), (blockIndex 115), ByShape.mark12, ByShape.mark115, ByShape.template40, [
       (EN.Certificate.SharedKeys.v12803,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 12), (blockIndex 116), ByShape.mark12, ByShape.mark116, ByShape.template40, [
       (EN.Certificate.SharedKeys.v12810,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 12), (blockIndex 117), ByShape.mark12, ByShape.mark117, ByShape.template40, [
       (EN.Certificate.SharedKeys.v12764,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 12), (blockIndex 118), ByShape.mark12, ByShape.mark118, ByShape.template40, [
       (EN.Certificate.SharedKeys.v12800,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 12), (blockIndex 119), ByShape.mark12, ByShape.mark119, ByShape.template40, [
       (EN.Certificate.SharedKeys.v12764,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove45)]⟩,
     ⟨(blockIndex 12), (blockIndex 120), ByShape.mark12, ByShape.mark120, ByShape.template40, [
       (EN.Certificate.SharedKeys.v12767,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 12), (blockIndex 121), ByShape.mark12, ByShape.mark121, ByShape.template40, [
       (EN.Certificate.SharedKeys.v12816,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 12), (blockIndex 122), ByShape.mark12, ByShape.mark122, ByShape.template40, [
       (EN.Certificate.SharedKeys.v12767,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 12), (blockIndex 123), ByShape.mark12, ByShape.mark123, ByShape.template41, [
       (EN.Certificate.SharedKeys.v13544,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove48)]⟩,
     ⟨(blockIndex 12), (blockIndex 124), ByShape.mark12, ByShape.mark124, ByShape.template41, [
       (EN.Certificate.SharedKeys.v13577,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove49)]⟩,
     ⟨(blockIndex 12), (blockIndex 125), ByShape.mark12, ByShape.mark125, ByShape.template41, [
       (EN.Certificate.SharedKeys.v13497,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove48)]⟩,
     ⟨(blockIndex 12), (blockIndex 126), ByShape.mark12, ByShape.mark126, ByShape.template41, [
       (EN.Certificate.SharedKeys.v13531,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove49)]⟩,
     ⟨(blockIndex 12), (blockIndex 127), ByShape.mark12, ByShape.mark127, ByShape.template41, [
       (EN.Certificate.SharedKeys.v13571,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove49)]⟩,
     ⟨(blockIndex 12), (blockIndex 128), ByShape.mark12, ByShape.mark128, ByShape.template41, [
       (EN.Certificate.SharedKeys.v13477,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove49)]⟩,
     ⟨(blockIndex 12), (blockIndex 129), ByShape.mark12, ByShape.mark129, ByShape.template41, [
       (EN.Certificate.SharedKeys.v13597,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove49)]⟩,
     ⟨(blockIndex 12), (blockIndex 130), ByShape.mark12, ByShape.mark130, ByShape.template41, [
       (EN.Certificate.SharedKeys.v13590,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove49)]⟩,
     ⟨(blockIndex 12), (blockIndex 131), ByShape.mark12, ByShape.mark131, ByShape.template41, [
       (EN.Certificate.SharedKeys.v13583,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove49)]⟩,
     ⟨(blockIndex 12), (blockIndex 132), ByShape.mark12, ByShape.mark132, ByShape.template42, [
       (EN.Certificate.SharedKeys.v02545,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 12), (blockIndex 133), ByShape.mark12, ByShape.mark133, ByShape.template43, [
       (EN.Certificate.SharedKeys.v05437,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove51)]⟩,
     ⟨(blockIndex 12), (blockIndex 137), ByShape.mark12, ByShape.mark137, ByShape.template43, [
       (EN.Certificate.SharedKeys.v05444,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove51)]⟩,
     ⟨(blockIndex 12), (blockIndex 143), ByShape.mark12, ByShape.mark143, ByShape.template44, [
       (EN.Certificate.SharedKeys.v09552,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove53)]⟩,
     ⟨(blockIndex 12), (blockIndex 144), ByShape.mark12, ByShape.mark144, ByShape.template44, [
       (EN.Certificate.SharedKeys.v09518,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove53)]⟩,
     ⟨(blockIndex 12), (blockIndex 145), ByShape.mark12, ByShape.mark145, ByShape.template44, [
       (EN.Certificate.SharedKeys.v09558,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove53)]⟩,
     ⟨(blockIndex 12), (blockIndex 146), ByShape.mark12, ByShape.mark146, ByShape.template44, [
       (EN.Certificate.SharedKeys.v09572,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove53)]⟩,
     ⟨(blockIndex 12), (blockIndex 147), ByShape.mark12, ByShape.mark147, ByShape.template44, [
       (EN.Certificate.SharedKeys.v09539,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove53)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block343.Representatives1088
end

section
namespace EN.Certificate.ReplayFlagActions.Block343.Representatives1120


open EN.Certificate.ReplayGluingRows.Block343

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 12), (blockIndex 148), ByShape.mark12, ByShape.mark148, ByShape.template44, [
      (EN.Certificate.SharedKeys.v09565,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove53)]⟩,
     ⟨(blockIndex 12), (blockIndex 149), ByShape.mark12, ByShape.mark149, ByShape.template44, [
       (EN.Certificate.SharedKeys.v09546,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove53)]⟩,
     ⟨(blockIndex 12), (blockIndex 150), ByShape.mark12, ByShape.mark150, ByShape.template45, [
       (EN.Certificate.SharedKeys.v09530,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove54)]⟩,
     ⟨(blockIndex 12), (blockIndex 151), ByShape.mark12, ByShape.mark151, ByShape.template45, [
       (EN.Certificate.SharedKeys.v09515,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove55)]⟩,
     ⟨(blockIndex 12), (blockIndex 152), ByShape.mark12, ByShape.mark152, ByShape.template45, [
       (EN.Certificate.SharedKeys.v09516,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove54)]⟩,
     ⟨(blockIndex 12), (blockIndex 153), ByShape.mark12, ByShape.mark153, ByShape.template45, [
       (EN.Certificate.SharedKeys.v09510,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove55)]⟩,
     ⟨(blockIndex 12), (blockIndex 154), ByShape.mark12, ByShape.mark154, ByShape.template45, [
       (EN.Certificate.SharedKeys.v09523,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove54)]⟩,
     ⟨(blockIndex 12), (blockIndex 155), ByShape.mark12, ByShape.mark155, ByShape.template45, [
       (EN.Certificate.SharedKeys.v09529,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove55)]⟩,
     ⟨(blockIndex 12), (blockIndex 156), ByShape.mark12, ByShape.mark156, ByShape.template45, [
       (EN.Certificate.SharedKeys.v09522,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove55)]⟩,
     ⟨(blockIndex 12), (blockIndex 157), ByShape.mark12, ByShape.mark157, ByShape.template46, [
       (EN.Certificate.SharedKeys.v12770,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove58)]⟩,
     ⟨(blockIndex 12), (blockIndex 158), ByShape.mark12, ByShape.mark158, ByShape.template46, [
       (EN.Certificate.SharedKeys.v12784,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove58)]⟩,
     ⟨(blockIndex 12), (blockIndex 159), ByShape.mark12, ByShape.mark159, ByShape.template46, [
       (EN.Certificate.SharedKeys.v12788,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove58)]⟩,
     ⟨(blockIndex 12), (blockIndex 160), ByShape.mark12, ByShape.mark160, ByShape.template46, [
       (EN.Certificate.SharedKeys.v12763,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove58)]⟩,
     ⟨(blockIndex 12), (blockIndex 161), ByShape.mark12, ByShape.mark161, ByShape.template46, [
       (EN.Certificate.SharedKeys.v12750,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove58)]⟩,
     ⟨(blockIndex 12), (blockIndex 162), ByShape.mark12, ByShape.mark162, ByShape.template46, [
       (EN.Certificate.SharedKeys.v12756,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove58)]⟩,
     ⟨(blockIndex 12), (blockIndex 163), ByShape.mark12, ByShape.mark163, ByShape.template46, [
       (EN.Certificate.SharedKeys.v12777,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove58)]⟩,
     ⟨(blockIndex 12), (blockIndex 164), ByShape.mark12, ByShape.mark164, ByShape.template46, [
       (EN.Certificate.SharedKeys.v12793,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove58)]⟩,
     ⟨(blockIndex 12), (blockIndex 165), ByShape.mark12, ByShape.mark165, ByShape.template47, [
       (EN.Certificate.SharedKeys.v07619,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove62)]⟩,
     ⟨(blockIndex 12), (blockIndex 166), ByShape.mark12, ByShape.mark166, ByShape.template47, [
       (EN.Certificate.SharedKeys.v07573,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove62)]⟩,
     ⟨(blockIndex 12), (blockIndex 167), ByShape.mark12, ByShape.mark167, ByShape.template47, [
       (EN.Certificate.SharedKeys.v07610,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove62)]⟩,
     ⟨(blockIndex 12), (blockIndex 168), ByShape.mark12, ByShape.mark168, ByShape.template47, [
       (EN.Certificate.SharedKeys.v07597,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove62)]⟩,
     ⟨(blockIndex 12), (blockIndex 169), ByShape.mark12, ByShape.mark169, ByShape.template47, [
       (EN.Certificate.SharedKeys.v07585,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 12), (blockIndex 170), ByShape.mark12, ByShape.mark170, ByShape.template47, [
       (EN.Certificate.SharedKeys.v07614,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove62)]⟩,
     ⟨(blockIndex 12), (blockIndex 171), ByShape.mark12, ByShape.mark171, ByShape.template47, [
       (EN.Certificate.SharedKeys.v07603,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove62)]⟩,
     ⟨(blockIndex 12), (blockIndex 172), ByShape.mark12, ByShape.mark172, ByShape.template48, [
       (EN.Certificate.SharedKeys.v10409,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 12), (blockIndex 173), ByShape.mark12, ByShape.mark173, ByShape.template48, [
       (EN.Certificate.SharedKeys.v10370,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 12), (blockIndex 174), ByShape.mark12, ByShape.mark174, ByShape.template48, [
       (EN.Certificate.SharedKeys.v10397,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove64)]⟩,
     ⟨(blockIndex 12), (blockIndex 175), ByShape.mark12, ByShape.mark175, ByShape.template48, [
       (EN.Certificate.SharedKeys.v10352,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove64)]⟩,
     ⟨(blockIndex 12), (blockIndex 176), ByShape.mark12, ByShape.mark176, ByShape.template48, [
       (EN.Certificate.SharedKeys.v10403,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 12), (blockIndex 177), ByShape.mark12, ByShape.mark177, ByShape.template48, [
       (EN.Certificate.SharedKeys.v10337,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 12), (blockIndex 178), ByShape.mark12, ByShape.mark178, ByShape.template48, [
       (EN.Certificate.SharedKeys.v10304,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 12), (blockIndex 179), ByShape.mark12, ByShape.mark179, ByShape.template48, [
       (EN.Certificate.SharedKeys.v10384,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove65)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block343.Representatives1120
end

section
namespace EN.Certificate.ReplayFlagActions.Block343.Representatives1152


open EN.Certificate.ReplayGluingRows.Block343

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 12), (blockIndex 180), ByShape.mark12, ByShape.mark180, ByShape.template49, [
      (EN.Certificate.SharedKeys.v12774,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove68)]⟩,
     ⟨(blockIndex 12), (blockIndex 181), ByShape.mark12, ByShape.mark181, ByShape.template49, [
       (EN.Certificate.SharedKeys.v12760,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove68)]⟩,
     ⟨(blockIndex 12), (blockIndex 182), ByShape.mark12, ByShape.mark182, ByShape.template49, [
       (EN.Certificate.SharedKeys.v12781,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove68)]⟩,
     ⟨(blockIndex 12), (blockIndex 183), ByShape.mark12, ByShape.mark183, ByShape.template49, [
       (EN.Certificate.SharedKeys.v12747,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove68)]⟩,
     ⟨(blockIndex 12), (blockIndex 184), ByShape.mark12, ByShape.mark184, ByShape.template49, [
       (EN.Certificate.SharedKeys.v12790,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove68)]⟩,
     ⟨(blockIndex 12), (blockIndex 185), ByShape.mark12, ByShape.mark185, ByShape.template49, [
       (EN.Certificate.SharedKeys.v12767,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove68)]⟩,
     ⟨(blockIndex 12), (blockIndex 186), ByShape.mark12, ByShape.mark186, ByShape.template49, [
       (EN.Certificate.SharedKeys.v12786,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove68)]⟩,
     ⟨(blockIndex 12), (blockIndex 187), ByShape.mark12, ByShape.mark187, ByShape.template49, [
       (EN.Certificate.SharedKeys.v12754,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove68)]⟩,
     ⟨(blockIndex 12), (blockIndex 188), ByShape.mark12, ByShape.mark188, ByShape.template50, [
       (EN.Certificate.SharedKeys.v13598,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 12), (blockIndex 189), ByShape.mark12, ByShape.mark189, ByShape.template50, [
       (EN.Certificate.SharedKeys.v13565,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 12), (blockIndex 190), ByShape.mark12, ByShape.mark190, ByShape.template50, [
       (EN.Certificate.SharedKeys.v13518,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 12), (blockIndex 191), ByShape.mark12, ByShape.mark191, ByShape.template50, [
       (EN.Certificate.SharedKeys.v13564,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 12), (blockIndex 192), ByShape.mark12, ByShape.mark192, ByShape.template50, [
       (EN.Certificate.SharedKeys.v13622,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 12), (blockIndex 193), ByShape.mark12, ByShape.mark193, ByShape.template50, [
       (EN.Certificate.SharedKeys.v13617,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 12), (blockIndex 194), ByShape.mark12, ByShape.mark194, ByShape.template50, [
       (EN.Certificate.SharedKeys.v13597,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 12), (blockIndex 195), ByShape.mark12, ByShape.mark195, ByShape.template50, [
       (EN.Certificate.SharedKeys.v13517,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 12), (blockIndex 196), ByShape.mark12, ByShape.mark196, ByShape.template50, [
       (EN.Certificate.SharedKeys.v13616,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 12), (blockIndex 197), ByShape.mark12, ByShape.mark197, ByShape.template51, [
       (EN.Certificate.SharedKeys.v07583,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove73)]⟩,
     ⟨(blockIndex 12), (blockIndex 198), ByShape.mark12, ByShape.mark198, ByShape.template51, [
       (EN.Certificate.SharedKeys.v07572,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove73)]⟩,
     ⟨(blockIndex 12), (blockIndex 199), ByShape.mark12, ByShape.mark199, ByShape.template51, [
       (EN.Certificate.SharedKeys.v07589,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove75)]⟩,
     ⟨(blockIndex 12), (blockIndex 200), ByShape.mark12, ByShape.mark200, ByShape.template51, [
       (EN.Certificate.SharedKeys.v07565,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove75)]⟩,
     ⟨(blockIndex 12), (blockIndex 201), ByShape.mark12, ByShape.mark201, ByShape.template51, [
       (EN.Certificate.SharedKeys.v07578,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove74)]⟩,
     ⟨(blockIndex 12), (blockIndex 202), ByShape.mark12, ByShape.mark202, ByShape.template51, [
       (EN.Certificate.SharedKeys.v07582,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove75)]⟩,
     ⟨(blockIndex 12), (blockIndex 203), ByShape.mark12, ByShape.mark203, ByShape.template51, [
       (EN.Certificate.SharedKeys.v07571,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove75)]⟩,
     ⟨(blockIndex 12), (blockIndex 204), ByShape.mark12, ByShape.mark204, ByShape.template52, [
       (EN.Certificate.SharedKeys.v12769,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove76)]⟩,
     ⟨(blockIndex 12), (blockIndex 205), ByShape.mark12, ByShape.mark205, ByShape.template52, [
       (EN.Certificate.SharedKeys.v12762,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove77)]⟩,
     ⟨(blockIndex 12), (blockIndex 206), ByShape.mark12, ByShape.mark206, ByShape.template52, [
       (EN.Certificate.SharedKeys.v12814,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove79)]⟩,
     ⟨(blockIndex 12), (blockIndex 207), ByShape.mark12, ByShape.mark207, ByShape.template52, [
       (EN.Certificate.SharedKeys.v12808,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove79)]⟩,
     ⟨(blockIndex 12), (blockIndex 208), ByShape.mark12, ByShape.mark208, ByShape.template52, [
       (EN.Certificate.SharedKeys.v12798,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove79)]⟩,
     ⟨(blockIndex 12), (blockIndex 209), ByShape.mark12, ByShape.mark209, ByShape.template52, [
       (EN.Certificate.SharedKeys.v12804,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove78)]⟩,
     ⟨(blockIndex 12), (blockIndex 210), ByShape.mark12, ByShape.mark210, ByShape.template52, [
       (EN.Certificate.SharedKeys.v12768,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove78)]⟩,
     ⟨(blockIndex 12), (blockIndex 211), ByShape.mark12, ByShape.mark211, ByShape.template52, [
       (EN.Certificate.SharedKeys.v12761,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove79)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block343.Representatives1152
end

section
namespace EN.Certificate.ReplayFlagActions.Block343.Representatives1184


open EN.Certificate.ReplayGluingRows.Block343

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 12), (blockIndex 212), ByShape.mark12, ByShape.mark212, ByShape.template53, [
      (EN.Certificate.SharedKeys.v10321,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove80)]⟩,
     ⟨(blockIndex 12), (blockIndex 213), ByShape.mark12, ByShape.mark213, ByShape.template53, [
       (EN.Certificate.SharedKeys.v10367,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove81)]⟩,
     ⟨(blockIndex 12), (blockIndex 214), ByShape.mark12, ByShape.mark214, ByShape.template53, [
       (EN.Certificate.SharedKeys.v10368,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove80)]⟩,
     ⟨(blockIndex 12), (blockIndex 215), ByShape.mark12, ByShape.mark215, ByShape.template53, [
       (EN.Certificate.SharedKeys.v10355,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove81)]⟩,
     ⟨(blockIndex 12), (blockIndex 216), ByShape.mark12, ByShape.mark216, ByShape.template53, [
       (EN.Certificate.SharedKeys.v10361,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove80)]⟩,
     ⟨(blockIndex 12), (blockIndex 217), ByShape.mark12, ByShape.mark217, ByShape.template53, [
       (EN.Certificate.SharedKeys.v10320,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove81)]⟩,
     ⟨(blockIndex 12), (blockIndex 218), ByShape.mark12, ByShape.mark218, ByShape.template53, [
       (EN.Certificate.SharedKeys.v10289,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove81)]⟩,
     ⟨(blockIndex 12), (blockIndex 219), ByShape.mark12, ByShape.mark219, ByShape.template53, [
       (EN.Certificate.SharedKeys.v10360,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove81)]⟩,
     ⟨(blockIndex 12), (blockIndex 220), ByShape.mark12, ByShape.mark220, ByShape.template54, [
       (EN.Certificate.SharedKeys.v13535,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove83)]⟩,
     ⟨(blockIndex 12), (blockIndex 221), ByShape.mark12, ByShape.mark221, ByShape.template54, [
       (EN.Certificate.SharedKeys.v13562,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove82)]⟩,
     ⟨(blockIndex 12), (blockIndex 222), ByShape.mark12, ByShape.mark222, ByShape.template54, [
       (EN.Certificate.SharedKeys.v13548,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove82)]⟩,
     ⟨(blockIndex 12), (blockIndex 223), ByShape.mark12, ByShape.mark223, ByShape.template54, [
       (EN.Certificate.SharedKeys.v13529,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove82)]⟩,
     ⟨(blockIndex 12), (blockIndex 224), ByShape.mark12, ByShape.mark224, ByShape.template54, [
       (EN.Certificate.SharedKeys.v13522,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove82)]⟩,
     ⟨(blockIndex 12), (blockIndex 225), ByShape.mark12, ByShape.mark225, ByShape.template54, [
       (EN.Certificate.SharedKeys.v13468,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove82)]⟩,
     ⟨(blockIndex 12), (blockIndex 226), ByShape.mark12, ByShape.mark226, ByShape.template54, [
       (EN.Certificate.SharedKeys.v13541,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove82)]⟩,
     ⟨(blockIndex 12), (blockIndex 227), ByShape.mark12, ByShape.mark227, ByShape.template54, [
       (EN.Certificate.SharedKeys.v13486,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove83)]⟩,
     ⟨(blockIndex 12), (blockIndex 228), ByShape.mark12, ByShape.mark228, ByShape.template54, [
       (EN.Certificate.SharedKeys.v13555,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove82)]⟩,
     ⟨(blockIndex 12), (blockIndex 229), ByShape.mark12, ByShape.mark229, ByShape.template55, [
       (EN.Certificate.SharedKeys.v10334,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove85)]⟩,
     ⟨(blockIndex 12), (blockIndex 230), ByShape.mark12, ByShape.mark230, ByShape.template55, [
       (EN.Certificate.SharedKeys.v10315,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove85)]⟩,
     ⟨(blockIndex 12), (blockIndex 231), ByShape.mark12, ByShape.mark231, ByShape.template55, [
       (EN.Certificate.SharedKeys.v10348,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove85)]⟩,
     ⟨(blockIndex 12), (blockIndex 232), ByShape.mark12, ByShape.mark232, ByShape.template55, [
       (EN.Certificate.SharedKeys.v10308,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove85)]⟩,
     ⟨(blockIndex 12), (blockIndex 233), ByShape.mark12, ByShape.mark233, ByShape.template55, [
       (EN.Certificate.SharedKeys.v10320,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove85)]⟩,
     ⟨(blockIndex 12), (blockIndex 234), ByShape.mark12, ByShape.mark234, ByShape.template55, [
       (EN.Certificate.SharedKeys.v10341,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove85)]⟩,
     ⟨(blockIndex 12), (blockIndex 235), ByShape.mark12, ByShape.mark235, ByShape.template55, [
       (EN.Certificate.SharedKeys.v10327,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove85)]⟩,
     ⟨(blockIndex 12), (blockIndex 236), ByShape.mark12, ByShape.mark236, ByShape.template55, [
       (EN.Certificate.SharedKeys.v10282,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove85)]⟩,
     ⟨(blockIndex 12), (blockIndex 237), ByShape.mark12, ByShape.mark237, ByShape.template56, [
       (EN.Certificate.SharedKeys.v13594,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove87)]⟩,
     ⟨(blockIndex 12), (blockIndex 238), ByShape.mark12, ByShape.mark238, ByShape.template56, [
       (EN.Certificate.SharedKeys.v13528,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove87)]⟩,
     ⟨(blockIndex 12), (blockIndex 239), ByShape.mark12, ByShape.mark239, ByShape.template56, [
       (EN.Certificate.SharedKeys.v13587,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove87)]⟩,
     ⟨(blockIndex 12), (blockIndex 240), ByShape.mark12, ByShape.mark240, ByShape.template56, [
       (EN.Certificate.SharedKeys.v13575,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove87)]⟩,
     ⟨(blockIndex 12), (blockIndex 241), ByShape.mark12, ByShape.mark241, ByShape.template56, [
       (EN.Certificate.SharedKeys.v13568,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove87)]⟩,
     ⟨(blockIndex 12), (blockIndex 242), ByShape.mark12, ByShape.mark242, ByShape.template56, [
       (EN.Certificate.SharedKeys.v13541,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove86)]⟩,
     ⟨(blockIndex 12), (blockIndex 243), ByShape.mark12, ByShape.mark243, ByShape.template56, [
       (EN.Certificate.SharedKeys.v13494,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove86)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block343.Representatives1184
end

section
namespace EN.Certificate.ReplayFlagActions.Block343.Representatives1216


open EN.Certificate.ReplayGluingRows.Block343

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 12), (blockIndex 244), ByShape.mark12, ByShape.mark244, ByShape.template56, [
      (EN.Certificate.SharedKeys.v13580,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove87)]⟩,
     ⟨(blockIndex 12), (blockIndex 245), ByShape.mark12, ByShape.mark245, ByShape.template56, [
       (EN.Certificate.SharedKeys.v13474,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove87)]⟩,
     ⟨(blockIndex 12), (blockIndex 246), ByShape.mark12, ByShape.mark246, ByShape.template57, [
       (EN.Certificate.SharedKeys.v13539,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove89)]⟩,
     ⟨(blockIndex 12), (blockIndex 247), ByShape.mark12, ByShape.mark247, ByShape.template57, [
       (EN.Certificate.SharedKeys.v13527,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove89)]⟩,
     ⟨(blockIndex 12), (blockIndex 248), ByShape.mark12, ByShape.mark248, ByShape.template57, [
       (EN.Certificate.SharedKeys.v13560,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove89)]⟩,
     ⟨(blockIndex 12), (blockIndex 249), ByShape.mark12, ByShape.mark249, ByShape.template57, [
       (EN.Certificate.SharedKeys.v13520,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove89)]⟩,
     ⟨(blockIndex 12), (blockIndex 250), ByShape.mark12, ByShape.mark250, ByShape.template57, [
       (EN.Certificate.SharedKeys.v13553,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove89)]⟩,
     ⟨(blockIndex 12), (blockIndex 251), ByShape.mark12, ByShape.mark251, ByShape.template57, [
       (EN.Certificate.SharedKeys.v13534,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove88)]⟩,
     ⟨(blockIndex 12), (blockIndex 252), ByShape.mark12, ByShape.mark252, ByShape.template57, [
       (EN.Certificate.SharedKeys.v13546,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove89)]⟩,
     ⟨(blockIndex 12), (blockIndex 253), ByShape.mark12, ByShape.mark253, ByShape.template57, [
       (EN.Certificate.SharedKeys.v13485,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove88)]⟩,
     ⟨(blockIndex 12), (blockIndex 254), ByShape.mark12, ByShape.mark254, ByShape.template57, [
       (EN.Certificate.SharedKeys.v13466,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove89)]⟩,
     ⟨(blockIndex 12), (blockIndex 255), ByShape.mark12, ByShape.mark255, ByShape.template58, [
       (EN.Certificate.SharedKeys.v14646,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove95)]⟩,
     ⟨(blockIndex 12), (blockIndex 256), ByShape.mark12, ByShape.mark256, ByShape.template58, [
       (EN.Certificate.SharedKeys.v14640,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove97)]⟩,
     ⟨(blockIndex 12), (blockIndex 257), ByShape.mark12, ByShape.mark257, ByShape.template58, [
       (EN.Certificate.SharedKeys.v14632,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove90)]⟩,
     ⟨(blockIndex 12), (blockIndex 258), ByShape.mark12, ByShape.mark258, ByShape.template58, [
       (EN.Certificate.SharedKeys.v14641,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove93)]⟩,
     ⟨(blockIndex 12), (blockIndex 259), ByShape.mark12, ByShape.mark259, ByShape.template58, [
       (EN.Certificate.SharedKeys.v14635,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove97)]⟩,
     ⟨(blockIndex 12), (blockIndex 260), ByShape.mark12, ByShape.mark260, ByShape.template58, [
       (EN.Certificate.SharedKeys.v14618,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove93)]⟩,
     ⟨(blockIndex 12), (blockIndex 261), ByShape.mark12, ByShape.mark261, ByShape.template58, [
       (EN.Certificate.SharedKeys.v14645,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove96)]⟩,
     ⟨(blockIndex 12), (blockIndex 262), ByShape.mark12, ByShape.mark262, ByShape.template58, [
       (EN.Certificate.SharedKeys.v14630,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove94)]⟩,
     ⟨(blockIndex 12), (blockIndex 263), ByShape.mark12, ByShape.mark263, ByShape.template58, [
       (EN.Certificate.SharedKeys.v14623,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove96)]⟩,
     ⟨(blockIndex 12), (blockIndex 264), ByShape.mark12, ByShape.mark264, ByShape.template58, [
       (EN.Certificate.SharedKeys.v14616,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove97)]⟩,
     ⟨(blockIndex 13), (blockIndex 13), ByShape.mark13, ByShape.mark13, ByShape.template59, [
       (EN.Certificate.SharedKeys.v16345,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove98),
       (EN.Certificate.SharedKeys.v24558,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove332)]⟩,
     ⟨(blockIndex 13), (blockIndex 15), ByShape.mark13, ByShape.mark15, ByShape.template59, [
       (EN.Certificate.SharedKeys.v16346,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove98),
       (EN.Certificate.SharedKeys.v24559,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove332)]⟩,
     ⟨(blockIndex 13), (blockIndex 19), ByShape.mark13, ByShape.mark19, ByShape.template62, [
       (EN.Certificate.SharedKeys.v16905,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove100),
       (EN.Certificate.SharedKeys.v24865,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove334)]⟩,
     ⟨(blockIndex 13), (blockIndex 26), ByShape.mark13, ByShape.mark26, ByShape.template62, [
       (EN.Certificate.SharedKeys.v16907,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove101),
       (EN.Certificate.SharedKeys.v24866,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove337)]⟩,
     ⟨(blockIndex 13), (blockIndex 27), ByShape.mark13, ByShape.mark27, ByShape.template63, [
       (EN.Certificate.SharedKeys.v17115,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove102),
       (EN.Certificate.SharedKeys.v24900,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove338)]⟩,
     ⟨(blockIndex 13), (blockIndex 28), ByShape.mark13, ByShape.mark28, ByShape.template63, [
       (EN.Certificate.SharedKeys.v17121,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove102),
       (EN.Certificate.SharedKeys.v24913,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove338)]⟩,
     ⟨(blockIndex 13), (blockIndex 29), ByShape.mark13, ByShape.mark29, ByShape.template63, [
       (EN.Certificate.SharedKeys.v17122,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove103),
       (EN.Certificate.SharedKeys.v24892,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove338)]⟩,
     ⟨(blockIndex 13), (blockIndex 30), ByShape.mark13, ByShape.mark30, ByShape.template63, [
       (EN.Certificate.SharedKeys.v17129,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove102),
       (EN.Certificate.SharedKeys.v24922,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove338)]⟩,
     ⟨(blockIndex 13), (blockIndex 31), ByShape.mark13, ByShape.mark31, ByShape.template63, [
       (EN.Certificate.SharedKeys.v17131,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove102),
       (EN.Certificate.SharedKeys.v24925,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove338)]⟩,
     ⟨(blockIndex 13), (blockIndex 32), ByShape.mark13, ByShape.mark32, ByShape.template63, [
       (EN.Certificate.SharedKeys.v17132,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove102),
       (EN.Certificate.SharedKeys.v24918,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove338)]⟩,
     ⟨(blockIndex 13), (blockIndex 33), ByShape.mark13, ByShape.mark33, ByShape.template63, [
       (EN.Certificate.SharedKeys.v17133,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove102),
       (EN.Certificate.SharedKeys.v24927,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove338)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block343.Representatives1216
end

section
namespace EN.Certificate.ReplayFlagActions.Block343.Representatives1248


open EN.Certificate.ReplayGluingRows.Block343

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 13), (blockIndex 41), ByShape.mark13, ByShape.mark41, ByShape.template65, [
      (EN.Certificate.SharedKeys.v16911,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove110),
      (EN.Certificate.SharedKeys.v24867,
      EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove342)]⟩,
     ⟨(blockIndex 13), (blockIndex 45), ByShape.mark13, ByShape.mark45, ByShape.template66, [
       (EN.Certificate.SharedKeys.v17123,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove111),
       (EN.Certificate.SharedKeys.v24915,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove345)]⟩,
     ⟨(blockIndex 13), (blockIndex 46), ByShape.mark13, ByShape.mark46, ByShape.template66, [
       (EN.Certificate.SharedKeys.v17116,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove111),
       (EN.Certificate.SharedKeys.v24902,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove345)]⟩,
     ⟨(blockIndex 13), (blockIndex 47), ByShape.mark13, ByShape.mark47, ByShape.template66, [
       (EN.Certificate.SharedKeys.v17123,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove112),
       (EN.Certificate.SharedKeys.v24894,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove345)]⟩,
     ⟨(blockIndex 13), (blockIndex 48), ByShape.mark13, ByShape.mark48, ByShape.template66, [
       (EN.Certificate.SharedKeys.v17130,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove111),
       (EN.Certificate.SharedKeys.v24924,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove345)]⟩,
     ⟨(blockIndex 13), (blockIndex 49), ByShape.mark13, ByShape.mark49, ByShape.template66, [
       (EN.Certificate.SharedKeys.v17134,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove111),
       (EN.Certificate.SharedKeys.v24930,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove345)]⟩,
     ⟨(blockIndex 13), (blockIndex 50), ByShape.mark13, ByShape.mark50, ByShape.template66, [
       (EN.Certificate.SharedKeys.v17133,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove111),
       (EN.Certificate.SharedKeys.v24927,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove345)]⟩,
     ⟨(blockIndex 13), (blockIndex 51), ByShape.mark13, ByShape.mark51, ByShape.template66, [
       (EN.Certificate.SharedKeys.v17133,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove112),
       (EN.Certificate.SharedKeys.v24920,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove345)]⟩,
     ⟨(blockIndex 13), (blockIndex 52), ByShape.mark13, ByShape.mark52, ByShape.template67, [
       (EN.Certificate.SharedKeys.v18617,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove120),
       (EN.Certificate.SharedKeys.v27294,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove349)]⟩,
     ⟨(blockIndex 13), (blockIndex 53), ByShape.mark13, ByShape.mark53, ByShape.template67, [
       (EN.Certificate.SharedKeys.v18619,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove121),
       (EN.Certificate.SharedKeys.v27295,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove351)]⟩,
     ⟨(blockIndex 13), (blockIndex 54), ByShape.mark13, ByShape.mark54, ByShape.template67, [
       (EN.Certificate.SharedKeys.v18626,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove120),
       (EN.Certificate.SharedKeys.v27298,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove348)]⟩,
     ⟨(blockIndex 13), (blockIndex 55), ByShape.mark13, ByShape.mark55, ByShape.template67, [
       (EN.Certificate.SharedKeys.v18631,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove120),
       (EN.Certificate.SharedKeys.v27300,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove348)]⟩,
     ⟨(blockIndex 13), (blockIndex 56), ByShape.mark13, ByShape.mark56, ByShape.template67, [
       (EN.Certificate.SharedKeys.v18628,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove120),
       (EN.Certificate.SharedKeys.v27298,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove349)]⟩,
     ⟨(blockIndex 13), (blockIndex 57), ByShape.mark13, ByShape.mark57, ByShape.template67, [
       (EN.Certificate.SharedKeys.v18632,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove120),
       (EN.Certificate.SharedKeys.v27301,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove348)]⟩,
     ⟨(blockIndex 13), (blockIndex 58), ByShape.mark13, ByShape.mark58, ByShape.template67, [
       (EN.Certificate.SharedKeys.v18630,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove121),
       (EN.Certificate.SharedKeys.v27299,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove351)]⟩,
     ⟨(blockIndex 13), (blockIndex 59), ByShape.mark13, ByShape.mark59, ByShape.template68, [
       (EN.Certificate.SharedKeys.v18720,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove122),
       (EN.Certificate.SharedKeys.v27316,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove352)]⟩,
     ⟨(blockIndex 13), (blockIndex 60), ByShape.mark13, ByShape.mark60, ByShape.template68, [
       (EN.Certificate.SharedKeys.v18722,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove123),
       (EN.Certificate.SharedKeys.v27317,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove353)]⟩,
     ⟨(blockIndex 13), (blockIndex 61), ByShape.mark13, ByShape.mark61, ByShape.template68, [
       (EN.Certificate.SharedKeys.v18714,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove122),
       (EN.Certificate.SharedKeys.v27308,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove352)]⟩,
     ⟨(blockIndex 13), (blockIndex 62), ByShape.mark13, ByShape.mark62, ByShape.template68, [
       (EN.Certificate.SharedKeys.v18729,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove122),
       (EN.Certificate.SharedKeys.v27333,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove352)]⟩,
     ⟨(blockIndex 13), (blockIndex 63), ByShape.mark13, ByShape.mark63, ByShape.template68, [
       (EN.Certificate.SharedKeys.v18734,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove122),
       (EN.Certificate.SharedKeys.v27334,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove352)]⟩,
     ⟨(blockIndex 13), (blockIndex 64), ByShape.mark13, ByShape.mark64, ByShape.template68, [
       (EN.Certificate.SharedKeys.v18731,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove122),
       (EN.Certificate.SharedKeys.v27327,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove352)]⟩,
     ⟨(blockIndex 13), (blockIndex 65), ByShape.mark13, ByShape.mark65, ByShape.template68, [
       (EN.Certificate.SharedKeys.v18735,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove122),
       (EN.Certificate.SharedKeys.v27335,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove352)]⟩,
     ⟨(blockIndex 13), (blockIndex 66), ByShape.mark13, ByShape.mark66, ByShape.template68, [
       (EN.Certificate.SharedKeys.v18733,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0000.maskMove123),
       (EN.Certificate.SharedKeys.v27328,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove353)]⟩,
     ⟨(blockIndex 13), (blockIndex 70), ByShape.mark13, ByShape.mark70, ByShape.template69, [
       (EN.Certificate.SharedKeys.v17984,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove137),
       (EN.Certificate.SharedKeys.v27458,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove364)]⟩,
     ⟨(blockIndex 13), (blockIndex 72), ByShape.mark13, ByShape.mark72, ByShape.template69, [
       (EN.Certificate.SharedKeys.v17990,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove137),
       (EN.Certificate.SharedKeys.v27462,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove365)]⟩,
     ⟨(blockIndex 13), (blockIndex 78), ByShape.mark13, ByShape.mark78, ByShape.template71, [
       (EN.Certificate.SharedKeys.v18223,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove139),
       (EN.Certificate.SharedKeys.v27523,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove366)]⟩,
     ⟨(blockIndex 13), (blockIndex 79), ByShape.mark13, ByShape.mark79, ByShape.template71, [
       (EN.Certificate.SharedKeys.v18230,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove139),
       (EN.Certificate.SharedKeys.v27536,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove366)]⟩,
     ⟨(blockIndex 13), (blockIndex 80), ByShape.mark13, ByShape.mark80, ByShape.template71, [
       (EN.Certificate.SharedKeys.v18236,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove139),
       (EN.Certificate.SharedKeys.v27515,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove366)]⟩,
     ⟨(blockIndex 13), (blockIndex 81), ByShape.mark13, ByShape.mark81, ByShape.template71, [
       (EN.Certificate.SharedKeys.v18250,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove139),
       (EN.Certificate.SharedKeys.v27541,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove366)]⟩,
     ⟨(blockIndex 13), (blockIndex 82), ByShape.mark13, ByShape.mark82, ByShape.template71, [
       (EN.Certificate.SharedKeys.v18251,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove139),
       (EN.Certificate.SharedKeys.v27545,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove366)]⟩,
     ⟨(blockIndex 13), (blockIndex 83), ByShape.mark13, ByShape.mark83, ByShape.template71, [
       (EN.Certificate.SharedKeys.v18245,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove139),
       (EN.Certificate.SharedKeys.v27548,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove366)]⟩,
     ⟨(blockIndex 13), (blockIndex 84), ByShape.mark13, ByShape.mark84, ByShape.template71, [
       (EN.Certificate.SharedKeys.v18248,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0001.maskMove139),
       (EN.Certificate.SharedKeys.v27546,
       EN.Certificate.ReplayFlagActions.Block343.MaskMoves.Part0002.maskMove366)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block343.Representatives1248
end
end
end
