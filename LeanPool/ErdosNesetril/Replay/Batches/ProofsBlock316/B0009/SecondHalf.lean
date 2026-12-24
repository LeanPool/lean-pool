/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Replay.Batches.ProofsBlock316.B0009.FirstHalf

public import LeanPool.ErdosNesetril.Replay.FlagShapes.ShapePage000325
public import LeanPool.ErdosNesetril.Replay.FlagShapes.Block316
meta import LeanPool.ErdosNesetril.Replay.KernelRfl
public import LeanPool.ErdosNesetril.Certificate.ReplayRepresentativeBuilders
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions.Block316.Actions
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions.Block316.ActionData
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingMaskMoves
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock316MaskMovesPart.B0000
public import LeanPool.ErdosNesetril.Replay.Keys.P003
public import LeanPool.ErdosNesetril.Replay.Keys.P009
public import LeanPool.ErdosNesetril.Replay.Keys.P035
public import LeanPool.ErdosNesetril.Replay.Keys.P036
public import LeanPool.ErdosNesetril.Replay.Keys.P010
public import LeanPool.ErdosNesetril.Replay.Keys.P011
public import LeanPool.ErdosNesetril.Replay.Keys.P012
public import LeanPool.ErdosNesetril.Replay.Keys.P013
public import LeanPool.ErdosNesetril.Replay.Keys.P014
public import LeanPool.ErdosNesetril.Replay.Keys.P015
public import LeanPool.ErdosNesetril.Replay.Keys.P016
public import LeanPool.ErdosNesetril.Replay.Keys.P029
public import LeanPool.ErdosNesetril.Replay.Keys.P031
public import LeanPool.ErdosNesetril.Replay.Keys.P030
public import LeanPool.ErdosNesetril.Replay.Keys.P032
public import LeanPool.ErdosNesetril.Replay.Keys.P033
public import LeanPool.ErdosNesetril.Replay.Keys.P034
public import LeanPool.ErdosNesetril.Replay.Keys.P037
public import LeanPool.ErdosNesetril.Replay.Keys.P038
public import LeanPool.ErdosNesetril.Replay.Keys.P039
public import LeanPool.ErdosNesetril.Replay.Keys.P040
public import LeanPool.ErdosNesetril.Replay.Keys.P041

/-! Check a batch of rooted flag data and its contribution to the gluing sum. -/

@[expose] public section
section
section
section
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives2976


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 27), (blockIndex 33), ByShape.mark27, ByShape.mark33, ByShape.template189, [
      (EN.Certificate.SharedKeys.v16078,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove123),
      (EN.Certificate.SharedKeys.v16645,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove617)]⟩,
     ⟨(blockIndex 27), (blockIndex 45), ByShape.mark27, ByShape.mark45, ByShape.template190, [
       (EN.Certificate.SharedKeys.v16376,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove131),
       (EN.Certificate.SharedKeys.v17720,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove625)]⟩,
     ⟨(blockIndex 27), (blockIndex 46), ByShape.mark27, ByShape.mark46, ByShape.template190, [
       (EN.Certificate.SharedKeys.v16377,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove131),
       (EN.Certificate.SharedKeys.v17722,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove627)]⟩,
     ⟨(blockIndex 27), (blockIndex 47), ByShape.mark27, ByShape.mark47, ByShape.template190, [
       (EN.Certificate.SharedKeys.v16380,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove131),
       (EN.Certificate.SharedKeys.v17723,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove625)]⟩,
     ⟨(blockIndex 27), (blockIndex 49), ByShape.mark27, ByShape.mark49, ByShape.template190, [
       (EN.Certificate.SharedKeys.v16378,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove131),
       (EN.Certificate.SharedKeys.v17721,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove625)]⟩,
     ⟨(blockIndex 27), (blockIndex 50), ByShape.mark27, ByShape.mark50, ByShape.template190, [
       (EN.Certificate.SharedKeys.v16381,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove131),
       (EN.Certificate.SharedKeys.v17724,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove625)]⟩,
     ⟨(blockIndex 27), (blockIndex 51), ByShape.mark27, ByShape.mark51, ByShape.template190, [
       (EN.Certificate.SharedKeys.v16383,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove131),
       (EN.Certificate.SharedKeys.v17725,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove625)]⟩,
     ⟨(blockIndex 27), (blockIndex 52), ByShape.mark27, ByShape.mark52, ByShape.template191, [
       (EN.Certificate.SharedKeys.v16579,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove144),
       (EN.Certificate.SharedKeys.v17867,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove634)]⟩,
     ⟨(blockIndex 27), (blockIndex 53), ByShape.mark27, ByShape.mark53, ByShape.template191, [
       (EN.Certificate.SharedKeys.v16580,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove144),
       (EN.Certificate.SharedKeys.v17868,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove634)]⟩,
     ⟨(blockIndex 27), (blockIndex 54), ByShape.mark27, ByShape.mark54, ByShape.template191, [
       (EN.Certificate.SharedKeys.v16582,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove144),
       (EN.Certificate.SharedKeys.v17869,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove634)]⟩,
     ⟨(blockIndex 27), (blockIndex 56), ByShape.mark27, ByShape.mark56, ByShape.template191, [
       (EN.Certificate.SharedKeys.v16583,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove144),
       (EN.Certificate.SharedKeys.v17871,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove634)]⟩,
     ⟨(blockIndex 27), (blockIndex 57), ByShape.mark27, ByShape.mark57, ByShape.template191, [
       (EN.Certificate.SharedKeys.v16584,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove144),
       (EN.Certificate.SharedKeys.v17870,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove634)]⟩,
     ⟨(blockIndex 27), (blockIndex 58), ByShape.mark27, ByShape.mark58, ByShape.template191, [
       (EN.Certificate.SharedKeys.v16586,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove144),
       (EN.Certificate.SharedKeys.v17872,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove634)]⟩,
     ⟨(blockIndex 27), (blockIndex 59), ByShape.mark27, ByShape.mark59, ByShape.template192, [
       (EN.Certificate.SharedKeys.v16641,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove147),
       (EN.Certificate.SharedKeys.v17895,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove638)]⟩,
     ⟨(blockIndex 27), (blockIndex 60), ByShape.mark27, ByShape.mark60, ByShape.template192, [
       (EN.Certificate.SharedKeys.v16642,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove147),
       (EN.Certificate.SharedKeys.v17897,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove638)]⟩,
     ⟨(blockIndex 27), (blockIndex 61), ByShape.mark27, ByShape.mark61, ByShape.template192, [
       (EN.Certificate.SharedKeys.v16644,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove147),
       (EN.Certificate.SharedKeys.v17898,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove638)]⟩,
     ⟨(blockIndex 27), (blockIndex 63), ByShape.mark27, ByShape.mark63, ByShape.template192, [
       (EN.Certificate.SharedKeys.v16642,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove148),
       (EN.Certificate.SharedKeys.v17896,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove638)]⟩,
     ⟨(blockIndex 27), (blockIndex 64), ByShape.mark27, ByShape.mark64, ByShape.template192, [
       (EN.Certificate.SharedKeys.v16645,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove147),
       (EN.Certificate.SharedKeys.v17900,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove638)]⟩,
     ⟨(blockIndex 27), (blockIndex 65), ByShape.mark27, ByShape.mark65, ByShape.template192, [
       (EN.Certificate.SharedKeys.v16645,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove148),
       (EN.Certificate.SharedKeys.v17899,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove638)]⟩,
     ⟨(blockIndex 27), (blockIndex 66), ByShape.mark27, ByShape.mark66, ByShape.template192, [
       (EN.Certificate.SharedKeys.v16647,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove147),
       (EN.Certificate.SharedKeys.v17901,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove638)]⟩,
     ⟨(blockIndex 27), (blockIndex 67), ByShape.mark27, ByShape.mark67, ByShape.template193, [
       (EN.Certificate.SharedKeys.v04128,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 27), (blockIndex 68), ByShape.mark27, ByShape.mark68, ByShape.template194, [
       (EN.Certificate.SharedKeys.v16791,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove165),
       (EN.Certificate.SharedKeys.v18298,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove663)]⟩,
     ⟨(blockIndex 27), (blockIndex 69), ByShape.mark27, ByShape.mark69, ByShape.template193, [
       (EN.Certificate.SharedKeys.v04133,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 27), (blockIndex 70), ByShape.mark27, ByShape.mark70, ByShape.template194, [
       (EN.Certificate.SharedKeys.v16793,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove165),
       (EN.Certificate.SharedKeys.v18301,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove663)]⟩,
     ⟨(blockIndex 27), (blockIndex 71), ByShape.mark27, ByShape.mark71, ByShape.template193, [
       (EN.Certificate.SharedKeys.v04140,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove15)]⟩,
     ⟨(blockIndex 27), (blockIndex 72), ByShape.mark27, ByShape.mark72, ByShape.template194, [
       (EN.Certificate.SharedKeys.v16792,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove165),
       (EN.Certificate.SharedKeys.v18300,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove663)]⟩,
     ⟨(blockIndex 27), (blockIndex 73), ByShape.mark27, ByShape.mark73, ByShape.template193, [
       (EN.Certificate.SharedKeys.v04139,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 27), (blockIndex 74), ByShape.mark27, ByShape.mark74, ByShape.template194, [
       (EN.Certificate.SharedKeys.v16794,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove165),
       (EN.Certificate.SharedKeys.v18302,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove663)]⟩,
     ⟨(blockIndex 27), (blockIndex 75), ByShape.mark27, ByShape.mark75, ByShape.template193, [
       (EN.Certificate.SharedKeys.v04145,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 27), (blockIndex 76), ByShape.mark27, ByShape.mark76, ByShape.template194, [
       (EN.Certificate.SharedKeys.v16795,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove165),
       (EN.Certificate.SharedKeys.v18304,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove663)]⟩,
     ⟨(blockIndex 27), (blockIndex 77), ByShape.mark27, ByShape.mark77, ByShape.template194, [
       (EN.Certificate.SharedKeys.v16796,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove165),
       (EN.Certificate.SharedKeys.v18306,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove663)]⟩,
     ⟨(blockIndex 27), (blockIndex 78), ByShape.mark27, ByShape.mark78, ByShape.template195, [
       (EN.Certificate.SharedKeys.v16834,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove169),
       (EN.Certificate.SharedKeys.v18343,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove666)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives2976
end
end

section
section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives3008


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 27), (blockIndex 79), ByShape.mark27, ByShape.mark79, ByShape.template195, [
      (EN.Certificate.SharedKeys.v16836,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove169),
      (EN.Certificate.SharedKeys.v18347,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove666)]⟩,
     ⟨(blockIndex 27), (blockIndex 80), ByShape.mark27, ByShape.mark80, ByShape.template195, [
       (EN.Certificate.SharedKeys.v16835,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove169),
       (EN.Certificate.SharedKeys.v18346,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove666)]⟩,
     ⟨(blockIndex 27), (blockIndex 81), ByShape.mark27, ByShape.mark81, ByShape.template195, [
       (EN.Certificate.SharedKeys.v16837,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove169),
       (EN.Certificate.SharedKeys.v18348,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove666)]⟩,
     ⟨(blockIndex 27), (blockIndex 82), ByShape.mark27, ByShape.mark82, ByShape.template195, [
       (EN.Certificate.SharedKeys.v16835,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v18344,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove666)]⟩,
     ⟨(blockIndex 27), (blockIndex 83), ByShape.mark27, ByShape.mark83, ByShape.template195, [
       (EN.Certificate.SharedKeys.v16838,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove169),
       (EN.Certificate.SharedKeys.v18350,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove666)]⟩,
     ⟨(blockIndex 27), (blockIndex 84), ByShape.mark27, ByShape.mark84, ByShape.template195, [
       (EN.Certificate.SharedKeys.v16839,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove169),
       (EN.Certificate.SharedKeys.v18352,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove666)]⟩,
     ⟨(blockIndex 27), (blockIndex 85), ByShape.mark27, ByShape.mark85, ByShape.template196, [
       (EN.Certificate.SharedKeys.v17135,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove181),
       (EN.Certificate.SharedKeys.v18736,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove673)]⟩,
     ⟨(blockIndex 27), (blockIndex 86), ByShape.mark27, ByShape.mark86, ByShape.template196, [
       (EN.Certificate.SharedKeys.v17137,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove181),
       (EN.Certificate.SharedKeys.v18739,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove673)]⟩,
     ⟨(blockIndex 27), (blockIndex 87), ByShape.mark27, ByShape.mark87, ByShape.template196, [
       (EN.Certificate.SharedKeys.v17136,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove181),
       (EN.Certificate.SharedKeys.v18738,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove673)]⟩,
     ⟨(blockIndex 27), (blockIndex 88), ByShape.mark27, ByShape.mark88, ByShape.template196, [
       (EN.Certificate.SharedKeys.v17138,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove181),
       (EN.Certificate.SharedKeys.v18740,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove673)]⟩,
     ⟨(blockIndex 27), (blockIndex 89), ByShape.mark27, ByShape.mark89, ByShape.template196, [
       (EN.Certificate.SharedKeys.v17140,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove181),
       (EN.Certificate.SharedKeys.v18743,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove673)]⟩,
     ⟨(blockIndex 27), (blockIndex 90), ByShape.mark27, ByShape.mark90, ByShape.template196, [
       (EN.Certificate.SharedKeys.v17139,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove181),
       (EN.Certificate.SharedKeys.v18741,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove673)]⟩,
     ⟨(blockIndex 27), (blockIndex 91), ByShape.mark27, ByShape.mark91, ByShape.template196, [
       (EN.Certificate.SharedKeys.v17141,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove181),
       (EN.Certificate.SharedKeys.v18745,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove673)]⟩,
     ⟨(blockIndex 27), (blockIndex 92), ByShape.mark27, ByShape.mark92, ByShape.template197, [
       (EN.Certificate.SharedKeys.v17197,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove184),
       (EN.Certificate.SharedKeys.v18791,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove676)]⟩,
     ⟨(blockIndex 27), (blockIndex 93), ByShape.mark27, ByShape.mark93, ByShape.template197, [
       (EN.Certificate.SharedKeys.v17200,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove184),
       (EN.Certificate.SharedKeys.v18795,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove676)]⟩,
     ⟨(blockIndex 27), (blockIndex 94), ByShape.mark27, ByShape.mark94, ByShape.template197, [
       (EN.Certificate.SharedKeys.v17199,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove184),
       (EN.Certificate.SharedKeys.v18794,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove676)]⟩,
     ⟨(blockIndex 27), (blockIndex 95), ByShape.mark27, ByShape.mark95, ByShape.template197, [
       (EN.Certificate.SharedKeys.v17201,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove184),
       (EN.Certificate.SharedKeys.v18796,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove676)]⟩,
     ⟨(blockIndex 27), (blockIndex 96), ByShape.mark27, ByShape.mark96, ByShape.template197, [
       (EN.Certificate.SharedKeys.v17198,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove184),
       (EN.Certificate.SharedKeys.v18792,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove676)]⟩,
     ⟨(blockIndex 27), (blockIndex 97), ByShape.mark27, ByShape.mark97, ByShape.template197, [
       (EN.Certificate.SharedKeys.v17203,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove184),
       (EN.Certificate.SharedKeys.v18799,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove676)]⟩,
     ⟨(blockIndex 27), (blockIndex 98), ByShape.mark27, ByShape.mark98, ByShape.template197, [
       (EN.Certificate.SharedKeys.v17202,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove184),
       (EN.Certificate.SharedKeys.v18797,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove676)]⟩,
     ⟨(blockIndex 27), (blockIndex 99), ByShape.mark27, ByShape.mark99, ByShape.template197, [
       (EN.Certificate.SharedKeys.v17204,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove184),
       (EN.Certificate.SharedKeys.v18801,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove676)]⟩,
     ⟨(blockIndex 27), (blockIndex 100), ByShape.mark27, ByShape.mark100, ByShape.template198, [
       (EN.Certificate.SharedKeys.v18298,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove212),
       (EN.Certificate.SharedKeys.v19259,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove695)]⟩,
     ⟨(blockIndex 27), (blockIndex 101), ByShape.mark27, ByShape.mark101, ByShape.template198, [
       (EN.Certificate.SharedKeys.v18299,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove212),
       (EN.Certificate.SharedKeys.v19260,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove695)]⟩,
     ⟨(blockIndex 27), (blockIndex 102), ByShape.mark27, ByShape.mark102, ByShape.template198, [
       (EN.Certificate.SharedKeys.v18300,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove212),
       (EN.Certificate.SharedKeys.v19261,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove695)]⟩,
     ⟨(blockIndex 27), (blockIndex 103), ByShape.mark27, ByShape.mark103, ByShape.template198, [
       (EN.Certificate.SharedKeys.v18302,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove212),
       (EN.Certificate.SharedKeys.v19262,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove695)]⟩,
     ⟨(blockIndex 27), (blockIndex 104), ByShape.mark27, ByShape.mark104, ByShape.template198, [
       (EN.Certificate.SharedKeys.v18303,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove212),
       (EN.Certificate.SharedKeys.v19265,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove695)]⟩,
     ⟨(blockIndex 27), (blockIndex 105), ByShape.mark27, ByShape.mark105, ByShape.template198, [
       (EN.Certificate.SharedKeys.v18305,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove212),
       (EN.Certificate.SharedKeys.v19263,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove695)]⟩,
     ⟨(blockIndex 27), (blockIndex 106), ByShape.mark27, ByShape.mark106, ByShape.template198, [
       (EN.Certificate.SharedKeys.v18306,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove212),
       (EN.Certificate.SharedKeys.v19264,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove695)]⟩,
     ⟨(blockIndex 27), (blockIndex 107), ByShape.mark27, ByShape.mark107, ByShape.template199, [
       (EN.Certificate.SharedKeys.v18343,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove214),
       (EN.Certificate.SharedKeys.v19301,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove698)]⟩,
     ⟨(blockIndex 27), (blockIndex 108), ByShape.mark27, ByShape.mark108, ByShape.template199, [
       (EN.Certificate.SharedKeys.v18345,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove214),
       (EN.Certificate.SharedKeys.v19302,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove698)]⟩,
     ⟨(blockIndex 27), (blockIndex 109), ByShape.mark27, ByShape.mark109, ByShape.template199, [
       (EN.Certificate.SharedKeys.v18346,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove214),
       (EN.Certificate.SharedKeys.v19303,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove698)]⟩,
     ⟨(blockIndex 27), (blockIndex 110), ByShape.mark27, ByShape.mark110, ByShape.template199, [
       (EN.Certificate.SharedKeys.v18348,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove214),
       (EN.Certificate.SharedKeys.v19304,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove698)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives3008
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives3040


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 27), (blockIndex 111), ByShape.mark27, ByShape.mark111, ByShape.template199, [
      (EN.Certificate.SharedKeys.v18344,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove214),
      (EN.Certificate.SharedKeys.v19294,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove698)]⟩,
     ⟨(blockIndex 27), (blockIndex 112), ByShape.mark27, ByShape.mark112, ByShape.template199, [
       (EN.Certificate.SharedKeys.v18349,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove214),
       (EN.Certificate.SharedKeys.v19307,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove698)]⟩,
     ⟨(blockIndex 27), (blockIndex 113), ByShape.mark27, ByShape.mark113, ByShape.template199, [
       (EN.Certificate.SharedKeys.v18351,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove214),
       (EN.Certificate.SharedKeys.v19305,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove698)]⟩,
     ⟨(blockIndex 27), (blockIndex 114), ByShape.mark27, ByShape.mark114, ByShape.template199, [
       (EN.Certificate.SharedKeys.v18352,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove214),
       (EN.Certificate.SharedKeys.v19306,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove698)]⟩,
     ⟨(blockIndex 27), (blockIndex 115), ByShape.mark27, ByShape.mark115, ByShape.template200, [
       (EN.Certificate.SharedKeys.v18736,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove221),
       (EN.Certificate.SharedKeys.v19802,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove705)]⟩,
     ⟨(blockIndex 27), (blockIndex 116), ByShape.mark27, ByShape.mark116, ByShape.template200, [
       (EN.Certificate.SharedKeys.v18737,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove221),
       (EN.Certificate.SharedKeys.v19803,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove705)]⟩,
     ⟨(blockIndex 27), (blockIndex 117), ByShape.mark27, ByShape.mark117, ByShape.template200, [
       (EN.Certificate.SharedKeys.v18738,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove221),
       (EN.Certificate.SharedKeys.v19804,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove705)]⟩,
     ⟨(blockIndex 27), (blockIndex 118), ByShape.mark27, ByShape.mark118, ByShape.template200, [
       (EN.Certificate.SharedKeys.v18740,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove221),
       (EN.Certificate.SharedKeys.v19805,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove705)]⟩,
     ⟨(blockIndex 27), (blockIndex 119), ByShape.mark27, ByShape.mark119, ByShape.template200, [
       (EN.Certificate.SharedKeys.v18742,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove221),
       (EN.Certificate.SharedKeys.v19809,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove705)]⟩,
     ⟨(blockIndex 27), (blockIndex 120), ByShape.mark27, ByShape.mark120, ByShape.template200, [
       (EN.Certificate.SharedKeys.v18741,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove221),
       (EN.Certificate.SharedKeys.v19806,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove705)]⟩,
     ⟨(blockIndex 27), (blockIndex 121), ByShape.mark27, ByShape.mark121, ByShape.template200, [
       (EN.Certificate.SharedKeys.v18744,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove221),
       (EN.Certificate.SharedKeys.v19807,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove705)]⟩,
     ⟨(blockIndex 27), (blockIndex 122), ByShape.mark27, ByShape.mark122, ByShape.template200, [
       (EN.Certificate.SharedKeys.v18745,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove221),
       (EN.Certificate.SharedKeys.v19808,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove705)]⟩,
     ⟨(blockIndex 27), (blockIndex 123), ByShape.mark27, ByShape.mark123, ByShape.template201, [
       (EN.Certificate.SharedKeys.v18791,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove223),
       (EN.Certificate.SharedKeys.v19853,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove708)]⟩,
     ⟨(blockIndex 27), (blockIndex 124), ByShape.mark27, ByShape.mark124, ByShape.template201, [
       (EN.Certificate.SharedKeys.v18793,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove223),
       (EN.Certificate.SharedKeys.v19854,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove708)]⟩,
     ⟨(blockIndex 27), (blockIndex 125), ByShape.mark27, ByShape.mark125, ByShape.template201, [
       (EN.Certificate.SharedKeys.v18794,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove223),
       (EN.Certificate.SharedKeys.v19855,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove708)]⟩,
     ⟨(blockIndex 27), (blockIndex 126), ByShape.mark27, ByShape.mark126, ByShape.template201, [
       (EN.Certificate.SharedKeys.v18796,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove223),
       (EN.Certificate.SharedKeys.v19856,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove708)]⟩,
     ⟨(blockIndex 27), (blockIndex 127), ByShape.mark27, ByShape.mark127, ByShape.template201, [
       (EN.Certificate.SharedKeys.v18792,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove223),
       (EN.Certificate.SharedKeys.v19845,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove708)]⟩,
     ⟨(blockIndex 27), (blockIndex 128), ByShape.mark27, ByShape.mark128, ByShape.template201, [
       (EN.Certificate.SharedKeys.v18798,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove223),
       (EN.Certificate.SharedKeys.v19860,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove708)]⟩,
     ⟨(blockIndex 27), (blockIndex 129), ByShape.mark27, ByShape.mark129, ByShape.template201, [
       (EN.Certificate.SharedKeys.v18797,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove223),
       (EN.Certificate.SharedKeys.v19857,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove708)]⟩,
     ⟨(blockIndex 27), (blockIndex 130), ByShape.mark27, ByShape.mark130, ByShape.template201, [
       (EN.Certificate.SharedKeys.v18800,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove223),
       (EN.Certificate.SharedKeys.v19858,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove708)]⟩,
     ⟨(blockIndex 27), (blockIndex 131), ByShape.mark27, ByShape.mark131, ByShape.template201, [
       (EN.Certificate.SharedKeys.v18801,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove223),
       (EN.Certificate.SharedKeys.v19859,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove708)]⟩,
     ⟨(blockIndex 27), (blockIndex 197), ByShape.mark27, ByShape.mark197, ByShape.template202, [
       (EN.Certificate.SharedKeys.v19904,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove394),
       (EN.Certificate.SharedKeys.v20275,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove872)]⟩,
     ⟨(blockIndex 27), (blockIndex 198), ByShape.mark27, ByShape.mark198, ByShape.template202, [
       (EN.Certificate.SharedKeys.v19906,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove394),
       (EN.Certificate.SharedKeys.v20277,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove872)]⟩,
     ⟨(blockIndex 27), (blockIndex 199), ByShape.mark27, ByShape.mark199, ByShape.template202, [
       (EN.Certificate.SharedKeys.v19905,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove394),
       (EN.Certificate.SharedKeys.v20278,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove872)]⟩,
     ⟨(blockIndex 27), (blockIndex 201), ByShape.mark27, ByShape.mark201, ByShape.template202, [
       (EN.Certificate.SharedKeys.v19907,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove394),
       (EN.Certificate.SharedKeys.v20282,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove872)]⟩,
     ⟨(blockIndex 27), (blockIndex 202), ByShape.mark27, ByShape.mark202, ByShape.template202, [
       (EN.Certificate.SharedKeys.v19908,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove394),
       (EN.Certificate.SharedKeys.v20280,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove872)]⟩,
     ⟨(blockIndex 27), (blockIndex 204), ByShape.mark27, ByShape.mark204, ByShape.template203, [
       (EN.Certificate.SharedKeys.v19925,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove397),
       (EN.Certificate.SharedKeys.v20323,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove874)]⟩,
     ⟨(blockIndex 27), (blockIndex 205), ByShape.mark27, ByShape.mark205, ByShape.template203, [
       (EN.Certificate.SharedKeys.v19928,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove397),
       (EN.Certificate.SharedKeys.v20325,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove874)]⟩,
     ⟨(blockIndex 27), (blockIndex 206), ByShape.mark27, ByShape.mark206, ByShape.template203, [
       (EN.Certificate.SharedKeys.v19927,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove397),
       (EN.Certificate.SharedKeys.v20326,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove874)]⟩,
     ⟨(blockIndex 27), (blockIndex 208), ByShape.mark27, ByShape.mark208, ByShape.template203, [
       (EN.Certificate.SharedKeys.v19926,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove397),
       (EN.Certificate.SharedKeys.v20315,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove874)]⟩,
     ⟨(blockIndex 27), (blockIndex 209), ByShape.mark27, ByShape.mark209, ByShape.template203, [
       (EN.Certificate.SharedKeys.v19929,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove397),
       (EN.Certificate.SharedKeys.v20330,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove874)]⟩,
     ⟨(blockIndex 27), (blockIndex 210), ByShape.mark27, ByShape.mark210, ByShape.template203, [
       (EN.Certificate.SharedKeys.v19930,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove397),
       (EN.Certificate.SharedKeys.v20328,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove874)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives3040
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives3072


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 27), (blockIndex 212), ByShape.mark27, ByShape.mark212, ByShape.template204, [
      (EN.Certificate.SharedKeys.v19952,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove404),
      (EN.Certificate.SharedKeys.v20550,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove883)]⟩,
     ⟨(blockIndex 27), (blockIndex 213), ByShape.mark27, ByShape.mark213, ByShape.template204, [
       (EN.Certificate.SharedKeys.v19954,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove404),
       (EN.Certificate.SharedKeys.v20552,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove883)]⟩,
     ⟨(blockIndex 27), (blockIndex 214), ByShape.mark27, ByShape.mark214, ByShape.template204, [
       (EN.Certificate.SharedKeys.v19953,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove404),
       (EN.Certificate.SharedKeys.v20553,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove883)]⟩,
     ⟨(blockIndex 27), (blockIndex 216), ByShape.mark27, ByShape.mark216, ByShape.template204, [
       (EN.Certificate.SharedKeys.v19956,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove404),
       (EN.Certificate.SharedKeys.v20558,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove883)]⟩,
     ⟨(blockIndex 27), (blockIndex 217), ByShape.mark27, ByShape.mark217, ByShape.template204, [
       (EN.Certificate.SharedKeys.v19955,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove404),
       (EN.Certificate.SharedKeys.v20554,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove883)]⟩,
     ⟨(blockIndex 27), (blockIndex 218), ByShape.mark27, ByShape.mark218, ByShape.template204, [
       (EN.Certificate.SharedKeys.v19957,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove404),
       (EN.Certificate.SharedKeys.v20556,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove883)]⟩,
     ⟨(blockIndex 27), (blockIndex 220), ByShape.mark27, ByShape.mark220, ByShape.template205, [
       (EN.Certificate.SharedKeys.v19979,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove407),
       (EN.Certificate.SharedKeys.v20608,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove886)]⟩,
     ⟨(blockIndex 27), (blockIndex 221), ByShape.mark27, ByShape.mark221, ByShape.template205, [
       (EN.Certificate.SharedKeys.v19982,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove407),
       (EN.Certificate.SharedKeys.v20610,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove886)]⟩,
     ⟨(blockIndex 27), (blockIndex 222), ByShape.mark27, ByShape.mark222, ByShape.template205, [
       (EN.Certificate.SharedKeys.v19981,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove407),
       (EN.Certificate.SharedKeys.v20611,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove886)]⟩,
     ⟨(blockIndex 27), (blockIndex 224), ByShape.mark27, ByShape.mark224, ByShape.template205, [
       (EN.Certificate.SharedKeys.v19980,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove407),
       (EN.Certificate.SharedKeys.v20599,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove886)]⟩,
     ⟨(blockIndex 27), (blockIndex 225), ByShape.mark27, ByShape.mark225, ByShape.template205, [
       (EN.Certificate.SharedKeys.v19984,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove407),
       (EN.Certificate.SharedKeys.v20616,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove886)]⟩,
     ⟨(blockIndex 27), (blockIndex 226), ByShape.mark27, ByShape.mark226, ByShape.template205, [
       (EN.Certificate.SharedKeys.v19983,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove407),
       (EN.Certificate.SharedKeys.v20612,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove886)]⟩,
     ⟨(blockIndex 27), (blockIndex 227), ByShape.mark27, ByShape.mark227, ByShape.template205, [
       (EN.Certificate.SharedKeys.v19985,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove407),
       (EN.Certificate.SharedKeys.v20614,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove886)]⟩,
     ⟨(blockIndex 27), (blockIndex 229), ByShape.mark27, ByShape.mark229, ByShape.template206, [
       (EN.Certificate.SharedKeys.v20275,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove432),
       (EN.Certificate.SharedKeys.v20690,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove907)]⟩,
     ⟨(blockIndex 27), (blockIndex 230), ByShape.mark27, ByShape.mark230, ByShape.template206, [
       (EN.Certificate.SharedKeys.v20276,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove432),
       (EN.Certificate.SharedKeys.v20691,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove907)]⟩,
     ⟨(blockIndex 27), (blockIndex 231), ByShape.mark27, ByShape.mark231, ByShape.template206, [
       (EN.Certificate.SharedKeys.v20278,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove432),
       (EN.Certificate.SharedKeys.v20692,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove907)]⟩,
     ⟨(blockIndex 27), (blockIndex 233), ByShape.mark27, ByShape.mark233, ByShape.template206, [
       (EN.Certificate.SharedKeys.v20281,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove432),
       (EN.Certificate.SharedKeys.v20695,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove907)]⟩,
     ⟨(blockIndex 27), (blockIndex 234), ByShape.mark27, ByShape.mark234, ByShape.template206, [
       (EN.Certificate.SharedKeys.v20279,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove432),
       (EN.Certificate.SharedKeys.v20693,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove907)]⟩,
     ⟨(blockIndex 27), (blockIndex 235), ByShape.mark27, ByShape.mark235, ByShape.template206, [
       (EN.Certificate.SharedKeys.v20280,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove432),
       (EN.Certificate.SharedKeys.v20694,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove907)]⟩,
     ⟨(blockIndex 27), (blockIndex 237), ByShape.mark27, ByShape.mark237, ByShape.template207, [
       (EN.Certificate.SharedKeys.v20323,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove434),
       (EN.Certificate.SharedKeys.v20727,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove911)]⟩,
     ⟨(blockIndex 27), (blockIndex 238), ByShape.mark27, ByShape.mark238, ByShape.template207, [
       (EN.Certificate.SharedKeys.v20324,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove434),
       (EN.Certificate.SharedKeys.v20728,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove911)]⟩,
     ⟨(blockIndex 27), (blockIndex 239), ByShape.mark27, ByShape.mark239, ByShape.template207, [
       (EN.Certificate.SharedKeys.v20326,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove434),
       (EN.Certificate.SharedKeys.v20729,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove911)]⟩,
     ⟨(blockIndex 27), (blockIndex 241), ByShape.mark27, ByShape.mark241, ByShape.template207, [
       (EN.Certificate.SharedKeys.v20315,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove434),
       (EN.Certificate.SharedKeys.v20721,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove911)]⟩,
     ⟨(blockIndex 27), (blockIndex 242), ByShape.mark27, ByShape.mark242, ByShape.template207, [
       (EN.Certificate.SharedKeys.v20329,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove434),
       (EN.Certificate.SharedKeys.v20732,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove911)]⟩,
     ⟨(blockIndex 27), (blockIndex 243), ByShape.mark27, ByShape.mark243, ByShape.template207, [
       (EN.Certificate.SharedKeys.v20327,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove434),
       (EN.Certificate.SharedKeys.v20730,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove911)]⟩,
     ⟨(blockIndex 27), (blockIndex 244), ByShape.mark27, ByShape.mark244, ByShape.template207, [
       (EN.Certificate.SharedKeys.v20328,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove434),
       (EN.Certificate.SharedKeys.v20731,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove911)]⟩,
     ⟨(blockIndex 27), (blockIndex 246), ByShape.mark27, ByShape.mark246, ByShape.template208, [
       (EN.Certificate.SharedKeys.v20550,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove439),
       (EN.Certificate.SharedKeys.v20757,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove925)]⟩,
     ⟨(blockIndex 27), (blockIndex 247), ByShape.mark27, ByShape.mark247, ByShape.template208, [
       (EN.Certificate.SharedKeys.v20551,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove439),
       (EN.Certificate.SharedKeys.v20758,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove925)]⟩,
     ⟨(blockIndex 27), (blockIndex 248), ByShape.mark27, ByShape.mark248, ByShape.template208, [
       (EN.Certificate.SharedKeys.v20553,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove439),
       (EN.Certificate.SharedKeys.v20759,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove925)]⟩,
     ⟨(blockIndex 27), (blockIndex 250), ByShape.mark27, ByShape.mark250, ByShape.template208, [
       (EN.Certificate.SharedKeys.v20557,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove439),
       (EN.Certificate.SharedKeys.v20763,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove925)]⟩,
     ⟨(blockIndex 27), (blockIndex 251), ByShape.mark27, ByShape.mark251, ByShape.template208, [
       (EN.Certificate.SharedKeys.v20554,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove439),
       (EN.Certificate.SharedKeys.v20760,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove925)]⟩,
     ⟨(blockIndex 27), (blockIndex 252), ByShape.mark27, ByShape.mark252, ByShape.template208, [
       (EN.Certificate.SharedKeys.v20555,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove439),
       (EN.Certificate.SharedKeys.v20761,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove925)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives3072
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives3104


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 27), (blockIndex 253), ByShape.mark27, ByShape.mark253, ByShape.template208, [
      (EN.Certificate.SharedKeys.v20556,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove439),
      (EN.Certificate.SharedKeys.v20762,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove925)]⟩,
     ⟨(blockIndex 27), (blockIndex 255), ByShape.mark27, ByShape.mark255, ByShape.template209, [
       (EN.Certificate.SharedKeys.v20608,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove442),
       (EN.Certificate.SharedKeys.v20784,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove931)]⟩,
     ⟨(blockIndex 27), (blockIndex 256), ByShape.mark27, ByShape.mark256, ByShape.template209, [
       (EN.Certificate.SharedKeys.v20609,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove442),
       (EN.Certificate.SharedKeys.v20785,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove931)]⟩,
     ⟨(blockIndex 27), (blockIndex 257), ByShape.mark27, ByShape.mark257, ByShape.template209, [
       (EN.Certificate.SharedKeys.v20611,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove442),
       (EN.Certificate.SharedKeys.v20786,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove931)]⟩,
     ⟨(blockIndex 27), (blockIndex 259), ByShape.mark27, ByShape.mark259, ByShape.template209, [
       (EN.Certificate.SharedKeys.v20599,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove442),
       (EN.Certificate.SharedKeys.v20780,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove931)]⟩,
     ⟨(blockIndex 27), (blockIndex 260), ByShape.mark27, ByShape.mark260, ByShape.template209, [
       (EN.Certificate.SharedKeys.v20615,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove442),
       (EN.Certificate.SharedKeys.v20790,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove931)]⟩,
     ⟨(blockIndex 27), (blockIndex 261), ByShape.mark27, ByShape.mark261, ByShape.template209, [
       (EN.Certificate.SharedKeys.v20612,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove442),
       (EN.Certificate.SharedKeys.v20787,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove931)]⟩,
     ⟨(blockIndex 27), (blockIndex 262), ByShape.mark27, ByShape.mark262, ByShape.template209, [
       (EN.Certificate.SharedKeys.v20613,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove442),
       (EN.Certificate.SharedKeys.v20788,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove931)]⟩,
     ⟨(blockIndex 27), (blockIndex 263), ByShape.mark27, ByShape.mark263, ByShape.template209, [
       (EN.Certificate.SharedKeys.v20614,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove442),
       (EN.Certificate.SharedKeys.v20789,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove931)]⟩,
     ⟨(blockIndex 28), (blockIndex 28), ByShape.mark28, ByShape.mark28, ByShape.template189, [
       (EN.Certificate.SharedKeys.v16079,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove120),
       (EN.Certificate.SharedKeys.v16656,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove616)]⟩,
     ⟨(blockIndex 28), (blockIndex 29), ByShape.mark28, ByShape.mark29, ByShape.template189, [
       (EN.Certificate.SharedKeys.v16081,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove120),
       (EN.Certificate.SharedKeys.v16657,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove616)]⟩,
     ⟨(blockIndex 28), (blockIndex 31), ByShape.mark28, ByShape.mark31, ByShape.template189, [
       (EN.Certificate.SharedKeys.v16080,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove121),
       (EN.Certificate.SharedKeys.v16650,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove617)]⟩,
     ⟨(blockIndex 28), (blockIndex 32), ByShape.mark28, ByShape.mark32, ByShape.template189, [
       (EN.Certificate.SharedKeys.v16082,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove120),
       (EN.Certificate.SharedKeys.v16659,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove616)]⟩,
     ⟨(blockIndex 28), (blockIndex 33), ByShape.mark28, ByShape.mark33, ByShape.template189, [
       (EN.Certificate.SharedKeys.v16083,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove121),
       (EN.Certificate.SharedKeys.v16658,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove617)]⟩,
     ⟨(blockIndex 28), (blockIndex 45), ByShape.mark28, ByShape.mark45, ByShape.template190, [
       (EN.Certificate.SharedKeys.v16377,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove131),
       (EN.Certificate.SharedKeys.v17722,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove627)]⟩,
     ⟨(blockIndex 28), (blockIndex 47), ByShape.mark28, ByShape.mark47, ByShape.template190, [
       (EN.Certificate.SharedKeys.v16380,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove132),
       (EN.Certificate.SharedKeys.v17723,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove627)]⟩,
     ⟨(blockIndex 28), (blockIndex 49), ByShape.mark28, ByShape.mark49, ByShape.template190, [
       (EN.Certificate.SharedKeys.v16379,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove132),
       (EN.Certificate.SharedKeys.v17722,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove629)]⟩,
     ⟨(blockIndex 28), (blockIndex 50), ByShape.mark28, ByShape.mark50, ByShape.template190, [
       (EN.Certificate.SharedKeys.v16381,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove132),
       (EN.Certificate.SharedKeys.v17724,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove627)]⟩,
     ⟨(blockIndex 28), (blockIndex 51), ByShape.mark28, ByShape.mark51, ByShape.template190, [
       (EN.Certificate.SharedKeys.v16382,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove132),
       (EN.Certificate.SharedKeys.v17724,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove629)]⟩,
     ⟨(blockIndex 28), (blockIndex 52), ByShape.mark28, ByShape.mark52, ByShape.template191, [
       (EN.Certificate.SharedKeys.v16580,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove144),
       (EN.Certificate.SharedKeys.v17868,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove634)]⟩,
     ⟨(blockIndex 28), (blockIndex 53), ByShape.mark28, ByShape.mark53, ByShape.template191, [
       (EN.Certificate.SharedKeys.v16587,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove144),
       (EN.Certificate.SharedKeys.v17873,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove634)]⟩,
     ⟨(blockIndex 28), (blockIndex 54), ByShape.mark28, ByShape.mark54, ByShape.template191, [
       (EN.Certificate.SharedKeys.v16589,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove144),
       (EN.Certificate.SharedKeys.v17875,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove634)]⟩,
     ⟨(blockIndex 28), (blockIndex 56), ByShape.mark28, ByShape.mark56, ByShape.template191, [
       (EN.Certificate.SharedKeys.v16590,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove144),
       (EN.Certificate.SharedKeys.v17877,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove634)]⟩,
     ⟨(blockIndex 28), (blockIndex 57), ByShape.mark28, ByShape.mark57, ByShape.template191, [
       (EN.Certificate.SharedKeys.v16591,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove144),
       (EN.Certificate.SharedKeys.v17876,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove634)]⟩,
     ⟨(blockIndex 28), (blockIndex 58), ByShape.mark28, ByShape.mark58, ByShape.template191, [
       (EN.Certificate.SharedKeys.v16593,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove144),
       (EN.Certificate.SharedKeys.v17879,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove634)]⟩,
     ⟨(blockIndex 28), (blockIndex 59), ByShape.mark28, ByShape.mark59, ByShape.template192, [
       (EN.Certificate.SharedKeys.v16642,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove147),
       (EN.Certificate.SharedKeys.v17897,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove638)]⟩,
     ⟨(blockIndex 28), (blockIndex 60), ByShape.mark28, ByShape.mark60, ByShape.template192, [
       (EN.Certificate.SharedKeys.v16648,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove147),
       (EN.Certificate.SharedKeys.v17902,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove638)]⟩,
     ⟨(blockIndex 28), (blockIndex 61), ByShape.mark28, ByShape.mark61, ByShape.template192, [
       (EN.Certificate.SharedKeys.v16651,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove147),
       (EN.Certificate.SharedKeys.v17904,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove638)]⟩,
     ⟨(blockIndex 28), (blockIndex 63), ByShape.mark28, ByShape.mark63, ByShape.template192, [
       (EN.Certificate.SharedKeys.v16649,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove147),
       (EN.Certificate.SharedKeys.v17897,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove640)]⟩,
     ⟨(blockIndex 28), (blockIndex 64), ByShape.mark28, ByShape.mark64, ByShape.template192, [
       (EN.Certificate.SharedKeys.v16652,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove147),
       (EN.Certificate.SharedKeys.v17906,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove638)]⟩,
     ⟨(blockIndex 28), (blockIndex 65), ByShape.mark28, ByShape.mark65, ByShape.template192, [
       (EN.Certificate.SharedKeys.v16653,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove147),
       (EN.Certificate.SharedKeys.v17905,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove638)]⟩,
     ⟨(blockIndex 28), (blockIndex 66), ByShape.mark28, ByShape.mark66, ByShape.template192, [
       (EN.Certificate.SharedKeys.v16655,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove147),
       (EN.Certificate.SharedKeys.v17906,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove640)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives3104
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives3136


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 28), (blockIndex 67), ByShape.mark28, ByShape.mark67, ByShape.template193, [
      (EN.Certificate.SharedKeys.v04133,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 28), (blockIndex 68), ByShape.mark28, ByShape.mark68, ByShape.template194, [
       (EN.Certificate.SharedKeys.v16793,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove165),
       (EN.Certificate.SharedKeys.v18301,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove663)]⟩,
     ⟨(blockIndex 28), (blockIndex 69), ByShape.mark28, ByShape.mark69, ByShape.template193, [
       (EN.Certificate.SharedKeys.v04151,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 28), (blockIndex 70), ByShape.mark28, ByShape.mark70, ByShape.template194, [
       (EN.Certificate.SharedKeys.v16802,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove165),
       (EN.Certificate.SharedKeys.v18322,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove663)]⟩,
     ⟨(blockIndex 28), (blockIndex 71), ByShape.mark28, ByShape.mark71, ByShape.template193, [
       (EN.Certificate.SharedKeys.v04163,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove15)]⟩,
     ⟨(blockIndex 28), (blockIndex 72), ByShape.mark28, ByShape.mark72, ByShape.template194, [
       (EN.Certificate.SharedKeys.v16798,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove165),
       (EN.Certificate.SharedKeys.v18316,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove663)]⟩,
     ⟨(blockIndex 28), (blockIndex 73), ByShape.mark28, ByShape.mark73, ByShape.template193, [
       (EN.Certificate.SharedKeys.v04162,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 28), (blockIndex 74), ByShape.mark28, ByShape.mark74, ByShape.template194, [
       (EN.Certificate.SharedKeys.v16804,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove165),
       (EN.Certificate.SharedKeys.v18323,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove663)]⟩,
     ⟨(blockIndex 28), (blockIndex 75), ByShape.mark28, ByShape.mark75, ByShape.template193, [
       (EN.Certificate.SharedKeys.v04169,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 28), (blockIndex 76), ByShape.mark28, ByShape.mark76, ByShape.template194, [
       (EN.Certificate.SharedKeys.v16805,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove165),
       (EN.Certificate.SharedKeys.v18325,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove663)]⟩,
     ⟨(blockIndex 28), (blockIndex 77), ByShape.mark28, ByShape.mark77, ByShape.template194, [
       (EN.Certificate.SharedKeys.v16807,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove165),
       (EN.Certificate.SharedKeys.v18327,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove663)]⟩,
     ⟨(blockIndex 28), (blockIndex 78), ByShape.mark28, ByShape.mark78, ByShape.template195, [
       (EN.Certificate.SharedKeys.v16836,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove169),
       (EN.Certificate.SharedKeys.v18347,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove666)]⟩,
     ⟨(blockIndex 28), (blockIndex 79), ByShape.mark28, ByShape.mark79, ByShape.template195, [
       (EN.Certificate.SharedKeys.v16846,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove169),
       (EN.Certificate.SharedKeys.v18358,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove667)]⟩,
     ⟨(blockIndex 28), (blockIndex 80), ByShape.mark28, ByShape.mark80, ByShape.template195, [
       (EN.Certificate.SharedKeys.v16842,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove169),
       (EN.Certificate.SharedKeys.v18359,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove666)]⟩,
     ⟨(blockIndex 28), (blockIndex 81), ByShape.mark28, ByShape.mark81, ByShape.template195, [
       (EN.Certificate.SharedKeys.v16848,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove169),
       (EN.Certificate.SharedKeys.v18360,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove667)]⟩,
     ⟨(blockIndex 28), (blockIndex 82), ByShape.mark28, ByShape.mark82, ByShape.template195, [
       (EN.Certificate.SharedKeys.v16842,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v18346,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove667)]⟩,
     ⟨(blockIndex 28), (blockIndex 83), ByShape.mark28, ByShape.mark83, ByShape.template195, [
       (EN.Certificate.SharedKeys.v16849,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove169),
       (EN.Certificate.SharedKeys.v18364,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove667)]⟩,
     ⟨(blockIndex 28), (blockIndex 84), ByShape.mark28, ByShape.mark84, ByShape.template195, [
       (EN.Certificate.SharedKeys.v16851,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove169),
       (EN.Certificate.SharedKeys.v18362,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove667)]⟩,
     ⟨(blockIndex 28), (blockIndex 85), ByShape.mark28, ByShape.mark85, ByShape.template196, [
       (EN.Certificate.SharedKeys.v17137,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove181),
       (EN.Certificate.SharedKeys.v18739,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove673)]⟩,
     ⟨(blockIndex 28), (blockIndex 86), ByShape.mark28, ByShape.mark86, ByShape.template196, [
       (EN.Certificate.SharedKeys.v17148,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove181),
       (EN.Certificate.SharedKeys.v18763,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove673)]⟩,
     ⟨(blockIndex 28), (blockIndex 87), ByShape.mark28, ByShape.mark87, ByShape.template196, [
       (EN.Certificate.SharedKeys.v17143,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove181),
       (EN.Certificate.SharedKeys.v18756,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove673)]⟩,
     ⟨(blockIndex 28), (blockIndex 88), ByShape.mark28, ByShape.mark88, ByShape.template196, [
       (EN.Certificate.SharedKeys.v17150,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove181),
       (EN.Certificate.SharedKeys.v18764,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove673)]⟩,
     ⟨(blockIndex 28), (blockIndex 89), ByShape.mark28, ByShape.mark89, ByShape.template196, [
       (EN.Certificate.SharedKeys.v17152,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove181),
       (EN.Certificate.SharedKeys.v18767,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove673)]⟩,
     ⟨(blockIndex 28), (blockIndex 90), ByShape.mark28, ByShape.mark90, ByShape.template196, [
       (EN.Certificate.SharedKeys.v17151,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove181),
       (EN.Certificate.SharedKeys.v18765,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove673)]⟩,
     ⟨(blockIndex 28), (blockIndex 91), ByShape.mark28, ByShape.mark91, ByShape.template196, [
       (EN.Certificate.SharedKeys.v17154,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove181),
       (EN.Certificate.SharedKeys.v18769,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove673)]⟩,
     ⟨(blockIndex 28), (blockIndex 92), ByShape.mark28, ByShape.mark92, ByShape.template197, [
       (EN.Certificate.SharedKeys.v17200,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove184),
       (EN.Certificate.SharedKeys.v18795,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove676)]⟩,
     ⟨(blockIndex 28), (blockIndex 93), ByShape.mark28, ByShape.mark93, ByShape.template197, [
       (EN.Certificate.SharedKeys.v17218,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove184),
       (EN.Certificate.SharedKeys.v18808,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove677)]⟩,
     ⟨(blockIndex 28), (blockIndex 94), ByShape.mark28, ByShape.mark94, ByShape.template197, [
       (EN.Certificate.SharedKeys.v17213,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove184),
       (EN.Certificate.SharedKeys.v18809,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove676)]⟩,
     ⟨(blockIndex 28), (blockIndex 95), ByShape.mark28, ByShape.mark95, ByShape.template197, [
       (EN.Certificate.SharedKeys.v17220,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove184),
       (EN.Certificate.SharedKeys.v18810,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove677)]⟩,
     ⟨(blockIndex 28), (blockIndex 96), ByShape.mark28, ByShape.mark96, ByShape.template197, [
       (EN.Certificate.SharedKeys.v17207,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove184),
       (EN.Certificate.SharedKeys.v18794,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove677)]⟩,
     ⟨(blockIndex 28), (blockIndex 97), ByShape.mark28, ByShape.mark97, ByShape.template197, [
       (EN.Certificate.SharedKeys.v17222,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove184),
       (EN.Certificate.SharedKeys.v18815,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove677)]⟩,
     ⟨(blockIndex 28), (blockIndex 98), ByShape.mark28, ByShape.mark98, ByShape.template197, [
       (EN.Certificate.SharedKeys.v17221,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove184),
       (EN.Certificate.SharedKeys.v18811,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove677)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives3136
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives3168


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 28), (blockIndex 99), ByShape.mark28, ByShape.mark99, ByShape.template197, [
      (EN.Certificate.SharedKeys.v17224,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove184),
      (EN.Certificate.SharedKeys.v18813,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove677)]⟩,
     ⟨(blockIndex 28), (blockIndex 100), ByShape.mark28, ByShape.mark100, ByShape.template198, [
       (EN.Certificate.SharedKeys.v18299,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove212),
       (EN.Certificate.SharedKeys.v19260,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove695)]⟩,
     ⟨(blockIndex 28), (blockIndex 101), ByShape.mark28, ByShape.mark101, ByShape.template198, [
       (EN.Certificate.SharedKeys.v18307,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove212),
       (EN.Certificate.SharedKeys.v19266,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove695)]⟩,
     ⟨(blockIndex 28), (blockIndex 102), ByShape.mark28, ByShape.mark102, ByShape.template198, [
       (EN.Certificate.SharedKeys.v18308,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove212),
       (EN.Certificate.SharedKeys.v19268,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove695)]⟩,
     ⟨(blockIndex 28), (blockIndex 103), ByShape.mark28, ByShape.mark103, ByShape.template198, [
       (EN.Certificate.SharedKeys.v18310,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove212),
       (EN.Certificate.SharedKeys.v19269,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove695)]⟩,
     ⟨(blockIndex 28), (blockIndex 104), ByShape.mark28, ByShape.mark104, ByShape.template198, [
       (EN.Certificate.SharedKeys.v18311,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove212),
       (EN.Certificate.SharedKeys.v19273,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove695)]⟩,
     ⟨(blockIndex 28), (blockIndex 105), ByShape.mark28, ByShape.mark105, ByShape.template198, [
       (EN.Certificate.SharedKeys.v18313,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove212),
       (EN.Certificate.SharedKeys.v19270,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove695)]⟩,
     ⟨(blockIndex 28), (blockIndex 106), ByShape.mark28, ByShape.mark106, ByShape.template198, [
       (EN.Certificate.SharedKeys.v18314,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove212),
       (EN.Certificate.SharedKeys.v19272,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove695)]⟩,
     ⟨(blockIndex 28), (blockIndex 107), ByShape.mark28, ByShape.mark107, ByShape.template199, [
       (EN.Certificate.SharedKeys.v18345,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove214),
       (EN.Certificate.SharedKeys.v19302,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove698)]⟩,
     ⟨(blockIndex 28), (blockIndex 108), ByShape.mark28, ByShape.mark108, ByShape.template199, [
       (EN.Certificate.SharedKeys.v18353,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove214),
       (EN.Certificate.SharedKeys.v19308,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove698)]⟩,
     ⟨(blockIndex 28), (blockIndex 109), ByShape.mark28, ByShape.mark109, ByShape.template199, [
       (EN.Certificate.SharedKeys.v18354,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove214),
       (EN.Certificate.SharedKeys.v19310,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove698)]⟩,
     ⟨(blockIndex 28), (blockIndex 110), ByShape.mark28, ByShape.mark110, ByShape.template199, [
       (EN.Certificate.SharedKeys.v18355,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove214),
       (EN.Certificate.SharedKeys.v19311,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove698)]⟩,
     ⟨(blockIndex 28), (blockIndex 111), ByShape.mark28, ByShape.mark111, ByShape.template199, [
       (EN.Certificate.SharedKeys.v18345,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove215),
       (EN.Certificate.SharedKeys.v19295,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove698)]⟩,
     ⟨(blockIndex 28), (blockIndex 112), ByShape.mark28, ByShape.mark112, ByShape.template199, [
       (EN.Certificate.SharedKeys.v18356,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove214),
       (EN.Certificate.SharedKeys.v19315,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove698)]⟩,
     ⟨(blockIndex 28), (blockIndex 113), ByShape.mark28, ByShape.mark113, ByShape.template199, [
       (EN.Certificate.SharedKeys.v18356,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove215),
       (EN.Certificate.SharedKeys.v19312,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove698)]⟩,
     ⟨(blockIndex 28), (blockIndex 114), ByShape.mark28, ByShape.mark114, ByShape.template199, [
       (EN.Certificate.SharedKeys.v18357,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove215),
       (EN.Certificate.SharedKeys.v19314,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove698)]⟩,
     ⟨(blockIndex 28), (blockIndex 115), ByShape.mark28, ByShape.mark115, ByShape.template200, [
       (EN.Certificate.SharedKeys.v18737,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove221),
       (EN.Certificate.SharedKeys.v19803,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove705)]⟩,
     ⟨(blockIndex 28), (blockIndex 116), ByShape.mark28, ByShape.mark116, ByShape.template200, [
       (EN.Certificate.SharedKeys.v18746,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove221),
       (EN.Certificate.SharedKeys.v19810,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove705)]⟩,
     ⟨(blockIndex 28), (blockIndex 117), ByShape.mark28, ByShape.mark117, ByShape.template200, [
       (EN.Certificate.SharedKeys.v18747,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove221),
       (EN.Certificate.SharedKeys.v19812,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove705)]⟩,
     ⟨(blockIndex 28), (blockIndex 118), ByShape.mark28, ByShape.mark118, ByShape.template200, [
       (EN.Certificate.SharedKeys.v18749,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove221),
       (EN.Certificate.SharedKeys.v19813,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove705)]⟩,
     ⟨(blockIndex 28), (blockIndex 119), ByShape.mark28, ByShape.mark119, ByShape.template200, [
       (EN.Certificate.SharedKeys.v18751,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove221),
       (EN.Certificate.SharedKeys.v19818,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove705)]⟩,
     ⟨(blockIndex 28), (blockIndex 120), ByShape.mark28, ByShape.mark120, ByShape.template200, [
       (EN.Certificate.SharedKeys.v18750,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove221),
       (EN.Certificate.SharedKeys.v19814,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove705)]⟩,
     ⟨(blockIndex 28), (blockIndex 121), ByShape.mark28, ByShape.mark121, ByShape.template200, [
       (EN.Certificate.SharedKeys.v18753,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove221),
       (EN.Certificate.SharedKeys.v19815,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove705)]⟩,
     ⟨(blockIndex 28), (blockIndex 122), ByShape.mark28, ByShape.mark122, ByShape.template200, [
       (EN.Certificate.SharedKeys.v18754,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove221),
       (EN.Certificate.SharedKeys.v19817,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove705)]⟩,
     ⟨(blockIndex 28), (blockIndex 123), ByShape.mark28, ByShape.mark123, ByShape.template201, [
       (EN.Certificate.SharedKeys.v18793,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove223),
       (EN.Certificate.SharedKeys.v19854,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove708)]⟩,
     ⟨(blockIndex 28), (blockIndex 124), ByShape.mark28, ByShape.mark124, ByShape.template201, [
       (EN.Certificate.SharedKeys.v18802,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove223),
       (EN.Certificate.SharedKeys.v19861,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove708)]⟩,
     ⟨(blockIndex 28), (blockIndex 125), ByShape.mark28, ByShape.mark125, ByShape.template201, [
       (EN.Certificate.SharedKeys.v18803,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove223),
       (EN.Certificate.SharedKeys.v19863,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove708)]⟩,
     ⟨(blockIndex 28), (blockIndex 126), ByShape.mark28, ByShape.mark126, ByShape.template201, [
       (EN.Certificate.SharedKeys.v18804,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove223),
       (EN.Certificate.SharedKeys.v19864,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove708)]⟩,
     ⟨(blockIndex 28), (blockIndex 127), ByShape.mark28, ByShape.mark127, ByShape.template201, [
       (EN.Certificate.SharedKeys.v18793,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove224),
       (EN.Certificate.SharedKeys.v19846,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove708)]⟩,
     ⟨(blockIndex 28), (blockIndex 128), ByShape.mark28, ByShape.mark128, ByShape.template201, [
       (EN.Certificate.SharedKeys.v18806,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove223),
       (EN.Certificate.SharedKeys.v19869,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove708)]⟩,
     ⟨(blockIndex 28), (blockIndex 129), ByShape.mark28, ByShape.mark129, ByShape.template201, [
       (EN.Certificate.SharedKeys.v18805,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove223),
       (EN.Certificate.SharedKeys.v19865,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove708)]⟩,
     ⟨(blockIndex 28), (blockIndex 130), ByShape.mark28, ByShape.mark130, ByShape.template201, [
       (EN.Certificate.SharedKeys.v18806,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove224),
       (EN.Certificate.SharedKeys.v19866,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove708)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives3168
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives3200


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 28), (blockIndex 131), ByShape.mark28, ByShape.mark131, ByShape.template201, [
      (EN.Certificate.SharedKeys.v18807,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove224),
      (EN.Certificate.SharedKeys.v19868,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove708)]⟩,
     ⟨(blockIndex 28), (blockIndex 197), ByShape.mark28, ByShape.mark197, ByShape.template202, [
       (EN.Certificate.SharedKeys.v19906,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove394),
       (EN.Certificate.SharedKeys.v20277,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove872)]⟩,
     ⟨(blockIndex 28), (blockIndex 198), ByShape.mark28, ByShape.mark198, ByShape.template202, [
       (EN.Certificate.SharedKeys.v19915,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove394),
       (EN.Certificate.SharedKeys.v20290,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove872)]⟩,
     ⟨(blockIndex 28), (blockIndex 199), ByShape.mark28, ByShape.mark199, ByShape.template202, [
       (EN.Certificate.SharedKeys.v19911,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove394),
       (EN.Certificate.SharedKeys.v20291,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove872)]⟩,
     ⟨(blockIndex 28), (blockIndex 201), ByShape.mark28, ByShape.mark201, ByShape.template202, [
       (EN.Certificate.SharedKeys.v19917,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove394),
       (EN.Certificate.SharedKeys.v20295,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove872)]⟩,
     ⟨(blockIndex 28), (blockIndex 202), ByShape.mark28, ByShape.mark202, ByShape.template202, [
       (EN.Certificate.SharedKeys.v19919,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove394),
       (EN.Certificate.SharedKeys.v20293,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove872)]⟩,
     ⟨(blockIndex 28), (blockIndex 204), ByShape.mark28, ByShape.mark204, ByShape.template203, [
       (EN.Certificate.SharedKeys.v19928,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove397),
       (EN.Certificate.SharedKeys.v20325,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove874)]⟩,
     ⟨(blockIndex 28), (blockIndex 205), ByShape.mark28, ByShape.mark205, ByShape.template203, [
       (EN.Certificate.SharedKeys.v19931,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove399),
       (EN.Certificate.SharedKeys.v20338,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove874)]⟩,
     ⟨(blockIndex 28), (blockIndex 206), ByShape.mark28, ByShape.mark206, ByShape.template203, [
       (EN.Certificate.SharedKeys.v19933,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove397),
       (EN.Certificate.SharedKeys.v20339,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove874)]⟩,
     ⟨(blockIndex 28), (blockIndex 208), ByShape.mark28, ByShape.mark208, ByShape.template203, [
       (EN.Certificate.SharedKeys.v19927,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove399),
       (EN.Certificate.SharedKeys.v20317,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove874)]⟩,
     ⟨(blockIndex 28), (blockIndex 209), ByShape.mark28, ByShape.mark209, ByShape.template203, [
       (EN.Certificate.SharedKeys.v19935,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove399),
       (EN.Certificate.SharedKeys.v20343,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove874)]⟩,
     ⟨(blockIndex 28), (blockIndex 210), ByShape.mark28, ByShape.mark210, ByShape.template203, [
       (EN.Certificate.SharedKeys.v19934,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove399),
       (EN.Certificate.SharedKeys.v20341,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove874)]⟩,
     ⟨(blockIndex 28), (blockIndex 212), ByShape.mark28, ByShape.mark212, ByShape.template204, [
       (EN.Certificate.SharedKeys.v19954,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove404),
       (EN.Certificate.SharedKeys.v20552,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove883)]⟩,
     ⟨(blockIndex 28), (blockIndex 213), ByShape.mark28, ByShape.mark213, ByShape.template204, [
       (EN.Certificate.SharedKeys.v19965,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove404),
       (EN.Certificate.SharedKeys.v20567,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove883)]⟩,
     ⟨(blockIndex 28), (blockIndex 214), ByShape.mark28, ByShape.mark214, ByShape.template204, [
       (EN.Certificate.SharedKeys.v19960,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove404),
       (EN.Certificate.SharedKeys.v20568,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove883)]⟩,
     ⟨(blockIndex 28), (blockIndex 216), ByShape.mark28, ByShape.mark216, ByShape.template204, [
       (EN.Certificate.SharedKeys.v19968,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove404),
       (EN.Certificate.SharedKeys.v20573,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove883)]⟩,
     ⟨(blockIndex 28), (blockIndex 217), ByShape.mark28, ByShape.mark217, ByShape.template204, [
       (EN.Certificate.SharedKeys.v19967,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove404),
       (EN.Certificate.SharedKeys.v20569,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove883)]⟩,
     ⟨(blockIndex 28), (blockIndex 218), ByShape.mark28, ByShape.mark218, ByShape.template204, [
       (EN.Certificate.SharedKeys.v19970,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove404),
       (EN.Certificate.SharedKeys.v20571,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove883)]⟩,
     ⟨(blockIndex 28), (blockIndex 220), ByShape.mark28, ByShape.mark220, ByShape.template205, [
       (EN.Certificate.SharedKeys.v19982,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove407),
       (EN.Certificate.SharedKeys.v20610,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove886)]⟩,
     ⟨(blockIndex 28), (blockIndex 221), ByShape.mark28, ByShape.mark221, ByShape.template205, [
       (EN.Certificate.SharedKeys.v19986,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove409),
       (EN.Certificate.SharedKeys.v20625,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove886)]⟩,
     ⟨(blockIndex 28), (blockIndex 222), ByShape.mark28, ByShape.mark222, ByShape.template205, [
       (EN.Certificate.SharedKeys.v19988,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove407),
       (EN.Certificate.SharedKeys.v20626,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove886)]⟩,
     ⟨(blockIndex 28), (blockIndex 224), ByShape.mark28, ByShape.mark224, ByShape.template205, [
       (EN.Certificate.SharedKeys.v19981,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove409),
       (EN.Certificate.SharedKeys.v20601,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove886)]⟩,
     ⟨(blockIndex 28), (blockIndex 225), ByShape.mark28, ByShape.mark225, ByShape.template205, [
       (EN.Certificate.SharedKeys.v19991,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove409),
       (EN.Certificate.SharedKeys.v20631,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove886)]⟩,
     ⟨(blockIndex 28), (blockIndex 226), ByShape.mark28, ByShape.mark226, ByShape.template205, [
       (EN.Certificate.SharedKeys.v19989,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove409),
       (EN.Certificate.SharedKeys.v20627,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove886)]⟩,
     ⟨(blockIndex 28), (blockIndex 227), ByShape.mark28, ByShape.mark227, ByShape.template205, [
       (EN.Certificate.SharedKeys.v19990,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove409),
       (EN.Certificate.SharedKeys.v20629,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove886)]⟩,
     ⟨(blockIndex 28), (blockIndex 229), ByShape.mark28, ByShape.mark229, ByShape.template206, [
       (EN.Certificate.SharedKeys.v20276,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove432),
       (EN.Certificate.SharedKeys.v20691,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove907)]⟩,
     ⟨(blockIndex 28), (blockIndex 230), ByShape.mark28, ByShape.mark230, ByShape.template206, [
       (EN.Certificate.SharedKeys.v20283,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove432),
       (EN.Certificate.SharedKeys.v20696,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove907)]⟩,
     ⟨(blockIndex 28), (blockIndex 231), ByShape.mark28, ByShape.mark231, ByShape.template206, [
       (EN.Certificate.SharedKeys.v20285,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove432),
       (EN.Certificate.SharedKeys.v20698,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove907)]⟩,
     ⟨(blockIndex 28), (blockIndex 233), ByShape.mark28, ByShape.mark233, ByShape.template206, [
       (EN.Certificate.SharedKeys.v20288,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove432),
       (EN.Certificate.SharedKeys.v20702,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove907)]⟩,
     ⟨(blockIndex 28), (blockIndex 234), ByShape.mark28, ByShape.mark234, ByShape.template206, [
       (EN.Certificate.SharedKeys.v20286,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove432),
       (EN.Certificate.SharedKeys.v20699,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove907)]⟩,
     ⟨(blockIndex 28), (blockIndex 235), ByShape.mark28, ByShape.mark235, ByShape.template206, [
       (EN.Certificate.SharedKeys.v20287,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove432),
       (EN.Certificate.SharedKeys.v20701,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove907)]⟩,
     ⟨(blockIndex 28), (blockIndex 237), ByShape.mark28, ByShape.mark237, ByShape.template207, [
       (EN.Certificate.SharedKeys.v20324,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove434),
       (EN.Certificate.SharedKeys.v20728,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove911)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives3200
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives3232


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 28), (blockIndex 238), ByShape.mark28, ByShape.mark238, ByShape.template207, [
      (EN.Certificate.SharedKeys.v20331,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove434),
      (EN.Certificate.SharedKeys.v20733,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove911)]⟩,
     ⟨(blockIndex 28), (blockIndex 239), ByShape.mark28, ByShape.mark239, ByShape.template207, [
       (EN.Certificate.SharedKeys.v20333,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove434),
       (EN.Certificate.SharedKeys.v20735,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove911)]⟩,
     ⟨(blockIndex 28), (blockIndex 241), ByShape.mark28, ByShape.mark241, ByShape.template207, [
       (EN.Certificate.SharedKeys.v20316,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove434),
       (EN.Certificate.SharedKeys.v20722,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove911)]⟩,
     ⟨(blockIndex 28), (blockIndex 242), ByShape.mark28, ByShape.mark242, ByShape.template207, [
       (EN.Certificate.SharedKeys.v20336,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove434),
       (EN.Certificate.SharedKeys.v20739,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove911)]⟩,
     ⟨(blockIndex 28), (blockIndex 243), ByShape.mark28, ByShape.mark243, ByShape.template207, [
       (EN.Certificate.SharedKeys.v20334,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove434),
       (EN.Certificate.SharedKeys.v20736,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove911)]⟩,
     ⟨(blockIndex 28), (blockIndex 244), ByShape.mark28, ByShape.mark244, ByShape.template207, [
       (EN.Certificate.SharedKeys.v20335,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove434),
       (EN.Certificate.SharedKeys.v20738,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove911)]⟩,
     ⟨(blockIndex 28), (blockIndex 246), ByShape.mark28, ByShape.mark246, ByShape.template208, [
       (EN.Certificate.SharedKeys.v20551,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove439),
       (EN.Certificate.SharedKeys.v20758,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove925)]⟩,
     ⟨(blockIndex 28), (blockIndex 247), ByShape.mark28, ByShape.mark247, ByShape.template208, [
       (EN.Certificate.SharedKeys.v20559,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove439),
       (EN.Certificate.SharedKeys.v20764,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove925)]⟩,
     ⟨(blockIndex 28), (blockIndex 248), ByShape.mark28, ByShape.mark248, ByShape.template208, [
       (EN.Certificate.SharedKeys.v20561,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove439),
       (EN.Certificate.SharedKeys.v20766,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove925)]⟩,
     ⟨(blockIndex 28), (blockIndex 250), ByShape.mark28, ByShape.mark250, ByShape.template208, [
       (EN.Certificate.SharedKeys.v20565,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove439),
       (EN.Certificate.SharedKeys.v20770,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove925)]⟩,
     ⟨(blockIndex 28), (blockIndex 251), ByShape.mark28, ByShape.mark251, ByShape.template208, [
       (EN.Certificate.SharedKeys.v20562,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove439),
       (EN.Certificate.SharedKeys.v20761,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove927)]⟩,
     ⟨(blockIndex 28), (blockIndex 252), ByShape.mark28, ByShape.mark252, ByShape.template208, [
       (EN.Certificate.SharedKeys.v20563,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove439),
       (EN.Certificate.SharedKeys.v20767,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove925)]⟩,
     ⟨(blockIndex 28), (blockIndex 253), ByShape.mark28, ByShape.mark253, ByShape.template208, [
       (EN.Certificate.SharedKeys.v20564,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove439),
       (EN.Certificate.SharedKeys.v20769,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove925)]⟩,
     ⟨(blockIndex 28), (blockIndex 255), ByShape.mark28, ByShape.mark255, ByShape.template209, [
       (EN.Certificate.SharedKeys.v20609,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove442),
       (EN.Certificate.SharedKeys.v20785,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove931)]⟩,
     ⟨(blockIndex 28), (blockIndex 256), ByShape.mark28, ByShape.mark256, ByShape.template209, [
       (EN.Certificate.SharedKeys.v20617,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove442),
       (EN.Certificate.SharedKeys.v20791,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove931)]⟩,
     ⟨(blockIndex 28), (blockIndex 257), ByShape.mark28, ByShape.mark257, ByShape.template209, [
       (EN.Certificate.SharedKeys.v20619,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove442),
       (EN.Certificate.SharedKeys.v20793,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove931)]⟩,
     ⟨(blockIndex 28), (blockIndex 259), ByShape.mark28, ByShape.mark259, ByShape.template209, [
       (EN.Certificate.SharedKeys.v20600,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove442),
       (EN.Certificate.SharedKeys.v20781,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove931)]⟩,
     ⟨(blockIndex 28), (blockIndex 260), ByShape.mark28, ByShape.mark260, ByShape.template209, [
       (EN.Certificate.SharedKeys.v20623,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove442),
       (EN.Certificate.SharedKeys.v20797,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove931)]⟩,
     ⟨(blockIndex 28), (blockIndex 261), ByShape.mark28, ByShape.mark261, ByShape.template209, [
       (EN.Certificate.SharedKeys.v20620,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove442),
       (EN.Certificate.SharedKeys.v20788,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove933)]⟩,
     ⟨(blockIndex 28), (blockIndex 262), ByShape.mark28, ByShape.mark262, ByShape.template209, [
       (EN.Certificate.SharedKeys.v20621,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove442),
       (EN.Certificate.SharedKeys.v20794,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove931)]⟩,
     ⟨(blockIndex 28), (blockIndex 263), ByShape.mark28, ByShape.mark263, ByShape.template209, [
       (EN.Certificate.SharedKeys.v20622,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove442),
       (EN.Certificate.SharedKeys.v20796,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove931)]⟩,
     ⟨(blockIndex 29), (blockIndex 29), ByShape.mark29, ByShape.mark29, ByShape.template189, [
       (EN.Certificate.SharedKeys.v16084,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove120),
       (EN.Certificate.SharedKeys.v16661,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove616)]⟩,
     ⟨(blockIndex 29), (blockIndex 30), ByShape.mark29, ByShape.mark30, ByShape.template189, [
       (EN.Certificate.SharedKeys.v16085,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove120),
       (EN.Certificate.SharedKeys.v16662,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove616)]⟩,
     ⟨(blockIndex 29), (blockIndex 31), ByShape.mark29, ByShape.mark31, ByShape.template189, [
       (EN.Certificate.SharedKeys.v16081,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove123),
       (EN.Certificate.SharedKeys.v16651,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove617)]⟩,
     ⟨(blockIndex 29), (blockIndex 32), ByShape.mark29, ByShape.mark32, ByShape.template189, [
       (EN.Certificate.SharedKeys.v16086,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove120),
       (EN.Certificate.SharedKeys.v16664,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove616)]⟩,
     ⟨(blockIndex 29), (blockIndex 33), ByShape.mark29, ByShape.mark33, ByShape.template189, [
       (EN.Certificate.SharedKeys.v16086,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove123),
       (EN.Certificate.SharedKeys.v16663,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove617)]⟩,
     ⟨(blockIndex 29), (blockIndex 47), ByShape.mark29, ByShape.mark47, ByShape.template190, [
       (EN.Certificate.SharedKeys.v16390,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove131),
       (EN.Certificate.SharedKeys.v17726,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove627)]⟩,
     ⟨(blockIndex 29), (blockIndex 48), ByShape.mark29, ByShape.mark48, ByShape.template190, [
       (EN.Certificate.SharedKeys.v16391,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove131),
       (EN.Certificate.SharedKeys.v17727,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove627)]⟩,
     ⟨(blockIndex 29), (blockIndex 49), ByShape.mark29, ByShape.mark49, ByShape.template190, [
       (EN.Certificate.SharedKeys.v16386,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove131),
       (EN.Certificate.SharedKeys.v17723,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove626)]⟩,
     ⟨(blockIndex 29), (blockIndex 50), ByShape.mark29, ByShape.mark50, ByShape.template190, [
       (EN.Certificate.SharedKeys.v16392,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove131),
       (EN.Certificate.SharedKeys.v17728,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove627)]⟩,
     ⟨(blockIndex 29), (blockIndex 51), ByShape.mark29, ByShape.mark51, ByShape.template190, [
       (EN.Certificate.SharedKeys.v16393,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove132),
       (EN.Certificate.SharedKeys.v17728,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove629)]⟩,
     ⟨(blockIndex 29), (blockIndex 52), ByShape.mark29, ByShape.mark52, ByShape.template191, [
       (EN.Certificate.SharedKeys.v16582,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove144),
       (EN.Certificate.SharedKeys.v17869,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove634)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives3232
end
end
end

/- ENReplay.Batches.ProofsBlock316.B0015 -/
section
section
section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives3264


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 29), (blockIndex 53), ByShape.mark29, ByShape.mark53, ByShape.template191, [
      (EN.Certificate.SharedKeys.v16589,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove144),
      (EN.Certificate.SharedKeys.v17875,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove634)]⟩,
     ⟨(blockIndex 29), (blockIndex 54), ByShape.mark29, ByShape.mark54, ByShape.template191, [
       (EN.Certificate.SharedKeys.v16600,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove144),
       (EN.Certificate.SharedKeys.v17881,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove634)]⟩,
     ⟨(blockIndex 29), (blockIndex 55), ByShape.mark29, ByShape.mark55, ByShape.template191, [
       (EN.Certificate.SharedKeys.v16601,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove144),
       (EN.Certificate.SharedKeys.v17882,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove634)]⟩,
     ⟨(blockIndex 29), (blockIndex 56), ByShape.mark29, ByShape.mark56, ByShape.template191, [
       (EN.Certificate.SharedKeys.v16602,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove144),
       (EN.Certificate.SharedKeys.v17884,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove634)]⟩,
     ⟨(blockIndex 29), (blockIndex 57), ByShape.mark29, ByShape.mark57, ByShape.template191, [
       (EN.Certificate.SharedKeys.v16603,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove144),
       (EN.Certificate.SharedKeys.v17883,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove634)]⟩,
     ⟨(blockIndex 29), (blockIndex 58), ByShape.mark29, ByShape.mark58, ByShape.template191, [
       (EN.Certificate.SharedKeys.v16605,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove144),
       (EN.Certificate.SharedKeys.v17885,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove634)]⟩,
     ⟨(blockIndex 29), (blockIndex 59), ByShape.mark29, ByShape.mark59, ByShape.template192, [
       (EN.Certificate.SharedKeys.v16644,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove147),
       (EN.Certificate.SharedKeys.v17898,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove638)]⟩,
     ⟨(blockIndex 29), (blockIndex 60), ByShape.mark29, ByShape.mark60, ByShape.template192, [
       (EN.Certificate.SharedKeys.v16651,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove147),
       (EN.Certificate.SharedKeys.v17904,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove638)]⟩,
     ⟨(blockIndex 29), (blockIndex 61), ByShape.mark29, ByShape.mark61, ByShape.template192, [
       (EN.Certificate.SharedKeys.v16661,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove147),
       (EN.Certificate.SharedKeys.v17908,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove638)]⟩,
     ⟨(blockIndex 29), (blockIndex 62), ByShape.mark29, ByShape.mark62, ByShape.template192, [
       (EN.Certificate.SharedKeys.v16662,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove147),
       (EN.Certificate.SharedKeys.v17909,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove638)]⟩,
     ⟨(blockIndex 29), (blockIndex 63), ByShape.mark29, ByShape.mark63, ByShape.template192, [
       (EN.Certificate.SharedKeys.v16651,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove148),
       (EN.Certificate.SharedKeys.v17898,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove640)]⟩,
     ⟨(blockIndex 29), (blockIndex 64), ByShape.mark29, ByShape.mark64, ByShape.template192, [
       (EN.Certificate.SharedKeys.v16663,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove147),
       (EN.Certificate.SharedKeys.v17911,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove638)]⟩,
     ⟨(blockIndex 29), (blockIndex 65), ByShape.mark29, ByShape.mark65, ByShape.template192, [
       (EN.Certificate.SharedKeys.v16663,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove148),
       (EN.Certificate.SharedKeys.v17910,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove638)]⟩,
     ⟨(blockIndex 29), (blockIndex 66), ByShape.mark29, ByShape.mark66, ByShape.template192, [
       (EN.Certificate.SharedKeys.v16665,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove147),
       (EN.Certificate.SharedKeys.v17911,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove640)]⟩,
     ⟨(blockIndex 29), (blockIndex 67), ByShape.mark29, ByShape.mark67, ByShape.template193, [
       (EN.Certificate.SharedKeys.v04140,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove15)]⟩,
     ⟨(blockIndex 29), (blockIndex 68), ByShape.mark29, ByShape.mark68, ByShape.template194, [
       (EN.Certificate.SharedKeys.v16792,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove165),
       (EN.Certificate.SharedKeys.v18300,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove663)]⟩,
     ⟨(blockIndex 29), (blockIndex 69), ByShape.mark29, ByShape.mark69, ByShape.template193, [
       (EN.Certificate.SharedKeys.v04163,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove15)]⟩,
     ⟨(blockIndex 29), (blockIndex 70), ByShape.mark29, ByShape.mark70, ByShape.template194, [
       (EN.Certificate.SharedKeys.v16798,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove165),
       (EN.Certificate.SharedKeys.v18316,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove663)]⟩,
     ⟨(blockIndex 29), (blockIndex 71), ByShape.mark29, ByShape.mark71, ByShape.template193, [
       (EN.Certificate.SharedKeys.v04182,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove15)]⟩,
     ⟨(blockIndex 29), (blockIndex 72), ByShape.mark29, ByShape.mark72, ByShape.template194, [
       (EN.Certificate.SharedKeys.v16797,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove165),
       (EN.Certificate.SharedKeys.v18315,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove663)]⟩,
     ⟨(blockIndex 29), (blockIndex 73), ByShape.mark29, ByShape.mark73, ByShape.template193, [
       (EN.Certificate.SharedKeys.v04187,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 29), (blockIndex 74), ByShape.mark29, ByShape.mark74, ByShape.template194, [
       (EN.Certificate.SharedKeys.v16799,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove165),
       (EN.Certificate.SharedKeys.v18317,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove663)]⟩,
     ⟨(blockIndex 29), (blockIndex 75), ByShape.mark29, ByShape.mark75, ByShape.template193, [
       (EN.Certificate.SharedKeys.v04193,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove15)]⟩,
     ⟨(blockIndex 29), (blockIndex 76), ByShape.mark29, ByShape.mark76, ByShape.template194, [
       (EN.Certificate.SharedKeys.v16800,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove165),
       (EN.Certificate.SharedKeys.v18319,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove663)]⟩,
     ⟨(blockIndex 29), (blockIndex 77), ByShape.mark29, ByShape.mark77, ByShape.template194, [
       (EN.Certificate.SharedKeys.v16801,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove165),
       (EN.Certificate.SharedKeys.v18321,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove663)]⟩,
     ⟨(blockIndex 29), (blockIndex 78), ByShape.mark29, ByShape.mark78, ByShape.template195, [
       (EN.Certificate.SharedKeys.v16835,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove169),
       (EN.Certificate.SharedKeys.v18346,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove666)]⟩,
     ⟨(blockIndex 29), (blockIndex 79), ByShape.mark29, ByShape.mark79, ByShape.template195, [
       (EN.Certificate.SharedKeys.v16842,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove169),
       (EN.Certificate.SharedKeys.v18359,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove666)]⟩,
     ⟨(blockIndex 29), (blockIndex 80), ByShape.mark29, ByShape.mark80, ByShape.template195, [
       (EN.Certificate.SharedKeys.v16840,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove169),
       (EN.Certificate.SharedKeys.v18358,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove666)]⟩,
     ⟨(blockIndex 29), (blockIndex 81), ByShape.mark29, ByShape.mark81, ByShape.template195, [
       (EN.Certificate.SharedKeys.v16843,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove169),
       (EN.Certificate.SharedKeys.v18360,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove666)]⟩,
     ⟨(blockIndex 29), (blockIndex 82), ByShape.mark29, ByShape.mark82, ByShape.template195, [
       (EN.Certificate.SharedKeys.v16841,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove169),
       (EN.Certificate.SharedKeys.v18347,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove667)]⟩,
     ⟨(blockIndex 29), (blockIndex 83), ByShape.mark29, ByShape.mark83, ByShape.template195, [
       (EN.Certificate.SharedKeys.v16844,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove169),
       (EN.Certificate.SharedKeys.v18362,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove666)]⟩,
     ⟨(blockIndex 29), (blockIndex 84), ByShape.mark29, ByShape.mark84, ByShape.template195, [
       (EN.Certificate.SharedKeys.v16845,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove169),
       (EN.Certificate.SharedKeys.v18364,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove666)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives3264
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives3296


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 29), (blockIndex 85), ByShape.mark29, ByShape.mark85, ByShape.template196, [
      (EN.Certificate.SharedKeys.v17136,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove181),
      (EN.Certificate.SharedKeys.v18738,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove673)]⟩,
     ⟨(blockIndex 29), (blockIndex 86), ByShape.mark29, ByShape.mark86, ByShape.template196, [
       (EN.Certificate.SharedKeys.v17143,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove181),
       (EN.Certificate.SharedKeys.v18756,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove673)]⟩,
     ⟨(blockIndex 29), (blockIndex 87), ByShape.mark29, ByShape.mark87, ByShape.template196, [
       (EN.Certificate.SharedKeys.v17142,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove181),
       (EN.Certificate.SharedKeys.v18755,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove673)]⟩,
     ⟨(blockIndex 29), (blockIndex 88), ByShape.mark29, ByShape.mark88, ByShape.template196, [
       (EN.Certificate.SharedKeys.v17144,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove181),
       (EN.Certificate.SharedKeys.v18757,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove673)]⟩,
     ⟨(blockIndex 29), (blockIndex 89), ByShape.mark29, ByShape.mark89, ByShape.template196, [
       (EN.Certificate.SharedKeys.v17146,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove181),
       (EN.Certificate.SharedKeys.v18760,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove673)]⟩,
     ⟨(blockIndex 29), (blockIndex 90), ByShape.mark29, ByShape.mark90, ByShape.template196, [
       (EN.Certificate.SharedKeys.v17145,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove181),
       (EN.Certificate.SharedKeys.v18758,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove673)]⟩,
     ⟨(blockIndex 29), (blockIndex 91), ByShape.mark29, ByShape.mark91, ByShape.template196, [
       (EN.Certificate.SharedKeys.v17147,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove181),
       (EN.Certificate.SharedKeys.v18762,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove673)]⟩,
     ⟨(blockIndex 29), (blockIndex 92), ByShape.mark29, ByShape.mark92, ByShape.template197, [
       (EN.Certificate.SharedKeys.v17199,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove184),
       (EN.Certificate.SharedKeys.v18794,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove676)]⟩,
     ⟨(blockIndex 29), (blockIndex 93), ByShape.mark29, ByShape.mark93, ByShape.template197, [
       (EN.Certificate.SharedKeys.v17213,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove184),
       (EN.Certificate.SharedKeys.v18809,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove676)]⟩,
     ⟨(blockIndex 29), (blockIndex 94), ByShape.mark29, ByShape.mark94, ByShape.template197, [
       (EN.Certificate.SharedKeys.v17212,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove184),
       (EN.Certificate.SharedKeys.v18808,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove676)]⟩,
     ⟨(blockIndex 29), (blockIndex 95), ByShape.mark29, ByShape.mark95, ByShape.template197, [
       (EN.Certificate.SharedKeys.v17214,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove184),
       (EN.Certificate.SharedKeys.v18810,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove676)]⟩,
     ⟨(blockIndex 29), (blockIndex 96), ByShape.mark29, ByShape.mark96, ByShape.template197, [
       (EN.Certificate.SharedKeys.v17206,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove184),
       (EN.Certificate.SharedKeys.v18795,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove677)]⟩,
     ⟨(blockIndex 29), (blockIndex 97), ByShape.mark29, ByShape.mark97, ByShape.template197, [
       (EN.Certificate.SharedKeys.v17216,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove184),
       (EN.Certificate.SharedKeys.v18813,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove676)]⟩,
     ⟨(blockIndex 29), (blockIndex 98), ByShape.mark29, ByShape.mark98, ByShape.template197, [
       (EN.Certificate.SharedKeys.v17215,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove184),
       (EN.Certificate.SharedKeys.v18811,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove676)]⟩,
     ⟨(blockIndex 29), (blockIndex 99), ByShape.mark29, ByShape.mark99, ByShape.template197, [
       (EN.Certificate.SharedKeys.v17217,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove184),
       (EN.Certificate.SharedKeys.v18815,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove676)]⟩,
     ⟨(blockIndex 29), (blockIndex 100), ByShape.mark29, ByShape.mark100, ByShape.template198, [
       (EN.Certificate.SharedKeys.v18300,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove212),
       (EN.Certificate.SharedKeys.v19261,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove695)]⟩,
     ⟨(blockIndex 29), (blockIndex 101), ByShape.mark29, ByShape.mark101, ByShape.template198, [
       (EN.Certificate.SharedKeys.v18308,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove212),
       (EN.Certificate.SharedKeys.v19268,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove695)]⟩,
     ⟨(blockIndex 29), (blockIndex 102), ByShape.mark29, ByShape.mark102, ByShape.template198, [
       (EN.Certificate.SharedKeys.v18315,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove212),
       (EN.Certificate.SharedKeys.v19275,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove695)]⟩,
     ⟨(blockIndex 29), (blockIndex 103), ByShape.mark29, ByShape.mark103, ByShape.template198, [
       (EN.Certificate.SharedKeys.v18317,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove212),
       (EN.Certificate.SharedKeys.v19276,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove695)]⟩,
     ⟨(blockIndex 29), (blockIndex 104), ByShape.mark29, ByShape.mark104, ByShape.template198, [
       (EN.Certificate.SharedKeys.v18318,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove212),
       (EN.Certificate.SharedKeys.v19279,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove695)]⟩,
     ⟨(blockIndex 29), (blockIndex 105), ByShape.mark29, ByShape.mark105, ByShape.template198, [
       (EN.Certificate.SharedKeys.v18320,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove212),
       (EN.Certificate.SharedKeys.v19277,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove695)]⟩,
     ⟨(blockIndex 29), (blockIndex 106), ByShape.mark29, ByShape.mark106, ByShape.template198, [
       (EN.Certificate.SharedKeys.v18321,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove212),
       (EN.Certificate.SharedKeys.v19278,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove695)]⟩,
     ⟨(blockIndex 29), (blockIndex 107), ByShape.mark29, ByShape.mark107, ByShape.template199, [
       (EN.Certificate.SharedKeys.v18346,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove214),
       (EN.Certificate.SharedKeys.v19303,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove698)]⟩,
     ⟨(blockIndex 29), (blockIndex 108), ByShape.mark29, ByShape.mark108, ByShape.template199, [
       (EN.Certificate.SharedKeys.v18354,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove214),
       (EN.Certificate.SharedKeys.v19310,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove698)]⟩,
     ⟨(blockIndex 29), (blockIndex 109), ByShape.mark29, ByShape.mark109, ByShape.template199, [
       (EN.Certificate.SharedKeys.v18358,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove214),
       (EN.Certificate.SharedKeys.v19317,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove698)]⟩,
     ⟨(blockIndex 29), (blockIndex 110), ByShape.mark29, ByShape.mark110, ByShape.template199, [
       (EN.Certificate.SharedKeys.v18360,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove214),
       (EN.Certificate.SharedKeys.v19318,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove698)]⟩,
     ⟨(blockIndex 29), (blockIndex 111), ByShape.mark29, ByShape.mark111, ByShape.template199, [
       (EN.Certificate.SharedKeys.v18347,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove215),
       (EN.Certificate.SharedKeys.v19296,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove698)]⟩,
     ⟨(blockIndex 29), (blockIndex 112), ByShape.mark29, ByShape.mark112, ByShape.template199, [
       (EN.Certificate.SharedKeys.v18361,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove214),
       (EN.Certificate.SharedKeys.v19321,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove698)]⟩,
     ⟨(blockIndex 29), (blockIndex 113), ByShape.mark29, ByShape.mark113, ByShape.template199, [
       (EN.Certificate.SharedKeys.v18363,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove214),
       (EN.Certificate.SharedKeys.v19319,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove698)]⟩,
     ⟨(blockIndex 29), (blockIndex 114), ByShape.mark29, ByShape.mark114, ByShape.template199, [
       (EN.Certificate.SharedKeys.v18364,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove214),
       (EN.Certificate.SharedKeys.v19320,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove698)]⟩,
     ⟨(blockIndex 29), (blockIndex 115), ByShape.mark29, ByShape.mark115, ByShape.template200, [
       (EN.Certificate.SharedKeys.v18738,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove221),
       (EN.Certificate.SharedKeys.v19804,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove705)]⟩,
     ⟨(blockIndex 29), (blockIndex 116), ByShape.mark29, ByShape.mark116, ByShape.template200, [
       (EN.Certificate.SharedKeys.v18747,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove221),
       (EN.Certificate.SharedKeys.v19812,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove705)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives3296
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives3328


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 29), (blockIndex 117), ByShape.mark29, ByShape.mark117, ByShape.template200, [
      (EN.Certificate.SharedKeys.v18755,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove221),
      (EN.Certificate.SharedKeys.v19820,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove705)]⟩,
     ⟨(blockIndex 29), (blockIndex 118), ByShape.mark29, ByShape.mark118, ByShape.template200, [
       (EN.Certificate.SharedKeys.v18757,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove221),
       (EN.Certificate.SharedKeys.v19821,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove705)]⟩,
     ⟨(blockIndex 29), (blockIndex 119), ByShape.mark29, ByShape.mark119, ByShape.template200, [
       (EN.Certificate.SharedKeys.v18759,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove221),
       (EN.Certificate.SharedKeys.v19825,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove705)]⟩,
     ⟨(blockIndex 29), (blockIndex 120), ByShape.mark29, ByShape.mark120, ByShape.template200, [
       (EN.Certificate.SharedKeys.v18758,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove221),
       (EN.Certificate.SharedKeys.v19822,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove705)]⟩,
     ⟨(blockIndex 29), (blockIndex 121), ByShape.mark29, ByShape.mark121, ByShape.template200, [
       (EN.Certificate.SharedKeys.v18761,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove221),
       (EN.Certificate.SharedKeys.v19823,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove705)]⟩,
     ⟨(blockIndex 29), (blockIndex 122), ByShape.mark29, ByShape.mark122, ByShape.template200, [
       (EN.Certificate.SharedKeys.v18762,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove221),
       (EN.Certificate.SharedKeys.v19824,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove705)]⟩,
     ⟨(blockIndex 29), (blockIndex 123), ByShape.mark29, ByShape.mark123, ByShape.template201, [
       (EN.Certificate.SharedKeys.v18794,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove223),
       (EN.Certificate.SharedKeys.v19855,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove708)]⟩,
     ⟨(blockIndex 29), (blockIndex 124), ByShape.mark29, ByShape.mark124, ByShape.template201, [
       (EN.Certificate.SharedKeys.v18803,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove223),
       (EN.Certificate.SharedKeys.v19863,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove708)]⟩,
     ⟨(blockIndex 29), (blockIndex 125), ByShape.mark29, ByShape.mark125, ByShape.template201, [
       (EN.Certificate.SharedKeys.v18808,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove223),
       (EN.Certificate.SharedKeys.v19871,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove708)]⟩,
     ⟨(blockIndex 29), (blockIndex 126), ByShape.mark29, ByShape.mark126, ByShape.template201, [
       (EN.Certificate.SharedKeys.v18810,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove223),
       (EN.Certificate.SharedKeys.v19872,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove708)]⟩,
     ⟨(blockIndex 29), (blockIndex 127), ByShape.mark29, ByShape.mark127, ByShape.template201, [
       (EN.Certificate.SharedKeys.v18795,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove224),
       (EN.Certificate.SharedKeys.v19847,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove708)]⟩,
     ⟨(blockIndex 29), (blockIndex 128), ByShape.mark29, ByShape.mark128, ByShape.template201, [
       (EN.Certificate.SharedKeys.v18812,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove223),
       (EN.Certificate.SharedKeys.v19876,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove708)]⟩,
     ⟨(blockIndex 29), (blockIndex 129), ByShape.mark29, ByShape.mark129, ByShape.template201, [
       (EN.Certificate.SharedKeys.v18811,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove223),
       (EN.Certificate.SharedKeys.v19873,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove708)]⟩,
     ⟨(blockIndex 29), (blockIndex 130), ByShape.mark29, ByShape.mark130, ByShape.template201, [
       (EN.Certificate.SharedKeys.v18814,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove223),
       (EN.Certificate.SharedKeys.v19874,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove708)]⟩,
     ⟨(blockIndex 29), (blockIndex 131), ByShape.mark29, ByShape.mark131, ByShape.template201, [
       (EN.Certificate.SharedKeys.v18815,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove223),
       (EN.Certificate.SharedKeys.v19875,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove708)]⟩,
     ⟨(blockIndex 29), (blockIndex 132), ByShape.mark29, ByShape.mark132, ByShape.template210, [
       (EN.Certificate.SharedKeys.v04139,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove15)]⟩,
     ⟨(blockIndex 29), (blockIndex 133), ByShape.mark29, ByShape.mark133, ByShape.template211, [
       (EN.Certificate.SharedKeys.v16794,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove292),
       (EN.Certificate.SharedKeys.v18302,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove782)]⟩,
     ⟨(blockIndex 29), (blockIndex 134), ByShape.mark29, ByShape.mark134, ByShape.template210, [
       (EN.Certificate.SharedKeys.v04162,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove15)]⟩,
     ⟨(blockIndex 29), (blockIndex 135), ByShape.mark29, ByShape.mark135, ByShape.template211, [
       (EN.Certificate.SharedKeys.v16804,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove292),
       (EN.Certificate.SharedKeys.v18323,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove782)]⟩,
     ⟨(blockIndex 29), (blockIndex 136), ByShape.mark29, ByShape.mark136, ByShape.template210, [
       (EN.Certificate.SharedKeys.v04181,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove15)]⟩,
     ⟨(blockIndex 29), (blockIndex 137), ByShape.mark29, ByShape.mark137, ByShape.template211, [
       (EN.Certificate.SharedKeys.v16808,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove292),
       (EN.Certificate.SharedKeys.v18328,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove782)]⟩,
     ⟨(blockIndex 29), (blockIndex 138), ByShape.mark29, ByShape.mark138, ByShape.template210, [
       (EN.Certificate.SharedKeys.v04187,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove15)]⟩,
     ⟨(blockIndex 29), (blockIndex 139), ByShape.mark29, ByShape.mark139, ByShape.template211, [
       (EN.Certificate.SharedKeys.v16799,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove292),
       (EN.Certificate.SharedKeys.v18317,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove782)]⟩,
     ⟨(blockIndex 29), (blockIndex 140), ByShape.mark29, ByShape.mark140, ByShape.template210, [
       (EN.Certificate.SharedKeys.v04192,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove15)]⟩,
     ⟨(blockIndex 29), (blockIndex 141), ByShape.mark29, ByShape.mark141, ByShape.template211, [
       (EN.Certificate.SharedKeys.v16809,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove292),
       (EN.Certificate.SharedKeys.v18330,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove782)]⟩,
     ⟨(blockIndex 29), (blockIndex 142), ByShape.mark29, ByShape.mark142, ByShape.template211, [
       (EN.Certificate.SharedKeys.v16810,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove292),
       (EN.Certificate.SharedKeys.v18332,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove782)]⟩,
     ⟨(blockIndex 29), (blockIndex 143), ByShape.mark29, ByShape.mark143, ByShape.template212, [
       (EN.Certificate.SharedKeys.v16837,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove295),
       (EN.Certificate.SharedKeys.v18348,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove785)]⟩,
     ⟨(blockIndex 29), (blockIndex 144), ByShape.mark29, ByShape.mark144, ByShape.template212, [
       (EN.Certificate.SharedKeys.v16848,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove295),
       (EN.Certificate.SharedKeys.v18360,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove786)]⟩,
     ⟨(blockIndex 29), (blockIndex 145), ByShape.mark29, ByShape.mark145, ByShape.template212, [
       (EN.Certificate.SharedKeys.v16852,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove295),
       (EN.Certificate.SharedKeys.v18365,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove785)]⟩,
     ⟨(blockIndex 29), (blockIndex 146), ByShape.mark29, ByShape.mark146, ByShape.template212, [
       (EN.Certificate.SharedKeys.v16843,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove295),
       (EN.Certificate.SharedKeys.v18360,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove785)]⟩,
     ⟨(blockIndex 29), (blockIndex 147), ByShape.mark29, ByShape.mark147, ByShape.template212, [
       (EN.Certificate.SharedKeys.v16843,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove296),
       (EN.Certificate.SharedKeys.v18348,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove786)]⟩,
     ⟨(blockIndex 29), (blockIndex 148), ByShape.mark29, ByShape.mark148, ByShape.template212, [
       (EN.Certificate.SharedKeys.v16853,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove295),
       (EN.Certificate.SharedKeys.v18367,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove785)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives3328
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives3360


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 29), (blockIndex 149), ByShape.mark29, ByShape.mark149, ByShape.template212, [
      (EN.Certificate.SharedKeys.v16854,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove295),
      (EN.Certificate.SharedKeys.v18367,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove786)]⟩,
     ⟨(blockIndex 29), (blockIndex 150), ByShape.mark29, ByShape.mark150, ByShape.template213, [
       (EN.Certificate.SharedKeys.v17138,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove302),
       (EN.Certificate.SharedKeys.v18740,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove790)]⟩,
     ⟨(blockIndex 29), (blockIndex 151), ByShape.mark29, ByShape.mark151, ByShape.template213, [
       (EN.Certificate.SharedKeys.v17150,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove302),
       (EN.Certificate.SharedKeys.v18764,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove790)]⟩,
     ⟨(blockIndex 29), (blockIndex 152), ByShape.mark29, ByShape.mark152, ByShape.template213, [
       (EN.Certificate.SharedKeys.v17155,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove302),
       (EN.Certificate.SharedKeys.v18770,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove790)]⟩,
     ⟨(blockIndex 29), (blockIndex 153), ByShape.mark29, ByShape.mark153, ByShape.template213, [
       (EN.Certificate.SharedKeys.v17144,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove302),
       (EN.Certificate.SharedKeys.v18757,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove790)]⟩,
     ⟨(blockIndex 29), (blockIndex 154), ByShape.mark29, ByShape.mark154, ByShape.template213, [
       (EN.Certificate.SharedKeys.v17157,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove302),
       (EN.Certificate.SharedKeys.v18773,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove790)]⟩,
     ⟨(blockIndex 29), (blockIndex 155), ByShape.mark29, ByShape.mark155, ByShape.template213, [
       (EN.Certificate.SharedKeys.v17156,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove302),
       (EN.Certificate.SharedKeys.v18771,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove790)]⟩,
     ⟨(blockIndex 29), (blockIndex 156), ByShape.mark29, ByShape.mark156, ByShape.template213, [
       (EN.Certificate.SharedKeys.v17158,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove302),
       (EN.Certificate.SharedKeys.v18775,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove790)]⟩,
     ⟨(blockIndex 29), (blockIndex 157), ByShape.mark29, ByShape.mark157, ByShape.template214, [
       (EN.Certificate.SharedKeys.v17201,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove304),
       (EN.Certificate.SharedKeys.v18796,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove793)]⟩,
     ⟨(blockIndex 29), (blockIndex 158), ByShape.mark29, ByShape.mark158, ByShape.template214, [
       (EN.Certificate.SharedKeys.v17220,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove304),
       (EN.Certificate.SharedKeys.v18810,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove794)]⟩,
     ⟨(blockIndex 29), (blockIndex 159), ByShape.mark29, ByShape.mark159, ByShape.template214, [
       (EN.Certificate.SharedKeys.v17225,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove304),
       (EN.Certificate.SharedKeys.v18816,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove793)]⟩,
     ⟨(blockIndex 29), (blockIndex 160), ByShape.mark29, ByShape.mark160, ByShape.template214, [
       (EN.Certificate.SharedKeys.v17214,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove304),
       (EN.Certificate.SharedKeys.v18810,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove793)]⟩,
     ⟨(blockIndex 29), (blockIndex 161), ByShape.mark29, ByShape.mark161, ByShape.template214, [
       (EN.Certificate.SharedKeys.v17208,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove304),
       (EN.Certificate.SharedKeys.v18796,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove794)]⟩,
     ⟨(blockIndex 29), (blockIndex 162), ByShape.mark29, ByShape.mark162, ByShape.template214, [
       (EN.Certificate.SharedKeys.v17227,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove304),
       (EN.Certificate.SharedKeys.v18819,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove793)]⟩,
     ⟨(blockIndex 29), (blockIndex 163), ByShape.mark29, ByShape.mark163, ByShape.template214, [
       (EN.Certificate.SharedKeys.v17226,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove304),
       (EN.Certificate.SharedKeys.v18817,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove793)]⟩,
     ⟨(blockIndex 29), (blockIndex 164), ByShape.mark29, ByShape.mark164, ByShape.template214, [
       (EN.Certificate.SharedKeys.v17228,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove304),
       (EN.Certificate.SharedKeys.v18819,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove794)]⟩,
     ⟨(blockIndex 29), (blockIndex 165), ByShape.mark29, ByShape.mark165, ByShape.template215, [
       (EN.Certificate.SharedKeys.v18302,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v19262,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove804)]⟩,
     ⟨(blockIndex 29), (blockIndex 166), ByShape.mark29, ByShape.mark166, ByShape.template215, [
       (EN.Certificate.SharedKeys.v18310,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v19269,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove804)]⟩,
     ⟨(blockIndex 29), (blockIndex 167), ByShape.mark29, ByShape.mark167, ByShape.template215, [
       (EN.Certificate.SharedKeys.v18328,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v19280,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove804)]⟩,
     ⟨(blockIndex 29), (blockIndex 168), ByShape.mark29, ByShape.mark168, ByShape.template215, [
       (EN.Certificate.SharedKeys.v18317,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v19276,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove804)]⟩,
     ⟨(blockIndex 29), (blockIndex 169), ByShape.mark29, ByShape.mark169, ByShape.template215, [
       (EN.Certificate.SharedKeys.v18329,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v19283,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove804)]⟩,
     ⟨(blockIndex 29), (blockIndex 170), ByShape.mark29, ByShape.mark170, ByShape.template215, [
       (EN.Certificate.SharedKeys.v18331,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v19281,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove804)]⟩,
     ⟨(blockIndex 29), (blockIndex 171), ByShape.mark29, ByShape.mark171, ByShape.template215, [
       (EN.Certificate.SharedKeys.v18332,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v19282,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove804)]⟩,
     ⟨(blockIndex 29), (blockIndex 172), ByShape.mark29, ByShape.mark172, ByShape.template216, [
       (EN.Certificate.SharedKeys.v18348,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove318),
       (EN.Certificate.SharedKeys.v19304,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove806)]⟩,
     ⟨(blockIndex 29), (blockIndex 173), ByShape.mark29, ByShape.mark173, ByShape.template216, [
       (EN.Certificate.SharedKeys.v18355,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove318),
       (EN.Certificate.SharedKeys.v19311,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove806)]⟩,
     ⟨(blockIndex 29), (blockIndex 174), ByShape.mark29, ByShape.mark174, ByShape.template216, [
       (EN.Certificate.SharedKeys.v18365,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove318),
       (EN.Certificate.SharedKeys.v19322,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove806)]⟩,
     ⟨(blockIndex 29), (blockIndex 175), ByShape.mark29, ByShape.mark175, ByShape.template216, [
       (EN.Certificate.SharedKeys.v18360,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove318),
       (EN.Certificate.SharedKeys.v19318,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove806)]⟩,
     ⟨(blockIndex 29), (blockIndex 176), ByShape.mark29, ByShape.mark176, ByShape.template216, [
       (EN.Certificate.SharedKeys.v18348,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove319),
       (EN.Certificate.SharedKeys.v19297,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove806)]⟩,
     ⟨(blockIndex 29), (blockIndex 177), ByShape.mark29, ByShape.mark177, ByShape.template216, [
       (EN.Certificate.SharedKeys.v18366,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove318),
       (EN.Certificate.SharedKeys.v19325,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove806)]⟩,
     ⟨(blockIndex 29), (blockIndex 178), ByShape.mark29, ByShape.mark178, ByShape.template216, [
       (EN.Certificate.SharedKeys.v18366,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove319),
       (EN.Certificate.SharedKeys.v19323,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove806)]⟩,
     ⟨(blockIndex 29), (blockIndex 179), ByShape.mark29, ByShape.mark179, ByShape.template216, [
       (EN.Certificate.SharedKeys.v18367,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove319),
       (EN.Certificate.SharedKeys.v19324,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove806)]⟩,
     ⟨(blockIndex 29), (blockIndex 180), ByShape.mark29, ByShape.mark180, ByShape.template217, [
       (EN.Certificate.SharedKeys.v18740,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v19805,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove810)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives3360
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives3392


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 29), (blockIndex 181), ByShape.mark29, ByShape.mark181, ByShape.template217, [
      (EN.Certificate.SharedKeys.v18749,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove323),
      (EN.Certificate.SharedKeys.v19813,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove810)]⟩,
     ⟨(blockIndex 29), (blockIndex 182), ByShape.mark29, ByShape.mark182, ByShape.template217, [
       (EN.Certificate.SharedKeys.v18770,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v19826,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove810)]⟩,
     ⟨(blockIndex 29), (blockIndex 183), ByShape.mark29, ByShape.mark183, ByShape.template217, [
       (EN.Certificate.SharedKeys.v18757,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v19821,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove810)]⟩,
     ⟨(blockIndex 29), (blockIndex 184), ByShape.mark29, ByShape.mark184, ByShape.template217, [
       (EN.Certificate.SharedKeys.v18772,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v19830,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove810)]⟩,
     ⟨(blockIndex 29), (blockIndex 185), ByShape.mark29, ByShape.mark185, ByShape.template217, [
       (EN.Certificate.SharedKeys.v18771,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v19827,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove810)]⟩,
     ⟨(blockIndex 29), (blockIndex 186), ByShape.mark29, ByShape.mark186, ByShape.template217, [
       (EN.Certificate.SharedKeys.v18774,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v19828,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove810)]⟩,
     ⟨(blockIndex 29), (blockIndex 187), ByShape.mark29, ByShape.mark187, ByShape.template217, [
       (EN.Certificate.SharedKeys.v18775,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v19829,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove810)]⟩,
     ⟨(blockIndex 29), (blockIndex 188), ByShape.mark29, ByShape.mark188, ByShape.template218, [
       (EN.Certificate.SharedKeys.v18796,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove325),
       (EN.Certificate.SharedKeys.v19856,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove812)]⟩,
     ⟨(blockIndex 29), (blockIndex 189), ByShape.mark29, ByShape.mark189, ByShape.template218, [
       (EN.Certificate.SharedKeys.v18804,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove325),
       (EN.Certificate.SharedKeys.v19864,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove812)]⟩,
     ⟨(blockIndex 29), (blockIndex 190), ByShape.mark29, ByShape.mark190, ByShape.template218, [
       (EN.Certificate.SharedKeys.v18816,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove325),
       (EN.Certificate.SharedKeys.v19877,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove812)]⟩,
     ⟨(blockIndex 29), (blockIndex 191), ByShape.mark29, ByShape.mark191, ByShape.template218, [
       (EN.Certificate.SharedKeys.v18810,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove325),
       (EN.Certificate.SharedKeys.v19872,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove812)]⟩,
     ⟨(blockIndex 29), (blockIndex 192), ByShape.mark29, ByShape.mark192, ByShape.template218, [
       (EN.Certificate.SharedKeys.v18796,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove326),
       (EN.Certificate.SharedKeys.v19848,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove812)]⟩,
     ⟨(blockIndex 29), (blockIndex 193), ByShape.mark29, ByShape.mark193, ByShape.template218, [
       (EN.Certificate.SharedKeys.v18818,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove325),
       (EN.Certificate.SharedKeys.v19881,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove812)]⟩,
     ⟨(blockIndex 29), (blockIndex 194), ByShape.mark29, ByShape.mark194, ByShape.template218, [
       (EN.Certificate.SharedKeys.v18817,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove325),
       (EN.Certificate.SharedKeys.v19878,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove812)]⟩,
     ⟨(blockIndex 29), (blockIndex 195), ByShape.mark29, ByShape.mark195, ByShape.template218, [
       (EN.Certificate.SharedKeys.v18818,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove326),
       (EN.Certificate.SharedKeys.v19879,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove812)]⟩,
     ⟨(blockIndex 29), (blockIndex 196), ByShape.mark29, ByShape.mark196, ByShape.template218, [
       (EN.Certificate.SharedKeys.v18819,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove326),
       (EN.Certificate.SharedKeys.v19880,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove812)]⟩,
     ⟨(blockIndex 29), (blockIndex 197), ByShape.mark29, ByShape.mark197, ByShape.template202, [
       (EN.Certificate.SharedKeys.v19905,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove394),
       (EN.Certificate.SharedKeys.v20278,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove872)]⟩,
     ⟨(blockIndex 29), (blockIndex 198), ByShape.mark29, ByShape.mark198, ByShape.template202, [
       (EN.Certificate.SharedKeys.v19911,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove394),
       (EN.Certificate.SharedKeys.v20291,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove872)]⟩,
     ⟨(blockIndex 29), (blockIndex 199), ByShape.mark29, ByShape.mark199, ByShape.template202, [
       (EN.Certificate.SharedKeys.v19909,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove394),
       (EN.Certificate.SharedKeys.v20296,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove872)]⟩,
     ⟨(blockIndex 29), (blockIndex 200), ByShape.mark29, ByShape.mark200, ByShape.template202, [
       (EN.Certificate.SharedKeys.v19910,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove394),
       (EN.Certificate.SharedKeys.v20297,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove872)]⟩,
     ⟨(blockIndex 29), (blockIndex 201), ByShape.mark29, ByShape.mark201, ByShape.template202, [
       (EN.Certificate.SharedKeys.v19912,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove394),
       (EN.Certificate.SharedKeys.v20302,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove872)]⟩,
     ⟨(blockIndex 29), (blockIndex 202), ByShape.mark29, ByShape.mark202, ByShape.template202, [
       (EN.Certificate.SharedKeys.v19913,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove394),
       (EN.Certificate.SharedKeys.v20299,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove872)]⟩,
     ⟨(blockIndex 29), (blockIndex 203), ByShape.mark29, ByShape.mark203, ByShape.template202, [
       (EN.Certificate.SharedKeys.v19914,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove394),
       (EN.Certificate.SharedKeys.v20300,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove872)]⟩,
     ⟨(blockIndex 29), (blockIndex 204), ByShape.mark29, ByShape.mark204, ByShape.template203, [
       (EN.Certificate.SharedKeys.v19927,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove397),
       (EN.Certificate.SharedKeys.v20326,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove874)]⟩,
     ⟨(blockIndex 29), (blockIndex 205), ByShape.mark29, ByShape.mark205, ByShape.template203, [
       (EN.Certificate.SharedKeys.v19933,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove397),
       (EN.Certificate.SharedKeys.v20339,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove874)]⟩,
     ⟨(blockIndex 29), (blockIndex 206), ByShape.mark29, ByShape.mark206, ByShape.template203, [
       (EN.Certificate.SharedKeys.v19931,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove397),
       (EN.Certificate.SharedKeys.v20344,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove874)]⟩,
     ⟨(blockIndex 29), (blockIndex 207), ByShape.mark29, ByShape.mark207, ByShape.template203, [
       (EN.Certificate.SharedKeys.v19932,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove397),
       (EN.Certificate.SharedKeys.v20345,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove874)]⟩,
     ⟨(blockIndex 29), (blockIndex 208), ByShape.mark29, ByShape.mark208, ByShape.template203, [
       (EN.Certificate.SharedKeys.v19928,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove399),
       (EN.Certificate.SharedKeys.v20318,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove874)]⟩,
     ⟨(blockIndex 29), (blockIndex 209), ByShape.mark29, ByShape.mark209, ByShape.template203, [
       (EN.Certificate.SharedKeys.v19934,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove397),
       (EN.Certificate.SharedKeys.v20350,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove874)]⟩,
     ⟨(blockIndex 29), (blockIndex 210), ByShape.mark29, ByShape.mark210, ByShape.template203, [
       (EN.Certificate.SharedKeys.v19935,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove397),
       (EN.Certificate.SharedKeys.v20347,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove874)]⟩,
     ⟨(blockIndex 29), (blockIndex 211), ByShape.mark29, ByShape.mark211, ByShape.template203, [
       (EN.Certificate.SharedKeys.v19936,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove397),
       (EN.Certificate.SharedKeys.v20348,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove874)]⟩,
     ⟨(blockIndex 29), (blockIndex 212), ByShape.mark29, ByShape.mark212, ByShape.template204, [
       (EN.Certificate.SharedKeys.v19953,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove404),
       (EN.Certificate.SharedKeys.v20553,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove883)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives3392
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives3424


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 29), (blockIndex 213), ByShape.mark29, ByShape.mark213, ByShape.template204, [
      (EN.Certificate.SharedKeys.v19960,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove404),
      (EN.Certificate.SharedKeys.v20568,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove883)]⟩,
     ⟨(blockIndex 29), (blockIndex 214), ByShape.mark29, ByShape.mark214, ByShape.template204, [
       (EN.Certificate.SharedKeys.v19958,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove404),
       (EN.Certificate.SharedKeys.v20574,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove883)]⟩,
     ⟨(blockIndex 29), (blockIndex 215), ByShape.mark29, ByShape.mark215, ByShape.template204, [
       (EN.Certificate.SharedKeys.v19959,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove404),
       (EN.Certificate.SharedKeys.v20575,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove883)]⟩,
     ⟨(blockIndex 29), (blockIndex 216), ByShape.mark29, ByShape.mark216, ByShape.template204, [
       (EN.Certificate.SharedKeys.v19962,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove404),
       (EN.Certificate.SharedKeys.v20581,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove883)]⟩,
     ⟨(blockIndex 29), (blockIndex 217), ByShape.mark29, ByShape.mark217, ByShape.template204, [
       (EN.Certificate.SharedKeys.v19961,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove404),
       (EN.Certificate.SharedKeys.v20576,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove883)]⟩,
     ⟨(blockIndex 29), (blockIndex 218), ByShape.mark29, ByShape.mark218, ByShape.template204, [
       (EN.Certificate.SharedKeys.v19963,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove404),
       (EN.Certificate.SharedKeys.v20578,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove883)]⟩,
     ⟨(blockIndex 29), (blockIndex 219), ByShape.mark29, ByShape.mark219, ByShape.template204, [
       (EN.Certificate.SharedKeys.v19964,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove404),
       (EN.Certificate.SharedKeys.v20579,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove883)]⟩,
     ⟨(blockIndex 29), (blockIndex 220), ByShape.mark29, ByShape.mark220, ByShape.template205, [
       (EN.Certificate.SharedKeys.v19981,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove407),
       (EN.Certificate.SharedKeys.v20611,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove886)]⟩,
     ⟨(blockIndex 29), (blockIndex 221), ByShape.mark29, ByShape.mark221, ByShape.template205, [
       (EN.Certificate.SharedKeys.v19988,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove407),
       (EN.Certificate.SharedKeys.v20626,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove886)]⟩,
     ⟨(blockIndex 29), (blockIndex 222), ByShape.mark29, ByShape.mark222, ByShape.template205, [
       (EN.Certificate.SharedKeys.v19986,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove407),
       (EN.Certificate.SharedKeys.v20632,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove886)]⟩,
     ⟨(blockIndex 29), (blockIndex 223), ByShape.mark29, ByShape.mark223, ByShape.template205, [
       (EN.Certificate.SharedKeys.v19987,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove407),
       (EN.Certificate.SharedKeys.v20633,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove886)]⟩,
     ⟨(blockIndex 29), (blockIndex 224), ByShape.mark29, ByShape.mark224, ByShape.template205, [
       (EN.Certificate.SharedKeys.v19982,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove409),
       (EN.Certificate.SharedKeys.v20602,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove886)]⟩,
     ⟨(blockIndex 29), (blockIndex 225), ByShape.mark29, ByShape.mark225, ByShape.template205, [
       (EN.Certificate.SharedKeys.v19990,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove407),
       (EN.Certificate.SharedKeys.v20639,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove886)]⟩,
     ⟨(blockIndex 29), (blockIndex 226), ByShape.mark29, ByShape.mark226, ByShape.template205, [
       (EN.Certificate.SharedKeys.v19989,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove407),
       (EN.Certificate.SharedKeys.v20634,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove886)]⟩,
     ⟨(blockIndex 29), (blockIndex 227), ByShape.mark29, ByShape.mark227, ByShape.template205, [
       (EN.Certificate.SharedKeys.v19991,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove407),
       (EN.Certificate.SharedKeys.v20636,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove886)]⟩,
     ⟨(blockIndex 29), (blockIndex 228), ByShape.mark29, ByShape.mark228, ByShape.template205, [
       (EN.Certificate.SharedKeys.v19992,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove407),
       (EN.Certificate.SharedKeys.v20637,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove886)]⟩,
     ⟨(blockIndex 29), (blockIndex 229), ByShape.mark29, ByShape.mark229, ByShape.template206, [
       (EN.Certificate.SharedKeys.v20278,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove432),
       (EN.Certificate.SharedKeys.v20692,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove907)]⟩,
     ⟨(blockIndex 29), (blockIndex 230), ByShape.mark29, ByShape.mark230, ByShape.template206, [
       (EN.Certificate.SharedKeys.v20285,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove432),
       (EN.Certificate.SharedKeys.v20698,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove907)]⟩,
     ⟨(blockIndex 29), (blockIndex 231), ByShape.mark29, ByShape.mark231, ByShape.template206, [
       (EN.Certificate.SharedKeys.v20296,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove432),
       (EN.Certificate.SharedKeys.v20704,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove907)]⟩,
     ⟨(blockIndex 29), (blockIndex 232), ByShape.mark29, ByShape.mark232, ByShape.template206, [
       (EN.Certificate.SharedKeys.v20297,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove432),
       (EN.Certificate.SharedKeys.v20705,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove907)]⟩,
     ⟨(blockIndex 29), (blockIndex 233), ByShape.mark29, ByShape.mark233, ByShape.template206, [
       (EN.Certificate.SharedKeys.v20301,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove432),
       (EN.Certificate.SharedKeys.v20709,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove907)]⟩,
     ⟨(blockIndex 29), (blockIndex 234), ByShape.mark29, ByShape.mark234, ByShape.template206, [
       (EN.Certificate.SharedKeys.v20298,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove432),
       (EN.Certificate.SharedKeys.v20706,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove907)]⟩,
     ⟨(blockIndex 29), (blockIndex 235), ByShape.mark29, ByShape.mark235, ByShape.template206, [
       (EN.Certificate.SharedKeys.v20299,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove432),
       (EN.Certificate.SharedKeys.v20707,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove907)]⟩,
     ⟨(blockIndex 29), (blockIndex 236), ByShape.mark29, ByShape.mark236, ByShape.template206, [
       (EN.Certificate.SharedKeys.v20300,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove432),
       (EN.Certificate.SharedKeys.v20708,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove907)]⟩,
     ⟨(blockIndex 29), (blockIndex 237), ByShape.mark29, ByShape.mark237, ByShape.template207, [
       (EN.Certificate.SharedKeys.v20326,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove434),
       (EN.Certificate.SharedKeys.v20729,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove911)]⟩,
     ⟨(blockIndex 29), (blockIndex 238), ByShape.mark29, ByShape.mark238, ByShape.template207, [
       (EN.Certificate.SharedKeys.v20333,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove434),
       (EN.Certificate.SharedKeys.v20735,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove911)]⟩,
     ⟨(blockIndex 29), (blockIndex 239), ByShape.mark29, ByShape.mark239, ByShape.template207, [
       (EN.Certificate.SharedKeys.v20344,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove434),
       (EN.Certificate.SharedKeys.v20741,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove911)]⟩,
     ⟨(blockIndex 29), (blockIndex 240), ByShape.mark29, ByShape.mark240, ByShape.template207, [
       (EN.Certificate.SharedKeys.v20345,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove434),
       (EN.Certificate.SharedKeys.v20742,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove911)]⟩,
     ⟨(blockIndex 29), (blockIndex 241), ByShape.mark29, ByShape.mark241, ByShape.template207, [
       (EN.Certificate.SharedKeys.v20318,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove434),
       (EN.Certificate.SharedKeys.v20723,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove911)]⟩,
     ⟨(blockIndex 29), (blockIndex 242), ByShape.mark29, ByShape.mark242, ByShape.template207, [
       (EN.Certificate.SharedKeys.v20349,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove434),
       (EN.Certificate.SharedKeys.v20746,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove911)]⟩,
     ⟨(blockIndex 29), (blockIndex 243), ByShape.mark29, ByShape.mark243, ByShape.template207, [
       (EN.Certificate.SharedKeys.v20346,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove434),
       (EN.Certificate.SharedKeys.v20743,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove911)]⟩,
     ⟨(blockIndex 29), (blockIndex 244), ByShape.mark29, ByShape.mark244, ByShape.template207, [
       (EN.Certificate.SharedKeys.v20347,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove434),
       (EN.Certificate.SharedKeys.v20744,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove911)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives3424
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives3456


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 29), (blockIndex 245), ByShape.mark29, ByShape.mark245, ByShape.template207, [
      (EN.Certificate.SharedKeys.v20348,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove434),
      (EN.Certificate.SharedKeys.v20745,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove911)]⟩,
     ⟨(blockIndex 29), (blockIndex 246), ByShape.mark29, ByShape.mark246, ByShape.template208, [
       (EN.Certificate.SharedKeys.v20553,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove439),
       (EN.Certificate.SharedKeys.v20759,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove925)]⟩,
     ⟨(blockIndex 29), (blockIndex 247), ByShape.mark29, ByShape.mark247, ByShape.template208, [
       (EN.Certificate.SharedKeys.v20561,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove439),
       (EN.Certificate.SharedKeys.v20766,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove925)]⟩,
     ⟨(blockIndex 29), (blockIndex 248), ByShape.mark29, ByShape.mark248, ByShape.template208, [
       (EN.Certificate.SharedKeys.v20574,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove439),
       (EN.Certificate.SharedKeys.v20772,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove925)]⟩,
     ⟨(blockIndex 29), (blockIndex 249), ByShape.mark29, ByShape.mark249, ByShape.template208, [
       (EN.Certificate.SharedKeys.v20575,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove439),
       (EN.Certificate.SharedKeys.v20773,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove925)]⟩,
     ⟨(blockIndex 29), (blockIndex 250), ByShape.mark29, ByShape.mark250, ByShape.template208, [
       (EN.Certificate.SharedKeys.v20580,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove439),
       (EN.Certificate.SharedKeys.v20776,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove925)]⟩,
     ⟨(blockIndex 29), (blockIndex 251), ByShape.mark29, ByShape.mark251, ByShape.template208, [
       (EN.Certificate.SharedKeys.v20576,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove439),
       (EN.Certificate.SharedKeys.v20762,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove927)]⟩,
     ⟨(blockIndex 29), (blockIndex 252), ByShape.mark29, ByShape.mark252, ByShape.template208, [
       (EN.Certificate.SharedKeys.v20577,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove439),
       (EN.Certificate.SharedKeys.v20769,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove927)]⟩,
     ⟨(blockIndex 29), (blockIndex 253), ByShape.mark29, ByShape.mark253, ByShape.template208, [
       (EN.Certificate.SharedKeys.v20578,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove439),
       (EN.Certificate.SharedKeys.v20774,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove925)]⟩,
     ⟨(blockIndex 29), (blockIndex 254), ByShape.mark29, ByShape.mark254, ByShape.template208, [
       (EN.Certificate.SharedKeys.v20579,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove439),
       (EN.Certificate.SharedKeys.v20775,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove925)]⟩,
     ⟨(blockIndex 29), (blockIndex 255), ByShape.mark29, ByShape.mark255, ByShape.template209, [
       (EN.Certificate.SharedKeys.v20611,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove442),
       (EN.Certificate.SharedKeys.v20786,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove931)]⟩,
     ⟨(blockIndex 29), (blockIndex 256), ByShape.mark29, ByShape.mark256, ByShape.template209, [
       (EN.Certificate.SharedKeys.v20619,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove442),
       (EN.Certificate.SharedKeys.v20793,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove931)]⟩,
     ⟨(blockIndex 29), (blockIndex 257), ByShape.mark29, ByShape.mark257, ByShape.template209, [
       (EN.Certificate.SharedKeys.v20632,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove442),
       (EN.Certificate.SharedKeys.v20799,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove931)]⟩,
     ⟨(blockIndex 29), (blockIndex 258), ByShape.mark29, ByShape.mark258, ByShape.template209, [
       (EN.Certificate.SharedKeys.v20633,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove442),
       (EN.Certificate.SharedKeys.v20800,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove931)]⟩,
     ⟨(blockIndex 29), (blockIndex 259), ByShape.mark29, ByShape.mark259, ByShape.template209, [
       (EN.Certificate.SharedKeys.v20602,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove442),
       (EN.Certificate.SharedKeys.v20782,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove931)]⟩,
     ⟨(blockIndex 29), (blockIndex 260), ByShape.mark29, ByShape.mark260, ByShape.template209, [
       (EN.Certificate.SharedKeys.v20638,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove442),
       (EN.Certificate.SharedKeys.v20803,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove931)]⟩,
     ⟨(blockIndex 29), (blockIndex 261), ByShape.mark29, ByShape.mark261, ByShape.template209, [
       (EN.Certificate.SharedKeys.v20634,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove442),
       (EN.Certificate.SharedKeys.v20789,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove933)]⟩,
     ⟨(blockIndex 29), (blockIndex 262), ByShape.mark29, ByShape.mark262, ByShape.template209, [
       (EN.Certificate.SharedKeys.v20635,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove442),
       (EN.Certificate.SharedKeys.v20796,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove933)]⟩,
     ⟨(blockIndex 29), (blockIndex 263), ByShape.mark29, ByShape.mark263, ByShape.template209, [
       (EN.Certificate.SharedKeys.v20636,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove442),
       (EN.Certificate.SharedKeys.v20801,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove931)]⟩,
     ⟨(blockIndex 29), (blockIndex 264), ByShape.mark29, ByShape.mark264, ByShape.template209, [
       (EN.Certificate.SharedKeys.v20637,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove442),
       (EN.Certificate.SharedKeys.v20802,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove931)]⟩,
     ⟨(blockIndex 31), (blockIndex 31), ByShape.mark31, ByShape.mark31, ByShape.template189, [
       (EN.Certificate.SharedKeys.v16080,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove125),
       (EN.Certificate.SharedKeys.v16649,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove616)]⟩,
     ⟨(blockIndex 31), (blockIndex 32), ByShape.mark31, ByShape.mark32, ByShape.template189, [
       (EN.Certificate.SharedKeys.v16083,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove122),
       (EN.Certificate.SharedKeys.v16654,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove616)]⟩,
     ⟨(blockIndex 31), (blockIndex 33), ByShape.mark31, ByShape.mark33, ByShape.template189, [
       (EN.Certificate.SharedKeys.v16083,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove124),
       (EN.Certificate.SharedKeys.v16653,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove616)]⟩,
     ⟨(blockIndex 31), (blockIndex 49), ByShape.mark31, ByShape.mark49, ByShape.template190, [
       (EN.Certificate.SharedKeys.v16385,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove131),
       (EN.Certificate.SharedKeys.v17722,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove630)]⟩,
     ⟨(blockIndex 31), (blockIndex 50), ByShape.mark31, ByShape.mark50, ByShape.template190, [
       (EN.Certificate.SharedKeys.v16387,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove132),
       (EN.Certificate.SharedKeys.v17725,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove628)]⟩,
     ⟨(blockIndex 31), (blockIndex 51), ByShape.mark31, ByShape.mark51, ByShape.template190, [
       (EN.Certificate.SharedKeys.v16388,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove132),
       (EN.Certificate.SharedKeys.v17725,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove630)]⟩,
     ⟨(blockIndex 31), (blockIndex 52), ByShape.mark31, ByShape.mark52, ByShape.template191, [
       (EN.Certificate.SharedKeys.v16581,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove144),
       (EN.Certificate.SharedKeys.v17868,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove635)]⟩,
     ⟨(blockIndex 31), (blockIndex 53), ByShape.mark31, ByShape.mark53, ByShape.template191, [
       (EN.Certificate.SharedKeys.v16588,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove144),
       (EN.Certificate.SharedKeys.v17874,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove634)]⟩,
     ⟨(blockIndex 31), (blockIndex 54), ByShape.mark31, ByShape.mark54, ByShape.template191, [
       (EN.Certificate.SharedKeys.v16595,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove144),
       (EN.Certificate.SharedKeys.v17875,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove635)]⟩,
     ⟨(blockIndex 31), (blockIndex 56), ByShape.mark31, ByShape.mark56, ByShape.template191, [
       (EN.Certificate.SharedKeys.v16596,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove144),
       (EN.Certificate.SharedKeys.v17878,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove635)]⟩,
     ⟨(blockIndex 31), (blockIndex 57), ByShape.mark31, ByShape.mark57, ByShape.template191, [
       (EN.Certificate.SharedKeys.v16597,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove144),
       (EN.Certificate.SharedKeys.v17876,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove635)]⟩,
     ⟨(blockIndex 31), (blockIndex 58), ByShape.mark31, ByShape.mark58, ByShape.template191, [
       (EN.Certificate.SharedKeys.v16599,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove144),
       (EN.Certificate.SharedKeys.v17880,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove635)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives3456
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives3488


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 31), (blockIndex 59), ByShape.mark31, ByShape.mark59, ByShape.template192, [
      (EN.Certificate.SharedKeys.v16643,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove147),
      (EN.Certificate.SharedKeys.v17897,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove639)]⟩,
     ⟨(blockIndex 31), (blockIndex 60), ByShape.mark31, ByShape.mark60, ByShape.template192, [
       (EN.Certificate.SharedKeys.v16650,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove147),
       (EN.Certificate.SharedKeys.v17903,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove638)]⟩,
     ⟨(blockIndex 31), (blockIndex 61), ByShape.mark31, ByShape.mark61, ByShape.template192, [
       (EN.Certificate.SharedKeys.v16657,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove147),
       (EN.Certificate.SharedKeys.v17904,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove639)]⟩,
     ⟨(blockIndex 31), (blockIndex 63), ByShape.mark31, ByShape.mark63, ByShape.template192, [
       (EN.Certificate.SharedKeys.v16650,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove148),
       (EN.Certificate.SharedKeys.v17897,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove641)]⟩,
     ⟨(blockIndex 31), (blockIndex 64), ByShape.mark31, ByShape.mark64, ByShape.template192, [
       (EN.Certificate.SharedKeys.v16658,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove147),
       (EN.Certificate.SharedKeys.v17907,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove639)]⟩,
     ⟨(blockIndex 31), (blockIndex 65), ByShape.mark31, ByShape.mark65, ByShape.template192, [
       (EN.Certificate.SharedKeys.v16658,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove148),
       (EN.Certificate.SharedKeys.v17905,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove639)]⟩,
     ⟨(blockIndex 31), (blockIndex 66), ByShape.mark31, ByShape.mark66, ByShape.template192, [
       (EN.Certificate.SharedKeys.v16660,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove147),
       (EN.Certificate.SharedKeys.v17907,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove641)]⟩,
     ⟨(blockIndex 31), (blockIndex 67), ByShape.mark31, ByShape.mark67, ByShape.template193, [
       (EN.Certificate.SharedKeys.v04133,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 31), (blockIndex 68), ByShape.mark31, ByShape.mark68, ByShape.template194, [
       (EN.Certificate.SharedKeys.v16793,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove166),
       (EN.Certificate.SharedKeys.v18299,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove663)]⟩,
     ⟨(blockIndex 31), (blockIndex 69), ByShape.mark31, ByShape.mark69, ByShape.template193, [
       (EN.Certificate.SharedKeys.v04157,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 31), (blockIndex 70), ByShape.mark31, ByShape.mark70, ByShape.template194, [
       (EN.Certificate.SharedKeys.v16803,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove165),
       (EN.Certificate.SharedKeys.v18309,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove663)]⟩,
     ⟨(blockIndex 31), (blockIndex 71), ByShape.mark31, ByShape.mark71, ByShape.template193, [
       (EN.Certificate.SharedKeys.v04163,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove17)]⟩,
     ⟨(blockIndex 31), (blockIndex 72), ByShape.mark31, ByShape.mark72, ByShape.template194, [
       (EN.Certificate.SharedKeys.v16798,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove166),
       (EN.Certificate.SharedKeys.v18308,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove663)]⟩,
     ⟨(blockIndex 31), (blockIndex 73), ByShape.mark31, ByShape.mark73, ByShape.template193, [
       (EN.Certificate.SharedKeys.v04162,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 31), (blockIndex 74), ByShape.mark31, ByShape.mark74, ByShape.template194, [
       (EN.Certificate.SharedKeys.v16804,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove166),
       (EN.Certificate.SharedKeys.v18310,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove663)]⟩,
     ⟨(blockIndex 31), (blockIndex 75), ByShape.mark31, ByShape.mark75, ByShape.template193, [
       (EN.Certificate.SharedKeys.v04175,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 31), (blockIndex 76), ByShape.mark31, ByShape.mark76, ByShape.template194, [
       (EN.Certificate.SharedKeys.v16806,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove166),
       (EN.Certificate.SharedKeys.v18312,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove663)]⟩,
     ⟨(blockIndex 31), (blockIndex 77), ByShape.mark31, ByShape.mark77, ByShape.template194, [
       (EN.Certificate.SharedKeys.v16807,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove166),
       (EN.Certificate.SharedKeys.v18314,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove663)]⟩,
     ⟨(blockIndex 31), (blockIndex 78), ByShape.mark31, ByShape.mark78, ByShape.template195, [
       (EN.Certificate.SharedKeys.v16836,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove171),
       (EN.Certificate.SharedKeys.v18345,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove666)]⟩,
     ⟨(blockIndex 31), (blockIndex 79), ByShape.mark31, ByShape.mark79, ByShape.template195, [
       (EN.Certificate.SharedKeys.v16847,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove169),
       (EN.Certificate.SharedKeys.v18354,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove667)]⟩,
     ⟨(blockIndex 31), (blockIndex 80), ByShape.mark31, ByShape.mark80, ByShape.template195, [
       (EN.Certificate.SharedKeys.v16842,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove171),
       (EN.Certificate.SharedKeys.v18354,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove666)]⟩,
     ⟨(blockIndex 31), (blockIndex 81), ByShape.mark31, ByShape.mark81, ByShape.template195, [
       (EN.Certificate.SharedKeys.v16848,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove171),
       (EN.Certificate.SharedKeys.v18355,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove666)]⟩,
     ⟨(blockIndex 31), (blockIndex 82), ByShape.mark31, ByShape.mark82, ByShape.template195, [
       (EN.Certificate.SharedKeys.v16842,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove172),
       (EN.Certificate.SharedKeys.v18345,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove667)]⟩,
     ⟨(blockIndex 31), (blockIndex 83), ByShape.mark31, ByShape.mark83, ByShape.template195, [
       (EN.Certificate.SharedKeys.v16850,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove171),
       (EN.Certificate.SharedKeys.v18357,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove666)]⟩,
     ⟨(blockIndex 31), (blockIndex 84), ByShape.mark31, ByShape.mark84, ByShape.template195, [
       (EN.Certificate.SharedKeys.v16851,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove171),
       (EN.Certificate.SharedKeys.v18357,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove667)]⟩,
     ⟨(blockIndex 31), (blockIndex 85), ByShape.mark31, ByShape.mark85, ByShape.template196, [
       (EN.Certificate.SharedKeys.v17137,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove182),
       (EN.Certificate.SharedKeys.v18737,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove673)]⟩,
     ⟨(blockIndex 31), (blockIndex 86), ByShape.mark31, ByShape.mark86, ByShape.template196, [
       (EN.Certificate.SharedKeys.v17149,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove181),
       (EN.Certificate.SharedKeys.v18748,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove673)]⟩,
     ⟨(blockIndex 31), (blockIndex 87), ByShape.mark31, ByShape.mark87, ByShape.template196, [
       (EN.Certificate.SharedKeys.v17143,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove182),
       (EN.Certificate.SharedKeys.v18747,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove673)]⟩,
     ⟨(blockIndex 31), (blockIndex 88), ByShape.mark31, ByShape.mark88, ByShape.template196, [
       (EN.Certificate.SharedKeys.v17150,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove182),
       (EN.Certificate.SharedKeys.v18749,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove673)]⟩,
     ⟨(blockIndex 31), (blockIndex 89), ByShape.mark31, ByShape.mark89, ByShape.template196, [
       (EN.Certificate.SharedKeys.v17153,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove182),
       (EN.Certificate.SharedKeys.v18752,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove673)]⟩,
     ⟨(blockIndex 31), (blockIndex 90), ByShape.mark31, ByShape.mark90, ByShape.template196, [
       (EN.Certificate.SharedKeys.v17151,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove182),
       (EN.Certificate.SharedKeys.v18750,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove673)]⟩,
     ⟨(blockIndex 31), (blockIndex 91), ByShape.mark31, ByShape.mark91, ByShape.template196, [
       (EN.Certificate.SharedKeys.v17154,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove182),
       (EN.Certificate.SharedKeys.v18754,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove673)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives3488
end
end

section
section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives3520


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 31), (blockIndex 92), ByShape.mark31, ByShape.mark92, ByShape.template197, [
      (EN.Certificate.SharedKeys.v17200,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove185),
      (EN.Certificate.SharedKeys.v18793,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove676)]⟩,
     ⟨(blockIndex 31), (blockIndex 93), ByShape.mark31, ByShape.mark93, ByShape.template197, [
       (EN.Certificate.SharedKeys.v17219,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove184),
       (EN.Certificate.SharedKeys.v18803,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove677)]⟩,
     ⟨(blockIndex 31), (blockIndex 94), ByShape.mark31, ByShape.mark94, ByShape.template197, [
       (EN.Certificate.SharedKeys.v17213,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove185),
       (EN.Certificate.SharedKeys.v18803,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove676)]⟩,
     ⟨(blockIndex 31), (blockIndex 95), ByShape.mark31, ByShape.mark95, ByShape.template197, [
       (EN.Certificate.SharedKeys.v17220,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove185),
       (EN.Certificate.SharedKeys.v18804,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove676)]⟩,
     ⟨(blockIndex 31), (blockIndex 96), ByShape.mark31, ByShape.mark96, ByShape.template197, [
       (EN.Certificate.SharedKeys.v17207,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove185),
       (EN.Certificate.SharedKeys.v18793,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove677)]⟩,
     ⟨(blockIndex 31), (blockIndex 97), ByShape.mark31, ByShape.mark97, ByShape.template197, [
       (EN.Certificate.SharedKeys.v17223,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove185),
       (EN.Certificate.SharedKeys.v18807,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove676)]⟩,
     ⟨(blockIndex 31), (blockIndex 98), ByShape.mark31, ByShape.mark98, ByShape.template197, [
       (EN.Certificate.SharedKeys.v17221,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove185),
       (EN.Certificate.SharedKeys.v18805,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove676)]⟩,
     ⟨(blockIndex 31), (blockIndex 99), ByShape.mark31, ByShape.mark99, ByShape.template197, [
       (EN.Certificate.SharedKeys.v17224,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove185),
       (EN.Certificate.SharedKeys.v18807,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove677)]⟩,
     ⟨(blockIndex 31), (blockIndex 100), ByShape.mark31, ByShape.mark100, ByShape.template198, [
       (EN.Certificate.SharedKeys.v18301,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove212),
       (EN.Certificate.SharedKeys.v19260,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove696)]⟩,
     ⟨(blockIndex 31), (blockIndex 101), ByShape.mark31, ByShape.mark101, ByShape.template198, [
       (EN.Certificate.SharedKeys.v18309,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove212),
       (EN.Certificate.SharedKeys.v19267,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove695)]⟩,
     ⟨(blockIndex 31), (blockIndex 102), ByShape.mark31, ByShape.mark102, ByShape.template198, [
       (EN.Certificate.SharedKeys.v18316,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove212),
       (EN.Certificate.SharedKeys.v19268,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove696)]⟩,
     ⟨(blockIndex 31), (blockIndex 103), ByShape.mark31, ByShape.mark103, ByShape.template198, [
       (EN.Certificate.SharedKeys.v18323,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove212),
       (EN.Certificate.SharedKeys.v19269,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove696)]⟩,
     ⟨(blockIndex 31), (blockIndex 104), ByShape.mark31, ByShape.mark104, ByShape.template198, [
       (EN.Certificate.SharedKeys.v18324,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove212),
       (EN.Certificate.SharedKeys.v19274,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove696)]⟩,
     ⟨(blockIndex 31), (blockIndex 105), ByShape.mark31, ByShape.mark105, ByShape.template198, [
       (EN.Certificate.SharedKeys.v18326,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove212),
       (EN.Certificate.SharedKeys.v19271,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove696)]⟩,
     ⟨(blockIndex 31), (blockIndex 106), ByShape.mark31, ByShape.mark106, ByShape.template198, [
       (EN.Certificate.SharedKeys.v18327,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove212),
       (EN.Certificate.SharedKeys.v19272,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove696)]⟩,
     ⟨(blockIndex 31), (blockIndex 107), ByShape.mark31, ByShape.mark107, ByShape.template199, [
       (EN.Certificate.SharedKeys.v18347,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove214),
       (EN.Certificate.SharedKeys.v19302,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove699)]⟩,
     ⟨(blockIndex 31), (blockIndex 108), ByShape.mark31, ByShape.mark108, ByShape.template199, [
       (EN.Certificate.SharedKeys.v18354,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove215),
       (EN.Certificate.SharedKeys.v19309,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove698)]⟩,
     ⟨(blockIndex 31), (blockIndex 109), ByShape.mark31, ByShape.mark109, ByShape.template199, [
       (EN.Certificate.SharedKeys.v18359,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove214),
       (EN.Certificate.SharedKeys.v19310,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove699)]⟩,
     ⟨(blockIndex 31), (blockIndex 110), ByShape.mark31, ByShape.mark110, ByShape.template199, [
       (EN.Certificate.SharedKeys.v18360,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove215),
       (EN.Certificate.SharedKeys.v19311,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove699)]⟩,
     ⟨(blockIndex 31), (blockIndex 111), ByShape.mark31, ByShape.mark111, ByShape.template199, [
       (EN.Certificate.SharedKeys.v18346,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove215),
       (EN.Certificate.SharedKeys.v19295,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove699)]⟩,
     ⟨(blockIndex 31), (blockIndex 112), ByShape.mark31, ByShape.mark112, ByShape.template199, [
       (EN.Certificate.SharedKeys.v18363,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove215),
       (EN.Certificate.SharedKeys.v19316,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove699)]⟩,
     ⟨(blockIndex 31), (blockIndex 113), ByShape.mark31, ByShape.mark113, ByShape.template199, [
       (EN.Certificate.SharedKeys.v18361,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove215),
       (EN.Certificate.SharedKeys.v19313,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove699)]⟩,
     ⟨(blockIndex 31), (blockIndex 114), ByShape.mark31, ByShape.mark114, ByShape.template199, [
       (EN.Certificate.SharedKeys.v18362,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove215),
       (EN.Certificate.SharedKeys.v19314,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove699)]⟩,
     ⟨(blockIndex 31), (blockIndex 115), ByShape.mark31, ByShape.mark115, ByShape.template200, [
       (EN.Certificate.SharedKeys.v18739,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove221),
       (EN.Certificate.SharedKeys.v19803,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove706)]⟩,
     ⟨(blockIndex 31), (blockIndex 116), ByShape.mark31, ByShape.mark116, ByShape.template200, [
       (EN.Certificate.SharedKeys.v18748,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove221),
       (EN.Certificate.SharedKeys.v19811,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove705)]⟩,
     ⟨(blockIndex 31), (blockIndex 117), ByShape.mark31, ByShape.mark117, ByShape.template200, [
       (EN.Certificate.SharedKeys.v18756,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove221),
       (EN.Certificate.SharedKeys.v19812,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove706)]⟩,
     ⟨(blockIndex 31), (blockIndex 118), ByShape.mark31, ByShape.mark118, ByShape.template200, [
       (EN.Certificate.SharedKeys.v18764,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove221),
       (EN.Certificate.SharedKeys.v19813,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove706)]⟩,
     ⟨(blockIndex 31), (blockIndex 119), ByShape.mark31, ByShape.mark119, ByShape.template200, [
       (EN.Certificate.SharedKeys.v18766,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove221),
       (EN.Certificate.SharedKeys.v19819,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove706)]⟩,
     ⟨(blockIndex 31), (blockIndex 120), ByShape.mark31, ByShape.mark120, ByShape.template200, [
       (EN.Certificate.SharedKeys.v18765,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove221),
       (EN.Certificate.SharedKeys.v19814,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove706)]⟩,
     ⟨(blockIndex 31), (blockIndex 121), ByShape.mark31, ByShape.mark121, ByShape.template200, [
       (EN.Certificate.SharedKeys.v18768,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove221),
       (EN.Certificate.SharedKeys.v19816,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove706)]⟩,
     ⟨(blockIndex 31), (blockIndex 122), ByShape.mark31, ByShape.mark122, ByShape.template200, [
       (EN.Certificate.SharedKeys.v18769,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove221),
       (EN.Certificate.SharedKeys.v19817,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove706)]⟩,
     ⟨(blockIndex 31), (blockIndex 123), ByShape.mark31, ByShape.mark123, ByShape.template201, [
       (EN.Certificate.SharedKeys.v18795,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove223),
       (EN.Certificate.SharedKeys.v19854,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove709)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives3520
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives3552


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 31), (blockIndex 124), ByShape.mark31, ByShape.mark124, ByShape.template201, [
      (EN.Certificate.SharedKeys.v18803,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove224),
      (EN.Certificate.SharedKeys.v19862,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove708)]⟩,
     ⟨(blockIndex 31), (blockIndex 125), ByShape.mark31, ByShape.mark125, ByShape.template201, [
       (EN.Certificate.SharedKeys.v18809,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove223),
       (EN.Certificate.SharedKeys.v19863,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove709)]⟩,
     ⟨(blockIndex 31), (blockIndex 126), ByShape.mark31, ByShape.mark126, ByShape.template201, [
       (EN.Certificate.SharedKeys.v18810,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove224),
       (EN.Certificate.SharedKeys.v19864,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove709)]⟩,
     ⟨(blockIndex 31), (blockIndex 127), ByShape.mark31, ByShape.mark127, ByShape.template201, [
       (EN.Certificate.SharedKeys.v18794,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove224),
       (EN.Certificate.SharedKeys.v19846,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove709)]⟩,
     ⟨(blockIndex 31), (blockIndex 128), ByShape.mark31, ByShape.mark128, ByShape.template201, [
       (EN.Certificate.SharedKeys.v18814,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove224),
       (EN.Certificate.SharedKeys.v19870,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove709)]⟩,
     ⟨(blockIndex 31), (blockIndex 129), ByShape.mark31, ByShape.mark129, ByShape.template201, [
       (EN.Certificate.SharedKeys.v18811,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove224),
       (EN.Certificate.SharedKeys.v19865,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove709)]⟩,
     ⟨(blockIndex 31), (blockIndex 130), ByShape.mark31, ByShape.mark130, ByShape.template201, [
       (EN.Certificate.SharedKeys.v18812,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove224),
       (EN.Certificate.SharedKeys.v19867,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove709)]⟩,
     ⟨(blockIndex 31), (blockIndex 131), ByShape.mark31, ByShape.mark131, ByShape.template201, [
       (EN.Certificate.SharedKeys.v18813,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove224),
       (EN.Certificate.SharedKeys.v19868,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove709)]⟩,
     ⟨(blockIndex 31), (blockIndex 197), ByShape.mark31, ByShape.mark197, ByShape.template202, [
       (EN.Certificate.SharedKeys.v19906,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove395),
       (EN.Certificate.SharedKeys.v20276,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove872)]⟩,
     ⟨(blockIndex 31), (blockIndex 198), ByShape.mark31, ByShape.mark198, ByShape.template202, [
       (EN.Certificate.SharedKeys.v19916,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove394),
       (EN.Certificate.SharedKeys.v20284,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove872)]⟩,
     ⟨(blockIndex 31), (blockIndex 199), ByShape.mark31, ByShape.mark199, ByShape.template202, [
       (EN.Certificate.SharedKeys.v19911,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove395),
       (EN.Certificate.SharedKeys.v20285,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove872)]⟩,
     ⟨(blockIndex 31), (blockIndex 201), ByShape.mark31, ByShape.mark201, ByShape.template202, [
       (EN.Certificate.SharedKeys.v19918,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove395),
       (EN.Certificate.SharedKeys.v20289,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove872)]⟩,
     ⟨(blockIndex 31), (blockIndex 202), ByShape.mark31, ByShape.mark202, ByShape.template202, [
       (EN.Certificate.SharedKeys.v19919,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove395),
       (EN.Certificate.SharedKeys.v20287,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove872)]⟩,
     ⟨(blockIndex 31), (blockIndex 204), ByShape.mark31, ByShape.mark204, ByShape.template203, [
       (EN.Certificate.SharedKeys.v19928,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove398),
       (EN.Certificate.SharedKeys.v20324,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove874)]⟩,
     ⟨(blockIndex 31), (blockIndex 205), ByShape.mark31, ByShape.mark205, ByShape.template203, [
       (EN.Certificate.SharedKeys.v19932,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove399),
       (EN.Certificate.SharedKeys.v20332,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove874)]⟩,
     ⟨(blockIndex 31), (blockIndex 206), ByShape.mark31, ByShape.mark206, ByShape.template203, [
       (EN.Certificate.SharedKeys.v19933,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove398),
       (EN.Certificate.SharedKeys.v20333,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove874)]⟩,
     ⟨(blockIndex 31), (blockIndex 208), ByShape.mark31, ByShape.mark208, ByShape.template203, [
       (EN.Certificate.SharedKeys.v19927,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove400),
       (EN.Certificate.SharedKeys.v20316,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove874)]⟩,
     ⟨(blockIndex 31), (blockIndex 209), ByShape.mark31, ByShape.mark209, ByShape.template203, [
       (EN.Certificate.SharedKeys.v19936,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove400),
       (EN.Certificate.SharedKeys.v20337,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove874)]⟩,
     ⟨(blockIndex 31), (blockIndex 210), ByShape.mark31, ByShape.mark210, ByShape.template203, [
       (EN.Certificate.SharedKeys.v19934,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove400),
       (EN.Certificate.SharedKeys.v20335,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove874)]⟩,
     ⟨(blockIndex 31), (blockIndex 212), ByShape.mark31, ByShape.mark212, ByShape.template204, [
       (EN.Certificate.SharedKeys.v19954,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove405),
       (EN.Certificate.SharedKeys.v20551,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove883)]⟩,
     ⟨(blockIndex 31), (blockIndex 213), ByShape.mark31, ByShape.mark213, ByShape.template204, [
       (EN.Certificate.SharedKeys.v19966,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove404),
       (EN.Certificate.SharedKeys.v20560,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove883)]⟩,
     ⟨(blockIndex 31), (blockIndex 214), ByShape.mark31, ByShape.mark214, ByShape.template204, [
       (EN.Certificate.SharedKeys.v19960,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove405),
       (EN.Certificate.SharedKeys.v20561,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove883)]⟩,
     ⟨(blockIndex 31), (blockIndex 216), ByShape.mark31, ByShape.mark216, ByShape.template204, [
       (EN.Certificate.SharedKeys.v19969,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove405),
       (EN.Certificate.SharedKeys.v20566,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove883)]⟩,
     ⟨(blockIndex 31), (blockIndex 217), ByShape.mark31, ByShape.mark217, ByShape.template204, [
       (EN.Certificate.SharedKeys.v19967,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove405),
       (EN.Certificate.SharedKeys.v20562,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove883)]⟩,
     ⟨(blockIndex 31), (blockIndex 218), ByShape.mark31, ByShape.mark218, ByShape.template204, [
       (EN.Certificate.SharedKeys.v19970,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove405),
       (EN.Certificate.SharedKeys.v20564,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove883)]⟩,
     ⟨(blockIndex 31), (blockIndex 220), ByShape.mark31, ByShape.mark220, ByShape.template205, [
       (EN.Certificate.SharedKeys.v19982,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove408),
       (EN.Certificate.SharedKeys.v20609,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove886)]⟩,
     ⟨(blockIndex 31), (blockIndex 221), ByShape.mark31, ByShape.mark221, ByShape.template205, [
       (EN.Certificate.SharedKeys.v19987,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove409),
       (EN.Certificate.SharedKeys.v20618,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove886)]⟩,
     ⟨(blockIndex 31), (blockIndex 222), ByShape.mark31, ByShape.mark222, ByShape.template205, [
       (EN.Certificate.SharedKeys.v19988,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove408),
       (EN.Certificate.SharedKeys.v20619,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove886)]⟩,
     ⟨(blockIndex 31), (blockIndex 224), ByShape.mark31, ByShape.mark224, ByShape.template205, [
       (EN.Certificate.SharedKeys.v19981,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove410),
       (EN.Certificate.SharedKeys.v20600,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove886)]⟩,
     ⟨(blockIndex 31), (blockIndex 225), ByShape.mark31, ByShape.mark225, ByShape.template205, [
       (EN.Certificate.SharedKeys.v19992,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove410),
       (EN.Certificate.SharedKeys.v20624,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove886)]⟩,
     ⟨(blockIndex 31), (blockIndex 226), ByShape.mark31, ByShape.mark226, ByShape.template205, [
       (EN.Certificate.SharedKeys.v19989,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove410),
       (EN.Certificate.SharedKeys.v20620,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove886)]⟩,
     ⟨(blockIndex 31), (blockIndex 227), ByShape.mark31, ByShape.mark227, ByShape.template205, [
       (EN.Certificate.SharedKeys.v19990,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove410),
       (EN.Certificate.SharedKeys.v20622,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove886)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives3552
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives3584


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 31), (blockIndex 229), ByShape.mark31, ByShape.mark229, ByShape.template206, [
      (EN.Certificate.SharedKeys.v20277,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove432),
      (EN.Certificate.SharedKeys.v20691,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove908)]⟩,
     ⟨(blockIndex 31), (blockIndex 230), ByShape.mark31, ByShape.mark230, ByShape.template206, [
       (EN.Certificate.SharedKeys.v20284,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove432),
       (EN.Certificate.SharedKeys.v20697,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove907)]⟩,
     ⟨(blockIndex 31), (blockIndex 231), ByShape.mark31, ByShape.mark231, ByShape.template206, [
       (EN.Certificate.SharedKeys.v20291,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove432),
       (EN.Certificate.SharedKeys.v20698,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove908)]⟩,
     ⟨(blockIndex 31), (blockIndex 233), ByShape.mark31, ByShape.mark233, ByShape.template206, [
       (EN.Certificate.SharedKeys.v20294,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove432),
       (EN.Certificate.SharedKeys.v20703,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove908)]⟩,
     ⟨(blockIndex 31), (blockIndex 234), ByShape.mark31, ByShape.mark234, ByShape.template206, [
       (EN.Certificate.SharedKeys.v20292,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove432),
       (EN.Certificate.SharedKeys.v20700,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove908)]⟩,
     ⟨(blockIndex 31), (blockIndex 235), ByShape.mark31, ByShape.mark235, ByShape.template206, [
       (EN.Certificate.SharedKeys.v20293,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove432),
       (EN.Certificate.SharedKeys.v20701,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove908)]⟩,
     ⟨(blockIndex 31), (blockIndex 237), ByShape.mark31, ByShape.mark237, ByShape.template207, [
       (EN.Certificate.SharedKeys.v20325,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove434),
       (EN.Certificate.SharedKeys.v20728,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove912)]⟩,
     ⟨(blockIndex 31), (blockIndex 238), ByShape.mark31, ByShape.mark238, ByShape.template207, [
       (EN.Certificate.SharedKeys.v20332,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove434),
       (EN.Certificate.SharedKeys.v20734,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove911)]⟩,
     ⟨(blockIndex 31), (blockIndex 239), ByShape.mark31, ByShape.mark239, ByShape.template207, [
       (EN.Certificate.SharedKeys.v20339,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove434),
       (EN.Certificate.SharedKeys.v20735,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove912)]⟩,
     ⟨(blockIndex 31), (blockIndex 241), ByShape.mark31, ByShape.mark241, ByShape.template207, [
       (EN.Certificate.SharedKeys.v20317,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove434),
       (EN.Certificate.SharedKeys.v20722,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove912)]⟩,
     ⟨(blockIndex 31), (blockIndex 242), ByShape.mark31, ByShape.mark242, ByShape.template207, [
       (EN.Certificate.SharedKeys.v20342,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove434),
       (EN.Certificate.SharedKeys.v20740,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove912)]⟩,
     ⟨(blockIndex 31), (blockIndex 243), ByShape.mark31, ByShape.mark243, ByShape.template207, [
       (EN.Certificate.SharedKeys.v20340,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove434),
       (EN.Certificate.SharedKeys.v20737,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove912)]⟩,
     ⟨(blockIndex 31), (blockIndex 244), ByShape.mark31, ByShape.mark244, ByShape.template207, [
       (EN.Certificate.SharedKeys.v20341,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove434),
       (EN.Certificate.SharedKeys.v20738,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove912)]⟩,
     ⟨(blockIndex 31), (blockIndex 246), ByShape.mark31, ByShape.mark246, ByShape.template208, [
       (EN.Certificate.SharedKeys.v20552,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove439),
       (EN.Certificate.SharedKeys.v20758,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove926)]⟩,
     ⟨(blockIndex 31), (blockIndex 247), ByShape.mark31, ByShape.mark247, ByShape.template208, [
       (EN.Certificate.SharedKeys.v20560,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove439),
       (EN.Certificate.SharedKeys.v20765,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove925)]⟩,
     ⟨(blockIndex 31), (blockIndex 248), ByShape.mark31, ByShape.mark248, ByShape.template208, [
       (EN.Certificate.SharedKeys.v20568,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove439),
       (EN.Certificate.SharedKeys.v20766,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove926)]⟩,
     ⟨(blockIndex 31), (blockIndex 250), ByShape.mark31, ByShape.mark250, ByShape.template208, [
       (EN.Certificate.SharedKeys.v20572,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove439),
       (EN.Certificate.SharedKeys.v20771,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove926)]⟩,
     ⟨(blockIndex 31), (blockIndex 251), ByShape.mark31, ByShape.mark251, ByShape.template208, [
       (EN.Certificate.SharedKeys.v20569,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove439),
       (EN.Certificate.SharedKeys.v20761,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove928)]⟩,
     ⟨(blockIndex 31), (blockIndex 252), ByShape.mark31, ByShape.mark252, ByShape.template208, [
       (EN.Certificate.SharedKeys.v20570,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove439),
       (EN.Certificate.SharedKeys.v20768,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove926)]⟩,
     ⟨(blockIndex 31), (blockIndex 253), ByShape.mark31, ByShape.mark253, ByShape.template208, [
       (EN.Certificate.SharedKeys.v20571,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove439),
       (EN.Certificate.SharedKeys.v20769,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove926)]⟩,
     ⟨(blockIndex 31), (blockIndex 255), ByShape.mark31, ByShape.mark255, ByShape.template209, [
       (EN.Certificate.SharedKeys.v20610,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove442),
       (EN.Certificate.SharedKeys.v20785,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove932)]⟩,
     ⟨(blockIndex 31), (blockIndex 256), ByShape.mark31, ByShape.mark256, ByShape.template209, [
       (EN.Certificate.SharedKeys.v20618,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove442),
       (EN.Certificate.SharedKeys.v20792,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove931)]⟩,
     ⟨(blockIndex 31), (blockIndex 257), ByShape.mark31, ByShape.mark257, ByShape.template209, [
       (EN.Certificate.SharedKeys.v20626,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove442),
       (EN.Certificate.SharedKeys.v20793,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove932)]⟩,
     ⟨(blockIndex 31), (blockIndex 259), ByShape.mark31, ByShape.mark259, ByShape.template209, [
       (EN.Certificate.SharedKeys.v20601,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove442),
       (EN.Certificate.SharedKeys.v20781,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove932)]⟩,
     ⟨(blockIndex 31), (blockIndex 260), ByShape.mark31, ByShape.mark260, ByShape.template209, [
       (EN.Certificate.SharedKeys.v20630,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove442),
       (EN.Certificate.SharedKeys.v20798,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove932)]⟩,
     ⟨(blockIndex 31), (blockIndex 261), ByShape.mark31, ByShape.mark261, ByShape.template209, [
       (EN.Certificate.SharedKeys.v20627,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove442),
       (EN.Certificate.SharedKeys.v20788,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove934)]⟩,
     ⟨(blockIndex 31), (blockIndex 262), ByShape.mark31, ByShape.mark262, ByShape.template209, [
       (EN.Certificate.SharedKeys.v20628,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove442),
       (EN.Certificate.SharedKeys.v20795,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove932)]⟩,
     ⟨(blockIndex 31), (blockIndex 263), ByShape.mark31, ByShape.mark263, ByShape.template209, [
       (EN.Certificate.SharedKeys.v20629,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove442),
       (EN.Certificate.SharedKeys.v20796,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove932)]⟩,
     ⟨(blockIndex 32), (blockIndex 32), ByShape.mark32, ByShape.mark32, ByShape.template189, [
       (EN.Certificate.SharedKeys.v16087,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove120),
       (EN.Certificate.SharedKeys.v16670,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove616)]⟩,
     ⟨(blockIndex 32), (blockIndex 33), ByShape.mark32, ByShape.mark33, ByShape.template189, [
       (EN.Certificate.SharedKeys.v16088,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove121),
       (EN.Certificate.SharedKeys.v16668,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove617)]⟩,
     ⟨(blockIndex 32), (blockIndex 50), ByShape.mark32, ByShape.mark50, ByShape.template190, [
       (EN.Certificate.SharedKeys.v16394,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove131),
       (EN.Certificate.SharedKeys.v17729,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove627)]⟩,
     ⟨(blockIndex 32), (blockIndex 51), ByShape.mark32, ByShape.mark51, ByShape.template190, [
       (EN.Certificate.SharedKeys.v16395,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove132),
       (EN.Certificate.SharedKeys.v17730,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove627)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives3584
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives3616


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 32), (blockIndex 52), ByShape.mark32, ByShape.mark52, ByShape.template191, [
      (EN.Certificate.SharedKeys.v16583,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove144),
      (EN.Certificate.SharedKeys.v17871,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove634)]⟩,
     ⟨(blockIndex 32), (blockIndex 53), ByShape.mark32, ByShape.mark53, ByShape.template191, [
       (EN.Certificate.SharedKeys.v16590,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove144),
       (EN.Certificate.SharedKeys.v17877,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove634)]⟩,
     ⟨(blockIndex 32), (blockIndex 54), ByShape.mark32, ByShape.mark54, ByShape.template191, [
       (EN.Certificate.SharedKeys.v16602,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove144),
       (EN.Certificate.SharedKeys.v17884,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove634)]⟩,
     ⟨(blockIndex 32), (blockIndex 56), ByShape.mark32, ByShape.mark56, ByShape.template191, [
       (EN.Certificate.SharedKeys.v16606,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove144),
       (EN.Certificate.SharedKeys.v17889,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove634)]⟩,
     ⟨(blockIndex 32), (blockIndex 57), ByShape.mark32, ByShape.mark57, ByShape.template191, [
       (EN.Certificate.SharedKeys.v16607,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove144),
       (EN.Certificate.SharedKeys.v17887,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove634)]⟩,
     ⟨(blockIndex 32), (blockIndex 58), ByShape.mark32, ByShape.mark58, ByShape.template191, [
       (EN.Certificate.SharedKeys.v16609,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove144),
       (EN.Certificate.SharedKeys.v17891,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove634)]⟩,
     ⟨(blockIndex 32), (blockIndex 59), ByShape.mark32, ByShape.mark59, ByShape.template192, [
       (EN.Certificate.SharedKeys.v16645,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove147),
       (EN.Certificate.SharedKeys.v17900,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove638)]⟩,
     ⟨(blockIndex 32), (blockIndex 60), ByShape.mark32, ByShape.mark60, ByShape.template192, [
       (EN.Certificate.SharedKeys.v16652,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove147),
       (EN.Certificate.SharedKeys.v17906,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove638)]⟩,
     ⟨(blockIndex 32), (blockIndex 61), ByShape.mark32, ByShape.mark61, ByShape.template192, [
       (EN.Certificate.SharedKeys.v16663,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove147),
       (EN.Certificate.SharedKeys.v17911,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove638)]⟩,
     ⟨(blockIndex 32), (blockIndex 63), ByShape.mark32, ByShape.mark63, ByShape.template192, [
       (EN.Certificate.SharedKeys.v16653,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove148),
       (EN.Certificate.SharedKeys.v17901,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove640)]⟩,
     ⟨(blockIndex 32), (blockIndex 64), ByShape.mark32, ByShape.mark64, ByShape.template192, [
       (EN.Certificate.SharedKeys.v16666,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove147),
       (EN.Certificate.SharedKeys.v17914,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove638)]⟩,
     ⟨(blockIndex 32), (blockIndex 65), ByShape.mark32, ByShape.mark65, ByShape.template192, [
       (EN.Certificate.SharedKeys.v16667,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove147),
       (EN.Certificate.SharedKeys.v17913,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove638)]⟩,
     ⟨(blockIndex 32), (blockIndex 66), ByShape.mark32, ByShape.mark66, ByShape.template192, [
       (EN.Certificate.SharedKeys.v16669,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove147),
       (EN.Certificate.SharedKeys.v17916,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove638)]⟩,
     ⟨(blockIndex 32), (blockIndex 67), ByShape.mark32, ByShape.mark67, ByShape.template193, [
       (EN.Certificate.SharedKeys.v04145,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 32), (blockIndex 68), ByShape.mark32, ByShape.mark68, ByShape.template194, [
       (EN.Certificate.SharedKeys.v16795,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove165),
       (EN.Certificate.SharedKeys.v18304,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove663)]⟩,
     ⟨(blockIndex 32), (blockIndex 69), ByShape.mark32, ByShape.mark69, ByShape.template193, [
       (EN.Certificate.SharedKeys.v04169,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 32), (blockIndex 70), ByShape.mark32, ByShape.mark70, ByShape.template194, [
       (EN.Certificate.SharedKeys.v16805,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove165),
       (EN.Certificate.SharedKeys.v18325,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove663)]⟩,
     ⟨(blockIndex 32), (blockIndex 71), ByShape.mark32, ByShape.mark71, ByShape.template193, [
       (EN.Certificate.SharedKeys.v04193,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove15)]⟩,
     ⟨(blockIndex 32), (blockIndex 72), ByShape.mark32, ByShape.mark72, ByShape.template194, [
       (EN.Certificate.SharedKeys.v16800,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove165),
       (EN.Certificate.SharedKeys.v18319,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove663)]⟩,
     ⟨(blockIndex 32), (blockIndex 73), ByShape.mark32, ByShape.mark73, ByShape.template193, [
       (EN.Certificate.SharedKeys.v04192,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 32), (blockIndex 74), ByShape.mark32, ByShape.mark74, ByShape.template194, [
       (EN.Certificate.SharedKeys.v16809,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove165),
       (EN.Certificate.SharedKeys.v18330,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove663)]⟩,
     ⟨(blockIndex 32), (blockIndex 75), ByShape.mark32, ByShape.mark75, ByShape.template193, [
       (EN.Certificate.SharedKeys.v04199,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 32), (blockIndex 76), ByShape.mark32, ByShape.mark76, ByShape.template194, [
       (EN.Certificate.SharedKeys.v16811,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove165),
       (EN.Certificate.SharedKeys.v18337,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove663)]⟩,
     ⟨(blockIndex 32), (blockIndex 77), ByShape.mark32, ByShape.mark77, ByShape.template194, [
       (EN.Certificate.SharedKeys.v16813,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove165),
       (EN.Certificate.SharedKeys.v18339,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove663)]⟩,
     ⟨(blockIndex 32), (blockIndex 78), ByShape.mark32, ByShape.mark78, ByShape.template195, [
       (EN.Certificate.SharedKeys.v16838,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove169),
       (EN.Certificate.SharedKeys.v18350,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove666)]⟩,
     ⟨(blockIndex 32), (blockIndex 79), ByShape.mark32, ByShape.mark79, ByShape.template195, [
       (EN.Certificate.SharedKeys.v16849,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove169),
       (EN.Certificate.SharedKeys.v18364,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove667)]⟩,
     ⟨(blockIndex 32), (blockIndex 80), ByShape.mark32, ByShape.mark80, ByShape.template195, [
       (EN.Certificate.SharedKeys.v16844,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove169),
       (EN.Certificate.SharedKeys.v18362,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove666)]⟩,
     ⟨(blockIndex 32), (blockIndex 81), ByShape.mark32, ByShape.mark81, ByShape.template195, [
       (EN.Certificate.SharedKeys.v16853,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove169),
       (EN.Certificate.SharedKeys.v18367,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove666)]⟩,
     ⟨(blockIndex 32), (blockIndex 82), ByShape.mark32, ByShape.mark82, ByShape.template195, [
       (EN.Certificate.SharedKeys.v16844,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v18352,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove667)]⟩,
     ⟨(blockIndex 32), (blockIndex 83), ByShape.mark32, ByShape.mark83, ByShape.template195, [
       (EN.Certificate.SharedKeys.v16855,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove169),
       (EN.Certificate.SharedKeys.v18372,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove666)]⟩,
     ⟨(blockIndex 32), (blockIndex 84), ByShape.mark32, ByShape.mark84, ByShape.template195, [
       (EN.Certificate.SharedKeys.v16857,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove169),
       (EN.Certificate.SharedKeys.v18373,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove666)]⟩,
     ⟨(blockIndex 32), (blockIndex 85), ByShape.mark32, ByShape.mark85, ByShape.template196, [
       (EN.Certificate.SharedKeys.v17140,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove181),
       (EN.Certificate.SharedKeys.v18743,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove673)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives3616
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives3648


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 32), (blockIndex 86), ByShape.mark32, ByShape.mark86, ByShape.template196, [
      (EN.Certificate.SharedKeys.v17152,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove181),
      (EN.Certificate.SharedKeys.v18767,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove673)]⟩,
     ⟨(blockIndex 32), (blockIndex 87), ByShape.mark32, ByShape.mark87, ByShape.template196, [
       (EN.Certificate.SharedKeys.v17146,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove181),
       (EN.Certificate.SharedKeys.v18760,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove673)]⟩,
     ⟨(blockIndex 32), (blockIndex 88), ByShape.mark32, ByShape.mark88, ByShape.template196, [
       (EN.Certificate.SharedKeys.v17157,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove181),
       (EN.Certificate.SharedKeys.v18773,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove673)]⟩,
     ⟨(blockIndex 32), (blockIndex 89), ByShape.mark32, ByShape.mark89, ByShape.template196, [
       (EN.Certificate.SharedKeys.v17162,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove181),
       (EN.Certificate.SharedKeys.v18785,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove673)]⟩,
     ⟨(blockIndex 32), (blockIndex 90), ByShape.mark32, ByShape.mark90, ByShape.template196, [
       (EN.Certificate.SharedKeys.v17160,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove181),
       (EN.Certificate.SharedKeys.v18778,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove673)]⟩,
     ⟨(blockIndex 32), (blockIndex 91), ByShape.mark32, ByShape.mark91, ByShape.template196, [
       (EN.Certificate.SharedKeys.v17164,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove181),
       (EN.Certificate.SharedKeys.v18787,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove673)]⟩,
     ⟨(blockIndex 32), (blockIndex 92), ByShape.mark32, ByShape.mark92, ByShape.template197, [
       (EN.Certificate.SharedKeys.v17203,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove184),
       (EN.Certificate.SharedKeys.v18799,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove676)]⟩,
     ⟨(blockIndex 32), (blockIndex 93), ByShape.mark32, ByShape.mark93, ByShape.template197, [
       (EN.Certificate.SharedKeys.v17222,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove184),
       (EN.Certificate.SharedKeys.v18815,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove677)]⟩,
     ⟨(blockIndex 32), (blockIndex 94), ByShape.mark32, ByShape.mark94, ByShape.template197, [
       (EN.Certificate.SharedKeys.v17216,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove184),
       (EN.Certificate.SharedKeys.v18813,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove676)]⟩,
     ⟨(blockIndex 32), (blockIndex 95), ByShape.mark32, ByShape.mark95, ByShape.template197, [
       (EN.Certificate.SharedKeys.v17227,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove184),
       (EN.Certificate.SharedKeys.v18819,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove676)]⟩,
     ⟨(blockIndex 32), (blockIndex 96), ByShape.mark32, ByShape.mark96, ByShape.template197, [
       (EN.Certificate.SharedKeys.v17210,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove184),
       (EN.Certificate.SharedKeys.v18801,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove677)]⟩,
     ⟨(blockIndex 32), (blockIndex 97), ByShape.mark32, ByShape.mark97, ByShape.template197, [
       (EN.Certificate.SharedKeys.v17232,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove184),
       (EN.Certificate.SharedKeys.v18827,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove676)]⟩,
     ⟨(blockIndex 32), (blockIndex 98), ByShape.mark32, ByShape.mark98, ByShape.template197, [
       (EN.Certificate.SharedKeys.v17230,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove184),
       (EN.Certificate.SharedKeys.v18822,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove676)]⟩,
     ⟨(blockIndex 32), (blockIndex 99), ByShape.mark32, ByShape.mark99, ByShape.template197, [
       (EN.Certificate.SharedKeys.v17234,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove184),
       (EN.Certificate.SharedKeys.v18828,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove676)]⟩,
     ⟨(blockIndex 32), (blockIndex 100), ByShape.mark32, ByShape.mark100, ByShape.template198, [
       (EN.Certificate.SharedKeys.v18303,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove212),
       (EN.Certificate.SharedKeys.v19265,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove695)]⟩,
     ⟨(blockIndex 32), (blockIndex 101), ByShape.mark32, ByShape.mark101, ByShape.template198, [
       (EN.Certificate.SharedKeys.v18311,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove212),
       (EN.Certificate.SharedKeys.v19273,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove695)]⟩,
     ⟨(blockIndex 32), (blockIndex 102), ByShape.mark32, ByShape.mark102, ByShape.template198, [
       (EN.Certificate.SharedKeys.v18318,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove212),
       (EN.Certificate.SharedKeys.v19279,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove695)]⟩,
     ⟨(blockIndex 32), (blockIndex 103), ByShape.mark32, ByShape.mark103, ByShape.template198, [
       (EN.Certificate.SharedKeys.v18329,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove212),
       (EN.Certificate.SharedKeys.v19283,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove695)]⟩,
     ⟨(blockIndex 32), (blockIndex 104), ByShape.mark32, ByShape.mark104, ByShape.template198, [
       (EN.Certificate.SharedKeys.v18333,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove212),
       (EN.Certificate.SharedKeys.v19291,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove695)]⟩,
     ⟨(blockIndex 32), (blockIndex 105), ByShape.mark32, ByShape.mark105, ByShape.template198, [
       (EN.Certificate.SharedKeys.v18335,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove212),
       (EN.Certificate.SharedKeys.v19287,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove695)]⟩,
     ⟨(blockIndex 32), (blockIndex 106), ByShape.mark32, ByShape.mark106, ByShape.template198, [
       (EN.Certificate.SharedKeys.v18336,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove212),
       (EN.Certificate.SharedKeys.v19290,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove695)]⟩,
     ⟨(blockIndex 32), (blockIndex 107), ByShape.mark32, ByShape.mark107, ByShape.template199, [
       (EN.Certificate.SharedKeys.v18349,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove214),
       (EN.Certificate.SharedKeys.v19307,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove698)]⟩,
     ⟨(blockIndex 32), (blockIndex 108), ByShape.mark32, ByShape.mark108, ByShape.template199, [
       (EN.Certificate.SharedKeys.v18356,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove214),
       (EN.Certificate.SharedKeys.v19315,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove698)]⟩,
     ⟨(blockIndex 32), (blockIndex 109), ByShape.mark32, ByShape.mark109, ByShape.template199, [
       (EN.Certificate.SharedKeys.v18361,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove214),
       (EN.Certificate.SharedKeys.v19321,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove698)]⟩,
     ⟨(blockIndex 32), (blockIndex 110), ByShape.mark32, ByShape.mark110, ByShape.template199, [
       (EN.Certificate.SharedKeys.v18366,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove214),
       (EN.Certificate.SharedKeys.v19325,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove698)]⟩,
     ⟨(blockIndex 32), (blockIndex 111), ByShape.mark32, ByShape.mark111, ByShape.template199, [
       (EN.Certificate.SharedKeys.v18351,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove215),
       (EN.Certificate.SharedKeys.v19300,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove698)]⟩,
     ⟨(blockIndex 32), (blockIndex 112), ByShape.mark32, ByShape.mark112, ByShape.template199, [
       (EN.Certificate.SharedKeys.v18368,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove214),
       (EN.Certificate.SharedKeys.v19333,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove698)]⟩,
     ⟨(blockIndex 32), (blockIndex 113), ByShape.mark32, ByShape.mark113, ByShape.template199, [
       (EN.Certificate.SharedKeys.v18370,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove214),
       (EN.Certificate.SharedKeys.v19329,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove698)]⟩,
     ⟨(blockIndex 32), (blockIndex 114), ByShape.mark32, ByShape.mark114, ByShape.template199, [
       (EN.Certificate.SharedKeys.v18371,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove214),
       (EN.Certificate.SharedKeys.v19332,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove698)]⟩,
     ⟨(blockIndex 32), (blockIndex 115), ByShape.mark32, ByShape.mark115, ByShape.template200, [
       (EN.Certificate.SharedKeys.v18742,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove221),
       (EN.Certificate.SharedKeys.v19809,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove705)]⟩,
     ⟨(blockIndex 32), (blockIndex 116), ByShape.mark32, ByShape.mark116, ByShape.template200, [
       (EN.Certificate.SharedKeys.v18751,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove221),
       (EN.Certificate.SharedKeys.v19818,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove705)]⟩,
     ⟨(blockIndex 32), (blockIndex 117), ByShape.mark32, ByShape.mark117, ByShape.template200, [
       (EN.Certificate.SharedKeys.v18759,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove221),
       (EN.Certificate.SharedKeys.v19825,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove705)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives3648
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives3680


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 32), (blockIndex 118), ByShape.mark32, ByShape.mark118, ByShape.template200, [
      (EN.Certificate.SharedKeys.v18772,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove221),
      (EN.Certificate.SharedKeys.v19830,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove705)]⟩,
     ⟨(blockIndex 32), (blockIndex 119), ByShape.mark32, ByShape.mark119, ByShape.template200, [
       (EN.Certificate.SharedKeys.v18781,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove221),
       (EN.Certificate.SharedKeys.v19842,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove705)]⟩,
     ⟨(blockIndex 32), (blockIndex 120), ByShape.mark32, ByShape.mark120, ByShape.template200, [
       (EN.Certificate.SharedKeys.v18777,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove221),
       (EN.Certificate.SharedKeys.v19834,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove705)]⟩,
     ⟨(blockIndex 32), (blockIndex 121), ByShape.mark32, ByShape.mark121, ByShape.template200, [
       (EN.Certificate.SharedKeys.v18783,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove221),
       (EN.Certificate.SharedKeys.v19838,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove705)]⟩,
     ⟨(blockIndex 32), (blockIndex 122), ByShape.mark32, ByShape.mark122, ByShape.template200, [
       (EN.Certificate.SharedKeys.v18784,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove221),
       (EN.Certificate.SharedKeys.v19841,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove705)]⟩,
     ⟨(blockIndex 32), (blockIndex 123), ByShape.mark32, ByShape.mark123, ByShape.template201, [
       (EN.Certificate.SharedKeys.v18798,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove223),
       (EN.Certificate.SharedKeys.v19860,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove708)]⟩,
     ⟨(blockIndex 32), (blockIndex 124), ByShape.mark32, ByShape.mark124, ByShape.template201, [
       (EN.Certificate.SharedKeys.v18806,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove223),
       (EN.Certificate.SharedKeys.v19869,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove708)]⟩,
     ⟨(blockIndex 32), (blockIndex 125), ByShape.mark32, ByShape.mark125, ByShape.template201, [
       (EN.Certificate.SharedKeys.v18812,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove223),
       (EN.Certificate.SharedKeys.v19876,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove708)]⟩,
     ⟨(blockIndex 32), (blockIndex 126), ByShape.mark32, ByShape.mark126, ByShape.template201, [
       (EN.Certificate.SharedKeys.v18818,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove223),
       (EN.Certificate.SharedKeys.v19881,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove708)]⟩,
     ⟨(blockIndex 32), (blockIndex 127), ByShape.mark32, ByShape.mark127, ByShape.template201, [
       (EN.Certificate.SharedKeys.v18800,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove224),
       (EN.Certificate.SharedKeys.v19852,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove708)]⟩,
     ⟨(blockIndex 32), (blockIndex 128), ByShape.mark32, ByShape.mark128, ByShape.template201, [
       (EN.Certificate.SharedKeys.v18823,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove223),
       (EN.Certificate.SharedKeys.v19893,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove708)]⟩,
     ⟨(blockIndex 32), (blockIndex 129), ByShape.mark32, ByShape.mark129, ByShape.template201, [
       (EN.Certificate.SharedKeys.v18821,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove223),
       (EN.Certificate.SharedKeys.v19885,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove708)]⟩,
     ⟨(blockIndex 32), (blockIndex 130), ByShape.mark32, ByShape.mark130, ByShape.template201, [
       (EN.Certificate.SharedKeys.v18825,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove223),
       (EN.Certificate.SharedKeys.v19889,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove708)]⟩,
     ⟨(blockIndex 32), (blockIndex 131), ByShape.mark32, ByShape.mark131, ByShape.template201, [
       (EN.Certificate.SharedKeys.v18826,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove223),
       (EN.Certificate.SharedKeys.v19892,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove708)]⟩,
     ⟨(blockIndex 32), (blockIndex 197), ByShape.mark32, ByShape.mark197, ByShape.template202, [
       (EN.Certificate.SharedKeys.v19907,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove394),
       (EN.Certificate.SharedKeys.v20282,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove872)]⟩,
     ⟨(blockIndex 32), (blockIndex 198), ByShape.mark32, ByShape.mark198, ByShape.template202, [
       (EN.Certificate.SharedKeys.v19917,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove394),
       (EN.Certificate.SharedKeys.v20295,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove872)]⟩,
     ⟨(blockIndex 32), (blockIndex 199), ByShape.mark32, ByShape.mark199, ByShape.template202, [
       (EN.Certificate.SharedKeys.v19912,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove394),
       (EN.Certificate.SharedKeys.v20302,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove872)]⟩,
     ⟨(blockIndex 32), (blockIndex 201), ByShape.mark32, ByShape.mark201, ByShape.template202, [
       (EN.Certificate.SharedKeys.v19920,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove394),
       (EN.Certificate.SharedKeys.v20313,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove872)]⟩,
     ⟨(blockIndex 32), (blockIndex 202), ByShape.mark32, ByShape.mark202, ByShape.template202, [
       (EN.Certificate.SharedKeys.v19922,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove394),
       (EN.Certificate.SharedKeys.v20310,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove872)]⟩,
     ⟨(blockIndex 32), (blockIndex 204), ByShape.mark32, ByShape.mark204, ByShape.template203, [
       (EN.Certificate.SharedKeys.v19929,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove397),
       (EN.Certificate.SharedKeys.v20330,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove874)]⟩,
     ⟨(blockIndex 32), (blockIndex 205), ByShape.mark32, ByShape.mark205, ByShape.template203, [
       (EN.Certificate.SharedKeys.v19935,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove399),
       (EN.Certificate.SharedKeys.v20343,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove874)]⟩,
     ⟨(blockIndex 32), (blockIndex 206), ByShape.mark32, ByShape.mark206, ByShape.template203, [
       (EN.Certificate.SharedKeys.v19934,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove397),
       (EN.Certificate.SharedKeys.v20350,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove874)]⟩,
     ⟨(blockIndex 32), (blockIndex 208), ByShape.mark32, ByShape.mark208, ByShape.template203, [
       (EN.Certificate.SharedKeys.v19930,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove399),
       (EN.Certificate.SharedKeys.v20322,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove874)]⟩,
     ⟨(blockIndex 32), (blockIndex 209), ByShape.mark32, ByShape.mark209, ByShape.template203, [
       (EN.Certificate.SharedKeys.v19937,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove397),
       (EN.Certificate.SharedKeys.v20361,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove874)]⟩,
     ⟨(blockIndex 32), (blockIndex 210), ByShape.mark32, ByShape.mark210, ByShape.template203, [
       (EN.Certificate.SharedKeys.v19939,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove397),
       (EN.Certificate.SharedKeys.v20358,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove874)]⟩,
     ⟨(blockIndex 32), (blockIndex 212), ByShape.mark32, ByShape.mark212, ByShape.template204, [
       (EN.Certificate.SharedKeys.v19956,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove404),
       (EN.Certificate.SharedKeys.v20558,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove883)]⟩,
     ⟨(blockIndex 32), (blockIndex 213), ByShape.mark32, ByShape.mark213, ByShape.template204, [
       (EN.Certificate.SharedKeys.v19968,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove404),
       (EN.Certificate.SharedKeys.v20573,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove883)]⟩,
     ⟨(blockIndex 32), (blockIndex 214), ByShape.mark32, ByShape.mark214, ByShape.template204, [
       (EN.Certificate.SharedKeys.v19962,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove404),
       (EN.Certificate.SharedKeys.v20581,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove883)]⟩,
     ⟨(blockIndex 32), (blockIndex 216), ByShape.mark32, ByShape.mark216, ByShape.template204, [
       (EN.Certificate.SharedKeys.v19974,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove404),
       (EN.Certificate.SharedKeys.v20597,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove883)]⟩,
     ⟨(blockIndex 32), (blockIndex 217), ByShape.mark32, ByShape.mark217, ByShape.template204, [
       (EN.Certificate.SharedKeys.v19972,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove404),
       (EN.Certificate.SharedKeys.v20586,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove883)]⟩,
     ⟨(blockIndex 32), (blockIndex 218), ByShape.mark32, ByShape.mark218, ByShape.template204, [
       (EN.Certificate.SharedKeys.v19976,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove404),
       (EN.Certificate.SharedKeys.v20594,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove883)]⟩,
     ⟨(blockIndex 32), (blockIndex 220), ByShape.mark32, ByShape.mark220, ByShape.template205, [
       (EN.Certificate.SharedKeys.v19984,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove407),
       (EN.Certificate.SharedKeys.v20616,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove886)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives3680
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives3712


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 32), (blockIndex 221), ByShape.mark32, ByShape.mark221, ByShape.template205, [
      (EN.Certificate.SharedKeys.v19991,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove409),
      (EN.Certificate.SharedKeys.v20631,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove886)]⟩,
     ⟨(blockIndex 32), (blockIndex 222), ByShape.mark32, ByShape.mark222, ByShape.template205, [
       (EN.Certificate.SharedKeys.v19990,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove407),
       (EN.Certificate.SharedKeys.v20639,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove886)]⟩,
     ⟨(blockIndex 32), (blockIndex 224), ByShape.mark32, ByShape.mark224, ByShape.template205, [
       (EN.Certificate.SharedKeys.v19985,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove409),
       (EN.Certificate.SharedKeys.v20607,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove886)]⟩,
     ⟨(blockIndex 32), (blockIndex 225), ByShape.mark32, ByShape.mark225, ByShape.template205, [
       (EN.Certificate.SharedKeys.v19995,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove407),
       (EN.Certificate.SharedKeys.v20655,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove886)]⟩,
     ⟨(blockIndex 32), (blockIndex 226), ByShape.mark32, ByShape.mark226, ByShape.template205, [
       (EN.Certificate.SharedKeys.v19994,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove407),
       (EN.Certificate.SharedKeys.v20644,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove886)]⟩,
     ⟨(blockIndex 32), (blockIndex 227), ByShape.mark32, ByShape.mark227, ByShape.template205, [
       (EN.Certificate.SharedKeys.v19997,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove407),
       (EN.Certificate.SharedKeys.v20652,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove886)]⟩,
     ⟨(blockIndex 32), (blockIndex 229), ByShape.mark32, ByShape.mark229, ByShape.template206, [
       (EN.Certificate.SharedKeys.v20281,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove432),
       (EN.Certificate.SharedKeys.v20695,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove907)]⟩,
     ⟨(blockIndex 32), (blockIndex 230), ByShape.mark32, ByShape.mark230, ByShape.template206, [
       (EN.Certificate.SharedKeys.v20288,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove432),
       (EN.Certificate.SharedKeys.v20702,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove907)]⟩,
     ⟨(blockIndex 32), (blockIndex 231), ByShape.mark32, ByShape.mark231, ByShape.template206, [
       (EN.Certificate.SharedKeys.v20301,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove432),
       (EN.Certificate.SharedKeys.v20709,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove907)]⟩,
     ⟨(blockIndex 32), (blockIndex 233), ByShape.mark32, ByShape.mark233, ByShape.template206, [
       (EN.Certificate.SharedKeys.v20311,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove432),
       (EN.Certificate.SharedKeys.v20718,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove907)]⟩,
     ⟨(blockIndex 32), (blockIndex 234), ByShape.mark32, ByShape.mark234, ByShape.template206, [
       (EN.Certificate.SharedKeys.v20305,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove432),
       (EN.Certificate.SharedKeys.v20713,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove907)]⟩,
     ⟨(blockIndex 32), (blockIndex 235), ByShape.mark32, ByShape.mark235, ByShape.template206, [
       (EN.Certificate.SharedKeys.v20309,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove432),
       (EN.Certificate.SharedKeys.v20717,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove907)]⟩,
     ⟨(blockIndex 32), (blockIndex 237), ByShape.mark32, ByShape.mark237, ByShape.template207, [
       (EN.Certificate.SharedKeys.v20329,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove434),
       (EN.Certificate.SharedKeys.v20732,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove911)]⟩,
     ⟨(blockIndex 32), (blockIndex 238), ByShape.mark32, ByShape.mark238, ByShape.template207, [
       (EN.Certificate.SharedKeys.v20336,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove434),
       (EN.Certificate.SharedKeys.v20739,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove911)]⟩,
     ⟨(blockIndex 32), (blockIndex 239), ByShape.mark32, ByShape.mark239, ByShape.template207, [
       (EN.Certificate.SharedKeys.v20349,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove434),
       (EN.Certificate.SharedKeys.v20746,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove911)]⟩,
     ⟨(blockIndex 32), (blockIndex 241), ByShape.mark32, ByShape.mark241, ByShape.template207, [
       (EN.Certificate.SharedKeys.v20321,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove434),
       (EN.Certificate.SharedKeys.v20726,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove911)]⟩,
     ⟨(blockIndex 32), (blockIndex 242), ByShape.mark32, ByShape.mark242, ByShape.template207, [
       (EN.Certificate.SharedKeys.v20359,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove434),
       (EN.Certificate.SharedKeys.v20755,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove911)]⟩,
     ⟨(blockIndex 32), (blockIndex 243), ByShape.mark32, ByShape.mark243, ByShape.template207, [
       (EN.Certificate.SharedKeys.v20353,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove434),
       (EN.Certificate.SharedKeys.v20750,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove911)]⟩,
     ⟨(blockIndex 32), (blockIndex 244), ByShape.mark32, ByShape.mark244, ByShape.template207, [
       (EN.Certificate.SharedKeys.v20357,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove434),
       (EN.Certificate.SharedKeys.v20754,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove911)]⟩,
     ⟨(blockIndex 32), (blockIndex 246), ByShape.mark32, ByShape.mark246, ByShape.template208, [
       (EN.Certificate.SharedKeys.v20557,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove439),
       (EN.Certificate.SharedKeys.v20763,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove925)]⟩,
     ⟨(blockIndex 32), (blockIndex 247), ByShape.mark32, ByShape.mark247, ByShape.template208, [
       (EN.Certificate.SharedKeys.v20565,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove439),
       (EN.Certificate.SharedKeys.v20770,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove925)]⟩,
     ⟨(blockIndex 32), (blockIndex 248), ByShape.mark32, ByShape.mark248, ByShape.template208, [
       (EN.Certificate.SharedKeys.v20580,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove439),
       (EN.Certificate.SharedKeys.v20776,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove925)]⟩,
     ⟨(blockIndex 32), (blockIndex 250), ByShape.mark32, ByShape.mark250, ByShape.template208, [
       (EN.Certificate.SharedKeys.v20595,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove439),
       (EN.Certificate.SharedKeys.v20777,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove925)]⟩,
     ⟨(blockIndex 32), (blockIndex 251), ByShape.mark32, ByShape.mark251, ByShape.template208, [
       (EN.Certificate.SharedKeys.v20585,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove439),
       (EN.Certificate.SharedKeys.v20763,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove927)]⟩,
     ⟨(blockIndex 32), (blockIndex 252), ByShape.mark32, ByShape.mark252, ByShape.template208, [
       (EN.Certificate.SharedKeys.v20589,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove439),
       (EN.Certificate.SharedKeys.v20770,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove927)]⟩,
     ⟨(blockIndex 32), (blockIndex 253), ByShape.mark32, ByShape.mark253, ByShape.template208, [
       (EN.Certificate.SharedKeys.v20593,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove439),
       (EN.Certificate.SharedKeys.v20776,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove927)]⟩,
     ⟨(blockIndex 32), (blockIndex 255), ByShape.mark32, ByShape.mark255, ByShape.template209, [
       (EN.Certificate.SharedKeys.v20615,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove442),
       (EN.Certificate.SharedKeys.v20790,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove931)]⟩,
     ⟨(blockIndex 32), (blockIndex 256), ByShape.mark32, ByShape.mark256, ByShape.template209, [
       (EN.Certificate.SharedKeys.v20623,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove442),
       (EN.Certificate.SharedKeys.v20797,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove931)]⟩,
     ⟨(blockIndex 32), (blockIndex 257), ByShape.mark32, ByShape.mark257, ByShape.template209, [
       (EN.Certificate.SharedKeys.v20638,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove442),
       (EN.Certificate.SharedKeys.v20803,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove931)]⟩,
     ⟨(blockIndex 32), (blockIndex 259), ByShape.mark32, ByShape.mark259, ByShape.template209, [
       (EN.Certificate.SharedKeys.v20606,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove442),
       (EN.Certificate.SharedKeys.v20783,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove931)]⟩,
     ⟨(blockIndex 32), (blockIndex 260), ByShape.mark32, ByShape.mark260, ByShape.template209, [
       (EN.Certificate.SharedKeys.v20653,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove442),
       (EN.Certificate.SharedKeys.v20804,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove931)]⟩,
     ⟨(blockIndex 32), (blockIndex 261), ByShape.mark32, ByShape.mark261, ByShape.template209, [
       (EN.Certificate.SharedKeys.v20643,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove442),
       (EN.Certificate.SharedKeys.v20790,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove933)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives3712
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives3744


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 32), (blockIndex 262), ByShape.mark32, ByShape.mark262, ByShape.template209, [
      (EN.Certificate.SharedKeys.v20647,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove442),
      (EN.Certificate.SharedKeys.v20797,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove933)]⟩,
     ⟨(blockIndex 32), (blockIndex 263), ByShape.mark32, ByShape.mark263, ByShape.template209, [
       (EN.Certificate.SharedKeys.v20651,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove442),
       (EN.Certificate.SharedKeys.v20803,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove933)]⟩,
     ⟨(blockIndex 33), (blockIndex 33), ByShape.mark33, ByShape.mark33, ByShape.template189, [
       (EN.Certificate.SharedKeys.v16088,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove125),
       (EN.Certificate.SharedKeys.v16667,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove616)]⟩,
     ⟨(blockIndex 33), (blockIndex 51), ByShape.mark33, ByShape.mark51, ByShape.template190, [
       (EN.Certificate.SharedKeys.v16397,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove131),
       (EN.Certificate.SharedKeys.v17731,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove629)]⟩,
     ⟨(blockIndex 33), (blockIndex 52), ByShape.mark33, ByShape.mark52, ByShape.template191, [
       (EN.Certificate.SharedKeys.v16585,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove144),
       (EN.Certificate.SharedKeys.v17871,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove635)]⟩,
     ⟨(blockIndex 33), (blockIndex 53), ByShape.mark33, ByShape.mark53, ByShape.template191, [
       (EN.Certificate.SharedKeys.v16592,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove144),
       (EN.Certificate.SharedKeys.v17878,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove634)]⟩,
     ⟨(blockIndex 33), (blockIndex 54), ByShape.mark33, ByShape.mark54, ByShape.template191, [
       (EN.Certificate.SharedKeys.v16604,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove144),
       (EN.Certificate.SharedKeys.v17884,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove635)]⟩,
     ⟨(blockIndex 33), (blockIndex 56), ByShape.mark33, ByShape.mark56, ByShape.template191, [
       (EN.Certificate.SharedKeys.v16608,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove144),
       (EN.Certificate.SharedKeys.v17890,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove634)]⟩,
     ⟨(blockIndex 33), (blockIndex 57), ByShape.mark33, ByShape.mark57, ByShape.template191, [
       (EN.Certificate.SharedKeys.v16611,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove144),
       (EN.Certificate.SharedKeys.v17887,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove635)]⟩,
     ⟨(blockIndex 33), (blockIndex 58), ByShape.mark33, ByShape.mark58, ByShape.template191, [
       (EN.Certificate.SharedKeys.v16614,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove144),
       (EN.Certificate.SharedKeys.v17892,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove635)]⟩,
     ⟨(blockIndex 33), (blockIndex 59), ByShape.mark33, ByShape.mark59, ByShape.template192, [
       (EN.Certificate.SharedKeys.v16646,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove147),
       (EN.Certificate.SharedKeys.v17900,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove639)]⟩,
     ⟨(blockIndex 33), (blockIndex 60), ByShape.mark33, ByShape.mark60, ByShape.template192, [
       (EN.Certificate.SharedKeys.v16654,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove147),
       (EN.Certificate.SharedKeys.v17907,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove638)]⟩,
     ⟨(blockIndex 33), (blockIndex 61), ByShape.mark33, ByShape.mark61, ByShape.template192, [
       (EN.Certificate.SharedKeys.v16664,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove147),
       (EN.Certificate.SharedKeys.v17911,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove639)]⟩,
     ⟨(blockIndex 33), (blockIndex 63), ByShape.mark33, ByShape.mark63, ByShape.template192, [
       (EN.Certificate.SharedKeys.v16654,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove148),
       (EN.Certificate.SharedKeys.v17901,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove641)]⟩,
     ⟨(blockIndex 33), (blockIndex 64), ByShape.mark33, ByShape.mark64, ByShape.template192, [
       (EN.Certificate.SharedKeys.v16668,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove147),
       (EN.Certificate.SharedKeys.v17915,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove638)]⟩,
     ⟨(blockIndex 33), (blockIndex 65), ByShape.mark33, ByShape.mark65, ByShape.template192, [
       (EN.Certificate.SharedKeys.v16668,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove148),
       (EN.Certificate.SharedKeys.v17913,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove639)]⟩,
     ⟨(blockIndex 33), (blockIndex 66), ByShape.mark33, ByShape.mark66, ByShape.template192, [
       (EN.Certificate.SharedKeys.v16671,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove147),
       (EN.Certificate.SharedKeys.v17917,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove639)]⟩,
     ⟨(blockIndex 33), (blockIndex 67), ByShape.mark33, ByShape.mark67, ByShape.template193, [
       (EN.Certificate.SharedKeys.v04145,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 33), (blockIndex 68), ByShape.mark33, ByShape.mark68, ByShape.template194, [
       (EN.Certificate.SharedKeys.v16795,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove166),
       (EN.Certificate.SharedKeys.v18303,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove663)]⟩,
     ⟨(blockIndex 33), (blockIndex 69), ByShape.mark33, ByShape.mark69, ByShape.template193, [
       (EN.Certificate.SharedKeys.v04175,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 33), (blockIndex 70), ByShape.mark33, ByShape.mark70, ByShape.template194, [
       (EN.Certificate.SharedKeys.v16806,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove165),
       (EN.Certificate.SharedKeys.v18324,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove663)]⟩,
     ⟨(blockIndex 33), (blockIndex 71), ByShape.mark33, ByShape.mark71, ByShape.template193, [
       (EN.Certificate.SharedKeys.v04193,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove17)]⟩,
     ⟨(blockIndex 33), (blockIndex 72), ByShape.mark33, ByShape.mark72, ByShape.template194, [
       (EN.Certificate.SharedKeys.v16800,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove166),
       (EN.Certificate.SharedKeys.v18318,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove663)]⟩,
     ⟨(blockIndex 33), (blockIndex 73), ByShape.mark33, ByShape.mark73, ByShape.template193, [
       (EN.Certificate.SharedKeys.v04192,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 33), (blockIndex 74), ByShape.mark33, ByShape.mark74, ByShape.template194, [
       (EN.Certificate.SharedKeys.v16809,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove166),
       (EN.Certificate.SharedKeys.v18329,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove663)]⟩,
     ⟨(blockIndex 33), (blockIndex 75), ByShape.mark33, ByShape.mark75, ByShape.template193, [
       (EN.Certificate.SharedKeys.v04205,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 33), (blockIndex 76), ByShape.mark33, ByShape.mark76, ByShape.template194, [
       (EN.Certificate.SharedKeys.v16812,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove165),
       (EN.Certificate.SharedKeys.v18334,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove663)]⟩,
     ⟨(blockIndex 33), (blockIndex 77), ByShape.mark33, ByShape.mark77, ByShape.template194, [
       (EN.Certificate.SharedKeys.v16813,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove166),
       (EN.Certificate.SharedKeys.v18336,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove663)]⟩,
     ⟨(blockIndex 33), (blockIndex 78), ByShape.mark33, ByShape.mark78, ByShape.template195, [
       (EN.Certificate.SharedKeys.v16838,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove171),
       (EN.Certificate.SharedKeys.v18349,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove666)]⟩,
     ⟨(blockIndex 33), (blockIndex 79), ByShape.mark33, ByShape.mark79, ByShape.template195, [
       (EN.Certificate.SharedKeys.v16850,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove169),
       (EN.Certificate.SharedKeys.v18363,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove667)]⟩,
     ⟨(blockIndex 33), (blockIndex 80), ByShape.mark33, ByShape.mark80, ByShape.template195, [
       (EN.Certificate.SharedKeys.v16844,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove171),
       (EN.Certificate.SharedKeys.v18361,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove666)]⟩,
     ⟨(blockIndex 33), (blockIndex 81), ByShape.mark33, ByShape.mark81, ByShape.template195, [
       (EN.Certificate.SharedKeys.v16853,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove171),
       (EN.Certificate.SharedKeys.v18366,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove666)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives3744
end
end

section
section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives3776


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 33), (blockIndex 82), ByShape.mark33, ByShape.mark82, ByShape.template195, [
      (EN.Certificate.SharedKeys.v16844,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove172),
      (EN.Certificate.SharedKeys.v18351,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove667)]⟩,
     ⟨(blockIndex 33), (blockIndex 83), ByShape.mark33, ByShape.mark83, ByShape.template195, [
       (EN.Certificate.SharedKeys.v16856,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove169),
       (EN.Certificate.SharedKeys.v18369,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove666)]⟩,
     ⟨(blockIndex 33), (blockIndex 84), ByShape.mark33, ByShape.mark84, ByShape.template195, [
       (EN.Certificate.SharedKeys.v16857,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove171),
       (EN.Certificate.SharedKeys.v18371,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove666)]⟩,
     ⟨(blockIndex 33), (blockIndex 85), ByShape.mark33, ByShape.mark85, ByShape.template196, [
       (EN.Certificate.SharedKeys.v17140,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove182),
       (EN.Certificate.SharedKeys.v18742,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove673)]⟩,
     ⟨(blockIndex 33), (blockIndex 86), ByShape.mark33, ByShape.mark86, ByShape.template196, [
       (EN.Certificate.SharedKeys.v17153,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove181),
       (EN.Certificate.SharedKeys.v18766,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove673)]⟩,
     ⟨(blockIndex 33), (blockIndex 87), ByShape.mark33, ByShape.mark87, ByShape.template196, [
       (EN.Certificate.SharedKeys.v17146,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove182),
       (EN.Certificate.SharedKeys.v18759,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove673)]⟩,
     ⟨(blockIndex 33), (blockIndex 88), ByShape.mark33, ByShape.mark88, ByShape.template196, [
       (EN.Certificate.SharedKeys.v17157,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove182),
       (EN.Certificate.SharedKeys.v18772,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove673)]⟩,
     ⟨(blockIndex 33), (blockIndex 89), ByShape.mark33, ByShape.mark89, ByShape.template196, [
       (EN.Certificate.SharedKeys.v17163,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove181),
       (EN.Certificate.SharedKeys.v18782,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove673)]⟩,
     ⟨(blockIndex 33), (blockIndex 90), ByShape.mark33, ByShape.mark90, ByShape.template196, [
       (EN.Certificate.SharedKeys.v17160,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove182),
       (EN.Certificate.SharedKeys.v18777,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove673)]⟩,
     ⟨(blockIndex 33), (blockIndex 91), ByShape.mark33, ByShape.mark91, ByShape.template196, [
       (EN.Certificate.SharedKeys.v17164,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove182),
       (EN.Certificate.SharedKeys.v18784,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove673)]⟩,
     ⟨(blockIndex 33), (blockIndex 92), ByShape.mark33, ByShape.mark92, ByShape.template197, [
       (EN.Certificate.SharedKeys.v17203,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove185),
       (EN.Certificate.SharedKeys.v18798,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove676)]⟩,
     ⟨(blockIndex 33), (blockIndex 93), ByShape.mark33, ByShape.mark93, ByShape.template197, [
       (EN.Certificate.SharedKeys.v17223,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove184),
       (EN.Certificate.SharedKeys.v18814,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove677)]⟩,
     ⟨(blockIndex 33), (blockIndex 94), ByShape.mark33, ByShape.mark94, ByShape.template197, [
       (EN.Certificate.SharedKeys.v17216,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove185),
       (EN.Certificate.SharedKeys.v18812,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove676)]⟩,
     ⟨(blockIndex 33), (blockIndex 95), ByShape.mark33, ByShape.mark95, ByShape.template197, [
       (EN.Certificate.SharedKeys.v17227,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove185),
       (EN.Certificate.SharedKeys.v18818,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove676)]⟩,
     ⟨(blockIndex 33), (blockIndex 96), ByShape.mark33, ByShape.mark96, ByShape.template197, [
       (EN.Certificate.SharedKeys.v17210,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove185),
       (EN.Certificate.SharedKeys.v18800,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove677)]⟩,
     ⟨(blockIndex 33), (blockIndex 97), ByShape.mark33, ByShape.mark97, ByShape.template197, [
       (EN.Certificate.SharedKeys.v17233,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove184),
       (EN.Certificate.SharedKeys.v18824,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove676)]⟩,
     ⟨(blockIndex 33), (blockIndex 98), ByShape.mark33, ByShape.mark98, ByShape.template197, [
       (EN.Certificate.SharedKeys.v17230,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove185),
       (EN.Certificate.SharedKeys.v18821,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove676)]⟩,
     ⟨(blockIndex 33), (blockIndex 99), ByShape.mark33, ByShape.mark99, ByShape.template197, [
       (EN.Certificate.SharedKeys.v17234,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove185),
       (EN.Certificate.SharedKeys.v18826,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove676)]⟩,
     ⟨(blockIndex 33), (blockIndex 100), ByShape.mark33, ByShape.mark100, ByShape.template198, [
       (EN.Certificate.SharedKeys.v18304,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove212),
       (EN.Certificate.SharedKeys.v19265,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove696)]⟩,
     ⟨(blockIndex 33), (blockIndex 101), ByShape.mark33, ByShape.mark101, ByShape.template198, [
       (EN.Certificate.SharedKeys.v18312,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove212),
       (EN.Certificate.SharedKeys.v19274,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove695)]⟩,
     ⟨(blockIndex 33), (blockIndex 102), ByShape.mark33, ByShape.mark102, ByShape.template198, [
       (EN.Certificate.SharedKeys.v18319,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove212),
       (EN.Certificate.SharedKeys.v19279,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove696)]⟩,
     ⟨(blockIndex 33), (blockIndex 103), ByShape.mark33, ByShape.mark103, ByShape.template198, [
       (EN.Certificate.SharedKeys.v18330,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove212),
       (EN.Certificate.SharedKeys.v19283,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove696)]⟩,
     ⟨(blockIndex 33), (blockIndex 104), ByShape.mark33, ByShape.mark104, ByShape.template198, [
       (EN.Certificate.SharedKeys.v18334,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove212),
       (EN.Certificate.SharedKeys.v19292,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove695)]⟩,
     ⟨(blockIndex 33), (blockIndex 105), ByShape.mark33, ByShape.mark105, ByShape.template198, [
       (EN.Certificate.SharedKeys.v18338,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove212),
       (EN.Certificate.SharedKeys.v19288,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove695)]⟩,
     ⟨(blockIndex 33), (blockIndex 106), ByShape.mark33, ByShape.mark106, ByShape.template198, [
       (EN.Certificate.SharedKeys.v18339,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove212),
       (EN.Certificate.SharedKeys.v19290,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove696)]⟩,
     ⟨(blockIndex 33), (blockIndex 107), ByShape.mark33, ByShape.mark107, ByShape.template199, [
       (EN.Certificate.SharedKeys.v18350,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove214),
       (EN.Certificate.SharedKeys.v19307,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove699)]⟩,
     ⟨(blockIndex 33), (blockIndex 108), ByShape.mark33, ByShape.mark108, ByShape.template199, [
       (EN.Certificate.SharedKeys.v18357,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove214),
       (EN.Certificate.SharedKeys.v19316,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove698)]⟩,
     ⟨(blockIndex 33), (blockIndex 109), ByShape.mark33, ByShape.mark109, ByShape.template199, [
       (EN.Certificate.SharedKeys.v18362,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove214),
       (EN.Certificate.SharedKeys.v19321,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove699)]⟩,
     ⟨(blockIndex 33), (blockIndex 110), ByShape.mark33, ByShape.mark110, ByShape.template199, [
       (EN.Certificate.SharedKeys.v18367,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove214),
       (EN.Certificate.SharedKeys.v19325,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove699)]⟩,
     ⟨(blockIndex 33), (blockIndex 111), ByShape.mark33, ByShape.mark111, ByShape.template199, [
       (EN.Certificate.SharedKeys.v18352,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove215),
       (EN.Certificate.SharedKeys.v19300,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove699)]⟩,
     ⟨(blockIndex 33), (blockIndex 112), ByShape.mark33, ByShape.mark112, ByShape.template199, [
       (EN.Certificate.SharedKeys.v18369,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove214),
       (EN.Certificate.SharedKeys.v19334,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove698)]⟩,
     ⟨(blockIndex 33), (blockIndex 113), ByShape.mark33, ByShape.mark113, ByShape.template199, [
       (EN.Certificate.SharedKeys.v18371,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove215),
       (EN.Certificate.SharedKeys.v19330,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove698)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives3776
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives3808


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 33), (blockIndex 114), ByShape.mark33, ByShape.mark114, ByShape.template199, [
      (EN.Certificate.SharedKeys.v18373,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove214),
      (EN.Certificate.SharedKeys.v19332,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove699)]⟩,
     ⟨(blockIndex 33), (blockIndex 115), ByShape.mark33, ByShape.mark115, ByShape.template200, [
       (EN.Certificate.SharedKeys.v18743,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove221),
       (EN.Certificate.SharedKeys.v19809,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove706)]⟩,
     ⟨(blockIndex 33), (blockIndex 116), ByShape.mark33, ByShape.mark116, ByShape.template200, [
       (EN.Certificate.SharedKeys.v18752,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove221),
       (EN.Certificate.SharedKeys.v19819,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove705)]⟩,
     ⟨(blockIndex 33), (blockIndex 117), ByShape.mark33, ByShape.mark117, ByShape.template200, [
       (EN.Certificate.SharedKeys.v18760,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove221),
       (EN.Certificate.SharedKeys.v19825,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove706)]⟩,
     ⟨(blockIndex 33), (blockIndex 118), ByShape.mark33, ByShape.mark118, ByShape.template200, [
       (EN.Certificate.SharedKeys.v18773,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove221),
       (EN.Certificate.SharedKeys.v19830,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove706)]⟩,
     ⟨(blockIndex 33), (blockIndex 119), ByShape.mark33, ByShape.mark119, ByShape.template200, [
       (EN.Certificate.SharedKeys.v18782,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove221),
       (EN.Certificate.SharedKeys.v19843,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove705)]⟩,
     ⟨(blockIndex 33), (blockIndex 120), ByShape.mark33, ByShape.mark120, ByShape.template200, [
       (EN.Certificate.SharedKeys.v18778,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove221),
       (EN.Certificate.SharedKeys.v19834,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove706)]⟩,
     ⟨(blockIndex 33), (blockIndex 121), ByShape.mark33, ByShape.mark121, ByShape.template200, [
       (EN.Certificate.SharedKeys.v18786,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove221),
       (EN.Certificate.SharedKeys.v19839,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove705)]⟩,
     ⟨(blockIndex 33), (blockIndex 122), ByShape.mark33, ByShape.mark122, ByShape.template200, [
       (EN.Certificate.SharedKeys.v18787,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove221),
       (EN.Certificate.SharedKeys.v19841,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove706)]⟩,
     ⟨(blockIndex 33), (blockIndex 123), ByShape.mark33, ByShape.mark123, ByShape.template201, [
       (EN.Certificate.SharedKeys.v18799,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove223),
       (EN.Certificate.SharedKeys.v19860,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove709)]⟩,
     ⟨(blockIndex 33), (blockIndex 124), ByShape.mark33, ByShape.mark124, ByShape.template201, [
       (EN.Certificate.SharedKeys.v18807,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove223),
       (EN.Certificate.SharedKeys.v19870,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove708)]⟩,
     ⟨(blockIndex 33), (blockIndex 125), ByShape.mark33, ByShape.mark125, ByShape.template201, [
       (EN.Certificate.SharedKeys.v18813,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove223),
       (EN.Certificate.SharedKeys.v19876,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove709)]⟩,
     ⟨(blockIndex 33), (blockIndex 126), ByShape.mark33, ByShape.mark126, ByShape.template201, [
       (EN.Certificate.SharedKeys.v18819,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove223),
       (EN.Certificate.SharedKeys.v19881,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove709)]⟩,
     ⟨(blockIndex 33), (blockIndex 127), ByShape.mark33, ByShape.mark127, ByShape.template201, [
       (EN.Certificate.SharedKeys.v18801,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove224),
       (EN.Certificate.SharedKeys.v19852,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove709)]⟩,
     ⟨(blockIndex 33), (blockIndex 128), ByShape.mark33, ByShape.mark128, ByShape.template201, [
       (EN.Certificate.SharedKeys.v18824,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove223),
       (EN.Certificate.SharedKeys.v19894,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove708)]⟩,
     ⟨(blockIndex 33), (blockIndex 129), ByShape.mark33, ByShape.mark129, ByShape.template201, [
       (EN.Certificate.SharedKeys.v18822,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove223),
       (EN.Certificate.SharedKeys.v19885,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove709)]⟩,
     ⟨(blockIndex 33), (blockIndex 130), ByShape.mark33, ByShape.mark130, ByShape.template201, [
       (EN.Certificate.SharedKeys.v18826,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove224),
       (EN.Certificate.SharedKeys.v19890,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove708)]⟩,
     ⟨(blockIndex 33), (blockIndex 131), ByShape.mark33, ByShape.mark131, ByShape.template201, [
       (EN.Certificate.SharedKeys.v18828,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove223),
       (EN.Certificate.SharedKeys.v19892,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove709)]⟩,
     ⟨(blockIndex 33), (blockIndex 197), ByShape.mark33, ByShape.mark197, ByShape.template202, [
       (EN.Certificate.SharedKeys.v19907,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove395),
       (EN.Certificate.SharedKeys.v20281,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove872)]⟩,
     ⟨(blockIndex 33), (blockIndex 198), ByShape.mark33, ByShape.mark198, ByShape.template202, [
       (EN.Certificate.SharedKeys.v19918,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove394),
       (EN.Certificate.SharedKeys.v20294,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove872)]⟩,
     ⟨(blockIndex 33), (blockIndex 199), ByShape.mark33, ByShape.mark199, ByShape.template202, [
       (EN.Certificate.SharedKeys.v19912,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove395),
       (EN.Certificate.SharedKeys.v20301,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove872)]⟩,
     ⟨(blockIndex 33), (blockIndex 201), ByShape.mark33, ByShape.mark201, ByShape.template202, [
       (EN.Certificate.SharedKeys.v19921,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove394),
       (EN.Certificate.SharedKeys.v20312,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove872)]⟩,
     ⟨(blockIndex 33), (blockIndex 202), ByShape.mark33, ByShape.mark202, ByShape.template202, [
       (EN.Certificate.SharedKeys.v19922,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove395),
       (EN.Certificate.SharedKeys.v20309,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove872)]⟩,
     ⟨(blockIndex 33), (blockIndex 204), ByShape.mark33, ByShape.mark204, ByShape.template203, [
       (EN.Certificate.SharedKeys.v19929,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove398),
       (EN.Certificate.SharedKeys.v20329,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove874)]⟩,
     ⟨(blockIndex 33), (blockIndex 205), ByShape.mark33, ByShape.mark205, ByShape.template203, [
       (EN.Certificate.SharedKeys.v19936,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove399),
       (EN.Certificate.SharedKeys.v20342,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove874)]⟩,
     ⟨(blockIndex 33), (blockIndex 206), ByShape.mark33, ByShape.mark206, ByShape.template203, [
       (EN.Certificate.SharedKeys.v19934,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove398),
       (EN.Certificate.SharedKeys.v20349,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove874)]⟩,
     ⟨(blockIndex 33), (blockIndex 208), ByShape.mark33, ByShape.mark208, ByShape.template203, [
       (EN.Certificate.SharedKeys.v19930,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove400),
       (EN.Certificate.SharedKeys.v20321,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove874)]⟩,
     ⟨(blockIndex 33), (blockIndex 209), ByShape.mark33, ByShape.mark209, ByShape.template203, [
       (EN.Certificate.SharedKeys.v19938,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove397),
       (EN.Certificate.SharedKeys.v20360,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove874)]⟩,
     ⟨(blockIndex 33), (blockIndex 210), ByShape.mark33, ByShape.mark210, ByShape.template203, [
       (EN.Certificate.SharedKeys.v19939,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove398),
       (EN.Certificate.SharedKeys.v20357,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove874)]⟩,
     ⟨(blockIndex 33), (blockIndex 212), ByShape.mark33, ByShape.mark212, ByShape.template204, [
       (EN.Certificate.SharedKeys.v19956,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove405),
       (EN.Certificate.SharedKeys.v20557,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove883)]⟩,
     ⟨(blockIndex 33), (blockIndex 213), ByShape.mark33, ByShape.mark213, ByShape.template204, [
       (EN.Certificate.SharedKeys.v19969,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove404),
       (EN.Certificate.SharedKeys.v20572,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove883)]⟩,
     ⟨(blockIndex 33), (blockIndex 214), ByShape.mark33, ByShape.mark214, ByShape.template204, [
       (EN.Certificate.SharedKeys.v19962,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove405),
       (EN.Certificate.SharedKeys.v20580,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove883)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives3808
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives3840


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 33), (blockIndex 216), ByShape.mark33, ByShape.mark216, ByShape.template204, [
      (EN.Certificate.SharedKeys.v19975,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove404),
      (EN.Certificate.SharedKeys.v20596,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove883)]⟩,
     ⟨(blockIndex 33), (blockIndex 217), ByShape.mark33, ByShape.mark217, ByShape.template204, [
       (EN.Certificate.SharedKeys.v19972,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove405),
       (EN.Certificate.SharedKeys.v20585,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove883)]⟩,
     ⟨(blockIndex 33), (blockIndex 218), ByShape.mark33, ByShape.mark218, ByShape.template204, [
       (EN.Certificate.SharedKeys.v19976,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove405),
       (EN.Certificate.SharedKeys.v20593,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove883)]⟩,
     ⟨(blockIndex 33), (blockIndex 220), ByShape.mark33, ByShape.mark220, ByShape.template205, [
       (EN.Certificate.SharedKeys.v19984,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove408),
       (EN.Certificate.SharedKeys.v20615,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove886)]⟩,
     ⟨(blockIndex 33), (blockIndex 221), ByShape.mark33, ByShape.mark221, ByShape.template205, [
       (EN.Certificate.SharedKeys.v19992,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove409),
       (EN.Certificate.SharedKeys.v20630,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove886)]⟩,
     ⟨(blockIndex 33), (blockIndex 222), ByShape.mark33, ByShape.mark222, ByShape.template205, [
       (EN.Certificate.SharedKeys.v19990,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove408),
       (EN.Certificate.SharedKeys.v20638,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove886)]⟩,
     ⟨(blockIndex 33), (blockIndex 224), ByShape.mark33, ByShape.mark224, ByShape.template205, [
       (EN.Certificate.SharedKeys.v19985,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove410),
       (EN.Certificate.SharedKeys.v20606,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove886)]⟩,
     ⟨(blockIndex 33), (blockIndex 225), ByShape.mark33, ByShape.mark225, ByShape.template205, [
       (EN.Certificate.SharedKeys.v19996,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove407),
       (EN.Certificate.SharedKeys.v20654,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove886)]⟩,
     ⟨(blockIndex 33), (blockIndex 226), ByShape.mark33, ByShape.mark226, ByShape.template205, [
       (EN.Certificate.SharedKeys.v19994,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove408),
       (EN.Certificate.SharedKeys.v20643,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove886)]⟩,
     ⟨(blockIndex 33), (blockIndex 227), ByShape.mark33, ByShape.mark227, ByShape.template205, [
       (EN.Certificate.SharedKeys.v19997,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove408),
       (EN.Certificate.SharedKeys.v20651,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove886)]⟩,
     ⟨(blockIndex 33), (blockIndex 229), ByShape.mark33, ByShape.mark229, ByShape.template206, [
       (EN.Certificate.SharedKeys.v20282,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove432),
       (EN.Certificate.SharedKeys.v20695,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove908)]⟩,
     ⟨(blockIndex 33), (blockIndex 230), ByShape.mark33, ByShape.mark230, ByShape.template206, [
       (EN.Certificate.SharedKeys.v20289,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove432),
       (EN.Certificate.SharedKeys.v20703,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove907)]⟩,
     ⟨(blockIndex 33), (blockIndex 231), ByShape.mark33, ByShape.mark231, ByShape.template206, [
       (EN.Certificate.SharedKeys.v20302,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove432),
       (EN.Certificate.SharedKeys.v20709,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove908)]⟩,
     ⟨(blockIndex 33), (blockIndex 233), ByShape.mark33, ByShape.mark233, ByShape.template206, [
       (EN.Certificate.SharedKeys.v20312,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove432),
       (EN.Certificate.SharedKeys.v20719,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove907)]⟩,
     ⟨(blockIndex 33), (blockIndex 234), ByShape.mark33, ByShape.mark234, ByShape.template206, [
       (EN.Certificate.SharedKeys.v20306,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove432),
       (EN.Certificate.SharedKeys.v20714,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove907)]⟩,
     ⟨(blockIndex 33), (blockIndex 235), ByShape.mark33, ByShape.mark235, ByShape.template206, [
       (EN.Certificate.SharedKeys.v20310,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove432),
       (EN.Certificate.SharedKeys.v20717,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove908)]⟩,
     ⟨(blockIndex 33), (blockIndex 237), ByShape.mark33, ByShape.mark237, ByShape.template207, [
       (EN.Certificate.SharedKeys.v20330,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove434),
       (EN.Certificate.SharedKeys.v20732,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove912)]⟩,
     ⟨(blockIndex 33), (blockIndex 238), ByShape.mark33, ByShape.mark238, ByShape.template207, [
       (EN.Certificate.SharedKeys.v20337,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove434),
       (EN.Certificate.SharedKeys.v20740,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove911)]⟩,
     ⟨(blockIndex 33), (blockIndex 239), ByShape.mark33, ByShape.mark239, ByShape.template207, [
       (EN.Certificate.SharedKeys.v20350,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove434),
       (EN.Certificate.SharedKeys.v20746,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove912)]⟩,
     ⟨(blockIndex 33), (blockIndex 241), ByShape.mark33, ByShape.mark241, ByShape.template207, [
       (EN.Certificate.SharedKeys.v20322,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove434),
       (EN.Certificate.SharedKeys.v20726,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove912)]⟩,
     ⟨(blockIndex 33), (blockIndex 242), ByShape.mark33, ByShape.mark242, ByShape.template207, [
       (EN.Certificate.SharedKeys.v20360,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove434),
       (EN.Certificate.SharedKeys.v20756,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove911)]⟩,
     ⟨(blockIndex 33), (blockIndex 243), ByShape.mark33, ByShape.mark243, ByShape.template207, [
       (EN.Certificate.SharedKeys.v20354,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove434),
       (EN.Certificate.SharedKeys.v20751,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove911)]⟩,
     ⟨(blockIndex 33), (blockIndex 244), ByShape.mark33, ByShape.mark244, ByShape.template207, [
       (EN.Certificate.SharedKeys.v20358,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove434),
       (EN.Certificate.SharedKeys.v20754,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove912)]⟩,
     ⟨(blockIndex 33), (blockIndex 246), ByShape.mark33, ByShape.mark246, ByShape.template208, [
       (EN.Certificate.SharedKeys.v20558,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove439),
       (EN.Certificate.SharedKeys.v20763,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove926)]⟩,
     ⟨(blockIndex 33), (blockIndex 247), ByShape.mark33, ByShape.mark247, ByShape.template208, [
       (EN.Certificate.SharedKeys.v20566,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove439),
       (EN.Certificate.SharedKeys.v20771,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove925)]⟩,
     ⟨(blockIndex 33), (blockIndex 248), ByShape.mark33, ByShape.mark248, ByShape.template208, [
       (EN.Certificate.SharedKeys.v20581,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove439),
       (EN.Certificate.SharedKeys.v20776,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove926)]⟩,
     ⟨(blockIndex 33), (blockIndex 250), ByShape.mark33, ByShape.mark250, ByShape.template208, [
       (EN.Certificate.SharedKeys.v20596,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove439),
       (EN.Certificate.SharedKeys.v20778,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove925)]⟩,
     ⟨(blockIndex 33), (blockIndex 251), ByShape.mark33, ByShape.mark251, ByShape.template208, [
       (EN.Certificate.SharedKeys.v20586,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove439),
       (EN.Certificate.SharedKeys.v20763,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove928)]⟩,
     ⟨(blockIndex 33), (blockIndex 252), ByShape.mark33, ByShape.mark252, ByShape.template208, [
       (EN.Certificate.SharedKeys.v20590,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove439),
       (EN.Certificate.SharedKeys.v20771,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove927)]⟩,
     ⟨(blockIndex 33), (blockIndex 253), ByShape.mark33, ByShape.mark253, ByShape.template208, [
       (EN.Certificate.SharedKeys.v20594,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove439),
       (EN.Certificate.SharedKeys.v20776,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove928)]⟩,
     ⟨(blockIndex 33), (blockIndex 255), ByShape.mark33, ByShape.mark255, ByShape.template209, [
       (EN.Certificate.SharedKeys.v20616,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove442),
       (EN.Certificate.SharedKeys.v20790,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove932)]⟩,
     ⟨(blockIndex 33), (blockIndex 256), ByShape.mark33, ByShape.mark256, ByShape.template209, [
       (EN.Certificate.SharedKeys.v20624,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove442),
       (EN.Certificate.SharedKeys.v20798,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove931)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives3840
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives3872


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 33), (blockIndex 257), ByShape.mark33, ByShape.mark257, ByShape.template209, [
      (EN.Certificate.SharedKeys.v20639,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove442),
      (EN.Certificate.SharedKeys.v20803,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove932)]⟩,
     ⟨(blockIndex 33), (blockIndex 259), ByShape.mark33, ByShape.mark259, ByShape.template209, [
       (EN.Certificate.SharedKeys.v20607,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove442),
       (EN.Certificate.SharedKeys.v20783,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove932)]⟩,
     ⟨(blockIndex 33), (blockIndex 260), ByShape.mark33, ByShape.mark260, ByShape.template209, [
       (EN.Certificate.SharedKeys.v20654,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove442),
       (EN.Certificate.SharedKeys.v20805,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove931)]⟩,
     ⟨(blockIndex 33), (blockIndex 261), ByShape.mark33, ByShape.mark261, ByShape.template209, [
       (EN.Certificate.SharedKeys.v20644,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove442),
       (EN.Certificate.SharedKeys.v20790,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove934)]⟩,
     ⟨(blockIndex 33), (blockIndex 262), ByShape.mark33, ByShape.mark262, ByShape.template209, [
       (EN.Certificate.SharedKeys.v20648,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove442),
       (EN.Certificate.SharedKeys.v20798,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove933)]⟩,
     ⟨(blockIndex 33), (blockIndex 263), ByShape.mark33, ByShape.mark263, ByShape.template209, [
       (EN.Certificate.SharedKeys.v20652,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove442),
       (EN.Certificate.SharedKeys.v20803,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove934)]⟩,
     ⟨(blockIndex 52), (blockIndex 52), ByShape.mark52, ByShape.mark52, ByShape.template219, [
       (EN.Certificate.SharedKeys.v17751,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove149),
       (EN.Certificate.SharedKeys.v21572,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove642)]⟩,
     ⟨(blockIndex 52), (blockIndex 53), ByShape.mark52, ByShape.mark53, ByShape.template219, [
       (EN.Certificate.SharedKeys.v17752,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove149),
       (EN.Certificate.SharedKeys.v21573,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove642)]⟩,
     ⟨(blockIndex 52), (blockIndex 54), ByShape.mark52, ByShape.mark54, ByShape.template219, [
       (EN.Certificate.SharedKeys.v17753,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove149),
       (EN.Certificate.SharedKeys.v21574,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove642)]⟩,
     ⟨(blockIndex 52), (blockIndex 56), ByShape.mark52, ByShape.mark56, ByShape.template219, [
       (EN.Certificate.SharedKeys.v17754,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove149),
       (EN.Certificate.SharedKeys.v21575,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove642)]⟩,
     ⟨(blockIndex 52), (blockIndex 57), ByShape.mark52, ByShape.mark57, ByShape.template219, [
       (EN.Certificate.SharedKeys.v17755,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove150),
       (EN.Certificate.SharedKeys.v21576,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove643)]⟩,
     ⟨(blockIndex 52), (blockIndex 58), ByShape.mark52, ByShape.mark58, ByShape.template219, [
       (EN.Certificate.SharedKeys.v17756,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove150),
       (EN.Certificate.SharedKeys.v21577,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove643)]⟩,
     ⟨(blockIndex 52), (blockIndex 59), ByShape.mark52, ByShape.mark59, ByShape.template220, [
       (EN.Certificate.SharedKeys.v17823,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove151),
       (EN.Certificate.SharedKeys.v21593,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove644)]⟩,
     ⟨(blockIndex 52), (blockIndex 60), ByShape.mark52, ByShape.mark60, ByShape.template220, [
       (EN.Certificate.SharedKeys.v17824,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove151),
       (EN.Certificate.SharedKeys.v21594,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove644)]⟩,
     ⟨(blockIndex 52), (blockIndex 61), ByShape.mark52, ByShape.mark61, ByShape.template220, [
       (EN.Certificate.SharedKeys.v17826,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove151),
       (EN.Certificate.SharedKeys.v21595,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove644)]⟩,
     ⟨(blockIndex 52), (blockIndex 63), ByShape.mark52, ByShape.mark63, ByShape.template220, [
       (EN.Certificate.SharedKeys.v17825,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove151),
       (EN.Certificate.SharedKeys.v21594,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove645)]⟩,
     ⟨(blockIndex 52), (blockIndex 64), ByShape.mark52, ByShape.mark64, ByShape.template220, [
       (EN.Certificate.SharedKeys.v17827,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove151),
       (EN.Certificate.SharedKeys.v21596,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove644)]⟩,
     ⟨(blockIndex 52), (blockIndex 65), ByShape.mark52, ByShape.mark65, ByShape.template220, [
       (EN.Certificate.SharedKeys.v17828,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove151),
       (EN.Certificate.SharedKeys.v21596,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove645)]⟩,
     ⟨(blockIndex 52), (blockIndex 66), ByShape.mark52, ByShape.mark66, ByShape.template220, [
       (EN.Certificate.SharedKeys.v17830,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove151),
       (EN.Certificate.SharedKeys.v21598,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove644)]⟩,
     ⟨(blockIndex 52), (blockIndex 67), ByShape.mark52, ByShape.mark67, ByShape.template221, [
       (EN.Certificate.SharedKeys.v04561,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove23)]⟩,
     ⟨(blockIndex 52), (blockIndex 68), ByShape.mark52, ByShape.mark68, ByShape.template222, [
       (EN.Certificate.SharedKeys.v21649,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove186),
       (EN.Certificate.SharedKeys.v22326,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove678)]⟩,
     ⟨(blockIndex 52), (blockIndex 69), ByShape.mark52, ByShape.mark69, ByShape.template221, [
       (EN.Certificate.SharedKeys.v04567,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove23)]⟩,
     ⟨(blockIndex 52), (blockIndex 70), ByShape.mark52, ByShape.mark70, ByShape.template222, [
       (EN.Certificate.SharedKeys.v21650,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove186),
       (EN.Certificate.SharedKeys.v22327,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove678)]⟩,
     ⟨(blockIndex 52), (blockIndex 71), ByShape.mark52, ByShape.mark71, ByShape.template221, [
       (EN.Certificate.SharedKeys.v04573,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 52), (blockIndex 72), ByShape.mark52, ByShape.mark72, ByShape.template222, [
       (EN.Certificate.SharedKeys.v21644,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove186),
       (EN.Certificate.SharedKeys.v22328,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove678)]⟩,
     ⟨(blockIndex 52), (blockIndex 73), ByShape.mark52, ByShape.mark73, ByShape.template221, [
       (EN.Certificate.SharedKeys.v04572,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove23)]⟩,
     ⟨(blockIndex 52), (blockIndex 74), ByShape.mark52, ByShape.mark74, ByShape.template222, [
       (EN.Certificate.SharedKeys.v21651,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove186),
       (EN.Certificate.SharedKeys.v22329,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove678)]⟩,
     ⟨(blockIndex 52), (blockIndex 75), ByShape.mark52, ByShape.mark75, ByShape.template221, [
       (EN.Certificate.SharedKeys.v04579,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove23)]⟩,
     ⟨(blockIndex 52), (blockIndex 76), ByShape.mark52, ByShape.mark76, ByShape.template222, [
       (EN.Certificate.SharedKeys.v21653,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove186),
       (EN.Certificate.SharedKeys.v22334,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove678)]⟩,
     ⟨(blockIndex 52), (blockIndex 77), ByShape.mark52, ByShape.mark77, ByShape.template222, [
       (EN.Certificate.SharedKeys.v21652,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove186),
       (EN.Certificate.SharedKeys.v22331,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove678)]⟩,
     ⟨(blockIndex 52), (blockIndex 78), ByShape.mark52, ByShape.mark78, ByShape.template223, [
       (EN.Certificate.SharedKeys.v21715,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove192),
       (EN.Certificate.SharedKeys.v22365,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove682)]⟩,
     ⟨(blockIndex 52), (blockIndex 79), ByShape.mark52, ByShape.mark79, ByShape.template223, [
       (EN.Certificate.SharedKeys.v21716,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove192),
       (EN.Certificate.SharedKeys.v22366,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove682)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives3872
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives3904


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 52), (blockIndex 80), ByShape.mark52, ByShape.mark80, ByShape.template223, [
      (EN.Certificate.SharedKeys.v21709,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove192),
      (EN.Certificate.SharedKeys.v22367,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove682)]⟩,
     ⟨(blockIndex 52), (blockIndex 81), ByShape.mark52, ByShape.mark81, ByShape.template223, [
       (EN.Certificate.SharedKeys.v21717,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove192),
       (EN.Certificate.SharedKeys.v22368,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove682)]⟩,
     ⟨(blockIndex 52), (blockIndex 82), ByShape.mark52, ByShape.mark82, ByShape.template223, [
       (EN.Certificate.SharedKeys.v21709,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove193),
       (EN.Certificate.SharedKeys.v22358,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove682)]⟩,
     ⟨(blockIndex 52), (blockIndex 83), ByShape.mark52, ByShape.mark83, ByShape.template223, [
       (EN.Certificate.SharedKeys.v21719,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove192),
       (EN.Certificate.SharedKeys.v22373,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove682)]⟩,
     ⟨(blockIndex 52), (blockIndex 84), ByShape.mark52, ByShape.mark84, ByShape.template223, [
       (EN.Certificate.SharedKeys.v21718,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove192),
       (EN.Certificate.SharedKeys.v22370,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove682)]⟩,
     ⟨(blockIndex 52), (blockIndex 85), ByShape.mark52, ByShape.mark85, ByShape.template224, [
       (EN.Certificate.SharedKeys.v22226,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove202),
       (EN.Certificate.SharedKeys.v22955,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove686)]⟩,
     ⟨(blockIndex 52), (blockIndex 86), ByShape.mark52, ByShape.mark86, ByShape.template224, [
       (EN.Certificate.SharedKeys.v22227,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove202),
       (EN.Certificate.SharedKeys.v22956,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove686)]⟩,
     ⟨(blockIndex 52), (blockIndex 87), ByShape.mark52, ByShape.mark87, ByShape.template224, [
       (EN.Certificate.SharedKeys.v22228,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove202),
       (EN.Certificate.SharedKeys.v22957,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove686)]⟩,
     ⟨(blockIndex 52), (blockIndex 88), ByShape.mark52, ByShape.mark88, ByShape.template224, [
       (EN.Certificate.SharedKeys.v22229,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove202),
       (EN.Certificate.SharedKeys.v22958,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove686)]⟩,
     ⟨(blockIndex 52), (blockIndex 89), ByShape.mark52, ByShape.mark89, ByShape.template224, [
       (EN.Certificate.SharedKeys.v22232,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove202),
       (EN.Certificate.SharedKeys.v22963,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove686)]⟩,
     ⟨(blockIndex 52), (blockIndex 90), ByShape.mark52, ByShape.mark90, ByShape.template224, [
       (EN.Certificate.SharedKeys.v22230,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove202),
       (EN.Certificate.SharedKeys.v22959,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove686)]⟩,
     ⟨(blockIndex 52), (blockIndex 91), ByShape.mark52, ByShape.mark91, ByShape.template224, [
       (EN.Certificate.SharedKeys.v22231,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove202),
       (EN.Certificate.SharedKeys.v22961,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove686)]⟩,
     ⟨(blockIndex 52), (blockIndex 92), ByShape.mark52, ByShape.mark92, ByShape.template225, [
       (EN.Certificate.SharedKeys.v22281,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove205),
       (EN.Certificate.SharedKeys.v23021,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove689)]⟩,
     ⟨(blockIndex 52), (blockIndex 93), ByShape.mark52, ByShape.mark93, ByShape.template225, [
       (EN.Certificate.SharedKeys.v22282,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove205),
       (EN.Certificate.SharedKeys.v23022,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove689)]⟩,
     ⟨(blockIndex 52), (blockIndex 94), ByShape.mark52, ByShape.mark94, ByShape.template225, [
       (EN.Certificate.SharedKeys.v22283,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove205),
       (EN.Certificate.SharedKeys.v23023,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove689)]⟩,
     ⟨(blockIndex 52), (blockIndex 95), ByShape.mark52, ByShape.mark95, ByShape.template225, [
       (EN.Certificate.SharedKeys.v22284,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove205),
       (EN.Certificate.SharedKeys.v23024,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove689)]⟩,
     ⟨(blockIndex 52), (blockIndex 96), ByShape.mark52, ByShape.mark96, ByShape.template225, [
       (EN.Certificate.SharedKeys.v22272,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove205),
       (EN.Certificate.SharedKeys.v23011,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove689)]⟩,
     ⟨(blockIndex 52), (blockIndex 97), ByShape.mark52, ByShape.mark97, ByShape.template225, [
       (EN.Certificate.SharedKeys.v22287,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove205),
       (EN.Certificate.SharedKeys.v23029,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove689)]⟩,
     ⟨(blockIndex 52), (blockIndex 98), ByShape.mark52, ByShape.mark98, ByShape.template225, [
       (EN.Certificate.SharedKeys.v22285,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove205),
       (EN.Certificate.SharedKeys.v23025,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove689)]⟩,
     ⟨(blockIndex 52), (blockIndex 99), ByShape.mark52, ByShape.mark99, ByShape.template225, [
       (EN.Certificate.SharedKeys.v22286,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove205),
       (EN.Certificate.SharedKeys.v23027,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove689)]⟩,
     ⟨(blockIndex 52), (blockIndex 100), ByShape.mark52, ByShape.mark100, ByShape.template226, [
       (EN.Certificate.SharedKeys.v22235,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove225),
       (EN.Certificate.SharedKeys.v22965,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove710)]⟩,
     ⟨(blockIndex 52), (blockIndex 101), ByShape.mark52, ByShape.mark101, ByShape.template226, [
       (EN.Certificate.SharedKeys.v22227,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove225),
       (EN.Certificate.SharedKeys.v22956,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove710)]⟩,
     ⟨(blockIndex 52), (blockIndex 102), ByShape.mark52, ByShape.mark102, ByShape.template226, [
       (EN.Certificate.SharedKeys.v22236,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove225),
       (EN.Certificate.SharedKeys.v22966,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove710)]⟩,
     ⟨(blockIndex 52), (blockIndex 103), ByShape.mark52, ByShape.mark103, ByShape.template226, [
       (EN.Certificate.SharedKeys.v22237,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove225),
       (EN.Certificate.SharedKeys.v22967,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove710)]⟩,
     ⟨(blockIndex 52), (blockIndex 104), ByShape.mark52, ByShape.mark104, ByShape.template226, [
       (EN.Certificate.SharedKeys.v22240,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove225),
       (EN.Certificate.SharedKeys.v22972,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove710)]⟩,
     ⟨(blockIndex 52), (blockIndex 105), ByShape.mark52, ByShape.mark105, ByShape.template226, [
       (EN.Certificate.SharedKeys.v22238,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove225),
       (EN.Certificate.SharedKeys.v22968,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove710)]⟩,
     ⟨(blockIndex 52), (blockIndex 106), ByShape.mark52, ByShape.mark106, ByShape.template226, [
       (EN.Certificate.SharedKeys.v22239,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove225),
       (EN.Certificate.SharedKeys.v22970,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove710)]⟩,
     ⟨(blockIndex 52), (blockIndex 107), ByShape.mark52, ByShape.mark107, ByShape.template227, [
       (EN.Certificate.SharedKeys.v22290,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove227),
       (EN.Certificate.SharedKeys.v23031,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove713)]⟩,
     ⟨(blockIndex 52), (blockIndex 108), ByShape.mark52, ByShape.mark108, ByShape.template227, [
       (EN.Certificate.SharedKeys.v22282,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove227),
       (EN.Certificate.SharedKeys.v23022,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove713)]⟩,
     ⟨(blockIndex 52), (blockIndex 109), ByShape.mark52, ByShape.mark109, ByShape.template227, [
       (EN.Certificate.SharedKeys.v22291,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove227),
       (EN.Certificate.SharedKeys.v23032,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove713)]⟩,
     ⟨(blockIndex 52), (blockIndex 110), ByShape.mark52, ByShape.mark110, ByShape.template227, [
       (EN.Certificate.SharedKeys.v22292,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove227),
       (EN.Certificate.SharedKeys.v23033,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove713)]⟩,
     ⟨(blockIndex 52), (blockIndex 111), ByShape.mark52, ByShape.mark111, ByShape.template227, [
       (EN.Certificate.SharedKeys.v22273,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove227),
       (EN.Certificate.SharedKeys.v23012,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove713)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives3904
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives3936


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 52), (blockIndex 112), ByShape.mark52, ByShape.mark112, ByShape.template227, [
      (EN.Certificate.SharedKeys.v22295,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove227),
      (EN.Certificate.SharedKeys.v23038,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove713)]⟩,
     ⟨(blockIndex 52), (blockIndex 113), ByShape.mark52, ByShape.mark113, ByShape.template227, [
       (EN.Certificate.SharedKeys.v22293,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove227),
       (EN.Certificate.SharedKeys.v23034,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove713)]⟩,
     ⟨(blockIndex 52), (blockIndex 114), ByShape.mark52, ByShape.mark114, ByShape.template227, [
       (EN.Certificate.SharedKeys.v22294,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove227),
       (EN.Certificate.SharedKeys.v23036,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove713)]⟩,
     ⟨(blockIndex 52), (blockIndex 115), ByShape.mark52, ByShape.mark115, ByShape.template228, [
       (EN.Certificate.SharedKeys.v22809,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove229),
       (EN.Certificate.SharedKeys.v23328,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove716)]⟩,
     ⟨(blockIndex 52), (blockIndex 116), ByShape.mark52, ByShape.mark116, ByShape.template228, [
       (EN.Certificate.SharedKeys.v22810,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove229),
       (EN.Certificate.SharedKeys.v23329,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove716)]⟩,
     ⟨(blockIndex 52), (blockIndex 117), ByShape.mark52, ByShape.mark117, ByShape.template228, [
       (EN.Certificate.SharedKeys.v22811,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove229),
       (EN.Certificate.SharedKeys.v23330,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove716)]⟩,
     ⟨(blockIndex 52), (blockIndex 118), ByShape.mark52, ByShape.mark118, ByShape.template228, [
       (EN.Certificate.SharedKeys.v22812,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove229),
       (EN.Certificate.SharedKeys.v23331,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove716)]⟩,
     ⟨(blockIndex 52), (blockIndex 119), ByShape.mark52, ByShape.mark119, ByShape.template228, [
       (EN.Certificate.SharedKeys.v22816,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove229),
       (EN.Certificate.SharedKeys.v23336,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove716)]⟩,
     ⟨(blockIndex 52), (blockIndex 120), ByShape.mark52, ByShape.mark120, ByShape.template228, [
       (EN.Certificate.SharedKeys.v22813,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove229),
       (EN.Certificate.SharedKeys.v23332,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove716)]⟩,
     ⟨(blockIndex 52), (blockIndex 121), ByShape.mark52, ByShape.mark121, ByShape.template228, [
       (EN.Certificate.SharedKeys.v22814,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove229),
       (EN.Certificate.SharedKeys.v23333,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove716)]⟩,
     ⟨(blockIndex 52), (blockIndex 122), ByShape.mark52, ByShape.mark122, ByShape.template228, [
       (EN.Certificate.SharedKeys.v22815,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove229),
       (EN.Certificate.SharedKeys.v23335,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove716)]⟩,
     ⟨(blockIndex 52), (blockIndex 123), ByShape.mark52, ByShape.mark123, ByShape.template229, [
       (EN.Certificate.SharedKeys.v22851,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove233),
       (EN.Certificate.SharedKeys.v23379,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove722)]⟩,
     ⟨(blockIndex 52), (blockIndex 124), ByShape.mark52, ByShape.mark124, ByShape.template229, [
       (EN.Certificate.SharedKeys.v22852,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove233),
       (EN.Certificate.SharedKeys.v23380,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove722)]⟩,
     ⟨(blockIndex 52), (blockIndex 125), ByShape.mark52, ByShape.mark125, ByShape.template229, [
       (EN.Certificate.SharedKeys.v22853,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove233),
       (EN.Certificate.SharedKeys.v23381,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove722)]⟩,
     ⟨(blockIndex 52), (blockIndex 126), ByShape.mark52, ByShape.mark126, ByShape.template229, [
       (EN.Certificate.SharedKeys.v22854,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove233),
       (EN.Certificate.SharedKeys.v23382,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove722)]⟩,
     ⟨(blockIndex 52), (blockIndex 127), ByShape.mark52, ByShape.mark127, ByShape.template229, [
       (EN.Certificate.SharedKeys.v22844,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove233),
       (EN.Certificate.SharedKeys.v23371,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove722)]⟩,
     ⟨(blockIndex 52), (blockIndex 128), ByShape.mark52, ByShape.mark128, ByShape.template229, [
       (EN.Certificate.SharedKeys.v22858,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove233),
       (EN.Certificate.SharedKeys.v23387,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove722)]⟩,
     ⟨(blockIndex 52), (blockIndex 129), ByShape.mark52, ByShape.mark129, ByShape.template229, [
       (EN.Certificate.SharedKeys.v22855,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove233),
       (EN.Certificate.SharedKeys.v23383,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove722)]⟩,
     ⟨(blockIndex 52), (blockIndex 130), ByShape.mark52, ByShape.mark130, ByShape.template229, [
       (EN.Certificate.SharedKeys.v22856,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove233),
       (EN.Certificate.SharedKeys.v23384,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove722)]⟩,
     ⟨(blockIndex 52), (blockIndex 131), ByShape.mark52, ByShape.mark131, ByShape.template229, [
       (EN.Certificate.SharedKeys.v22857,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove233),
       (EN.Certificate.SharedKeys.v23386,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove722)]⟩,
     ⟨(blockIndex 52), (blockIndex 197), ByShape.mark52, ByShape.mark197, ByShape.template230, [
       (EN.Certificate.SharedKeys.v23526,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove411),
       (EN.Certificate.SharedKeys.v23776,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove887)]⟩,
     ⟨(blockIndex 52), (blockIndex 198), ByShape.mark52, ByShape.mark198, ByShape.template230, [
       (EN.Certificate.SharedKeys.v23527,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove411),
       (EN.Certificate.SharedKeys.v23777,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove887)]⟩,
     ⟨(blockIndex 52), (blockIndex 199), ByShape.mark52, ByShape.mark199, ByShape.template230, [
       (EN.Certificate.SharedKeys.v23528,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove411),
       (EN.Certificate.SharedKeys.v23778,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove887)]⟩,
     ⟨(blockIndex 52), (blockIndex 201), ByShape.mark52, ByShape.mark201, ByShape.template230, [
       (EN.Certificate.SharedKeys.v23530,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove411),
       (EN.Certificate.SharedKeys.v23783,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove887)]⟩,
     ⟨(blockIndex 52), (blockIndex 202), ByShape.mark52, ByShape.mark202, ByShape.template230, [
       (EN.Certificate.SharedKeys.v23529,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove411),
       (EN.Certificate.SharedKeys.v23780,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove887)]⟩,
     ⟨(blockIndex 52), (blockIndex 204), ByShape.mark52, ByShape.mark204, ByShape.template231, [
       (EN.Certificate.SharedKeys.v23553,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove417),
       (EN.Certificate.SharedKeys.v23810,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove891)]⟩,
     ⟨(blockIndex 52), (blockIndex 205), ByShape.mark52, ByShape.mark205, ByShape.template231, [
       (EN.Certificate.SharedKeys.v23554,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove417),
       (EN.Certificate.SharedKeys.v23811,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove891)]⟩,
     ⟨(blockIndex 52), (blockIndex 206), ByShape.mark52, ByShape.mark206, ByShape.template231, [
       (EN.Certificate.SharedKeys.v23555,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove417),
       (EN.Certificate.SharedKeys.v23812,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove891)]⟩,
     ⟨(blockIndex 52), (blockIndex 208), ByShape.mark52, ByShape.mark208, ByShape.template231, [
       (EN.Certificate.SharedKeys.v23548,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove417),
       (EN.Certificate.SharedKeys.v23804,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove891)]⟩,
     ⟨(blockIndex 52), (blockIndex 209), ByShape.mark52, ByShape.mark209, ByShape.template231, [
       (EN.Certificate.SharedKeys.v23557,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove417),
       (EN.Certificate.SharedKeys.v23817,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove891)]⟩,
     ⟨(blockIndex 52), (blockIndex 210), ByShape.mark52, ByShape.mark210, ByShape.template231, [
       (EN.Certificate.SharedKeys.v23556,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove417),
       (EN.Certificate.SharedKeys.v23814,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove891)]⟩,
     ⟨(blockIndex 52), (blockIndex 212), ByShape.mark52, ByShape.mark212, ByShape.template232, [
       (EN.Certificate.SharedKeys.v23689,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove423),
       (EN.Certificate.SharedKeys.v23956,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove895)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives3936
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives3968


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 52), (blockIndex 213), ByShape.mark52, ByShape.mark213, ByShape.template232, [
      (EN.Certificate.SharedKeys.v23690,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove423),
      (EN.Certificate.SharedKeys.v23957,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove895)]⟩,
     ⟨(blockIndex 52), (blockIndex 214), ByShape.mark52, ByShape.mark214, ByShape.template232, [
       (EN.Certificate.SharedKeys.v23691,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove423),
       (EN.Certificate.SharedKeys.v23958,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove895)]⟩,
     ⟨(blockIndex 52), (blockIndex 216), ByShape.mark52, ByShape.mark216, ByShape.template232, [
       (EN.Certificate.SharedKeys.v23694,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove423),
       (EN.Certificate.SharedKeys.v23963,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove895)]⟩,
     ⟨(blockIndex 52), (blockIndex 217), ByShape.mark52, ByShape.mark217, ByShape.template232, [
       (EN.Certificate.SharedKeys.v23692,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove423),
       (EN.Certificate.SharedKeys.v23959,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove895)]⟩,
     ⟨(blockIndex 52), (blockIndex 218), ByShape.mark52, ByShape.mark218, ByShape.template232, [
       (EN.Certificate.SharedKeys.v23693,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove423),
       (EN.Certificate.SharedKeys.v23961,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove895)]⟩,
     ⟨(blockIndex 52), (blockIndex 220), ByShape.mark52, ByShape.mark220, ByShape.template233, [
       (EN.Certificate.SharedKeys.v23737,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove426),
       (EN.Certificate.SharedKeys.v23989,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove899)]⟩,
     ⟨(blockIndex 52), (blockIndex 221), ByShape.mark52, ByShape.mark221, ByShape.template233, [
       (EN.Certificate.SharedKeys.v23738,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove426),
       (EN.Certificate.SharedKeys.v23990,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove899)]⟩,
     ⟨(blockIndex 52), (blockIndex 222), ByShape.mark52, ByShape.mark222, ByShape.template233, [
       (EN.Certificate.SharedKeys.v23739,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove426),
       (EN.Certificate.SharedKeys.v23991,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove899)]⟩,
     ⟨(blockIndex 52), (blockIndex 224), ByShape.mark52, ByShape.mark224, ByShape.template233, [
       (EN.Certificate.SharedKeys.v23729,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove426),
       (EN.Certificate.SharedKeys.v23984,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove899)]⟩,
     ⟨(blockIndex 52), (blockIndex 225), ByShape.mark52, ByShape.mark225, ByShape.template233, [
       (EN.Certificate.SharedKeys.v23742,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove426),
       (EN.Certificate.SharedKeys.v23996,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove899)]⟩,
     ⟨(blockIndex 52), (blockIndex 226), ByShape.mark52, ByShape.mark226, ByShape.template233, [
       (EN.Certificate.SharedKeys.v23740,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove426),
       (EN.Certificate.SharedKeys.v23992,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove899)]⟩,
     ⟨(blockIndex 52), (blockIndex 227), ByShape.mark52, ByShape.mark227, ByShape.template233, [
       (EN.Certificate.SharedKeys.v23741,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove426),
       (EN.Certificate.SharedKeys.v23994,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove899)]⟩,
     ⟨(blockIndex 52), (blockIndex 229), ByShape.mark52, ByShape.mark229, ByShape.template234, [
       (EN.Certificate.SharedKeys.v23697,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove443),
       (EN.Certificate.SharedKeys.v23965,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove935)]⟩,
     ⟨(blockIndex 52), (blockIndex 230), ByShape.mark52, ByShape.mark230, ByShape.template234, [
       (EN.Certificate.SharedKeys.v23690,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove443),
       (EN.Certificate.SharedKeys.v23957,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove935)]⟩,
     ⟨(blockIndex 52), (blockIndex 231), ByShape.mark52, ByShape.mark231, ByShape.template234, [
       (EN.Certificate.SharedKeys.v23698,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove443),
       (EN.Certificate.SharedKeys.v23966,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove935)]⟩,
     ⟨(blockIndex 52), (blockIndex 233), ByShape.mark52, ByShape.mark233, ByShape.template234, [
       (EN.Certificate.SharedKeys.v23701,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove443),
       (EN.Certificate.SharedKeys.v23970,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove935)]⟩,
     ⟨(blockIndex 52), (blockIndex 234), ByShape.mark52, ByShape.mark234, ByShape.template234, [
       (EN.Certificate.SharedKeys.v23699,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove443),
       (EN.Certificate.SharedKeys.v23960,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove936)]⟩,
     ⟨(blockIndex 52), (blockIndex 235), ByShape.mark52, ByShape.mark235, ByShape.template234, [
       (EN.Certificate.SharedKeys.v23700,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove443),
       (EN.Certificate.SharedKeys.v23968,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove935)]⟩,
     ⟨(blockIndex 52), (blockIndex 237), ByShape.mark52, ByShape.mark237, ByShape.template235, [
       (EN.Certificate.SharedKeys.v23745,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove445),
       (EN.Certificate.SharedKeys.v23998,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove939)]⟩,
     ⟨(blockIndex 52), (blockIndex 238), ByShape.mark52, ByShape.mark238, ByShape.template235, [
       (EN.Certificate.SharedKeys.v23738,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove445),
       (EN.Certificate.SharedKeys.v23990,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove939)]⟩,
     ⟨(blockIndex 52), (blockIndex 239), ByShape.mark52, ByShape.mark239, ByShape.template235, [
       (EN.Certificate.SharedKeys.v23746,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove445),
       (EN.Certificate.SharedKeys.v23999,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove939)]⟩,
     ⟨(blockIndex 52), (blockIndex 241), ByShape.mark52, ByShape.mark241, ByShape.template235, [
       (EN.Certificate.SharedKeys.v23730,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove445),
       (EN.Certificate.SharedKeys.v23985,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove939)]⟩,
     ⟨(blockIndex 52), (blockIndex 242), ByShape.mark52, ByShape.mark242, ByShape.template235, [
       (EN.Certificate.SharedKeys.v23749,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove445),
       (EN.Certificate.SharedKeys.v24003,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove939)]⟩,
     ⟨(blockIndex 52), (blockIndex 243), ByShape.mark52, ByShape.mark243, ByShape.template235, [
       (EN.Certificate.SharedKeys.v23747,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove445),
       (EN.Certificate.SharedKeys.v23993,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove940)]⟩,
     ⟨(blockIndex 52), (blockIndex 244), ByShape.mark52, ByShape.mark244, ByShape.template235, [
       (EN.Certificate.SharedKeys.v23748,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove445),
       (EN.Certificate.SharedKeys.v24001,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove939)]⟩,
     ⟨(blockIndex 52), (blockIndex 246), ByShape.mark52, ByShape.mark246, ByShape.template236, [
       (EN.Certificate.SharedKeys.v23913,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove447),
       (EN.Certificate.SharedKeys.v24039,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove943)]⟩,
     ⟨(blockIndex 52), (blockIndex 247), ByShape.mark52, ByShape.mark247, ByShape.template236, [
       (EN.Certificate.SharedKeys.v23914,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove447),
       (EN.Certificate.SharedKeys.v24040,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove943)]⟩,
     ⟨(blockIndex 52), (blockIndex 248), ByShape.mark52, ByShape.mark248, ByShape.template236, [
       (EN.Certificate.SharedKeys.v23915,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove447),
       (EN.Certificate.SharedKeys.v24041,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove943)]⟩,
     ⟨(blockIndex 52), (blockIndex 250), ByShape.mark52, ByShape.mark250, ByShape.template236, [
       (EN.Certificate.SharedKeys.v23919,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove447),
       (EN.Certificate.SharedKeys.v24042,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove943)]⟩,
     ⟨(blockIndex 52), (blockIndex 251), ByShape.mark52, ByShape.mark251, ByShape.template236, [
       (EN.Certificate.SharedKeys.v23916,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove447),
       (EN.Certificate.SharedKeys.v24020,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove943)]⟩,
     ⟨(blockIndex 52), (blockIndex 252), ByShape.mark52, ByShape.mark252, ByShape.template236, [
       (EN.Certificate.SharedKeys.v23917,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove447),
       (EN.Certificate.SharedKeys.v24021,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove945)]⟩,
     ⟨(blockIndex 52), (blockIndex 253), ByShape.mark52, ByShape.mark253, ByShape.template236, [
       (EN.Certificate.SharedKeys.v23918,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove447),
       (EN.Certificate.SharedKeys.v24034,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove943)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives3968
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives4000


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 52), (blockIndex 255), ByShape.mark52, ByShape.mark255, ByShape.template237, [
      (EN.Certificate.SharedKeys.v23937,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove453),
      (EN.Certificate.SharedKeys.v24084,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove953)]⟩,
     ⟨(blockIndex 52), (blockIndex 256), ByShape.mark52, ByShape.mark256, ByShape.template237, [
       (EN.Certificate.SharedKeys.v23938,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove453),
       (EN.Certificate.SharedKeys.v24085,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove953)]⟩,
     ⟨(blockIndex 52), (blockIndex 257), ByShape.mark52, ByShape.mark257, ByShape.template237, [
       (EN.Certificate.SharedKeys.v23939,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove453),
       (EN.Certificate.SharedKeys.v24086,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove953)]⟩,
     ⟨(blockIndex 52), (blockIndex 259), ByShape.mark52, ByShape.mark259, ByShape.template237, [
       (EN.Certificate.SharedKeys.v23933,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove453),
       (EN.Certificate.SharedKeys.v24057,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove953)]⟩,
     ⟨(blockIndex 52), (blockIndex 260), ByShape.mark52, ByShape.mark260, ByShape.template237, [
       (EN.Certificate.SharedKeys.v23943,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove453),
       (EN.Certificate.SharedKeys.v24087,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove953)]⟩,
     ⟨(blockIndex 52), (blockIndex 261), ByShape.mark52, ByShape.mark261, ByShape.template237, [
       (EN.Certificate.SharedKeys.v23940,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove453),
       (EN.Certificate.SharedKeys.v24065,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove953)]⟩,
     ⟨(blockIndex 52), (blockIndex 262), ByShape.mark52, ByShape.mark262, ByShape.template237, [
       (EN.Certificate.SharedKeys.v23941,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove453),
       (EN.Certificate.SharedKeys.v24066,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove955)]⟩,
     ⟨(blockIndex 52), (blockIndex 263), ByShape.mark52, ByShape.mark263, ByShape.template237, [
       (EN.Certificate.SharedKeys.v23942,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove453),
       (EN.Certificate.SharedKeys.v24079,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove953)]⟩,
     ⟨(blockIndex 54), (blockIndex 54), ByShape.mark54, ByShape.mark54, ByShape.template219, [
       (EN.Certificate.SharedKeys.v17757,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove149),
       (EN.Certificate.SharedKeys.v21579,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove642)]⟩,
     ⟨(blockIndex 54), (blockIndex 55), ByShape.mark54, ByShape.mark55, ByShape.template219, [
       (EN.Certificate.SharedKeys.v17758,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove149),
       (EN.Certificate.SharedKeys.v21580,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove642)]⟩,
     ⟨(blockIndex 54), (blockIndex 56), ByShape.mark54, ByShape.mark56, ByShape.template219, [
       (EN.Certificate.SharedKeys.v17759,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove149),
       (EN.Certificate.SharedKeys.v21581,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove642)]⟩,
     ⟨(blockIndex 54), (blockIndex 57), ByShape.mark54, ByShape.mark57, ByShape.template219, [
       (EN.Certificate.SharedKeys.v17760,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove150),
       (EN.Certificate.SharedKeys.v21582,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove643)]⟩,
     ⟨(blockIndex 54), (blockIndex 59), ByShape.mark54, ByShape.mark59, ByShape.template220, [
       (EN.Certificate.SharedKeys.v17826,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove151),
       (EN.Certificate.SharedKeys.v21595,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove644)]⟩,
     ⟨(blockIndex 54), (blockIndex 61), ByShape.mark54, ByShape.mark61, ByShape.template220, [
       (EN.Certificate.SharedKeys.v17837,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove151),
       (EN.Certificate.SharedKeys.v21600,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove644)]⟩,
     ⟨(blockIndex 54), (blockIndex 62), ByShape.mark54, ByShape.mark62, ByShape.template220, [
       (EN.Certificate.SharedKeys.v17838,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove151),
       (EN.Certificate.SharedKeys.v21601,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove644)]⟩,
     ⟨(blockIndex 54), (blockIndex 63), ByShape.mark54, ByShape.mark63, ByShape.template220, [
       (EN.Certificate.SharedKeys.v17833,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove151),
       (EN.Certificate.SharedKeys.v21595,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove647)]⟩,
     ⟨(blockIndex 54), (blockIndex 64), ByShape.mark54, ByShape.mark64, ByShape.template220, [
       (EN.Certificate.SharedKeys.v17839,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove151),
       (EN.Certificate.SharedKeys.v21602,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove644)]⟩,
     ⟨(blockIndex 54), (blockIndex 65), ByShape.mark54, ByShape.mark65, ByShape.template220, [
       (EN.Certificate.SharedKeys.v17840,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove151),
       (EN.Certificate.SharedKeys.v21602,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove645)]⟩,
     ⟨(blockIndex 54), (blockIndex 67), ByShape.mark54, ByShape.mark67, ByShape.template221, [
       (EN.Certificate.SharedKeys.v04573,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 54), (blockIndex 68), ByShape.mark54, ByShape.mark68, ByShape.template222, [
       (EN.Certificate.SharedKeys.v21644,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove186),
       (EN.Certificate.SharedKeys.v22328,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove678)]⟩,
     ⟨(blockIndex 54), (blockIndex 71), ByShape.mark54, ByShape.mark71, ByShape.template221, [
       (EN.Certificate.SharedKeys.v04598,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 54), (blockIndex 72), ByShape.mark54, ByShape.mark72, ByShape.template222, [
       (EN.Certificate.SharedKeys.v21643,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove186),
       (EN.Certificate.SharedKeys.v22335,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove678)]⟩,
     ⟨(blockIndex 54), (blockIndex 73), ByShape.mark54, ByShape.mark73, ByShape.template221, [
       (EN.Certificate.SharedKeys.v04603,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove23)]⟩,
     ⟨(blockIndex 54), (blockIndex 74), ByShape.mark54, ByShape.mark74, ByShape.template222, [
       (EN.Certificate.SharedKeys.v21645,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove186),
       (EN.Certificate.SharedKeys.v22336,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove678)]⟩,
     ⟨(blockIndex 54), (blockIndex 75), ByShape.mark54, ByShape.mark75, ByShape.template221, [
       (EN.Certificate.SharedKeys.v04609,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 54), (blockIndex 76), ByShape.mark54, ByShape.mark76, ByShape.template222, [
       (EN.Certificate.SharedKeys.v21647,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove186),
       (EN.Certificate.SharedKeys.v22340,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove678)]⟩,
     ⟨(blockIndex 54), (blockIndex 77), ByShape.mark54, ByShape.mark77, ByShape.template222, [
       (EN.Certificate.SharedKeys.v21646,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove186),
       (EN.Certificate.SharedKeys.v22338,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove678)]⟩,
     ⟨(blockIndex 54), (blockIndex 78), ByShape.mark54, ByShape.mark78, ByShape.template223, [
       (EN.Certificate.SharedKeys.v21709,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove192),
       (EN.Certificate.SharedKeys.v22367,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove682)]⟩,
     ⟨(blockIndex 54), (blockIndex 80), ByShape.mark54, ByShape.mark80, ByShape.template223, [
       (EN.Certificate.SharedKeys.v21708,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove192),
       (EN.Certificate.SharedKeys.v22374,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove682)]⟩,
     ⟨(blockIndex 54), (blockIndex 81), ByShape.mark54, ByShape.mark81, ByShape.template223, [
       (EN.Certificate.SharedKeys.v21711,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove192),
       (EN.Certificate.SharedKeys.v22375,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove682)]⟩,
     ⟨(blockIndex 54), (blockIndex 82), ByShape.mark54, ByShape.mark82, ByShape.template223, [
       (EN.Certificate.SharedKeys.v21710,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove192),
       (EN.Certificate.SharedKeys.v22359,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove682)]⟩,
     ⟨(blockIndex 54), (blockIndex 83), ByShape.mark54, ByShape.mark83, ByShape.template223, [
       (EN.Certificate.SharedKeys.v21713,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove192),
       (EN.Certificate.SharedKeys.v22379,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove682)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives4000
end
end
end
