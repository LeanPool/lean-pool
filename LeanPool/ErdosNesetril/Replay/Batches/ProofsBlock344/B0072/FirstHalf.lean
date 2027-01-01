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
public import LeanPool.ErdosNesetril.Replay.Keys.P013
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
public import LeanPool.ErdosNesetril.Replay.Keys.P011
public import LeanPool.ErdosNesetril.Replay.Keys.P029
public import LeanPool.ErdosNesetril.Replay.Keys.P042
public import LeanPool.ErdosNesetril.Replay.Keys.P030
public import LeanPool.ErdosNesetril.Replay.Keys.P032
public import LeanPool.ErdosNesetril.Replay.Keys.P033
public import LeanPool.ErdosNesetril.Replay.Keys.P046
public import LeanPool.ErdosNesetril.Replay.Keys.P047
public import LeanPool.ErdosNesetril.Replay.Keys.P038
public import LeanPool.ErdosNesetril.Replay.Keys.P039
public import LeanPool.ErdosNesetril.Replay.Keys.P048
public import LeanPool.ErdosNesetril.Replay.Keys.P049
public import LeanPool.ErdosNesetril.Replay.Keys.P043
public import LeanPool.ErdosNesetril.Replay.Keys.P044
public import LeanPool.ErdosNesetril.Replay.Keys.P050
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock344MaskMovesPart.B0001
public import LeanPool.ErdosNesetril.Replay.Keys.P045
public import LeanPool.ErdosNesetril.Replay.Keys.P031
public import LeanPool.ErdosNesetril.Replay.Keys.P034
public import LeanPool.ErdosNesetril.Replay.Keys.P035
public import LeanPool.ErdosNesetril.Replay.Keys.P040
public import LeanPool.ErdosNesetril.Replay.Keys.P055
public import LeanPool.ErdosNesetril.Replay.Keys.P041
public import LeanPool.ErdosNesetril.Replay.Keys.P056
public import LeanPool.ErdosNesetril.Replay.Keys.P057
public import LeanPool.ErdosNesetril.Replay.Keys.P058
public import LeanPool.ErdosNesetril.Replay.Keys.P059

/-! Check a batch of rooted flag data and its contribution to the gluing sum. -/

@[expose] public section

/- ENReplay.Batches.ProofsBlock344.B0072 -/
section
section
section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives3584


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 15), (blockIndex 49), ByShape.mark15, ByShape.mark49, ByShape.template43, [
      (EN.Certificate.SharedKeys.v06401,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 15), (blockIndex 50), ByShape.mark15, ByShape.mark50, ByShape.template42, [
       (EN.Certificate.SharedKeys.v02763,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 15), (blockIndex 51), ByShape.mark15, ByShape.mark51, ByShape.template43, [
       (EN.Certificate.SharedKeys.v06296,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 15), (blockIndex 52), ByShape.mark15, ByShape.mark52, ByShape.template43, [
       (EN.Certificate.SharedKeys.v06331,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 15), (blockIndex 53), ByShape.mark15, ByShape.mark53, ByShape.template44, [
       (EN.Certificate.SharedKeys.v07748,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 15), (blockIndex 54), ByShape.mark15, ByShape.mark54, ByShape.template44, [
       (EN.Certificate.SharedKeys.v07821,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 15), (blockIndex 55), ByShape.mark15, ByShape.mark55, ByShape.template44, [
       (EN.Certificate.SharedKeys.v07780,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 15), (blockIndex 56), ByShape.mark15, ByShape.mark56, ByShape.template44, [
       (EN.Certificate.SharedKeys.v07821,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove10)]⟩,
     ⟨(blockIndex 15), (blockIndex 57), ByShape.mark15, ByShape.mark57, ByShape.template44, [
       (EN.Certificate.SharedKeys.v07840,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 15), (blockIndex 58), ByShape.mark15, ByShape.mark58, ByShape.template44, [
       (EN.Certificate.SharedKeys.v07866,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 15), (blockIndex 59), ByShape.mark15, ByShape.mark59, ByShape.template44, [
       (EN.Certificate.SharedKeys.v07860,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 15), (blockIndex 60), ByShape.mark15, ByShape.mark60, ByShape.template44, [
       (EN.Certificate.SharedKeys.v07860,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove10)]⟩,
     ⟨(blockIndex 15), (blockIndex 61), ByShape.mark15, ByShape.mark61, ByShape.template45, [
       (EN.Certificate.SharedKeys.v09636,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove11)]⟩,
     ⟨(blockIndex 15), (blockIndex 62), ByShape.mark15, ByShape.mark62, ByShape.template45, [
       (EN.Certificate.SharedKeys.v09696,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove12)]⟩,
     ⟨(blockIndex 15), (blockIndex 63), ByShape.mark15, ByShape.mark63, ByShape.template45, [
       (EN.Certificate.SharedKeys.v09703,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove12)]⟩,
     ⟨(blockIndex 15), (blockIndex 64), ByShape.mark15, ByShape.mark64, ByShape.template45, [
       (EN.Certificate.SharedKeys.v09628,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove12)]⟩,
     ⟨(blockIndex 15), (blockIndex 65), ByShape.mark15, ByShape.mark65, ByShape.template45, [
       (EN.Certificate.SharedKeys.v09670,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove12)]⟩,
     ⟨(blockIndex 15), (blockIndex 66), ByShape.mark15, ByShape.mark66, ByShape.template45, [
       (EN.Certificate.SharedKeys.v09676,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove12)]⟩,
     ⟨(blockIndex 15), (blockIndex 67), ByShape.mark15, ByShape.mark67, ByShape.template45, [
       (EN.Certificate.SharedKeys.v09682,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove12)]⟩,
     ⟨(blockIndex 15), (blockIndex 68), ByShape.mark15, ByShape.mark68, ByShape.template45, [
       (EN.Certificate.SharedKeys.v09689,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove12)]⟩,
     ⟨(blockIndex 15), (blockIndex 69), ByShape.mark15, ByShape.mark69, ByShape.template46, [
       (EN.Certificate.SharedKeys.v10459,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 15), (blockIndex 70), ByShape.mark15, ByShape.mark70, ByShape.template46, [
       (EN.Certificate.SharedKeys.v10564,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 15), (blockIndex 71), ByShape.mark15, ByShape.mark71, ByShape.template46, [
       (EN.Certificate.SharedKeys.v10606,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 15), (blockIndex 72), ByShape.mark15, ByShape.mark72, ByShape.template46, [
       (EN.Certificate.SharedKeys.v10515,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 15), (blockIndex 73), ByShape.mark15, ByShape.mark73, ByShape.template46, [
       (EN.Certificate.SharedKeys.v10641,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 15), (blockIndex 74), ByShape.mark15, ByShape.mark74, ByShape.template46, [
       (EN.Certificate.SharedKeys.v10690,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 15), (blockIndex 75), ByShape.mark15, ByShape.mark75, ByShape.template46, [
       (EN.Certificate.SharedKeys.v10669,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 15), (blockIndex 76), ByShape.mark15, ByShape.mark76, ByShape.template46, [
       (EN.Certificate.SharedKeys.v10704,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 15), (blockIndex 77), ByShape.mark15, ByShape.mark77, ByShape.template46, [
       (EN.Certificate.SharedKeys.v10697,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 15), (blockIndex 78), ByShape.mark15, ByShape.mark78, ByShape.template47, [
       (EN.Certificate.SharedKeys.v02599,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 15), (blockIndex 79), ByShape.mark15, ByShape.mark79, ByShape.template48, [
       (EN.Certificate.SharedKeys.v06344,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 15), (blockIndex 80), ByShape.mark15, ByShape.mark80, ByShape.template47, [
       (EN.Certificate.SharedKeys.v02692,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove0)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives3584
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives3616


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 15), (blockIndex 81), ByShape.mark15, ByShape.mark81, ByShape.template48, [
      (EN.Certificate.SharedKeys.v06239,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 15), (blockIndex 82), ByShape.mark15, ByShape.mark82, ByShape.template47, [
       (EN.Certificate.SharedKeys.v02748,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 15), (blockIndex 83), ByShape.mark15, ByShape.mark83, ByShape.template48, [
       (EN.Certificate.SharedKeys.v06379,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 15), (blockIndex 84), ByShape.mark15, ByShape.mark84, ByShape.template47, [
       (EN.Certificate.SharedKeys.v02654,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 15), (blockIndex 85), ByShape.mark15, ByShape.mark85, ByShape.template48, [
       (EN.Certificate.SharedKeys.v06372,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 15), (blockIndex 86), ByShape.mark15, ByShape.mark86, ByShape.template47, [
       (EN.Certificate.SharedKeys.v02730,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 15), (blockIndex 87), ByShape.mark15, ByShape.mark87, ByShape.template48, [
       (EN.Certificate.SharedKeys.v06365,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 15), (blockIndex 88), ByShape.mark15, ByShape.mark88, ByShape.template47, [
       (EN.Certificate.SharedKeys.v02764,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 15), (blockIndex 89), ByShape.mark15, ByShape.mark89, ByShape.template48, [
       (EN.Certificate.SharedKeys.v06281,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 15), (blockIndex 90), ByShape.mark15, ByShape.mark90, ByShape.template48, [
       (EN.Certificate.SharedKeys.v06316,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 15), (blockIndex 91), ByShape.mark15, ByShape.mark91, ByShape.template49, [
       (EN.Certificate.SharedKeys.v09651,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove15)]⟩,
     ⟨(blockIndex 15), (blockIndex 92), ByShape.mark15, ByShape.mark92, ByShape.template49, [
       (EN.Certificate.SharedKeys.v09665,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 15), (blockIndex 93), ByShape.mark15, ByShape.mark93, ByShape.template49, [
       (EN.Certificate.SharedKeys.v09705,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 15), (blockIndex 94), ByShape.mark15, ByShape.mark94, ByShape.template49, [
       (EN.Certificate.SharedKeys.v09691,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove15)]⟩,
     ⟨(blockIndex 15), (blockIndex 95), ByShape.mark15, ByShape.mark95, ByShape.template49, [
       (EN.Certificate.SharedKeys.v09719,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove15)]⟩,
     ⟨(blockIndex 15), (blockIndex 96), ByShape.mark15, ByShape.mark96, ByShape.template49, [
       (EN.Certificate.SharedKeys.v09738,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove15)]⟩,
     ⟨(blockIndex 15), (blockIndex 97), ByShape.mark15, ByShape.mark97, ByShape.template49, [
       (EN.Certificate.SharedKeys.v09731,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 15), (blockIndex 98), ByShape.mark15, ByShape.mark98, ByShape.template49, [
       (EN.Certificate.SharedKeys.v09743,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove15)]⟩,
     ⟨(blockIndex 15), (blockIndex 99), ByShape.mark15, ByShape.mark99, ByShape.template50, [
       (EN.Certificate.SharedKeys.v07720,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove17)]⟩,
     ⟨(blockIndex 15), (blockIndex 100), ByShape.mark15, ByShape.mark100, ByShape.template50, [
       (EN.Certificate.SharedKeys.v07765,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove17)]⟩,
     ⟨(blockIndex 15), (blockIndex 101), ByShape.mark15, ByShape.mark101, ByShape.template50, [
       (EN.Certificate.SharedKeys.v07778,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove17)]⟩,
     ⟨(blockIndex 15), (blockIndex 102), ByShape.mark15, ByShape.mark102, ByShape.template50, [
       (EN.Certificate.SharedKeys.v07759,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove17)]⟩,
     ⟨(blockIndex 15), (blockIndex 103), ByShape.mark15, ByShape.mark103, ByShape.template50, [
       (EN.Certificate.SharedKeys.v07752,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove17)]⟩,
     ⟨(blockIndex 15), (blockIndex 104), ByShape.mark15, ByShape.mark104, ByShape.template50, [
       (EN.Certificate.SharedKeys.v07759,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 15), (blockIndex 105), ByShape.mark15, ByShape.mark105, ByShape.template50, [
       (EN.Certificate.SharedKeys.v07772,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove17)]⟩,
     ⟨(blockIndex 15), (blockIndex 106), ByShape.mark15, ByShape.mark106, ByShape.template50, [
       (EN.Certificate.SharedKeys.v07772,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 15), (blockIndex 107), ByShape.mark15, ByShape.mark107, ByShape.template51, [
       (EN.Certificate.SharedKeys.v10437,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 15), (blockIndex 108), ByShape.mark15, ByShape.mark108, ByShape.template51, [
       (EN.Certificate.SharedKeys.v10591,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 15), (blockIndex 109), ByShape.mark15, ByShape.mark109, ByShape.template51, [
       (EN.Certificate.SharedKeys.v10605,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 15), (blockIndex 110), ByShape.mark15, ByShape.mark110, ByShape.template51, [
       (EN.Certificate.SharedKeys.v10598,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 15), (blockIndex 111), ByShape.mark15, ByShape.mark111, ByShape.template51, [
       (EN.Certificate.SharedKeys.v10542,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 15), (blockIndex 112), ByShape.mark15, ByShape.mark112, ByShape.template51, [
       (EN.Certificate.SharedKeys.v10584,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove19)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives3616
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives3648


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 15), (blockIndex 113), ByShape.mark15, ByShape.mark113, ByShape.template51, [
      (EN.Certificate.SharedKeys.v10493,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 15), (blockIndex 114), ByShape.mark15, ByShape.mark114, ByShape.template51, [
       (EN.Certificate.SharedKeys.v10619,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 15), (blockIndex 115), ByShape.mark15, ByShape.mark115, ByShape.template51, [
       (EN.Certificate.SharedKeys.v10612,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 15), (blockIndex 116), ByShape.mark15, ByShape.mark116, ByShape.template79, [
       (EN.Certificate.SharedKeys.v12533,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 15), (blockIndex 117), ByShape.mark15, ByShape.mark117, ByShape.template79, [
       (EN.Certificate.SharedKeys.v12565,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 15), (blockIndex 118), ByShape.mark15, ByShape.mark118, ByShape.template79, [
       (EN.Certificate.SharedKeys.v12577,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 15), (blockIndex 119), ByShape.mark15, ByShape.mark119, ByShape.template79, [
       (EN.Certificate.SharedKeys.v12554,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 15), (blockIndex 120), ByShape.mark15, ByShape.mark120, ByShape.template79, [
       (EN.Certificate.SharedKeys.v12571,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 15), (blockIndex 121), ByShape.mark15, ByShape.mark121, ByShape.template79, [
       (EN.Certificate.SharedKeys.v12541,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove23)]⟩,
     ⟨(blockIndex 15), (blockIndex 122), ByShape.mark15, ByShape.mark122, ByShape.template79, [
       (EN.Certificate.SharedKeys.v12585,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 15), (blockIndex 123), ByShape.mark15, ByShape.mark123, ByShape.template79, [
       (EN.Certificate.SharedKeys.v12580,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove23)]⟩,
     ⟨(blockIndex 15), (blockIndex 124), ByShape.mark15, ByShape.mark124, ByShape.template80, [
       (EN.Certificate.SharedKeys.v12860,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 15), (blockIndex 125), ByShape.mark15, ByShape.mark125, ByShape.template80, [
       (EN.Certificate.SharedKeys.v12907,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 15), (blockIndex 126), ByShape.mark15, ByShape.mark126, ByShape.template80, [
       (EN.Certificate.SharedKeys.v12946,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 15), (blockIndex 127), ByShape.mark15, ByShape.mark127, ByShape.template80, [
       (EN.Certificate.SharedKeys.v12907,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove25)]⟩,
     ⟨(blockIndex 15), (blockIndex 128), ByShape.mark15, ByShape.mark128, ByShape.template80, [
       (EN.Certificate.SharedKeys.v12971,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 15), (blockIndex 129), ByShape.mark15, ByShape.mark129, ByShape.template80, [
       (EN.Certificate.SharedKeys.v12990,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 15), (blockIndex 130), ByShape.mark15, ByShape.mark130, ByShape.template80, [
       (EN.Certificate.SharedKeys.v12997,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 15), (blockIndex 131), ByShape.mark15, ByShape.mark131, ByShape.template80, [
       (EN.Certificate.SharedKeys.v12997,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove25)]⟩,
     ⟨(blockIndex 15), (blockIndex 132), ByShape.mark15, ByShape.mark132, ByShape.template80, [
       (EN.Certificate.SharedKeys.v13003,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 15), (blockIndex 133), ByShape.mark15, ByShape.mark133, ByShape.template81, [
       (EN.Certificate.SharedKeys.v12847,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 15), (blockIndex 134), ByShape.mark15, ByShape.mark134, ByShape.template81, [
       (EN.Certificate.SharedKeys.v12939,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 15), (blockIndex 135), ByShape.mark15, ByShape.mark135, ByShape.template81, [
       (EN.Certificate.SharedKeys.v12945,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 15), (blockIndex 136), ByShape.mark15, ByShape.mark136, ByShape.template81, [
       (EN.Certificate.SharedKeys.v12892,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 15), (blockIndex 137), ByShape.mark15, ByShape.mark137, ByShape.template81, [
       (EN.Certificate.SharedKeys.v12933,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 15), (blockIndex 138), ByShape.mark15, ByShape.mark138, ByShape.template81, [
       (EN.Certificate.SharedKeys.v12892,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove27)]⟩,
     ⟨(blockIndex 15), (blockIndex 139), ByShape.mark15, ByShape.mark139, ByShape.template81, [
       (EN.Certificate.SharedKeys.v12952,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 15), (blockIndex 140), ByShape.mark15, ByShape.mark140, ByShape.template81, [
       (EN.Certificate.SharedKeys.v12958,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 15), (blockIndex 141), ByShape.mark15, ByShape.mark141, ByShape.template81, [
       (EN.Certificate.SharedKeys.v12952,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove27)]⟩,
     ⟨(blockIndex 15), (blockIndex 142), ByShape.mark15, ByShape.mark142, ByShape.template84, [
       (EN.Certificate.SharedKeys.v13647,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove29)]⟩,
     ⟨(blockIndex 15), (blockIndex 143), ByShape.mark15, ByShape.mark143, ByShape.template84, [
       (EN.Certificate.SharedKeys.v13747,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 15), (blockIndex 144), ByShape.mark15, ByShape.mark144, ByShape.template84, [
       (EN.Certificate.SharedKeys.v13780,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove29)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives3648
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives3680


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 15), (blockIndex 145), ByShape.mark15, ByShape.mark145, ByShape.template84, [
      (EN.Certificate.SharedKeys.v13700,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 15), (blockIndex 146), ByShape.mark15, ByShape.mark146, ByShape.template84, [
       (EN.Certificate.SharedKeys.v13734,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove29)]⟩,
     ⟨(blockIndex 15), (blockIndex 147), ByShape.mark15, ByShape.mark147, ByShape.template84, [
       (EN.Certificate.SharedKeys.v13774,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove29)]⟩,
     ⟨(blockIndex 15), (blockIndex 148), ByShape.mark15, ByShape.mark148, ByShape.template84, [
       (EN.Certificate.SharedKeys.v13680,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove29)]⟩,
     ⟨(blockIndex 15), (blockIndex 149), ByShape.mark15, ByShape.mark149, ByShape.template84, [
       (EN.Certificate.SharedKeys.v13800,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove29)]⟩,
     ⟨(blockIndex 15), (blockIndex 150), ByShape.mark15, ByShape.mark150, ByShape.template84, [
       (EN.Certificate.SharedKeys.v13793,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove29)]⟩,
     ⟨(blockIndex 15), (blockIndex 151), ByShape.mark15, ByShape.mark151, ByShape.template84, [
       (EN.Certificate.SharedKeys.v13786,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove29)]⟩,
     ⟨(blockIndex 15), (blockIndex 152), ByShape.mark15, ByShape.mark152, ByShape.template85, [
       (EN.Certificate.SharedKeys.v02597,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 15), (blockIndex 153), ByShape.mark15, ByShape.mark153, ByShape.template86, [
       (EN.Certificate.SharedKeys.v08249,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove31)]⟩,
     ⟨(blockIndex 15), (blockIndex 154), ByShape.mark15, ByShape.mark154, ByShape.template85, [
       (EN.Certificate.SharedKeys.v02691,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 15), (blockIndex 155), ByShape.mark15, ByShape.mark155, ByShape.template86, [
       (EN.Certificate.SharedKeys.v08263,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove31)]⟩,
     ⟨(blockIndex 15), (blockIndex 156), ByShape.mark15, ByShape.mark156, ByShape.template85, [
       (EN.Certificate.SharedKeys.v02746,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 15), (blockIndex 157), ByShape.mark15, ByShape.mark157, ByShape.template86, [
       (EN.Certificate.SharedKeys.v08237,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove31)]⟩,
     ⟨(blockIndex 15), (blockIndex 158), ByShape.mark15, ByShape.mark158, ByShape.template85, [
       (EN.Certificate.SharedKeys.v02652,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 15), (blockIndex 159), ByShape.mark15, ByShape.mark159, ByShape.template86, [
       (EN.Certificate.SharedKeys.v08256,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove31)]⟩,
     ⟨(blockIndex 15), (blockIndex 160), ByShape.mark15, ByShape.mark160, ByShape.template85, [
       (EN.Certificate.SharedKeys.v02728,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 15), (blockIndex 161), ByShape.mark15, ByShape.mark161, ByShape.template86, [
       (EN.Certificate.SharedKeys.v08230,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove31)]⟩,
     ⟨(blockIndex 15), (blockIndex 162), ByShape.mark15, ByShape.mark162, ByShape.template85, [
       (EN.Certificate.SharedKeys.v02762,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 15), (blockIndex 163), ByShape.mark15, ByShape.mark163, ByShape.template86, [
       (EN.Certificate.SharedKeys.v08270,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove31)]⟩,
     ⟨(blockIndex 15), (blockIndex 164), ByShape.mark15, ByShape.mark164, ByShape.template86, [
       (EN.Certificate.SharedKeys.v08242,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove31)]⟩,
     ⟨(blockIndex 15), (blockIndex 165), ByShape.mark15, ByShape.mark165, ByShape.template87, [
       (EN.Certificate.SharedKeys.v09882,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 15), (blockIndex 166), ByShape.mark15, ByShape.mark166, ByShape.template87, [
       (EN.Certificate.SharedKeys.v09924,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 15), (blockIndex 167), ByShape.mark15, ByShape.mark167, ByShape.template87, [
       (EN.Certificate.SharedKeys.v09833,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 15), (blockIndex 168), ByShape.mark15, ByShape.mark168, ByShape.template87, [
       (EN.Certificate.SharedKeys.v09959,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 15), (blockIndex 169), ByShape.mark15, ByShape.mark169, ByShape.template87, [
       (EN.Certificate.SharedKeys.v10001,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 15), (blockIndex 170), ByShape.mark15, ByShape.mark170, ByShape.template87, [
       (EN.Certificate.SharedKeys.v09987,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 15), (blockIndex 171), ByShape.mark15, ByShape.mark171, ByShape.template87, [
       (EN.Certificate.SharedKeys.v10008,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 15), (blockIndex 172), ByShape.mark15, ByShape.mark172, ByShape.template87, [
       (EN.Certificate.SharedKeys.v09994,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 15), (blockIndex 173), ByShape.mark15, ByShape.mark173, ByShape.template88, [
       (EN.Certificate.SharedKeys.v09809,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove33)]⟩,
     ⟨(blockIndex 15), (blockIndex 174), ByShape.mark15, ByShape.mark174, ByShape.template88, [
       (EN.Certificate.SharedKeys.v09844,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove33)]⟩,
     ⟨(blockIndex 15), (blockIndex 175), ByShape.mark15, ByShape.mark175, ByShape.template88, [
       (EN.Certificate.SharedKeys.v09830,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove33)]⟩,
     ⟨(blockIndex 15), (blockIndex 176), ByShape.mark15, ByShape.mark176, ByShape.template88, [
       (EN.Certificate.SharedKeys.v09816,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove33)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives3680
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives3712


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 15), (blockIndex 177), ByShape.mark15, ByShape.mark177, ByShape.template88, [
      (EN.Certificate.SharedKeys.v09802,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove33)]⟩,
     ⟨(blockIndex 15), (blockIndex 178), ByShape.mark15, ByShape.mark178, ByShape.template88, [
       (EN.Certificate.SharedKeys.v09823,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove33)]⟩,
     ⟨(blockIndex 15), (blockIndex 179), ByShape.mark15, ByShape.mark179, ByShape.template88, [
       (EN.Certificate.SharedKeys.v09851,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove33)]⟩,
     ⟨(blockIndex 15), (blockIndex 180), ByShape.mark15, ByShape.mark180, ByShape.template88, [
       (EN.Certificate.SharedKeys.v09837,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove33)]⟩,
     ⟨(blockIndex 15), (blockIndex 181), ByShape.mark15, ByShape.mark181, ByShape.template89, [
       (EN.Certificate.SharedKeys.v13038,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 15), (blockIndex 182), ByShape.mark15, ByShape.mark182, ByShape.template89, [
       (EN.Certificate.SharedKeys.v13079,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 15), (blockIndex 183), ByShape.mark15, ByShape.mark183, ByShape.template89, [
       (EN.Certificate.SharedKeys.v13093,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 15), (blockIndex 184), ByShape.mark15, ByShape.mark184, ByShape.template89, [
       (EN.Certificate.SharedKeys.v13097,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 15), (blockIndex 185), ByShape.mark15, ByShape.mark185, ByShape.template89, [
       (EN.Certificate.SharedKeys.v13072,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 15), (blockIndex 186), ByShape.mark15, ByShape.mark186, ByShape.template89, [
       (EN.Certificate.SharedKeys.v13059,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 15), (blockIndex 187), ByShape.mark15, ByShape.mark187, ByShape.template89, [
       (EN.Certificate.SharedKeys.v13065,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 15), (blockIndex 188), ByShape.mark15, ByShape.mark188, ByShape.template89, [
       (EN.Certificate.SharedKeys.v13086,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 15), (blockIndex 189), ByShape.mark15, ByShape.mark189, ByShape.template89, [
       (EN.Certificate.SharedKeys.v13102,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 15), (blockIndex 190), ByShape.mark15, ByShape.mark190, ByShape.template90, [
       (EN.Certificate.SharedKeys.v10390,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 15), (blockIndex 191), ByShape.mark15, ByShape.mark191, ByShape.template90, [
       (EN.Certificate.SharedKeys.v10396,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 15), (blockIndex 192), ByShape.mark15, ByShape.mark192, ByShape.template90, [
       (EN.Certificate.SharedKeys.v10363,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 15), (blockIndex 193), ByShape.mark15, ByShape.mark193, ByShape.template90, [
       (EN.Certificate.SharedKeys.v10297,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 15), (blockIndex 194), ByShape.mark15, ByShape.mark194, ByShape.template90, [
       (EN.Certificate.SharedKeys.v10377,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 15), (blockIndex 195), ByShape.mark15, ByShape.mark195, ByShape.template90, [
       (EN.Certificate.SharedKeys.v10330,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 15), (blockIndex 196), ByShape.mark15, ByShape.mark196, ByShape.template90, [
       (EN.Certificate.SharedKeys.v10345,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove38)]⟩,
     ⟨(blockIndex 15), (blockIndex 197), ByShape.mark15, ByShape.mark197, ByShape.template90, [
       (EN.Certificate.SharedKeys.v10384,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 15), (blockIndex 198), ByShape.mark15, ByShape.mark198, ByShape.template91, [
       (EN.Certificate.SharedKeys.v11162,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 15), (blockIndex 199), ByShape.mark15, ByShape.mark199, ByShape.template91, [
       (EN.Certificate.SharedKeys.v11195,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 15), (blockIndex 200), ByShape.mark15, ByShape.mark200, ByShape.template91, [
       (EN.Certificate.SharedKeys.v11114,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 15), (blockIndex 201), ByShape.mark15, ByShape.mark201, ByShape.template91, [
       (EN.Certificate.SharedKeys.v11169,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove41)]⟩,
     ⟨(blockIndex 15), (blockIndex 202), ByShape.mark15, ByShape.mark202, ByShape.template91, [
       (EN.Certificate.SharedKeys.v11222,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 15), (blockIndex 203), ByShape.mark15, ByShape.mark203, ByShape.template91, [
       (EN.Certificate.SharedKeys.v11249,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 15), (blockIndex 204), ByShape.mark15, ByShape.mark204, ByShape.template91, [
       (EN.Certificate.SharedKeys.v11242,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 15), (blockIndex 205), ByShape.mark15, ByShape.mark205, ByShape.template91, [
       (EN.Certificate.SharedKeys.v11229,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove41)]⟩,
     ⟨(blockIndex 15), (blockIndex 206), ByShape.mark15, ByShape.mark206, ByShape.template91, [
       (EN.Certificate.SharedKeys.v11255,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 15), (blockIndex 207), ByShape.mark15, ByShape.mark207, ByShape.template106, [
       (EN.Certificate.SharedKeys.v13511,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 15), (blockIndex 208), ByShape.mark15, ByShape.mark208, ByShape.template106, [
       (EN.Certificate.SharedKeys.v13591,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove42)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives3712
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives3744


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 15), (blockIndex 209), ByShape.mark15, ByShape.mark209, ByShape.template106, [
      (EN.Certificate.SharedKeys.v13558,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 15), (blockIndex 210), ByShape.mark15, ByShape.mark210, ByShape.template106, [
       (EN.Certificate.SharedKeys.v13503,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove43)]⟩,
     ⟨(blockIndex 15), (blockIndex 211), ByShape.mark15, ByShape.mark211, ByShape.template106, [
       (EN.Certificate.SharedKeys.v13604,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove43)]⟩,
     ⟨(blockIndex 15), (blockIndex 212), ByShape.mark15, ByShape.mark212, ByShape.template106, [
       (EN.Certificate.SharedKeys.v13610,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove43)]⟩,
     ⟨(blockIndex 15), (blockIndex 213), ByShape.mark15, ByShape.mark213, ByShape.template106, [
       (EN.Certificate.SharedKeys.v13583,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove43)]⟩,
     ⟨(blockIndex 15), (blockIndex 214), ByShape.mark15, ByShape.mark214, ByShape.template106, [
       (EN.Certificate.SharedKeys.v13550,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove43)]⟩,
     ⟨(blockIndex 15), (blockIndex 215), ByShape.mark15, ByShape.mark215, ByShape.template106, [
       (EN.Certificate.SharedKeys.v13616,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove43)]⟩,
     ⟨(blockIndex 15), (blockIndex 216), ByShape.mark15, ByShape.mark216, ByShape.template107, [
       (EN.Certificate.SharedKeys.v13887,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 15), (blockIndex 217), ByShape.mark15, ByShape.mark217, ByShape.template107, [
       (EN.Certificate.SharedKeys.v13964,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 15), (blockIndex 218), ByShape.mark15, ByShape.mark218, ByShape.template107, [
       (EN.Certificate.SharedKeys.v13932,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 15), (blockIndex 219), ByShape.mark15, ByShape.mark219, ByShape.template107, [
       (EN.Certificate.SharedKeys.v13894,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove45)]⟩,
     ⟨(blockIndex 15), (blockIndex 220), ByShape.mark15, ByShape.mark220, ByShape.template107, [
       (EN.Certificate.SharedKeys.v13998,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 15), (blockIndex 221), ByShape.mark15, ByShape.mark221, ByShape.template107, [
       (EN.Certificate.SharedKeys.v14044,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 15), (blockIndex 222), ByShape.mark15, ByShape.mark222, ByShape.template107, [
       (EN.Certificate.SharedKeys.v14037,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 15), (blockIndex 223), ByShape.mark15, ByShape.mark223, ByShape.template107, [
       (EN.Certificate.SharedKeys.v14024,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 15), (blockIndex 224), ByShape.mark15, ByShape.mark224, ByShape.template107, [
       (EN.Certificate.SharedKeys.v14005,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove45)]⟩,
     ⟨(blockIndex 15), (blockIndex 225), ByShape.mark15, ByShape.mark225, ByShape.template107, [
       (EN.Certificate.SharedKeys.v14050,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 15), (blockIndex 226), ByShape.mark15, ByShape.mark226, ByShape.template108, [
       (EN.Certificate.SharedKeys.v10362,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 15), (blockIndex 227), ByShape.mark15, ByShape.mark227, ByShape.template108, [
       (EN.Certificate.SharedKeys.v10290,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 15), (blockIndex 228), ByShape.mark15, ByShape.mark228, ByShape.template108, [
       (EN.Certificate.SharedKeys.v10362,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 15), (blockIndex 229), ByShape.mark15, ByShape.mark229, ByShape.template108, [
       (EN.Certificate.SharedKeys.v10369,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 15), (blockIndex 230), ByShape.mark15, ByShape.mark230, ByShape.template108, [
       (EN.Certificate.SharedKeys.v10356,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 15), (blockIndex 231), ByShape.mark15, ByShape.mark231, ByShape.template108, [
       (EN.Certificate.SharedKeys.v10322,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 15), (blockIndex 232), ByShape.mark15, ByShape.mark232, ByShape.template108, [
       (EN.Certificate.SharedKeys.v10322,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 15), (blockIndex 233), ByShape.mark15, ByShape.mark233, ByShape.template108, [
       (EN.Certificate.SharedKeys.v10369,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 15), (blockIndex 234), ByShape.mark15, ByShape.mark234, ByShape.template109, [
       (EN.Certificate.SharedKeys.v13469,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove48)]⟩,
     ⟨(blockIndex 15), (blockIndex 235), ByShape.mark15, ByShape.mark235, ByShape.template109, [
       (EN.Certificate.SharedKeys.v13488,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove49)]⟩,
     ⟨(blockIndex 15), (blockIndex 236), ByShape.mark15, ByShape.mark236, ByShape.template109, [
       (EN.Certificate.SharedKeys.v13556,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove48)]⟩,
     ⟨(blockIndex 15), (blockIndex 237), ByShape.mark15, ByShape.mark237, ByShape.template109, [
       (EN.Certificate.SharedKeys.v13549,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove48)]⟩,
     ⟨(blockIndex 15), (blockIndex 238), ByShape.mark15, ByShape.mark238, ByShape.template109, [
       (EN.Certificate.SharedKeys.v13530,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove48)]⟩,
     ⟨(blockIndex 15), (blockIndex 239), ByShape.mark15, ByShape.mark239, ByShape.template109, [
       (EN.Certificate.SharedKeys.v13523,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove48)]⟩,
     ⟨(blockIndex 15), (blockIndex 240), ByShape.mark15, ByShape.mark240, ByShape.template109, [
       (EN.Certificate.SharedKeys.v13542,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove48)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives3744
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives3776


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 15), (blockIndex 241), ByShape.mark15, ByShape.mark241, ByShape.template109, [
      (EN.Certificate.SharedKeys.v13536,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove48)]⟩,
     ⟨(blockIndex 15), (blockIndex 242), ByShape.mark15, ByShape.mark242, ByShape.template109, [
       (EN.Certificate.SharedKeys.v13563,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove48)]⟩,
     ⟨(blockIndex 15), (blockIndex 243), ByShape.mark15, ByShape.mark243, ByShape.template124, [
       (EN.Certificate.SharedKeys.v11085,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove50)]⟩,
     ⟨(blockIndex 15), (blockIndex 244), ByShape.mark15, ByShape.mark244, ByShape.template124, [
       (EN.Certificate.SharedKeys.v11098,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove50)]⟩,
     ⟨(blockIndex 15), (blockIndex 245), ByShape.mark15, ByShape.mark245, ByShape.template124, [
       (EN.Certificate.SharedKeys.v11111,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove50)]⟩,
     ⟨(blockIndex 15), (blockIndex 246), ByShape.mark15, ByShape.mark246, ByShape.template124, [
       (EN.Certificate.SharedKeys.v11091,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove51)]⟩,
     ⟨(blockIndex 15), (blockIndex 247), ByShape.mark15, ByShape.mark247, ByShape.template124, [
       (EN.Certificate.SharedKeys.v11078,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove51)]⟩,
     ⟨(blockIndex 15), (blockIndex 248), ByShape.mark15, ByShape.mark248, ByShape.template124, [
       (EN.Certificate.SharedKeys.v11084,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove51)]⟩,
     ⟨(blockIndex 15), (blockIndex 249), ByShape.mark15, ByShape.mark249, ByShape.template124, [
       (EN.Certificate.SharedKeys.v11104,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove51)]⟩,
     ⟨(blockIndex 15), (blockIndex 250), ByShape.mark15, ByShape.mark250, ByShape.template124, [
       (EN.Certificate.SharedKeys.v11097,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove51)]⟩,
     ⟨(blockIndex 15), (blockIndex 251), ByShape.mark15, ByShape.mark251, ByShape.template124, [
       (EN.Certificate.SharedKeys.v11110,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove51)]⟩,
     ⟨(blockIndex 15), (blockIndex 252), ByShape.mark15, ByShape.mark252, ByShape.template125, [
       (EN.Certificate.SharedKeys.v13843,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove52)]⟩,
     ⟨(blockIndex 15), (blockIndex 253), ByShape.mark15, ByShape.mark253, ByShape.template125, [
       (EN.Certificate.SharedKeys.v13911,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove52)]⟩,
     ⟨(blockIndex 15), (blockIndex 254), ByShape.mark15, ByShape.mark254, ByShape.template125, [
       (EN.Certificate.SharedKeys.v13930,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove52)]⟩,
     ⟨(blockIndex 15), (blockIndex 255), ByShape.mark15, ByShape.mark255, ByShape.template125, [
       (EN.Certificate.SharedKeys.v13923,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove53)]⟩,
     ⟨(blockIndex 15), (blockIndex 256), ByShape.mark15, ByShape.mark256, ByShape.template125, [
       (EN.Certificate.SharedKeys.v13904,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove53)]⟩,
     ⟨(blockIndex 15), (blockIndex 257), ByShape.mark15, ByShape.mark257, ByShape.template125, [
       (EN.Certificate.SharedKeys.v13898,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove53)]⟩,
     ⟨(blockIndex 15), (blockIndex 258), ByShape.mark15, ByShape.mark258, ByShape.template125, [
       (EN.Certificate.SharedKeys.v13842,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove53)]⟩,
     ⟨(blockIndex 15), (blockIndex 259), ByShape.mark15, ByShape.mark259, ByShape.template125, [
       (EN.Certificate.SharedKeys.v13917,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove53)]⟩,
     ⟨(blockIndex 15), (blockIndex 260), ByShape.mark15, ByShape.mark260, ByShape.template125, [
       (EN.Certificate.SharedKeys.v13910,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove53)]⟩,
     ⟨(blockIndex 15), (blockIndex 261), ByShape.mark15, ByShape.mark261, ByShape.template125, [
       (EN.Certificate.SharedKeys.v13929,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove53)]⟩,
     ⟨(blockIndex 15), (blockIndex 262), ByShape.mark15, ByShape.mark262, ByShape.template126, [
       (EN.Certificate.SharedKeys.v14656,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove62)]⟩,
     ⟨(blockIndex 15), (blockIndex 263), ByShape.mark15, ByShape.mark263, ByShape.template126, [
       (EN.Certificate.SharedKeys.v14672,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove63)]⟩,
     ⟨(blockIndex 15), (blockIndex 264), ByShape.mark15, ByShape.mark264, ByShape.template126, [
       (EN.Certificate.SharedKeys.v14656,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove63)]⟩,
     ⟨(blockIndex 15), (blockIndex 265), ByShape.mark15, ByShape.mark265, ByShape.template126, [
       (EN.Certificate.SharedKeys.v14661,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove62)]⟩,
     ⟨(blockIndex 15), (blockIndex 266), ByShape.mark15, ByShape.mark266, ByShape.template126, [
       (EN.Certificate.SharedKeys.v14651,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove63)]⟩,
     ⟨(blockIndex 15), (blockIndex 267), ByShape.mark15, ByShape.mark267, ByShape.template126, [
       (EN.Certificate.SharedKeys.v14667,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 15), (blockIndex 268), ByShape.mark15, ByShape.mark268, ByShape.template126, [
       (EN.Certificate.SharedKeys.v14677,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove63)]⟩,
     ⟨(blockIndex 15), (blockIndex 269), ByShape.mark15, ByShape.mark269, ByShape.template126, [
       (EN.Certificate.SharedKeys.v14667,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove64)]⟩,
     ⟨(blockIndex 15), (blockIndex 270), ByShape.mark15, ByShape.mark270, ByShape.template126, [
       (EN.Certificate.SharedKeys.v14661,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove63)]⟩,
     ⟨(blockIndex 15), (blockIndex 271), ByShape.mark15, ByShape.mark271, ByShape.template127, [
       (EN.Certificate.SharedKeys.v14779,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 15), (blockIndex 272), ByShape.mark15, ByShape.mark272, ByShape.template127, [
       (EN.Certificate.SharedKeys.v14857,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove66)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives3776
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives3808


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 15), (blockIndex 273), ByShape.mark15, ByShape.mark273, ByShape.template127, [
      (EN.Certificate.SharedKeys.v14825,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 15), (blockIndex 274), ByShape.mark15, ByShape.mark274, ByShape.template127, [
       (EN.Certificate.SharedKeys.v14718,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove67)]⟩,
     ⟨(blockIndex 15), (blockIndex 275), ByShape.mark15, ByShape.mark275, ByShape.template127, [
       (EN.Certificate.SharedKeys.v14867,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove67)]⟩,
     ⟨(blockIndex 15), (blockIndex 276), ByShape.mark15, ByShape.mark276, ByShape.template127, [
       (EN.Certificate.SharedKeys.v14874,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove67)]⟩,
     ⟨(blockIndex 15), (blockIndex 277), ByShape.mark15, ByShape.mark277, ByShape.template127, [
       (EN.Certificate.SharedKeys.v14879,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove67)]⟩,
     ⟨(blockIndex 15), (blockIndex 278), ByShape.mark15, ByShape.mark278, ByShape.template127, [
       (EN.Certificate.SharedKeys.v14771,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove67)]⟩,
     ⟨(blockIndex 15), (blockIndex 279), ByShape.mark15, ByShape.mark279, ByShape.template127, [
       (EN.Certificate.SharedKeys.v14817,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove67)]⟩,
     ⟨(blockIndex 15), (blockIndex 280), ByShape.mark15, ByShape.mark280, ByShape.template127, [
       (EN.Certificate.SharedKeys.v14849,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove67)]⟩,
     ⟨(blockIndex 15), (blockIndex 281), ByShape.mark15, ByShape.mark281, ByShape.template128, [
       (EN.Certificate.SharedKeys.v14730,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove69)]⟩,
     ⟨(blockIndex 15), (blockIndex 282), ByShape.mark15, ByShape.mark282, ByShape.template128, [
       (EN.Certificate.SharedKeys.v14808,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove69)]⟩,
     ⟨(blockIndex 15), (blockIndex 283), ByShape.mark15, ByShape.mark283, ByShape.template128, [
       (EN.Certificate.SharedKeys.v14822,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove69)]⟩,
     ⟨(blockIndex 15), (blockIndex 284), ByShape.mark15, ByShape.mark284, ByShape.template128, [
       (EN.Certificate.SharedKeys.v14790,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove69)]⟩,
     ⟨(blockIndex 15), (blockIndex 285), ByShape.mark15, ByShape.mark285, ByShape.template128, [
       (EN.Certificate.SharedKeys.v14783,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove69)]⟩,
     ⟨(blockIndex 15), (blockIndex 286), ByShape.mark15, ByShape.mark286, ByShape.template128, [
       (EN.Certificate.SharedKeys.v14698,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove69)]⟩,
     ⟨(blockIndex 15), (blockIndex 287), ByShape.mark15, ByShape.mark287, ByShape.template128, [
       (EN.Certificate.SharedKeys.v14815,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove69)]⟩,
     ⟨(blockIndex 15), (blockIndex 288), ByShape.mark15, ByShape.mark288, ByShape.template128, [
       (EN.Certificate.SharedKeys.v14803,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove69)]⟩,
     ⟨(blockIndex 15), (blockIndex 289), ByShape.mark15, ByShape.mark289, ByShape.template128, [
       (EN.Certificate.SharedKeys.v14756,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove68)]⟩,
     ⟨(blockIndex 15), (blockIndex 290), ByShape.mark15, ByShape.mark290, ByShape.template128, [
       (EN.Certificate.SharedKeys.v14797,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove69)]⟩,
     ⟨(blockIndex 15), (blockIndex 291), ByShape.mark15, ByShape.mark291, ByShape.template129, [
       (EN.Certificate.SharedKeys.v15061,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 15), (blockIndex 292), ByShape.mark15, ByShape.mark292, ByShape.template129, [
       (EN.Certificate.SharedKeys.v15093,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 15), (blockIndex 293), ByShape.mark15, ByShape.mark293, ByShape.template129, [
       (EN.Certificate.SharedKeys.v15112,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 15), (blockIndex 294), ByShape.mark15, ByShape.mark294, ByShape.template129, [
       (EN.Certificate.SharedKeys.v14946,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 15), (blockIndex 295), ByShape.mark15, ByShape.mark295, ByShape.template129, [
       (EN.Certificate.SharedKeys.v15080,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 15), (blockIndex 296), ByShape.mark15, ByShape.mark296, ByShape.template129, [
       (EN.Certificate.SharedKeys.v15106,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 15), (blockIndex 297), ByShape.mark15, ByShape.mark297, ByShape.template129, [
       (EN.Certificate.SharedKeys.v14931,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 15), (blockIndex 298), ByShape.mark15, ByShape.mark298, ByShape.template129, [
       (EN.Certificate.SharedKeys.v15118,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 15), (blockIndex 299), ByShape.mark15, ByShape.mark299, ByShape.template129, [
       (EN.Certificate.SharedKeys.v15007,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 15), (blockIndex 300), ByShape.mark15, ByShape.mark300, ByShape.template129, [
       (EN.Certificate.SharedKeys.v14992,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 15), (blockIndex 301), ByShape.mark15, ByShape.mark301, ByShape.template129, [
       (EN.Certificate.SharedKeys.v15037,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 16), (blockIndex 16), ByShape.mark16, ByShape.mark16, ByShape.template130, [
       (EN.Certificate.SharedKeys.v16373,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove72),
       (EN.Certificate.SharedKeys.v24593,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove681)]⟩,
     ⟨(blockIndex 16), (blockIndex 17), ByShape.mark16, ByShape.mark17, ByShape.template131, [
       (EN.Certificate.SharedKeys.v05678,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 16), (blockIndex 18), ByShape.mark16, ByShape.mark18, ByShape.template130, [
       (EN.Certificate.SharedKeys.v16374,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove72),
       (EN.Certificate.SharedKeys.v24594,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove681)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives3808
end
end

section
section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives3840


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 16), (blockIndex 19), ByShape.mark16, ByShape.mark19, ByShape.template132, [
      (EN.Certificate.SharedKeys.v05530,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 16), (blockIndex 20), ByShape.mark16, ByShape.mark20, ByShape.template133, [
       (EN.Certificate.SharedKeys.v16914,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove75),
       (EN.Certificate.SharedKeys.v24871,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove685)]⟩,
     ⟨(blockIndex 16), (blockIndex 21), ByShape.mark16, ByShape.mark21, ByShape.template132, [
       (EN.Certificate.SharedKeys.v05572,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 16), (blockIndex 22), ByShape.mark16, ByShape.mark22, ByShape.template133, [
       (EN.Certificate.SharedKeys.v16921,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove74),
       (EN.Certificate.SharedKeys.v24878,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove684)]⟩,
     ⟨(blockIndex 16), (blockIndex 23), ByShape.mark16, ByShape.mark23, ByShape.template132, [
       (EN.Certificate.SharedKeys.v05607,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 16), (blockIndex 24), ByShape.mark16, ByShape.mark24, ByShape.template133, [
       (EN.Certificate.SharedKeys.v16926,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove74),
       (EN.Certificate.SharedKeys.v24882,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove683)]⟩,
     ⟨(blockIndex 16), (blockIndex 25), ByShape.mark16, ByShape.mark25, ByShape.template132, [
       (EN.Certificate.SharedKeys.v05656,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 16), (blockIndex 26), ByShape.mark16, ByShape.mark26, ByShape.template133, [
       (EN.Certificate.SharedKeys.v16918,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove75),
       (EN.Certificate.SharedKeys.v24875,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove685)]⟩,
     ⟨(blockIndex 16), (blockIndex 27), ByShape.mark16, ByShape.mark27, ByShape.template132, [
       (EN.Certificate.SharedKeys.v05670,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 16), (blockIndex 28), ByShape.mark16, ByShape.mark28, ByShape.template133, [
       (EN.Certificate.SharedKeys.v16924,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove75),
       (EN.Certificate.SharedKeys.v24881,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove685)]⟩,
     ⟨(blockIndex 16), (blockIndex 29), ByShape.mark16, ByShape.mark29, ByShape.template133, [
       (EN.Certificate.SharedKeys.v16925,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove75),
       (EN.Certificate.SharedKeys.v24875,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove686)]⟩,
     ⟨(blockIndex 16), (blockIndex 30), ByShape.mark16, ByShape.mark30, ByShape.template132, [
       (EN.Certificate.SharedKeys.v05677,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 16), (blockIndex 31), ByShape.mark16, ByShape.mark31, ByShape.template133, [
       (EN.Certificate.SharedKeys.v16928,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove75),
       (EN.Certificate.SharedKeys.v24883,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove686)]⟩,
     ⟨(blockIndex 16), (blockIndex 32), ByShape.mark16, ByShape.mark32, ByShape.template134, [
       (EN.Certificate.SharedKeys.v17140,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove76),
       (EN.Certificate.SharedKeys.v24938,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove687)]⟩,
     ⟨(blockIndex 16), (blockIndex 33), ByShape.mark16, ByShape.mark33, ByShape.template134, [
       (EN.Certificate.SharedKeys.v17146,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove76),
       (EN.Certificate.SharedKeys.v24955,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove687)]⟩,
     ⟨(blockIndex 16), (blockIndex 34), ByShape.mark16, ByShape.mark34, ByShape.template134, [
       (EN.Certificate.SharedKeys.v17152,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove76),
       (EN.Certificate.SharedKeys.v24968,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove687)]⟩,
     ⟨(blockIndex 16), (blockIndex 35), ByShape.mark16, ByShape.mark35, ByShape.template134, [
       (EN.Certificate.SharedKeys.v17153,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove77),
       (EN.Certificate.SharedKeys.v24947,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove687)]⟩,
     ⟨(blockIndex 16), (blockIndex 36), ByShape.mark16, ByShape.mark36, ByShape.template134, [
       (EN.Certificate.SharedKeys.v17160,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove76),
       (EN.Certificate.SharedKeys.v24977,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove687)]⟩,
     ⟨(blockIndex 16), (blockIndex 37), ByShape.mark16, ByShape.mark37, ByShape.template134, [
       (EN.Certificate.SharedKeys.v17162,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove76),
       (EN.Certificate.SharedKeys.v24980,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove687)]⟩,
     ⟨(blockIndex 16), (blockIndex 38), ByShape.mark16, ByShape.mark38, ByShape.template134, [
       (EN.Certificate.SharedKeys.v17163,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove76),
       (EN.Certificate.SharedKeys.v24973,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove687)]⟩,
     ⟨(blockIndex 16), (blockIndex 39), ByShape.mark16, ByShape.mark39, ByShape.template134, [
       (EN.Certificate.SharedKeys.v17164,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove76),
       (EN.Certificate.SharedKeys.v24982,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove687)]⟩,
     ⟨(blockIndex 16), (blockIndex 40), ByShape.mark16, ByShape.mark40, ByShape.template135, [
       (EN.Certificate.SharedKeys.v05529,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 16), (blockIndex 41), ByShape.mark16, ByShape.mark41, ByShape.template136, [
       (EN.Certificate.SharedKeys.v16940,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove88),
       (EN.Certificate.SharedKeys.v24893,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove694)]⟩,
     ⟨(blockIndex 16), (blockIndex 42), ByShape.mark16, ByShape.mark42, ByShape.template135, [
       (EN.Certificate.SharedKeys.v05571,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 16), (blockIndex 43), ByShape.mark16, ByShape.mark43, ByShape.template136, [
       (EN.Certificate.SharedKeys.v16953,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove88),
       (EN.Certificate.SharedKeys.v24914,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove694)]⟩,
     ⟨(blockIndex 16), (blockIndex 44), ByShape.mark16, ByShape.mark44, ByShape.template135, [
       (EN.Certificate.SharedKeys.v05606,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 16), (blockIndex 45), ByShape.mark16, ByShape.mark45, ByShape.template136, [
       (EN.Certificate.SharedKeys.v16947,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove88),
       (EN.Certificate.SharedKeys.v24908,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove694)]⟩,
     ⟨(blockIndex 16), (blockIndex 46), ByShape.mark16, ByShape.mark46, ByShape.template135, [
       (EN.Certificate.SharedKeys.v05655,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 16), (blockIndex 47), ByShape.mark16, ByShape.mark47, ByShape.template136, [
       (EN.Certificate.SharedKeys.v16962,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove88),
       (EN.Certificate.SharedKeys.v24919,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove694)]⟩,
     ⟨(blockIndex 16), (blockIndex 48), ByShape.mark16, ByShape.mark48, ByShape.template135, [
       (EN.Certificate.SharedKeys.v05669,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 16), (blockIndex 49), ByShape.mark16, ByShape.mark49, ByShape.template136, [
       (EN.Certificate.SharedKeys.v16968,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove88),
       (EN.Certificate.SharedKeys.v24928,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove694)]⟩,
     ⟨(blockIndex 16), (blockIndex 50), ByShape.mark16, ByShape.mark50, ByShape.template135, [
       (EN.Certificate.SharedKeys.v05676,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives3840
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives3872


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 16), (blockIndex 51), ByShape.mark16, ByShape.mark51, ByShape.template136, [
      (EN.Certificate.SharedKeys.v16965,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove88),
      (EN.Certificate.SharedKeys.v24926,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove694)]⟩,
     ⟨(blockIndex 16), (blockIndex 52), ByShape.mark16, ByShape.mark52, ByShape.template136, [
       (EN.Certificate.SharedKeys.v16967,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove88),
       (EN.Certificate.SharedKeys.v24923,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove694)]⟩,
     ⟨(blockIndex 16), (blockIndex 53), ByShape.mark16, ByShape.mark53, ByShape.template137, [
       (EN.Certificate.SharedKeys.v17172,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove89),
       (EN.Certificate.SharedKeys.v24994,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove695)]⟩,
     ⟨(blockIndex 16), (blockIndex 54), ByShape.mark16, ByShape.mark54, ByShape.template137, [
       (EN.Certificate.SharedKeys.v17185,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove89),
       (EN.Certificate.SharedKeys.v25007,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove695)]⟩,
     ⟨(blockIndex 16), (blockIndex 55), ByShape.mark16, ByShape.mark55, ByShape.template137, [
       (EN.Certificate.SharedKeys.v17178,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove89),
       (EN.Certificate.SharedKeys.v25003,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove696)]⟩,
     ⟨(blockIndex 16), (blockIndex 56), ByShape.mark16, ByShape.mark56, ByShape.template137, [
       (EN.Certificate.SharedKeys.v17185,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove90),
       (EN.Certificate.SharedKeys.v24995,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove696)]⟩,
     ⟨(blockIndex 16), (blockIndex 57), ByShape.mark16, ByShape.mark57, ByShape.template137, [
       (EN.Certificate.SharedKeys.v17192,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove89),
       (EN.Certificate.SharedKeys.v25011,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove695)]⟩,
     ⟨(blockIndex 16), (blockIndex 58), ByShape.mark16, ByShape.mark58, ByShape.template137, [
       (EN.Certificate.SharedKeys.v17196,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove89),
       (EN.Certificate.SharedKeys.v25015,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove695)]⟩,
     ⟨(blockIndex 16), (blockIndex 59), ByShape.mark16, ByShape.mark59, ByShape.template137, [
       (EN.Certificate.SharedKeys.v17195,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove89),
       (EN.Certificate.SharedKeys.v25014,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove695)]⟩,
     ⟨(blockIndex 16), (blockIndex 60), ByShape.mark16, ByShape.mark60, ByShape.template137, [
       (EN.Certificate.SharedKeys.v17195,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove90),
       (EN.Certificate.SharedKeys.v25012,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove696)]⟩,
     ⟨(blockIndex 16), (blockIndex 61), ByShape.mark16, ByShape.mark61, ByShape.template138, [
       (EN.Certificate.SharedKeys.v18639,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove97),
       (EN.Certificate.SharedKeys.v27306,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove699)]⟩,
     ⟨(blockIndex 16), (blockIndex 62), ByShape.mark16, ByShape.mark62, ByShape.template138, [
       (EN.Certificate.SharedKeys.v18647,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove97),
       (EN.Certificate.SharedKeys.v27314,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove700)]⟩,
     ⟨(blockIndex 16), (blockIndex 63), ByShape.mark16, ByShape.mark63, ByShape.template138, [
       (EN.Certificate.SharedKeys.v18654,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove97),
       (EN.Certificate.SharedKeys.v27320,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove699)]⟩,
     ⟨(blockIndex 16), (blockIndex 64), ByShape.mark16, ByShape.mark64, ByShape.template138, [
       (EN.Certificate.SharedKeys.v18665,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove97),
       (EN.Certificate.SharedKeys.v27325,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove699)]⟩,
     ⟨(blockIndex 16), (blockIndex 65), ByShape.mark16, ByShape.mark65, ByShape.template138, [
       (EN.Certificate.SharedKeys.v18672,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove97),
       (EN.Certificate.SharedKeys.v27329,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove699)]⟩,
     ⟨(blockIndex 16), (blockIndex 66), ByShape.mark16, ByShape.mark66, ByShape.template138, [
       (EN.Certificate.SharedKeys.v18669,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove97),
       (EN.Certificate.SharedKeys.v27325,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove700)]⟩,
     ⟨(blockIndex 16), (blockIndex 67), ByShape.mark16, ByShape.mark67, ByShape.template138, [
       (EN.Certificate.SharedKeys.v18674,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove97),
       (EN.Certificate.SharedKeys.v27331,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove699)]⟩,
     ⟨(blockIndex 16), (blockIndex 68), ByShape.mark16, ByShape.mark68, ByShape.template138, [
       (EN.Certificate.SharedKeys.v18673,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove97),
       (EN.Certificate.SharedKeys.v27330,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove699)]⟩,
     ⟨(blockIndex 16), (blockIndex 69), ByShape.mark16, ByShape.mark69, ByShape.template139, [
       (EN.Certificate.SharedKeys.v18743,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove98),
       (EN.Certificate.SharedKeys.v27343,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove701)]⟩,
     ⟨(blockIndex 16), (blockIndex 70), ByShape.mark16, ByShape.mark70, ByShape.template139, [
       (EN.Certificate.SharedKeys.v18760,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove98),
       (EN.Certificate.SharedKeys.v27351,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove701)]⟩,
     ⟨(blockIndex 16), (blockIndex 71), ByShape.mark16, ByShape.mark71, ByShape.template139, [
       (EN.Certificate.SharedKeys.v18767,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove98),
       (EN.Certificate.SharedKeys.v27359,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove702)]⟩,
     ⟨(blockIndex 16), (blockIndex 72), ByShape.mark16, ByShape.mark72, ByShape.template139, [
       (EN.Certificate.SharedKeys.v18752,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove98),
       (EN.Certificate.SharedKeys.v27345,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove702)]⟩,
     ⟨(blockIndex 16), (blockIndex 73), ByShape.mark16, ByShape.mark73, ByShape.template139, [
       (EN.Certificate.SharedKeys.v18778,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove98),
       (EN.Certificate.SharedKeys.v27366,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove701)]⟩,
     ⟨(blockIndex 16), (blockIndex 74), ByShape.mark16, ByShape.mark74, ByShape.template139, [
       (EN.Certificate.SharedKeys.v18785,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove98),
       (EN.Certificate.SharedKeys.v27370,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove701)]⟩,
     ⟨(blockIndex 16), (blockIndex 75), ByShape.mark16, ByShape.mark75, ByShape.template139, [
       (EN.Certificate.SharedKeys.v18782,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove98),
       (EN.Certificate.SharedKeys.v27363,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove701)]⟩,
     ⟨(blockIndex 16), (blockIndex 76), ByShape.mark16, ByShape.mark76, ByShape.template139, [
       (EN.Certificate.SharedKeys.v18787,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove98),
       (EN.Certificate.SharedKeys.v27372,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove701)]⟩,
     ⟨(blockIndex 16), (blockIndex 77), ByShape.mark16, ByShape.mark77, ByShape.template139, [
       (EN.Certificate.SharedKeys.v18786,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove98),
       (EN.Certificate.SharedKeys.v27368,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove702)]⟩,
     ⟨(blockIndex 16), (blockIndex 78), ByShape.mark16, ByShape.mark78, ByShape.template140, [
       (EN.Certificate.SharedKeys.v05528,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 16), (blockIndex 79), ByShape.mark16, ByShape.mark79, ByShape.template141, [
       (EN.Certificate.SharedKeys.v18033,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove127),
       (EN.Certificate.SharedKeys.v27470,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove721)]⟩,
     ⟨(blockIndex 16), (blockIndex 80), ByShape.mark16, ByShape.mark80, ByShape.template140, [
       (EN.Certificate.SharedKeys.v05570,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 16), (blockIndex 81), ByShape.mark16, ByShape.mark81, ByShape.template141, [
       (EN.Certificate.SharedKeys.v18026,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove127),
       (EN.Certificate.SharedKeys.v27478,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove721)]⟩,
     ⟨(blockIndex 16), (blockIndex 82), ByShape.mark16, ByShape.mark82, ByShape.template140, [
       (EN.Certificate.SharedKeys.v05605,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives3872
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives3904


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 16), (blockIndex 83), ByShape.mark16, ByShape.mark83, ByShape.template141, [
      (EN.Certificate.SharedKeys.v18039,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove127),
      (EN.Certificate.SharedKeys.v27491,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove721)]⟩,
     ⟨(blockIndex 16), (blockIndex 84), ByShape.mark16, ByShape.mark84, ByShape.template140, [
       (EN.Certificate.SharedKeys.v05654,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 16), (blockIndex 85), ByShape.mark16, ByShape.mark85, ByShape.template141, [
       (EN.Certificate.SharedKeys.v18053,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove127),
       (EN.Certificate.SharedKeys.v27496,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove721)]⟩,
     ⟨(blockIndex 16), (blockIndex 86), ByShape.mark16, ByShape.mark86, ByShape.template140, [
       (EN.Certificate.SharedKeys.v05668,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 16), (blockIndex 87), ByShape.mark16, ByShape.mark87, ByShape.template141, [
       (EN.Certificate.SharedKeys.v18054,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove127),
       (EN.Certificate.SharedKeys.v27500,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove721)]⟩,
     ⟨(blockIndex 16), (blockIndex 88), ByShape.mark16, ByShape.mark88, ByShape.template140, [
       (EN.Certificate.SharedKeys.v05675,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 16), (blockIndex 89), ByShape.mark16, ByShape.mark89, ByShape.template141, [
       (EN.Certificate.SharedKeys.v18048,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove127),
       (EN.Certificate.SharedKeys.v27503,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove721)]⟩,
     ⟨(blockIndex 16), (blockIndex 90), ByShape.mark16, ByShape.mark90, ByShape.template141, [
       (EN.Certificate.SharedKeys.v18051,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove127),
       (EN.Certificate.SharedKeys.v27501,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove721)]⟩,
     ⟨(blockIndex 16), (blockIndex 91), ByShape.mark16, ByShape.mark91, ByShape.template142, [
       (EN.Certificate.SharedKeys.v18258,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove128),
       (EN.Certificate.SharedKeys.v27561,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove722)]⟩,
     ⟨(blockIndex 16), (blockIndex 92), ByShape.mark16, ByShape.mark92, ByShape.template142, [
       (EN.Certificate.SharedKeys.v18260,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove129),
       (EN.Certificate.SharedKeys.v27578,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove722)]⟩,
     ⟨(blockIndex 16), (blockIndex 93), ByShape.mark16, ByShape.mark93, ByShape.template142, [
       (EN.Certificate.SharedKeys.v18267,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove129),
       (EN.Certificate.SharedKeys.v27591,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove722)]⟩,
     ⟨(blockIndex 16), (blockIndex 94), ByShape.mark16, ByShape.mark94, ByShape.template142, [
       (EN.Certificate.SharedKeys.v18265,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove128),
       (EN.Certificate.SharedKeys.v27570,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove722)]⟩,
     ⟨(blockIndex 16), (blockIndex 95), ByShape.mark16, ByShape.mark95, ByShape.template142, [
       (EN.Certificate.SharedKeys.v18272,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove128),
       (EN.Certificate.SharedKeys.v27596,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove722)]⟩,
     ⟨(blockIndex 16), (blockIndex 96), ByShape.mark16, ByShape.mark96, ByShape.template142, [
       (EN.Certificate.SharedKeys.v18275,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove128),
       (EN.Certificate.SharedKeys.v27600,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove722)]⟩,
     ⟨(blockIndex 16), (blockIndex 97), ByShape.mark16, ByShape.mark97, ByShape.template142, [
       (EN.Certificate.SharedKeys.v18274,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove129),
       (EN.Certificate.SharedKeys.v27603,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove722)]⟩,
     ⟨(blockIndex 16), (blockIndex 98), ByShape.mark16, ByShape.mark98, ByShape.template142, [
       (EN.Certificate.SharedKeys.v18276,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove128),
       (EN.Certificate.SharedKeys.v27601,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove722)]⟩,
     ⟨(blockIndex 16), (blockIndex 99), ByShape.mark16, ByShape.mark99, ByShape.template143, [
       (EN.Certificate.SharedKeys.v18991,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove134),
       (EN.Certificate.SharedKeys.v27785,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove726)]⟩,
     ⟨(blockIndex 16), (blockIndex 100), ByShape.mark16, ByShape.mark100, ByShape.template143, [
       (EN.Certificate.SharedKeys.v18997,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove134),
       (EN.Certificate.SharedKeys.v27793,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove725)]⟩,
     ⟨(blockIndex 16), (blockIndex 101), ByShape.mark16, ByShape.mark101, ByShape.template143, [
       (EN.Certificate.SharedKeys.v19002,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove134),
       (EN.Certificate.SharedKeys.v27805,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove725)]⟩,
     ⟨(blockIndex 16), (blockIndex 102), ByShape.mark16, ByShape.mark102, ByShape.template143, [
       (EN.Certificate.SharedKeys.v19010,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove134),
       (EN.Certificate.SharedKeys.v27798,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove726)]⟩,
     ⟨(blockIndex 16), (blockIndex 103), ByShape.mark16, ByShape.mark103, ByShape.template143, [
       (EN.Certificate.SharedKeys.v19013,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove134),
       (EN.Certificate.SharedKeys.v27804,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove726)]⟩,
     ⟨(blockIndex 16), (blockIndex 104), ByShape.mark16, ByShape.mark104, ByShape.template143, [
       (EN.Certificate.SharedKeys.v19010,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove135),
       (EN.Certificate.SharedKeys.v27790,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove726)]⟩,
     ⟨(blockIndex 16), (blockIndex 105), ByShape.mark16, ByShape.mark105, ByShape.template143, [
       (EN.Certificate.SharedKeys.v19014,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove134),
       (EN.Certificate.SharedKeys.v27807,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove726)]⟩,
     ⟨(blockIndex 16), (blockIndex 106), ByShape.mark16, ByShape.mark106, ByShape.template143, [
       (EN.Certificate.SharedKeys.v19014,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove135),
       (EN.Certificate.SharedKeys.v27806,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove726)]⟩,
     ⟨(blockIndex 16), (blockIndex 107), ByShape.mark16, ByShape.mark107, ByShape.template160, [
       (EN.Certificate.SharedKeys.v19150,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove136),
       (EN.Certificate.SharedKeys.v27875,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove727)]⟩,
     ⟨(blockIndex 16), (blockIndex 108), ByShape.mark16, ByShape.mark108, ByShape.template160, [
       (EN.Certificate.SharedKeys.v19159,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove136),
       (EN.Certificate.SharedKeys.v27894,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove727)]⟩,
     ⟨(blockIndex 16), (blockIndex 109), ByShape.mark16, ByShape.mark109, ByShape.template160, [
       (EN.Certificate.SharedKeys.v19174,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove136),
       (EN.Certificate.SharedKeys.v27909,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove727)]⟩,
     ⟨(blockIndex 16), (blockIndex 110), ByShape.mark16, ByShape.mark110, ByShape.template160, [
       (EN.Certificate.SharedKeys.v19167,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove136),
       (EN.Certificate.SharedKeys.v27885,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove727)]⟩,
     ⟨(blockIndex 16), (blockIndex 111), ByShape.mark16, ByShape.mark111, ByShape.template160, [
       (EN.Certificate.SharedKeys.v19189,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove136),
       (EN.Certificate.SharedKeys.v27920,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove727)]⟩,
     ⟨(blockIndex 16), (blockIndex 112), ByShape.mark16, ByShape.mark112, ByShape.template160, [
       (EN.Certificate.SharedKeys.v19192,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove136),
       (EN.Certificate.SharedKeys.v27924,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove727)]⟩,
     ⟨(blockIndex 16), (blockIndex 113), ByShape.mark16, ByShape.mark113, ByShape.template160, [
       (EN.Certificate.SharedKeys.v19185,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove136),
       (EN.Certificate.SharedKeys.v27915,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove727)]⟩,
     ⟨(blockIndex 16), (blockIndex 114), ByShape.mark16, ByShape.mark114, ByShape.template160, [
       (EN.Certificate.SharedKeys.v19194,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove136),
       (EN.Certificate.SharedKeys.v27927,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove727)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives3904
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives3936


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 16), (blockIndex 115), ByShape.mark16, ByShape.mark115, ByShape.template160, [
      (EN.Certificate.SharedKeys.v19193,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove136),
      (EN.Certificate.SharedKeys.v27925,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove727)]⟩,
     ⟨(blockIndex 16), (blockIndex 116), ByShape.mark16, ByShape.mark116, ByShape.template161, [
       (EN.Certificate.SharedKeys.v22186,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove167),
       (EN.Certificate.SharedKeys.v28541,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove764)]⟩,
     ⟨(blockIndex 16), (blockIndex 117), ByShape.mark16, ByShape.mark117, ByShape.template161, [
       (EN.Certificate.SharedKeys.v22194,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove167),
       (EN.Certificate.SharedKeys.v28550,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove764)]⟩,
     ⟨(blockIndex 16), (blockIndex 118), ByShape.mark16, ByShape.mark118, ByShape.template161, [
       (EN.Certificate.SharedKeys.v22201,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove167),
       (EN.Certificate.SharedKeys.v28558,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove764)]⟩,
     ⟨(blockIndex 16), (blockIndex 119), ByShape.mark16, ByShape.mark119, ByShape.template161, [
       (EN.Certificate.SharedKeys.v22212,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove167),
       (EN.Certificate.SharedKeys.v28583,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove764)]⟩,
     ⟨(blockIndex 16), (blockIndex 120), ByShape.mark16, ByShape.mark120, ByShape.template161, [
       (EN.Certificate.SharedKeys.v22216,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove167),
       (EN.Certificate.SharedKeys.v28585,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove764)]⟩,
     ⟨(blockIndex 16), (blockIndex 121), ByShape.mark16, ByShape.mark121, ByShape.template161, [
       (EN.Certificate.SharedKeys.v22217,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove167),
       (EN.Certificate.SharedKeys.v28586,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove764)]⟩,
     ⟨(blockIndex 16), (blockIndex 122), ByShape.mark16, ByShape.mark122, ByShape.template161, [
       (EN.Certificate.SharedKeys.v22218,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove167),
       (EN.Certificate.SharedKeys.v28571,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove764)]⟩,
     ⟨(blockIndex 16), (blockIndex 123), ByShape.mark16, ByShape.mark123, ByShape.template161, [
       (EN.Certificate.SharedKeys.v22219,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove167),
       (EN.Certificate.SharedKeys.v28576,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove764)]⟩,
     ⟨(blockIndex 16), (blockIndex 124), ByShape.mark16, ByShape.mark124, ByShape.template162, [
       (EN.Certificate.SharedKeys.v22362,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove168),
       (EN.Certificate.SharedKeys.v28607,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove765)]⟩,
     ⟨(blockIndex 16), (blockIndex 125), ByShape.mark16, ByShape.mark125, ByShape.template162, [
       (EN.Certificate.SharedKeys.v22370,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove168),
       (EN.Certificate.SharedKeys.v28616,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove765)]⟩,
     ⟨(blockIndex 16), (blockIndex 126), ByShape.mark16, ByShape.mark126, ByShape.template162, [
       (EN.Certificate.SharedKeys.v22377,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove168),
       (EN.Certificate.SharedKeys.v28624,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove765)]⟩,
     ⟨(blockIndex 16), (blockIndex 127), ByShape.mark16, ByShape.mark127, ByShape.template162, [
       (EN.Certificate.SharedKeys.v22370,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove169),
       (EN.Certificate.SharedKeys.v28597,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove765)]⟩,
     ⟨(blockIndex 16), (blockIndex 128), ByShape.mark16, ByShape.mark128, ByShape.template162, [
       (EN.Certificate.SharedKeys.v22386,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove168),
       (EN.Certificate.SharedKeys.v28649,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove765)]⟩,
     ⟨(blockIndex 16), (blockIndex 129), ByShape.mark16, ByShape.mark129, ByShape.template162, [
       (EN.Certificate.SharedKeys.v22389,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove168),
       (EN.Certificate.SharedKeys.v28651,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove765)]⟩,
     ⟨(blockIndex 16), (blockIndex 130), ByShape.mark16, ByShape.mark130, ByShape.template162, [
       (EN.Certificate.SharedKeys.v22390,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove168),
       (EN.Certificate.SharedKeys.v28652,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove765)]⟩,
     ⟨(blockIndex 16), (blockIndex 131), ByShape.mark16, ByShape.mark131, ByShape.template162, [
       (EN.Certificate.SharedKeys.v22390,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove169),
       (EN.Certificate.SharedKeys.v28637,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove765)]⟩,
     ⟨(blockIndex 16), (blockIndex 132), ByShape.mark16, ByShape.mark132, ByShape.template162, [
       (EN.Certificate.SharedKeys.v22391,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove168),
       (EN.Certificate.SharedKeys.v28642,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove765)]⟩,
     ⟨(blockIndex 16), (blockIndex 133), ByShape.mark16, ByShape.mark133, ByShape.template174, [
       (EN.Certificate.SharedKeys.v22921,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove178),
       (EN.Certificate.SharedKeys.v29212,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove769)]⟩,
     ⟨(blockIndex 16), (blockIndex 134), ByShape.mark16, ByShape.mark134, ByShape.template174, [
       (EN.Certificate.SharedKeys.v22928,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove178),
       (EN.Certificate.SharedKeys.v29222,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove769)]⟩,
     ⟨(blockIndex 16), (blockIndex 135), ByShape.mark16, ByShape.mark135, ByShape.template174, [
       (EN.Certificate.SharedKeys.v22934,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove178),
       (EN.Certificate.SharedKeys.v29231,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove769)]⟩,
     ⟨(blockIndex 16), (blockIndex 136), ByShape.mark16, ByShape.mark136, ByShape.template174, [
       (EN.Certificate.SharedKeys.v22944,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove178),
       (EN.Certificate.SharedKeys.v29264,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove769)]⟩,
     ⟨(blockIndex 16), (blockIndex 137), ByShape.mark16, ByShape.mark137, ByShape.template174, [
       (EN.Certificate.SharedKeys.v22948,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove178),
       (EN.Certificate.SharedKeys.v29266,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove769)]⟩,
     ⟨(blockIndex 16), (blockIndex 138), ByShape.mark16, ByShape.mark138, ByShape.template174, [
       (EN.Certificate.SharedKeys.v22944,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove179),
       (EN.Certificate.SharedKeys.v29246,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove769)]⟩,
     ⟨(blockIndex 16), (blockIndex 139), ByShape.mark16, ByShape.mark139, ByShape.template174, [
       (EN.Certificate.SharedKeys.v22950,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove178),
       (EN.Certificate.SharedKeys.v29267,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove769)]⟩,
     ⟨(blockIndex 16), (blockIndex 140), ByShape.mark16, ByShape.mark140, ByShape.template174, [
       (EN.Certificate.SharedKeys.v22949,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove178),
       (EN.Certificate.SharedKeys.v29252,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove769)]⟩,
     ⟨(blockIndex 16), (blockIndex 141), ByShape.mark16, ByShape.mark141, ByShape.template174, [
       (EN.Certificate.SharedKeys.v22950,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove179),
       (EN.Certificate.SharedKeys.v29257,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove769)]⟩,
     ⟨(blockIndex 16), (blockIndex 142), ByShape.mark16, ByShape.mark142, ByShape.template175, [
       (EN.Certificate.SharedKeys.v23017,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove180),
       (EN.Certificate.SharedKeys.v29290,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove770)]⟩,
     ⟨(blockIndex 16), (blockIndex 143), ByShape.mark16, ByShape.mark143, ByShape.template175, [
       (EN.Certificate.SharedKeys.v23036,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove180),
       (EN.Certificate.SharedKeys.v29300,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove770)]⟩,
     ⟨(blockIndex 16), (blockIndex 144), ByShape.mark16, ByShape.mark144, ByShape.template175, [
       (EN.Certificate.SharedKeys.v23044,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove180),
       (EN.Certificate.SharedKeys.v29309,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove770)]⟩,
     ⟨(blockIndex 16), (blockIndex 145), ByShape.mark16, ByShape.mark145, ByShape.template175, [
       (EN.Certificate.SharedKeys.v23027,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove180),
       (EN.Certificate.SharedKeys.v29279,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove770)]⟩,
     ⟨(blockIndex 16), (blockIndex 146), ByShape.mark16, ByShape.mark146, ByShape.template175, [
       (EN.Certificate.SharedKeys.v23062,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove180),
       (EN.Certificate.SharedKeys.v29342,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove770)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives3936
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives3968


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 16), (blockIndex 147), ByShape.mark16, ByShape.mark147, ByShape.template175, [
      (EN.Certificate.SharedKeys.v23066,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove180),
      (EN.Certificate.SharedKeys.v29344,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove770)]⟩,
     ⟨(blockIndex 16), (blockIndex 148), ByShape.mark16, ByShape.mark148, ByShape.template175, [
       (EN.Certificate.SharedKeys.v23057,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove180),
       (EN.Certificate.SharedKeys.v29324,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove770)]⟩,
     ⟨(blockIndex 16), (blockIndex 149), ByShape.mark16, ByShape.mark149, ByShape.template175, [
       (EN.Certificate.SharedKeys.v23069,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove180),
       (EN.Certificate.SharedKeys.v29345,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove770)]⟩,
     ⟨(blockIndex 16), (blockIndex 150), ByShape.mark16, ByShape.mark150, ByShape.template175, [
       (EN.Certificate.SharedKeys.v23067,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove180),
       (EN.Certificate.SharedKeys.v29330,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove770)]⟩,
     ⟨(blockIndex 16), (blockIndex 151), ByShape.mark16, ByShape.mark151, ByShape.template175, [
       (EN.Certificate.SharedKeys.v23068,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove180),
       (EN.Certificate.SharedKeys.v29335,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove770)]⟩,
     ⟨(blockIndex 16), (blockIndex 152), ByShape.mark16, ByShape.mark152, ByShape.template176, [
       (EN.Certificate.SharedKeys.v05527,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 16), (blockIndex 153), ByShape.mark16, ByShape.mark153, ByShape.template177, [
       (EN.Certificate.SharedKeys.v18094,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove245),
       (EN.Certificate.SharedKeys.v27618,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove838)]⟩,
     ⟨(blockIndex 16), (blockIndex 154), ByShape.mark16, ByShape.mark154, ByShape.template176, [
       (EN.Certificate.SharedKeys.v05569,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 16), (blockIndex 155), ByShape.mark16, ByShape.mark155, ByShape.template177, [
       (EN.Certificate.SharedKeys.v18100,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove245),
       (EN.Certificate.SharedKeys.v27625,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove838)]⟩,
     ⟨(blockIndex 16), (blockIndex 156), ByShape.mark16, ByShape.mark156, ByShape.template176, [
       (EN.Certificate.SharedKeys.v05604,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 16), (blockIndex 157), ByShape.mark16, ByShape.mark157, ByShape.template177, [
       (EN.Certificate.SharedKeys.v18087,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove245),
       (EN.Certificate.SharedKeys.v27618,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove839)]⟩,
     ⟨(blockIndex 16), (blockIndex 158), ByShape.mark16, ByShape.mark158, ByShape.template176, [
       (EN.Certificate.SharedKeys.v05653,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 16), (blockIndex 159), ByShape.mark16, ByShape.mark159, ByShape.template177, [
       (EN.Certificate.SharedKeys.v18111,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove245),
       (EN.Certificate.SharedKeys.v27630,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove839)]⟩,
     ⟨(blockIndex 16), (blockIndex 160), ByShape.mark16, ByShape.mark160, ByShape.template176, [
       (EN.Certificate.SharedKeys.v05667,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 16), (blockIndex 161), ByShape.mark16, ByShape.mark161, ByShape.template177, [
       (EN.Certificate.SharedKeys.v18109,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove245),
       (EN.Certificate.SharedKeys.v27634,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove839)]⟩,
     ⟨(blockIndex 16), (blockIndex 162), ByShape.mark16, ByShape.mark162, ByShape.template176, [
       (EN.Certificate.SharedKeys.v05674,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 16), (blockIndex 163), ByShape.mark16, ByShape.mark163, ByShape.template177, [
       (EN.Certificate.SharedKeys.v18112,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove245),
       (EN.Certificate.SharedKeys.v27633,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove839)]⟩,
     ⟨(blockIndex 16), (blockIndex 164), ByShape.mark16, ByShape.mark164, ByShape.template177, [
       (EN.Certificate.SharedKeys.v18110,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove245),
       (EN.Certificate.SharedKeys.v27630,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove838)]⟩,
     ⟨(blockIndex 16), (blockIndex 165), ByShape.mark16, ByShape.mark165, ByShape.template178, [
       (EN.Certificate.SharedKeys.v18311,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove246),
       (EN.Certificate.SharedKeys.v27653,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove840)]⟩,
     ⟨(blockIndex 16), (blockIndex 166), ByShape.mark16, ByShape.mark166, ByShape.template178, [
       (EN.Certificate.SharedKeys.v18318,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove246),
       (EN.Certificate.SharedKeys.v27668,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove840)]⟩,
     ⟨(blockIndex 16), (blockIndex 167), ByShape.mark16, ByShape.mark167, ByShape.template178, [
       (EN.Certificate.SharedKeys.v18303,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove246),
       (EN.Certificate.SharedKeys.v27661,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove840)]⟩,
     ⟨(blockIndex 16), (blockIndex 168), ByShape.mark16, ByShape.mark168, ByShape.template178, [
       (EN.Certificate.SharedKeys.v18324,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove246),
       (EN.Certificate.SharedKeys.v27644,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove840)]⟩,
     ⟨(blockIndex 16), (blockIndex 169), ByShape.mark16, ByShape.mark169, ByShape.template178, [
       (EN.Certificate.SharedKeys.v18335,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove246),
       (EN.Certificate.SharedKeys.v27686,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove840)]⟩,
     ⟨(blockIndex 16), (blockIndex 170), ByShape.mark16, ByShape.mark170, ByShape.template178, [
       (EN.Certificate.SharedKeys.v18333,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove246),
       (EN.Certificate.SharedKeys.v27689,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove840)]⟩,
     ⟨(blockIndex 16), (blockIndex 171), ByShape.mark16, ByShape.mark171, ByShape.template178, [
       (EN.Certificate.SharedKeys.v18336,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove246),
       (EN.Certificate.SharedKeys.v27688,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove840)]⟩,
     ⟨(blockIndex 16), (blockIndex 172), ByShape.mark16, ByShape.mark172, ByShape.template178, [
       (EN.Certificate.SharedKeys.v18334,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove246),
       (EN.Certificate.SharedKeys.v27679,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove840)]⟩,
     ⟨(blockIndex 16), (blockIndex 173), ByShape.mark16, ByShape.mark173, ByShape.template179, [
       (EN.Certificate.SharedKeys.v22232,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove250),
       (EN.Certificate.SharedKeys.v28663,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove847)]⟩,
     ⟨(blockIndex 16), (blockIndex 174), ByShape.mark16, ByShape.mark174, ByShape.template179, [
       (EN.Certificate.SharedKeys.v22247,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove250),
       (EN.Certificate.SharedKeys.v28680,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove847)]⟩,
     ⟨(blockIndex 16), (blockIndex 175), ByShape.mark16, ByShape.mark175, ByShape.template179, [
       (EN.Certificate.SharedKeys.v22240,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove250),
       (EN.Certificate.SharedKeys.v28672,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove847)]⟩,
     ⟨(blockIndex 16), (blockIndex 176), ByShape.mark16, ByShape.mark176, ByShape.template179, [
       (EN.Certificate.SharedKeys.v22258,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove250),
       (EN.Certificate.SharedKeys.v28705,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove847)]⟩,
     ⟨(blockIndex 16), (blockIndex 177), ByShape.mark16, ByShape.mark177, ByShape.template179, [
       (EN.Certificate.SharedKeys.v22265,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove250),
       (EN.Certificate.SharedKeys.v28708,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove847)]⟩,
     ⟨(blockIndex 16), (blockIndex 178), ByShape.mark16, ByShape.mark178, ByShape.template179, [
       (EN.Certificate.SharedKeys.v22266,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove250),
       (EN.Certificate.SharedKeys.v28693,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove847)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives3968
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives4000


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 16), (blockIndex 179), ByShape.mark16, ByShape.mark179, ByShape.template179, [
      (EN.Certificate.SharedKeys.v22262,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove250),
      (EN.Certificate.SharedKeys.v28707,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove847)]⟩,
     ⟨(blockIndex 16), (blockIndex 180), ByShape.mark16, ByShape.mark180, ByShape.template179, [
       (EN.Certificate.SharedKeys.v22267,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove250),
       (EN.Certificate.SharedKeys.v28698,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove847)]⟩,
     ⟨(blockIndex 16), (blockIndex 181), ByShape.mark16, ByShape.mark181, ByShape.template180, [
       (EN.Certificate.SharedKeys.v22402,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove251),
       (EN.Certificate.SharedKeys.v28729,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove848)]⟩,
     ⟨(blockIndex 16), (blockIndex 182), ByShape.mark16, ByShape.mark182, ByShape.template180, [
       (EN.Certificate.SharedKeys.v22417,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove251),
       (EN.Certificate.SharedKeys.v28746,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove848)]⟩,
     ⟨(blockIndex 16), (blockIndex 183), ByShape.mark16, ByShape.mark183, ByShape.template180, [
       (EN.Certificate.SharedKeys.v22410,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove251),
       (EN.Certificate.SharedKeys.v28738,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove848)]⟩,
     ⟨(blockIndex 16), (blockIndex 184), ByShape.mark16, ByShape.mark184, ByShape.template180, [
       (EN.Certificate.SharedKeys.v22411,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove252),
       (EN.Certificate.SharedKeys.v28719,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove848)]⟩,
     ⟨(blockIndex 16), (blockIndex 185), ByShape.mark16, ByShape.mark185, ByShape.template180, [
       (EN.Certificate.SharedKeys.v22426,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove251),
       (EN.Certificate.SharedKeys.v28771,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove848)]⟩,
     ⟨(blockIndex 16), (blockIndex 186), ByShape.mark16, ByShape.mark186, ByShape.template180, [
       (EN.Certificate.SharedKeys.v22431,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove251),
       (EN.Certificate.SharedKeys.v28774,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove848)]⟩,
     ⟨(blockIndex 16), (blockIndex 187), ByShape.mark16, ByShape.mark187, ByShape.template180, [
       (EN.Certificate.SharedKeys.v22432,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove251),
       (EN.Certificate.SharedKeys.v28759,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove848)]⟩,
     ⟨(blockIndex 16), (blockIndex 188), ByShape.mark16, ByShape.mark188, ByShape.template180, [
       (EN.Certificate.SharedKeys.v22429,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove251),
       (EN.Certificate.SharedKeys.v28773,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove848)]⟩,
     ⟨(blockIndex 16), (blockIndex 189), ByShape.mark16, ByShape.mark189, ByShape.template180, [
       (EN.Certificate.SharedKeys.v22433,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove251),
       (EN.Certificate.SharedKeys.v28764,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove848)]⟩,
     ⟨(blockIndex 16), (blockIndex 190), ByShape.mark16, ByShape.mark190, ByShape.template181, [
       (EN.Certificate.SharedKeys.v19113,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove283),
       (EN.Certificate.SharedKeys.v27943,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove880)]⟩,
     ⟨(blockIndex 16), (blockIndex 191), ByShape.mark16, ByShape.mark191, ByShape.template181, [
       (EN.Certificate.SharedKeys.v19120,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove283),
       (EN.Certificate.SharedKeys.v27951,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove880)]⟩,
     ⟨(blockIndex 16), (blockIndex 192), ByShape.mark16, ByShape.mark192, ByShape.template181, [
       (EN.Certificate.SharedKeys.v19105,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove283),
       (EN.Certificate.SharedKeys.v27943,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove881)]⟩,
     ⟨(blockIndex 16), (blockIndex 193), ByShape.mark16, ByShape.mark193, ByShape.template181, [
       (EN.Certificate.SharedKeys.v19131,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove283),
       (EN.Certificate.SharedKeys.v27960,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove881)]⟩,
     ⟨(blockIndex 16), (blockIndex 194), ByShape.mark16, ByShape.mark194, ByShape.template181, [
       (EN.Certificate.SharedKeys.v19140,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove283),
       (EN.Certificate.SharedKeys.v27964,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove881)]⟩,
     ⟨(blockIndex 16), (blockIndex 195), ByShape.mark16, ByShape.mark195, ByShape.template181, [
       (EN.Certificate.SharedKeys.v19138,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove283),
       (EN.Certificate.SharedKeys.v27963,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove881)]⟩,
     ⟨(blockIndex 16), (blockIndex 196), ByShape.mark16, ByShape.mark196, ByShape.template181, [
       (EN.Certificate.SharedKeys.v19135,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove283),
       (EN.Certificate.SharedKeys.v27955,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove881)]⟩,
     ⟨(blockIndex 16), (blockIndex 197), ByShape.mark16, ByShape.mark197, ByShape.template181, [
       (EN.Certificate.SharedKeys.v19141,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove283),
       (EN.Certificate.SharedKeys.v27960,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove880)]⟩,
     ⟨(blockIndex 16), (blockIndex 198), ByShape.mark16, ByShape.mark198, ByShape.template182, [
       (EN.Certificate.SharedKeys.v19273,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove284),
       (EN.Certificate.SharedKeys.v27985,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove882)]⟩,
     ⟨(blockIndex 16), (blockIndex 199), ByShape.mark16, ByShape.mark199, ByShape.template182, [
       (EN.Certificate.SharedKeys.v19279,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove284),
       (EN.Certificate.SharedKeys.v28002,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove882)]⟩,
     ⟨(blockIndex 16), (blockIndex 200), ByShape.mark16, ByShape.mark200, ByShape.template182, [
       (EN.Certificate.SharedKeys.v19265,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove284),
       (EN.Certificate.SharedKeys.v27994,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove882)]⟩,
     ⟨(blockIndex 16), (blockIndex 201), ByShape.mark16, ByShape.mark201, ByShape.template182, [
       (EN.Certificate.SharedKeys.v19274,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove285),
       (EN.Certificate.SharedKeys.v27975,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove882)]⟩,
     ⟨(blockIndex 16), (blockIndex 202), ByShape.mark16, ByShape.mark202, ByShape.template182, [
       (EN.Certificate.SharedKeys.v19287,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove284),
       (EN.Certificate.SharedKeys.v28027,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove882)]⟩,
     ⟨(blockIndex 16), (blockIndex 203), ByShape.mark16, ByShape.mark203, ByShape.template182, [
       (EN.Certificate.SharedKeys.v19291,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove284),
       (EN.Certificate.SharedKeys.v28030,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove882)]⟩,
     ⟨(blockIndex 16), (blockIndex 204), ByShape.mark16, ByShape.mark204, ByShape.template182, [
       (EN.Certificate.SharedKeys.v19290,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove284),
       (EN.Certificate.SharedKeys.v28029,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove882)]⟩,
     ⟨(blockIndex 16), (blockIndex 205), ByShape.mark16, ByShape.mark205, ByShape.template182, [
       (EN.Certificate.SharedKeys.v19288,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove285),
       (EN.Certificate.SharedKeys.v28015,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove882)]⟩,
     ⟨(blockIndex 16), (blockIndex 206), ByShape.mark16, ByShape.mark206, ByShape.template182, [
       (EN.Certificate.SharedKeys.v19292,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove284),
       (EN.Certificate.SharedKeys.v28020,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove882)]⟩,
     ⟨(blockIndex 16), (blockIndex 207), ByShape.mark16, ByShape.mark207, ByShape.template183, [
       (EN.Certificate.SharedKeys.v22963,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove288),
       (EN.Certificate.SharedKeys.v29357,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove889)]⟩,
     ⟨(blockIndex 16), (blockIndex 208), ByShape.mark16, ByShape.mark208, ByShape.template183, [
       (EN.Certificate.SharedKeys.v22980,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove288),
       (EN.Certificate.SharedKeys.v29376,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove889)]⟩,
     ⟨(blockIndex 16), (blockIndex 209), ByShape.mark16, ByShape.mark209, ByShape.template183, [
       (EN.Certificate.SharedKeys.v22972,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove288),
       (EN.Certificate.SharedKeys.v29367,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove889)]⟩,
     ⟨(blockIndex 16), (blockIndex 210), ByShape.mark16, ByShape.mark210, ByShape.template183, [
       (EN.Certificate.SharedKeys.v22993,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove288),
       (EN.Certificate.SharedKeys.v29409,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove889)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives4000
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives4032


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 16), (blockIndex 211), ByShape.mark16, ByShape.mark211, ByShape.template183, [
      (EN.Certificate.SharedKeys.v23007,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove288),
      (EN.Certificate.SharedKeys.v29412,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove889)]⟩,
     ⟨(blockIndex 16), (blockIndex 212), ByShape.mark16, ByShape.mark212, ByShape.template183, [
       (EN.Certificate.SharedKeys.v23005,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove288),
       (EN.Certificate.SharedKeys.v29397,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove889)]⟩,
     ⟨(blockIndex 16), (blockIndex 213), ByShape.mark16, ByShape.mark213, ByShape.template183, [
       (EN.Certificate.SharedKeys.v23002,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove288),
       (EN.Certificate.SharedKeys.v29411,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove889)]⟩,
     ⟨(blockIndex 16), (blockIndex 214), ByShape.mark16, ByShape.mark214, ByShape.template183, [
       (EN.Certificate.SharedKeys.v22998,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove288),
       (EN.Certificate.SharedKeys.v29391,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove889)]⟩,
     ⟨(blockIndex 16), (blockIndex 215), ByShape.mark16, ByShape.mark215, ByShape.template183, [
       (EN.Certificate.SharedKeys.v23008,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove288),
       (EN.Certificate.SharedKeys.v29402,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove889)]⟩,
     ⟨(blockIndex 16), (blockIndex 216), ByShape.mark16, ByShape.mark216, ByShape.template184, [
       (EN.Certificate.SharedKeys.v23085,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove289),
       (EN.Certificate.SharedKeys.v29435,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove890)]⟩,
     ⟨(blockIndex 16), (blockIndex 217), ByShape.mark16, ByShape.mark217, ByShape.template184, [
       (EN.Certificate.SharedKeys.v23099,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove289),
       (EN.Certificate.SharedKeys.v29454,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove890)]⟩,
     ⟨(blockIndex 16), (blockIndex 218), ByShape.mark16, ByShape.mark218, ByShape.template184, [
       (EN.Certificate.SharedKeys.v23093,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove289),
       (EN.Certificate.SharedKeys.v29445,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove890)]⟩,
     ⟨(blockIndex 16), (blockIndex 219), ByShape.mark16, ByShape.mark219, ByShape.template184, [
       (EN.Certificate.SharedKeys.v23086,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove290),
       (EN.Certificate.SharedKeys.v29424,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove890)]⟩,
     ⟨(blockIndex 16), (blockIndex 220), ByShape.mark16, ByShape.mark220, ByShape.template184, [
       (EN.Certificate.SharedKeys.v23109,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove289),
       (EN.Certificate.SharedKeys.v29487,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove890)]⟩,
     ⟨(blockIndex 16), (blockIndex 221), ByShape.mark16, ByShape.mark221, ByShape.template184, [
       (EN.Certificate.SharedKeys.v23116,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove289),
       (EN.Certificate.SharedKeys.v29490,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove890)]⟩,
     ⟨(blockIndex 16), (blockIndex 222), ByShape.mark16, ByShape.mark222, ByShape.template184, [
       (EN.Certificate.SharedKeys.v23115,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove289),
       (EN.Certificate.SharedKeys.v29475,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove890)]⟩,
     ⟨(blockIndex 16), (blockIndex 223), ByShape.mark16, ByShape.mark223, ByShape.template184, [
       (EN.Certificate.SharedKeys.v23113,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove289),
       (EN.Certificate.SharedKeys.v29489,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove890)]⟩,
     ⟨(blockIndex 16), (blockIndex 224), ByShape.mark16, ByShape.mark224, ByShape.template184, [
       (EN.Certificate.SharedKeys.v23110,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove290),
       (EN.Certificate.SharedKeys.v29469,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove890)]⟩,
     ⟨(blockIndex 16), (blockIndex 225), ByShape.mark16, ByShape.mark225, ByShape.template184, [
       (EN.Certificate.SharedKeys.v23117,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove289),
       (EN.Certificate.SharedKeys.v29480,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove890)]⟩,
     ⟨(blockIndex 16), (blockIndex 226), ByShape.mark16, ByShape.mark226, ByShape.template185, [
       (EN.Certificate.SharedKeys.v25652,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove375),
       (EN.Certificate.SharedKeys.v29707,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove967)]⟩,
     ⟨(blockIndex 16), (blockIndex 227), ByShape.mark16, ByShape.mark227, ByShape.template185, [
       (EN.Certificate.SharedKeys.v25645,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove375),
       (EN.Certificate.SharedKeys.v29716,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove967)]⟩,
     ⟨(blockIndex 16), (blockIndex 228), ByShape.mark16, ByShape.mark228, ByShape.template185, [
       (EN.Certificate.SharedKeys.v25652,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove376),
       (EN.Certificate.SharedKeys.v29724,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove967)]⟩,
     ⟨(blockIndex 16), (blockIndex 229), ByShape.mark16, ByShape.mark229, ByShape.template185, [
       (EN.Certificate.SharedKeys.v25665,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove375),
       (EN.Certificate.SharedKeys.v29749,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove967)]⟩,
     ⟨(blockIndex 16), (blockIndex 230), ByShape.mark16, ByShape.mark230, ByShape.template185, [
       (EN.Certificate.SharedKeys.v25664,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove375),
       (EN.Certificate.SharedKeys.v29751,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove967)]⟩,
     ⟨(blockIndex 16), (blockIndex 231), ByShape.mark16, ByShape.mark231, ByShape.template185, [
       (EN.Certificate.SharedKeys.v25661,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove376),
       (EN.Certificate.SharedKeys.v29752,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove967)]⟩,
     ⟨(blockIndex 16), (blockIndex 232), ByShape.mark16, ByShape.mark232, ByShape.template185, [
       (EN.Certificate.SharedKeys.v25661,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove375),
       (EN.Certificate.SharedKeys.v29737,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove967)]⟩,
     ⟨(blockIndex 16), (blockIndex 233), ByShape.mark16, ByShape.mark233, ByShape.template185, [
       (EN.Certificate.SharedKeys.v25665,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove376),
       (EN.Certificate.SharedKeys.v29742,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove967)]⟩,
     ⟨(blockIndex 16), (blockIndex 234), ByShape.mark16, ByShape.mark234, ByShape.template186, [
       (EN.Certificate.SharedKeys.v25700,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove377),
       (EN.Certificate.SharedKeys.v29773,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove968)]⟩,
     ⟨(blockIndex 16), (blockIndex 235), ByShape.mark16, ByShape.mark235, ByShape.template186, [
       (EN.Certificate.SharedKeys.v25702,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove378),
       (EN.Certificate.SharedKeys.v29782,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove968)]⟩,
     ⟨(blockIndex 16), (blockIndex 236), ByShape.mark16, ByShape.mark236, ByShape.template186, [
       (EN.Certificate.SharedKeys.v25710,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove378),
       (EN.Certificate.SharedKeys.v29790,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove968)]⟩,
     ⟨(blockIndex 16), (blockIndex 237), ByShape.mark16, ByShape.mark237, ByShape.template186, [
       (EN.Certificate.SharedKeys.v25708,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove377),
       (EN.Certificate.SharedKeys.v29763,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove968)]⟩,
     ⟨(blockIndex 16), (blockIndex 238), ByShape.mark16, ByShape.mark238, ByShape.template186, [
       (EN.Certificate.SharedKeys.v25718,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove377),
       (EN.Certificate.SharedKeys.v29815,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove968)]⟩,
     ⟨(blockIndex 16), (blockIndex 239), ByShape.mark16, ByShape.mark239, ByShape.template186, [
       (EN.Certificate.SharedKeys.v25717,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove377),
       (EN.Certificate.SharedKeys.v29817,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove968)]⟩,
     ⟨(blockIndex 16), (blockIndex 240), ByShape.mark16, ByShape.mark240, ByShape.template186, [
       (EN.Certificate.SharedKeys.v25720,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove377),
       (EN.Certificate.SharedKeys.v29818,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove968)]⟩,
     ⟨(blockIndex 16), (blockIndex 241), ByShape.mark16, ByShape.mark241, ByShape.template186, [
       (EN.Certificate.SharedKeys.v25719,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove377),
       (EN.Certificate.SharedKeys.v29803,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove968)]⟩,
     ⟨(blockIndex 16), (blockIndex 242), ByShape.mark16, ByShape.mark242, ByShape.template186, [
       (EN.Certificate.SharedKeys.v25721,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove377),
       (EN.Certificate.SharedKeys.v29808,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove968)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives4032
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives4064


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 16), (blockIndex 243), ByShape.mark16, ByShape.mark243, ByShape.template187, [
      (EN.Certificate.SharedKeys.v26112,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove381),
      (EN.Certificate.SharedKeys.v29913,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove973)]⟩,
     ⟨(blockIndex 16), (blockIndex 244), ByShape.mark16, ByShape.mark244, ByShape.template187, [
       (EN.Certificate.SharedKeys.v26121,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove381),
       (EN.Certificate.SharedKeys.v29922,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove973)]⟩,
     ⟨(blockIndex 16), (blockIndex 245), ByShape.mark16, ByShape.mark245, ByShape.template187, [
       (EN.Certificate.SharedKeys.v26129,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove381),
       (EN.Certificate.SharedKeys.v29929,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove973)]⟩,
     ⟨(blockIndex 16), (blockIndex 246), ByShape.mark16, ByShape.mark246, ByShape.template187, [
       (EN.Certificate.SharedKeys.v26147,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove381),
       (EN.Certificate.SharedKeys.v29937,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove973)]⟩,
     ⟨(blockIndex 16), (blockIndex 247), ByShape.mark16, ByShape.mark247, ByShape.template187, [
       (EN.Certificate.SharedKeys.v26151,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove381),
       (EN.Certificate.SharedKeys.v29939,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove973)]⟩,
     ⟨(blockIndex 16), (blockIndex 248), ByShape.mark16, ByShape.mark248, ByShape.template187, [
       (EN.Certificate.SharedKeys.v26142,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove381),
       (EN.Certificate.SharedKeys.v29913,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove974)]⟩,
     ⟨(blockIndex 16), (blockIndex 249), ByShape.mark16, ByShape.mark249, ByShape.template187, [
       (EN.Certificate.SharedKeys.v26154,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove381),
       (EN.Certificate.SharedKeys.v29940,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove973)]⟩,
     ⟨(blockIndex 16), (blockIndex 250), ByShape.mark16, ByShape.mark250, ByShape.template187, [
       (EN.Certificate.SharedKeys.v26152,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove381),
       (EN.Certificate.SharedKeys.v29922,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove974)]⟩,
     ⟨(blockIndex 16), (blockIndex 251), ByShape.mark16, ByShape.mark251, ByShape.template187, [
       (EN.Certificate.SharedKeys.v26153,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove381),
       (EN.Certificate.SharedKeys.v29929,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove974)]⟩,
     ⟨(blockIndex 16), (blockIndex 252), ByShape.mark16, ByShape.mark252, ByShape.template188, [
       (EN.Certificate.SharedKeys.v26223,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove382),
       (EN.Certificate.SharedKeys.v29959,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove975)]⟩,
     ⟨(blockIndex 16), (blockIndex 253), ByShape.mark16, ByShape.mark253, ByShape.template188, [
       (EN.Certificate.SharedKeys.v26242,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove382),
       (EN.Certificate.SharedKeys.v29968,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove975)]⟩,
     ⟨(blockIndex 16), (blockIndex 254), ByShape.mark16, ByShape.mark254, ByShape.template188, [
       (EN.Certificate.SharedKeys.v26250,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove382),
       (EN.Certificate.SharedKeys.v29975,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove975)]⟩,
     ⟨(blockIndex 16), (blockIndex 255), ByShape.mark16, ByShape.mark255, ByShape.template188, [
       (EN.Certificate.SharedKeys.v26233,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove382),
       (EN.Certificate.SharedKeys.v29948,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove975)]⟩,
     ⟨(blockIndex 16), (blockIndex 256), ByShape.mark16, ByShape.mark256, ByShape.template188, [
       (EN.Certificate.SharedKeys.v26268,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove382),
       (EN.Certificate.SharedKeys.v29983,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove975)]⟩,
     ⟨(blockIndex 16), (blockIndex 257), ByShape.mark16, ByShape.mark257, ByShape.template188, [
       (EN.Certificate.SharedKeys.v26272,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove382),
       (EN.Certificate.SharedKeys.v29985,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove975)]⟩,
     ⟨(blockIndex 16), (blockIndex 258), ByShape.mark16, ByShape.mark258, ByShape.template188, [
       (EN.Certificate.SharedKeys.v26263,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove382),
       (EN.Certificate.SharedKeys.v29959,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove976)]⟩,
     ⟨(blockIndex 16), (blockIndex 259), ByShape.mark16, ByShape.mark259, ByShape.template188, [
       (EN.Certificate.SharedKeys.v26275,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove382),
       (EN.Certificate.SharedKeys.v29986,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove975)]⟩,
     ⟨(blockIndex 16), (blockIndex 260), ByShape.mark16, ByShape.mark260, ByShape.template188, [
       (EN.Certificate.SharedKeys.v26273,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove382),
       (EN.Certificate.SharedKeys.v29968,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove976)]⟩,
     ⟨(blockIndex 16), (blockIndex 261), ByShape.mark16, ByShape.mark261, ByShape.template188, [
       (EN.Certificate.SharedKeys.v26274,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove382),
       (EN.Certificate.SharedKeys.v29975,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove976)]⟩,
     ⟨(blockIndex 16), (blockIndex 262), ByShape.mark16, ByShape.mark262, ByShape.template189, [
       (EN.Certificate.SharedKeys.v26291,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove408),
       (EN.Certificate.SharedKeys.v29998,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1019)]⟩,
     ⟨(blockIndex 16), (blockIndex 263), ByShape.mark16, ByShape.mark263, ByShape.template189, [
       (EN.Certificate.SharedKeys.v26297,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove409),
       (EN.Certificate.SharedKeys.v30014,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1019)]⟩,
     ⟨(blockIndex 16), (blockIndex 264), ByShape.mark16, ByShape.mark264, ByShape.template189, [
       (EN.Certificate.SharedKeys.v26291,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove409),
       (EN.Certificate.SharedKeys.v30007,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1019)]⟩,
     ⟨(blockIndex 16), (blockIndex 265), ByShape.mark16, ByShape.mark265, ByShape.template189, [
       (EN.Certificate.SharedKeys.v26311,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove409),
       (EN.Certificate.SharedKeys.v30021,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1020)]⟩,
     ⟨(blockIndex 16), (blockIndex 266), ByShape.mark16, ByShape.mark266, ByShape.template189, [
       (EN.Certificate.SharedKeys.v26315,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove409),
       (EN.Certificate.SharedKeys.v30022,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1020)]⟩,
     ⟨(blockIndex 16), (blockIndex 267), ByShape.mark16, ByShape.mark267, ByShape.template189, [
       (EN.Certificate.SharedKeys.v26314,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove409),
       (EN.Certificate.SharedKeys.v30023,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1019)]⟩,
     ⟨(blockIndex 16), (blockIndex 268), ByShape.mark16, ByShape.mark268, ByShape.template189, [
       (EN.Certificate.SharedKeys.v26306,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove409),
       (EN.Certificate.SharedKeys.v29997,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1020)]⟩,
     ⟨(blockIndex 16), (blockIndex 269), ByShape.mark16, ByShape.mark269, ByShape.template189, [
       (EN.Certificate.SharedKeys.v26314,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove408),
       (EN.Certificate.SharedKeys.v30006,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1020)]⟩,
     ⟨(blockIndex 16), (blockIndex 270), ByShape.mark16, ByShape.mark270, ByShape.template189, [
       (EN.Certificate.SharedKeys.v26311,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove408),
       (EN.Certificate.SharedKeys.v30013,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1020)]⟩,
     ⟨(blockIndex 16), (blockIndex 271), ByShape.mark16, ByShape.mark271, ByShape.template190, [
       (EN.Certificate.SharedKeys.v26336,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove410),
       (EN.Certificate.SharedKeys.v30041,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1021)]⟩,
     ⟨(blockIndex 16), (blockIndex 272), ByShape.mark16, ByShape.mark272, ByShape.template190, [
       (EN.Certificate.SharedKeys.v26353,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove410),
       (EN.Certificate.SharedKeys.v30057,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1021)]⟩,
     ⟨(blockIndex 16), (blockIndex 273), ByShape.mark16, ByShape.mark273, ByShape.template190, [
       (EN.Certificate.SharedKeys.v26345,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove410),
       (EN.Certificate.SharedKeys.v30050,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1021)]⟩,
     ⟨(blockIndex 16), (blockIndex 274), ByShape.mark16, ByShape.mark274, ByShape.template190, [
       (EN.Certificate.SharedKeys.v26326,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove410),
       (EN.Certificate.SharedKeys.v30030,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1022)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives4064
end
end

section
section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives4096


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 16), (blockIndex 275), ByShape.mark16, ByShape.mark275, ByShape.template190, [
      (EN.Certificate.SharedKeys.v26378,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove410),
      (EN.Certificate.SharedKeys.v30064,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1022)]⟩,
     ⟨(blockIndex 16), (blockIndex 276), ByShape.mark16, ByShape.mark276, ByShape.template190, [
       (EN.Certificate.SharedKeys.v26381,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove410),
       (EN.Certificate.SharedKeys.v30065,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1022)]⟩,
     ⟨(blockIndex 16), (blockIndex 277), ByShape.mark16, ByShape.mark277, ByShape.template190, [
       (EN.Certificate.SharedKeys.v26380,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove410),
       (EN.Certificate.SharedKeys.v30066,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1021)]⟩,
     ⟨(blockIndex 16), (blockIndex 278), ByShape.mark16, ByShape.mark278, ByShape.template190, [
       (EN.Certificate.SharedKeys.v26366,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove410),
       (EN.Certificate.SharedKeys.v30040,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1022)]⟩,
     ⟨(blockIndex 16), (blockIndex 279), ByShape.mark16, ByShape.mark279, ByShape.template190, [
       (EN.Certificate.SharedKeys.v26375,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove410),
       (EN.Certificate.SharedKeys.v30049,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1022)]⟩,
     ⟨(blockIndex 16), (blockIndex 280), ByShape.mark16, ByShape.mark280, ByShape.template190, [
       (EN.Certificate.SharedKeys.v26371,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove410),
       (EN.Certificate.SharedKeys.v30056,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1022)]⟩,
     ⟨(blockIndex 16), (blockIndex 281), ByShape.mark16, ByShape.mark281, ByShape.template191, [
       (EN.Certificate.SharedKeys.v27061,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove414),
       (EN.Certificate.SharedKeys.v30122,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1029)]⟩,
     ⟨(blockIndex 16), (blockIndex 282), ByShape.mark16, ByShape.mark282, ByShape.template191, [
       (EN.Certificate.SharedKeys.v27071,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove414),
       (EN.Certificate.SharedKeys.v30128,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1029)]⟩,
     ⟨(blockIndex 16), (blockIndex 283), ByShape.mark16, ByShape.mark283, ByShape.template191, [
       (EN.Certificate.SharedKeys.v27080,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove414),
       (EN.Certificate.SharedKeys.v30133,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1029)]⟩,
     ⟨(blockIndex 16), (blockIndex 284), ByShape.mark16, ByShape.mark284, ByShape.template191, [
       (EN.Certificate.SharedKeys.v27113,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove414),
       (EN.Certificate.SharedKeys.v30140,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1029)]⟩,
     ⟨(blockIndex 16), (blockIndex 285), ByShape.mark16, ByShape.mark285, ByShape.template191, [
       (EN.Certificate.SharedKeys.v27115,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove414),
       (EN.Certificate.SharedKeys.v30142,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1029)]⟩,
     ⟨(blockIndex 16), (blockIndex 286), ByShape.mark16, ByShape.mark286, ByShape.template191, [
       (EN.Certificate.SharedKeys.v27095,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove414),
       (EN.Certificate.SharedKeys.v30077,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1029)]⟩,
     ⟨(blockIndex 16), (blockIndex 287), ByShape.mark16, ByShape.mark287, ByShape.template191, [
       (EN.Certificate.SharedKeys.v27116,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove414),
       (EN.Certificate.SharedKeys.v30143,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1029)]⟩,
     ⟨(blockIndex 16), (blockIndex 288), ByShape.mark16, ByShape.mark288, ByShape.template191, [
       (EN.Certificate.SharedKeys.v27101,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove414),
       (EN.Certificate.SharedKeys.v30088,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1029)]⟩,
     ⟨(blockIndex 16), (blockIndex 289), ByShape.mark16, ByShape.mark289, ByShape.template191, [
       (EN.Certificate.SharedKeys.v27106,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove414),
       (EN.Certificate.SharedKeys.v30098,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1029)]⟩,
     ⟨(blockIndex 16), (blockIndex 290), ByShape.mark16, ByShape.mark290, ByShape.template191, [
       (EN.Certificate.SharedKeys.v27110,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove414),
       (EN.Certificate.SharedKeys.v30107,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1029)]⟩,
     ⟨(blockIndex 16), (blockIndex 291), ByShape.mark16, ByShape.mark291, ByShape.template192, [
       (EN.Certificate.SharedKeys.v27139,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove415),
       (EN.Certificate.SharedKeys.v30213,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1030)]⟩,
     ⟨(blockIndex 16), (blockIndex 292), ByShape.mark16, ByShape.mark292, ByShape.template192, [
       (EN.Certificate.SharedKeys.v27149,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove415),
       (EN.Certificate.SharedKeys.v30219,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1030)]⟩,
     ⟨(blockIndex 16), (blockIndex 293), ByShape.mark16, ByShape.mark293, ByShape.template192, [
       (EN.Certificate.SharedKeys.v27158,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove415),
       (EN.Certificate.SharedKeys.v30224,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1030)]⟩,
     ⟨(blockIndex 16), (blockIndex 294), ByShape.mark16, ByShape.mark294, ByShape.template192, [
       (EN.Certificate.SharedKeys.v27128,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove415),
       (EN.Certificate.SharedKeys.v30156,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1030)]⟩,
     ⟨(blockIndex 16), (blockIndex 295), ByShape.mark16, ByShape.mark295, ByShape.template192, [
       (EN.Certificate.SharedKeys.v27191,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove415),
       (EN.Certificate.SharedKeys.v30231,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1030)]⟩,
     ⟨(blockIndex 16), (blockIndex 296), ByShape.mark16, ByShape.mark296, ByShape.template192, [
       (EN.Certificate.SharedKeys.v27193,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove415),
       (EN.Certificate.SharedKeys.v30233,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1030)]⟩,
     ⟨(blockIndex 16), (blockIndex 297), ByShape.mark16, ByShape.mark297, ByShape.template192, [
       (EN.Certificate.SharedKeys.v27173,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove415),
       (EN.Certificate.SharedKeys.v30168,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1030)]⟩,
     ⟨(blockIndex 16), (blockIndex 298), ByShape.mark16, ByShape.mark298, ByShape.template192, [
       (EN.Certificate.SharedKeys.v27194,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove415),
       (EN.Certificate.SharedKeys.v30234,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1030)]⟩,
     ⟨(blockIndex 16), (blockIndex 299), ByShape.mark16, ByShape.mark299, ByShape.template192, [
       (EN.Certificate.SharedKeys.v27179,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove415),
       (EN.Certificate.SharedKeys.v30179,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1030)]⟩,
     ⟨(blockIndex 16), (blockIndex 300), ByShape.mark16, ByShape.mark300, ByShape.template192, [
       (EN.Certificate.SharedKeys.v27184,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove415),
       (EN.Certificate.SharedKeys.v30189,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1030)]⟩,
     ⟨(blockIndex 16), (blockIndex 301), ByShape.mark16, ByShape.mark301, ByShape.template192, [
       (EN.Certificate.SharedKeys.v27188,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove415),
       (EN.Certificate.SharedKeys.v30198,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1030)]⟩,
     ⟨(blockIndex 17), (blockIndex 17), ByShape.mark17, ByShape.mark17, ByShape.template37, [
       (EN.Certificate.SharedKeys.v02783,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 17), (blockIndex 18), ByShape.mark17, ByShape.mark18, ByShape.template38, [
       (EN.Certificate.SharedKeys.v05685,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 17), (blockIndex 19), ByShape.mark17, ByShape.mark19, ByShape.template39, [
       (EN.Certificate.SharedKeys.v02619,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 17), (blockIndex 20), ByShape.mark17, ByShape.mark20, ByShape.template40, [
       (EN.Certificate.SharedKeys.v05537,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove3)]⟩,
     ⟨(blockIndex 17), (blockIndex 21), ByShape.mark17, ByShape.mark21, ByShape.template39, [
       (EN.Certificate.SharedKeys.v02715,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove0)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives4096
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives4128


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 17), (blockIndex 22), ByShape.mark17, ByShape.mark22, ByShape.template40, [
      (EN.Certificate.SharedKeys.v05663,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove3)]⟩,
     ⟨(blockIndex 17), (blockIndex 23), ByShape.mark17, ByShape.mark23, ByShape.template39, [
       (EN.Certificate.SharedKeys.v02770,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 17), (blockIndex 24), ByShape.mark17, ByShape.mark24, ByShape.template40, [
       (EN.Certificate.SharedKeys.v05677,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove3)]⟩,
     ⟨(blockIndex 17), (blockIndex 25), ByShape.mark17, ByShape.mark25, ByShape.template39, [
       (EN.Certificate.SharedKeys.v02715,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 17), (blockIndex 26), ByShape.mark17, ByShape.mark26, ByShape.template40, [
       (EN.Certificate.SharedKeys.v05579,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove3)]⟩,
     ⟨(blockIndex 17), (blockIndex 27), ByShape.mark17, ByShape.mark27, ByShape.template39, [
       (EN.Certificate.SharedKeys.v02770,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 17), (blockIndex 28), ByShape.mark17, ByShape.mark28, ByShape.template40, [
       (EN.Certificate.SharedKeys.v05614,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove3)]⟩,
     ⟨(blockIndex 17), (blockIndex 29), ByShape.mark17, ByShape.mark29, ByShape.template40, [
       (EN.Certificate.SharedKeys.v05642,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove3)]⟩,
     ⟨(blockIndex 17), (blockIndex 30), ByShape.mark17, ByShape.mark30, ByShape.template39, [
       (EN.Certificate.SharedKeys.v02784,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 17), (blockIndex 31), ByShape.mark17, ByShape.mark31, ByShape.template40, [
       (EN.Certificate.SharedKeys.v05684,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove3)]⟩,
     ⟨(blockIndex 17), (blockIndex 32), ByShape.mark17, ByShape.mark32, ByShape.template41, [
       (EN.Certificate.SharedKeys.v07647,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove6)]⟩,
     ⟨(blockIndex 17), (blockIndex 33), ByShape.mark17, ByShape.mark33, ByShape.template41, [
       (EN.Certificate.SharedKeys.v07677,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 17), (blockIndex 34), ByShape.mark17, ByShape.mark34, ByShape.template41, [
       (EN.Certificate.SharedKeys.v07706,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 17), (blockIndex 35), ByShape.mark17, ByShape.mark35, ByShape.template41, [
       (EN.Certificate.SharedKeys.v07706,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 17), (blockIndex 36), ByShape.mark17, ByShape.mark36, ByShape.template41, [
       (EN.Certificate.SharedKeys.v07676,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove6)]⟩,
     ⟨(blockIndex 17), (blockIndex 37), ByShape.mark17, ByShape.mark37, ByShape.template41, [
       (EN.Certificate.SharedKeys.v07705,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove6)]⟩,
     ⟨(blockIndex 17), (blockIndex 38), ByShape.mark17, ByShape.mark38, ByShape.template41, [
       (EN.Certificate.SharedKeys.v07705,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove7)]⟩,
     ⟨(blockIndex 17), (blockIndex 39), ByShape.mark17, ByShape.mark39, ByShape.template41, [
       (EN.Certificate.SharedKeys.v07710,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove6)]⟩,
     ⟨(blockIndex 17), (blockIndex 40), ByShape.mark17, ByShape.mark40, ByShape.template42, [
       (EN.Certificate.SharedKeys.v02616,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 17), (blockIndex 41), ByShape.mark17, ByShape.mark41, ByShape.template43, [
       (EN.Certificate.SharedKeys.v06275,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 17), (blockIndex 42), ByShape.mark17, ByShape.mark42, ByShape.template42, [
       (EN.Certificate.SharedKeys.v02714,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 17), (blockIndex 43), ByShape.mark17, ByShape.mark43, ByShape.template43, [
       (EN.Certificate.SharedKeys.v06289,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 17), (blockIndex 44), ByShape.mark17, ByShape.mark44, ByShape.template42, [
       (EN.Certificate.SharedKeys.v02769,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 17), (blockIndex 45), ByShape.mark17, ByShape.mark45, ByShape.template43, [
       (EN.Certificate.SharedKeys.v06282,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 17), (blockIndex 46), ByShape.mark17, ByShape.mark46, ByShape.template42, [
       (EN.Certificate.SharedKeys.v02708,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 17), (blockIndex 47), ByShape.mark17, ByShape.mark47, ByShape.template43, [
       (EN.Certificate.SharedKeys.v06219,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 17), (blockIndex 48), ByShape.mark17, ByShape.mark48, ByShape.template42, [
       (EN.Certificate.SharedKeys.v02763,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 17), (blockIndex 49), ByShape.mark17, ByShape.mark49, ByShape.template43, [
       (EN.Certificate.SharedKeys.v06296,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 17), (blockIndex 50), ByShape.mark17, ByShape.mark50, ByShape.template42, [
       (EN.Certificate.SharedKeys.v02781,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 17), (blockIndex 51), ByShape.mark17, ByShape.mark51, ByShape.template43, [
       (EN.Certificate.SharedKeys.v06261,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 17), (blockIndex 52), ByShape.mark17, ByShape.mark52, ByShape.template43, [
       (EN.Certificate.SharedKeys.v06268,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 17), (blockIndex 53), ByShape.mark17, ByShape.mark53, ByShape.template44, [
       (EN.Certificate.SharedKeys.v07742,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove9)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives4128
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives4160


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 17), (blockIndex 54), ByShape.mark17, ByShape.mark54, ByShape.template44, [
      (EN.Certificate.SharedKeys.v07807,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 17), (blockIndex 55), ByShape.mark17, ByShape.mark55, ByShape.template44, [
       (EN.Certificate.SharedKeys.v07774,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 17), (blockIndex 56), ByShape.mark17, ByShape.mark56, ByShape.template44, [
       (EN.Certificate.SharedKeys.v07814,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove10)]⟩,
     ⟨(blockIndex 17), (blockIndex 57), ByShape.mark17, ByShape.mark57, ByShape.template44, [
       (EN.Certificate.SharedKeys.v07834,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 17), (blockIndex 58), ByShape.mark17, ByShape.mark58, ByShape.template44, [
       (EN.Certificate.SharedKeys.v07860,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 17), (blockIndex 59), ByShape.mark17, ByShape.mark59, ByShape.template44, [
       (EN.Certificate.SharedKeys.v07847,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 17), (blockIndex 60), ByShape.mark17, ByShape.mark60, ByShape.template44, [
       (EN.Certificate.SharedKeys.v07853,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 17), (blockIndex 61), ByShape.mark17, ByShape.mark61, ByShape.template45, [
       (EN.Certificate.SharedKeys.v09657,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove11)]⟩,
     ⟨(blockIndex 17), (blockIndex 62), ByShape.mark17, ByShape.mark62, ByShape.template45, [
       (EN.Certificate.SharedKeys.v09723,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove12)]⟩,
     ⟨(blockIndex 17), (blockIndex 63), ByShape.mark17, ByShape.mark63, ByShape.template45, [
       (EN.Certificate.SharedKeys.v09729,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove12)]⟩,
     ⟨(blockIndex 17), (blockIndex 64), ByShape.mark17, ByShape.mark64, ByShape.template45, [
       (EN.Certificate.SharedKeys.v09642,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove12)]⟩,
     ⟨(blockIndex 17), (blockIndex 65), ByShape.mark17, ByShape.mark65, ByShape.template45, [
       (EN.Certificate.SharedKeys.v09682,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove12)]⟩,
     ⟨(blockIndex 17), (blockIndex 66), ByShape.mark17, ByShape.mark66, ByShape.template45, [
       (EN.Certificate.SharedKeys.v09697,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove11)]⟩,
     ⟨(blockIndex 17), (blockIndex 67), ByShape.mark17, ByShape.mark67, ByShape.template45, [
       (EN.Certificate.SharedKeys.v09710,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove12)]⟩,
     ⟨(blockIndex 17), (blockIndex 68), ByShape.mark17, ByShape.mark68, ByShape.template45, [
       (EN.Certificate.SharedKeys.v09717,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove12)]⟩,
     ⟨(blockIndex 17), (blockIndex 69), ByShape.mark17, ByShape.mark69, ByShape.template46, [
       (EN.Certificate.SharedKeys.v10473,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 17), (blockIndex 70), ByShape.mark17, ByShape.mark70, ByShape.template46, [
       (EN.Certificate.SharedKeys.v10578,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 17), (blockIndex 71), ByShape.mark17, ByShape.mark71, ByShape.template46, [
       (EN.Certificate.SharedKeys.v10620,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 17), (blockIndex 72), ByShape.mark17, ByShape.mark72, ByShape.template46, [
       (EN.Certificate.SharedKeys.v10529,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 17), (blockIndex 73), ByShape.mark17, ByShape.mark73, ByShape.template46, [
       (EN.Certificate.SharedKeys.v10655,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 17), (blockIndex 74), ByShape.mark17, ByShape.mark74, ByShape.template46, [
       (EN.Certificate.SharedKeys.v10704,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 17), (blockIndex 75), ByShape.mark17, ByShape.mark75, ByShape.template46, [
       (EN.Certificate.SharedKeys.v10683,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 17), (blockIndex 76), ByShape.mark17, ByShape.mark76, ByShape.template46, [
       (EN.Certificate.SharedKeys.v10725,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 17), (blockIndex 77), ByShape.mark17, ByShape.mark77, ByShape.template46, [
       (EN.Certificate.SharedKeys.v10718,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 17), (blockIndex 78), ByShape.mark17, ByShape.mark78, ByShape.template47, [
       (EN.Certificate.SharedKeys.v02617,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 17), (blockIndex 79), ByShape.mark17, ByShape.mark79, ByShape.template48, [
       (EN.Certificate.SharedKeys.v06274,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 17), (blockIndex 80), ByShape.mark17, ByShape.mark80, ByShape.template47, [
       (EN.Certificate.SharedKeys.v02713,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 17), (blockIndex 81), ByShape.mark17, ByShape.mark81, ByShape.template48, [
       (EN.Certificate.SharedKeys.v06218,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 17), (blockIndex 82), ByShape.mark17, ByShape.mark82, ByShape.template47, [
       (EN.Certificate.SharedKeys.v02768,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 17), (blockIndex 83), ByShape.mark17, ByShape.mark83, ByShape.template48, [
       (EN.Certificate.SharedKeys.v06295,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 17), (blockIndex 84), ByShape.mark17, ByShape.mark84, ByShape.template47, [
       (EN.Certificate.SharedKeys.v02709,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 17), (blockIndex 85), ByShape.mark17, ByShape.mark85, ByShape.template48, [
       (EN.Certificate.SharedKeys.v06288,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove14)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives4160
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives4192


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 17), (blockIndex 86), ByShape.mark17, ByShape.mark86, ByShape.template47, [
      (EN.Certificate.SharedKeys.v02764,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 17), (blockIndex 87), ByShape.mark17, ByShape.mark87, ByShape.template48, [
       (EN.Certificate.SharedKeys.v06281,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 17), (blockIndex 88), ByShape.mark17, ByShape.mark88, ByShape.template47, [
       (EN.Certificate.SharedKeys.v02782,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 17), (blockIndex 89), ByShape.mark17, ByShape.mark89, ByShape.template48, [
       (EN.Certificate.SharedKeys.v06260,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 17), (blockIndex 90), ByShape.mark17, ByShape.mark90, ByShape.template48, [
       (EN.Certificate.SharedKeys.v06267,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 17), (blockIndex 91), ByShape.mark17, ByShape.mark91, ByShape.template49, [
       (EN.Certificate.SharedKeys.v09658,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove15)]⟩,
     ⟨(blockIndex 17), (blockIndex 92), ByShape.mark17, ByShape.mark92, ByShape.template49, [
       (EN.Certificate.SharedKeys.v09644,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 17), (blockIndex 93), ByShape.mark17, ByShape.mark93, ByShape.template49, [
       (EN.Certificate.SharedKeys.v09684,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 17), (blockIndex 94), ByShape.mark17, ByShape.mark94, ByShape.template49, [
       (EN.Certificate.SharedKeys.v09698,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove15)]⟩,
     ⟨(blockIndex 17), (blockIndex 95), ByShape.mark17, ByShape.mark95, ByShape.template49, [
       (EN.Certificate.SharedKeys.v09724,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove15)]⟩,
     ⟨(blockIndex 17), (blockIndex 96), ByShape.mark17, ByShape.mark96, ByShape.template49, [
       (EN.Certificate.SharedKeys.v09731,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 17), (blockIndex 97), ByShape.mark17, ByShape.mark97, ByShape.template49, [
       (EN.Certificate.SharedKeys.v09712,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 17), (blockIndex 98), ByShape.mark17, ByShape.mark98, ByShape.template49, [
       (EN.Certificate.SharedKeys.v09719,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 17), (blockIndex 99), ByShape.mark17, ByShape.mark99, ByShape.template50, [
       (EN.Certificate.SharedKeys.v07740,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove17)]⟩,
     ⟨(blockIndex 17), (blockIndex 100), ByShape.mark17, ByShape.mark100, ByShape.template50, [
       (EN.Certificate.SharedKeys.v07832,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove17)]⟩,
     ⟨(blockIndex 17), (blockIndex 101), ByShape.mark17, ByShape.mark101, ByShape.template50, [
       (EN.Certificate.SharedKeys.v07858,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove17)]⟩,
     ⟨(blockIndex 17), (blockIndex 102), ByShape.mark17, ByShape.mark102, ByShape.template50, [
       (EN.Certificate.SharedKeys.v07805,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove17)]⟩,
     ⟨(blockIndex 17), (blockIndex 103), ByShape.mark17, ByShape.mark103, ByShape.template50, [
       (EN.Certificate.SharedKeys.v07772,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove17)]⟩,
     ⟨(blockIndex 17), (blockIndex 104), ByShape.mark17, ByShape.mark104, ByShape.template50, [
       (EN.Certificate.SharedKeys.v07812,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 17), (blockIndex 105), ByShape.mark17, ByShape.mark105, ByShape.template50, [
       (EN.Certificate.SharedKeys.v07845,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove17)]⟩,
     ⟨(blockIndex 17), (blockIndex 106), ByShape.mark17, ByShape.mark106, ByShape.template50, [
       (EN.Certificate.SharedKeys.v07851,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove17)]⟩,
     ⟨(blockIndex 17), (blockIndex 107), ByShape.mark17, ByShape.mark107, ByShape.template51, [
       (EN.Certificate.SharedKeys.v10472,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 17), (blockIndex 108), ByShape.mark17, ByShape.mark108, ByShape.template51, [
       (EN.Certificate.SharedKeys.v10654,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 17), (blockIndex 109), ByShape.mark17, ByShape.mark109, ByShape.template51, [
       (EN.Certificate.SharedKeys.v10703,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 17), (blockIndex 110), ByShape.mark17, ByShape.mark110, ByShape.template51, [
       (EN.Certificate.SharedKeys.v10682,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 17), (blockIndex 111), ByShape.mark17, ByShape.mark111, ByShape.template51, [
       (EN.Certificate.SharedKeys.v10577,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 17), (blockIndex 112), ByShape.mark17, ByShape.mark112, ByShape.template51, [
       (EN.Certificate.SharedKeys.v10619,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 17), (blockIndex 113), ByShape.mark17, ByShape.mark113, ByShape.template51, [
       (EN.Certificate.SharedKeys.v10528,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 17), (blockIndex 114), ByShape.mark17, ByShape.mark114, ByShape.template51, [
       (EN.Certificate.SharedKeys.v10724,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 17), (blockIndex 115), ByShape.mark17, ByShape.mark115, ByShape.template51, [
       (EN.Certificate.SharedKeys.v10717,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 17), (blockIndex 116), ByShape.mark17, ByShape.mark116, ByShape.template79, [
       (EN.Certificate.SharedKeys.v12537,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove23)]⟩,
     ⟨(blockIndex 17), (blockIndex 117), ByShape.mark17, ByShape.mark117, ByShape.template79, [
       (EN.Certificate.SharedKeys.v12524,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove23)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives4192
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives4224


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 17), (blockIndex 118), ByShape.mark17, ByShape.mark118, ByShape.template79, [
      (EN.Certificate.SharedKeys.v12542,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 17), (blockIndex 119), ByShape.mark17, ByShape.mark119, ByShape.template79, [
       (EN.Certificate.SharedKeys.v12525,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 17), (blockIndex 120), ByShape.mark17, ByShape.mark120, ByShape.template79, [
       (EN.Certificate.SharedKeys.v12541,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove23)]⟩,
     ⟨(blockIndex 17), (blockIndex 121), ByShape.mark17, ByShape.mark121, ByShape.template79, [
       (EN.Certificate.SharedKeys.v12519,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove23)]⟩,
     ⟨(blockIndex 17), (blockIndex 122), ByShape.mark17, ByShape.mark122, ByShape.template79, [
       (EN.Certificate.SharedKeys.v12532,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 17), (blockIndex 123), ByShape.mark17, ByShape.mark123, ByShape.template79, [
       (EN.Certificate.SharedKeys.v12531,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove23)]⟩,
     ⟨(blockIndex 17), (blockIndex 124), ByShape.mark17, ByShape.mark124, ByShape.template80, [
       (EN.Certificate.SharedKeys.v12867,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 17), (blockIndex 125), ByShape.mark17, ByShape.mark125, ByShape.template80, [
       (EN.Certificate.SharedKeys.v12914,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 17), (blockIndex 126), ByShape.mark17, ByShape.mark126, ByShape.template80, [
       (EN.Certificate.SharedKeys.v12953,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 17), (blockIndex 127), ByShape.mark17, ByShape.mark127, ByShape.template80, [
       (EN.Certificate.SharedKeys.v12921,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove25)]⟩,
     ⟨(blockIndex 17), (blockIndex 128), ByShape.mark17, ByShape.mark128, ByShape.template80, [
       (EN.Certificate.SharedKeys.v12978,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 17), (blockIndex 129), ByShape.mark17, ByShape.mark129, ByShape.template80, [
       (EN.Certificate.SharedKeys.v12997,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 17), (blockIndex 130), ByShape.mark17, ByShape.mark130, ByShape.template80, [
       (EN.Certificate.SharedKeys.v13010,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 17), (blockIndex 131), ByShape.mark17, ByShape.mark131, ByShape.template80, [
       (EN.Certificate.SharedKeys.v13016,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 17), (blockIndex 132), ByShape.mark17, ByShape.mark132, ByShape.template80, [
       (EN.Certificate.SharedKeys.v13023,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 17), (blockIndex 133), ByShape.mark17, ByShape.mark133, ByShape.template81, [
       (EN.Certificate.SharedKeys.v12866,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 17), (blockIndex 134), ByShape.mark17, ByShape.mark134, ByShape.template81, [
       (EN.Certificate.SharedKeys.v12977,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 17), (blockIndex 135), ByShape.mark17, ByShape.mark135, ByShape.template81, [
       (EN.Certificate.SharedKeys.v12996,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 17), (blockIndex 136), ByShape.mark17, ByShape.mark136, ByShape.template81, [
       (EN.Certificate.SharedKeys.v12913,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 17), (blockIndex 137), ByShape.mark17, ByShape.mark137, ByShape.template81, [
       (EN.Certificate.SharedKeys.v12952,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 17), (blockIndex 138), ByShape.mark17, ByShape.mark138, ByShape.template81, [
       (EN.Certificate.SharedKeys.v12920,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove27)]⟩,
     ⟨(blockIndex 17), (blockIndex 139), ByShape.mark17, ByShape.mark139, ByShape.template81, [
       (EN.Certificate.SharedKeys.v13009,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 17), (blockIndex 140), ByShape.mark17, ByShape.mark140, ByShape.template81, [
       (EN.Certificate.SharedKeys.v13022,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 17), (blockIndex 141), ByShape.mark17, ByShape.mark141, ByShape.template81, [
       (EN.Certificate.SharedKeys.v13015,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 17), (blockIndex 142), ByShape.mark17, ByShape.mark142, ByShape.template84, [
       (EN.Certificate.SharedKeys.v13660,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove29)]⟩,
     ⟨(blockIndex 17), (blockIndex 143), ByShape.mark17, ByShape.mark143, ByShape.template84, [
       (EN.Certificate.SharedKeys.v13768,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 17), (blockIndex 144), ByShape.mark17, ByShape.mark144, ByShape.template84, [
       (EN.Certificate.SharedKeys.v13801,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 17), (blockIndex 145), ByShape.mark17, ByShape.mark145, ByShape.template84, [
       (EN.Certificate.SharedKeys.v13721,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 17), (blockIndex 146), ByShape.mark17, ByShape.mark146, ByShape.template84, [
       (EN.Certificate.SharedKeys.v13767,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove29)]⟩,
     ⟨(blockIndex 17), (blockIndex 147), ByShape.mark17, ByShape.mark147, ByShape.template84, [
       (EN.Certificate.SharedKeys.v13800,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove29)]⟩,
     ⟨(blockIndex 17), (blockIndex 148), ByShape.mark17, ByShape.mark148, ByShape.template84, [
       (EN.Certificate.SharedKeys.v13720,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove29)]⟩,
     ⟨(blockIndex 17), (blockIndex 149), ByShape.mark17, ByShape.mark149, ByShape.template84, [
       (EN.Certificate.SharedKeys.v13825,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove29)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives4224
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives4256


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 17), (blockIndex 150), ByShape.mark17, ByShape.mark150, ByShape.template84, [
      (EN.Certificate.SharedKeys.v13820,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 17), (blockIndex 151), ByShape.mark17, ByShape.mark151, ByShape.template84, [
       (EN.Certificate.SharedKeys.v13819,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove29)]⟩,
     ⟨(blockIndex 17), (blockIndex 152), ByShape.mark17, ByShape.mark152, ByShape.template85, [
       (EN.Certificate.SharedKeys.v02615,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 17), (blockIndex 153), ByShape.mark17, ByShape.mark153, ByShape.template86, [
       (EN.Certificate.SharedKeys.v08311,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove31)]⟩,
     ⟨(blockIndex 17), (blockIndex 154), ByShape.mark17, ByShape.mark154, ByShape.template85, [
       (EN.Certificate.SharedKeys.v02712,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 17), (blockIndex 155), ByShape.mark17, ByShape.mark155, ByShape.template86, [
       (EN.Certificate.SharedKeys.v08330,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 17), (blockIndex 156), ByShape.mark17, ByShape.mark156, ByShape.template85, [
       (EN.Certificate.SharedKeys.v02767,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 17), (blockIndex 157), ByShape.mark17, ByShape.mark157, ByShape.template86, [
       (EN.Certificate.SharedKeys.v08272,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 17), (blockIndex 158), ByShape.mark17, ByShape.mark158, ByShape.template85, [
       (EN.Certificate.SharedKeys.v02707,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 17), (blockIndex 159), ByShape.mark17, ByShape.mark159, ByShape.template86, [
       (EN.Certificate.SharedKeys.v08328,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove31)]⟩,
     ⟨(blockIndex 17), (blockIndex 160), ByShape.mark17, ByShape.mark160, ByShape.template85, [
       (EN.Certificate.SharedKeys.v02762,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 17), (blockIndex 161), ByShape.mark17, ByShape.mark161, ByShape.template86, [
       (EN.Certificate.SharedKeys.v08270,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove31)]⟩,
     ⟨(blockIndex 17), (blockIndex 162), ByShape.mark17, ByShape.mark162, ByShape.template85, [
       (EN.Certificate.SharedKeys.v02780,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 17), (blockIndex 163), ByShape.mark17, ByShape.mark163, ByShape.template86, [
       (EN.Certificate.SharedKeys.v08335,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove31)]⟩,
     ⟨(blockIndex 17), (blockIndex 164), ByShape.mark17, ByShape.mark164, ByShape.template86, [
       (EN.Certificate.SharedKeys.v08294,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove31)]⟩,
     ⟨(blockIndex 17), (blockIndex 165), ByShape.mark17, ByShape.mark165, ByShape.template87, [
       (EN.Certificate.SharedKeys.v09903,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 17), (blockIndex 166), ByShape.mark17, ByShape.mark166, ByShape.template87, [
       (EN.Certificate.SharedKeys.v09945,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 17), (blockIndex 167), ByShape.mark17, ByShape.mark167, ByShape.template87, [
       (EN.Certificate.SharedKeys.v09854,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 17), (blockIndex 168), ByShape.mark17, ByShape.mark168, ByShape.template87, [
       (EN.Certificate.SharedKeys.v09980,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 17), (blockIndex 169), ByShape.mark17, ByShape.mark169, ByShape.template87, [
       (EN.Certificate.SharedKeys.v10043,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 17), (blockIndex 170), ByShape.mark17, ByShape.mark170, ByShape.template87, [
       (EN.Certificate.SharedKeys.v10008,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 17), (blockIndex 171), ByShape.mark17, ByShape.mark171, ByShape.template87, [
       (EN.Certificate.SharedKeys.v10050,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 17), (blockIndex 172), ByShape.mark17, ByShape.mark172, ByShape.template87, [
       (EN.Certificate.SharedKeys.v10029,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 17), (blockIndex 173), ByShape.mark17, ByShape.mark173, ByShape.template88, [
       (EN.Certificate.SharedKeys.v09900,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove33)]⟩,
     ⟨(blockIndex 17), (blockIndex 174), ByShape.mark17, ByShape.mark174, ByShape.template88, [
       (EN.Certificate.SharedKeys.v10040,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove33)]⟩,
     ⟨(blockIndex 17), (blockIndex 175), ByShape.mark17, ByShape.mark175, ByShape.template88, [
       (EN.Certificate.SharedKeys.v10005,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove33)]⟩,
     ⟨(blockIndex 17), (blockIndex 176), ByShape.mark17, ByShape.mark176, ByShape.template88, [
       (EN.Certificate.SharedKeys.v09942,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove33)]⟩,
     ⟨(blockIndex 17), (blockIndex 177), ByShape.mark17, ByShape.mark177, ByShape.template88, [
       (EN.Certificate.SharedKeys.v09851,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove33)]⟩,
     ⟨(blockIndex 17), (blockIndex 178), ByShape.mark17, ByShape.mark178, ByShape.template88, [
       (EN.Certificate.SharedKeys.v09977,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove33)]⟩,
     ⟨(blockIndex 17), (blockIndex 179), ByShape.mark17, ByShape.mark179, ByShape.template88, [
       (EN.Certificate.SharedKeys.v10047,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove33)]⟩,
     ⟨(blockIndex 17), (blockIndex 180), ByShape.mark17, ByShape.mark180, ByShape.template88, [
       (EN.Certificate.SharedKeys.v10026,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove33)]⟩,
     ⟨(blockIndex 17), (blockIndex 181), ByShape.mark17, ByShape.mark181, ByShape.template89, [
       (EN.Certificate.SharedKeys.v13050,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove36)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives4256
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives4288


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 17), (blockIndex 182), ByShape.mark17, ByShape.mark182, ByShape.template89, [
      (EN.Certificate.SharedKeys.v13120,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove34)]⟩,
     ⟨(blockIndex 17), (blockIndex 183), ByShape.mark17, ByShape.mark183, ByShape.template89, [
       (EN.Certificate.SharedKeys.v13088,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove34)]⟩,
     ⟨(blockIndex 17), (blockIndex 184), ByShape.mark17, ByShape.mark184, ByShape.template89, [
       (EN.Certificate.SharedKeys.v13088,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove35)]⟩,
     ⟨(blockIndex 17), (blockIndex 185), ByShape.mark17, ByShape.mark185, ByShape.template89, [
       (EN.Certificate.SharedKeys.v13118,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 17), (blockIndex 186), ByShape.mark17, ByShape.mark186, ByShape.template89, [
       (EN.Certificate.SharedKeys.v13086,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 17), (blockIndex 187), ByShape.mark17, ByShape.mark187, ByShape.template89, [
       (EN.Certificate.SharedKeys.v13086,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 17), (blockIndex 188), ByShape.mark17, ByShape.mark188, ByShape.template89, [
       (EN.Certificate.SharedKeys.v13130,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 17), (blockIndex 189), ByShape.mark17, ByShape.mark189, ByShape.template89, [
       (EN.Certificate.SharedKeys.v13134,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 17), (blockIndex 190), ByShape.mark17, ByShape.mark190, ByShape.template90, [
       (EN.Certificate.SharedKeys.v10344,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 17), (blockIndex 191), ByShape.mark17, ByShape.mark191, ByShape.template90, [
       (EN.Certificate.SharedKeys.v10351,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 17), (blockIndex 192), ByShape.mark17, ByShape.mark192, ByShape.template90, [
       (EN.Certificate.SharedKeys.v10323,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 17), (blockIndex 193), ByShape.mark17, ByShape.mark193, ByShape.template90, [
       (EN.Certificate.SharedKeys.v10285,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 17), (blockIndex 194), ByShape.mark17, ByShape.mark194, ByShape.template90, [
       (EN.Certificate.SharedKeys.v10330,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 17), (blockIndex 195), ByShape.mark17, ByShape.mark195, ByShape.template90, [
       (EN.Certificate.SharedKeys.v10311,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 17), (blockIndex 196), ByShape.mark17, ByShape.mark196, ByShape.template90, [
       (EN.Certificate.SharedKeys.v10317,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 17), (blockIndex 197), ByShape.mark17, ByShape.mark197, ByShape.template90, [
       (EN.Certificate.SharedKeys.v10337,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 17), (blockIndex 198), ByShape.mark17, ByShape.mark198, ByShape.template91, [
       (EN.Certificate.SharedKeys.v11155,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 17), (blockIndex 199), ByShape.mark17, ByShape.mark199, ByShape.template91, [
       (EN.Certificate.SharedKeys.v11188,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 17), (blockIndex 200), ByShape.mark17, ByShape.mark200, ByShape.template91, [
       (EN.Certificate.SharedKeys.v11107,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 17), (blockIndex 201), ByShape.mark17, ByShape.mark201, ByShape.template91, [
       (EN.Certificate.SharedKeys.v11155,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove41)]⟩,
     ⟨(blockIndex 17), (blockIndex 202), ByShape.mark17, ByShape.mark202, ByShape.template91, [
       (EN.Certificate.SharedKeys.v11215,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 17), (blockIndex 203), ByShape.mark17, ByShape.mark203, ByShape.template91, [
       (EN.Certificate.SharedKeys.v11242,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 17), (blockIndex 204), ByShape.mark17, ByShape.mark204, ByShape.template91, [
       (EN.Certificate.SharedKeys.v11235,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 17), (blockIndex 205), ByShape.mark17, ByShape.mark205, ByShape.template91, [
       (EN.Certificate.SharedKeys.v11215,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove41)]⟩,
     ⟨(blockIndex 17), (blockIndex 206), ByShape.mark17, ByShape.mark206, ByShape.template91, [
       (EN.Certificate.SharedKeys.v11242,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove41)]⟩,
     ⟨(blockIndex 17), (blockIndex 207), ByShape.mark17, ByShape.mark207, ByShape.template106, [
       (EN.Certificate.SharedKeys.v13497,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 17), (blockIndex 208), ByShape.mark17, ByShape.mark208, ByShape.template106, [
       (EN.Certificate.SharedKeys.v13577,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove43)]⟩,
     ⟨(blockIndex 17), (blockIndex 209), ByShape.mark17, ByShape.mark209, ByShape.template106, [
       (EN.Certificate.SharedKeys.v13544,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 17), (blockIndex 210), ByShape.mark17, ByShape.mark210, ByShape.template106, [
       (EN.Certificate.SharedKeys.v13477,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove43)]⟩,
     ⟨(blockIndex 17), (blockIndex 211), ByShape.mark17, ByShape.mark211, ByShape.template106, [
       (EN.Certificate.SharedKeys.v13583,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove43)]⟩,
     ⟨(blockIndex 17), (blockIndex 212), ByShape.mark17, ByShape.mark212, ByShape.template106, [
       (EN.Certificate.SharedKeys.v13590,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove43)]⟩,
     ⟨(blockIndex 17), (blockIndex 213), ByShape.mark17, ByShape.mark213, ByShape.template106, [
       (EN.Certificate.SharedKeys.v13571,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove43)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives4288
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives4320


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 17), (blockIndex 214), ByShape.mark17, ByShape.mark214, ByShape.template106, [
      (EN.Certificate.SharedKeys.v13531,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove43)]⟩,
     ⟨(blockIndex 17), (blockIndex 215), ByShape.mark17, ByShape.mark215, ByShape.template106, [
       (EN.Certificate.SharedKeys.v13597,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove43)]⟩,
     ⟨(blockIndex 17), (blockIndex 216), ByShape.mark17, ByShape.mark216, ByShape.template107, [
       (EN.Certificate.SharedKeys.v13873,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 17), (blockIndex 217), ByShape.mark17, ByShape.mark217, ByShape.template107, [
       (EN.Certificate.SharedKeys.v13951,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 17), (blockIndex 218), ByShape.mark17, ByShape.mark218, ByShape.template107, [
       (EN.Certificate.SharedKeys.v13919,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 17), (blockIndex 219), ByShape.mark17, ByShape.mark219, ByShape.template107, [
       (EN.Certificate.SharedKeys.v13873,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove45)]⟩,
     ⟨(blockIndex 17), (blockIndex 220), ByShape.mark17, ByShape.mark220, ByShape.template107, [
       (EN.Certificate.SharedKeys.v13984,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 17), (blockIndex 221), ByShape.mark17, ByShape.mark221, ByShape.template107, [
       (EN.Certificate.SharedKeys.v14024,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 17), (blockIndex 222), ByShape.mark17, ByShape.mark222, ByShape.template107, [
       (EN.Certificate.SharedKeys.v14017,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 17), (blockIndex 223), ByShape.mark17, ByShape.mark223, ByShape.template107, [
       (EN.Certificate.SharedKeys.v14011,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 17), (blockIndex 224), ByShape.mark17, ByShape.mark224, ByShape.template107, [
       (EN.Certificate.SharedKeys.v13984,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove45)]⟩,
     ⟨(blockIndex 17), (blockIndex 225), ByShape.mark17, ByShape.mark225, ByShape.template107, [
       (EN.Certificate.SharedKeys.v14024,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove45)]⟩,
     ⟨(blockIndex 17), (blockIndex 226), ByShape.mark17, ByShape.mark226, ByShape.template108, [
       (EN.Certificate.SharedKeys.v10343,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 17), (blockIndex 227), ByShape.mark17, ByShape.mark227, ByShape.template108, [
       (EN.Certificate.SharedKeys.v10284,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 17), (blockIndex 228), ByShape.mark17, ByShape.mark228, ByShape.template108, [
       (EN.Certificate.SharedKeys.v10329,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 17), (blockIndex 229), ByShape.mark17, ByShape.mark229, ByShape.template108, [
       (EN.Certificate.SharedKeys.v10350,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 17), (blockIndex 230), ByShape.mark17, ByShape.mark230, ByShape.template108, [
       (EN.Certificate.SharedKeys.v10322,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 17), (blockIndex 231), ByShape.mark17, ByShape.mark231, ByShape.template108, [
       (EN.Certificate.SharedKeys.v10310,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 17), (blockIndex 232), ByShape.mark17, ByShape.mark232, ByShape.template108, [
       (EN.Certificate.SharedKeys.v10316,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 17), (blockIndex 233), ByShape.mark17, ByShape.mark233, ByShape.template108, [
       (EN.Certificate.SharedKeys.v10336,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 17), (blockIndex 234), ByShape.mark17, ByShape.mark234, ByShape.template109, [
       (EN.Certificate.SharedKeys.v13495,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove48)]⟩,
     ⟨(blockIndex 17), (blockIndex 235), ByShape.mark17, ByShape.mark235, ByShape.template109, [
       (EN.Certificate.SharedKeys.v13476,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove49)]⟩,
     ⟨(blockIndex 17), (blockIndex 236), ByShape.mark17, ByShape.mark236, ByShape.template109, [
       (EN.Certificate.SharedKeys.v13582,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove49)]⟩,
     ⟨(blockIndex 17), (blockIndex 237), ByShape.mark17, ByShape.mark237, ByShape.template109, [
       (EN.Certificate.SharedKeys.v13589,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove49)]⟩,
     ⟨(blockIndex 17), (blockIndex 238), ByShape.mark17, ByShape.mark238, ByShape.template109, [
       (EN.Certificate.SharedKeys.v13576,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove48)]⟩,
     ⟨(blockIndex 17), (blockIndex 239), ByShape.mark17, ByShape.mark239, ByShape.template109, [
       (EN.Certificate.SharedKeys.v13542,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove48)]⟩,
     ⟨(blockIndex 17), (blockIndex 240), ByShape.mark17, ByShape.mark240, ByShape.template109, [
       (EN.Certificate.SharedKeys.v13570,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove49)]⟩,
     ⟨(blockIndex 17), (blockIndex 241), ByShape.mark17, ByShape.mark241, ByShape.template109, [
       (EN.Certificate.SharedKeys.v13530,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove49)]⟩,
     ⟨(blockIndex 17), (blockIndex 242), ByShape.mark17, ByShape.mark242, ByShape.template109, [
       (EN.Certificate.SharedKeys.v13596,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove49)]⟩,
     ⟨(blockIndex 17), (blockIndex 243), ByShape.mark17, ByShape.mark243, ByShape.template124, [
       (EN.Certificate.SharedKeys.v11152,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove50)]⟩,
     ⟨(blockIndex 17), (blockIndex 244), ByShape.mark17, ByShape.mark244, ByShape.template124, [
       (EN.Certificate.SharedKeys.v11212,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove50)]⟩,
     ⟨(blockIndex 17), (blockIndex 245), ByShape.mark17, ByShape.mark245, ByShape.template124, [
       (EN.Certificate.SharedKeys.v11239,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove50)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives4320
end
end
end

/- ENReplay.Batches.ProofsBlock344.B0075 -/
section
section
section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives4352


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 17), (blockIndex 246), ByShape.mark17, ByShape.mark246, ByShape.template124, [
      (EN.Certificate.SharedKeys.v11185,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove51)]⟩,
     ⟨(blockIndex 17), (blockIndex 247), ByShape.mark17, ByShape.mark247, ByShape.template124, [
       (EN.Certificate.SharedKeys.v11104,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove51)]⟩,
     ⟨(blockIndex 17), (blockIndex 248), ByShape.mark17, ByShape.mark248, ByShape.template124, [
       (EN.Certificate.SharedKeys.v11151,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove51)]⟩,
     ⟨(blockIndex 17), (blockIndex 249), ByShape.mark17, ByShape.mark249, ByShape.template124, [
       (EN.Certificate.SharedKeys.v11232,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove51)]⟩,
     ⟨(blockIndex 17), (blockIndex 250), ByShape.mark17, ByShape.mark250, ByShape.template124, [
       (EN.Certificate.SharedKeys.v11211,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove51)]⟩,
     ⟨(blockIndex 17), (blockIndex 251), ByShape.mark17, ByShape.mark251, ByShape.template124, [
       (EN.Certificate.SharedKeys.v11238,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove51)]⟩,
     ⟨(blockIndex 17), (blockIndex 252), ByShape.mark17, ByShape.mark252, ByShape.template125, [
       (EN.Certificate.SharedKeys.v13871,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove52)]⟩,
     ⟨(blockIndex 17), (blockIndex 253), ByShape.mark17, ByShape.mark253, ByShape.template125, [
       (EN.Certificate.SharedKeys.v13982,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove52)]⟩,
     ⟨(blockIndex 17), (blockIndex 254), ByShape.mark17, ByShape.mark254, ByShape.template125, [
       (EN.Certificate.SharedKeys.v14022,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove52)]⟩,
     ⟨(blockIndex 17), (blockIndex 255), ByShape.mark17, ByShape.mark255, ByShape.template125, [
       (EN.Certificate.SharedKeys.v14015,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove53)]⟩,
     ⟨(blockIndex 17), (blockIndex 256), ByShape.mark17, ByShape.mark256, ByShape.template125, [
       (EN.Certificate.SharedKeys.v13949,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove53)]⟩,
     ⟨(blockIndex 17), (blockIndex 257), ByShape.mark17, ByShape.mark257, ByShape.template125, [
       (EN.Certificate.SharedKeys.v13917,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove53)]⟩,
     ⟨(blockIndex 17), (blockIndex 258), ByShape.mark17, ByShape.mark258, ByShape.template125, [
       (EN.Certificate.SharedKeys.v13870,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove53)]⟩,
     ⟨(blockIndex 17), (blockIndex 259), ByShape.mark17, ByShape.mark259, ByShape.template125, [
       (EN.Certificate.SharedKeys.v14009,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove53)]⟩,
     ⟨(blockIndex 17), (blockIndex 260), ByShape.mark17, ByShape.mark260, ByShape.template125, [
       (EN.Certificate.SharedKeys.v13981,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove53)]⟩,
     ⟨(blockIndex 17), (blockIndex 261), ByShape.mark17, ByShape.mark261, ByShape.template125, [
       (EN.Certificate.SharedKeys.v14021,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove53)]⟩,
     ⟨(blockIndex 17), (blockIndex 262), ByShape.mark17, ByShape.mark262, ByShape.template126, [
       (EN.Certificate.SharedKeys.v14676,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 17), (blockIndex 263), ByShape.mark17, ByShape.mark263, ByShape.template126, [
       (EN.Certificate.SharedKeys.v14660,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 17), (blockIndex 264), ByShape.mark17, ByShape.mark264, ByShape.template126, [
       (EN.Certificate.SharedKeys.v14668,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove61)]⟩,
     ⟨(blockIndex 17), (blockIndex 265), ByShape.mark17, ByShape.mark265, ByShape.template126, [
       (EN.Certificate.SharedKeys.v14663,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove59)]⟩,
     ⟨(blockIndex 17), (blockIndex 266), ByShape.mark17, ByShape.mark266, ByShape.template126, [
       (EN.Certificate.SharedKeys.v14667,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 17), (blockIndex 267), ByShape.mark17, ByShape.mark267, ByShape.template126, [
       (EN.Certificate.SharedKeys.v14650,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 17), (blockIndex 268), ByShape.mark17, ByShape.mark268, ByShape.template126, [
       (EN.Certificate.SharedKeys.v14657,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove59)]⟩,
     ⟨(blockIndex 17), (blockIndex 269), ByShape.mark17, ByShape.mark269, ByShape.template126, [
       (EN.Certificate.SharedKeys.v14655,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 17), (blockIndex 270), ByShape.mark17, ByShape.mark270, ByShape.template126, [
       (EN.Certificate.SharedKeys.v14671,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 17), (blockIndex 271), ByShape.mark17, ByShape.mark271, ByShape.template127, [
       (EN.Certificate.SharedKeys.v14772,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 17), (blockIndex 272), ByShape.mark17, ByShape.mark272, ByShape.template127, [
       (EN.Certificate.SharedKeys.v14850,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 17), (blockIndex 273), ByShape.mark17, ByShape.mark273, ByShape.template127, [
       (EN.Certificate.SharedKeys.v14818,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 17), (blockIndex 274), ByShape.mark17, ByShape.mark274, ByShape.template127, [
       (EN.Certificate.SharedKeys.v14719,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 17), (blockIndex 275), ByShape.mark17, ByShape.mark275, ByShape.template127, [
       (EN.Certificate.SharedKeys.v14868,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 17), (blockIndex 276), ByShape.mark17, ByShape.mark276, ByShape.template127, [
       (EN.Certificate.SharedKeys.v14879,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove67)]⟩,
     ⟨(blockIndex 17), (blockIndex 277), ByShape.mark17, ByShape.mark277, ByShape.template127, [
       (EN.Certificate.SharedKeys.v14875,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove66)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives4352
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives4384


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 17), (blockIndex 278), ByShape.mark17, ByShape.mark278, ByShape.template127, [
      (EN.Certificate.SharedKeys.v14778,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove67)]⟩,
     ⟨(blockIndex 17), (blockIndex 279), ByShape.mark17, ByShape.mark279, ByShape.template127, [
       (EN.Certificate.SharedKeys.v14824,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove67)]⟩,
     ⟨(blockIndex 17), (blockIndex 280), ByShape.mark17, ByShape.mark280, ByShape.template127, [
       (EN.Certificate.SharedKeys.v14856,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove67)]⟩,
     ⟨(blockIndex 17), (blockIndex 281), ByShape.mark17, ByShape.mark281, ByShape.template128, [
       (EN.Certificate.SharedKeys.v14769,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove69)]⟩,
     ⟨(blockIndex 17), (blockIndex 282), ByShape.mark17, ByShape.mark282, ByShape.template128, [
       (EN.Certificate.SharedKeys.v14865,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove69)]⟩,
     ⟨(blockIndex 17), (blockIndex 283), ByShape.mark17, ByShape.mark283, ByShape.template128, [
       (EN.Certificate.SharedKeys.v14878,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove69)]⟩,
     ⟨(blockIndex 17), (blockIndex 284), ByShape.mark17, ByShape.mark284, ByShape.template128, [
       (EN.Certificate.SharedKeys.v14847,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove69)]⟩,
     ⟨(blockIndex 17), (blockIndex 285), ByShape.mark17, ByShape.mark285, ByShape.template128, [
       (EN.Certificate.SharedKeys.v14815,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove69)]⟩,
     ⟨(blockIndex 17), (blockIndex 286), ByShape.mark17, ByShape.mark286, ByShape.template128, [
       (EN.Certificate.SharedKeys.v14716,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove69)]⟩,
     ⟨(blockIndex 17), (blockIndex 287), ByShape.mark17, ByShape.mark287, ByShape.template128, [
       (EN.Certificate.SharedKeys.v14872,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove69)]⟩,
     ⟨(blockIndex 17), (blockIndex 288), ByShape.mark17, ByShape.mark288, ByShape.template128, [
       (EN.Certificate.SharedKeys.v14823,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove68)]⟩,
     ⟨(blockIndex 17), (blockIndex 289), ByShape.mark17, ByShape.mark289, ByShape.template128, [
       (EN.Certificate.SharedKeys.v14777,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove68)]⟩,
     ⟨(blockIndex 17), (blockIndex 290), ByShape.mark17, ByShape.mark290, ByShape.template128, [
       (EN.Certificate.SharedKeys.v14855,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove68)]⟩,
     ⟨(blockIndex 17), (blockIndex 291), ByShape.mark17, ByShape.mark291, ByShape.template129, [
       (EN.Certificate.SharedKeys.v15067,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 17), (blockIndex 292), ByShape.mark17, ByShape.mark292, ByShape.template129, [
       (EN.Certificate.SharedKeys.v15100,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 17), (blockIndex 293), ByShape.mark17, ByShape.mark293, ByShape.template129, [
       (EN.Certificate.SharedKeys.v15119,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 17), (blockIndex 294), ByShape.mark17, ByShape.mark294, ByShape.template129, [
       (EN.Certificate.SharedKeys.v14953,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 17), (blockIndex 295), ByShape.mark17, ByShape.mark295, ByShape.template129, [
       (EN.Certificate.SharedKeys.v15099,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 17), (blockIndex 296), ByShape.mark17, ByShape.mark296, ByShape.template129, [
       (EN.Certificate.SharedKeys.v15118,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 17), (blockIndex 297), ByShape.mark17, ByShape.mark297, ByShape.template129, [
       (EN.Certificate.SharedKeys.v14952,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 17), (blockIndex 298), ByShape.mark17, ByShape.mark298, ByShape.template129, [
       (EN.Certificate.SharedKeys.v15124,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 17), (blockIndex 299), ByShape.mark17, ByShape.mark299, ByShape.template129, [
       (EN.Certificate.SharedKeys.v15014,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 17), (blockIndex 300), ByShape.mark17, ByShape.mark300, ByShape.template129, [
       (EN.Certificate.SharedKeys.v15013,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 17), (blockIndex 301), ByShape.mark17, ByShape.mark301, ByShape.template129, [
       (EN.Certificate.SharedKeys.v15043,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 18), (blockIndex 18), ByShape.mark18, ByShape.mark18, ByShape.template130, [
       (EN.Certificate.SharedKeys.v16375,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove72),
       (EN.Certificate.SharedKeys.v24596,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove681)]⟩,
     ⟨(blockIndex 18), (blockIndex 19), ByShape.mark18, ByShape.mark19, ByShape.template132, [
       (EN.Certificate.SharedKeys.v05537,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 18), (blockIndex 20), ByShape.mark18, ByShape.mark20, ByShape.template133, [
       (EN.Certificate.SharedKeys.v16916,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove74),
       (EN.Certificate.SharedKeys.v24872,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove683)]⟩,
     ⟨(blockIndex 18), (blockIndex 21), ByShape.mark18, ByShape.mark21, ByShape.template132, [
       (EN.Certificate.SharedKeys.v05579,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 18), (blockIndex 22), ByShape.mark18, ByShape.mark22, ByShape.template133, [
       (EN.Certificate.SharedKeys.v16923,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove74),
       (EN.Certificate.SharedKeys.v24880,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove684)]⟩,
     ⟨(blockIndex 18), (blockIndex 23), ByShape.mark18, ByShape.mark23, ByShape.template132, [
       (EN.Certificate.SharedKeys.v05614,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 18), (blockIndex 24), ByShape.mark18, ByShape.mark24, ByShape.template133, [
       (EN.Certificate.SharedKeys.v16928,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove74),
       (EN.Certificate.SharedKeys.v24883,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove683)]⟩,
     ⟨(blockIndex 18), (blockIndex 25), ByShape.mark18, ByShape.mark25, ByShape.template132, [
       (EN.Certificate.SharedKeys.v05663,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives4384
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives4416


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 18), (blockIndex 26), ByShape.mark18, ByShape.mark26, ByShape.template133, [
      (EN.Certificate.SharedKeys.v16923,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove75),
      (EN.Certificate.SharedKeys.v24880,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove685)]⟩,
     ⟨(blockIndex 18), (blockIndex 27), ByShape.mark18, ByShape.mark27, ByShape.template132, [
       (EN.Certificate.SharedKeys.v05677,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 18), (blockIndex 28), ByShape.mark18, ByShape.mark28, ByShape.template133, [
       (EN.Certificate.SharedKeys.v16928,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove75),
       (EN.Certificate.SharedKeys.v24883,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove686)]⟩,
     ⟨(blockIndex 18), (blockIndex 29), ByShape.mark18, ByShape.mark29, ByShape.template133, [
       (EN.Certificate.SharedKeys.v16931,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove75),
       (EN.Certificate.SharedKeys.v24879,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove686)]⟩,
     ⟨(blockIndex 18), (blockIndex 30), ByShape.mark18, ByShape.mark30, ByShape.template132, [
       (EN.Certificate.SharedKeys.v05684,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 18), (blockIndex 31), ByShape.mark18, ByShape.mark31, ByShape.template133, [
       (EN.Certificate.SharedKeys.v16932,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove74),
       (EN.Certificate.SharedKeys.v24884,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove683)]⟩,
     ⟨(blockIndex 18), (blockIndex 32), ByShape.mark18, ByShape.mark32, ByShape.template134, [
       (EN.Certificate.SharedKeys.v17141,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove76),
       (EN.Certificate.SharedKeys.v24940,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove687)]⟩,
     ⟨(blockIndex 18), (blockIndex 33), ByShape.mark18, ByShape.mark33, ByShape.template134, [
       (EN.Certificate.SharedKeys.v17147,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove76),
       (EN.Certificate.SharedKeys.v24957,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove687)]⟩,
     ⟨(blockIndex 18), (blockIndex 34), ByShape.mark18, ByShape.mark34, ByShape.template134, [
       (EN.Certificate.SharedKeys.v17154,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove76),
       (EN.Certificate.SharedKeys.v24970,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove687)]⟩,
     ⟨(blockIndex 18), (blockIndex 35), ByShape.mark18, ByShape.mark35, ByShape.template134, [
       (EN.Certificate.SharedKeys.v17154,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove77),
       (EN.Certificate.SharedKeys.v24949,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove687)]⟩,
     ⟨(blockIndex 18), (blockIndex 36), ByShape.mark18, ByShape.mark36, ByShape.template134, [
       (EN.Certificate.SharedKeys.v17161,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove76),
       (EN.Certificate.SharedKeys.v24979,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove687)]⟩,
     ⟨(blockIndex 18), (blockIndex 37), ByShape.mark18, ByShape.mark37, ByShape.template134, [
       (EN.Certificate.SharedKeys.v17164,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove76),
       (EN.Certificate.SharedKeys.v24982,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove687)]⟩,
     ⟨(blockIndex 18), (blockIndex 38), ByShape.mark18, ByShape.mark38, ByShape.template134, [
       (EN.Certificate.SharedKeys.v17164,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove77),
       (EN.Certificate.SharedKeys.v24975,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove687)]⟩,
     ⟨(blockIndex 18), (blockIndex 39), ByShape.mark18, ByShape.mark39, ByShape.template134, [
       (EN.Certificate.SharedKeys.v17165,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove76),
       (EN.Certificate.SharedKeys.v24985,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove687)]⟩,
     ⟨(blockIndex 18), (blockIndex 40), ByShape.mark18, ByShape.mark40, ByShape.template135, [
       (EN.Certificate.SharedKeys.v05536,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 18), (blockIndex 41), ByShape.mark18, ByShape.mark41, ByShape.template136, [
       (EN.Certificate.SharedKeys.v16938,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove88),
       (EN.Certificate.SharedKeys.v24892,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove694)]⟩,
     ⟨(blockIndex 18), (blockIndex 42), ByShape.mark18, ByShape.mark42, ByShape.template135, [
       (EN.Certificate.SharedKeys.v05578,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 18), (blockIndex 43), ByShape.mark18, ByShape.mark43, ByShape.template136, [
       (EN.Certificate.SharedKeys.v16951,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove88),
       (EN.Certificate.SharedKeys.v24913,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove694)]⟩,
     ⟨(blockIndex 18), (blockIndex 44), ByShape.mark18, ByShape.mark44, ByShape.template135, [
       (EN.Certificate.SharedKeys.v05613,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 18), (blockIndex 45), ByShape.mark18, ByShape.mark45, ByShape.template136, [
       (EN.Certificate.SharedKeys.v16945,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove88),
       (EN.Certificate.SharedKeys.v24907,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove694)]⟩,
     ⟨(blockIndex 18), (blockIndex 46), ByShape.mark18, ByShape.mark46, ByShape.template135, [
       (EN.Certificate.SharedKeys.v05662,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 18), (blockIndex 47), ByShape.mark18, ByShape.mark47, ByShape.template136, [
       (EN.Certificate.SharedKeys.v16960,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove88),
       (EN.Certificate.SharedKeys.v24918,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove694)]⟩,
     ⟨(blockIndex 18), (blockIndex 48), ByShape.mark18, ByShape.mark48, ByShape.template135, [
       (EN.Certificate.SharedKeys.v05676,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 18), (blockIndex 49), ByShape.mark18, ByShape.mark49, ByShape.template136, [
       (EN.Certificate.SharedKeys.v16965,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove88),
       (EN.Certificate.SharedKeys.v24926,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove694)]⟩,
     ⟨(blockIndex 18), (blockIndex 50), ByShape.mark18, ByShape.mark50, ByShape.template135, [
       (EN.Certificate.SharedKeys.v05683,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 18), (blockIndex 51), ByShape.mark18, ByShape.mark51, ByShape.template136, [
       (EN.Certificate.SharedKeys.v16963,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove88),
       (EN.Certificate.SharedKeys.v24925,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove694)]⟩,
     ⟨(blockIndex 18), (blockIndex 52), ByShape.mark18, ByShape.mark52, ByShape.template136, [
       (EN.Certificate.SharedKeys.v16964,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove88),
       (EN.Certificate.SharedKeys.v24922,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove694)]⟩,
     ⟨(blockIndex 18), (blockIndex 53), ByShape.mark18, ByShape.mark53, ByShape.template137, [
       (EN.Certificate.SharedKeys.v17171,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove89),
       (EN.Certificate.SharedKeys.v24993,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove695)]⟩,
     ⟨(blockIndex 18), (blockIndex 54), ByShape.mark18, ByShape.mark54, ByShape.template137, [
       (EN.Certificate.SharedKeys.v17183,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove89),
       (EN.Certificate.SharedKeys.v25006,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove695)]⟩,
     ⟨(blockIndex 18), (blockIndex 55), ByShape.mark18, ByShape.mark55, ByShape.template137, [
       (EN.Certificate.SharedKeys.v17177,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove89),
       (EN.Certificate.SharedKeys.v25001,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove696)]⟩,
     ⟨(blockIndex 18), (blockIndex 56), ByShape.mark18, ByShape.mark56, ByShape.template137, [
       (EN.Certificate.SharedKeys.v17184,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove90),
       (EN.Certificate.SharedKeys.v24993,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove696)]⟩,
     ⟨(blockIndex 18), (blockIndex 57), ByShape.mark18, ByShape.mark57, ByShape.template137, [
       (EN.Certificate.SharedKeys.v17191,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove89),
       (EN.Certificate.SharedKeys.v25010,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove695)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives4416
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives4448


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 18), (blockIndex 58), ByShape.mark18, ByShape.mark58, ByShape.template137, [
      (EN.Certificate.SharedKeys.v17195,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove89),
      (EN.Certificate.SharedKeys.v25014,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove695)]⟩,
     ⟨(blockIndex 18), (blockIndex 59), ByShape.mark18, ByShape.mark59, ByShape.template137, [
       (EN.Certificate.SharedKeys.v17193,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove89),
       (EN.Certificate.SharedKeys.v25013,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove695)]⟩,
     ⟨(blockIndex 18), (blockIndex 60), ByShape.mark18, ByShape.mark60, ByShape.template137, [
       (EN.Certificate.SharedKeys.v17194,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove89),
       (EN.Certificate.SharedKeys.v25010,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove696)]⟩,
     ⟨(blockIndex 18), (blockIndex 61), ByShape.mark18, ByShape.mark61, ByShape.template138, [
       (EN.Certificate.SharedKeys.v18641,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove97),
       (EN.Certificate.SharedKeys.v27308,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove699)]⟩,
     ⟨(blockIndex 18), (blockIndex 62), ByShape.mark18, ByShape.mark62, ByShape.template138, [
       (EN.Certificate.SharedKeys.v18649,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove97),
       (EN.Certificate.SharedKeys.v27317,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove700)]⟩,
     ⟨(blockIndex 18), (blockIndex 63), ByShape.mark18, ByShape.mark63, ByShape.template138, [
       (EN.Certificate.SharedKeys.v18656,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove97),
       (EN.Certificate.SharedKeys.v27322,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove699)]⟩,
     ⟨(blockIndex 18), (blockIndex 64), ByShape.mark18, ByShape.mark64, ByShape.template138, [
       (EN.Certificate.SharedKeys.v18667,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove97),
       (EN.Certificate.SharedKeys.v27327,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove699)]⟩,
     ⟨(blockIndex 18), (blockIndex 65), ByShape.mark18, ByShape.mark65, ByShape.template138, [
       (EN.Certificate.SharedKeys.v18674,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove97),
       (EN.Certificate.SharedKeys.v27331,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove699)]⟩,
     ⟨(blockIndex 18), (blockIndex 66), ByShape.mark18, ByShape.mark66, ByShape.template138, [
       (EN.Certificate.SharedKeys.v18671,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove97),
       (EN.Certificate.SharedKeys.v27328,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove700)]⟩,
     ⟨(blockIndex 18), (blockIndex 67), ByShape.mark18, ByShape.mark67, ByShape.template138, [
       (EN.Certificate.SharedKeys.v18677,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove97),
       (EN.Certificate.SharedKeys.v27334,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove699)]⟩,
     ⟨(blockIndex 18), (blockIndex 68), ByShape.mark18, ByShape.mark68, ByShape.template138, [
       (EN.Certificate.SharedKeys.v18676,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove97),
       (EN.Certificate.SharedKeys.v27333,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove699)]⟩,
     ⟨(blockIndex 18), (blockIndex 69), ByShape.mark18, ByShape.mark69, ByShape.template139, [
       (EN.Certificate.SharedKeys.v18745,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove98),
       (EN.Certificate.SharedKeys.v27346,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove701)]⟩,
     ⟨(blockIndex 18), (blockIndex 70), ByShape.mark18, ByShape.mark70, ByShape.template139, [
       (EN.Certificate.SharedKeys.v18762,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove98),
       (EN.Certificate.SharedKeys.v27352,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove701)]⟩,
     ⟨(blockIndex 18), (blockIndex 71), ByShape.mark18, ByShape.mark71, ByShape.template139, [
       (EN.Certificate.SharedKeys.v18769,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove98),
       (EN.Certificate.SharedKeys.v27360,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove702)]⟩,
     ⟨(blockIndex 18), (blockIndex 72), ByShape.mark18, ByShape.mark72, ByShape.template139, [
       (EN.Certificate.SharedKeys.v18754,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove98),
       (EN.Certificate.SharedKeys.v27346,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove702)]⟩,
     ⟨(blockIndex 18), (blockIndex 73), ByShape.mark18, ByShape.mark73, ByShape.template139, [
       (EN.Certificate.SharedKeys.v18780,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove98),
       (EN.Certificate.SharedKeys.v27369,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove701)]⟩,
     ⟨(blockIndex 18), (blockIndex 74), ByShape.mark18, ByShape.mark74, ByShape.template139, [
       (EN.Certificate.SharedKeys.v18787,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove98),
       (EN.Certificate.SharedKeys.v27372,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove701)]⟩,
     ⟨(blockIndex 18), (blockIndex 75), ByShape.mark18, ByShape.mark75, ByShape.template139, [
       (EN.Certificate.SharedKeys.v18784,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove98),
       (EN.Certificate.SharedKeys.v27364,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove701)]⟩,
     ⟨(blockIndex 18), (blockIndex 76), ByShape.mark18, ByShape.mark76, ByShape.template139, [
       (EN.Certificate.SharedKeys.v18790,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove98),
       (EN.Certificate.SharedKeys.v27373,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove701)]⟩,
     ⟨(blockIndex 18), (blockIndex 77), ByShape.mark18, ByShape.mark77, ByShape.template139, [
       (EN.Certificate.SharedKeys.v18789,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove98),
       (EN.Certificate.SharedKeys.v27369,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove702)]⟩,
     ⟨(blockIndex 18), (blockIndex 78), ByShape.mark18, ByShape.mark78, ByShape.template140, [
       (EN.Certificate.SharedKeys.v05535,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 18), (blockIndex 79), ByShape.mark18, ByShape.mark79, ByShape.template141, [
       (EN.Certificate.SharedKeys.v18030,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove127),
       (EN.Certificate.SharedKeys.v27473,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove721)]⟩,
     ⟨(blockIndex 18), (blockIndex 80), ByShape.mark18, ByShape.mark80, ByShape.template140, [
       (EN.Certificate.SharedKeys.v05577,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 18), (blockIndex 81), ByShape.mark18, ByShape.mark81, ByShape.template141, [
       (EN.Certificate.SharedKeys.v18023,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove127),
       (EN.Certificate.SharedKeys.v27481,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove721)]⟩,
     ⟨(blockIndex 18), (blockIndex 82), ByShape.mark18, ByShape.mark82, ByShape.template140, [
       (EN.Certificate.SharedKeys.v05612,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 18), (blockIndex 83), ByShape.mark18, ByShape.mark83, ByShape.template141, [
       (EN.Certificate.SharedKeys.v18036,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove127),
       (EN.Certificate.SharedKeys.v27494,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove721)]⟩,
     ⟨(blockIndex 18), (blockIndex 84), ByShape.mark18, ByShape.mark84, ByShape.template140, [
       (EN.Certificate.SharedKeys.v05661,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 18), (blockIndex 85), ByShape.mark18, ByShape.mark85, ByShape.template141, [
       (EN.Certificate.SharedKeys.v18047,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove127),
       (EN.Certificate.SharedKeys.v27499,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove721)]⟩,
     ⟨(blockIndex 18), (blockIndex 86), ByShape.mark18, ByShape.mark86, ByShape.template140, [
       (EN.Certificate.SharedKeys.v05675,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 18), (blockIndex 87), ByShape.mark18, ByShape.mark87, ByShape.template141, [
       (EN.Certificate.SharedKeys.v18048,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove127),
       (EN.Certificate.SharedKeys.v27503,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove721)]⟩,
     ⟨(blockIndex 18), (blockIndex 88), ByShape.mark18, ByShape.mark88, ByShape.template140, [
       (EN.Certificate.SharedKeys.v05682,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 18), (blockIndex 89), ByShape.mark18, ByShape.mark89, ByShape.template141, [
       (EN.Certificate.SharedKeys.v18045,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove127),
       (EN.Certificate.SharedKeys.v27509,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove721)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives4448
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives4480


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 18), (blockIndex 90), ByShape.mark18, ByShape.mark90, ByShape.template141, [
      (EN.Certificate.SharedKeys.v18046,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove127),
      (EN.Certificate.SharedKeys.v27506,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove721)]⟩,
     ⟨(blockIndex 18), (blockIndex 91), ByShape.mark18, ByShape.mark91, ByShape.template142, [
       (EN.Certificate.SharedKeys.v18259,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove128),
       (EN.Certificate.SharedKeys.v27564,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove722)]⟩,
     ⟨(blockIndex 18), (blockIndex 92), ByShape.mark18, ByShape.mark92, ByShape.template142, [
       (EN.Certificate.SharedKeys.v18257,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove129),
       (EN.Certificate.SharedKeys.v27581,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove722)]⟩,
     ⟨(blockIndex 18), (blockIndex 93), ByShape.mark18, ByShape.mark93, ByShape.template142, [
       (EN.Certificate.SharedKeys.v18264,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove129),
       (EN.Certificate.SharedKeys.v27594,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove722)]⟩,
     ⟨(blockIndex 18), (blockIndex 94), ByShape.mark18, ByShape.mark94, ByShape.template142, [
       (EN.Certificate.SharedKeys.v18266,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove128),
       (EN.Certificate.SharedKeys.v27573,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove722)]⟩,
     ⟨(blockIndex 18), (blockIndex 95), ByShape.mark18, ByShape.mark95, ByShape.template142, [
       (EN.Certificate.SharedKeys.v18273,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove128),
       (EN.Certificate.SharedKeys.v27599,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove722)]⟩,
     ⟨(blockIndex 18), (blockIndex 96), ByShape.mark18, ByShape.mark96, ByShape.template142, [
       (EN.Certificate.SharedKeys.v18274,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove129),
       (EN.Certificate.SharedKeys.v27603,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove722)]⟩,
     ⟨(blockIndex 18), (blockIndex 97), ByShape.mark18, ByShape.mark97, ByShape.template142, [
       (EN.Certificate.SharedKeys.v18271,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove129),
       (EN.Certificate.SharedKeys.v27609,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove722)]⟩,
     ⟨(blockIndex 18), (blockIndex 98), ByShape.mark18, ByShape.mark98, ByShape.template142, [
       (EN.Certificate.SharedKeys.v18272,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove129),
       (EN.Certificate.SharedKeys.v27606,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove722)]⟩,
     ⟨(blockIndex 18), (blockIndex 99), ByShape.mark18, ByShape.mark99, ByShape.template143, [
       (EN.Certificate.SharedKeys.v18992,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove134),
       (EN.Certificate.SharedKeys.v27787,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove726)]⟩,
     ⟨(blockIndex 18), (blockIndex 100), ByShape.mark18, ByShape.mark100, ByShape.template143, [
       (EN.Certificate.SharedKeys.v18998,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove134),
       (EN.Certificate.SharedKeys.v27796,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove725)]⟩,
     ⟨(blockIndex 18), (blockIndex 101), ByShape.mark18, ByShape.mark101, ByShape.template143, [
       (EN.Certificate.SharedKeys.v19003,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove134),
       (EN.Certificate.SharedKeys.v27808,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove725)]⟩,
     ⟨(blockIndex 18), (blockIndex 102), ByShape.mark18, ByShape.mark102, ByShape.template143, [
       (EN.Certificate.SharedKeys.v19011,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove134),
       (EN.Certificate.SharedKeys.v27802,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove726)]⟩,
     ⟨(blockIndex 18), (blockIndex 103), ByShape.mark18, ByShape.mark103, ByShape.template143, [
       (EN.Certificate.SharedKeys.v19014,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove134),
       (EN.Certificate.SharedKeys.v27807,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove726)]⟩,
     ⟨(blockIndex 18), (blockIndex 104), ByShape.mark18, ByShape.mark104, ByShape.template143, [
       (EN.Certificate.SharedKeys.v19012,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove135),
       (EN.Certificate.SharedKeys.v27795,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove726)]⟩,
     ⟨(blockIndex 18), (blockIndex 105), ByShape.mark18, ByShape.mark105, ByShape.template143, [
       (EN.Certificate.SharedKeys.v19015,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove134),
       (EN.Certificate.SharedKeys.v27811,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove726)]⟩,
     ⟨(blockIndex 18), (blockIndex 106), ByShape.mark18, ByShape.mark106, ByShape.template143, [
       (EN.Certificate.SharedKeys.v19016,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove134),
       (EN.Certificate.SharedKeys.v27810,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove726)]⟩,
     ⟨(blockIndex 18), (blockIndex 107), ByShape.mark18, ByShape.mark107, ByShape.template160, [
       (EN.Certificate.SharedKeys.v19152,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove136),
       (EN.Certificate.SharedKeys.v27878,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove727)]⟩,
     ⟨(blockIndex 18), (blockIndex 108), ByShape.mark18, ByShape.mark108, ByShape.template160, [
       (EN.Certificate.SharedKeys.v19161,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove136),
       (EN.Certificate.SharedKeys.v27897,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove727)]⟩,
     ⟨(blockIndex 18), (blockIndex 109), ByShape.mark18, ByShape.mark109, ByShape.template160, [
       (EN.Certificate.SharedKeys.v19176,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove136),
       (EN.Certificate.SharedKeys.v27912,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove727)]⟩,
     ⟨(blockIndex 18), (blockIndex 110), ByShape.mark18, ByShape.mark110, ByShape.template160, [
       (EN.Certificate.SharedKeys.v19169,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove136),
       (EN.Certificate.SharedKeys.v27888,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove727)]⟩,
     ⟨(blockIndex 18), (blockIndex 111), ByShape.mark18, ByShape.mark111, ByShape.template160, [
       (EN.Certificate.SharedKeys.v19191,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove136),
       (EN.Certificate.SharedKeys.v27923,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove727)]⟩,
     ⟨(blockIndex 18), (blockIndex 112), ByShape.mark18, ByShape.mark112, ByShape.template160, [
       (EN.Certificate.SharedKeys.v19194,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove136),
       (EN.Certificate.SharedKeys.v27927,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove727)]⟩,
     ⟨(blockIndex 18), (blockIndex 113), ByShape.mark18, ByShape.mark113, ByShape.template160, [
       (EN.Certificate.SharedKeys.v19187,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove136),
       (EN.Certificate.SharedKeys.v27918,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove727)]⟩,
     ⟨(blockIndex 18), (blockIndex 114), ByShape.mark18, ByShape.mark114, ByShape.template160, [
       (EN.Certificate.SharedKeys.v19197,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove136),
       (EN.Certificate.SharedKeys.v27933,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove727)]⟩,
     ⟨(blockIndex 18), (blockIndex 115), ByShape.mark18, ByShape.mark115, ByShape.template160, [
       (EN.Certificate.SharedKeys.v19196,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove136),
       (EN.Certificate.SharedKeys.v27930,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove727)]⟩,
     ⟨(blockIndex 18), (blockIndex 116), ByShape.mark18, ByShape.mark116, ByShape.template161, [
       (EN.Certificate.SharedKeys.v22187,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove167),
       (EN.Certificate.SharedKeys.v28542,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove764)]⟩,
     ⟨(blockIndex 18), (blockIndex 117), ByShape.mark18, ByShape.mark117, ByShape.template161, [
       (EN.Certificate.SharedKeys.v22195,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove167),
       (EN.Certificate.SharedKeys.v28551,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove764)]⟩,
     ⟨(blockIndex 18), (blockIndex 118), ByShape.mark18, ByShape.mark118, ByShape.template161, [
       (EN.Certificate.SharedKeys.v22202,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove167),
       (EN.Certificate.SharedKeys.v28559,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove764)]⟩,
     ⟨(blockIndex 18), (blockIndex 119), ByShape.mark18, ByShape.mark119, ByShape.template161, [
       (EN.Certificate.SharedKeys.v22213,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove167),
       (EN.Certificate.SharedKeys.v28584,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove764)]⟩,
     ⟨(blockIndex 18), (blockIndex 120), ByShape.mark18, ByShape.mark120, ByShape.template161, [
       (EN.Certificate.SharedKeys.v22217,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove167),
       (EN.Certificate.SharedKeys.v28586,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove764)]⟩,
     ⟨(blockIndex 18), (blockIndex 121), ByShape.mark18, ByShape.mark121, ByShape.template161, [
       (EN.Certificate.SharedKeys.v22220,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove167),
       (EN.Certificate.SharedKeys.v28587,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove764)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives4480
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives4512


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 18), (blockIndex 122), ByShape.mark18, ByShape.mark122, ByShape.template161, [
      (EN.Certificate.SharedKeys.v22221,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove167),
      (EN.Certificate.SharedKeys.v28572,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove764)]⟩,
     ⟨(blockIndex 18), (blockIndex 123), ByShape.mark18, ByShape.mark123, ByShape.template161, [
       (EN.Certificate.SharedKeys.v22222,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove167),
       (EN.Certificate.SharedKeys.v28577,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove764)]⟩,
     ⟨(blockIndex 18), (blockIndex 124), ByShape.mark18, ByShape.mark124, ByShape.template162, [
       (EN.Certificate.SharedKeys.v22363,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove168),
       (EN.Certificate.SharedKeys.v28608,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove765)]⟩,
     ⟨(blockIndex 18), (blockIndex 125), ByShape.mark18, ByShape.mark125, ByShape.template162, [
       (EN.Certificate.SharedKeys.v22371,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove168),
       (EN.Certificate.SharedKeys.v28617,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove765)]⟩,
     ⟨(blockIndex 18), (blockIndex 126), ByShape.mark18, ByShape.mark126, ByShape.template162, [
       (EN.Certificate.SharedKeys.v22378,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove168),
       (EN.Certificate.SharedKeys.v28625,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove765)]⟩,
     ⟨(blockIndex 18), (blockIndex 127), ByShape.mark18, ByShape.mark127, ByShape.template162, [
       (EN.Certificate.SharedKeys.v22372,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove169),
       (EN.Certificate.SharedKeys.v28598,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove765)]⟩,
     ⟨(blockIndex 18), (blockIndex 128), ByShape.mark18, ByShape.mark128, ByShape.template162, [
       (EN.Certificate.SharedKeys.v22387,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove168),
       (EN.Certificate.SharedKeys.v28650,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove765)]⟩,
     ⟨(blockIndex 18), (blockIndex 129), ByShape.mark18, ByShape.mark129, ByShape.template162, [
       (EN.Certificate.SharedKeys.v22390,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove168),
       (EN.Certificate.SharedKeys.v28652,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove765)]⟩,
     ⟨(blockIndex 18), (blockIndex 130), ByShape.mark18, ByShape.mark130, ByShape.template162, [
       (EN.Certificate.SharedKeys.v22392,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove168),
       (EN.Certificate.SharedKeys.v28653,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove765)]⟩,
     ⟨(blockIndex 18), (blockIndex 131), ByShape.mark18, ByShape.mark131, ByShape.template162, [
       (EN.Certificate.SharedKeys.v22393,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove168),
       (EN.Certificate.SharedKeys.v28638,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove765)]⟩,
     ⟨(blockIndex 18), (blockIndex 132), ByShape.mark18, ByShape.mark132, ByShape.template162, [
       (EN.Certificate.SharedKeys.v22394,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove168),
       (EN.Certificate.SharedKeys.v28643,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove765)]⟩,
     ⟨(blockIndex 18), (blockIndex 133), ByShape.mark18, ByShape.mark133, ByShape.template174, [
       (EN.Certificate.SharedKeys.v22923,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove178),
       (EN.Certificate.SharedKeys.v29213,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove769)]⟩,
     ⟨(blockIndex 18), (blockIndex 134), ByShape.mark18, ByShape.mark134, ByShape.template174, [
       (EN.Certificate.SharedKeys.v22930,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove178),
       (EN.Certificate.SharedKeys.v29223,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove769)]⟩,
     ⟨(blockIndex 18), (blockIndex 135), ByShape.mark18, ByShape.mark135, ByShape.template174, [
       (EN.Certificate.SharedKeys.v22936,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove178),
       (EN.Certificate.SharedKeys.v29232,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove769)]⟩,
     ⟨(blockIndex 18), (blockIndex 136), ByShape.mark18, ByShape.mark136, ByShape.template174, [
       (EN.Certificate.SharedKeys.v22946,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove178),
       (EN.Certificate.SharedKeys.v29265,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove769)]⟩,
     ⟨(blockIndex 18), (blockIndex 137), ByShape.mark18, ByShape.mark137, ByShape.template174, [
       (EN.Certificate.SharedKeys.v22950,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove178),
       (EN.Certificate.SharedKeys.v29267,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove769)]⟩,
     ⟨(blockIndex 18), (blockIndex 138), ByShape.mark18, ByShape.mark138, ByShape.template174, [
       (EN.Certificate.SharedKeys.v22947,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove179),
       (EN.Certificate.SharedKeys.v29247,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove769)]⟩,
     ⟨(blockIndex 18), (blockIndex 139), ByShape.mark18, ByShape.mark139, ByShape.template174, [
       (EN.Certificate.SharedKeys.v22953,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove178),
       (EN.Certificate.SharedKeys.v29268,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove769)]⟩,
     ⟨(blockIndex 18), (blockIndex 140), ByShape.mark18, ByShape.mark140, ByShape.template174, [
       (EN.Certificate.SharedKeys.v22952,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove178),
       (EN.Certificate.SharedKeys.v29253,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove769)]⟩,
     ⟨(blockIndex 18), (blockIndex 141), ByShape.mark18, ByShape.mark141, ByShape.template174, [
       (EN.Certificate.SharedKeys.v22954,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove178),
       (EN.Certificate.SharedKeys.v29258,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove769)]⟩,
     ⟨(blockIndex 18), (blockIndex 142), ByShape.mark18, ByShape.mark142, ByShape.template175, [
       (EN.Certificate.SharedKeys.v23020,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove180),
       (EN.Certificate.SharedKeys.v29291,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove770)]⟩,
     ⟨(blockIndex 18), (blockIndex 143), ByShape.mark18, ByShape.mark143, ByShape.template175, [
       (EN.Certificate.SharedKeys.v23039,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove180),
       (EN.Certificate.SharedKeys.v29301,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove770)]⟩,
     ⟨(blockIndex 18), (blockIndex 144), ByShape.mark18, ByShape.mark144, ByShape.template175, [
       (EN.Certificate.SharedKeys.v23047,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove180),
       (EN.Certificate.SharedKeys.v29310,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove770)]⟩,
     ⟨(blockIndex 18), (blockIndex 145), ByShape.mark18, ByShape.mark145, ByShape.template175, [
       (EN.Certificate.SharedKeys.v23030,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove180),
       (EN.Certificate.SharedKeys.v29280,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove770)]⟩,
     ⟨(blockIndex 18), (blockIndex 146), ByShape.mark18, ByShape.mark146, ByShape.template175, [
       (EN.Certificate.SharedKeys.v23065,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove180),
       (EN.Certificate.SharedKeys.v29343,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove770)]⟩,
     ⟨(blockIndex 18), (blockIndex 147), ByShape.mark18, ByShape.mark147, ByShape.template175, [
       (EN.Certificate.SharedKeys.v23069,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove180),
       (EN.Certificate.SharedKeys.v29345,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove770)]⟩,
     ⟨(blockIndex 18), (blockIndex 148), ByShape.mark18, ByShape.mark148, ByShape.template175, [
       (EN.Certificate.SharedKeys.v23060,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove180),
       (EN.Certificate.SharedKeys.v29325,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove770)]⟩,
     ⟨(blockIndex 18), (blockIndex 149), ByShape.mark18, ByShape.mark149, ByShape.template175, [
       (EN.Certificate.SharedKeys.v23075,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove180),
       (EN.Certificate.SharedKeys.v29346,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove770)]⟩,
     ⟨(blockIndex 18), (blockIndex 150), ByShape.mark18, ByShape.mark150, ByShape.template175, [
       (EN.Certificate.SharedKeys.v23072,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove180),
       (EN.Certificate.SharedKeys.v29331,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove770)]⟩,
     ⟨(blockIndex 18), (blockIndex 151), ByShape.mark18, ByShape.mark151, ByShape.template175, [
       (EN.Certificate.SharedKeys.v23074,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove180),
       (EN.Certificate.SharedKeys.v29336,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove770)]⟩,
     ⟨(blockIndex 18), (blockIndex 152), ByShape.mark18, ByShape.mark152, ByShape.template176, [
       (EN.Certificate.SharedKeys.v05534,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 18), (blockIndex 153), ByShape.mark18, ByShape.mark153, ByShape.template177, [
       (EN.Certificate.SharedKeys.v18097,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove245),
       (EN.Certificate.SharedKeys.v27617,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove838)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives4512
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives4544


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 18), (blockIndex 154), ByShape.mark18, ByShape.mark154, ByShape.template176, [
      (EN.Certificate.SharedKeys.v05576,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 18), (blockIndex 155), ByShape.mark18, ByShape.mark155, ByShape.template177, [
       (EN.Certificate.SharedKeys.v18103,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove245),
       (EN.Certificate.SharedKeys.v27624,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove838)]⟩,
     ⟨(blockIndex 18), (blockIndex 156), ByShape.mark18, ByShape.mark156, ByShape.template176, [
       (EN.Certificate.SharedKeys.v05611,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 18), (blockIndex 157), ByShape.mark18, ByShape.mark157, ByShape.template177, [
       (EN.Certificate.SharedKeys.v18090,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove245),
       (EN.Certificate.SharedKeys.v27615,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove839)]⟩,
     ⟨(blockIndex 18), (blockIndex 158), ByShape.mark18, ByShape.mark158, ByShape.template176, [
       (EN.Certificate.SharedKeys.v05660,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 18), (blockIndex 159), ByShape.mark18, ByShape.mark159, ByShape.template177, [
       (EN.Certificate.SharedKeys.v18117,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove245),
       (EN.Certificate.SharedKeys.v27627,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove839)]⟩,
     ⟨(blockIndex 18), (blockIndex 160), ByShape.mark18, ByShape.mark160, ByShape.template176, [
       (EN.Certificate.SharedKeys.v05674,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 18), (blockIndex 161), ByShape.mark18, ByShape.mark161, ByShape.template177, [
       (EN.Certificate.SharedKeys.v18112,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove245),
       (EN.Certificate.SharedKeys.v27633,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove839)]⟩,
     ⟨(blockIndex 18), (blockIndex 162), ByShape.mark18, ByShape.mark162, ByShape.template176, [
       (EN.Certificate.SharedKeys.v05681,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 18), (blockIndex 163), ByShape.mark18, ByShape.mark163, ByShape.template177, [
       (EN.Certificate.SharedKeys.v18118,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove245),
       (EN.Certificate.SharedKeys.v27631,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove839)]⟩,
     ⟨(blockIndex 18), (blockIndex 164), ByShape.mark18, ByShape.mark164, ByShape.template177, [
       (EN.Certificate.SharedKeys.v18115,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove245),
       (EN.Certificate.SharedKeys.v27629,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove838)]⟩,
     ⟨(blockIndex 18), (blockIndex 165), ByShape.mark18, ByShape.mark165, ByShape.template178, [
       (EN.Certificate.SharedKeys.v18314,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove246),
       (EN.Certificate.SharedKeys.v27652,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove840)]⟩,
     ⟨(blockIndex 18), (blockIndex 166), ByShape.mark18, ByShape.mark166, ByShape.template178, [
       (EN.Certificate.SharedKeys.v18321,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove246),
       (EN.Certificate.SharedKeys.v27667,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove840)]⟩,
     ⟨(blockIndex 18), (blockIndex 167), ByShape.mark18, ByShape.mark167, ByShape.template178, [
       (EN.Certificate.SharedKeys.v18306,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove246),
       (EN.Certificate.SharedKeys.v27660,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove840)]⟩,
     ⟨(blockIndex 18), (blockIndex 168), ByShape.mark18, ByShape.mark168, ByShape.template178, [
       (EN.Certificate.SharedKeys.v18327,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove246),
       (EN.Certificate.SharedKeys.v27643,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove840)]⟩,
     ⟨(blockIndex 18), (blockIndex 169), ByShape.mark18, ByShape.mark169, ByShape.template178, [
       (EN.Certificate.SharedKeys.v18341,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove246),
       (EN.Certificate.SharedKeys.v27685,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove840)]⟩,
     ⟨(blockIndex 18), (blockIndex 170), ByShape.mark18, ByShape.mark170, ByShape.template178, [
       (EN.Certificate.SharedKeys.v18336,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove246),
       (EN.Certificate.SharedKeys.v27688,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove840)]⟩,
     ⟨(blockIndex 18), (blockIndex 171), ByShape.mark18, ByShape.mark171, ByShape.template178, [
       (EN.Certificate.SharedKeys.v18342,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove246),
       (EN.Certificate.SharedKeys.v27687,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove840)]⟩,
     ⟨(blockIndex 18), (blockIndex 172), ByShape.mark18, ByShape.mark172, ByShape.template178, [
       (EN.Certificate.SharedKeys.v18339,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove246),
       (EN.Certificate.SharedKeys.v27678,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove840)]⟩,
     ⟨(blockIndex 18), (blockIndex 173), ByShape.mark18, ByShape.mark173, ByShape.template179, [
       (EN.Certificate.SharedKeys.v22231,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove250),
       (EN.Certificate.SharedKeys.v28662,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove847)]⟩,
     ⟨(blockIndex 18), (blockIndex 174), ByShape.mark18, ByShape.mark174, ByShape.template179, [
       (EN.Certificate.SharedKeys.v22246,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove250),
       (EN.Certificate.SharedKeys.v28679,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove847)]⟩,
     ⟨(blockIndex 18), (blockIndex 175), ByShape.mark18, ByShape.mark175, ByShape.template179, [
       (EN.Certificate.SharedKeys.v22239,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove250),
       (EN.Certificate.SharedKeys.v28671,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove847)]⟩,
     ⟨(blockIndex 18), (blockIndex 176), ByShape.mark18, ByShape.mark176, ByShape.template179, [
       (EN.Certificate.SharedKeys.v22257,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove250),
       (EN.Certificate.SharedKeys.v28704,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove847)]⟩,
     ⟨(blockIndex 18), (blockIndex 177), ByShape.mark18, ByShape.mark177, ByShape.template179, [
       (EN.Certificate.SharedKeys.v22262,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove250),
       (EN.Certificate.SharedKeys.v28707,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove847)]⟩,
     ⟨(blockIndex 18), (blockIndex 178), ByShape.mark18, ByShape.mark178, ByShape.template179, [
       (EN.Certificate.SharedKeys.v22263,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove250),
       (EN.Certificate.SharedKeys.v28692,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove847)]⟩,
     ⟨(blockIndex 18), (blockIndex 179), ByShape.mark18, ByShape.mark179, ByShape.template179, [
       (EN.Certificate.SharedKeys.v22261,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove250),
       (EN.Certificate.SharedKeys.v28706,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove847)]⟩,
     ⟨(blockIndex 18), (blockIndex 180), ByShape.mark18, ByShape.mark180, ByShape.template179, [
       (EN.Certificate.SharedKeys.v22264,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove250),
       (EN.Certificate.SharedKeys.v28697,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove847)]⟩,
     ⟨(blockIndex 18), (blockIndex 181), ByShape.mark18, ByShape.mark181, ByShape.template180, [
       (EN.Certificate.SharedKeys.v22401,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove251),
       (EN.Certificate.SharedKeys.v28728,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove848)]⟩,
     ⟨(blockIndex 18), (blockIndex 182), ByShape.mark18, ByShape.mark182, ByShape.template180, [
       (EN.Certificate.SharedKeys.v22416,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove251),
       (EN.Certificate.SharedKeys.v28745,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove848)]⟩,
     ⟨(blockIndex 18), (blockIndex 183), ByShape.mark18, ByShape.mark183, ByShape.template180, [
       (EN.Certificate.SharedKeys.v22409,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove251),
       (EN.Certificate.SharedKeys.v28737,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove848)]⟩,
     ⟨(blockIndex 18), (blockIndex 184), ByShape.mark18, ByShape.mark184, ByShape.template180, [
       (EN.Certificate.SharedKeys.v22409,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove252),
       (EN.Certificate.SharedKeys.v28718,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove848)]⟩,
     ⟨(blockIndex 18), (blockIndex 185), ByShape.mark18, ByShape.mark185, ByShape.template180, [
       (EN.Certificate.SharedKeys.v22425,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove251),
       (EN.Certificate.SharedKeys.v28770,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove848)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives4544
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives4576


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 18), (blockIndex 186), ByShape.mark18, ByShape.mark186, ByShape.template180, [
      (EN.Certificate.SharedKeys.v22429,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove251),
      (EN.Certificate.SharedKeys.v28773,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove848)]⟩,
     ⟨(blockIndex 18), (blockIndex 187), ByShape.mark18, ByShape.mark187, ByShape.template180, [
       (EN.Certificate.SharedKeys.v22429,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove252),
       (EN.Certificate.SharedKeys.v28758,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove848)]⟩,
     ⟨(blockIndex 18), (blockIndex 188), ByShape.mark18, ByShape.mark188, ByShape.template180, [
       (EN.Certificate.SharedKeys.v22428,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove251),
       (EN.Certificate.SharedKeys.v28772,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove848)]⟩,
     ⟨(blockIndex 18), (blockIndex 189), ByShape.mark18, ByShape.mark189, ByShape.template180, [
       (EN.Certificate.SharedKeys.v22430,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove251),
       (EN.Certificate.SharedKeys.v28763,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove848)]⟩,
     ⟨(blockIndex 18), (blockIndex 190), ByShape.mark18, ByShape.mark190, ByShape.template181, [
       (EN.Certificate.SharedKeys.v19112,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove283),
       (EN.Certificate.SharedKeys.v27942,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove880)]⟩,
     ⟨(blockIndex 18), (blockIndex 191), ByShape.mark18, ByShape.mark191, ByShape.template181, [
       (EN.Certificate.SharedKeys.v19119,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove283),
       (EN.Certificate.SharedKeys.v27950,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove880)]⟩,
     ⟨(blockIndex 18), (blockIndex 192), ByShape.mark18, ByShape.mark192, ByShape.template181, [
       (EN.Certificate.SharedKeys.v19104,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove283),
       (EN.Certificate.SharedKeys.v27940,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove881)]⟩,
     ⟨(blockIndex 18), (blockIndex 193), ByShape.mark18, ByShape.mark193, ByShape.template181, [
       (EN.Certificate.SharedKeys.v19130,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove283),
       (EN.Certificate.SharedKeys.v27957,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove881)]⟩,
     ⟨(blockIndex 18), (blockIndex 194), ByShape.mark18, ByShape.mark194, ByShape.template181, [
       (EN.Certificate.SharedKeys.v19138,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove283),
       (EN.Certificate.SharedKeys.v27963,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove881)]⟩,
     ⟨(blockIndex 18), (blockIndex 195), ByShape.mark18, ByShape.mark195, ByShape.template181, [
       (EN.Certificate.SharedKeys.v19137,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove283),
       (EN.Certificate.SharedKeys.v27961,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove881)]⟩,
     ⟨(blockIndex 18), (blockIndex 196), ByShape.mark18, ByShape.mark196, ByShape.template181, [
       (EN.Certificate.SharedKeys.v19134,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove283),
       (EN.Certificate.SharedKeys.v27954,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove881)]⟩,
     ⟨(blockIndex 18), (blockIndex 197), ByShape.mark18, ByShape.mark197, ByShape.template181, [
       (EN.Certificate.SharedKeys.v19139,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove283),
       (EN.Certificate.SharedKeys.v27959,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove880)]⟩,
     ⟨(blockIndex 18), (blockIndex 198), ByShape.mark18, ByShape.mark198, ByShape.template182, [
       (EN.Certificate.SharedKeys.v19272,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove284),
       (EN.Certificate.SharedKeys.v27984,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove882)]⟩,
     ⟨(blockIndex 18), (blockIndex 199), ByShape.mark18, ByShape.mark199, ByShape.template182, [
       (EN.Certificate.SharedKeys.v19278,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove284),
       (EN.Certificate.SharedKeys.v28001,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove882)]⟩,
     ⟨(blockIndex 18), (blockIndex 200), ByShape.mark18, ByShape.mark200, ByShape.template182, [
       (EN.Certificate.SharedKeys.v19264,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove284),
       (EN.Certificate.SharedKeys.v27993,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove882)]⟩,
     ⟨(blockIndex 18), (blockIndex 201), ByShape.mark18, ByShape.mark201, ByShape.template182, [
       (EN.Certificate.SharedKeys.v19272,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove285),
       (EN.Certificate.SharedKeys.v27974,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove882)]⟩,
     ⟨(blockIndex 18), (blockIndex 202), ByShape.mark18, ByShape.mark202, ByShape.template182, [
       (EN.Certificate.SharedKeys.v19286,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove284),
       (EN.Certificate.SharedKeys.v28026,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove882)]⟩,
     ⟨(blockIndex 18), (blockIndex 203), ByShape.mark18, ByShape.mark203, ByShape.template182, [
       (EN.Certificate.SharedKeys.v19290,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove284),
       (EN.Certificate.SharedKeys.v28029,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove882)]⟩,
     ⟨(blockIndex 18), (blockIndex 204), ByShape.mark18, ByShape.mark204, ByShape.template182, [
       (EN.Certificate.SharedKeys.v19289,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove284),
       (EN.Certificate.SharedKeys.v28028,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove882)]⟩,
     ⟨(blockIndex 18), (blockIndex 205), ByShape.mark18, ByShape.mark205, ByShape.template182, [
       (EN.Certificate.SharedKeys.v19286,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove285),
       (EN.Certificate.SharedKeys.v28014,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove882)]⟩,
     ⟨(blockIndex 18), (blockIndex 206), ByShape.mark18, ByShape.mark206, ByShape.template182, [
       (EN.Certificate.SharedKeys.v19290,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove285),
       (EN.Certificate.SharedKeys.v28019,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove882)]⟩,
     ⟨(blockIndex 18), (blockIndex 207), ByShape.mark18, ByShape.mark207, ByShape.template183, [
       (EN.Certificate.SharedKeys.v22961,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove288),
       (EN.Certificate.SharedKeys.v29356,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove889)]⟩,
     ⟨(blockIndex 18), (blockIndex 208), ByShape.mark18, ByShape.mark208, ByShape.template183, [
       (EN.Certificate.SharedKeys.v22978,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove288),
       (EN.Certificate.SharedKeys.v29375,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove889)]⟩,
     ⟨(blockIndex 18), (blockIndex 209), ByShape.mark18, ByShape.mark209, ByShape.template183, [
       (EN.Certificate.SharedKeys.v22970,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove288),
       (EN.Certificate.SharedKeys.v29366,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove889)]⟩,
     ⟨(blockIndex 18), (blockIndex 210), ByShape.mark18, ByShape.mark210, ByShape.template183, [
       (EN.Certificate.SharedKeys.v22991,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove288),
       (EN.Certificate.SharedKeys.v29408,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove889)]⟩,
     ⟨(blockIndex 18), (blockIndex 211), ByShape.mark18, ByShape.mark211, ByShape.template183, [
       (EN.Certificate.SharedKeys.v23002,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove288),
       (EN.Certificate.SharedKeys.v29411,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove889)]⟩,
     ⟨(blockIndex 18), (blockIndex 212), ByShape.mark18, ByShape.mark212, ByShape.template183, [
       (EN.Certificate.SharedKeys.v23001,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove288),
       (EN.Certificate.SharedKeys.v29396,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove889)]⟩,
     ⟨(blockIndex 18), (blockIndex 213), ByShape.mark18, ByShape.mark213, ByShape.template183, [
       (EN.Certificate.SharedKeys.v23000,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove288),
       (EN.Certificate.SharedKeys.v29410,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove889)]⟩,
     ⟨(blockIndex 18), (blockIndex 214), ByShape.mark18, ByShape.mark214, ByShape.template183, [
       (EN.Certificate.SharedKeys.v22996,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove288),
       (EN.Certificate.SharedKeys.v29390,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove889)]⟩,
     ⟨(blockIndex 18), (blockIndex 215), ByShape.mark18, ByShape.mark215, ByShape.template183, [
       (EN.Certificate.SharedKeys.v23003,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove288),
       (EN.Certificate.SharedKeys.v29401,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove889)]⟩,
     ⟨(blockIndex 18), (blockIndex 216), ByShape.mark18, ByShape.mark216, ByShape.template184, [
       (EN.Certificate.SharedKeys.v23083,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove289),
       (EN.Certificate.SharedKeys.v29434,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove890)]⟩,
     ⟨(blockIndex 18), (blockIndex 217), ByShape.mark18, ByShape.mark217, ByShape.template184, [
       (EN.Certificate.SharedKeys.v23097,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove289),
       (EN.Certificate.SharedKeys.v29453,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove890)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives4576
end
end

section
section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives4608


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 18), (blockIndex 218), ByShape.mark18, ByShape.mark218, ByShape.template184, [
      (EN.Certificate.SharedKeys.v23091,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove289),
      (EN.Certificate.SharedKeys.v29444,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove890)]⟩,
     ⟨(blockIndex 18), (blockIndex 219), ByShape.mark18, ByShape.mark219, ByShape.template184, [
       (EN.Certificate.SharedKeys.v23083,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove290),
       (EN.Certificate.SharedKeys.v29423,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove890)]⟩,
     ⟨(blockIndex 18), (blockIndex 220), ByShape.mark18, ByShape.mark220, ByShape.template184, [
       (EN.Certificate.SharedKeys.v23107,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove289),
       (EN.Certificate.SharedKeys.v29486,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove890)]⟩,
     ⟨(blockIndex 18), (blockIndex 221), ByShape.mark18, ByShape.mark221, ByShape.template184, [
       (EN.Certificate.SharedKeys.v23113,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove289),
       (EN.Certificate.SharedKeys.v29489,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove890)]⟩,
     ⟨(blockIndex 18), (blockIndex 222), ByShape.mark18, ByShape.mark222, ByShape.template184, [
       (EN.Certificate.SharedKeys.v23112,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove289),
       (EN.Certificate.SharedKeys.v29474,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove890)]⟩,
     ⟨(blockIndex 18), (blockIndex 223), ByShape.mark18, ByShape.mark223, ByShape.template184, [
       (EN.Certificate.SharedKeys.v23111,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove289),
       (EN.Certificate.SharedKeys.v29488,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove890)]⟩,
     ⟨(blockIndex 18), (blockIndex 224), ByShape.mark18, ByShape.mark224, ByShape.template184, [
       (EN.Certificate.SharedKeys.v23107,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove290),
       (EN.Certificate.SharedKeys.v29468,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove890)]⟩,
     ⟨(blockIndex 18), (blockIndex 225), ByShape.mark18, ByShape.mark225, ByShape.template184, [
       (EN.Certificate.SharedKeys.v23113,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove290),
       (EN.Certificate.SharedKeys.v29479,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove890)]⟩,
     ⟨(blockIndex 18), (blockIndex 226), ByShape.mark18, ByShape.mark226, ByShape.template185, [
       (EN.Certificate.SharedKeys.v25651,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove375),
       (EN.Certificate.SharedKeys.v29708,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove967)]⟩,
     ⟨(blockIndex 18), (blockIndex 227), ByShape.mark18, ByShape.mark227, ByShape.template185, [
       (EN.Certificate.SharedKeys.v25644,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove376),
       (EN.Certificate.SharedKeys.v29717,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove967)]⟩,
     ⟨(blockIndex 18), (blockIndex 228), ByShape.mark18, ByShape.mark228, ByShape.template185, [
       (EN.Certificate.SharedKeys.v25650,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove376),
       (EN.Certificate.SharedKeys.v29725,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove967)]⟩,
     ⟨(blockIndex 18), (blockIndex 229), ByShape.mark18, ByShape.mark229, ByShape.template185, [
       (EN.Certificate.SharedKeys.v25663,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove376),
       (EN.Certificate.SharedKeys.v29750,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove967)]⟩,
     ⟨(blockIndex 18), (blockIndex 230), ByShape.mark18, ByShape.mark230, ByShape.template185, [
       (EN.Certificate.SharedKeys.v25661,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove376),
       (EN.Certificate.SharedKeys.v29752,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove967)]⟩,
     ⟨(blockIndex 18), (blockIndex 231), ByShape.mark18, ByShape.mark231, ByShape.template185, [
       (EN.Certificate.SharedKeys.v25659,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove376),
       (EN.Certificate.SharedKeys.v29753,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove967)]⟩,
     ⟨(blockIndex 18), (blockIndex 232), ByShape.mark18, ByShape.mark232, ByShape.template185, [
       (EN.Certificate.SharedKeys.v25660,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove375),
       (EN.Certificate.SharedKeys.v29738,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove967)]⟩,
     ⟨(blockIndex 18), (blockIndex 233), ByShape.mark18, ByShape.mark233, ByShape.template185, [
       (EN.Certificate.SharedKeys.v25662,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove376),
       (EN.Certificate.SharedKeys.v29743,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove967)]⟩,
     ⟨(blockIndex 18), (blockIndex 234), ByShape.mark18, ByShape.mark234, ByShape.template186, [
       (EN.Certificate.SharedKeys.v25703,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove377),
       (EN.Certificate.SharedKeys.v29774,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove968)]⟩,
     ⟨(blockIndex 18), (blockIndex 235), ByShape.mark18, ByShape.mark235, ByShape.template186, [
       (EN.Certificate.SharedKeys.v25701,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove378),
       (EN.Certificate.SharedKeys.v29783,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove968)]⟩,
     ⟨(blockIndex 18), (blockIndex 236), ByShape.mark18, ByShape.mark236, ByShape.template186, [
       (EN.Certificate.SharedKeys.v25709,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove378),
       (EN.Certificate.SharedKeys.v29791,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove968)]⟩,
     ⟨(blockIndex 18), (blockIndex 237), ByShape.mark18, ByShape.mark237, ByShape.template186, [
       (EN.Certificate.SharedKeys.v25711,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove377),
       (EN.Certificate.SharedKeys.v29764,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove968)]⟩,
     ⟨(blockIndex 18), (blockIndex 238), ByShape.mark18, ByShape.mark238, ByShape.template186, [
       (EN.Certificate.SharedKeys.v25723,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove377),
       (EN.Certificate.SharedKeys.v29816,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove968)]⟩,
     ⟨(blockIndex 18), (blockIndex 239), ByShape.mark18, ByShape.mark239, ByShape.template186, [
       (EN.Certificate.SharedKeys.v25720,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove377),
       (EN.Certificate.SharedKeys.v29818,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove968)]⟩,
     ⟨(blockIndex 18), (blockIndex 240), ByShape.mark18, ByShape.mark240, ByShape.template186, [
       (EN.Certificate.SharedKeys.v25722,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove378),
       (EN.Certificate.SharedKeys.v29819,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove968)]⟩,
     ⟨(blockIndex 18), (blockIndex 241), ByShape.mark18, ByShape.mark241, ByShape.template186, [
       (EN.Certificate.SharedKeys.v25718,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove378),
       (EN.Certificate.SharedKeys.v29804,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove968)]⟩,
     ⟨(blockIndex 18), (blockIndex 242), ByShape.mark18, ByShape.mark242, ByShape.template186, [
       (EN.Certificate.SharedKeys.v25724,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove378),
       (EN.Certificate.SharedKeys.v29809,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove968)]⟩,
     ⟨(blockIndex 18), (blockIndex 243), ByShape.mark18, ByShape.mark243, ByShape.template187, [
       (EN.Certificate.SharedKeys.v26115,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove381),
       (EN.Certificate.SharedKeys.v29914,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove973)]⟩,
     ⟨(blockIndex 18), (blockIndex 244), ByShape.mark18, ByShape.mark244, ByShape.template187, [
       (EN.Certificate.SharedKeys.v26124,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove381),
       (EN.Certificate.SharedKeys.v29923,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove973)]⟩,
     ⟨(blockIndex 18), (blockIndex 245), ByShape.mark18, ByShape.mark245, ByShape.template187, [
       (EN.Certificate.SharedKeys.v26132,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove381),
       (EN.Certificate.SharedKeys.v29930,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove973)]⟩,
     ⟨(blockIndex 18), (blockIndex 246), ByShape.mark18, ByShape.mark246, ByShape.template187, [
       (EN.Certificate.SharedKeys.v26150,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove381),
       (EN.Certificate.SharedKeys.v29938,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove973)]⟩,
     ⟨(blockIndex 18), (blockIndex 247), ByShape.mark18, ByShape.mark247, ByShape.template187, [
       (EN.Certificate.SharedKeys.v26154,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove381),
       (EN.Certificate.SharedKeys.v29940,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove973)]⟩,
     ⟨(blockIndex 18), (blockIndex 248), ByShape.mark18, ByShape.mark248, ByShape.template187, [
       (EN.Certificate.SharedKeys.v26145,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove381),
       (EN.Certificate.SharedKeys.v29914,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove974)]⟩,
     ⟨(blockIndex 18), (blockIndex 249), ByShape.mark18, ByShape.mark249, ByShape.template187, [
       (EN.Certificate.SharedKeys.v26160,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove381),
       (EN.Certificate.SharedKeys.v29941,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove973)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives4608
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives4640


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 18), (blockIndex 250), ByShape.mark18, ByShape.mark250, ByShape.template187, [
      (EN.Certificate.SharedKeys.v26157,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove381),
      (EN.Certificate.SharedKeys.v29923,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove974)]⟩,
     ⟨(blockIndex 18), (blockIndex 251), ByShape.mark18, ByShape.mark251, ByShape.template187, [
       (EN.Certificate.SharedKeys.v26159,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove381),
       (EN.Certificate.SharedKeys.v29930,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove974)]⟩,
     ⟨(blockIndex 18), (blockIndex 252), ByShape.mark18, ByShape.mark252, ByShape.template188, [
       (EN.Certificate.SharedKeys.v26226,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove382),
       (EN.Certificate.SharedKeys.v29960,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove975)]⟩,
     ⟨(blockIndex 18), (blockIndex 253), ByShape.mark18, ByShape.mark253, ByShape.template188, [
       (EN.Certificate.SharedKeys.v26245,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove382),
       (EN.Certificate.SharedKeys.v29969,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove975)]⟩,
     ⟨(blockIndex 18), (blockIndex 254), ByShape.mark18, ByShape.mark254, ByShape.template188, [
       (EN.Certificate.SharedKeys.v26253,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove382),
       (EN.Certificate.SharedKeys.v29976,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove975)]⟩,
     ⟨(blockIndex 18), (blockIndex 255), ByShape.mark18, ByShape.mark255, ByShape.template188, [
       (EN.Certificate.SharedKeys.v26236,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove382),
       (EN.Certificate.SharedKeys.v29949,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove975)]⟩,
     ⟨(blockIndex 18), (blockIndex 256), ByShape.mark18, ByShape.mark256, ByShape.template188, [
       (EN.Certificate.SharedKeys.v26271,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove382),
       (EN.Certificate.SharedKeys.v29984,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove975)]⟩,
     ⟨(blockIndex 18), (blockIndex 257), ByShape.mark18, ByShape.mark257, ByShape.template188, [
       (EN.Certificate.SharedKeys.v26275,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove382),
       (EN.Certificate.SharedKeys.v29986,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove975)]⟩,
     ⟨(blockIndex 18), (blockIndex 258), ByShape.mark18, ByShape.mark258, ByShape.template188, [
       (EN.Certificate.SharedKeys.v26266,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove382),
       (EN.Certificate.SharedKeys.v29960,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove976)]⟩,
     ⟨(blockIndex 18), (blockIndex 259), ByShape.mark18, ByShape.mark259, ByShape.template188, [
       (EN.Certificate.SharedKeys.v26281,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove382),
       (EN.Certificate.SharedKeys.v29987,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove975)]⟩,
     ⟨(blockIndex 18), (blockIndex 260), ByShape.mark18, ByShape.mark260, ByShape.template188, [
       (EN.Certificate.SharedKeys.v26278,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove382),
       (EN.Certificate.SharedKeys.v29969,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove976)]⟩,
     ⟨(blockIndex 18), (blockIndex 261), ByShape.mark18, ByShape.mark261, ByShape.template188, [
       (EN.Certificate.SharedKeys.v26280,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove382),
       (EN.Certificate.SharedKeys.v29976,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove976)]⟩,
     ⟨(blockIndex 18), (blockIndex 262), ByShape.mark18, ByShape.mark262, ByShape.template189, [
       (EN.Certificate.SharedKeys.v26290,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove408),
       (EN.Certificate.SharedKeys.v29997,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1019)]⟩,
     ⟨(blockIndex 18), (blockIndex 263), ByShape.mark18, ByShape.mark263, ByShape.template189, [
       (EN.Certificate.SharedKeys.v26296,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove409),
       (EN.Certificate.SharedKeys.v30013,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1019)]⟩,
     ⟨(blockIndex 18), (blockIndex 264), ByShape.mark18, ByShape.mark264, ByShape.template189, [
       (EN.Certificate.SharedKeys.v26288,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove409),
       (EN.Certificate.SharedKeys.v30006,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1019)]⟩,
     ⟨(blockIndex 18), (blockIndex 265), ByShape.mark18, ByShape.mark265, ByShape.template189, [
       (EN.Certificate.SharedKeys.v26308,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove409),
       (EN.Certificate.SharedKeys.v30021,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1019)]⟩,
     ⟨(blockIndex 18), (blockIndex 266), ByShape.mark18, ByShape.mark266, ByShape.template189, [
       (EN.Certificate.SharedKeys.v26314,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove409),
       (EN.Certificate.SharedKeys.v30023,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1019)]⟩,
     ⟨(blockIndex 18), (blockIndex 267), ByShape.mark18, ByShape.mark267, ByShape.template189, [
       (EN.Certificate.SharedKeys.v26312,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove409),
       (EN.Certificate.SharedKeys.v30022,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1019)]⟩,
     ⟨(blockIndex 18), (blockIndex 268), ByShape.mark18, ByShape.mark268, ByShape.template189, [
       (EN.Certificate.SharedKeys.v26305,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove409),
       (EN.Certificate.SharedKeys.v29998,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1020)]⟩,
     ⟨(blockIndex 18), (blockIndex 269), ByShape.mark18, ByShape.mark269, ByShape.template189, [
       (EN.Certificate.SharedKeys.v26313,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove409),
       (EN.Certificate.SharedKeys.v30007,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1020)]⟩,
     ⟨(blockIndex 18), (blockIndex 270), ByShape.mark18, ByShape.mark270, ByShape.template189, [
       (EN.Certificate.SharedKeys.v26310,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove408),
       (EN.Certificate.SharedKeys.v30014,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1020)]⟩,
     ⟨(blockIndex 18), (blockIndex 271), ByShape.mark18, ByShape.mark271, ByShape.template190, [
       (EN.Certificate.SharedKeys.v26335,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove410),
       (EN.Certificate.SharedKeys.v30040,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1021)]⟩,
     ⟨(blockIndex 18), (blockIndex 272), ByShape.mark18, ByShape.mark272, ByShape.template190, [
       (EN.Certificate.SharedKeys.v26352,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove410),
       (EN.Certificate.SharedKeys.v30056,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1021)]⟩,
     ⟨(blockIndex 18), (blockIndex 273), ByShape.mark18, ByShape.mark273, ByShape.template190, [
       (EN.Certificate.SharedKeys.v26344,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove410),
       (EN.Certificate.SharedKeys.v30049,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1021)]⟩,
     ⟨(blockIndex 18), (blockIndex 274), ByShape.mark18, ByShape.mark274, ByShape.template190, [
       (EN.Certificate.SharedKeys.v26325,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove410),
       (EN.Certificate.SharedKeys.v30030,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1021)]⟩,
     ⟨(blockIndex 18), (blockIndex 275), ByShape.mark18, ByShape.mark275, ByShape.template190, [
       (EN.Certificate.SharedKeys.v26377,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove410),
       (EN.Certificate.SharedKeys.v30064,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1021)]⟩,
     ⟨(blockIndex 18), (blockIndex 276), ByShape.mark18, ByShape.mark276, ByShape.template190, [
       (EN.Certificate.SharedKeys.v26380,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove410),
       (EN.Certificate.SharedKeys.v30066,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1021)]⟩,
     ⟨(blockIndex 18), (blockIndex 277), ByShape.mark18, ByShape.mark277, ByShape.template190, [
       (EN.Certificate.SharedKeys.v26379,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove410),
       (EN.Certificate.SharedKeys.v30065,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1021)]⟩,
     ⟨(blockIndex 18), (blockIndex 278), ByShape.mark18, ByShape.mark278, ByShape.template190, [
       (EN.Certificate.SharedKeys.v26365,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove410),
       (EN.Certificate.SharedKeys.v30041,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1022)]⟩,
     ⟨(blockIndex 18), (blockIndex 279), ByShape.mark18, ByShape.mark279, ByShape.template190, [
       (EN.Certificate.SharedKeys.v26374,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove410),
       (EN.Certificate.SharedKeys.v30050,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1022)]⟩,
     ⟨(blockIndex 18), (blockIndex 280), ByShape.mark18, ByShape.mark280, ByShape.template190, [
       (EN.Certificate.SharedKeys.v26370,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove410),
       (EN.Certificate.SharedKeys.v30057,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1022)]⟩,
     ⟨(blockIndex 18), (blockIndex 281), ByShape.mark18, ByShape.mark281, ByShape.template191, [
       (EN.Certificate.SharedKeys.v27062,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove414),
       (EN.Certificate.SharedKeys.v30123,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1029)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives4640
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives4672


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 18), (blockIndex 282), ByShape.mark18, ByShape.mark282, ByShape.template191, [
      (EN.Certificate.SharedKeys.v27072,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove414),
      (EN.Certificate.SharedKeys.v30129,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1029)]⟩,
     ⟨(blockIndex 18), (blockIndex 283), ByShape.mark18, ByShape.mark283, ByShape.template191, [
       (EN.Certificate.SharedKeys.v27081,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove414),
       (EN.Certificate.SharedKeys.v30134,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1029)]⟩,
     ⟨(blockIndex 18), (blockIndex 284), ByShape.mark18, ByShape.mark284, ByShape.template191, [
       (EN.Certificate.SharedKeys.v27114,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove414),
       (EN.Certificate.SharedKeys.v30141,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1029)]⟩,
     ⟨(blockIndex 18), (blockIndex 285), ByShape.mark18, ByShape.mark285, ByShape.template191, [
       (EN.Certificate.SharedKeys.v27116,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove414),
       (EN.Certificate.SharedKeys.v30143,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1029)]⟩,
     ⟨(blockIndex 18), (blockIndex 286), ByShape.mark18, ByShape.mark286, ByShape.template191, [
       (EN.Certificate.SharedKeys.v27096,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove414),
       (EN.Certificate.SharedKeys.v30078,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1029)]⟩,
     ⟨(blockIndex 18), (blockIndex 287), ByShape.mark18, ByShape.mark287, ByShape.template191, [
       (EN.Certificate.SharedKeys.v27117,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove414),
       (EN.Certificate.SharedKeys.v30144,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1029)]⟩,
     ⟨(blockIndex 18), (blockIndex 288), ByShape.mark18, ByShape.mark288, ByShape.template191, [
       (EN.Certificate.SharedKeys.v27102,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove414),
       (EN.Certificate.SharedKeys.v30089,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1029)]⟩,
     ⟨(blockIndex 18), (blockIndex 289), ByShape.mark18, ByShape.mark289, ByShape.template191, [
       (EN.Certificate.SharedKeys.v27107,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove414),
       (EN.Certificate.SharedKeys.v30099,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1029)]⟩,
     ⟨(blockIndex 18), (blockIndex 290), ByShape.mark18, ByShape.mark290, ByShape.template191, [
       (EN.Certificate.SharedKeys.v27111,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove414),
       (EN.Certificate.SharedKeys.v30108,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1029)]⟩,
     ⟨(blockIndex 18), (blockIndex 291), ByShape.mark18, ByShape.mark291, ByShape.template192, [
       (EN.Certificate.SharedKeys.v27140,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove415),
       (EN.Certificate.SharedKeys.v30214,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1030)]⟩,
     ⟨(blockIndex 18), (blockIndex 292), ByShape.mark18, ByShape.mark292, ByShape.template192, [
       (EN.Certificate.SharedKeys.v27150,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove415),
       (EN.Certificate.SharedKeys.v30220,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1030)]⟩,
     ⟨(blockIndex 18), (blockIndex 293), ByShape.mark18, ByShape.mark293, ByShape.template192, [
       (EN.Certificate.SharedKeys.v27159,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove415),
       (EN.Certificate.SharedKeys.v30225,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1030)]⟩,
     ⟨(blockIndex 18), (blockIndex 294), ByShape.mark18, ByShape.mark294, ByShape.template192, [
       (EN.Certificate.SharedKeys.v27129,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove415),
       (EN.Certificate.SharedKeys.v30157,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1030)]⟩,
     ⟨(blockIndex 18), (blockIndex 295), ByShape.mark18, ByShape.mark295, ByShape.template192, [
       (EN.Certificate.SharedKeys.v27192,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove415),
       (EN.Certificate.SharedKeys.v30232,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1030)]⟩,
     ⟨(blockIndex 18), (blockIndex 296), ByShape.mark18, ByShape.mark296, ByShape.template192, [
       (EN.Certificate.SharedKeys.v27194,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove415),
       (EN.Certificate.SharedKeys.v30234,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1030)]⟩,
     ⟨(blockIndex 18), (blockIndex 297), ByShape.mark18, ByShape.mark297, ByShape.template192, [
       (EN.Certificate.SharedKeys.v27174,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove415),
       (EN.Certificate.SharedKeys.v30169,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1030)]⟩,
     ⟨(blockIndex 18), (blockIndex 298), ByShape.mark18, ByShape.mark298, ByShape.template192, [
       (EN.Certificate.SharedKeys.v27195,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove415),
       (EN.Certificate.SharedKeys.v30235,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1030)]⟩,
     ⟨(blockIndex 18), (blockIndex 299), ByShape.mark18, ByShape.mark299, ByShape.template192, [
       (EN.Certificate.SharedKeys.v27180,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove415),
       (EN.Certificate.SharedKeys.v30180,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1030)]⟩,
     ⟨(blockIndex 18), (blockIndex 300), ByShape.mark18, ByShape.mark300, ByShape.template192, [
       (EN.Certificate.SharedKeys.v27185,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove415),
       (EN.Certificate.SharedKeys.v30190,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1030)]⟩,
     ⟨(blockIndex 18), (blockIndex 301), ByShape.mark18, ByShape.mark301, ByShape.template192, [
       (EN.Certificate.SharedKeys.v27189,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove415),
       (EN.Certificate.SharedKeys.v30199,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1030)]⟩,
     ⟨(blockIndex 21), (blockIndex 25), ByShape.mark21, ByShape.mark25, ByShape.template380, [
       (EN.Certificate.SharedKeys.v02673,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 21), (blockIndex 26), ByShape.mark21, ByShape.mark26, ByShape.template381, [
       (EN.Certificate.SharedKeys.v05566,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove3)]⟩,
     ⟨(blockIndex 21), (blockIndex 27), ByShape.mark21, ByShape.mark27, ByShape.template380, [
       (EN.Certificate.SharedKeys.v02689,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 21), (blockIndex 28), ByShape.mark21, ByShape.mark28, ByShape.template381, [
       (EN.Certificate.SharedKeys.v05601,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove3)]⟩,
     ⟨(blockIndex 21), (blockIndex 29), ByShape.mark21, ByShape.mark29, ByShape.template381, [
       (EN.Certificate.SharedKeys.v05629,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove3)]⟩,
     ⟨(blockIndex 22), (blockIndex 25), ByShape.mark22, ByShape.mark25, ByShape.template382, [
       (EN.Certificate.SharedKeys.v05566,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove3)]⟩,
     ⟨(blockIndex 22), (blockIndex 26), ByShape.mark22, ByShape.mark26, ByShape.template383, [
       (EN.Certificate.SharedKeys.v16357,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove78),
       (EN.Certificate.SharedKeys.v24580,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove688)]⟩,
     ⟨(blockIndex 22), (blockIndex 27), ByShape.mark22, ByShape.mark27, ByShape.template382, [
       (EN.Certificate.SharedKeys.v05601,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove3)]⟩,
     ⟨(blockIndex 22), (blockIndex 28), ByShape.mark22, ByShape.mark28, ByShape.template383, [
       (EN.Certificate.SharedKeys.v16362,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove78),
       (EN.Certificate.SharedKeys.v24585,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove688)]⟩,
     ⟨(blockIndex 22), (blockIndex 29), ByShape.mark22, ByShape.mark29, ByShape.template383, [
       (EN.Certificate.SharedKeys.v16367,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove79),
       (EN.Certificate.SharedKeys.v24574,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove689)]⟩,
     ⟨(blockIndex 23), (blockIndex 25), ByShape.mark23, ByShape.mark25, ByShape.template380, [
       (EN.Certificate.SharedKeys.v02695,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 23), (blockIndex 26), ByShape.mark23, ByShape.mark26, ByShape.template381, [
       (EN.Certificate.SharedKeys.v05573,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove3)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives4672
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives4704


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 23), (blockIndex 27), ByShape.mark23, ByShape.mark27, ByShape.template380, [
      (EN.Certificate.SharedKeys.v02749,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 23), (blockIndex 28), ByShape.mark23, ByShape.mark28, ByShape.template381, [
       (EN.Certificate.SharedKeys.v05608,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove3)]⟩,
     ⟨(blockIndex 23), (blockIndex 29), ByShape.mark23, ByShape.mark29, ByShape.template381, [
       (EN.Certificate.SharedKeys.v05636,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove3)]⟩,
     ⟨(blockIndex 24), (blockIndex 25), ByShape.mark24, ByShape.mark25, ByShape.template382, [
       (EN.Certificate.SharedKeys.v05573,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove3)]⟩,
     ⟨(blockIndex 24), (blockIndex 26), ByShape.mark24, ByShape.mark26, ByShape.template383, [
       (EN.Certificate.SharedKeys.v16358,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove78),
       (EN.Certificate.SharedKeys.v24581,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove688)]⟩,
     ⟨(blockIndex 24), (blockIndex 27), ByShape.mark24, ByShape.mark27, ByShape.template382, [
       (EN.Certificate.SharedKeys.v05608,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove3)]⟩,
     ⟨(blockIndex 24), (blockIndex 28), ByShape.mark24, ByShape.mark28, ByShape.template383, [
       (EN.Certificate.SharedKeys.v16363,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove78),
       (EN.Certificate.SharedKeys.v24586,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove688)]⟩,
     ⟨(blockIndex 24), (blockIndex 29), ByShape.mark24, ByShape.mark29, ByShape.template383, [
       (EN.Certificate.SharedKeys.v16368,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove79),
       (EN.Certificate.SharedKeys.v24575,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove689)]⟩,
     ⟨(blockIndex 32), (blockIndex 32), ByShape.mark32, ByShape.mark32, ByShape.template384, [
       (EN.Certificate.SharedKeys.v17553,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove80),
       (EN.Certificate.SharedKeys.v25451,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove690)]⟩,
     ⟨(blockIndex 32), (blockIndex 33), ByShape.mark32, ByShape.mark33, ByShape.template384, [
       (EN.Certificate.SharedKeys.v17554,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove80),
       (EN.Certificate.SharedKeys.v25453,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove690)]⟩,
     ⟨(blockIndex 32), (blockIndex 34), ByShape.mark32, ByShape.mark34, ByShape.template384, [
       (EN.Certificate.SharedKeys.v17555,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove80),
       (EN.Certificate.SharedKeys.v25454,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove690)]⟩,
     ⟨(blockIndex 32), (blockIndex 35), ByShape.mark32, ByShape.mark35, ByShape.template384, [
       (EN.Certificate.SharedKeys.v17555,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove83),
       (EN.Certificate.SharedKeys.v25452,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove691)]⟩,
     ⟨(blockIndex 32), (blockIndex 39), ByShape.mark32, ByShape.mark39, ByShape.template384, [
       (EN.Certificate.SharedKeys.v17556,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove80),
       (EN.Certificate.SharedKeys.v25455,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove690)]⟩,
     ⟨(blockIndex 32), (blockIndex 40), ByShape.mark32, ByShape.mark40, ByShape.template385, [
       (EN.Certificate.SharedKeys.v07629,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove6)]⟩,
     ⟨(blockIndex 32), (blockIndex 41), ByShape.mark32, ByShape.mark41, ByShape.template386, [
       (EN.Certificate.SharedKeys.v19453,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove91),
       (EN.Certificate.SharedKeys.v27813,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove697)]⟩,
     ⟨(blockIndex 32), (blockIndex 42), ByShape.mark32, ByShape.mark42, ByShape.template385, [
       (EN.Certificate.SharedKeys.v07634,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 32), (blockIndex 43), ByShape.mark32, ByShape.mark43, ByShape.template386, [
       (EN.Certificate.SharedKeys.v19455,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove91),
       (EN.Certificate.SharedKeys.v27816,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove697)]⟩,
     ⟨(blockIndex 32), (blockIndex 44), ByShape.mark32, ByShape.mark44, ByShape.template385, [
       (EN.Certificate.SharedKeys.v07641,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 32), (blockIndex 45), ByShape.mark32, ByShape.mark45, ByShape.template386, [
       (EN.Certificate.SharedKeys.v19454,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove91),
       (EN.Certificate.SharedKeys.v27815,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove697)]⟩,
     ⟨(blockIndex 32), (blockIndex 46), ByShape.mark32, ByShape.mark46, ByShape.template385, [
       (EN.Certificate.SharedKeys.v07633,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove6)]⟩,
     ⟨(blockIndex 32), (blockIndex 47), ByShape.mark32, ByShape.mark47, ByShape.template386, [
       (EN.Certificate.SharedKeys.v19438,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove91),
       (EN.Certificate.SharedKeys.v27817,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove697)]⟩,
     ⟨(blockIndex 32), (blockIndex 48), ByShape.mark32, ByShape.mark48, ByShape.template385, [
       (EN.Certificate.SharedKeys.v07640,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove6)]⟩,
     ⟨(blockIndex 32), (blockIndex 49), ByShape.mark32, ByShape.mark49, ByShape.template386, [
       (EN.Certificate.SharedKeys.v19456,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove91),
       (EN.Certificate.SharedKeys.v27821,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove697)]⟩,
     ⟨(blockIndex 32), (blockIndex 50), ByShape.mark32, ByShape.mark50, ByShape.template385, [
       (EN.Certificate.SharedKeys.v07646,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove6)]⟩,
     ⟨(blockIndex 32), (blockIndex 51), ByShape.mark32, ByShape.mark51, ByShape.template386, [
       (EN.Certificate.SharedKeys.v19444,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove91),
       (EN.Certificate.SharedKeys.v27819,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove697)]⟩,
     ⟨(blockIndex 32), (blockIndex 52), ByShape.mark32, ByShape.mark52, ByShape.template386, [
       (EN.Certificate.SharedKeys.v19449,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove91),
       (EN.Certificate.SharedKeys.v27818,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove697)]⟩,
     ⟨(blockIndex 32), (blockIndex 53), ByShape.mark32, ByShape.mark53, ByShape.template387, [
       (EN.Certificate.SharedKeys.v19952,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove93),
       (EN.Certificate.SharedKeys.v27965,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove698)]⟩,
     ⟨(blockIndex 32), (blockIndex 54), ByShape.mark32, ByShape.mark54, ByShape.template387, [
       (EN.Certificate.SharedKeys.v19953,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove93),
       (EN.Certificate.SharedKeys.v27968,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove698)]⟩,
     ⟨(blockIndex 32), (blockIndex 55), ByShape.mark32, ByShape.mark55, ByShape.template387, [
       (EN.Certificate.SharedKeys.v19954,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove93),
       (EN.Certificate.SharedKeys.v27969,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove698)]⟩,
     ⟨(blockIndex 32), (blockIndex 56), ByShape.mark32, ByShape.mark56, ByShape.template387, [
       (EN.Certificate.SharedKeys.v19953,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove95),
       (EN.Certificate.SharedKeys.v27966,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove698)]⟩,
     ⟨(blockIndex 32), (blockIndex 57), ByShape.mark32, ByShape.mark57, ByShape.template387, [
       (EN.Certificate.SharedKeys.v19955,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove93),
       (EN.Certificate.SharedKeys.v27970,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove698)]⟩,
     ⟨(blockIndex 32), (blockIndex 58), ByShape.mark32, ByShape.mark58, ByShape.template387, [
       (EN.Certificate.SharedKeys.v19956,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove93),
       (EN.Certificate.SharedKeys.v27972,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove698)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives4704
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives4736


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 32), (blockIndex 59), ByShape.mark32, ByShape.mark59, ByShape.template387, [
      (EN.Certificate.SharedKeys.v19957,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove93),
      (EN.Certificate.SharedKeys.v27974,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove698)]⟩,
     ⟨(blockIndex 32), (blockIndex 60), ByShape.mark32, ByShape.mark60, ByShape.template387, [
       (EN.Certificate.SharedKeys.v19957,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove95),
       (EN.Certificate.SharedKeys.v27973,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove698)]⟩,
     ⟨(blockIndex 32), (blockIndex 61), ByShape.mark32, ByShape.mark61, ByShape.template388, [
       (EN.Certificate.SharedKeys.v20166,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove99),
       (EN.Certificate.SharedKeys.v29137,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove703)]⟩,
     ⟨(blockIndex 32), (blockIndex 62), ByShape.mark32, ByShape.mark62, ByShape.template388, [
       (EN.Certificate.SharedKeys.v20170,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove99),
       (EN.Certificate.SharedKeys.v29139,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove703)]⟩,
     ⟨(blockIndex 32), (blockIndex 63), ByShape.mark32, ByShape.mark63, ByShape.template388, [
       (EN.Certificate.SharedKeys.v20171,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove99),
       (EN.Certificate.SharedKeys.v29140,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove703)]⟩,
     ⟨(blockIndex 32), (blockIndex 64), ByShape.mark32, ByShape.mark64, ByShape.template388, [
       (EN.Certificate.SharedKeys.v20167,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove99),
       (EN.Certificate.SharedKeys.v29141,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove703)]⟩,
     ⟨(blockIndex 32), (blockIndex 65), ByShape.mark32, ByShape.mark65, ByShape.template388, [
       (EN.Certificate.SharedKeys.v20169,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove99),
       (EN.Certificate.SharedKeys.v29144,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove703)]⟩,
     ⟨(blockIndex 32), (blockIndex 66), ByShape.mark32, ByShape.mark66, ByShape.template388, [
       (EN.Certificate.SharedKeys.v20168,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove99),
       (EN.Certificate.SharedKeys.v29142,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove703)]⟩,
     ⟨(blockIndex 32), (blockIndex 67), ByShape.mark32, ByShape.mark67, ByShape.template388, [
       (EN.Certificate.SharedKeys.v20172,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove99),
       (EN.Certificate.SharedKeys.v29146,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove703)]⟩,
     ⟨(blockIndex 32), (blockIndex 68), ByShape.mark32, ByShape.mark68, ByShape.template388, [
       (EN.Certificate.SharedKeys.v20173,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove99),
       (EN.Certificate.SharedKeys.v29145,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove703)]⟩,
     ⟨(blockIndex 32), (blockIndex 69), ByShape.mark32, ByShape.mark69, ByShape.template389, [
       (EN.Certificate.SharedKeys.v20502,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove101),
       (EN.Certificate.SharedKeys.v29413,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove704)]⟩,
     ⟨(blockIndex 32), (blockIndex 70), ByShape.mark32, ByShape.mark70, ByShape.template389, [
       (EN.Certificate.SharedKeys.v20504,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove101),
       (EN.Certificate.SharedKeys.v29416,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove704)]⟩,
     ⟨(blockIndex 32), (blockIndex 71), ByShape.mark32, ByShape.mark71, ByShape.template389, [
       (EN.Certificate.SharedKeys.v20505,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove101),
       (EN.Certificate.SharedKeys.v29417,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove704)]⟩,
     ⟨(blockIndex 32), (blockIndex 72), ByShape.mark32, ByShape.mark72, ByShape.template389, [
       (EN.Certificate.SharedKeys.v20503,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove101),
       (EN.Certificate.SharedKeys.v29414,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove704)]⟩,
     ⟨(blockIndex 32), (blockIndex 73), ByShape.mark32, ByShape.mark73, ByShape.template389, [
       (EN.Certificate.SharedKeys.v20506,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove101),
       (EN.Certificate.SharedKeys.v29418,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove704)]⟩,
     ⟨(blockIndex 32), (blockIndex 74), ByShape.mark32, ByShape.mark74, ByShape.template389, [
       (EN.Certificate.SharedKeys.v20508,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove101),
       (EN.Certificate.SharedKeys.v29421,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove704)]⟩,
     ⟨(blockIndex 32), (blockIndex 75), ByShape.mark32, ByShape.mark75, ByShape.template389, [
       (EN.Certificate.SharedKeys.v20507,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove101),
       (EN.Certificate.SharedKeys.v29419,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove704)]⟩,
     ⟨(blockIndex 32), (blockIndex 76), ByShape.mark32, ByShape.mark76, ByShape.template389, [
       (EN.Certificate.SharedKeys.v20510,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove101),
       (EN.Certificate.SharedKeys.v29423,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove704)]⟩,
     ⟨(blockIndex 32), (blockIndex 77), ByShape.mark32, ByShape.mark77, ByShape.template389, [
       (EN.Certificate.SharedKeys.v20509,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove101),
       (EN.Certificate.SharedKeys.v29422,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove704)]⟩,
     ⟨(blockIndex 32), (blockIndex 116), ByShape.mark32, ByShape.mark116, ByShape.template390, [
       (EN.Certificate.SharedKeys.v23666,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v33336,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove766)]⟩,
     ⟨(blockIndex 32), (blockIndex 117), ByShape.mark32, ByShape.mark117, ByShape.template390, [
       (EN.Certificate.SharedKeys.v23667,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v33337,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove766)]⟩,
     ⟨(blockIndex 32), (blockIndex 118), ByShape.mark32, ByShape.mark118, ByShape.template390, [
       (EN.Certificate.SharedKeys.v23668,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v33339,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove766)]⟩,
     ⟨(blockIndex 32), (blockIndex 121), ByShape.mark32, ByShape.mark121, ByShape.template390, [
       (EN.Certificate.SharedKeys.v23669,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v33342,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove766)]⟩,
     ⟨(blockIndex 32), (blockIndex 122), ByShape.mark32, ByShape.mark122, ByShape.template390, [
       (EN.Certificate.SharedKeys.v23670,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v33340,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove766)]⟩,
     ⟨(blockIndex 32), (blockIndex 124), ByShape.mark32, ByShape.mark124, ByShape.template391, [
       (EN.Certificate.SharedKeys.v23803,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove174),
       (EN.Certificate.SharedKeys.v33440,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove768)]⟩,
     ⟨(blockIndex 32), (blockIndex 125), ByShape.mark32, ByShape.mark125, ByShape.template391, [
       (EN.Certificate.SharedKeys.v23804,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove174),
       (EN.Certificate.SharedKeys.v33442,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove768)]⟩,
     ⟨(blockIndex 32), (blockIndex 126), ByShape.mark32, ByShape.mark126, ByShape.template391, [
       (EN.Certificate.SharedKeys.v23805,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove174),
       (EN.Certificate.SharedKeys.v33444,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove768)]⟩,
     ⟨(blockIndex 32), (blockIndex 127), ByShape.mark32, ByShape.mark127, ByShape.template391, [
       (EN.Certificate.SharedKeys.v23804,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove176),
       (EN.Certificate.SharedKeys.v33441,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove768)]⟩,
     ⟨(blockIndex 32), (blockIndex 128), ByShape.mark32, ByShape.mark128, ByShape.template391, [
       (EN.Certificate.SharedKeys.v23806,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove174),
       (EN.Certificate.SharedKeys.v33445,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove768)]⟩,
     ⟨(blockIndex 32), (blockIndex 129), ByShape.mark32, ByShape.mark129, ByShape.template391, [
       (EN.Certificate.SharedKeys.v23807,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove174),
       (EN.Certificate.SharedKeys.v33447,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove768)]⟩,
     ⟨(blockIndex 32), (blockIndex 130), ByShape.mark32, ByShape.mark130, ByShape.template391, [
       (EN.Certificate.SharedKeys.v23808,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove174),
       (EN.Certificate.SharedKeys.v33451,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove768)]⟩,
     ⟨(blockIndex 32), (blockIndex 131), ByShape.mark32, ByShape.mark131, ByShape.template391, [
       (EN.Certificate.SharedKeys.v23808,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove176),
       (EN.Certificate.SharedKeys.v33448,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove768)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives4736
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives4768


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 32), (blockIndex 132), ByShape.mark32, ByShape.mark132, ByShape.template391, [
      (EN.Certificate.SharedKeys.v23809,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove174),
      (EN.Certificate.SharedKeys.v33449,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove768)]⟩,
     ⟨(blockIndex 32), (blockIndex 142), ByShape.mark32, ByShape.mark142, ByShape.template392, [
       (EN.Certificate.SharedKeys.v23983,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove185),
       (EN.Certificate.SharedKeys.v33975,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove772)]⟩,
     ⟨(blockIndex 32), (blockIndex 143), ByShape.mark32, ByShape.mark143, ByShape.template392, [
       (EN.Certificate.SharedKeys.v23985,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove185),
       (EN.Certificate.SharedKeys.v33977,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove772)]⟩,
     ⟨(blockIndex 32), (blockIndex 144), ByShape.mark32, ByShape.mark144, ByShape.template392, [
       (EN.Certificate.SharedKeys.v23986,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove185),
       (EN.Certificate.SharedKeys.v33979,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove772)]⟩,
     ⟨(blockIndex 32), (blockIndex 145), ByShape.mark32, ByShape.mark145, ByShape.template392, [
       (EN.Certificate.SharedKeys.v23984,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove185),
       (EN.Certificate.SharedKeys.v33976,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove772)]⟩,
     ⟨(blockIndex 32), (blockIndex 149), ByShape.mark32, ByShape.mark149, ByShape.template392, [
       (EN.Certificate.SharedKeys.v23988,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove185),
       (EN.Certificate.SharedKeys.v33982,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove772)]⟩,
     ⟨(blockIndex 32), (blockIndex 150), ByShape.mark32, ByShape.mark150, ByShape.template392, [
       (EN.Certificate.SharedKeys.v23987,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove185),
       (EN.Certificate.SharedKeys.v33980,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove772)]⟩,
     ⟨(blockIndex 32), (blockIndex 152), ByShape.mark32, ByShape.mark152, ByShape.template393, [
       (EN.Certificate.SharedKeys.v07628,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 32), (blockIndex 153), ByShape.mark32, ByShape.mark153, ByShape.template394, [
       (EN.Certificate.SharedKeys.v24648,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove247),
       (EN.Certificate.SharedKeys.v34905,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove841)]⟩,
     ⟨(blockIndex 32), (blockIndex 154), ByShape.mark32, ByShape.mark154, ByShape.template393, [
       (EN.Certificate.SharedKeys.v07632,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 32), (blockIndex 155), ByShape.mark32, ByShape.mark155, ByShape.template394, [
       (EN.Certificate.SharedKeys.v24650,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove247),
       (EN.Certificate.SharedKeys.v34906,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove841)]⟩,
     ⟨(blockIndex 32), (blockIndex 156), ByShape.mark32, ByShape.mark156, ByShape.template393, [
       (EN.Certificate.SharedKeys.v07639,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 32), (blockIndex 157), ByShape.mark32, ByShape.mark157, ByShape.template394, [
       (EN.Certificate.SharedKeys.v24649,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove247),
       (EN.Certificate.SharedKeys.v34907,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove841)]⟩,
     ⟨(blockIndex 32), (blockIndex 162), ByShape.mark32, ByShape.mark162, ByShape.template393, [
       (EN.Certificate.SharedKeys.v07645,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 32), (blockIndex 163), ByShape.mark32, ByShape.mark163, ByShape.template394, [
       (EN.Certificate.SharedKeys.v24653,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove247),
       (EN.Certificate.SharedKeys.v34909,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove841)]⟩,
     ⟨(blockIndex 32), (blockIndex 164), ByShape.mark32, ByShape.mark164, ByShape.template394, [
       (EN.Certificate.SharedKeys.v24652,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove247),
       (EN.Certificate.SharedKeys.v34908,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove841)]⟩,
     ⟨(blockIndex 32), (blockIndex 165), ByShape.mark32, ByShape.mark165, ByShape.template395, [
       (EN.Certificate.SharedKeys.v24931,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove249),
       (EN.Certificate.SharedKeys.v34961,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove845)]⟩,
     ⟨(blockIndex 32), (blockIndex 166), ByShape.mark32, ByShape.mark166, ByShape.template395, [
       (EN.Certificate.SharedKeys.v24933,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove249),
       (EN.Certificate.SharedKeys.v34963,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove845)]⟩,
     ⟨(blockIndex 32), (blockIndex 167), ByShape.mark32, ByShape.mark167, ByShape.template395, [
       (EN.Certificate.SharedKeys.v24932,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove249),
       (EN.Certificate.SharedKeys.v34964,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove845)]⟩,
     ⟨(blockIndex 32), (blockIndex 168), ByShape.mark32, ByShape.mark168, ByShape.template395, [
       (EN.Certificate.SharedKeys.v24934,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove249),
       (EN.Certificate.SharedKeys.v34962,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove845)]⟩,
     ⟨(blockIndex 32), (blockIndex 169), ByShape.mark32, ByShape.mark169, ByShape.template395, [
       (EN.Certificate.SharedKeys.v24937,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove249),
       (EN.Certificate.SharedKeys.v34965,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove845)]⟩,
     ⟨(blockIndex 32), (blockIndex 170), ByShape.mark32, ByShape.mark170, ByShape.template395, [
       (EN.Certificate.SharedKeys.v24936,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove249),
       (EN.Certificate.SharedKeys.v34966,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove845)]⟩,
     ⟨(blockIndex 32), (blockIndex 171), ByShape.mark32, ByShape.mark171, ByShape.template395, [
       (EN.Certificate.SharedKeys.v24940,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove249),
       (EN.Certificate.SharedKeys.v34968,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove845)]⟩,
     ⟨(blockIndex 32), (blockIndex 172), ByShape.mark32, ByShape.mark172, ByShape.template395, [
       (EN.Certificate.SharedKeys.v24939,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove249),
       (EN.Certificate.SharedKeys.v34967,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove845)]⟩,
     ⟨(blockIndex 32), (blockIndex 181), ByShape.mark32, ByShape.mark181, ByShape.template396, [
       (EN.Certificate.SharedKeys.v25451,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove254),
       (EN.Certificate.SharedKeys.v35219,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove851)]⟩,
     ⟨(blockIndex 32), (blockIndex 182), ByShape.mark32, ByShape.mark182, ByShape.template396, [
       (EN.Certificate.SharedKeys.v25453,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove254),
       (EN.Certificate.SharedKeys.v35221,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove851)]⟩,
     ⟨(blockIndex 32), (blockIndex 183), ByShape.mark32, ByShape.mark183, ByShape.template396, [
       (EN.Certificate.SharedKeys.v25452,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove254),
       (EN.Certificate.SharedKeys.v35222,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove851)]⟩,
     ⟨(blockIndex 32), (blockIndex 184), ByShape.mark32, ByShape.mark184, ByShape.template396, [
       (EN.Certificate.SharedKeys.v25452,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove255),
       (EN.Certificate.SharedKeys.v35220,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove851)]⟩,
     ⟨(blockIndex 32), (blockIndex 188), ByShape.mark32, ByShape.mark188, ByShape.template396, [
       (EN.Certificate.SharedKeys.v25455,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove254),
       (EN.Certificate.SharedKeys.v35224,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove851)]⟩,
     ⟨(blockIndex 32), (blockIndex 189), ByShape.mark32, ByShape.mark189, ByShape.template396, [
       (EN.Certificate.SharedKeys.v25456,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove254),
       (EN.Certificate.SharedKeys.v35223,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove851)]⟩,
     ⟨(blockIndex 32), (blockIndex 190), ByShape.mark32, ByShape.mark190, ByShape.template397, [
       (EN.Certificate.SharedKeys.v27813,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove286),
       (EN.Certificate.SharedKeys.v35684,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove883)]⟩,
     ⟨(blockIndex 32), (blockIndex 191), ByShape.mark32, ByShape.mark191, ByShape.template397, [
       (EN.Certificate.SharedKeys.v27816,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove286),
       (EN.Certificate.SharedKeys.v35685,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove883)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives4768
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives4800


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 32), (blockIndex 192), ByShape.mark32, ByShape.mark192, ByShape.template397, [
      (EN.Certificate.SharedKeys.v27814,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove286),
      (EN.Certificate.SharedKeys.v35686,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove883)]⟩,
     ⟨(blockIndex 32), (blockIndex 193), ByShape.mark32, ByShape.mark193, ByShape.template397, [
       (EN.Certificate.SharedKeys.v27817,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove286),
       (EN.Certificate.SharedKeys.v35687,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove883)]⟩,
     ⟨(blockIndex 32), (blockIndex 194), ByShape.mark32, ByShape.mark194, ByShape.template397, [
       (EN.Certificate.SharedKeys.v27820,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove286),
       (EN.Certificate.SharedKeys.v35688,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove883)]⟩,
     ⟨(blockIndex 32), (blockIndex 195), ByShape.mark32, ByShape.mark195, ByShape.template397, [
       (EN.Certificate.SharedKeys.v27819,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove286),
       (EN.Certificate.SharedKeys.v35691,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove883)]⟩,
     ⟨(blockIndex 32), (blockIndex 196), ByShape.mark32, ByShape.mark196, ByShape.template397, [
       (EN.Certificate.SharedKeys.v27818,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove286),
       (EN.Certificate.SharedKeys.v35689,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove883)]⟩,
     ⟨(blockIndex 32), (blockIndex 197), ByShape.mark32, ByShape.mark197, ByShape.template397, [
       (EN.Certificate.SharedKeys.v27822,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove286),
       (EN.Certificate.SharedKeys.v35690,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove883)]⟩,
     ⟨(blockIndex 32), (blockIndex 198), ByShape.mark32, ByShape.mark198, ByShape.template398, [
       (EN.Certificate.SharedKeys.v27965,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove287),
       (EN.Certificate.SharedKeys.v35726,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove885)]⟩,
     ⟨(blockIndex 32), (blockIndex 199), ByShape.mark32, ByShape.mark199, ByShape.template398, [
       (EN.Certificate.SharedKeys.v27968,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove287),
       (EN.Certificate.SharedKeys.v35728,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove885)]⟩,
     ⟨(blockIndex 32), (blockIndex 200), ByShape.mark32, ByShape.mark200, ByShape.template398, [
       (EN.Certificate.SharedKeys.v27967,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove287),
       (EN.Certificate.SharedKeys.v35729,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove885)]⟩,
     ⟨(blockIndex 32), (blockIndex 201), ByShape.mark32, ByShape.mark201, ByShape.template398, [
       (EN.Certificate.SharedKeys.v27966,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove287),
       (EN.Certificate.SharedKeys.v35727,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove885)]⟩,
     ⟨(blockIndex 32), (blockIndex 202), ByShape.mark32, ByShape.mark202, ByShape.template398, [
       (EN.Certificate.SharedKeys.v27970,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove287),
       (EN.Certificate.SharedKeys.v35730,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove885)]⟩,
     ⟨(blockIndex 32), (blockIndex 203), ByShape.mark32, ByShape.mark203, ByShape.template398, [
       (EN.Certificate.SharedKeys.v27971,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove287),
       (EN.Certificate.SharedKeys.v35731,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove885)]⟩,
     ⟨(blockIndex 32), (blockIndex 204), ByShape.mark32, ByShape.mark204, ByShape.template398, [
       (EN.Certificate.SharedKeys.v27974,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove287),
       (EN.Certificate.SharedKeys.v35734,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove885)]⟩,
     ⟨(blockIndex 32), (blockIndex 205), ByShape.mark32, ByShape.mark205, ByShape.template398, [
       (EN.Certificate.SharedKeys.v27973,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove287),
       (EN.Certificate.SharedKeys.v35732,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove885)]⟩,
     ⟨(blockIndex 32), (blockIndex 206), ByShape.mark32, ByShape.mark206, ByShape.template398, [
       (EN.Certificate.SharedKeys.v27975,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove287),
       (EN.Certificate.SharedKeys.v35733,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove885)]⟩,
     ⟨(blockIndex 32), (blockIndex 207), ByShape.mark32, ByShape.mark207, ByShape.template399, [
       (EN.Certificate.SharedKeys.v29137,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove291),
       (EN.Certificate.SharedKeys.v35909,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove891)]⟩,
     ⟨(blockIndex 32), (blockIndex 208), ByShape.mark32, ByShape.mark208, ByShape.template399, [
       (EN.Certificate.SharedKeys.v29139,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove291),
       (EN.Certificate.SharedKeys.v35910,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove891)]⟩,
     ⟨(blockIndex 32), (blockIndex 209), ByShape.mark32, ByShape.mark209, ByShape.template399, [
       (EN.Certificate.SharedKeys.v29138,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove291),
       (EN.Certificate.SharedKeys.v35911,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove891)]⟩,
     ⟨(blockIndex 32), (blockIndex 210), ByShape.mark32, ByShape.mark210, ByShape.template399, [
       (EN.Certificate.SharedKeys.v29141,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove291),
       (EN.Certificate.SharedKeys.v35913,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove891)]⟩,
     ⟨(blockIndex 32), (blockIndex 211), ByShape.mark32, ByShape.mark211, ByShape.template399, [
       (EN.Certificate.SharedKeys.v29143,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove291),
       (EN.Certificate.SharedKeys.v35914,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove891)]⟩,
     ⟨(blockIndex 32), (blockIndex 212), ByShape.mark32, ByShape.mark212, ByShape.template399, [
       (EN.Certificate.SharedKeys.v29142,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove291),
       (EN.Certificate.SharedKeys.v35912,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove891)]⟩,
     ⟨(blockIndex 32), (blockIndex 213), ByShape.mark32, ByShape.mark213, ByShape.template399, [
       (EN.Certificate.SharedKeys.v29146,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove291),
       (EN.Certificate.SharedKeys.v35917,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove891)]⟩,
     ⟨(blockIndex 32), (blockIndex 214), ByShape.mark32, ByShape.mark214, ByShape.template399, [
       (EN.Certificate.SharedKeys.v29145,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove291),
       (EN.Certificate.SharedKeys.v35915,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove891)]⟩,
     ⟨(blockIndex 32), (blockIndex 215), ByShape.mark32, ByShape.mark215, ByShape.template399, [
       (EN.Certificate.SharedKeys.v29147,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove291),
       (EN.Certificate.SharedKeys.v35916,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove891)]⟩,
     ⟨(blockIndex 32), (blockIndex 216), ByShape.mark32, ByShape.mark216, ByShape.template400, [
       (EN.Certificate.SharedKeys.v29413,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove292),
       (EN.Certificate.SharedKeys.v35960,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove893)]⟩,
     ⟨(blockIndex 32), (blockIndex 217), ByShape.mark32, ByShape.mark217, ByShape.template400, [
       (EN.Certificate.SharedKeys.v29416,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove292),
       (EN.Certificate.SharedKeys.v35962,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove893)]⟩,
     ⟨(blockIndex 32), (blockIndex 218), ByShape.mark32, ByShape.mark218, ByShape.template400, [
       (EN.Certificate.SharedKeys.v29415,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove292),
       (EN.Certificate.SharedKeys.v35963,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove893)]⟩,
     ⟨(blockIndex 32), (blockIndex 219), ByShape.mark32, ByShape.mark219, ByShape.template400, [
       (EN.Certificate.SharedKeys.v29414,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove292),
       (EN.Certificate.SharedKeys.v35961,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove893)]⟩,
     ⟨(blockIndex 32), (blockIndex 220), ByShape.mark32, ByShape.mark220, ByShape.template400, [
       (EN.Certificate.SharedKeys.v29418,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove292),
       (EN.Certificate.SharedKeys.v35965,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove893)]⟩,
     ⟨(blockIndex 32), (blockIndex 221), ByShape.mark32, ByShape.mark221, ByShape.template400, [
       (EN.Certificate.SharedKeys.v29420,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove292),
       (EN.Certificate.SharedKeys.v35966,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove893)]⟩,
     ⟨(blockIndex 32), (blockIndex 222), ByShape.mark32, ByShape.mark222, ByShape.template400, [
       (EN.Certificate.SharedKeys.v29419,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove292),
       (EN.Certificate.SharedKeys.v35964,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove893)]⟩,
     ⟨(blockIndex 32), (blockIndex 223), ByShape.mark32, ByShape.mark223, ByShape.template400, [
       (EN.Certificate.SharedKeys.v29423,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove292),
       (EN.Certificate.SharedKeys.v35969,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove893)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives4800
end
end
end
