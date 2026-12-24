/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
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
public import LeanPool.ErdosNesetril.Replay.Keys.P010
public import LeanPool.ErdosNesetril.Replay.Keys.P011
public import LeanPool.ErdosNesetril.Replay.Keys.P012
public import LeanPool.ErdosNesetril.Replay.Keys.P013
public import LeanPool.ErdosNesetril.Replay.Keys.P014
public import LeanPool.ErdosNesetril.Replay.Keys.P015
public import LeanPool.ErdosNesetril.Replay.Keys.P016
public import LeanPool.ErdosNesetril.Replay.Keys.P029
public import LeanPool.ErdosNesetril.Replay.Keys.P030
public import LeanPool.ErdosNesetril.Replay.Keys.P031
public import LeanPool.ErdosNesetril.Replay.Keys.P057
public import LeanPool.ErdosNesetril.Replay.Keys.P058
public import LeanPool.ErdosNesetril.Replay.Keys.P059
public import LeanPool.ErdosNesetril.Replay.Keys.P060
public import LeanPool.ErdosNesetril.Replay.Keys.P032
public import LeanPool.ErdosNesetril.Replay.Keys.P033
public import LeanPool.ErdosNesetril.Replay.Keys.P034
public import LeanPool.ErdosNesetril.Replay.Keys.P035

/-! Check a batch of rooted flag data and its contribution to the gluing sum. -/

@[expose] public section

/- ENReplay.Batches.ProofsBlock316.B0000 -/
section
section
section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives0000


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 0), (blockIndex 0), ByShape.mark0, ByShape.mark0, ByShape.template0, [
      (EN.Certificate.SharedKeys.v00876,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 1), ByShape.mark0, ByShape.mark1, ByShape.template0, [
       (EN.Certificate.SharedKeys.v00892,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 2), ByShape.mark0, ByShape.mark2, ByShape.template0, [
       (EN.Certificate.SharedKeys.v00904,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 4), ByShape.mark0, ByShape.mark4, ByShape.template0, [
       (EN.Certificate.SharedKeys.v00925,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 5), ByShape.mark0, ByShape.mark5, ByShape.template1, [
       (EN.Certificate.SharedKeys.v00887,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 6), ByShape.mark0, ByShape.mark6, ByShape.template2, [
       (EN.Certificate.SharedKeys.v03834,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 0), (blockIndex 7), ByShape.mark0, ByShape.mark7, ByShape.template1, [
       (EN.Certificate.SharedKeys.v00900,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 8), ByShape.mark0, ByShape.mark8, ByShape.template2, [
       (EN.Certificate.SharedKeys.v03839,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 0), (blockIndex 9), ByShape.mark0, ByShape.mark9, ByShape.template1, [
       (EN.Certificate.SharedKeys.v00919,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 10), ByShape.mark0, ByShape.mark10, ByShape.template2, [
       (EN.Certificate.SharedKeys.v03843,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 0), (blockIndex 13), ByShape.mark0, ByShape.mark13, ByShape.template2, [
       (EN.Certificate.SharedKeys.v03843,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove7)]⟩,
     ⟨(blockIndex 0), (blockIndex 14), ByShape.mark0, ByShape.mark14, ByShape.template1, [
       (EN.Certificate.SharedKeys.v00936,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 15), ByShape.mark0, ByShape.mark15, ByShape.template2, [
       (EN.Certificate.SharedKeys.v03849,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 0), (blockIndex 16), ByShape.mark0, ByShape.mark16, ByShape.template3, [
       (EN.Certificate.SharedKeys.v00883,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 17), ByShape.mark0, ByShape.mark17, ByShape.template4, [
       (EN.Certificate.SharedKeys.v03967,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 0), (blockIndex 18), ByShape.mark0, ByShape.mark18, ByShape.template3, [
       (EN.Certificate.SharedKeys.v00896,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 0), (blockIndex 19), ByShape.mark0, ByShape.mark19, ByShape.template4, [
       (EN.Certificate.SharedKeys.v03973,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 0), (blockIndex 20), ByShape.mark0, ByShape.mark20, ByShape.template3, [
       (EN.Certificate.SharedKeys.v00914,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 21), ByShape.mark0, ByShape.mark21, ByShape.template4, [
       (EN.Certificate.SharedKeys.v03979,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 0), (blockIndex 24), ByShape.mark0, ByShape.mark24, ByShape.template3, [
       (EN.Certificate.SharedKeys.v00932,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 25), ByShape.mark0, ByShape.mark25, ByShape.template4, [
       (EN.Certificate.SharedKeys.v03986,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 0), (blockIndex 26), ByShape.mark0, ByShape.mark26, ByShape.template4, [
       (EN.Certificate.SharedKeys.v03992,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 0), (blockIndex 27), ByShape.mark0, ByShape.mark27, ByShape.template5, [
       (EN.Certificate.SharedKeys.v04127,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove15)]⟩,
     ⟨(blockIndex 0), (blockIndex 28), ByShape.mark0, ByShape.mark28, ByShape.template5, [
       (EN.Certificate.SharedKeys.v04132,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove15)]⟩,
     ⟨(blockIndex 0), (blockIndex 29), ByShape.mark0, ByShape.mark29, ByShape.template5, [
       (EN.Certificate.SharedKeys.v04138,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove15)]⟩,
     ⟨(blockIndex 0), (blockIndex 31), ByShape.mark0, ByShape.mark31, ByShape.template5, [
       (EN.Certificate.SharedKeys.v04132,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove17)]⟩,
     ⟨(blockIndex 0), (blockIndex 32), ByShape.mark0, ByShape.mark32, ByShape.template5, [
       (EN.Certificate.SharedKeys.v04144,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove15)]⟩,
     ⟨(blockIndex 0), (blockIndex 33), ByShape.mark0, ByShape.mark33, ByShape.template5, [
       (EN.Certificate.SharedKeys.v04144,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove17)]⟩,
     ⟨(blockIndex 0), (blockIndex 34), ByShape.mark0, ByShape.mark34, ByShape.template6, [
       (EN.Certificate.SharedKeys.v00880,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 35), ByShape.mark0, ByShape.mark35, ByShape.template7, [
       (EN.Certificate.SharedKeys.v03998,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 0), (blockIndex 36), ByShape.mark0, ByShape.mark36, ByShape.template6, [
       (EN.Certificate.SharedKeys.v00896,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 37), ByShape.mark0, ByShape.mark37, ByShape.template7, [
       (EN.Certificate.SharedKeys.v03973,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove19)]⟩] (by
       checked_rfl)

/-- The checked representative for flag-pair orbit 0. -/
noncomputable def representative0 : VerifiedFlagAction.Representative block root flagsPresent :=
  representativesPart[0]' (by decide +kernel)

end EN.Certificate.ReplayFlagActions.Block316.Representatives0000
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives0032


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 0), (blockIndex 38), ByShape.mark0, ByShape.mark38, ByShape.template6, [
      (EN.Certificate.SharedKeys.v00910,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 39), ByShape.mark0, ByShape.mark39, ByShape.template7, [
       (EN.Certificate.SharedKeys.v04004,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 0), (blockIndex 42), ByShape.mark0, ByShape.mark42, ByShape.template6, [
       (EN.Certificate.SharedKeys.v00929,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 43), ByShape.mark0, ByShape.mark43, ByShape.template7, [
       (EN.Certificate.SharedKeys.v04011,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 0), (blockIndex 44), ByShape.mark0, ByShape.mark44, ByShape.template7, [
       (EN.Certificate.SharedKeys.v04017,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 0), (blockIndex 45), ByShape.mark0, ByShape.mark45, ByShape.template8, [
       (EN.Certificate.SharedKeys.v04150,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 0), (blockIndex 46), ByShape.mark0, ByShape.mark46, ByShape.template8, [
       (EN.Certificate.SharedKeys.v04132,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 0), (blockIndex 47), ByShape.mark0, ByShape.mark47, ByShape.template8, [
       (EN.Certificate.SharedKeys.v04161,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 0), (blockIndex 49), ByShape.mark0, ByShape.mark49, ByShape.template8, [
       (EN.Certificate.SharedKeys.v04156,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 0), (blockIndex 50), ByShape.mark0, ByShape.mark50, ByShape.template8, [
       (EN.Certificate.SharedKeys.v04168,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 0), (blockIndex 51), ByShape.mark0, ByShape.mark51, ByShape.template8, [
       (EN.Certificate.SharedKeys.v04174,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 0), (blockIndex 52), ByShape.mark0, ByShape.mark52, ByShape.template9, [
       (EN.Certificate.SharedKeys.v04560,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 0), (blockIndex 53), ByShape.mark0, ByShape.mark53, ByShape.template9, [
       (EN.Certificate.SharedKeys.v04566,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 0), (blockIndex 54), ByShape.mark0, ByShape.mark54, ByShape.template9, [
       (EN.Certificate.SharedKeys.v04571,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 0), (blockIndex 56), ByShape.mark0, ByShape.mark56, ByShape.template9, [
       (EN.Certificate.SharedKeys.v04578,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 0), (blockIndex 57), ByShape.mark0, ByShape.mark57, ByShape.template9, [
       (EN.Certificate.SharedKeys.v04584,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 0), (blockIndex 58), ByShape.mark0, ByShape.mark58, ByShape.template9, [
       (EN.Certificate.SharedKeys.v04590,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 0), (blockIndex 59), ByShape.mark0, ByShape.mark59, ByShape.template10, [
       (EN.Certificate.SharedKeys.v04642,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 0), (blockIndex 60), ByShape.mark0, ByShape.mark60, ByShape.template10, [
       (EN.Certificate.SharedKeys.v04647,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 0), (blockIndex 61), ByShape.mark0, ByShape.mark61, ByShape.template10, [
       (EN.Certificate.SharedKeys.v04652,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 0), (blockIndex 63), ByShape.mark0, ByShape.mark63, ByShape.template10, [
       (EN.Certificate.SharedKeys.v04647,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 0), (blockIndex 64), ByShape.mark0, ByShape.mark64, ByShape.template10, [
       (EN.Certificate.SharedKeys.v04658,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 0), (blockIndex 65), ByShape.mark0, ByShape.mark65, ByShape.template10, [
       (EN.Certificate.SharedKeys.v04658,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 0), (blockIndex 66), ByShape.mark0, ByShape.mark66, ByShape.template10, [
       (EN.Certificate.SharedKeys.v04664,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 0), (blockIndex 67), ByShape.mark0, ByShape.mark67, ByShape.template11, [
       (EN.Certificate.SharedKeys.v00877,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 0), (blockIndex 68), ByShape.mark0, ByShape.mark68, ByShape.template12, [
       (EN.Certificate.SharedKeys.v04782,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 0), (blockIndex 69), ByShape.mark0, ByShape.mark69, ByShape.template11, [
       (EN.Certificate.SharedKeys.v00893,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 0), (blockIndex 70), ByShape.mark0, ByShape.mark70, ByShape.template12, [
       (EN.Certificate.SharedKeys.v04789,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 0), (blockIndex 71), ByShape.mark0, ByShape.mark71, ByShape.template11, [
       (EN.Certificate.SharedKeys.v00907,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 0), (blockIndex 72), ByShape.mark0, ByShape.mark72, ByShape.template12, [
       (EN.Certificate.SharedKeys.v04757,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 0), (blockIndex 73), ByShape.mark0, ByShape.mark73, ByShape.template11, [
       (EN.Certificate.SharedKeys.v00905,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 0), (blockIndex 74), ByShape.mark0, ByShape.mark74, ByShape.template12, [
       (EN.Certificate.SharedKeys.v04795,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove36)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives0032
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives0064


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 0), (blockIndex 75), ByShape.mark0, ByShape.mark75, ByShape.template11, [
      (EN.Certificate.SharedKeys.v00926,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 0), (blockIndex 76), ByShape.mark0, ByShape.mark76, ByShape.template12, [
       (EN.Certificate.SharedKeys.v04809,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 0), (blockIndex 77), ByShape.mark0, ByShape.mark77, ByShape.template12, [
       (EN.Certificate.SharedKeys.v04802,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 0), (blockIndex 78), ByShape.mark0, ByShape.mark78, ByShape.template13, [
       (EN.Certificate.SharedKeys.v04852,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove38)]⟩,
     ⟨(blockIndex 0), (blockIndex 79), ByShape.mark0, ByShape.mark79, ByShape.template13, [
       (EN.Certificate.SharedKeys.v04863,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove38)]⟩,
     ⟨(blockIndex 0), (blockIndex 80), ByShape.mark0, ByShape.mark80, ByShape.template13, [
       (EN.Certificate.SharedKeys.v04858,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 0), (blockIndex 81), ByShape.mark0, ByShape.mark81, ByShape.template13, [
       (EN.Certificate.SharedKeys.v04868,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove38)]⟩,
     ⟨(blockIndex 0), (blockIndex 82), ByShape.mark0, ByShape.mark82, ByShape.template13, [
       (EN.Certificate.SharedKeys.v04858,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 0), (blockIndex 83), ByShape.mark0, ByShape.mark83, ByShape.template13, [
       (EN.Certificate.SharedKeys.v04874,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove38)]⟩,
     ⟨(blockIndex 0), (blockIndex 84), ByShape.mark0, ByShape.mark84, ByShape.template13, [
       (EN.Certificate.SharedKeys.v04880,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove38)]⟩,
     ⟨(blockIndex 0), (blockIndex 85), ByShape.mark0, ByShape.mark85, ByShape.template14, [
       (EN.Certificate.SharedKeys.v05490,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 0), (blockIndex 86), ByShape.mark0, ByShape.mark86, ByShape.template14, [
       (EN.Certificate.SharedKeys.v05504,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 0), (blockIndex 87), ByShape.mark0, ByShape.mark87, ByShape.template14, [
       (EN.Certificate.SharedKeys.v05497,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 0), (blockIndex 88), ByShape.mark0, ByShape.mark88, ByShape.template14, [
       (EN.Certificate.SharedKeys.v05511,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 0), (blockIndex 89), ByShape.mark0, ByShape.mark89, ByShape.template14, [
       (EN.Certificate.SharedKeys.v05525,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 0), (blockIndex 90), ByShape.mark0, ByShape.mark90, ByShape.template14, [
       (EN.Certificate.SharedKeys.v05518,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 0), (blockIndex 91), ByShape.mark0, ByShape.mark91, ByShape.template14, [
       (EN.Certificate.SharedKeys.v05532,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 0), (blockIndex 92), ByShape.mark0, ByShape.mark92, ByShape.template15, [
       (EN.Certificate.SharedKeys.v05686,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 0), (blockIndex 93), ByShape.mark0, ByShape.mark93, ByShape.template15, [
       (EN.Certificate.SharedKeys.v05705,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 0), (blockIndex 94), ByShape.mark0, ByShape.mark94, ByShape.template15, [
       (EN.Certificate.SharedKeys.v05698,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 0), (blockIndex 95), ByShape.mark0, ByShape.mark95, ByShape.template15, [
       (EN.Certificate.SharedKeys.v05712,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 0), (blockIndex 96), ByShape.mark0, ByShape.mark96, ByShape.template15, [
       (EN.Certificate.SharedKeys.v05693,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 0), (blockIndex 97), ByShape.mark0, ByShape.mark97, ByShape.template15, [
       (EN.Certificate.SharedKeys.v05726,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 0), (blockIndex 98), ByShape.mark0, ByShape.mark98, ByShape.template15, [
       (EN.Certificate.SharedKeys.v05719,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 0), (blockIndex 99), ByShape.mark0, ByShape.mark99, ByShape.template15, [
       (EN.Certificate.SharedKeys.v05733,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 0), (blockIndex 100), ByShape.mark0, ByShape.mark100, ByShape.template16, [
       (EN.Certificate.SharedKeys.v05581,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove49)]⟩,
     ⟨(blockIndex 0), (blockIndex 101), ByShape.mark0, ByShape.mark101, ByShape.template16, [
       (EN.Certificate.SharedKeys.v05504,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove49)]⟩,
     ⟨(blockIndex 0), (blockIndex 102), ByShape.mark0, ByShape.mark102, ByShape.template16, [
       (EN.Certificate.SharedKeys.v05546,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove49)]⟩,
     ⟨(blockIndex 0), (blockIndex 103), ByShape.mark0, ByShape.mark103, ByShape.template16, [
       (EN.Certificate.SharedKeys.v05588,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove49)]⟩,
     ⟨(blockIndex 0), (blockIndex 104), ByShape.mark0, ByShape.mark104, ByShape.template16, [
       (EN.Certificate.SharedKeys.v05602,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove49)]⟩,
     ⟨(blockIndex 0), (blockIndex 105), ByShape.mark0, ByShape.mark105, ByShape.template16, [
       (EN.Certificate.SharedKeys.v05595,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove49)]⟩,
     ⟨(blockIndex 0), (blockIndex 106), ByShape.mark0, ByShape.mark106, ByShape.template16, [
       (EN.Certificate.SharedKeys.v05609,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove49)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives0064
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives0096


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 0), (blockIndex 107), ByShape.mark0, ByShape.mark107, ByShape.template17, [
      (EN.Certificate.SharedKeys.v05740,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove50)]⟩,
     ⟨(blockIndex 0), (blockIndex 108), ByShape.mark0, ByShape.mark108, ByShape.template17, [
       (EN.Certificate.SharedKeys.v05705,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove51)]⟩,
     ⟨(blockIndex 0), (blockIndex 109), ByShape.mark0, ByShape.mark109, ByShape.template17, [
       (EN.Certificate.SharedKeys.v05747,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove51)]⟩,
     ⟨(blockIndex 0), (blockIndex 110), ByShape.mark0, ByShape.mark110, ByShape.template17, [
       (EN.Certificate.SharedKeys.v05752,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove50)]⟩,
     ⟨(blockIndex 0), (blockIndex 111), ByShape.mark0, ByShape.mark111, ByShape.template17, [
       (EN.Certificate.SharedKeys.v05698,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove50)]⟩,
     ⟨(blockIndex 0), (blockIndex 112), ByShape.mark0, ByShape.mark112, ByShape.template17, [
       (EN.Certificate.SharedKeys.v05773,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove50)]⟩,
     ⟨(blockIndex 0), (blockIndex 113), ByShape.mark0, ByShape.mark113, ByShape.template17, [
       (EN.Certificate.SharedKeys.v05759,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove50)]⟩,
     ⟨(blockIndex 0), (blockIndex 114), ByShape.mark0, ByShape.mark114, ByShape.template17, [
       (EN.Certificate.SharedKeys.v05766,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove50)]⟩,
     ⟨(blockIndex 0), (blockIndex 115), ByShape.mark0, ByShape.mark115, ByShape.template18, [
       (EN.Certificate.SharedKeys.v06655,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove52)]⟩,
     ⟨(blockIndex 0), (blockIndex 116), ByShape.mark0, ByShape.mark116, ByShape.template18, [
       (EN.Certificate.SharedKeys.v06662,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove52)]⟩,
     ⟨(blockIndex 0), (blockIndex 117), ByShape.mark0, ByShape.mark117, ByShape.template18, [
       (EN.Certificate.SharedKeys.v06668,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove52)]⟩,
     ⟨(blockIndex 0), (blockIndex 118), ByShape.mark0, ByShape.mark118, ByShape.template18, [
       (EN.Certificate.SharedKeys.v06675,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove52)]⟩,
     ⟨(blockIndex 0), (blockIndex 119), ByShape.mark0, ByShape.mark119, ByShape.template18, [
       (EN.Certificate.SharedKeys.v06703,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove52)]⟩,
     ⟨(blockIndex 0), (blockIndex 120), ByShape.mark0, ByShape.mark120, ByShape.template18, [
       (EN.Certificate.SharedKeys.v06682,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove52)]⟩,
     ⟨(blockIndex 0), (blockIndex 121), ByShape.mark0, ByShape.mark121, ByShape.template18, [
       (EN.Certificate.SharedKeys.v06689,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove52)]⟩,
     ⟨(blockIndex 0), (blockIndex 122), ByShape.mark0, ByShape.mark122, ByShape.template18, [
       (EN.Certificate.SharedKeys.v06696,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove52)]⟩,
     ⟨(blockIndex 0), (blockIndex 123), ByShape.mark0, ByShape.mark123, ByShape.template19, [
       (EN.Certificate.SharedKeys.v06855,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove54)]⟩,
     ⟨(blockIndex 0), (blockIndex 124), ByShape.mark0, ByShape.mark124, ByShape.template19, [
       (EN.Certificate.SharedKeys.v06862,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove54)]⟩,
     ⟨(blockIndex 0), (blockIndex 125), ByShape.mark0, ByShape.mark125, ByShape.template19, [
       (EN.Certificate.SharedKeys.v06868,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove54)]⟩,
     ⟨(blockIndex 0), (blockIndex 126), ByShape.mark0, ByShape.mark126, ByShape.template19, [
       (EN.Certificate.SharedKeys.v06875,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove54)]⟩,
     ⟨(blockIndex 0), (blockIndex 127), ByShape.mark0, ByShape.mark127, ByShape.template19, [
       (EN.Certificate.SharedKeys.v06817,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove54)]⟩,
     ⟨(blockIndex 0), (blockIndex 128), ByShape.mark0, ByShape.mark128, ByShape.template19, [
       (EN.Certificate.SharedKeys.v06903,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove54)]⟩,
     ⟨(blockIndex 0), (blockIndex 129), ByShape.mark0, ByShape.mark129, ByShape.template19, [
       (EN.Certificate.SharedKeys.v06882,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove54)]⟩,
     ⟨(blockIndex 0), (blockIndex 130), ByShape.mark0, ByShape.mark130, ByShape.template19, [
       (EN.Certificate.SharedKeys.v06889,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove54)]⟩,
     ⟨(blockIndex 0), (blockIndex 131), ByShape.mark0, ByShape.mark131, ByShape.template19, [
       (EN.Certificate.SharedKeys.v06896,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove54)]⟩,
     ⟨(blockIndex 0), (blockIndex 197), ByShape.mark0, ByShape.mark197, ByShape.template20, [
       (EN.Certificate.SharedKeys.v07215,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove75)]⟩,
     ⟨(blockIndex 0), (blockIndex 198), ByShape.mark0, ByShape.mark198, ByShape.template20, [
       (EN.Certificate.SharedKeys.v07221,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove75)]⟩,
     ⟨(blockIndex 0), (blockIndex 199), ByShape.mark0, ByShape.mark199, ByShape.template20, [
       (EN.Certificate.SharedKeys.v07226,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove75)]⟩,
     ⟨(blockIndex 0), (blockIndex 201), ByShape.mark0, ByShape.mark201, ByShape.template20, [
       (EN.Certificate.SharedKeys.v07240,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove75)]⟩,
     ⟨(blockIndex 0), (blockIndex 202), ByShape.mark0, ByShape.mark202, ByShape.template20, [
       (EN.Certificate.SharedKeys.v07233,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove75)]⟩,
     ⟨(blockIndex 0), (blockIndex 204), ByShape.mark0, ByShape.mark204, ByShape.template21, [
       (EN.Certificate.SharedKeys.v07325,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove78)]⟩,
     ⟨(blockIndex 0), (blockIndex 205), ByShape.mark0, ByShape.mark205, ByShape.template21, [
       (EN.Certificate.SharedKeys.v07331,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove78)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives0096
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives0128


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 0), (blockIndex 206), ByShape.mark0, ByShape.mark206, ByShape.template21, [
      (EN.Certificate.SharedKeys.v07336,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove78)]⟩,
     ⟨(blockIndex 0), (blockIndex 208), ByShape.mark0, ByShape.mark208, ByShape.template21, [
       (EN.Certificate.SharedKeys.v07302,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove78)]⟩,
     ⟨(blockIndex 0), (blockIndex 209), ByShape.mark0, ByShape.mark209, ByShape.template21, [
       (EN.Certificate.SharedKeys.v07350,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove78)]⟩,
     ⟨(blockIndex 0), (blockIndex 210), ByShape.mark0, ByShape.mark210, ByShape.template21, [
       (EN.Certificate.SharedKeys.v07343,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove78)]⟩,
     ⟨(blockIndex 0), (blockIndex 212), ByShape.mark0, ByShape.mark212, ByShape.template22, [
       (EN.Certificate.SharedKeys.v07711,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove81)]⟩,
     ⟨(blockIndex 0), (blockIndex 213), ByShape.mark0, ByShape.mark213, ByShape.template22, [
       (EN.Certificate.SharedKeys.v07717,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove81)]⟩,
     ⟨(blockIndex 0), (blockIndex 214), ByShape.mark0, ByShape.mark214, ByShape.template22, [
       (EN.Certificate.SharedKeys.v07723,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove81)]⟩,
     ⟨(blockIndex 0), (blockIndex 216), ByShape.mark0, ByShape.mark216, ByShape.template22, [
       (EN.Certificate.SharedKeys.v07743,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove81)]⟩,
     ⟨(blockIndex 0), (blockIndex 217), ByShape.mark0, ByShape.mark217, ByShape.template22, [
       (EN.Certificate.SharedKeys.v07730,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove81)]⟩,
     ⟨(blockIndex 0), (blockIndex 218), ByShape.mark0, ByShape.mark218, ByShape.template22, [
       (EN.Certificate.SharedKeys.v07736,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove81)]⟩,
     ⟨(blockIndex 0), (blockIndex 220), ByShape.mark0, ByShape.mark220, ByShape.template23, [
       (EN.Certificate.SharedKeys.v07911,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove83)]⟩,
     ⟨(blockIndex 0), (blockIndex 221), ByShape.mark0, ByShape.mark221, ByShape.template23, [
       (EN.Certificate.SharedKeys.v07917,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove83)]⟩,
     ⟨(blockIndex 0), (blockIndex 222), ByShape.mark0, ByShape.mark222, ByShape.template23, [
       (EN.Certificate.SharedKeys.v07923,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove83)]⟩,
     ⟨(blockIndex 0), (blockIndex 224), ByShape.mark0, ByShape.mark224, ByShape.template23, [
       (EN.Certificate.SharedKeys.v07873,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove83)]⟩,
     ⟨(blockIndex 0), (blockIndex 225), ByShape.mark0, ByShape.mark225, ByShape.template23, [
       (EN.Certificate.SharedKeys.v07943,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove83)]⟩,
     ⟨(blockIndex 0), (blockIndex 226), ByShape.mark0, ByShape.mark226, ByShape.template23, [
       (EN.Certificate.SharedKeys.v07930,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove83)]⟩,
     ⟨(blockIndex 0), (blockIndex 227), ByShape.mark0, ByShape.mark227, ByShape.template23, [
       (EN.Certificate.SharedKeys.v07936,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove83)]⟩,
     ⟨(blockIndex 0), (blockIndex 229), ByShape.mark0, ByShape.mark229, ByShape.template24, [
       (EN.Certificate.SharedKeys.v07749,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove85)]⟩,
     ⟨(blockIndex 0), (blockIndex 230), ByShape.mark0, ByShape.mark230, ByShape.template24, [
       (EN.Certificate.SharedKeys.v07717,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove85)]⟩,
     ⟨(blockIndex 0), (blockIndex 231), ByShape.mark0, ByShape.mark231, ByShape.template24, [
       (EN.Certificate.SharedKeys.v07755,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove85)]⟩,
     ⟨(blockIndex 0), (blockIndex 233), ByShape.mark0, ByShape.mark233, ByShape.template24, [
       (EN.Certificate.SharedKeys.v07775,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove85)]⟩,
     ⟨(blockIndex 0), (blockIndex 234), ByShape.mark0, ByShape.mark234, ByShape.template24, [
       (EN.Certificate.SharedKeys.v07762,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove85)]⟩,
     ⟨(blockIndex 0), (blockIndex 235), ByShape.mark0, ByShape.mark235, ByShape.template24, [
       (EN.Certificate.SharedKeys.v07768,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove85)]⟩,
     ⟨(blockIndex 0), (blockIndex 237), ByShape.mark0, ByShape.mark237, ByShape.template25, [
       (EN.Certificate.SharedKeys.v07949,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove87)]⟩,
     ⟨(blockIndex 0), (blockIndex 238), ByShape.mark0, ByShape.mark238, ByShape.template25, [
       (EN.Certificate.SharedKeys.v07917,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove87)]⟩,
     ⟨(blockIndex 0), (blockIndex 239), ByShape.mark0, ByShape.mark239, ByShape.template25, [
       (EN.Certificate.SharedKeys.v07955,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove87)]⟩,
     ⟨(blockIndex 0), (blockIndex 241), ByShape.mark0, ByShape.mark241, ByShape.template25, [
       (EN.Certificate.SharedKeys.v07879,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove87)]⟩,
     ⟨(blockIndex 0), (blockIndex 242), ByShape.mark0, ByShape.mark242, ByShape.template25, [
       (EN.Certificate.SharedKeys.v07975,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove87)]⟩,
     ⟨(blockIndex 0), (blockIndex 243), ByShape.mark0, ByShape.mark243, ByShape.template25, [
       (EN.Certificate.SharedKeys.v07962,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove87)]⟩,
     ⟨(blockIndex 0), (blockIndex 244), ByShape.mark0, ByShape.mark244, ByShape.template25, [
       (EN.Certificate.SharedKeys.v07968,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove87)]⟩,
     ⟨(blockIndex 0), (blockIndex 246), ByShape.mark0, ByShape.mark246, ByShape.template26, [
       (EN.Certificate.SharedKeys.v08067,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove89)]⟩,
     ⟨(blockIndex 0), (blockIndex 247), ByShape.mark0, ByShape.mark247, ByShape.template26, [
       (EN.Certificate.SharedKeys.v08073,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove89)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives0128
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives0160


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 0), (blockIndex 248), ByShape.mark0, ByShape.mark248, ByShape.template26, [
      (EN.Certificate.SharedKeys.v08078,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove89)]⟩,
     ⟨(blockIndex 0), (blockIndex 250), ByShape.mark0, ByShape.mark250, ByShape.template26, [
       (EN.Certificate.SharedKeys.v08101,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove89)]⟩,
     ⟨(blockIndex 0), (blockIndex 251), ByShape.mark0, ByShape.mark251, ByShape.template26, [
       (EN.Certificate.SharedKeys.v08085,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove89)]⟩,
     ⟨(blockIndex 0), (blockIndex 252), ByShape.mark0, ByShape.mark252, ByShape.template26, [
       (EN.Certificate.SharedKeys.v08090,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove89)]⟩,
     ⟨(blockIndex 0), (blockIndex 253), ByShape.mark0, ByShape.mark253, ByShape.template26, [
       (EN.Certificate.SharedKeys.v08094,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove89)]⟩,
     ⟨(blockIndex 0), (blockIndex 255), ByShape.mark0, ByShape.mark255, ByShape.template27, [
       (EN.Certificate.SharedKeys.v08157,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove95)]⟩,
     ⟨(blockIndex 0), (blockIndex 256), ByShape.mark0, ByShape.mark256, ByShape.template27, [
       (EN.Certificate.SharedKeys.v08163,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove95)]⟩,
     ⟨(blockIndex 0), (blockIndex 257), ByShape.mark0, ByShape.mark257, ByShape.template27, [
       (EN.Certificate.SharedKeys.v08168,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove95)]⟩,
     ⟨(blockIndex 0), (blockIndex 259), ByShape.mark0, ByShape.mark259, ByShape.template27, [
       (EN.Certificate.SharedKeys.v08141,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove95)]⟩,
     ⟨(blockIndex 0), (blockIndex 260), ByShape.mark0, ByShape.mark260, ByShape.template27, [
       (EN.Certificate.SharedKeys.v08191,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove95)]⟩,
     ⟨(blockIndex 0), (blockIndex 261), ByShape.mark0, ByShape.mark261, ByShape.template27, [
       (EN.Certificate.SharedKeys.v08175,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove95)]⟩,
     ⟨(blockIndex 0), (blockIndex 262), ByShape.mark0, ByShape.mark262, ByShape.template27, [
       (EN.Certificate.SharedKeys.v08180,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove95)]⟩,
     ⟨(blockIndex 0), (blockIndex 263), ByShape.mark0, ByShape.mark263, ByShape.template27, [
       (EN.Certificate.SharedKeys.v08184,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove95)]⟩,
     ⟨(blockIndex 2), (blockIndex 2), ByShape.mark2, ByShape.mark2, ByShape.template0, [
       (EN.Certificate.SharedKeys.v00941,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 2), (blockIndex 3), ByShape.mark2, ByShape.mark3, ByShape.template0, [
       (EN.Certificate.SharedKeys.v00957,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 2), (blockIndex 4), ByShape.mark2, ByShape.mark4, ByShape.template0, [
       (EN.Certificate.SharedKeys.v00969,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 2), (blockIndex 5), ByShape.mark2, ByShape.mark5, ByShape.template1, [
       (EN.Certificate.SharedKeys.v00919,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 2), (blockIndex 6), ByShape.mark2, ByShape.mark6, ByShape.template2, [
       (EN.Certificate.SharedKeys.v03843,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 2), (blockIndex 9), ByShape.mark2, ByShape.mark9, ByShape.template1, [
       (EN.Certificate.SharedKeys.v00952,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 2), (blockIndex 10), ByShape.mark2, ByShape.mark10, ByShape.template2, [
       (EN.Certificate.SharedKeys.v03854,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 2), (blockIndex 11), ByShape.mark2, ByShape.mark11, ByShape.template1, [
       (EN.Certificate.SharedKeys.v00965,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 2), (blockIndex 12), ByShape.mark2, ByShape.mark12, ByShape.template2, [
       (EN.Certificate.SharedKeys.v03859,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 2), (blockIndex 13), ByShape.mark2, ByShape.mark13, ByShape.template2, [
       (EN.Certificate.SharedKeys.v03859,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 2), (blockIndex 14), ByShape.mark2, ByShape.mark14, ByShape.template1, [
       (EN.Certificate.SharedKeys.v00980,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 2), (blockIndex 15), ByShape.mark2, ByShape.mark15, ByShape.template2, [
       (EN.Certificate.SharedKeys.v03864,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 2), (blockIndex 16), ByShape.mark2, ByShape.mark16, ByShape.template3, [
       (EN.Certificate.SharedKeys.v00914,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 2), (blockIndex 17), ByShape.mark2, ByShape.mark17, ByShape.template4, [
       (EN.Certificate.SharedKeys.v03979,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 2), (blockIndex 18), ByShape.mark2, ByShape.mark18, ByShape.template3, [
       (EN.Certificate.SharedKeys.v00910,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 2), (blockIndex 19), ByShape.mark2, ByShape.mark19, ByShape.template4, [
       (EN.Certificate.SharedKeys.v04004,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 2), (blockIndex 20), ByShape.mark2, ByShape.mark20, ByShape.template3, [
       (EN.Certificate.SharedKeys.v00947,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 2), (blockIndex 21), ByShape.mark2, ByShape.mark21, ByShape.template4, [
       (EN.Certificate.SharedKeys.v04023,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 2), (blockIndex 22), ByShape.mark2, ByShape.mark22, ByShape.template3, [
       (EN.Certificate.SharedKeys.v00961,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove2)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives0160
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives0192


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 2), (blockIndex 23), ByShape.mark2, ByShape.mark23, ByShape.template4, [
      (EN.Certificate.SharedKeys.v04030,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 2), (blockIndex 24), ByShape.mark2, ByShape.mark24, ByShape.template3, [
       (EN.Certificate.SharedKeys.v00975,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 2), (blockIndex 25), ByShape.mark2, ByShape.mark25, ByShape.template4, [
       (EN.Certificate.SharedKeys.v04036,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 2), (blockIndex 26), ByShape.mark2, ByShape.mark26, ByShape.template4, [
       (EN.Certificate.SharedKeys.v04043,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 2), (blockIndex 27), ByShape.mark2, ByShape.mark27, ByShape.template5, [
       (EN.Certificate.SharedKeys.v04138,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove15)]⟩,
     ⟨(blockIndex 2), (blockIndex 28), ByShape.mark2, ByShape.mark28, ByShape.template5, [
       (EN.Certificate.SharedKeys.v04161,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove15)]⟩,
     ⟨(blockIndex 2), (blockIndex 29), ByShape.mark2, ByShape.mark29, ByShape.template5, [
       (EN.Certificate.SharedKeys.v04180,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove15)]⟩,
     ⟨(blockIndex 2), (blockIndex 30), ByShape.mark2, ByShape.mark30, ByShape.template5, [
       (EN.Certificate.SharedKeys.v04186,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove15)]⟩,
     ⟨(blockIndex 2), (blockIndex 31), ByShape.mark2, ByShape.mark31, ByShape.template5, [
       (EN.Certificate.SharedKeys.v04161,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove17)]⟩,
     ⟨(blockIndex 2), (blockIndex 32), ByShape.mark2, ByShape.mark32, ByShape.template5, [
       (EN.Certificate.SharedKeys.v04191,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove15)]⟩,
     ⟨(blockIndex 2), (blockIndex 33), ByShape.mark2, ByShape.mark33, ByShape.template5, [
       (EN.Certificate.SharedKeys.v04191,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove17)]⟩,
     ⟨(blockIndex 2), (blockIndex 52), ByShape.mark2, ByShape.mark52, ByShape.template9, [
       (EN.Certificate.SharedKeys.v04571,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 2), (blockIndex 54), ByShape.mark2, ByShape.mark54, ByShape.template9, [
       (EN.Certificate.SharedKeys.v04596,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 2), (blockIndex 55), ByShape.mark2, ByShape.mark55, ByShape.template9, [
       (EN.Certificate.SharedKeys.v04602,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 2), (blockIndex 56), ByShape.mark2, ByShape.mark56, ByShape.template9, [
       (EN.Certificate.SharedKeys.v04607,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 2), (blockIndex 57), ByShape.mark2, ByShape.mark57, ByShape.template9, [
       (EN.Certificate.SharedKeys.v04613,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 2), (blockIndex 59), ByShape.mark2, ByShape.mark59, ByShape.template10, [
       (EN.Certificate.SharedKeys.v04652,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 2), (blockIndex 61), ByShape.mark2, ByShape.mark61, ByShape.template10, [
       (EN.Certificate.SharedKeys.v04669,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 2), (blockIndex 62), ByShape.mark2, ByShape.mark62, ByShape.template10, [
       (EN.Certificate.SharedKeys.v04674,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 2), (blockIndex 63), ByShape.mark2, ByShape.mark63, ByShape.template10, [
       (EN.Certificate.SharedKeys.v04652,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 2), (blockIndex 64), ByShape.mark2, ByShape.mark64, ByShape.template10, [
       (EN.Certificate.SharedKeys.v04678,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 2), (blockIndex 65), ByShape.mark2, ByShape.mark65, ByShape.template10, [
       (EN.Certificate.SharedKeys.v04678,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 2), (blockIndex 67), ByShape.mark2, ByShape.mark67, ByShape.template11, [
       (EN.Certificate.SharedKeys.v00907,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 2), (blockIndex 68), ByShape.mark2, ByShape.mark68, ByShape.template12, [
       (EN.Certificate.SharedKeys.v04757,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 2), (blockIndex 71), ByShape.mark2, ByShape.mark71, ByShape.template11, [
       (EN.Certificate.SharedKeys.v00944,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 2), (blockIndex 72), ByShape.mark2, ByShape.mark72, ByShape.template12, [
       (EN.Certificate.SharedKeys.v04751,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 2), (blockIndex 73), ByShape.mark2, ByShape.mark73, ByShape.template11, [
       (EN.Certificate.SharedKeys.v00958,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 2), (blockIndex 74), ByShape.mark2, ByShape.mark74, ByShape.template12, [
       (EN.Certificate.SharedKeys.v04764,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 2), (blockIndex 75), ByShape.mark2, ByShape.mark75, ByShape.template11, [
       (EN.Certificate.SharedKeys.v00972,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 2), (blockIndex 76), ByShape.mark2, ByShape.mark76, ByShape.template12, [
       (EN.Certificate.SharedKeys.v04776,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 2), (blockIndex 77), ByShape.mark2, ByShape.mark77, ByShape.template12, [
       (EN.Certificate.SharedKeys.v04770,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 2), (blockIndex 78), ByShape.mark2, ByShape.mark78, ByShape.template13, [
       (EN.Certificate.SharedKeys.v04858,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove40)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives0192
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives0224


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 2), (blockIndex 80), ByShape.mark2, ByShape.mark80, ByShape.template13, [
      (EN.Certificate.SharedKeys.v04852,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 2), (blockIndex 81), ByShape.mark2, ByShape.mark81, ByShape.template13, [
       (EN.Certificate.SharedKeys.v04868,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 2), (blockIndex 82), ByShape.mark2, ByShape.mark82, ByShape.template13, [
       (EN.Certificate.SharedKeys.v04863,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 2), (blockIndex 83), ByShape.mark2, ByShape.mark83, ByShape.template13, [
       (EN.Certificate.SharedKeys.v04880,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 2), (blockIndex 84), ByShape.mark2, ByShape.mark84, ByShape.template13, [
       (EN.Certificate.SharedKeys.v04874,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 2), (blockIndex 85), ByShape.mark2, ByShape.mark85, ByShape.template14, [
       (EN.Certificate.SharedKeys.v05497,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 2), (blockIndex 86), ByShape.mark2, ByShape.mark86, ByShape.template14, [
       (EN.Certificate.SharedKeys.v05546,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 2), (blockIndex 87), ByShape.mark2, ByShape.mark87, ByShape.template14, [
       (EN.Certificate.SharedKeys.v05539,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 2), (blockIndex 88), ByShape.mark2, ByShape.mark88, ByShape.template14, [
       (EN.Certificate.SharedKeys.v05553,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 2), (blockIndex 89), ByShape.mark2, ByShape.mark89, ByShape.template14, [
       (EN.Certificate.SharedKeys.v05567,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 2), (blockIndex 90), ByShape.mark2, ByShape.mark90, ByShape.template14, [
       (EN.Certificate.SharedKeys.v05560,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 2), (blockIndex 91), ByShape.mark2, ByShape.mark91, ByShape.template14, [
       (EN.Certificate.SharedKeys.v05574,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 2), (blockIndex 92), ByShape.mark2, ByShape.mark92, ByShape.template15, [
       (EN.Certificate.SharedKeys.v05698,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 2), (blockIndex 93), ByShape.mark2, ByShape.mark93, ByShape.template15, [
       (EN.Certificate.SharedKeys.v05747,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 2), (blockIndex 94), ByShape.mark2, ByShape.mark94, ByShape.template15, [
       (EN.Certificate.SharedKeys.v05740,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 2), (blockIndex 95), ByShape.mark2, ByShape.mark95, ByShape.template15, [
       (EN.Certificate.SharedKeys.v05752,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 2), (blockIndex 96), ByShape.mark2, ByShape.mark96, ByShape.template15, [
       (EN.Certificate.SharedKeys.v05705,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove48)]⟩,
     ⟨(blockIndex 2), (blockIndex 97), ByShape.mark2, ByShape.mark97, ByShape.template15, [
       (EN.Certificate.SharedKeys.v05766,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 2), (blockIndex 98), ByShape.mark2, ByShape.mark98, ByShape.template15, [
       (EN.Certificate.SharedKeys.v05759,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 2), (blockIndex 99), ByShape.mark2, ByShape.mark99, ByShape.template15, [
       (EN.Certificate.SharedKeys.v05773,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 2), (blockIndex 115), ByShape.mark2, ByShape.mark115, ByShape.template18, [
       (EN.Certificate.SharedKeys.v06668,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove52)]⟩,
     ⟨(blockIndex 2), (blockIndex 117), ByShape.mark2, ByShape.mark117, ByShape.template18, [
       (EN.Certificate.SharedKeys.v06710,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove52)]⟩,
     ⟨(blockIndex 2), (blockIndex 118), ByShape.mark2, ByShape.mark118, ByShape.template18, [
       (EN.Certificate.SharedKeys.v06716,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove52)]⟩,
     ⟨(blockIndex 2), (blockIndex 119), ByShape.mark2, ByShape.mark119, ByShape.template18, [
       (EN.Certificate.SharedKeys.v06735,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove52)]⟩,
     ⟨(blockIndex 2), (blockIndex 120), ByShape.mark2, ByShape.mark120, ByShape.template18, [
       (EN.Certificate.SharedKeys.v06722,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove52)]⟩,
     ⟨(blockIndex 2), (blockIndex 122), ByShape.mark2, ByShape.mark122, ByShape.template18, [
       (EN.Certificate.SharedKeys.v06729,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove52)]⟩,
     ⟨(blockIndex 2), (blockIndex 123), ByShape.mark2, ByShape.mark123, ByShape.template19, [
       (EN.Certificate.SharedKeys.v06868,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove54)]⟩,
     ⟨(blockIndex 2), (blockIndex 125), ByShape.mark2, ByShape.mark125, ByShape.template19, [
       (EN.Certificate.SharedKeys.v06910,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove54)]⟩,
     ⟨(blockIndex 2), (blockIndex 126), ByShape.mark2, ByShape.mark126, ByShape.template19, [
       (EN.Certificate.SharedKeys.v06916,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove54)]⟩,
     ⟨(blockIndex 2), (blockIndex 127), ByShape.mark2, ByShape.mark127, ByShape.template19, [
       (EN.Certificate.SharedKeys.v06824,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove54)]⟩,
     ⟨(blockIndex 2), (blockIndex 128), ByShape.mark2, ByShape.mark128, ByShape.template19, [
       (EN.Certificate.SharedKeys.v06935,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove54)]⟩,
     ⟨(blockIndex 2), (blockIndex 129), ByShape.mark2, ByShape.mark129, ByShape.template19, [
       (EN.Certificate.SharedKeys.v06922,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove54)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives0224
end
end

section
section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives0256


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 2), (blockIndex 131), ByShape.mark2, ByShape.mark131, ByShape.template19, [
      (EN.Certificate.SharedKeys.v06929,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove54)]⟩,
     ⟨(blockIndex 2), (blockIndex 132), ByShape.mark2, ByShape.mark132, ByShape.template28, [
       (EN.Certificate.SharedKeys.v00905,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 2), (blockIndex 133), ByShape.mark2, ByShape.mark133, ByShape.template29, [
       (EN.Certificate.SharedKeys.v04795,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove56)]⟩,
     ⟨(blockIndex 2), (blockIndex 136), ByShape.mark2, ByShape.mark136, ByShape.template28, [
       (EN.Certificate.SharedKeys.v00942,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 2), (blockIndex 137), ByShape.mark2, ByShape.mark137, ByShape.template29, [
       (EN.Certificate.SharedKeys.v04816,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove56)]⟩,
     ⟨(blockIndex 2), (blockIndex 138), ByShape.mark2, ByShape.mark138, ByShape.template28, [
       (EN.Certificate.SharedKeys.v00958,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 2), (blockIndex 139), ByShape.mark2, ByShape.mark139, ByShape.template29, [
       (EN.Certificate.SharedKeys.v04764,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove56)]⟩,
     ⟨(blockIndex 2), (blockIndex 140), ByShape.mark2, ByShape.mark140, ByShape.template28, [
       (EN.Certificate.SharedKeys.v00970,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 2), (blockIndex 141), ByShape.mark2, ByShape.mark141, ByShape.template29, [
       (EN.Certificate.SharedKeys.v04828,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove56)]⟩,
     ⟨(blockIndex 2), (blockIndex 142), ByShape.mark2, ByShape.mark142, ByShape.template29, [
       (EN.Certificate.SharedKeys.v04822,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove56)]⟩,
     ⟨(blockIndex 2), (blockIndex 143), ByShape.mark2, ByShape.mark143, ByShape.template30, [
       (EN.Certificate.SharedKeys.v04868,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove58)]⟩,
     ⟨(blockIndex 2), (blockIndex 145), ByShape.mark2, ByShape.mark145, ByShape.template30, [
       (EN.Certificate.SharedKeys.v04886,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 2), (blockIndex 146), ByShape.mark2, ByShape.mark146, ByShape.template30, [
       (EN.Certificate.SharedKeys.v04868,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 2), (blockIndex 147), ByShape.mark2, ByShape.mark147, ByShape.template30, [
       (EN.Certificate.SharedKeys.v04868,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove61)]⟩,
     ⟨(blockIndex 2), (blockIndex 148), ByShape.mark2, ByShape.mark148, ByShape.template30, [
       (EN.Certificate.SharedKeys.v04890,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove58)]⟩,
     ⟨(blockIndex 2), (blockIndex 149), ByShape.mark2, ByShape.mark149, ByShape.template30, [
       (EN.Certificate.SharedKeys.v04890,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 2), (blockIndex 150), ByShape.mark2, ByShape.mark150, ByShape.template31, [
       (EN.Certificate.SharedKeys.v05511,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 2), (blockIndex 151), ByShape.mark2, ByShape.mark151, ByShape.template31, [
       (EN.Certificate.SharedKeys.v05588,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 2), (blockIndex 152), ByShape.mark2, ByShape.mark152, ByShape.template31, [
       (EN.Certificate.SharedKeys.v05616,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 2), (blockIndex 153), ByShape.mark2, ByShape.mark153, ByShape.template31, [
       (EN.Certificate.SharedKeys.v05553,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 2), (blockIndex 154), ByShape.mark2, ByShape.mark154, ByShape.template31, [
       (EN.Certificate.SharedKeys.v05630,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 2), (blockIndex 155), ByShape.mark2, ByShape.mark155, ByShape.template31, [
       (EN.Certificate.SharedKeys.v05623,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 2), (blockIndex 156), ByShape.mark2, ByShape.mark156, ByShape.template31, [
       (EN.Certificate.SharedKeys.v05637,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 2), (blockIndex 157), ByShape.mark2, ByShape.mark157, ByShape.template32, [
       (EN.Certificate.SharedKeys.v05712,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 2), (blockIndex 158), ByShape.mark2, ByShape.mark158, ByShape.template32, [
       (EN.Certificate.SharedKeys.v05752,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove67)]⟩,
     ⟨(blockIndex 2), (blockIndex 159), ByShape.mark2, ByShape.mark159, ByShape.template32, [
       (EN.Certificate.SharedKeys.v05780,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 2), (blockIndex 160), ByShape.mark2, ByShape.mark160, ByShape.template32, [
       (EN.Certificate.SharedKeys.v05752,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 2), (blockIndex 161), ByShape.mark2, ByShape.mark161, ByShape.template32, [
       (EN.Certificate.SharedKeys.v05712,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove67)]⟩,
     ⟨(blockIndex 2), (blockIndex 162), ByShape.mark2, ByShape.mark162, ByShape.template32, [
       (EN.Certificate.SharedKeys.v05790,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 2), (blockIndex 163), ByShape.mark2, ByShape.mark163, ByShape.template32, [
       (EN.Certificate.SharedKeys.v05785,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 2), (blockIndex 164), ByShape.mark2, ByShape.mark164, ByShape.template32, [
       (EN.Certificate.SharedKeys.v05790,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove67)]⟩,
     ⟨(blockIndex 2), (blockIndex 180), ByShape.mark2, ByShape.mark180, ByShape.template33, [
       (EN.Certificate.SharedKeys.v06675,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove71)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives0256
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives0288


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 2), (blockIndex 182), ByShape.mark2, ByShape.mark182, ByShape.template33, [
      (EN.Certificate.SharedKeys.v06741,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 2), (blockIndex 183), ByShape.mark2, ByShape.mark183, ByShape.template33, [
       (EN.Certificate.SharedKeys.v06716,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 2), (blockIndex 184), ByShape.mark2, ByShape.mark184, ByShape.template33, [
       (EN.Certificate.SharedKeys.v06760,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 2), (blockIndex 185), ByShape.mark2, ByShape.mark185, ByShape.template33, [
       (EN.Certificate.SharedKeys.v06747,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 2), (blockIndex 187), ByShape.mark2, ByShape.mark187, ByShape.template33, [
       (EN.Certificate.SharedKeys.v06754,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 2), (blockIndex 188), ByShape.mark2, ByShape.mark188, ByShape.template34, [
       (EN.Certificate.SharedKeys.v06875,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove73)]⟩,
     ⟨(blockIndex 2), (blockIndex 190), ByShape.mark2, ByShape.mark190, ByShape.template34, [
       (EN.Certificate.SharedKeys.v06941,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove73)]⟩,
     ⟨(blockIndex 2), (blockIndex 191), ByShape.mark2, ByShape.mark191, ByShape.template34, [
       (EN.Certificate.SharedKeys.v06916,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove73)]⟩,
     ⟨(blockIndex 2), (blockIndex 192), ByShape.mark2, ByShape.mark192, ByShape.template34, [
       (EN.Certificate.SharedKeys.v06830,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove73)]⟩,
     ⟨(blockIndex 2), (blockIndex 193), ByShape.mark2, ByShape.mark193, ByShape.template34, [
       (EN.Certificate.SharedKeys.v06960,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove73)]⟩,
     ⟨(blockIndex 2), (blockIndex 194), ByShape.mark2, ByShape.mark194, ByShape.template34, [
       (EN.Certificate.SharedKeys.v06947,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove73)]⟩,
     ⟨(blockIndex 2), (blockIndex 196), ByShape.mark2, ByShape.mark196, ByShape.template34, [
       (EN.Certificate.SharedKeys.v06954,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove73)]⟩,
     ⟨(blockIndex 2), (blockIndex 197), ByShape.mark2, ByShape.mark197, ByShape.template20, [
       (EN.Certificate.SharedKeys.v07226,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove75)]⟩,
     ⟨(blockIndex 2), (blockIndex 199), ByShape.mark2, ByShape.mark199, ByShape.template20, [
       (EN.Certificate.SharedKeys.v07246,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove75)]⟩,
     ⟨(blockIndex 2), (blockIndex 200), ByShape.mark2, ByShape.mark200, ByShape.template20, [
       (EN.Certificate.SharedKeys.v07252,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove75)]⟩,
     ⟨(blockIndex 2), (blockIndex 201), ByShape.mark2, ByShape.mark201, ByShape.template20, [
       (EN.Certificate.SharedKeys.v07269,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove75)]⟩,
     ⟨(blockIndex 2), (blockIndex 202), ByShape.mark2, ByShape.mark202, ByShape.template20, [
       (EN.Certificate.SharedKeys.v07257,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove75)]⟩,
     ⟨(blockIndex 2), (blockIndex 203), ByShape.mark2, ByShape.mark203, ByShape.template20, [
       (EN.Certificate.SharedKeys.v07263,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove75)]⟩,
     ⟨(blockIndex 2), (blockIndex 204), ByShape.mark2, ByShape.mark204, ByShape.template21, [
       (EN.Certificate.SharedKeys.v07336,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove78)]⟩,
     ⟨(blockIndex 2), (blockIndex 206), ByShape.mark2, ByShape.mark206, ByShape.template21, [
       (EN.Certificate.SharedKeys.v07356,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove78)]⟩,
     ⟨(blockIndex 2), (blockIndex 207), ByShape.mark2, ByShape.mark207, ByShape.template21, [
       (EN.Certificate.SharedKeys.v07362,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove78)]⟩,
     ⟨(blockIndex 2), (blockIndex 208), ByShape.mark2, ByShape.mark208, ByShape.template21, [
       (EN.Certificate.SharedKeys.v07308,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove78)]⟩,
     ⟨(blockIndex 2), (blockIndex 209), ByShape.mark2, ByShape.mark209, ByShape.template21, [
       (EN.Certificate.SharedKeys.v07379,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove78)]⟩,
     ⟨(blockIndex 2), (blockIndex 210), ByShape.mark2, ByShape.mark210, ByShape.template21, [
       (EN.Certificate.SharedKeys.v07367,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove78)]⟩,
     ⟨(blockIndex 2), (blockIndex 211), ByShape.mark2, ByShape.mark211, ByShape.template21, [
       (EN.Certificate.SharedKeys.v07373,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove78)]⟩,
     ⟨(blockIndex 2), (blockIndex 212), ByShape.mark2, ByShape.mark212, ByShape.template22, [
       (EN.Certificate.SharedKeys.v07723,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove81)]⟩,
     ⟨(blockIndex 2), (blockIndex 213), ByShape.mark2, ByShape.mark213, ByShape.template22, [
       (EN.Certificate.SharedKeys.v07755,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove81)]⟩,
     ⟨(blockIndex 2), (blockIndex 214), ByShape.mark2, ByShape.mark214, ByShape.template22, [
       (EN.Certificate.SharedKeys.v07781,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove81)]⟩,
     ⟨(blockIndex 2), (blockIndex 215), ByShape.mark2, ByShape.mark215, ByShape.template22, [
       (EN.Certificate.SharedKeys.v07788,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove81)]⟩,
     ⟨(blockIndex 2), (blockIndex 216), ByShape.mark2, ByShape.mark216, ByShape.template22, [
       (EN.Certificate.SharedKeys.v07815,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove81)]⟩,
     ⟨(blockIndex 2), (blockIndex 217), ByShape.mark2, ByShape.mark217, ByShape.template22, [
       (EN.Certificate.SharedKeys.v07794,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove81)]⟩,
     ⟨(blockIndex 2), (blockIndex 218), ByShape.mark2, ByShape.mark218, ByShape.template22, [
       (EN.Certificate.SharedKeys.v07801,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove81)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives0288
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives0320


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 2), (blockIndex 219), ByShape.mark2, ByShape.mark219, ByShape.template22, [
      (EN.Certificate.SharedKeys.v07808,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove81)]⟩,
     ⟨(blockIndex 2), (blockIndex 220), ByShape.mark2, ByShape.mark220, ByShape.template23, [
       (EN.Certificate.SharedKeys.v07923,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove83)]⟩,
     ⟨(blockIndex 2), (blockIndex 221), ByShape.mark2, ByShape.mark221, ByShape.template23, [
       (EN.Certificate.SharedKeys.v07955,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove83)]⟩,
     ⟨(blockIndex 2), (blockIndex 222), ByShape.mark2, ByShape.mark222, ByShape.template23, [
       (EN.Certificate.SharedKeys.v07981,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove83)]⟩,
     ⟨(blockIndex 2), (blockIndex 223), ByShape.mark2, ByShape.mark223, ByShape.template23, [
       (EN.Certificate.SharedKeys.v07988,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove83)]⟩,
     ⟨(blockIndex 2), (blockIndex 224), ByShape.mark2, ByShape.mark224, ByShape.template23, [
       (EN.Certificate.SharedKeys.v07885,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove83)]⟩,
     ⟨(blockIndex 2), (blockIndex 225), ByShape.mark2, ByShape.mark225, ByShape.template23, [
       (EN.Certificate.SharedKeys.v08015,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove83)]⟩,
     ⟨(blockIndex 2), (blockIndex 226), ByShape.mark2, ByShape.mark226, ByShape.template23, [
       (EN.Certificate.SharedKeys.v07994,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove83)]⟩,
     ⟨(blockIndex 2), (blockIndex 227), ByShape.mark2, ByShape.mark227, ByShape.template23, [
       (EN.Certificate.SharedKeys.v08001,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove83)]⟩,
     ⟨(blockIndex 2), (blockIndex 228), ByShape.mark2, ByShape.mark228, ByShape.template23, [
       (EN.Certificate.SharedKeys.v08008,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove83)]⟩,
     ⟨(blockIndex 2), (blockIndex 246), ByShape.mark2, ByShape.mark246, ByShape.template26, [
       (EN.Certificate.SharedKeys.v08078,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove89)]⟩,
     ⟨(blockIndex 2), (blockIndex 248), ByShape.mark2, ByShape.mark248, ByShape.template26, [
       (EN.Certificate.SharedKeys.v08107,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove89)]⟩,
     ⟨(blockIndex 2), (blockIndex 249), ByShape.mark2, ByShape.mark249, ByShape.template26, [
       (EN.Certificate.SharedKeys.v08113,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove89)]⟩,
     ⟨(blockIndex 2), (blockIndex 250), ByShape.mark2, ByShape.mark250, ByShape.template26, [
       (EN.Certificate.SharedKeys.v08127,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove89)]⟩,
     ⟨(blockIndex 2), (blockIndex 251), ByShape.mark2, ByShape.mark251, ByShape.template26, [
       (EN.Certificate.SharedKeys.v08094,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove92)]⟩,
     ⟨(blockIndex 2), (blockIndex 253), ByShape.mark2, ByShape.mark253, ByShape.template26, [
       (EN.Certificate.SharedKeys.v08118,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove89)]⟩,
     ⟨(blockIndex 2), (blockIndex 254), ByShape.mark2, ByShape.mark254, ByShape.template26, [
       (EN.Certificate.SharedKeys.v08123,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove89)]⟩,
     ⟨(blockIndex 2), (blockIndex 255), ByShape.mark2, ByShape.mark255, ByShape.template27, [
       (EN.Certificate.SharedKeys.v08168,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove95)]⟩,
     ⟨(blockIndex 2), (blockIndex 257), ByShape.mark2, ByShape.mark257, ByShape.template27, [
       (EN.Certificate.SharedKeys.v08197,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove95)]⟩,
     ⟨(blockIndex 2), (blockIndex 258), ByShape.mark2, ByShape.mark258, ByShape.template27, [
       (EN.Certificate.SharedKeys.v08203,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove95)]⟩,
     ⟨(blockIndex 2), (blockIndex 259), ByShape.mark2, ByShape.mark259, ByShape.template27, [
       (EN.Certificate.SharedKeys.v08147,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove95)]⟩,
     ⟨(blockIndex 2), (blockIndex 260), ByShape.mark2, ByShape.mark260, ByShape.template27, [
       (EN.Certificate.SharedKeys.v08217,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove95)]⟩,
     ⟨(blockIndex 2), (blockIndex 261), ByShape.mark2, ByShape.mark261, ByShape.template27, [
       (EN.Certificate.SharedKeys.v08184,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove98)]⟩,
     ⟨(blockIndex 2), (blockIndex 263), ByShape.mark2, ByShape.mark263, ByShape.template27, [
       (EN.Certificate.SharedKeys.v08208,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove95)]⟩,
     ⟨(blockIndex 2), (blockIndex 264), ByShape.mark2, ByShape.mark264, ByShape.template27, [
       (EN.Certificate.SharedKeys.v08213,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove95)]⟩,
     ⟨(blockIndex 4), (blockIndex 4), ByShape.mark4, ByShape.mark4, ByShape.template0, [
       (EN.Certificate.SharedKeys.v00985,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 4), (blockIndex 5), ByShape.mark4, ByShape.mark5, ByShape.template1, [
       (EN.Certificate.SharedKeys.v00936,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 4), (blockIndex 6), ByShape.mark4, ByShape.mark6, ByShape.template2, [
       (EN.Certificate.SharedKeys.v03849,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 4), (blockIndex 9), ByShape.mark4, ByShape.mark9, ByShape.template1, [
       (EN.Certificate.SharedKeys.v00980,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 4), (blockIndex 10), ByShape.mark4, ByShape.mark10, ByShape.template2, [
       (EN.Certificate.SharedKeys.v03864,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 4), (blockIndex 13), ByShape.mark4, ByShape.mark13, ByShape.template2, [
       (EN.Certificate.SharedKeys.v03864,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove7)]⟩,
     ⟨(blockIndex 4), (blockIndex 14), ByShape.mark4, ByShape.mark14, ByShape.template1, [
       (EN.Certificate.SharedKeys.v00993,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove0)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives0320
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives0352


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 4), (blockIndex 15), ByShape.mark4, ByShape.mark15, ByShape.template2, [
      (EN.Certificate.SharedKeys.v03869,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 4), (blockIndex 16), ByShape.mark4, ByShape.mark16, ByShape.template3, [
       (EN.Certificate.SharedKeys.v00932,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 4), (blockIndex 17), ByShape.mark4, ByShape.mark17, ByShape.template4, [
       (EN.Certificate.SharedKeys.v03986,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 4), (blockIndex 18), ByShape.mark4, ByShape.mark18, ByShape.template3, [
       (EN.Certificate.SharedKeys.v00929,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 4), (blockIndex 19), ByShape.mark4, ByShape.mark19, ByShape.template4, [
       (EN.Certificate.SharedKeys.v04011,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 4), (blockIndex 20), ByShape.mark4, ByShape.mark20, ByShape.template3, [
       (EN.Certificate.SharedKeys.v00975,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 4), (blockIndex 21), ByShape.mark4, ByShape.mark21, ByShape.template4, [
       (EN.Certificate.SharedKeys.v04036,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 4), (blockIndex 24), ByShape.mark4, ByShape.mark24, ByShape.template3, [
       (EN.Certificate.SharedKeys.v00989,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 4), (blockIndex 25), ByShape.mark4, ByShape.mark25, ByShape.template4, [
       (EN.Certificate.SharedKeys.v04050,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 4), (blockIndex 26), ByShape.mark4, ByShape.mark26, ByShape.template4, [
       (EN.Certificate.SharedKeys.v04056,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 4), (blockIndex 27), ByShape.mark4, ByShape.mark27, ByShape.template5, [
       (EN.Certificate.SharedKeys.v04144,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove15)]⟩,
     ⟨(blockIndex 4), (blockIndex 28), ByShape.mark4, ByShape.mark28, ByShape.template5, [
       (EN.Certificate.SharedKeys.v04168,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove15)]⟩,
     ⟨(blockIndex 4), (blockIndex 29), ByShape.mark4, ByShape.mark29, ByShape.template5, [
       (EN.Certificate.SharedKeys.v04191,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove15)]⟩,
     ⟨(blockIndex 4), (blockIndex 31), ByShape.mark4, ByShape.mark31, ByShape.template5, [
       (EN.Certificate.SharedKeys.v04174,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove17)]⟩,
     ⟨(blockIndex 4), (blockIndex 32), ByShape.mark4, ByShape.mark32, ByShape.template5, [
       (EN.Certificate.SharedKeys.v04198,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove15)]⟩,
     ⟨(blockIndex 4), (blockIndex 33), ByShape.mark4, ByShape.mark33, ByShape.template5, [
       (EN.Certificate.SharedKeys.v04204,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove15)]⟩,
     ⟨(blockIndex 4), (blockIndex 52), ByShape.mark4, ByShape.mark52, ByShape.template9, [
       (EN.Certificate.SharedKeys.v04578,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 4), (blockIndex 54), ByShape.mark4, ByShape.mark54, ByShape.template9, [
       (EN.Certificate.SharedKeys.v04607,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 4), (blockIndex 56), ByShape.mark4, ByShape.mark56, ByShape.template9, [
       (EN.Certificate.SharedKeys.v04620,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 4), (blockIndex 57), ByShape.mark4, ByShape.mark57, ByShape.template9, [
       (EN.Certificate.SharedKeys.v04625,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 4), (blockIndex 59), ByShape.mark4, ByShape.mark59, ByShape.template10, [
       (EN.Certificate.SharedKeys.v04658,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 4), (blockIndex 61), ByShape.mark4, ByShape.mark61, ByShape.template10, [
       (EN.Certificate.SharedKeys.v04678,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 4), (blockIndex 63), ByShape.mark4, ByShape.mark63, ByShape.template10, [
       (EN.Certificate.SharedKeys.v04664,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 4), (blockIndex 64), ByShape.mark4, ByShape.mark64, ByShape.template10, [
       (EN.Certificate.SharedKeys.v04684,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 4), (blockIndex 65), ByShape.mark4, ByShape.mark65, ByShape.template10, [
       (EN.Certificate.SharedKeys.v04689,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 4), (blockIndex 67), ByShape.mark4, ByShape.mark67, ByShape.template11, [
       (EN.Certificate.SharedKeys.v00926,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 4), (blockIndex 68), ByShape.mark4, ByShape.mark68, ByShape.template12, [
       (EN.Certificate.SharedKeys.v04809,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 4), (blockIndex 71), ByShape.mark4, ByShape.mark71, ByShape.template11, [
       (EN.Certificate.SharedKeys.v00972,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 4), (blockIndex 72), ByShape.mark4, ByShape.mark72, ByShape.template12, [
       (EN.Certificate.SharedKeys.v04776,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 4), (blockIndex 73), ByShape.mark4, ByShape.mark73, ByShape.template11, [
       (EN.Certificate.SharedKeys.v00970,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 4), (blockIndex 74), ByShape.mark4, ByShape.mark74, ByShape.template12, [
       (EN.Certificate.SharedKeys.v04828,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 4), (blockIndex 75), ByShape.mark4, ByShape.mark75, ByShape.template11, [
       (EN.Certificate.SharedKeys.v00986,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove1)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives0352
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives0384


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 4), (blockIndex 76), ByShape.mark4, ByShape.mark76, ByShape.template12, [
      (EN.Certificate.SharedKeys.v04846,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 4), (blockIndex 77), ByShape.mark4, ByShape.mark77, ByShape.template12, [
       (EN.Certificate.SharedKeys.v04840,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 4), (blockIndex 78), ByShape.mark4, ByShape.mark78, ByShape.template13, [
       (EN.Certificate.SharedKeys.v04874,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove38)]⟩,
     ⟨(blockIndex 4), (blockIndex 80), ByShape.mark4, ByShape.mark80, ByShape.template13, [
       (EN.Certificate.SharedKeys.v04880,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 4), (blockIndex 81), ByShape.mark4, ByShape.mark81, ByShape.template13, [
       (EN.Certificate.SharedKeys.v04890,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove38)]⟩,
     ⟨(blockIndex 4), (blockIndex 82), ByShape.mark4, ByShape.mark82, ByShape.template13, [
       (EN.Certificate.SharedKeys.v04880,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove41)]⟩,
     ⟨(blockIndex 4), (blockIndex 83), ByShape.mark4, ByShape.mark83, ByShape.template13, [
       (EN.Certificate.SharedKeys.v04895,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove38)]⟩,
     ⟨(blockIndex 4), (blockIndex 84), ByShape.mark4, ByShape.mark84, ByShape.template13, [
       (EN.Certificate.SharedKeys.v04900,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 4), (blockIndex 85), ByShape.mark4, ByShape.mark85, ByShape.template14, [
       (EN.Certificate.SharedKeys.v05525,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 4), (blockIndex 86), ByShape.mark4, ByShape.mark86, ByShape.template14, [
       (EN.Certificate.SharedKeys.v05602,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 4), (blockIndex 87), ByShape.mark4, ByShape.mark87, ByShape.template14, [
       (EN.Certificate.SharedKeys.v05567,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 4), (blockIndex 88), ByShape.mark4, ByShape.mark88, ByShape.template14, [
       (EN.Certificate.SharedKeys.v05630,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 4), (blockIndex 89), ByShape.mark4, ByShape.mark89, ByShape.template14, [
       (EN.Certificate.SharedKeys.v05665,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 4), (blockIndex 90), ByShape.mark4, ByShape.mark90, ByShape.template14, [
       (EN.Certificate.SharedKeys.v05651,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 4), (blockIndex 91), ByShape.mark4, ByShape.mark91, ByShape.template14, [
       (EN.Certificate.SharedKeys.v05672,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 4), (blockIndex 92), ByShape.mark4, ByShape.mark92, ByShape.template15, [
       (EN.Certificate.SharedKeys.v05726,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 4), (blockIndex 93), ByShape.mark4, ByShape.mark93, ByShape.template15, [
       (EN.Certificate.SharedKeys.v05773,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove48)]⟩,
     ⟨(blockIndex 4), (blockIndex 94), ByShape.mark4, ByShape.mark94, ByShape.template15, [
       (EN.Certificate.SharedKeys.v05766,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 4), (blockIndex 95), ByShape.mark4, ByShape.mark95, ByShape.template15, [
       (EN.Certificate.SharedKeys.v05790,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 4), (blockIndex 96), ByShape.mark4, ByShape.mark96, ByShape.template15, [
       (EN.Certificate.SharedKeys.v05733,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove48)]⟩,
     ⟨(blockIndex 4), (blockIndex 97), ByShape.mark4, ByShape.mark97, ByShape.template15, [
       (EN.Certificate.SharedKeys.v05809,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 4), (blockIndex 98), ByShape.mark4, ByShape.mark98, ByShape.template15, [
       (EN.Certificate.SharedKeys.v05802,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 4), (blockIndex 99), ByShape.mark4, ByShape.mark99, ByShape.template15, [
       (EN.Certificate.SharedKeys.v05816,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 4), (blockIndex 115), ByShape.mark4, ByShape.mark115, ByShape.template18, [
       (EN.Certificate.SharedKeys.v06703,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove52)]⟩,
     ⟨(blockIndex 4), (blockIndex 117), ByShape.mark4, ByShape.mark117, ByShape.template18, [
       (EN.Certificate.SharedKeys.v06735,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove52)]⟩,
     ⟨(blockIndex 4), (blockIndex 118), ByShape.mark4, ByShape.mark118, ByShape.template18, [
       (EN.Certificate.SharedKeys.v06760,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove52)]⟩,
     ⟨(blockIndex 4), (blockIndex 119), ByShape.mark4, ByShape.mark119, ByShape.template18, [
       (EN.Certificate.SharedKeys.v06805,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove52)]⟩,
     ⟨(blockIndex 4), (blockIndex 120), ByShape.mark4, ByShape.mark120, ByShape.template18, [
       (EN.Certificate.SharedKeys.v06786,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove52)]⟩,
     ⟨(blockIndex 4), (blockIndex 122), ByShape.mark4, ByShape.mark122, ByShape.template18, [
       (EN.Certificate.SharedKeys.v06799,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove52)]⟩,
     ⟨(blockIndex 4), (blockIndex 123), ByShape.mark4, ByShape.mark123, ByShape.template19, [
       (EN.Certificate.SharedKeys.v06903,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove54)]⟩,
     ⟨(blockIndex 4), (blockIndex 125), ByShape.mark4, ByShape.mark125, ByShape.template19, [
       (EN.Certificate.SharedKeys.v06935,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove54)]⟩,
     ⟨(blockIndex 4), (blockIndex 126), ByShape.mark4, ByShape.mark126, ByShape.template19, [
       (EN.Certificate.SharedKeys.v06960,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove54)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives0384
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives0416


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 4), (blockIndex 127), ByShape.mark4, ByShape.mark127, ByShape.template19, [
      (EN.Certificate.SharedKeys.v06849,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove54)]⟩,
     ⟨(blockIndex 4), (blockIndex 128), ByShape.mark4, ByShape.mark128, ByShape.template19, [
       (EN.Certificate.SharedKeys.v07005,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove54)]⟩,
     ⟨(blockIndex 4), (blockIndex 129), ByShape.mark4, ByShape.mark129, ByShape.template19, [
       (EN.Certificate.SharedKeys.v06986,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove54)]⟩,
     ⟨(blockIndex 4), (blockIndex 131), ByShape.mark4, ByShape.mark131, ByShape.template19, [
       (EN.Certificate.SharedKeys.v06999,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove54)]⟩,
     ⟨(blockIndex 4), (blockIndex 197), ByShape.mark4, ByShape.mark197, ByShape.template20, [
       (EN.Certificate.SharedKeys.v07240,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove75)]⟩,
     ⟨(blockIndex 4), (blockIndex 199), ByShape.mark4, ByShape.mark199, ByShape.template20, [
       (EN.Certificate.SharedKeys.v07269,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove75)]⟩,
     ⟨(blockIndex 4), (blockIndex 201), ByShape.mark4, ByShape.mark201, ByShape.template20, [
       (EN.Certificate.SharedKeys.v07292,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove75)]⟩,
     ⟨(blockIndex 4), (blockIndex 202), ByShape.mark4, ByShape.mark202, ByShape.template20, [
       (EN.Certificate.SharedKeys.v07286,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove75)]⟩,
     ⟨(blockIndex 4), (blockIndex 204), ByShape.mark4, ByShape.mark204, ByShape.template21, [
       (EN.Certificate.SharedKeys.v07350,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove78)]⟩,
     ⟨(blockIndex 4), (blockIndex 206), ByShape.mark4, ByShape.mark206, ByShape.template21, [
       (EN.Certificate.SharedKeys.v07379,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove78)]⟩,
     ⟨(blockIndex 4), (blockIndex 208), ByShape.mark4, ByShape.mark208, ByShape.template21, [
       (EN.Certificate.SharedKeys.v07320,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove78)]⟩,
     ⟨(blockIndex 4), (blockIndex 209), ByShape.mark4, ByShape.mark209, ByShape.template21, [
       (EN.Certificate.SharedKeys.v07402,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove78)]⟩,
     ⟨(blockIndex 4), (blockIndex 210), ByShape.mark4, ByShape.mark210, ByShape.template21, [
       (EN.Certificate.SharedKeys.v07396,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove78)]⟩,
     ⟨(blockIndex 4), (blockIndex 212), ByShape.mark4, ByShape.mark212, ByShape.template22, [
       (EN.Certificate.SharedKeys.v07743,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove81)]⟩,
     ⟨(blockIndex 4), (blockIndex 213), ByShape.mark4, ByShape.mark213, ByShape.template22, [
       (EN.Certificate.SharedKeys.v07775,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove81)]⟩,
     ⟨(blockIndex 4), (blockIndex 214), ByShape.mark4, ByShape.mark214, ByShape.template22, [
       (EN.Certificate.SharedKeys.v07815,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove81)]⟩,
     ⟨(blockIndex 4), (blockIndex 216), ByShape.mark4, ByShape.mark216, ByShape.template22, [
       (EN.Certificate.SharedKeys.v07861,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove81)]⟩,
     ⟨(blockIndex 4), (blockIndex 217), ByShape.mark4, ByShape.mark217, ByShape.template22, [
       (EN.Certificate.SharedKeys.v07835,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove81)]⟩,
     ⟨(blockIndex 4), (blockIndex 218), ByShape.mark4, ByShape.mark218, ByShape.template22, [
       (EN.Certificate.SharedKeys.v07854,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove81)]⟩,
     ⟨(blockIndex 4), (blockIndex 220), ByShape.mark4, ByShape.mark220, ByShape.template23, [
       (EN.Certificate.SharedKeys.v07943,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove83)]⟩,
     ⟨(blockIndex 4), (blockIndex 221), ByShape.mark4, ByShape.mark221, ByShape.template23, [
       (EN.Certificate.SharedKeys.v07975,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove83)]⟩,
     ⟨(blockIndex 4), (blockIndex 222), ByShape.mark4, ByShape.mark222, ByShape.template23, [
       (EN.Certificate.SharedKeys.v08015,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove83)]⟩,
     ⟨(blockIndex 4), (blockIndex 224), ByShape.mark4, ByShape.mark224, ByShape.template23, [
       (EN.Certificate.SharedKeys.v07905,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove83)]⟩,
     ⟨(blockIndex 4), (blockIndex 225), ByShape.mark4, ByShape.mark225, ByShape.template23, [
       (EN.Certificate.SharedKeys.v08061,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove83)]⟩,
     ⟨(blockIndex 4), (blockIndex 226), ByShape.mark4, ByShape.mark226, ByShape.template23, [
       (EN.Certificate.SharedKeys.v08035,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove83)]⟩,
     ⟨(blockIndex 4), (blockIndex 227), ByShape.mark4, ByShape.mark227, ByShape.template23, [
       (EN.Certificate.SharedKeys.v08054,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove83)]⟩,
     ⟨(blockIndex 4), (blockIndex 246), ByShape.mark4, ByShape.mark246, ByShape.template26, [
       (EN.Certificate.SharedKeys.v08101,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove89)]⟩,
     ⟨(blockIndex 4), (blockIndex 248), ByShape.mark4, ByShape.mark248, ByShape.template26, [
       (EN.Certificate.SharedKeys.v08127,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove89)]⟩,
     ⟨(blockIndex 4), (blockIndex 250), ByShape.mark4, ByShape.mark250, ByShape.template26, [
       (EN.Certificate.SharedKeys.v08133,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove89)]⟩,
     ⟨(blockIndex 4), (blockIndex 251), ByShape.mark4, ByShape.mark251, ByShape.template26, [
       (EN.Certificate.SharedKeys.v08101,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove92)]⟩,
     ⟨(blockIndex 4), (blockIndex 253), ByShape.mark4, ByShape.mark253, ByShape.template26, [
       (EN.Certificate.SharedKeys.v08127,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove92)]⟩,
     ⟨(blockIndex 4), (blockIndex 255), ByShape.mark4, ByShape.mark255, ByShape.template27, [
       (EN.Certificate.SharedKeys.v08191,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove95)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives0416
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives0448


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 4), (blockIndex 257), ByShape.mark4, ByShape.mark257, ByShape.template27, [
      (EN.Certificate.SharedKeys.v08217,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove95)]⟩,
     ⟨(blockIndex 4), (blockIndex 259), ByShape.mark4, ByShape.mark259, ByShape.template27, [
       (EN.Certificate.SharedKeys.v08153,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove95)]⟩,
     ⟨(blockIndex 4), (blockIndex 260), ByShape.mark4, ByShape.mark260, ByShape.template27, [
       (EN.Certificate.SharedKeys.v08223,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove95)]⟩,
     ⟨(blockIndex 4), (blockIndex 261), ByShape.mark4, ByShape.mark261, ByShape.template27, [
       (EN.Certificate.SharedKeys.v08191,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove98)]⟩,
     ⟨(blockIndex 4), (blockIndex 263), ByShape.mark4, ByShape.mark263, ByShape.template27, [
       (EN.Certificate.SharedKeys.v08217,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove98)]⟩,
     ⟨(blockIndex 5), (blockIndex 5), ByShape.mark5, ByShape.mark5, ByShape.template35, [
       (EN.Certificate.SharedKeys.v00891,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 5), (blockIndex 6), ByShape.mark5, ByShape.mark6, ByShape.template36, [
       (EN.Certificate.SharedKeys.v03838,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 5), (blockIndex 7), ByShape.mark5, ByShape.mark7, ByShape.template35, [
       (EN.Certificate.SharedKeys.v00903,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 5), (blockIndex 8), ByShape.mark5, ByShape.mark8, ByShape.template36, [
       (EN.Certificate.SharedKeys.v03842,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 5), (blockIndex 9), ByShape.mark5, ByShape.mark9, ByShape.template35, [
       (EN.Certificate.SharedKeys.v00924,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 5), (blockIndex 10), ByShape.mark5, ByShape.mark10, ByShape.template36, [
       (EN.Certificate.SharedKeys.v03848,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 5), (blockIndex 13), ByShape.mark5, ByShape.mark13, ByShape.template36, [
       (EN.Certificate.SharedKeys.v03848,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove7)]⟩,
     ⟨(blockIndex 5), (blockIndex 14), ByShape.mark5, ByShape.mark14, ByShape.template35, [
       (EN.Certificate.SharedKeys.v00940,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 5), (blockIndex 15), ByShape.mark5, ByShape.mark15, ByShape.template36, [
       (EN.Certificate.SharedKeys.v03853,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 5), (blockIndex 16), ByShape.mark5, ByShape.mark16, ByShape.template37, [
       (EN.Certificate.SharedKeys.v00890,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 5), (blockIndex 17), ByShape.mark5, ByShape.mark17, ByShape.template38, [
       (EN.Certificate.SharedKeys.v03972,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 5), (blockIndex 18), ByShape.mark5, ByShape.mark18, ByShape.template37, [
       (EN.Certificate.SharedKeys.v00902,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 5), (blockIndex 19), ByShape.mark5, ByShape.mark19, ByShape.template38, [
       (EN.Certificate.SharedKeys.v03978,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 5), (blockIndex 20), ByShape.mark5, ByShape.mark20, ByShape.template37, [
       (EN.Certificate.SharedKeys.v00923,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 5), (blockIndex 21), ByShape.mark5, ByShape.mark21, ByShape.template38, [
       (EN.Certificate.SharedKeys.v03985,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 5), (blockIndex 24), ByShape.mark5, ByShape.mark24, ByShape.template37, [
       (EN.Certificate.SharedKeys.v00939,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 5), (blockIndex 25), ByShape.mark5, ByShape.mark25, ByShape.template38, [
       (EN.Certificate.SharedKeys.v03991,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 5), (blockIndex 26), ByShape.mark5, ByShape.mark26, ByShape.template38, [
       (EN.Certificate.SharedKeys.v03997,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 5), (blockIndex 27), ByShape.mark5, ByShape.mark27, ByShape.template39, [
       (EN.Certificate.SharedKeys.v04131,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove15)]⟩,
     ⟨(blockIndex 5), (blockIndex 28), ByShape.mark5, ByShape.mark28, ByShape.template39, [
       (EN.Certificate.SharedKeys.v04137,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove15)]⟩,
     ⟨(blockIndex 5), (blockIndex 29), ByShape.mark5, ByShape.mark29, ByShape.template39, [
       (EN.Certificate.SharedKeys.v04143,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove15)]⟩,
     ⟨(blockIndex 5), (blockIndex 31), ByShape.mark5, ByShape.mark31, ByShape.template39, [
       (EN.Certificate.SharedKeys.v04137,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove17)]⟩,
     ⟨(blockIndex 5), (blockIndex 32), ByShape.mark5, ByShape.mark32, ByShape.template39, [
       (EN.Certificate.SharedKeys.v04149,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove15)]⟩,
     ⟨(blockIndex 5), (blockIndex 33), ByShape.mark5, ByShape.mark33, ByShape.template39, [
       (EN.Certificate.SharedKeys.v04149,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove17)]⟩,
     ⟨(blockIndex 5), (blockIndex 34), ByShape.mark5, ByShape.mark34, ByShape.template40, [
       (EN.Certificate.SharedKeys.v00889,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 5), (blockIndex 35), ByShape.mark5, ByShape.mark35, ByShape.template41, [
       (EN.Certificate.SharedKeys.v04003,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 5), (blockIndex 36), ByShape.mark5, ByShape.mark36, ByShape.template40, [
       (EN.Certificate.SharedKeys.v00902,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove0)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives0448
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives0480


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 5), (blockIndex 37), ByShape.mark5, ByShape.mark37, ByShape.template41, [
      (EN.Certificate.SharedKeys.v03978,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 5), (blockIndex 38), ByShape.mark5, ByShape.mark38, ByShape.template40, [
       (EN.Certificate.SharedKeys.v00922,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 5), (blockIndex 39), ByShape.mark5, ByShape.mark39, ByShape.template41, [
       (EN.Certificate.SharedKeys.v04010,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 5), (blockIndex 42), ByShape.mark5, ByShape.mark42, ByShape.template40, [
       (EN.Certificate.SharedKeys.v00938,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 5), (blockIndex 43), ByShape.mark5, ByShape.mark43, ByShape.template41, [
       (EN.Certificate.SharedKeys.v04016,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 5), (blockIndex 44), ByShape.mark5, ByShape.mark44, ByShape.template41, [
       (EN.Certificate.SharedKeys.v04022,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 5), (blockIndex 45), ByShape.mark5, ByShape.mark45, ByShape.template42, [
       (EN.Certificate.SharedKeys.v04155,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 5), (blockIndex 46), ByShape.mark5, ByShape.mark46, ByShape.template42, [
       (EN.Certificate.SharedKeys.v04137,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 5), (blockIndex 47), ByShape.mark5, ByShape.mark47, ByShape.template42, [
       (EN.Certificate.SharedKeys.v04167,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 5), (blockIndex 49), ByShape.mark5, ByShape.mark49, ByShape.template42, [
       (EN.Certificate.SharedKeys.v04160,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 5), (blockIndex 50), ByShape.mark5, ByShape.mark50, ByShape.template42, [
       (EN.Certificate.SharedKeys.v04173,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 5), (blockIndex 51), ByShape.mark5, ByShape.mark51, ByShape.template42, [
       (EN.Certificate.SharedKeys.v04179,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 5), (blockIndex 52), ByShape.mark5, ByShape.mark52, ByShape.template43, [
       (EN.Certificate.SharedKeys.v04565,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 5), (blockIndex 53), ByShape.mark5, ByShape.mark53, ByShape.template43, [
       (EN.Certificate.SharedKeys.v04570,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 5), (blockIndex 54), ByShape.mark5, ByShape.mark54, ByShape.template43, [
       (EN.Certificate.SharedKeys.v04577,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 5), (blockIndex 56), ByShape.mark5, ByShape.mark56, ByShape.template43, [
       (EN.Certificate.SharedKeys.v04583,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 5), (blockIndex 57), ByShape.mark5, ByShape.mark57, ByShape.template43, [
       (EN.Certificate.SharedKeys.v04589,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 5), (blockIndex 58), ByShape.mark5, ByShape.mark58, ByShape.template43, [
       (EN.Certificate.SharedKeys.v04595,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 5), (blockIndex 59), ByShape.mark5, ByShape.mark59, ByShape.template44, [
       (EN.Certificate.SharedKeys.v04646,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 5), (blockIndex 60), ByShape.mark5, ByShape.mark60, ByShape.template44, [
       (EN.Certificate.SharedKeys.v04651,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 5), (blockIndex 61), ByShape.mark5, ByShape.mark61, ByShape.template44, [
       (EN.Certificate.SharedKeys.v04657,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 5), (blockIndex 63), ByShape.mark5, ByShape.mark63, ByShape.template44, [
       (EN.Certificate.SharedKeys.v04651,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 5), (blockIndex 64), ByShape.mark5, ByShape.mark64, ByShape.template44, [
       (EN.Certificate.SharedKeys.v04663,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 5), (blockIndex 65), ByShape.mark5, ByShape.mark65, ByShape.template44, [
       (EN.Certificate.SharedKeys.v04663,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 5), (blockIndex 66), ByShape.mark5, ByShape.mark66, ByShape.template44, [
       (EN.Certificate.SharedKeys.v04668,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 5), (blockIndex 67), ByShape.mark5, ByShape.mark67, ByShape.template45, [
       (EN.Certificate.SharedKeys.v00888,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 5), (blockIndex 68), ByShape.mark5, ByShape.mark68, ByShape.template46, [
       (EN.Certificate.SharedKeys.v04788,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 5), (blockIndex 69), ByShape.mark5, ByShape.mark69, ByShape.template45, [
       (EN.Certificate.SharedKeys.v00901,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 5), (blockIndex 70), ByShape.mark5, ByShape.mark70, ByShape.template46, [
       (EN.Certificate.SharedKeys.v04794,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 5), (blockIndex 71), ByShape.mark5, ByShape.mark71, ByShape.template45, [
       (EN.Certificate.SharedKeys.v00921,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 5), (blockIndex 72), ByShape.mark5, ByShape.mark72, ByShape.template46, [
       (EN.Certificate.SharedKeys.v04763,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 5), (blockIndex 73), ByShape.mark5, ByShape.mark73, ByShape.template45, [
       (EN.Certificate.SharedKeys.v00920,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove1)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives0480
end
end

section
section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives0512


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 5), (blockIndex 74), ByShape.mark5, ByShape.mark74, ByShape.template46, [
      (EN.Certificate.SharedKeys.v04801,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 5), (blockIndex 75), ByShape.mark5, ByShape.mark75, ByShape.template45, [
       (EN.Certificate.SharedKeys.v00937,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 5), (blockIndex 76), ByShape.mark5, ByShape.mark76, ByShape.template46, [
       (EN.Certificate.SharedKeys.v04815,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 5), (blockIndex 77), ByShape.mark5, ByShape.mark77, ByShape.template46, [
       (EN.Certificate.SharedKeys.v04808,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 5), (blockIndex 78), ByShape.mark5, ByShape.mark78, ByShape.template47, [
       (EN.Certificate.SharedKeys.v04857,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove38)]⟩,
     ⟨(blockIndex 5), (blockIndex 79), ByShape.mark5, ByShape.mark79, ByShape.template47, [
       (EN.Certificate.SharedKeys.v04867,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove38)]⟩,
     ⟨(blockIndex 5), (blockIndex 80), ByShape.mark5, ByShape.mark80, ByShape.template47, [
       (EN.Certificate.SharedKeys.v04862,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 5), (blockIndex 81), ByShape.mark5, ByShape.mark81, ByShape.template47, [
       (EN.Certificate.SharedKeys.v04873,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove38)]⟩,
     ⟨(blockIndex 5), (blockIndex 82), ByShape.mark5, ByShape.mark82, ByShape.template47, [
       (EN.Certificate.SharedKeys.v04862,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 5), (blockIndex 83), ByShape.mark5, ByShape.mark83, ByShape.template47, [
       (EN.Certificate.SharedKeys.v04879,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove38)]⟩,
     ⟨(blockIndex 5), (blockIndex 84), ByShape.mark5, ByShape.mark84, ByShape.template47, [
       (EN.Certificate.SharedKeys.v04885,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove38)]⟩,
     ⟨(blockIndex 5), (blockIndex 85), ByShape.mark5, ByShape.mark85, ByShape.template48, [
       (EN.Certificate.SharedKeys.v05496,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 5), (blockIndex 86), ByShape.mark5, ByShape.mark86, ByShape.template48, [
       (EN.Certificate.SharedKeys.v05510,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 5), (blockIndex 87), ByShape.mark5, ByShape.mark87, ByShape.template48, [
       (EN.Certificate.SharedKeys.v05503,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 5), (blockIndex 88), ByShape.mark5, ByShape.mark88, ByShape.template48, [
       (EN.Certificate.SharedKeys.v05517,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 5), (blockIndex 89), ByShape.mark5, ByShape.mark89, ByShape.template48, [
       (EN.Certificate.SharedKeys.v05531,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 5), (blockIndex 90), ByShape.mark5, ByShape.mark90, ByShape.template48, [
       (EN.Certificate.SharedKeys.v05524,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 5), (blockIndex 91), ByShape.mark5, ByShape.mark91, ByShape.template48, [
       (EN.Certificate.SharedKeys.v05538,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 5), (blockIndex 92), ByShape.mark5, ByShape.mark92, ByShape.template49, [
       (EN.Certificate.SharedKeys.v05692,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 5), (blockIndex 93), ByShape.mark5, ByShape.mark93, ByShape.template49, [
       (EN.Certificate.SharedKeys.v05711,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 5), (blockIndex 94), ByShape.mark5, ByShape.mark94, ByShape.template49, [
       (EN.Certificate.SharedKeys.v05704,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 5), (blockIndex 95), ByShape.mark5, ByShape.mark95, ByShape.template49, [
       (EN.Certificate.SharedKeys.v05718,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 5), (blockIndex 96), ByShape.mark5, ByShape.mark96, ByShape.template49, [
       (EN.Certificate.SharedKeys.v05697,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 5), (blockIndex 97), ByShape.mark5, ByShape.mark97, ByShape.template49, [
       (EN.Certificate.SharedKeys.v05732,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 5), (blockIndex 98), ByShape.mark5, ByShape.mark98, ByShape.template49, [
       (EN.Certificate.SharedKeys.v05725,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 5), (blockIndex 99), ByShape.mark5, ByShape.mark99, ByShape.template49, [
       (EN.Certificate.SharedKeys.v05739,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 5), (blockIndex 100), ByShape.mark5, ByShape.mark100, ByShape.template50, [
       (EN.Certificate.SharedKeys.v05587,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove49)]⟩,
     ⟨(blockIndex 5), (blockIndex 101), ByShape.mark5, ByShape.mark101, ByShape.template50, [
       (EN.Certificate.SharedKeys.v05510,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove49)]⟩,
     ⟨(blockIndex 5), (blockIndex 102), ByShape.mark5, ByShape.mark102, ByShape.template50, [
       (EN.Certificate.SharedKeys.v05552,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove49)]⟩,
     ⟨(blockIndex 5), (blockIndex 103), ByShape.mark5, ByShape.mark103, ByShape.template50, [
       (EN.Certificate.SharedKeys.v05594,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove49)]⟩,
     ⟨(blockIndex 5), (blockIndex 104), ByShape.mark5, ByShape.mark104, ByShape.template50, [
       (EN.Certificate.SharedKeys.v05608,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove49)]⟩,
     ⟨(blockIndex 5), (blockIndex 105), ByShape.mark5, ByShape.mark105, ByShape.template50, [
       (EN.Certificate.SharedKeys.v05601,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove49)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives0512
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives0544


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 5), (blockIndex 106), ByShape.mark5, ByShape.mark106, ByShape.template50, [
      (EN.Certificate.SharedKeys.v05615,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove49)]⟩,
     ⟨(blockIndex 5), (blockIndex 107), ByShape.mark5, ByShape.mark107, ByShape.template51, [
       (EN.Certificate.SharedKeys.v05746,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove50)]⟩,
     ⟨(blockIndex 5), (blockIndex 108), ByShape.mark5, ByShape.mark108, ByShape.template51, [
       (EN.Certificate.SharedKeys.v05711,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove51)]⟩,
     ⟨(blockIndex 5), (blockIndex 109), ByShape.mark5, ByShape.mark109, ByShape.template51, [
       (EN.Certificate.SharedKeys.v05751,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove51)]⟩,
     ⟨(blockIndex 5), (blockIndex 110), ByShape.mark5, ByShape.mark110, ByShape.template51, [
       (EN.Certificate.SharedKeys.v05758,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove50)]⟩,
     ⟨(blockIndex 5), (blockIndex 111), ByShape.mark5, ByShape.mark111, ByShape.template51, [
       (EN.Certificate.SharedKeys.v05704,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove50)]⟩,
     ⟨(blockIndex 5), (blockIndex 112), ByShape.mark5, ByShape.mark112, ByShape.template51, [
       (EN.Certificate.SharedKeys.v05779,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove50)]⟩,
     ⟨(blockIndex 5), (blockIndex 113), ByShape.mark5, ByShape.mark113, ByShape.template51, [
       (EN.Certificate.SharedKeys.v05765,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove50)]⟩,
     ⟨(blockIndex 5), (blockIndex 114), ByShape.mark5, ByShape.mark114, ByShape.template51, [
       (EN.Certificate.SharedKeys.v05772,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove50)]⟩,
     ⟨(blockIndex 5), (blockIndex 115), ByShape.mark5, ByShape.mark115, ByShape.template52, [
       (EN.Certificate.SharedKeys.v06661,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove52)]⟩,
     ⟨(blockIndex 5), (blockIndex 116), ByShape.mark5, ByShape.mark116, ByShape.template52, [
       (EN.Certificate.SharedKeys.v06667,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove52)]⟩,
     ⟨(blockIndex 5), (blockIndex 117), ByShape.mark5, ByShape.mark117, ByShape.template52, [
       (EN.Certificate.SharedKeys.v06674,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove52)]⟩,
     ⟨(blockIndex 5), (blockIndex 118), ByShape.mark5, ByShape.mark118, ByShape.template52, [
       (EN.Certificate.SharedKeys.v06681,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove52)]⟩,
     ⟨(blockIndex 5), (blockIndex 119), ByShape.mark5, ByShape.mark119, ByShape.template52, [
       (EN.Certificate.SharedKeys.v06709,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove52)]⟩,
     ⟨(blockIndex 5), (blockIndex 120), ByShape.mark5, ByShape.mark120, ByShape.template52, [
       (EN.Certificate.SharedKeys.v06688,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove52)]⟩,
     ⟨(blockIndex 5), (blockIndex 121), ByShape.mark5, ByShape.mark121, ByShape.template52, [
       (EN.Certificate.SharedKeys.v06695,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove52)]⟩,
     ⟨(blockIndex 5), (blockIndex 122), ByShape.mark5, ByShape.mark122, ByShape.template52, [
       (EN.Certificate.SharedKeys.v06702,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove52)]⟩,
     ⟨(blockIndex 5), (blockIndex 123), ByShape.mark5, ByShape.mark123, ByShape.template53, [
       (EN.Certificate.SharedKeys.v06861,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove54)]⟩,
     ⟨(blockIndex 5), (blockIndex 124), ByShape.mark5, ByShape.mark124, ByShape.template53, [
       (EN.Certificate.SharedKeys.v06867,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove54)]⟩,
     ⟨(blockIndex 5), (blockIndex 125), ByShape.mark5, ByShape.mark125, ByShape.template53, [
       (EN.Certificate.SharedKeys.v06874,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove54)]⟩,
     ⟨(blockIndex 5), (blockIndex 126), ByShape.mark5, ByShape.mark126, ByShape.template53, [
       (EN.Certificate.SharedKeys.v06881,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove54)]⟩,
     ⟨(blockIndex 5), (blockIndex 127), ByShape.mark5, ByShape.mark127, ByShape.template53, [
       (EN.Certificate.SharedKeys.v06823,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove54)]⟩,
     ⟨(blockIndex 5), (blockIndex 128), ByShape.mark5, ByShape.mark128, ByShape.template53, [
       (EN.Certificate.SharedKeys.v06909,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove54)]⟩,
     ⟨(blockIndex 5), (blockIndex 129), ByShape.mark5, ByShape.mark129, ByShape.template53, [
       (EN.Certificate.SharedKeys.v06888,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove54)]⟩,
     ⟨(blockIndex 5), (blockIndex 130), ByShape.mark5, ByShape.mark130, ByShape.template53, [
       (EN.Certificate.SharedKeys.v06895,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove54)]⟩,
     ⟨(blockIndex 5), (blockIndex 131), ByShape.mark5, ByShape.mark131, ByShape.template53, [
       (EN.Certificate.SharedKeys.v06902,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove54)]⟩,
     ⟨(blockIndex 5), (blockIndex 197), ByShape.mark5, ByShape.mark197, ByShape.template54, [
       (EN.Certificate.SharedKeys.v07220,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove75)]⟩,
     ⟨(blockIndex 5), (blockIndex 198), ByShape.mark5, ByShape.mark198, ByShape.template54, [
       (EN.Certificate.SharedKeys.v07225,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove75)]⟩,
     ⟨(blockIndex 5), (blockIndex 199), ByShape.mark5, ByShape.mark199, ByShape.template54, [
       (EN.Certificate.SharedKeys.v07232,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove75)]⟩,
     ⟨(blockIndex 5), (blockIndex 201), ByShape.mark5, ByShape.mark201, ByShape.template54, [
       (EN.Certificate.SharedKeys.v07245,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove75)]⟩,
     ⟨(blockIndex 5), (blockIndex 202), ByShape.mark5, ByShape.mark202, ByShape.template54, [
       (EN.Certificate.SharedKeys.v07239,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove75)]⟩,
     ⟨(blockIndex 5), (blockIndex 204), ByShape.mark5, ByShape.mark204, ByShape.template55, [
       (EN.Certificate.SharedKeys.v07330,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove78)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives0544
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives0576


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 5), (blockIndex 205), ByShape.mark5, ByShape.mark205, ByShape.template55, [
      (EN.Certificate.SharedKeys.v07335,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove78)]⟩,
     ⟨(blockIndex 5), (blockIndex 206), ByShape.mark5, ByShape.mark206, ByShape.template55, [
       (EN.Certificate.SharedKeys.v07342,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove78)]⟩,
     ⟨(blockIndex 5), (blockIndex 208), ByShape.mark5, ByShape.mark208, ByShape.template55, [
       (EN.Certificate.SharedKeys.v07307,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove78)]⟩,
     ⟨(blockIndex 5), (blockIndex 209), ByShape.mark5, ByShape.mark209, ByShape.template55, [
       (EN.Certificate.SharedKeys.v07355,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove78)]⟩,
     ⟨(blockIndex 5), (blockIndex 210), ByShape.mark5, ByShape.mark210, ByShape.template55, [
       (EN.Certificate.SharedKeys.v07349,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove78)]⟩,
     ⟨(blockIndex 5), (blockIndex 212), ByShape.mark5, ByShape.mark212, ByShape.template56, [
       (EN.Certificate.SharedKeys.v07716,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove81)]⟩,
     ⟨(blockIndex 5), (blockIndex 213), ByShape.mark5, ByShape.mark213, ByShape.template56, [
       (EN.Certificate.SharedKeys.v07722,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove81)]⟩,
     ⟨(blockIndex 5), (blockIndex 214), ByShape.mark5, ByShape.mark214, ByShape.template56, [
       (EN.Certificate.SharedKeys.v07729,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove81)]⟩,
     ⟨(blockIndex 5), (blockIndex 216), ByShape.mark5, ByShape.mark216, ByShape.template56, [
       (EN.Certificate.SharedKeys.v07748,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove81)]⟩,
     ⟨(blockIndex 5), (blockIndex 217), ByShape.mark5, ByShape.mark217, ByShape.template56, [
       (EN.Certificate.SharedKeys.v07735,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove81)]⟩,
     ⟨(blockIndex 5), (blockIndex 218), ByShape.mark5, ByShape.mark218, ByShape.template56, [
       (EN.Certificate.SharedKeys.v07742,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove81)]⟩,
     ⟨(blockIndex 5), (blockIndex 220), ByShape.mark5, ByShape.mark220, ByShape.template57, [
       (EN.Certificate.SharedKeys.v07916,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove83)]⟩,
     ⟨(blockIndex 5), (blockIndex 221), ByShape.mark5, ByShape.mark221, ByShape.template57, [
       (EN.Certificate.SharedKeys.v07922,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove83)]⟩,
     ⟨(blockIndex 5), (blockIndex 222), ByShape.mark5, ByShape.mark222, ByShape.template57, [
       (EN.Certificate.SharedKeys.v07929,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove83)]⟩,
     ⟨(blockIndex 5), (blockIndex 224), ByShape.mark5, ByShape.mark224, ByShape.template57, [
       (EN.Certificate.SharedKeys.v07878,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove83)]⟩,
     ⟨(blockIndex 5), (blockIndex 225), ByShape.mark5, ByShape.mark225, ByShape.template57, [
       (EN.Certificate.SharedKeys.v07948,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove83)]⟩,
     ⟨(blockIndex 5), (blockIndex 226), ByShape.mark5, ByShape.mark226, ByShape.template57, [
       (EN.Certificate.SharedKeys.v07935,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove83)]⟩,
     ⟨(blockIndex 5), (blockIndex 227), ByShape.mark5, ByShape.mark227, ByShape.template57, [
       (EN.Certificate.SharedKeys.v07942,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove83)]⟩,
     ⟨(blockIndex 5), (blockIndex 229), ByShape.mark5, ByShape.mark229, ByShape.template58, [
       (EN.Certificate.SharedKeys.v07754,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove85)]⟩,
     ⟨(blockIndex 5), (blockIndex 230), ByShape.mark5, ByShape.mark230, ByShape.template58, [
       (EN.Certificate.SharedKeys.v07722,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove85)]⟩,
     ⟨(blockIndex 5), (blockIndex 231), ByShape.mark5, ByShape.mark231, ByShape.template58, [
       (EN.Certificate.SharedKeys.v07761,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove85)]⟩,
     ⟨(blockIndex 5), (blockIndex 233), ByShape.mark5, ByShape.mark233, ByShape.template58, [
       (EN.Certificate.SharedKeys.v07780,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove85)]⟩,
     ⟨(blockIndex 5), (blockIndex 234), ByShape.mark5, ByShape.mark234, ByShape.template58, [
       (EN.Certificate.SharedKeys.v07767,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove85)]⟩,
     ⟨(blockIndex 5), (blockIndex 235), ByShape.mark5, ByShape.mark235, ByShape.template58, [
       (EN.Certificate.SharedKeys.v07774,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove85)]⟩,
     ⟨(blockIndex 5), (blockIndex 237), ByShape.mark5, ByShape.mark237, ByShape.template59, [
       (EN.Certificate.SharedKeys.v07954,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove87)]⟩,
     ⟨(blockIndex 5), (blockIndex 238), ByShape.mark5, ByShape.mark238, ByShape.template59, [
       (EN.Certificate.SharedKeys.v07922,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove87)]⟩,
     ⟨(blockIndex 5), (blockIndex 239), ByShape.mark5, ByShape.mark239, ByShape.template59, [
       (EN.Certificate.SharedKeys.v07961,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove87)]⟩,
     ⟨(blockIndex 5), (blockIndex 241), ByShape.mark5, ByShape.mark241, ByShape.template59, [
       (EN.Certificate.SharedKeys.v07884,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove87)]⟩,
     ⟨(blockIndex 5), (blockIndex 242), ByShape.mark5, ByShape.mark242, ByShape.template59, [
       (EN.Certificate.SharedKeys.v07980,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove87)]⟩,
     ⟨(blockIndex 5), (blockIndex 243), ByShape.mark5, ByShape.mark243, ByShape.template59, [
       (EN.Certificate.SharedKeys.v07967,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove87)]⟩,
     ⟨(blockIndex 5), (blockIndex 244), ByShape.mark5, ByShape.mark244, ByShape.template59, [
       (EN.Certificate.SharedKeys.v07974,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove87)]⟩,
     ⟨(blockIndex 5), (blockIndex 246), ByShape.mark5, ByShape.mark246, ByShape.template60, [
       (EN.Certificate.SharedKeys.v08072,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove89)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives0576
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives0608


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 5), (blockIndex 247), ByShape.mark5, ByShape.mark247, ByShape.template60, [
      (EN.Certificate.SharedKeys.v08077,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove89)]⟩,
     ⟨(blockIndex 5), (blockIndex 248), ByShape.mark5, ByShape.mark248, ByShape.template60, [
       (EN.Certificate.SharedKeys.v08084,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove89)]⟩,
     ⟨(blockIndex 5), (blockIndex 250), ByShape.mark5, ByShape.mark250, ByShape.template60, [
       (EN.Certificate.SharedKeys.v08106,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove89)]⟩,
     ⟨(blockIndex 5), (blockIndex 251), ByShape.mark5, ByShape.mark251, ByShape.template60, [
       (EN.Certificate.SharedKeys.v08089,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove92)]⟩,
     ⟨(blockIndex 5), (blockIndex 252), ByShape.mark5, ByShape.mark252, ByShape.template60, [
       (EN.Certificate.SharedKeys.v08093,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove94)]⟩,
     ⟨(blockIndex 5), (blockIndex 253), ByShape.mark5, ByShape.mark253, ByShape.template60, [
       (EN.Certificate.SharedKeys.v08100,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove89)]⟩,
     ⟨(blockIndex 5), (blockIndex 255), ByShape.mark5, ByShape.mark255, ByShape.template61, [
       (EN.Certificate.SharedKeys.v08162,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove95)]⟩,
     ⟨(blockIndex 5), (blockIndex 256), ByShape.mark5, ByShape.mark256, ByShape.template61, [
       (EN.Certificate.SharedKeys.v08167,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove95)]⟩,
     ⟨(blockIndex 5), (blockIndex 257), ByShape.mark5, ByShape.mark257, ByShape.template61, [
       (EN.Certificate.SharedKeys.v08174,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove95)]⟩,
     ⟨(blockIndex 5), (blockIndex 259), ByShape.mark5, ByShape.mark259, ByShape.template61, [
       (EN.Certificate.SharedKeys.v08146,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove95)]⟩,
     ⟨(blockIndex 5), (blockIndex 260), ByShape.mark5, ByShape.mark260, ByShape.template61, [
       (EN.Certificate.SharedKeys.v08196,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove95)]⟩,
     ⟨(blockIndex 5), (blockIndex 261), ByShape.mark5, ByShape.mark261, ByShape.template61, [
       (EN.Certificate.SharedKeys.v08179,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove98)]⟩,
     ⟨(blockIndex 5), (blockIndex 262), ByShape.mark5, ByShape.mark262, ByShape.template61, [
       (EN.Certificate.SharedKeys.v08183,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove100)]⟩,
     ⟨(blockIndex 5), (blockIndex 263), ByShape.mark5, ByShape.mark263, ByShape.template61, [
       (EN.Certificate.SharedKeys.v08190,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove95)]⟩,
     ⟨(blockIndex 6), (blockIndex 6), ByShape.mark6, ByShape.mark6, ByShape.template62, [
       (EN.Certificate.SharedKeys.v15948,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove101),
       (EN.Certificate.SharedKeys.v16203,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove606)]⟩,
     ⟨(blockIndex 6), (blockIndex 8), ByShape.mark6, ByShape.mark8, ByShape.template62, [
       (EN.Certificate.SharedKeys.v15949,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove101),
       (EN.Certificate.SharedKeys.v16205,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove606)]⟩,
     ⟨(blockIndex 6), (blockIndex 9), ByShape.mark6, ByShape.mark9, ByShape.template63, [
       (EN.Certificate.SharedKeys.v03848,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 6), (blockIndex 10), ByShape.mark6, ByShape.mark10, ByShape.template62, [
       (EN.Certificate.SharedKeys.v15950,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove101),
       (EN.Certificate.SharedKeys.v16206,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove606)]⟩,
     ⟨(blockIndex 6), (blockIndex 13), ByShape.mark6, ByShape.mark13, ByShape.template62, [
       (EN.Certificate.SharedKeys.v15950,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove104),
       (EN.Certificate.SharedKeys.v16204,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove607)]⟩,
     ⟨(blockIndex 6), (blockIndex 14), ByShape.mark6, ByShape.mark14, ByShape.template63, [
       (EN.Certificate.SharedKeys.v03853,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 6), (blockIndex 15), ByShape.mark6, ByShape.mark15, ByShape.template62, [
       (EN.Certificate.SharedKeys.v15951,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove101),
       (EN.Certificate.SharedKeys.v16207,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove606)]⟩,
     ⟨(blockIndex 6), (blockIndex 16), ByShape.mark6, ByShape.mark16, ByShape.template64, [
       (EN.Certificate.SharedKeys.v03837,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 6), (blockIndex 17), ByShape.mark6, ByShape.mark17, ByShape.template65, [
       (EN.Certificate.SharedKeys.v15975,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove106),
       (EN.Certificate.SharedKeys.v16347,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove610)]⟩,
     ⟨(blockIndex 6), (blockIndex 18), ByShape.mark6, ByShape.mark18, ByShape.template64, [
       (EN.Certificate.SharedKeys.v03841,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove10)]⟩,
     ⟨(blockIndex 6), (blockIndex 19), ByShape.mark6, ByShape.mark19, ByShape.template65, [
       (EN.Certificate.SharedKeys.v15976,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove106),
       (EN.Certificate.SharedKeys.v16349,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove610)]⟩,
     ⟨(blockIndex 6), (blockIndex 20), ByShape.mark6, ByShape.mark20, ByShape.template64, [
       (EN.Certificate.SharedKeys.v03847,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 6), (blockIndex 21), ByShape.mark6, ByShape.mark21, ByShape.template65, [
       (EN.Certificate.SharedKeys.v15977,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove106),
       (EN.Certificate.SharedKeys.v16350,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove610)]⟩,
     ⟨(blockIndex 6), (blockIndex 24), ByShape.mark6, ByShape.mark24, ByShape.template64, [
       (EN.Certificate.SharedKeys.v03852,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 6), (blockIndex 25), ByShape.mark6, ByShape.mark25, ByShape.template65, [
       (EN.Certificate.SharedKeys.v15978,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove106),
       (EN.Certificate.SharedKeys.v16352,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove610)]⟩,
     ⟨(blockIndex 6), (blockIndex 26), ByShape.mark6, ByShape.mark26, ByShape.template65, [
       (EN.Certificate.SharedKeys.v15979,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove106),
       (EN.Certificate.SharedKeys.v16351,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove610)]⟩,
     ⟨(blockIndex 6), (blockIndex 27), ByShape.mark6, ByShape.mark27, ByShape.template66, [
       (EN.Certificate.SharedKeys.v16001,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove109),
       (EN.Certificate.SharedKeys.v16376,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove611)]⟩,
     ⟨(blockIndex 6), (blockIndex 28), ByShape.mark6, ByShape.mark28, ByShape.template66, [
       (EN.Certificate.SharedKeys.v16002,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove109),
       (EN.Certificate.SharedKeys.v16379,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove611)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives0608
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives0640


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 6), (blockIndex 29), ByShape.mark6, ByShape.mark29, ByShape.template66, [
      (EN.Certificate.SharedKeys.v16003,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove109),
      (EN.Certificate.SharedKeys.v16380,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove611)]⟩,
     ⟨(blockIndex 6), (blockIndex 31), ByShape.mark6, ByShape.mark31, ByShape.template66, [
       (EN.Certificate.SharedKeys.v16002,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove112),
       (EN.Certificate.SharedKeys.v16377,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove611)]⟩,
     ⟨(blockIndex 6), (blockIndex 32), ByShape.mark6, ByShape.mark32, ByShape.template66, [
       (EN.Certificate.SharedKeys.v16004,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove109),
       (EN.Certificate.SharedKeys.v16382,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove611)]⟩,
     ⟨(blockIndex 6), (blockIndex 33), ByShape.mark6, ByShape.mark33, ByShape.template66, [
       (EN.Certificate.SharedKeys.v16004,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove112),
       (EN.Certificate.SharedKeys.v16381,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove611)]⟩,
     ⟨(blockIndex 6), (blockIndex 34), ByShape.mark6, ByShape.mark34, ByShape.template67, [
       (EN.Certificate.SharedKeys.v03836,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 6), (blockIndex 35), ByShape.mark6, ByShape.mark35, ByShape.template68, [
       (EN.Certificate.SharedKeys.v15980,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove126),
       (EN.Certificate.SharedKeys.v16360,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove618)]⟩,
     ⟨(blockIndex 6), (blockIndex 36), ByShape.mark6, ByShape.mark36, ByShape.template67, [
       (EN.Certificate.SharedKeys.v03841,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 6), (blockIndex 37), ByShape.mark6, ByShape.mark37, ByShape.template68, [
       (EN.Certificate.SharedKeys.v15976,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove126),
       (EN.Certificate.SharedKeys.v16349,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove618)]⟩,
     ⟨(blockIndex 6), (blockIndex 38), ByShape.mark6, ByShape.mark38, ByShape.template67, [
       (EN.Certificate.SharedKeys.v03846,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 6), (blockIndex 39), ByShape.mark6, ByShape.mark39, ByShape.template68, [
       (EN.Certificate.SharedKeys.v15981,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove126),
       (EN.Certificate.SharedKeys.v16361,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove618)]⟩,
     ⟨(blockIndex 6), (blockIndex 42), ByShape.mark6, ByShape.mark42, ByShape.template67, [
       (EN.Certificate.SharedKeys.v03851,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 6), (blockIndex 43), ByShape.mark6, ByShape.mark43, ByShape.template68, [
       (EN.Certificate.SharedKeys.v15982,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove126),
       (EN.Certificate.SharedKeys.v16363,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove618)]⟩,
     ⟨(blockIndex 6), (blockIndex 44), ByShape.mark6, ByShape.mark44, ByShape.template68, [
       (EN.Certificate.SharedKeys.v15983,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove126),
       (EN.Certificate.SharedKeys.v16362,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove618)]⟩,
     ⟨(blockIndex 6), (blockIndex 45), ByShape.mark6, ByShape.mark45, ByShape.template69, [
       (EN.Certificate.SharedKeys.v16005,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove127),
       (EN.Certificate.SharedKeys.v16384,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove619)]⟩,
     ⟨(blockIndex 6), (blockIndex 46), ByShape.mark6, ByShape.mark46, ByShape.template69, [
       (EN.Certificate.SharedKeys.v16002,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove127),
       (EN.Certificate.SharedKeys.v16379,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove620)]⟩,
     ⟨(blockIndex 6), (blockIndex 47), ByShape.mark6, ByShape.mark47, ByShape.template69, [
       (EN.Certificate.SharedKeys.v16007,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove127),
       (EN.Certificate.SharedKeys.v16386,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove619)]⟩,
     ⟨(blockIndex 6), (blockIndex 49), ByShape.mark6, ByShape.mark49, ByShape.template69, [
       (EN.Certificate.SharedKeys.v16006,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove127),
       (EN.Certificate.SharedKeys.v16378,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove619)]⟩,
     ⟨(blockIndex 6), (blockIndex 50), ByShape.mark6, ByShape.mark50, ByShape.template69, [
       (EN.Certificate.SharedKeys.v16008,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove127),
       (EN.Certificate.SharedKeys.v16389,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove619)]⟩,
     ⟨(blockIndex 6), (blockIndex 51), ByShape.mark6, ByShape.mark51, ByShape.template69, [
       (EN.Certificate.SharedKeys.v16009,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove127),
       (EN.Certificate.SharedKeys.v16387,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove619)]⟩,
     ⟨(blockIndex 6), (blockIndex 52), ByShape.mark6, ByShape.mark52, ByShape.template70, [
       (EN.Certificate.SharedKeys.v16152,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove133),
       (EN.Certificate.SharedKeys.v16616,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove631)]⟩,
     ⟨(blockIndex 6), (blockIndex 53), ByShape.mark6, ByShape.mark53, ByShape.template70, [
       (EN.Certificate.SharedKeys.v16153,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove133),
       (EN.Certificate.SharedKeys.v16617,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove631)]⟩,
     ⟨(blockIndex 6), (blockIndex 54), ByShape.mark6, ByShape.mark54, ByShape.template70, [
       (EN.Certificate.SharedKeys.v16154,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove133),
       (EN.Certificate.SharedKeys.v16619,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove631)]⟩,
     ⟨(blockIndex 6), (blockIndex 56), ByShape.mark6, ByShape.mark56, ByShape.template70, [
       (EN.Certificate.SharedKeys.v16155,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove133),
       (EN.Certificate.SharedKeys.v16623,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove631)]⟩,
     ⟨(blockIndex 6), (blockIndex 57), ByShape.mark6, ByShape.mark57, ByShape.template70, [
       (EN.Certificate.SharedKeys.v16156,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove133),
       (EN.Certificate.SharedKeys.v16620,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove631)]⟩,
     ⟨(blockIndex 6), (blockIndex 58), ByShape.mark6, ByShape.mark58, ByShape.template70, [
       (EN.Certificate.SharedKeys.v16157,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove133),
       (EN.Certificate.SharedKeys.v16621,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove631)]⟩,
     ⟨(blockIndex 6), (blockIndex 59), ByShape.mark6, ByShape.mark59, ByShape.template71, [
       (EN.Certificate.SharedKeys.v16166,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove136),
       (EN.Certificate.SharedKeys.v16648,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove632)]⟩,
     ⟨(blockIndex 6), (blockIndex 60), ByShape.mark6, ByShape.mark60, ByShape.template71, [
       (EN.Certificate.SharedKeys.v16167,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove136),
       (EN.Certificate.SharedKeys.v16649,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove632)]⟩,
     ⟨(blockIndex 6), (blockIndex 61), ByShape.mark6, ByShape.mark61, ByShape.template71, [
       (EN.Certificate.SharedKeys.v16168,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove136),
       (EN.Certificate.SharedKeys.v16651,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove632)]⟩,
     ⟨(blockIndex 6), (blockIndex 63), ByShape.mark6, ByShape.mark63, ByShape.template71, [
       (EN.Certificate.SharedKeys.v16167,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove139),
       (EN.Certificate.SharedKeys.v16642,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove632)]⟩,
     ⟨(blockIndex 6), (blockIndex 64), ByShape.mark6, ByShape.mark64, ByShape.template71, [
       (EN.Certificate.SharedKeys.v16169,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove136),
       (EN.Certificate.SharedKeys.v16655,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove632)]⟩,
     ⟨(blockIndex 6), (blockIndex 65), ByShape.mark6, ByShape.mark65, ByShape.template71, [
       (EN.Certificate.SharedKeys.v16169,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove139),
       (EN.Certificate.SharedKeys.v16652,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove632)]⟩,
     ⟨(blockIndex 6), (blockIndex 66), ByShape.mark6, ByShape.mark66, ByShape.template71, [
       (EN.Certificate.SharedKeys.v16170,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove136),
       (EN.Certificate.SharedKeys.v16653,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove632)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives0640
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives0672


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 6), (blockIndex 67), ByShape.mark6, ByShape.mark67, ByShape.template72, [
      (EN.Certificate.SharedKeys.v03835,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 6), (blockIndex 68), ByShape.mark6, ByShape.mark68, ByShape.template73, [
       (EN.Certificate.SharedKeys.v16191,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove155),
       (EN.Certificate.SharedKeys.v16815,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove658)]⟩,
     ⟨(blockIndex 6), (blockIndex 69), ByShape.mark6, ByShape.mark69, ByShape.template72, [
       (EN.Certificate.SharedKeys.v03840,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 6), (blockIndex 70), ByShape.mark6, ByShape.mark70, ByShape.template73, [
       (EN.Certificate.SharedKeys.v16192,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove155),
       (EN.Certificate.SharedKeys.v16816,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove658)]⟩,
     ⟨(blockIndex 6), (blockIndex 71), ByShape.mark6, ByShape.mark71, ByShape.template72, [
       (EN.Certificate.SharedKeys.v03845,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 6), (blockIndex 72), ByShape.mark6, ByShape.mark72, ByShape.template73, [
       (EN.Certificate.SharedKeys.v16187,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove155),
       (EN.Certificate.SharedKeys.v16817,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove658)]⟩,
     ⟨(blockIndex 6), (blockIndex 73), ByShape.mark6, ByShape.mark73, ByShape.template72, [
       (EN.Certificate.SharedKeys.v03844,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 6), (blockIndex 74), ByShape.mark6, ByShape.mark74, ByShape.template73, [
       (EN.Certificate.SharedKeys.v16193,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove155),
       (EN.Certificate.SharedKeys.v16818,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove658)]⟩,
     ⟨(blockIndex 6), (blockIndex 75), ByShape.mark6, ByShape.mark75, ByShape.template72, [
       (EN.Certificate.SharedKeys.v03850,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 6), (blockIndex 76), ByShape.mark6, ByShape.mark76, ByShape.template73, [
       (EN.Certificate.SharedKeys.v16195,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove155),
       (EN.Certificate.SharedKeys.v16820,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove658)]⟩,
     ⟨(blockIndex 6), (blockIndex 77), ByShape.mark6, ByShape.mark77, ByShape.template73, [
       (EN.Certificate.SharedKeys.v16194,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove155),
       (EN.Certificate.SharedKeys.v16819,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove658)]⟩,
     ⟨(blockIndex 6), (blockIndex 78), ByShape.mark6, ByShape.mark78, ByShape.template74, [
       (EN.Certificate.SharedKeys.v16203,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove157),
       (EN.Certificate.SharedKeys.v16840,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove660)]⟩,
     ⟨(blockIndex 6), (blockIndex 79), ByShape.mark6, ByShape.mark79, ByShape.template74, [
       (EN.Certificate.SharedKeys.v16205,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove157),
       (EN.Certificate.SharedKeys.v16841,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove660)]⟩,
     ⟨(blockIndex 6), (blockIndex 80), ByShape.mark6, ByShape.mark80, ByShape.template74, [
       (EN.Certificate.SharedKeys.v16204,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove160),
       (EN.Certificate.SharedKeys.v16842,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove660)]⟩,
     ⟨(blockIndex 6), (blockIndex 81), ByShape.mark6, ByShape.mark81, ByShape.template74, [
       (EN.Certificate.SharedKeys.v16206,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove157),
       (EN.Certificate.SharedKeys.v16843,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove660)]⟩,
     ⟨(blockIndex 6), (blockIndex 82), ByShape.mark6, ByShape.mark82, ByShape.template74, [
       (EN.Certificate.SharedKeys.v16204,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove159),
       (EN.Certificate.SharedKeys.v16835,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove660)]⟩,
     ⟨(blockIndex 6), (blockIndex 83), ByShape.mark6, ByShape.mark83, ByShape.template74, [
       (EN.Certificate.SharedKeys.v16207,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove157),
       (EN.Certificate.SharedKeys.v16845,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove660)]⟩,
     ⟨(blockIndex 6), (blockIndex 84), ByShape.mark6, ByShape.mark84, ByShape.template74, [
       (EN.Certificate.SharedKeys.v16208,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove157),
       (EN.Certificate.SharedKeys.v16844,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove660)]⟩,
     ⟨(blockIndex 6), (blockIndex 85), ByShape.mark6, ByShape.mark85, ByShape.template75, [
       (EN.Certificate.SharedKeys.v16347,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove173),
       (EN.Certificate.SharedKeys.v17166,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove668)]⟩,
     ⟨(blockIndex 6), (blockIndex 86), ByShape.mark6, ByShape.mark86, ByShape.template75, [
       (EN.Certificate.SharedKeys.v16349,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove173),
       (EN.Certificate.SharedKeys.v17167,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove668)]⟩,
     ⟨(blockIndex 6), (blockIndex 87), ByShape.mark6, ByShape.mark87, ByShape.template75, [
       (EN.Certificate.SharedKeys.v16348,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove173),
       (EN.Certificate.SharedKeys.v17168,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove668)]⟩,
     ⟨(blockIndex 6), (blockIndex 88), ByShape.mark6, ByShape.mark88, ByShape.template75, [
       (EN.Certificate.SharedKeys.v16350,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove173),
       (EN.Certificate.SharedKeys.v17169,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove668)]⟩,
     ⟨(blockIndex 6), (blockIndex 89), ByShape.mark6, ByShape.mark89, ByShape.template75, [
       (EN.Certificate.SharedKeys.v16352,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove173),
       (EN.Certificate.SharedKeys.v17172,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove668)]⟩,
     ⟨(blockIndex 6), (blockIndex 90), ByShape.mark6, ByShape.mark90, ByShape.template75, [
       (EN.Certificate.SharedKeys.v16351,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove173),
       (EN.Certificate.SharedKeys.v17170,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove668)]⟩,
     ⟨(blockIndex 6), (blockIndex 91), ByShape.mark6, ByShape.mark91, ByShape.template75, [
       (EN.Certificate.SharedKeys.v16353,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove173),
       (EN.Certificate.SharedKeys.v17171,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove668)]⟩,
     ⟨(blockIndex 6), (blockIndex 92), ByShape.mark6, ByShape.mark92, ByShape.template76, [
       (EN.Certificate.SharedKeys.v16376,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove175),
       (EN.Certificate.SharedKeys.v17205,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove670)]⟩,
     ⟨(blockIndex 6), (blockIndex 93), ByShape.mark6, ByShape.mark93, ByShape.template76, [
       (EN.Certificate.SharedKeys.v16379,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove175),
       (EN.Certificate.SharedKeys.v17206,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove670)]⟩,
     ⟨(blockIndex 6), (blockIndex 94), ByShape.mark6, ByShape.mark94, ByShape.template76, [
       (EN.Certificate.SharedKeys.v16378,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove175),
       (EN.Certificate.SharedKeys.v17207,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove670)]⟩,
     ⟨(blockIndex 6), (blockIndex 95), ByShape.mark6, ByShape.mark95, ByShape.template76, [
       (EN.Certificate.SharedKeys.v16380,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove175),
       (EN.Certificate.SharedKeys.v17208,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove670)]⟩,
     ⟨(blockIndex 6), (blockIndex 96), ByShape.mark6, ByShape.mark96, ByShape.template76, [
       (EN.Certificate.SharedKeys.v16377,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove175),
       (EN.Certificate.SharedKeys.v17198,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove670)]⟩,
     ⟨(blockIndex 6), (blockIndex 97), ByShape.mark6, ByShape.mark97, ByShape.template76, [
       (EN.Certificate.SharedKeys.v16382,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove175),
       (EN.Certificate.SharedKeys.v17211,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove670)]⟩,
     ⟨(blockIndex 6), (blockIndex 98), ByShape.mark6, ByShape.mark98, ByShape.template76, [
       (EN.Certificate.SharedKeys.v16381,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove175),
       (EN.Certificate.SharedKeys.v17209,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove670)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives0672
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives0704


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 6), (blockIndex 99), ByShape.mark6, ByShape.mark99, ByShape.template76, [
      (EN.Certificate.SharedKeys.v16383,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove175),
      (EN.Certificate.SharedKeys.v17210,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove670)]⟩,
     ⟨(blockIndex 6), (blockIndex 100), ByShape.mark6, ByShape.mark100, ByShape.template77, [
       (EN.Certificate.SharedKeys.v16360,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove208),
       (EN.Certificate.SharedKeys.v17173,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove692)]⟩,
     ⟨(blockIndex 6), (blockIndex 101), ByShape.mark6, ByShape.mark101, ByShape.template77, [
       (EN.Certificate.SharedKeys.v16349,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove208),
       (EN.Certificate.SharedKeys.v17167,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove692)]⟩,
     ⟨(blockIndex 6), (blockIndex 102), ByShape.mark6, ByShape.mark102, ByShape.template77, [
       (EN.Certificate.SharedKeys.v16355,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove208),
       (EN.Certificate.SharedKeys.v17174,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove692)]⟩,
     ⟨(blockIndex 6), (blockIndex 103), ByShape.mark6, ByShape.mark103, ByShape.template77, [
       (EN.Certificate.SharedKeys.v16361,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove208),
       (EN.Certificate.SharedKeys.v17175,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove692)]⟩,
     ⟨(blockIndex 6), (blockIndex 104), ByShape.mark6, ByShape.mark104, ByShape.template77, [
       (EN.Certificate.SharedKeys.v16363,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove208),
       (EN.Certificate.SharedKeys.v17178,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove692)]⟩,
     ⟨(blockIndex 6), (blockIndex 105), ByShape.mark6, ByShape.mark105, ByShape.template77, [
       (EN.Certificate.SharedKeys.v16362,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove208),
       (EN.Certificate.SharedKeys.v17176,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove692)]⟩,
     ⟨(blockIndex 6), (blockIndex 106), ByShape.mark6, ByShape.mark106, ByShape.template77, [
       (EN.Certificate.SharedKeys.v16364,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove208),
       (EN.Certificate.SharedKeys.v17177,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove692)]⟩,
     ⟨(blockIndex 6), (blockIndex 107), ByShape.mark6, ByShape.mark107, ByShape.template78, [
       (EN.Certificate.SharedKeys.v16384,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove209),
       (EN.Certificate.SharedKeys.v17212,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove693)]⟩,
     ⟨(blockIndex 6), (blockIndex 108), ByShape.mark6, ByShape.mark108, ByShape.template78, [
       (EN.Certificate.SharedKeys.v16379,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove210),
       (EN.Certificate.SharedKeys.v17206,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove693)]⟩,
     ⟨(blockIndex 6), (blockIndex 109), ByShape.mark6, ByShape.mark109, ByShape.template78, [
       (EN.Certificate.SharedKeys.v16385,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove210),
       (EN.Certificate.SharedKeys.v17213,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove693)]⟩,
     ⟨(blockIndex 6), (blockIndex 110), ByShape.mark6, ByShape.mark110, ByShape.template78, [
       (EN.Certificate.SharedKeys.v16386,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove209),
       (EN.Certificate.SharedKeys.v17214,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove693)]⟩,
     ⟨(blockIndex 6), (blockIndex 111), ByShape.mark6, ByShape.mark111, ByShape.template78, [
       (EN.Certificate.SharedKeys.v16378,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove209),
       (EN.Certificate.SharedKeys.v17199,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove693)]⟩,
     ⟨(blockIndex 6), (blockIndex 112), ByShape.mark6, ByShape.mark112, ByShape.template78, [
       (EN.Certificate.SharedKeys.v16389,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove209),
       (EN.Certificate.SharedKeys.v17217,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove693)]⟩,
     ⟨(blockIndex 6), (blockIndex 113), ByShape.mark6, ByShape.mark113, ByShape.template78, [
       (EN.Certificate.SharedKeys.v16387,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove209),
       (EN.Certificate.SharedKeys.v17215,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove693)]⟩,
     ⟨(blockIndex 6), (blockIndex 114), ByShape.mark6, ByShape.mark114, ByShape.template78, [
       (EN.Certificate.SharedKeys.v16388,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove209),
       (EN.Certificate.SharedKeys.v17216,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove693)]⟩,
     ⟨(blockIndex 6), (blockIndex 115), ByShape.mark6, ByShape.mark115, ByShape.template79, [
       (EN.Certificate.SharedKeys.v16616,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove216),
       (EN.Certificate.SharedKeys.v17391,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove700)]⟩,
     ⟨(blockIndex 6), (blockIndex 116), ByShape.mark6, ByShape.mark116, ByShape.template79, [
       (EN.Certificate.SharedKeys.v16617,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove216),
       (EN.Certificate.SharedKeys.v17392,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove700)]⟩,
     ⟨(blockIndex 6), (blockIndex 117), ByShape.mark6, ByShape.mark117, ByShape.template79, [
       (EN.Certificate.SharedKeys.v16618,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove216),
       (EN.Certificate.SharedKeys.v17393,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove700)]⟩,
     ⟨(blockIndex 6), (blockIndex 118), ByShape.mark6, ByShape.mark118, ByShape.template79, [
       (EN.Certificate.SharedKeys.v16619,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove216),
       (EN.Certificate.SharedKeys.v17394,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove700)]⟩,
     ⟨(blockIndex 6), (blockIndex 119), ByShape.mark6, ByShape.mark119, ByShape.template79, [
       (EN.Certificate.SharedKeys.v16623,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove216),
       (EN.Certificate.SharedKeys.v17398,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove700)]⟩,
     ⟨(blockIndex 6), (blockIndex 120), ByShape.mark6, ByShape.mark120, ByShape.template79, [
       (EN.Certificate.SharedKeys.v16620,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove216),
       (EN.Certificate.SharedKeys.v17395,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove700)]⟩,
     ⟨(blockIndex 6), (blockIndex 121), ByShape.mark6, ByShape.mark121, ByShape.template79, [
       (EN.Certificate.SharedKeys.v16621,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove216),
       (EN.Certificate.SharedKeys.v17396,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove700)]⟩,
     ⟨(blockIndex 6), (blockIndex 122), ByShape.mark6, ByShape.mark122, ByShape.template79, [
       (EN.Certificate.SharedKeys.v16622,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove216),
       (EN.Certificate.SharedKeys.v17397,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove700)]⟩,
     ⟨(blockIndex 6), (blockIndex 123), ByShape.mark6, ByShape.mark123, ByShape.template80, [
       (EN.Certificate.SharedKeys.v16648,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove218),
       (EN.Certificate.SharedKeys.v17425,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove702)]⟩,
     ⟨(blockIndex 6), (blockIndex 124), ByShape.mark6, ByShape.mark124, ByShape.template80, [
       (EN.Certificate.SharedKeys.v16649,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove218),
       (EN.Certificate.SharedKeys.v17426,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove702)]⟩,
     ⟨(blockIndex 6), (blockIndex 125), ByShape.mark6, ByShape.mark125, ByShape.template80, [
       (EN.Certificate.SharedKeys.v16650,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove218),
       (EN.Certificate.SharedKeys.v17427,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove702)]⟩,
     ⟨(blockIndex 6), (blockIndex 126), ByShape.mark6, ByShape.mark126, ByShape.template80, [
       (EN.Certificate.SharedKeys.v16651,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove218),
       (EN.Certificate.SharedKeys.v17428,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove702)]⟩,
     ⟨(blockIndex 6), (blockIndex 127), ByShape.mark6, ByShape.mark127, ByShape.template80, [
       (EN.Certificate.SharedKeys.v16642,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove218),
       (EN.Certificate.SharedKeys.v17419,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove702)]⟩,
     ⟨(blockIndex 6), (blockIndex 128), ByShape.mark6, ByShape.mark128, ByShape.template80, [
       (EN.Certificate.SharedKeys.v16655,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove218),
       (EN.Certificate.SharedKeys.v17432,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove702)]⟩,
     ⟨(blockIndex 6), (blockIndex 129), ByShape.mark6, ByShape.mark129, ByShape.template80, [
       (EN.Certificate.SharedKeys.v16652,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove218),
       (EN.Certificate.SharedKeys.v17429,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove702)]⟩,
     ⟨(blockIndex 6), (blockIndex 130), ByShape.mark6, ByShape.mark130, ByShape.template80, [
       (EN.Certificate.SharedKeys.v16653,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove218),
       (EN.Certificate.SharedKeys.v17430,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove702)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives0704
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives0736


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 6), (blockIndex 131), ByShape.mark6, ByShape.mark131, ByShape.template80, [
      (EN.Certificate.SharedKeys.v16654,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove218),
      (EN.Certificate.SharedKeys.v17431,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove702)]⟩,
     ⟨(blockIndex 6), (blockIndex 197), ByShape.mark6, ByShape.mark197, ByShape.template81, [
       (EN.Certificate.SharedKeys.v16815,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove391),
       (EN.Certificate.SharedKeys.v17483,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove865)]⟩,
     ⟨(blockIndex 6), (blockIndex 198), ByShape.mark6, ByShape.mark198, ByShape.template81, [
       (EN.Certificate.SharedKeys.v16816,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove391),
       (EN.Certificate.SharedKeys.v17484,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove865)]⟩,
     ⟨(blockIndex 6), (blockIndex 199), ByShape.mark6, ByShape.mark199, ByShape.template81, [
       (EN.Certificate.SharedKeys.v16817,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove391),
       (EN.Certificate.SharedKeys.v17485,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove865)]⟩,
     ⟨(blockIndex 6), (blockIndex 201), ByShape.mark6, ByShape.mark201, ByShape.template81, [
       (EN.Certificate.SharedKeys.v16820,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove391),
       (EN.Certificate.SharedKeys.v17487,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove865)]⟩,
     ⟨(blockIndex 6), (blockIndex 202), ByShape.mark6, ByShape.mark202, ByShape.template81, [
       (EN.Certificate.SharedKeys.v16819,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove391),
       (EN.Certificate.SharedKeys.v17486,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove865)]⟩,
     ⟨(blockIndex 6), (blockIndex 204), ByShape.mark6, ByShape.mark204, ByShape.template82, [
       (EN.Certificate.SharedKeys.v16840,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove392),
       (EN.Certificate.SharedKeys.v17502,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove868)]⟩,
     ⟨(blockIndex 6), (blockIndex 205), ByShape.mark6, ByShape.mark205, ByShape.template82, [
       (EN.Certificate.SharedKeys.v16841,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove392),
       (EN.Certificate.SharedKeys.v17503,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove868)]⟩,
     ⟨(blockIndex 6), (blockIndex 206), ByShape.mark6, ByShape.mark206, ByShape.template82, [
       (EN.Certificate.SharedKeys.v16842,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove392),
       (EN.Certificate.SharedKeys.v17504,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove868)]⟩,
     ⟨(blockIndex 6), (blockIndex 208), ByShape.mark6, ByShape.mark208, ByShape.template82, [
       (EN.Certificate.SharedKeys.v16835,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove392),
       (EN.Certificate.SharedKeys.v17498,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove868)]⟩,
     ⟨(blockIndex 6), (blockIndex 209), ByShape.mark6, ByShape.mark209, ByShape.template82, [
       (EN.Certificate.SharedKeys.v16845,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove392),
       (EN.Certificate.SharedKeys.v17506,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove868)]⟩,
     ⟨(blockIndex 6), (blockIndex 210), ByShape.mark6, ByShape.mark210, ByShape.template82, [
       (EN.Certificate.SharedKeys.v16844,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove392),
       (EN.Certificate.SharedKeys.v17505,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove868)]⟩,
     ⟨(blockIndex 6), (blockIndex 212), ByShape.mark6, ByShape.mark212, ByShape.template83, [
       (EN.Certificate.SharedKeys.v17166,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove401),
       (EN.Certificate.SharedKeys.v17568,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove875)]⟩,
     ⟨(blockIndex 6), (blockIndex 213), ByShape.mark6, ByShape.mark213, ByShape.template83, [
       (EN.Certificate.SharedKeys.v17167,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove401),
       (EN.Certificate.SharedKeys.v17569,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove875)]⟩,
     ⟨(blockIndex 6), (blockIndex 214), ByShape.mark6, ByShape.mark214, ByShape.template83, [
       (EN.Certificate.SharedKeys.v17168,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove401),
       (EN.Certificate.SharedKeys.v17570,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove875)]⟩,
     ⟨(blockIndex 6), (blockIndex 216), ByShape.mark6, ByShape.mark216, ByShape.template83, [
       (EN.Certificate.SharedKeys.v17172,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove401),
       (EN.Certificate.SharedKeys.v17573,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove875)]⟩,
     ⟨(blockIndex 6), (blockIndex 217), ByShape.mark6, ByShape.mark217, ByShape.template83, [
       (EN.Certificate.SharedKeys.v17170,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove401),
       (EN.Certificate.SharedKeys.v17571,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove875)]⟩,
     ⟨(blockIndex 6), (blockIndex 218), ByShape.mark6, ByShape.mark218, ByShape.template83, [
       (EN.Certificate.SharedKeys.v17171,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove401),
       (EN.Certificate.SharedKeys.v17572,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove875)]⟩,
     ⟨(blockIndex 6), (blockIndex 220), ByShape.mark6, ByShape.mark220, ByShape.template84, [
       (EN.Certificate.SharedKeys.v17205,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove402),
       (EN.Certificate.SharedKeys.v17599,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove878)]⟩,
     ⟨(blockIndex 6), (blockIndex 221), ByShape.mark6, ByShape.mark221, ByShape.template84, [
       (EN.Certificate.SharedKeys.v17206,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove402),
       (EN.Certificate.SharedKeys.v17600,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove878)]⟩,
     ⟨(blockIndex 6), (blockIndex 222), ByShape.mark6, ByShape.mark222, ByShape.template84, [
       (EN.Certificate.SharedKeys.v17207,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove402),
       (EN.Certificate.SharedKeys.v17601,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove878)]⟩,
     ⟨(blockIndex 6), (blockIndex 224), ByShape.mark6, ByShape.mark224, ByShape.template84, [
       (EN.Certificate.SharedKeys.v17198,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove402),
       (EN.Certificate.SharedKeys.v17593,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove878)]⟩,
     ⟨(blockIndex 6), (blockIndex 225), ByShape.mark6, ByShape.mark225, ByShape.template84, [
       (EN.Certificate.SharedKeys.v17211,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove402),
       (EN.Certificate.SharedKeys.v17604,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove878)]⟩,
     ⟨(blockIndex 6), (blockIndex 226), ByShape.mark6, ByShape.mark226, ByShape.template84, [
       (EN.Certificate.SharedKeys.v17209,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove402),
       (EN.Certificate.SharedKeys.v17602,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove878)]⟩,
     ⟨(blockIndex 6), (blockIndex 227), ByShape.mark6, ByShape.mark227, ByShape.template84, [
       (EN.Certificate.SharedKeys.v17210,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove402),
       (EN.Certificate.SharedKeys.v17603,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove878)]⟩,
     ⟨(blockIndex 6), (blockIndex 229), ByShape.mark6, ByShape.mark229, ByShape.template85, [
       (EN.Certificate.SharedKeys.v17173,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove429),
       (EN.Certificate.SharedKeys.v17574,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove903)]⟩,
     ⟨(blockIndex 6), (blockIndex 230), ByShape.mark6, ByShape.mark230, ByShape.template85, [
       (EN.Certificate.SharedKeys.v17167,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove429),
       (EN.Certificate.SharedKeys.v17569,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove903)]⟩,
     ⟨(blockIndex 6), (blockIndex 231), ByShape.mark6, ByShape.mark231, ByShape.template85, [
       (EN.Certificate.SharedKeys.v17174,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove429),
       (EN.Certificate.SharedKeys.v17575,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove903)]⟩,
     ⟨(blockIndex 6), (blockIndex 233), ByShape.mark6, ByShape.mark233, ByShape.template85, [
       (EN.Certificate.SharedKeys.v17178,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove429),
       (EN.Certificate.SharedKeys.v17578,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove903)]⟩,
     ⟨(blockIndex 6), (blockIndex 234), ByShape.mark6, ByShape.mark234, ByShape.template85, [
       (EN.Certificate.SharedKeys.v17176,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove429),
       (EN.Certificate.SharedKeys.v17576,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove903)]⟩,
     ⟨(blockIndex 6), (blockIndex 235), ByShape.mark6, ByShape.mark235, ByShape.template85, [
       (EN.Certificate.SharedKeys.v17177,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove429),
       (EN.Certificate.SharedKeys.v17577,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove903)]⟩,
     ⟨(blockIndex 6), (blockIndex 237), ByShape.mark6, ByShape.mark237, ByShape.template86, [
       (EN.Certificate.SharedKeys.v17212,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove430),
       (EN.Certificate.SharedKeys.v17605,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove904)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives0736
end
end
end

/- ENReplay.Batches.ProofsBlock316.B0003 -/
section
section
section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives0768


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 6), (blockIndex 238), ByShape.mark6, ByShape.mark238, ByShape.template86, [
      (EN.Certificate.SharedKeys.v17206,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove430),
      (EN.Certificate.SharedKeys.v17600,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove904)]⟩,
     ⟨(blockIndex 6), (blockIndex 239), ByShape.mark6, ByShape.mark239, ByShape.template86, [
       (EN.Certificate.SharedKeys.v17213,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove430),
       (EN.Certificate.SharedKeys.v17606,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove904)]⟩,
     ⟨(blockIndex 6), (blockIndex 241), ByShape.mark6, ByShape.mark241, ByShape.template86, [
       (EN.Certificate.SharedKeys.v17199,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove430),
       (EN.Certificate.SharedKeys.v17594,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove904)]⟩,
     ⟨(blockIndex 6), (blockIndex 242), ByShape.mark6, ByShape.mark242, ByShape.template86, [
       (EN.Certificate.SharedKeys.v17217,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove430),
       (EN.Certificate.SharedKeys.v17609,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove904)]⟩,
     ⟨(blockIndex 6), (blockIndex 243), ByShape.mark6, ByShape.mark243, ByShape.template86, [
       (EN.Certificate.SharedKeys.v17215,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove430),
       (EN.Certificate.SharedKeys.v17607,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove904)]⟩,
     ⟨(blockIndex 6), (blockIndex 244), ByShape.mark6, ByShape.mark244, ByShape.template86, [
       (EN.Certificate.SharedKeys.v17216,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove430),
       (EN.Certificate.SharedKeys.v17608,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove904)]⟩,
     ⟨(blockIndex 6), (blockIndex 246), ByShape.mark6, ByShape.mark246, ByShape.template87, [
       (EN.Certificate.SharedKeys.v17391,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove435),
       (EN.Certificate.SharedKeys.v17623,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove913)]⟩,
     ⟨(blockIndex 6), (blockIndex 247), ByShape.mark6, ByShape.mark247, ByShape.template87, [
       (EN.Certificate.SharedKeys.v17392,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove435),
       (EN.Certificate.SharedKeys.v17624,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove913)]⟩,
     ⟨(blockIndex 6), (blockIndex 248), ByShape.mark6, ByShape.mark248, ByShape.template87, [
       (EN.Certificate.SharedKeys.v17393,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove435),
       (EN.Certificate.SharedKeys.v17625,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove913)]⟩,
     ⟨(blockIndex 6), (blockIndex 250), ByShape.mark6, ByShape.mark250, ByShape.template87, [
       (EN.Certificate.SharedKeys.v17398,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove435),
       (EN.Certificate.SharedKeys.v17629,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove913)]⟩,
     ⟨(blockIndex 6), (blockIndex 251), ByShape.mark6, ByShape.mark251, ByShape.template87, [
       (EN.Certificate.SharedKeys.v17395,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove435),
       (EN.Certificate.SharedKeys.v17626,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove913)]⟩,
     ⟨(blockIndex 6), (blockIndex 252), ByShape.mark6, ByShape.mark252, ByShape.template87, [
       (EN.Certificate.SharedKeys.v17396,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove435),
       (EN.Certificate.SharedKeys.v17627,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove913)]⟩,
     ⟨(blockIndex 6), (blockIndex 253), ByShape.mark6, ByShape.mark253, ByShape.template87, [
       (EN.Certificate.SharedKeys.v17397,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove435),
       (EN.Certificate.SharedKeys.v17628,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove913)]⟩,
     ⟨(blockIndex 6), (blockIndex 255), ByShape.mark6, ByShape.mark255, ByShape.template88, [
       (EN.Certificate.SharedKeys.v17425,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove436),
       (EN.Certificate.SharedKeys.v17640,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove918)]⟩,
     ⟨(blockIndex 6), (blockIndex 256), ByShape.mark6, ByShape.mark256, ByShape.template88, [
       (EN.Certificate.SharedKeys.v17426,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove436),
       (EN.Certificate.SharedKeys.v17641,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove918)]⟩,
     ⟨(blockIndex 6), (blockIndex 257), ByShape.mark6, ByShape.mark257, ByShape.template88, [
       (EN.Certificate.SharedKeys.v17427,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove436),
       (EN.Certificate.SharedKeys.v17642,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove918)]⟩,
     ⟨(blockIndex 6), (blockIndex 259), ByShape.mark6, ByShape.mark259, ByShape.template88, [
       (EN.Certificate.SharedKeys.v17419,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove436),
       (EN.Certificate.SharedKeys.v17637,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove918)]⟩,
     ⟨(blockIndex 6), (blockIndex 260), ByShape.mark6, ByShape.mark260, ByShape.template88, [
       (EN.Certificate.SharedKeys.v17432,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove436),
       (EN.Certificate.SharedKeys.v17646,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove918)]⟩,
     ⟨(blockIndex 6), (blockIndex 261), ByShape.mark6, ByShape.mark261, ByShape.template88, [
       (EN.Certificate.SharedKeys.v17429,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove436),
       (EN.Certificate.SharedKeys.v17643,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove918)]⟩,
     ⟨(blockIndex 6), (blockIndex 262), ByShape.mark6, ByShape.mark262, ByShape.template88, [
       (EN.Certificate.SharedKeys.v17430,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove436),
       (EN.Certificate.SharedKeys.v17644,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove918)]⟩,
     ⟨(blockIndex 6), (blockIndex 263), ByShape.mark6, ByShape.mark263, ByShape.template88, [
       (EN.Certificate.SharedKeys.v17431,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove436),
       (EN.Certificate.SharedKeys.v17645,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove918)]⟩,
     ⟨(blockIndex 9), (blockIndex 9), ByShape.mark9, ByShape.mark9, ByShape.template35, [
       (EN.Certificate.SharedKeys.v00956,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 9), (blockIndex 10), ByShape.mark9, ByShape.mark10, ByShape.template36, [
       (EN.Certificate.SharedKeys.v03858,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 9), (blockIndex 11), ByShape.mark9, ByShape.mark11, ByShape.template35, [
       (EN.Certificate.SharedKeys.v00968,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 9), (blockIndex 12), ByShape.mark9, ByShape.mark12, ByShape.template36, [
       (EN.Certificate.SharedKeys.v03863,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 9), (blockIndex 13), ByShape.mark9, ByShape.mark13, ByShape.template36, [
       (EN.Certificate.SharedKeys.v03863,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 9), (blockIndex 14), ByShape.mark9, ByShape.mark14, ByShape.template35, [
       (EN.Certificate.SharedKeys.v00984,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 9), (blockIndex 15), ByShape.mark9, ByShape.mark15, ByShape.template36, [
       (EN.Certificate.SharedKeys.v03868,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 9), (blockIndex 16), ByShape.mark9, ByShape.mark16, ByShape.template37, [
       (EN.Certificate.SharedKeys.v00923,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 9), (blockIndex 17), ByShape.mark9, ByShape.mark17, ByShape.template38, [
       (EN.Certificate.SharedKeys.v03985,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 9), (blockIndex 18), ByShape.mark9, ByShape.mark18, ByShape.template37, [
       (EN.Certificate.SharedKeys.v00922,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 9), (blockIndex 19), ByShape.mark9, ByShape.mark19, ByShape.template38, [
       (EN.Certificate.SharedKeys.v04010,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove13)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives0768
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives0800


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 9), (blockIndex 20), ByShape.mark9, ByShape.mark20, ByShape.template37, [
      (EN.Certificate.SharedKeys.v00955,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 9), (blockIndex 21), ByShape.mark9, ByShape.mark21, ByShape.template38, [
       (EN.Certificate.SharedKeys.v04029,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 9), (blockIndex 22), ByShape.mark9, ByShape.mark22, ByShape.template37, [
       (EN.Certificate.SharedKeys.v00967,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 9), (blockIndex 23), ByShape.mark9, ByShape.mark23, ByShape.template38, [
       (EN.Certificate.SharedKeys.v04035,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 9), (blockIndex 24), ByShape.mark9, ByShape.mark24, ByShape.template37, [
       (EN.Certificate.SharedKeys.v00983,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 9), (blockIndex 25), ByShape.mark9, ByShape.mark25, ByShape.template38, [
       (EN.Certificate.SharedKeys.v04042,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 9), (blockIndex 26), ByShape.mark9, ByShape.mark26, ByShape.template38, [
       (EN.Certificate.SharedKeys.v04049,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 9), (blockIndex 27), ByShape.mark9, ByShape.mark27, ByShape.template39, [
       (EN.Certificate.SharedKeys.v04143,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove15)]⟩,
     ⟨(blockIndex 9), (blockIndex 28), ByShape.mark9, ByShape.mark28, ByShape.template39, [
       (EN.Certificate.SharedKeys.v04167,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove15)]⟩,
     ⟨(blockIndex 9), (blockIndex 29), ByShape.mark9, ByShape.mark29, ByShape.template39, [
       (EN.Certificate.SharedKeys.v04185,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove15)]⟩,
     ⟨(blockIndex 9), (blockIndex 30), ByShape.mark9, ByShape.mark30, ByShape.template39, [
       (EN.Certificate.SharedKeys.v04190,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove15)]⟩,
     ⟨(blockIndex 9), (blockIndex 31), ByShape.mark9, ByShape.mark31, ByShape.template39, [
       (EN.Certificate.SharedKeys.v04167,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove17)]⟩,
     ⟨(blockIndex 9), (blockIndex 32), ByShape.mark9, ByShape.mark32, ByShape.template39, [
       (EN.Certificate.SharedKeys.v04197,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove15)]⟩,
     ⟨(blockIndex 9), (blockIndex 33), ByShape.mark9, ByShape.mark33, ByShape.template39, [
       (EN.Certificate.SharedKeys.v04197,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove17)]⟩,
     ⟨(blockIndex 9), (blockIndex 52), ByShape.mark9, ByShape.mark52, ByShape.template43, [
       (EN.Certificate.SharedKeys.v04577,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 9), (blockIndex 54), ByShape.mark9, ByShape.mark54, ByShape.template43, [
       (EN.Certificate.SharedKeys.v04601,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 9), (blockIndex 55), ByShape.mark9, ByShape.mark55, ByShape.template43, [
       (EN.Certificate.SharedKeys.v04606,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 9), (blockIndex 56), ByShape.mark9, ByShape.mark56, ByShape.template43, [
       (EN.Certificate.SharedKeys.v04612,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 9), (blockIndex 57), ByShape.mark9, ByShape.mark57, ByShape.template43, [
       (EN.Certificate.SharedKeys.v04619,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 9), (blockIndex 59), ByShape.mark9, ByShape.mark59, ByShape.template44, [
       (EN.Certificate.SharedKeys.v04657,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 9), (blockIndex 61), ByShape.mark9, ByShape.mark61, ByShape.template44, [
       (EN.Certificate.SharedKeys.v04673,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 9), (blockIndex 62), ByShape.mark9, ByShape.mark62, ByShape.template44, [
       (EN.Certificate.SharedKeys.v04677,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 9), (blockIndex 63), ByShape.mark9, ByShape.mark63, ByShape.template44, [
       (EN.Certificate.SharedKeys.v04657,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 9), (blockIndex 64), ByShape.mark9, ByShape.mark64, ByShape.template44, [
       (EN.Certificate.SharedKeys.v04683,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 9), (blockIndex 65), ByShape.mark9, ByShape.mark65, ByShape.template44, [
       (EN.Certificate.SharedKeys.v04683,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 9), (blockIndex 67), ByShape.mark9, ByShape.mark67, ByShape.template45, [
       (EN.Certificate.SharedKeys.v00921,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 9), (blockIndex 68), ByShape.mark9, ByShape.mark68, ByShape.template46, [
       (EN.Certificate.SharedKeys.v04763,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 9), (blockIndex 71), ByShape.mark9, ByShape.mark71, ByShape.template45, [
       (EN.Certificate.SharedKeys.v00954,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 9), (blockIndex 72), ByShape.mark9, ByShape.mark72, ByShape.template46, [
       (EN.Certificate.SharedKeys.v04756,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 9), (blockIndex 73), ByShape.mark9, ByShape.mark73, ByShape.template45, [
       (EN.Certificate.SharedKeys.v00966,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 9), (blockIndex 74), ByShape.mark9, ByShape.mark74, ByShape.template46, [
       (EN.Certificate.SharedKeys.v04769,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 9), (blockIndex 75), ByShape.mark9, ByShape.mark75, ByShape.template45, [
       (EN.Certificate.SharedKeys.v00982,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove0)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives0800
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives0832


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 9), (blockIndex 76), ByShape.mark9, ByShape.mark76, ByShape.template46, [
      (EN.Certificate.SharedKeys.v04781,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 9), (blockIndex 77), ByShape.mark9, ByShape.mark77, ByShape.template46, [
       (EN.Certificate.SharedKeys.v04775,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 9), (blockIndex 78), ByShape.mark9, ByShape.mark78, ByShape.template47, [
       (EN.Certificate.SharedKeys.v04862,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 9), (blockIndex 80), ByShape.mark9, ByShape.mark80, ByShape.template47, [
       (EN.Certificate.SharedKeys.v04857,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 9), (blockIndex 81), ByShape.mark9, ByShape.mark81, ByShape.template47, [
       (EN.Certificate.SharedKeys.v04873,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 9), (blockIndex 82), ByShape.mark9, ByShape.mark82, ByShape.template47, [
       (EN.Certificate.SharedKeys.v04867,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 9), (blockIndex 83), ByShape.mark9, ByShape.mark83, ByShape.template47, [
       (EN.Certificate.SharedKeys.v04885,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 9), (blockIndex 84), ByShape.mark9, ByShape.mark84, ByShape.template47, [
       (EN.Certificate.SharedKeys.v04879,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 9), (blockIndex 85), ByShape.mark9, ByShape.mark85, ByShape.template48, [
       (EN.Certificate.SharedKeys.v05503,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 9), (blockIndex 86), ByShape.mark9, ByShape.mark86, ByShape.template48, [
       (EN.Certificate.SharedKeys.v05552,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 9), (blockIndex 87), ByShape.mark9, ByShape.mark87, ByShape.template48, [
       (EN.Certificate.SharedKeys.v05545,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 9), (blockIndex 88), ByShape.mark9, ByShape.mark88, ByShape.template48, [
       (EN.Certificate.SharedKeys.v05559,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 9), (blockIndex 89), ByShape.mark9, ByShape.mark89, ByShape.template48, [
       (EN.Certificate.SharedKeys.v05573,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 9), (blockIndex 90), ByShape.mark9, ByShape.mark90, ByShape.template48, [
       (EN.Certificate.SharedKeys.v05566,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 9), (blockIndex 91), ByShape.mark9, ByShape.mark91, ByShape.template48, [
       (EN.Certificate.SharedKeys.v05580,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 9), (blockIndex 92), ByShape.mark9, ByShape.mark92, ByShape.template49, [
       (EN.Certificate.SharedKeys.v05704,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 9), (blockIndex 93), ByShape.mark9, ByShape.mark93, ByShape.template49, [
       (EN.Certificate.SharedKeys.v05751,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 9), (blockIndex 94), ByShape.mark9, ByShape.mark94, ByShape.template49, [
       (EN.Certificate.SharedKeys.v05746,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 9), (blockIndex 95), ByShape.mark9, ByShape.mark95, ByShape.template49, [
       (EN.Certificate.SharedKeys.v05758,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 9), (blockIndex 96), ByShape.mark9, ByShape.mark96, ByShape.template49, [
       (EN.Certificate.SharedKeys.v05711,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove48)]⟩,
     ⟨(blockIndex 9), (blockIndex 97), ByShape.mark9, ByShape.mark97, ByShape.template49, [
       (EN.Certificate.SharedKeys.v05772,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 9), (blockIndex 98), ByShape.mark9, ByShape.mark98, ByShape.template49, [
       (EN.Certificate.SharedKeys.v05765,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 9), (blockIndex 99), ByShape.mark9, ByShape.mark99, ByShape.template49, [
       (EN.Certificate.SharedKeys.v05779,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 9), (blockIndex 115), ByShape.mark9, ByShape.mark115, ByShape.template52, [
       (EN.Certificate.SharedKeys.v06674,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove52)]⟩,
     ⟨(blockIndex 9), (blockIndex 117), ByShape.mark9, ByShape.mark117, ByShape.template52, [
       (EN.Certificate.SharedKeys.v06715,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove52)]⟩,
     ⟨(blockIndex 9), (blockIndex 118), ByShape.mark9, ByShape.mark118, ByShape.template52, [
       (EN.Certificate.SharedKeys.v06721,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove52)]⟩,
     ⟨(blockIndex 9), (blockIndex 119), ByShape.mark9, ByShape.mark119, ByShape.template52, [
       (EN.Certificate.SharedKeys.v06740,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove52)]⟩,
     ⟨(blockIndex 9), (blockIndex 120), ByShape.mark9, ByShape.mark120, ByShape.template52, [
       (EN.Certificate.SharedKeys.v06728,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove52)]⟩,
     ⟨(blockIndex 9), (blockIndex 122), ByShape.mark9, ByShape.mark122, ByShape.template52, [
       (EN.Certificate.SharedKeys.v06734,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove52)]⟩,
     ⟨(blockIndex 9), (blockIndex 123), ByShape.mark9, ByShape.mark123, ByShape.template53, [
       (EN.Certificate.SharedKeys.v06874,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove54)]⟩,
     ⟨(blockIndex 9), (blockIndex 125), ByShape.mark9, ByShape.mark125, ByShape.template53, [
       (EN.Certificate.SharedKeys.v06915,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove54)]⟩,
     ⟨(blockIndex 9), (blockIndex 126), ByShape.mark9, ByShape.mark126, ByShape.template53, [
       (EN.Certificate.SharedKeys.v06921,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove54)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives0832
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives0864


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 9), (blockIndex 127), ByShape.mark9, ByShape.mark127, ByShape.template53, [
      (EN.Certificate.SharedKeys.v06829,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove54)]⟩,
     ⟨(blockIndex 9), (blockIndex 128), ByShape.mark9, ByShape.mark128, ByShape.template53, [
       (EN.Certificate.SharedKeys.v06940,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove54)]⟩,
     ⟨(blockIndex 9), (blockIndex 129), ByShape.mark9, ByShape.mark129, ByShape.template53, [
       (EN.Certificate.SharedKeys.v06928,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove54)]⟩,
     ⟨(blockIndex 9), (blockIndex 131), ByShape.mark9, ByShape.mark131, ByShape.template53, [
       (EN.Certificate.SharedKeys.v06934,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove54)]⟩,
     ⟨(blockIndex 9), (blockIndex 132), ByShape.mark9, ByShape.mark132, ByShape.template89, [
       (EN.Certificate.SharedKeys.v00920,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 9), (blockIndex 133), ByShape.mark9, ByShape.mark133, ByShape.template90, [
       (EN.Certificate.SharedKeys.v04801,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove56)]⟩,
     ⟨(blockIndex 9), (blockIndex 136), ByShape.mark9, ByShape.mark136, ByShape.template89, [
       (EN.Certificate.SharedKeys.v00953,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 9), (blockIndex 137), ByShape.mark9, ByShape.mark137, ByShape.template90, [
       (EN.Certificate.SharedKeys.v04821,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove56)]⟩,
     ⟨(blockIndex 9), (blockIndex 138), ByShape.mark9, ByShape.mark138, ByShape.template89, [
       (EN.Certificate.SharedKeys.v00966,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 9), (blockIndex 139), ByShape.mark9, ByShape.mark139, ByShape.template90, [
       (EN.Certificate.SharedKeys.v04769,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove56)]⟩,
     ⟨(blockIndex 9), (blockIndex 140), ByShape.mark9, ByShape.mark140, ByShape.template89, [
       (EN.Certificate.SharedKeys.v00981,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 9), (blockIndex 141), ByShape.mark9, ByShape.mark141, ByShape.template90, [
       (EN.Certificate.SharedKeys.v04833,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove56)]⟩,
     ⟨(blockIndex 9), (blockIndex 142), ByShape.mark9, ByShape.mark142, ByShape.template90, [
       (EN.Certificate.SharedKeys.v04827,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove56)]⟩,
     ⟨(blockIndex 9), (blockIndex 143), ByShape.mark9, ByShape.mark143, ByShape.template91, [
       (EN.Certificate.SharedKeys.v04873,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove58)]⟩,
     ⟨(blockIndex 9), (blockIndex 145), ByShape.mark9, ByShape.mark145, ByShape.template91, [
       (EN.Certificate.SharedKeys.v04889,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 9), (blockIndex 146), ByShape.mark9, ByShape.mark146, ByShape.template91, [
       (EN.Certificate.SharedKeys.v04873,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 9), (blockIndex 147), ByShape.mark9, ByShape.mark147, ByShape.template91, [
       (EN.Certificate.SharedKeys.v04873,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove61)]⟩,
     ⟨(blockIndex 9), (blockIndex 148), ByShape.mark9, ByShape.mark148, ByShape.template91, [
       (EN.Certificate.SharedKeys.v04894,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove58)]⟩,
     ⟨(blockIndex 9), (blockIndex 149), ByShape.mark9, ByShape.mark149, ByShape.template91, [
       (EN.Certificate.SharedKeys.v04894,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 9), (blockIndex 150), ByShape.mark9, ByShape.mark150, ByShape.template92, [
       (EN.Certificate.SharedKeys.v05517,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 9), (blockIndex 151), ByShape.mark9, ByShape.mark151, ByShape.template92, [
       (EN.Certificate.SharedKeys.v05594,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 9), (blockIndex 152), ByShape.mark9, ByShape.mark152, ByShape.template92, [
       (EN.Certificate.SharedKeys.v05622,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 9), (blockIndex 153), ByShape.mark9, ByShape.mark153, ByShape.template92, [
       (EN.Certificate.SharedKeys.v05559,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 9), (blockIndex 154), ByShape.mark9, ByShape.mark154, ByShape.template92, [
       (EN.Certificate.SharedKeys.v05636,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 9), (blockIndex 155), ByShape.mark9, ByShape.mark155, ByShape.template92, [
       (EN.Certificate.SharedKeys.v05629,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 9), (blockIndex 156), ByShape.mark9, ByShape.mark156, ByShape.template92, [
       (EN.Certificate.SharedKeys.v05643,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 9), (blockIndex 157), ByShape.mark9, ByShape.mark157, ByShape.template93, [
       (EN.Certificate.SharedKeys.v05718,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 9), (blockIndex 158), ByShape.mark9, ByShape.mark158, ByShape.template93, [
       (EN.Certificate.SharedKeys.v05758,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove67)]⟩,
     ⟨(blockIndex 9), (blockIndex 159), ByShape.mark9, ByShape.mark159, ByShape.template93, [
       (EN.Certificate.SharedKeys.v05784,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 9), (blockIndex 160), ByShape.mark9, ByShape.mark160, ByShape.template93, [
       (EN.Certificate.SharedKeys.v05758,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 9), (blockIndex 161), ByShape.mark9, ByShape.mark161, ByShape.template93, [
       (EN.Certificate.SharedKeys.v05718,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove67)]⟩,
     ⟨(blockIndex 9), (blockIndex 162), ByShape.mark9, ByShape.mark162, ByShape.template93, [
       (EN.Certificate.SharedKeys.v05796,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove66)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives0864
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives0896


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 9), (blockIndex 163), ByShape.mark9, ByShape.mark163, ByShape.template93, [
      (EN.Certificate.SharedKeys.v05789,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 9), (blockIndex 164), ByShape.mark9, ByShape.mark164, ByShape.template93, [
       (EN.Certificate.SharedKeys.v05796,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove67)]⟩,
     ⟨(blockIndex 9), (blockIndex 180), ByShape.mark9, ByShape.mark180, ByShape.template94, [
       (EN.Certificate.SharedKeys.v06681,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 9), (blockIndex 182), ByShape.mark9, ByShape.mark182, ByShape.template94, [
       (EN.Certificate.SharedKeys.v06746,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 9), (blockIndex 183), ByShape.mark9, ByShape.mark183, ByShape.template94, [
       (EN.Certificate.SharedKeys.v06721,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 9), (blockIndex 184), ByShape.mark9, ByShape.mark184, ByShape.template94, [
       (EN.Certificate.SharedKeys.v06765,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 9), (blockIndex 185), ByShape.mark9, ByShape.mark185, ByShape.template94, [
       (EN.Certificate.SharedKeys.v06753,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 9), (blockIndex 187), ByShape.mark9, ByShape.mark187, ByShape.template94, [
       (EN.Certificate.SharedKeys.v06759,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 9), (blockIndex 188), ByShape.mark9, ByShape.mark188, ByShape.template95, [
       (EN.Certificate.SharedKeys.v06881,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove73)]⟩,
     ⟨(blockIndex 9), (blockIndex 190), ByShape.mark9, ByShape.mark190, ByShape.template95, [
       (EN.Certificate.SharedKeys.v06946,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove73)]⟩,
     ⟨(blockIndex 9), (blockIndex 191), ByShape.mark9, ByShape.mark191, ByShape.template95, [
       (EN.Certificate.SharedKeys.v06921,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove73)]⟩,
     ⟨(blockIndex 9), (blockIndex 192), ByShape.mark9, ByShape.mark192, ByShape.template95, [
       (EN.Certificate.SharedKeys.v06835,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove73)]⟩,
     ⟨(blockIndex 9), (blockIndex 193), ByShape.mark9, ByShape.mark193, ByShape.template95, [
       (EN.Certificate.SharedKeys.v06965,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove73)]⟩,
     ⟨(blockIndex 9), (blockIndex 194), ByShape.mark9, ByShape.mark194, ByShape.template95, [
       (EN.Certificate.SharedKeys.v06953,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove73)]⟩,
     ⟨(blockIndex 9), (blockIndex 196), ByShape.mark9, ByShape.mark196, ByShape.template95, [
       (EN.Certificate.SharedKeys.v06959,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove73)]⟩,
     ⟨(blockIndex 9), (blockIndex 197), ByShape.mark9, ByShape.mark197, ByShape.template54, [
       (EN.Certificate.SharedKeys.v07232,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove75)]⟩,
     ⟨(blockIndex 9), (blockIndex 199), ByShape.mark9, ByShape.mark199, ByShape.template54, [
       (EN.Certificate.SharedKeys.v07251,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove75)]⟩,
     ⟨(blockIndex 9), (blockIndex 200), ByShape.mark9, ByShape.mark200, ByShape.template54, [
       (EN.Certificate.SharedKeys.v07256,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove75)]⟩,
     ⟨(blockIndex 9), (blockIndex 201), ByShape.mark9, ByShape.mark201, ByShape.template54, [
       (EN.Certificate.SharedKeys.v07274,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove75)]⟩,
     ⟨(blockIndex 9), (blockIndex 202), ByShape.mark9, ByShape.mark202, ByShape.template54, [
       (EN.Certificate.SharedKeys.v07262,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove75)]⟩,
     ⟨(blockIndex 9), (blockIndex 203), ByShape.mark9, ByShape.mark203, ByShape.template54, [
       (EN.Certificate.SharedKeys.v07268,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove75)]⟩,
     ⟨(blockIndex 9), (blockIndex 204), ByShape.mark9, ByShape.mark204, ByShape.template55, [
       (EN.Certificate.SharedKeys.v07342,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove78)]⟩,
     ⟨(blockIndex 9), (blockIndex 206), ByShape.mark9, ByShape.mark206, ByShape.template55, [
       (EN.Certificate.SharedKeys.v07361,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove78)]⟩,
     ⟨(blockIndex 9), (blockIndex 207), ByShape.mark9, ByShape.mark207, ByShape.template55, [
       (EN.Certificate.SharedKeys.v07366,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove78)]⟩,
     ⟨(blockIndex 9), (blockIndex 208), ByShape.mark9, ByShape.mark208, ByShape.template55, [
       (EN.Certificate.SharedKeys.v07313,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove78)]⟩,
     ⟨(blockIndex 9), (blockIndex 209), ByShape.mark9, ByShape.mark209, ByShape.template55, [
       (EN.Certificate.SharedKeys.v07384,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove78)]⟩,
     ⟨(blockIndex 9), (blockIndex 210), ByShape.mark9, ByShape.mark210, ByShape.template55, [
       (EN.Certificate.SharedKeys.v07372,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove78)]⟩,
     ⟨(blockIndex 9), (blockIndex 211), ByShape.mark9, ByShape.mark211, ByShape.template55, [
       (EN.Certificate.SharedKeys.v07378,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove78)]⟩,
     ⟨(blockIndex 9), (blockIndex 212), ByShape.mark9, ByShape.mark212, ByShape.template56, [
       (EN.Certificate.SharedKeys.v07729,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove81)]⟩,
     ⟨(blockIndex 9), (blockIndex 213), ByShape.mark9, ByShape.mark213, ByShape.template56, [
       (EN.Certificate.SharedKeys.v07761,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove81)]⟩,
     ⟨(blockIndex 9), (blockIndex 214), ByShape.mark9, ByShape.mark214, ByShape.template56, [
       (EN.Certificate.SharedKeys.v07787,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove81)]⟩,
     ⟨(blockIndex 9), (blockIndex 215), ByShape.mark9, ByShape.mark215, ByShape.template56, [
       (EN.Certificate.SharedKeys.v07793,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove81)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives0896
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives0928


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 9), (blockIndex 216), ByShape.mark9, ByShape.mark216, ByShape.template56, [
      (EN.Certificate.SharedKeys.v07821,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove81)]⟩,
     ⟨(blockIndex 9), (blockIndex 217), ByShape.mark9, ByShape.mark217, ByShape.template56, [
       (EN.Certificate.SharedKeys.v07800,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove81)]⟩,
     ⟨(blockIndex 9), (blockIndex 218), ByShape.mark9, ByShape.mark218, ByShape.template56, [
       (EN.Certificate.SharedKeys.v07807,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove81)]⟩,
     ⟨(blockIndex 9), (blockIndex 219), ByShape.mark9, ByShape.mark219, ByShape.template56, [
       (EN.Certificate.SharedKeys.v07814,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove81)]⟩,
     ⟨(blockIndex 9), (blockIndex 220), ByShape.mark9, ByShape.mark220, ByShape.template57, [
       (EN.Certificate.SharedKeys.v07929,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove83)]⟩,
     ⟨(blockIndex 9), (blockIndex 221), ByShape.mark9, ByShape.mark221, ByShape.template57, [
       (EN.Certificate.SharedKeys.v07961,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove83)]⟩,
     ⟨(blockIndex 9), (blockIndex 222), ByShape.mark9, ByShape.mark222, ByShape.template57, [
       (EN.Certificate.SharedKeys.v07987,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove83)]⟩,
     ⟨(blockIndex 9), (blockIndex 223), ByShape.mark9, ByShape.mark223, ByShape.template57, [
       (EN.Certificate.SharedKeys.v07993,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove83)]⟩,
     ⟨(blockIndex 9), (blockIndex 224), ByShape.mark9, ByShape.mark224, ByShape.template57, [
       (EN.Certificate.SharedKeys.v07891,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove83)]⟩,
     ⟨(blockIndex 9), (blockIndex 225), ByShape.mark9, ByShape.mark225, ByShape.template57, [
       (EN.Certificate.SharedKeys.v08021,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove83)]⟩,
     ⟨(blockIndex 9), (blockIndex 226), ByShape.mark9, ByShape.mark226, ByShape.template57, [
       (EN.Certificate.SharedKeys.v08000,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove83)]⟩,
     ⟨(blockIndex 9), (blockIndex 227), ByShape.mark9, ByShape.mark227, ByShape.template57, [
       (EN.Certificate.SharedKeys.v08007,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove83)]⟩,
     ⟨(blockIndex 9), (blockIndex 228), ByShape.mark9, ByShape.mark228, ByShape.template57, [
       (EN.Certificate.SharedKeys.v08014,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove83)]⟩,
     ⟨(blockIndex 9), (blockIndex 246), ByShape.mark9, ByShape.mark246, ByShape.template60, [
       (EN.Certificate.SharedKeys.v08084,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove89)]⟩,
     ⟨(blockIndex 9), (blockIndex 248), ByShape.mark9, ByShape.mark248, ByShape.template60, [
       (EN.Certificate.SharedKeys.v08112,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove89)]⟩,
     ⟨(blockIndex 9), (blockIndex 249), ByShape.mark9, ByShape.mark249, ByShape.template60, [
       (EN.Certificate.SharedKeys.v08117,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove89)]⟩,
     ⟨(blockIndex 9), (blockIndex 250), ByShape.mark9, ByShape.mark250, ByShape.template60, [
       (EN.Certificate.SharedKeys.v08132,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove89)]⟩,
     ⟨(blockIndex 9), (blockIndex 251), ByShape.mark9, ByShape.mark251, ByShape.template60, [
       (EN.Certificate.SharedKeys.v08099,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove92)]⟩,
     ⟨(blockIndex 9), (blockIndex 253), ByShape.mark9, ByShape.mark253, ByShape.template60, [
       (EN.Certificate.SharedKeys.v08122,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove92)]⟩,
     ⟨(blockIndex 9), (blockIndex 254), ByShape.mark9, ByShape.mark254, ByShape.template60, [
       (EN.Certificate.SharedKeys.v08126,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove93)]⟩,
     ⟨(blockIndex 9), (blockIndex 255), ByShape.mark9, ByShape.mark255, ByShape.template61, [
       (EN.Certificate.SharedKeys.v08174,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove95)]⟩,
     ⟨(blockIndex 9), (blockIndex 257), ByShape.mark9, ByShape.mark257, ByShape.template61, [
       (EN.Certificate.SharedKeys.v08202,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove95)]⟩,
     ⟨(blockIndex 9), (blockIndex 258), ByShape.mark9, ByShape.mark258, ByShape.template61, [
       (EN.Certificate.SharedKeys.v08207,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove95)]⟩,
     ⟨(blockIndex 9), (blockIndex 259), ByShape.mark9, ByShape.mark259, ByShape.template61, [
       (EN.Certificate.SharedKeys.v08152,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove95)]⟩,
     ⟨(blockIndex 9), (blockIndex 260), ByShape.mark9, ByShape.mark260, ByShape.template61, [
       (EN.Certificate.SharedKeys.v08222,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove95)]⟩,
     ⟨(blockIndex 9), (blockIndex 261), ByShape.mark9, ByShape.mark261, ByShape.template61, [
       (EN.Certificate.SharedKeys.v08189,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove98)]⟩,
     ⟨(blockIndex 9), (blockIndex 263), ByShape.mark9, ByShape.mark263, ByShape.template61, [
       (EN.Certificate.SharedKeys.v08212,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove98)]⟩,
     ⟨(blockIndex 9), (blockIndex 264), ByShape.mark9, ByShape.mark264, ByShape.template61, [
       (EN.Certificate.SharedKeys.v08216,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove99)]⟩,
     ⟨(blockIndex 10), (blockIndex 10), ByShape.mark10, ByShape.mark10, ByShape.template62, [
       (EN.Certificate.SharedKeys.v15952,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove101),
       (EN.Certificate.SharedKeys.v16209,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove608)]⟩,
     ⟨(blockIndex 10), (blockIndex 12), ByShape.mark10, ByShape.mark12, ByShape.template62, [
       (EN.Certificate.SharedKeys.v15953,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove101),
       (EN.Certificate.SharedKeys.v16210,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove608)]⟩,
     ⟨(blockIndex 10), (blockIndex 13), ByShape.mark10, ByShape.mark13, ByShape.template62, [
       (EN.Certificate.SharedKeys.v15953,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove102),
       (EN.Certificate.SharedKeys.v16206,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove609)]⟩,
     ⟨(blockIndex 10), (blockIndex 14), ByShape.mark10, ByShape.mark14, ByShape.template63, [
       (EN.Certificate.SharedKeys.v03868,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove4)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives0928
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives0960


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 10), (blockIndex 15), ByShape.mark10, ByShape.mark15, ByShape.template62, [
      (EN.Certificate.SharedKeys.v15954,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove101),
      (EN.Certificate.SharedKeys.v16211,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove606)]⟩,
     ⟨(blockIndex 10), (blockIndex 16), ByShape.mark10, ByShape.mark16, ByShape.template64, [
       (EN.Certificate.SharedKeys.v03847,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 10), (blockIndex 17), ByShape.mark10, ByShape.mark17, ByShape.template65, [
       (EN.Certificate.SharedKeys.v15977,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove106),
       (EN.Certificate.SharedKeys.v16350,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove610)]⟩,
     ⟨(blockIndex 10), (blockIndex 18), ByShape.mark10, ByShape.mark18, ByShape.template64, [
       (EN.Certificate.SharedKeys.v03846,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove10)]⟩,
     ⟨(blockIndex 10), (blockIndex 19), ByShape.mark10, ByShape.mark19, ByShape.template65, [
       (EN.Certificate.SharedKeys.v15981,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove106),
       (EN.Certificate.SharedKeys.v16361,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove610)]⟩,
     ⟨(blockIndex 10), (blockIndex 20), ByShape.mark10, ByShape.mark20, ByShape.template64, [
       (EN.Certificate.SharedKeys.v03857,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove10)]⟩,
     ⟨(blockIndex 10), (blockIndex 21), ByShape.mark10, ByShape.mark21, ByShape.template65, [
       (EN.Certificate.SharedKeys.v15984,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove106),
       (EN.Certificate.SharedKeys.v16365,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove610)]⟩,
     ⟨(blockIndex 10), (blockIndex 22), ByShape.mark10, ByShape.mark22, ByShape.template64, [
       (EN.Certificate.SharedKeys.v03862,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove10)]⟩,
     ⟨(blockIndex 10), (blockIndex 23), ByShape.mark10, ByShape.mark23, ByShape.template65, [
       (EN.Certificate.SharedKeys.v15985,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove106),
       (EN.Certificate.SharedKeys.v16366,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove610)]⟩,
     ⟨(blockIndex 10), (blockIndex 24), ByShape.mark10, ByShape.mark24, ByShape.template64, [
       (EN.Certificate.SharedKeys.v03867,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove10)]⟩,
     ⟨(blockIndex 10), (blockIndex 25), ByShape.mark10, ByShape.mark25, ByShape.template65, [
       (EN.Certificate.SharedKeys.v15986,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove106),
       (EN.Certificate.SharedKeys.v16368,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove610)]⟩,
     ⟨(blockIndex 10), (blockIndex 26), ByShape.mark10, ByShape.mark26, ByShape.template65, [
       (EN.Certificate.SharedKeys.v15987,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove106),
       (EN.Certificate.SharedKeys.v16367,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove610)]⟩,
     ⟨(blockIndex 10), (blockIndex 27), ByShape.mark10, ByShape.mark27, ByShape.template66, [
       (EN.Certificate.SharedKeys.v16003,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove109),
       (EN.Certificate.SharedKeys.v16380,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove611)]⟩,
     ⟨(blockIndex 10), (blockIndex 28), ByShape.mark10, ByShape.mark28, ByShape.template66, [
       (EN.Certificate.SharedKeys.v16007,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove109),
       (EN.Certificate.SharedKeys.v16386,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove612)]⟩,
     ⟨(blockIndex 10), (blockIndex 29), ByShape.mark10, ByShape.mark29, ByShape.template66, [
       (EN.Certificate.SharedKeys.v16010,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove109),
       (EN.Certificate.SharedKeys.v16390,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove611)]⟩,
     ⟨(blockIndex 10), (blockIndex 30), ByShape.mark10, ByShape.mark30, ByShape.template66, [
       (EN.Certificate.SharedKeys.v16011,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove109),
       (EN.Certificate.SharedKeys.v16391,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove611)]⟩,
     ⟨(blockIndex 10), (blockIndex 31), ByShape.mark10, ByShape.mark31, ByShape.template66, [
       (EN.Certificate.SharedKeys.v16007,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove112),
       (EN.Certificate.SharedKeys.v16380,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove612)]⟩,
     ⟨(blockIndex 10), (blockIndex 32), ByShape.mark10, ByShape.mark32, ByShape.template66, [
       (EN.Certificate.SharedKeys.v16012,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove109),
       (EN.Certificate.SharedKeys.v16393,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove611)]⟩,
     ⟨(blockIndex 10), (blockIndex 33), ByShape.mark10, ByShape.mark33, ByShape.template66, [
       (EN.Certificate.SharedKeys.v16012,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove112),
       (EN.Certificate.SharedKeys.v16392,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove611)]⟩,
     ⟨(blockIndex 10), (blockIndex 52), ByShape.mark10, ByShape.mark52, ByShape.template70, [
       (EN.Certificate.SharedKeys.v16154,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove133),
       (EN.Certificate.SharedKeys.v16619,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove631)]⟩,
     ⟨(blockIndex 10), (blockIndex 54), ByShape.mark10, ByShape.mark54, ByShape.template70, [
       (EN.Certificate.SharedKeys.v16158,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove133),
       (EN.Certificate.SharedKeys.v16629,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove631)]⟩,
     ⟨(blockIndex 10), (blockIndex 55), ByShape.mark10, ByShape.mark55, ByShape.template70, [
       (EN.Certificate.SharedKeys.v16159,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove133),
       (EN.Certificate.SharedKeys.v16630,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove631)]⟩,
     ⟨(blockIndex 10), (blockIndex 56), ByShape.mark10, ByShape.mark56, ByShape.template70, [
       (EN.Certificate.SharedKeys.v16160,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove133),
       (EN.Certificate.SharedKeys.v16633,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove631)]⟩,
     ⟨(blockIndex 10), (blockIndex 57), ByShape.mark10, ByShape.mark57, ByShape.template70, [
       (EN.Certificate.SharedKeys.v16161,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove133),
       (EN.Certificate.SharedKeys.v16631,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove631)]⟩,
     ⟨(blockIndex 10), (blockIndex 59), ByShape.mark10, ByShape.mark59, ByShape.template71, [
       (EN.Certificate.SharedKeys.v16168,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove136),
       (EN.Certificate.SharedKeys.v16651,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove632)]⟩,
     ⟨(blockIndex 10), (blockIndex 61), ByShape.mark10, ByShape.mark61, ByShape.template71, [
       (EN.Certificate.SharedKeys.v16171,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove136),
       (EN.Certificate.SharedKeys.v16661,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove632)]⟩,
     ⟨(blockIndex 10), (blockIndex 62), ByShape.mark10, ByShape.mark62, ByShape.template71, [
       (EN.Certificate.SharedKeys.v16172,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove136),
       (EN.Certificate.SharedKeys.v16662,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove632)]⟩,
     ⟨(blockIndex 10), (blockIndex 63), ByShape.mark10, ByShape.mark63, ByShape.template71, [
       (EN.Certificate.SharedKeys.v16168,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove141),
       (EN.Certificate.SharedKeys.v16644,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove632)]⟩,
     ⟨(blockIndex 10), (blockIndex 64), ByShape.mark10, ByShape.mark64, ByShape.template71, [
       (EN.Certificate.SharedKeys.v16173,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove136),
       (EN.Certificate.SharedKeys.v16665,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove632)]⟩,
     ⟨(blockIndex 10), (blockIndex 65), ByShape.mark10, ByShape.mark65, ByShape.template71, [
       (EN.Certificate.SharedKeys.v16173,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove139),
       (EN.Certificate.SharedKeys.v16663,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove632)]⟩,
     ⟨(blockIndex 10), (blockIndex 67), ByShape.mark10, ByShape.mark67, ByShape.template72, [
       (EN.Certificate.SharedKeys.v03845,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 10), (blockIndex 68), ByShape.mark10, ByShape.mark68, ByShape.template73, [
       (EN.Certificate.SharedKeys.v16187,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove155),
       (EN.Certificate.SharedKeys.v16817,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove658)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives0960
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives0992


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 10), (blockIndex 71), ByShape.mark10, ByShape.mark71, ByShape.template72, [
      (EN.Certificate.SharedKeys.v03856,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 10), (blockIndex 72), ByShape.mark10, ByShape.mark72, ByShape.template73, [
       (EN.Certificate.SharedKeys.v16186,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove155),
       (EN.Certificate.SharedKeys.v16821,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove658)]⟩,
     ⟨(blockIndex 10), (blockIndex 73), ByShape.mark10, ByShape.mark73, ByShape.template72, [
       (EN.Certificate.SharedKeys.v03861,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove6)]⟩,
     ⟨(blockIndex 10), (blockIndex 74), ByShape.mark10, ByShape.mark74, ByShape.template73, [
       (EN.Certificate.SharedKeys.v16188,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove155),
       (EN.Certificate.SharedKeys.v16823,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove658)]⟩,
     ⟨(blockIndex 10), (blockIndex 75), ByShape.mark10, ByShape.mark75, ByShape.template72, [
       (EN.Certificate.SharedKeys.v03866,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 10), (blockIndex 76), ByShape.mark10, ByShape.mark76, ByShape.template73, [
       (EN.Certificate.SharedKeys.v16190,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove155),
       (EN.Certificate.SharedKeys.v16826,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove658)]⟩,
     ⟨(blockIndex 10), (blockIndex 77), ByShape.mark10, ByShape.mark77, ByShape.template73, [
       (EN.Certificate.SharedKeys.v16189,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove155),
       (EN.Certificate.SharedKeys.v16824,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove658)]⟩,
     ⟨(blockIndex 10), (blockIndex 78), ByShape.mark10, ByShape.mark78, ByShape.template74, [
       (EN.Certificate.SharedKeys.v16204,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove160),
       (EN.Certificate.SharedKeys.v16842,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove660)]⟩,
     ⟨(blockIndex 10), (blockIndex 80), ByShape.mark10, ByShape.mark80, ByShape.template74, [
       (EN.Certificate.SharedKeys.v16203,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove160),
       (EN.Certificate.SharedKeys.v16846,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove660)]⟩,
     ⟨(blockIndex 10), (blockIndex 81), ByShape.mark10, ByShape.mark81, ByShape.template74, [
       (EN.Certificate.SharedKeys.v16206,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove160),
       (EN.Certificate.SharedKeys.v16848,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove660)]⟩,
     ⟨(blockIndex 10), (blockIndex 82), ByShape.mark10, ByShape.mark82, ByShape.template74, [
       (EN.Certificate.SharedKeys.v16205,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove160),
       (EN.Certificate.SharedKeys.v16836,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove660)]⟩,
     ⟨(blockIndex 10), (blockIndex 83), ByShape.mark10, ByShape.mark83, ByShape.template74, [
       (EN.Certificate.SharedKeys.v16208,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove160),
       (EN.Certificate.SharedKeys.v16851,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove660)]⟩,
     ⟨(blockIndex 10), (blockIndex 84), ByShape.mark10, ByShape.mark84, ByShape.template74, [
       (EN.Certificate.SharedKeys.v16207,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove160),
       (EN.Certificate.SharedKeys.v16849,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove660)]⟩,
     ⟨(blockIndex 10), (blockIndex 85), ByShape.mark10, ByShape.mark85, ByShape.template75, [
       (EN.Certificate.SharedKeys.v16348,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove173),
       (EN.Certificate.SharedKeys.v17168,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove668)]⟩,
     ⟨(blockIndex 10), (blockIndex 86), ByShape.mark10, ByShape.mark86, ByShape.template75, [
       (EN.Certificate.SharedKeys.v16355,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove173),
       (EN.Certificate.SharedKeys.v17174,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove668)]⟩,
     ⟨(blockIndex 10), (blockIndex 87), ByShape.mark10, ByShape.mark87, ByShape.template75, [
       (EN.Certificate.SharedKeys.v16354,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove173),
       (EN.Certificate.SharedKeys.v17179,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove668)]⟩,
     ⟨(blockIndex 10), (blockIndex 88), ByShape.mark10, ByShape.mark88, ByShape.template75, [
       (EN.Certificate.SharedKeys.v16356,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove173),
       (EN.Certificate.SharedKeys.v17181,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove668)]⟩,
     ⟨(blockIndex 10), (blockIndex 89), ByShape.mark10, ByShape.mark89, ByShape.template75, [
       (EN.Certificate.SharedKeys.v16358,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove173),
       (EN.Certificate.SharedKeys.v17185,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove668)]⟩,
     ⟨(blockIndex 10), (blockIndex 90), ByShape.mark10, ByShape.mark90, ByShape.template75, [
       (EN.Certificate.SharedKeys.v16357,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove173),
       (EN.Certificate.SharedKeys.v17182,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove668)]⟩,
     ⟨(blockIndex 10), (blockIndex 91), ByShape.mark10, ByShape.mark91, ByShape.template75, [
       (EN.Certificate.SharedKeys.v16359,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove173),
       (EN.Certificate.SharedKeys.v17183,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove668)]⟩,
     ⟨(blockIndex 10), (blockIndex 92), ByShape.mark10, ByShape.mark92, ByShape.template76, [
       (EN.Certificate.SharedKeys.v16378,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove175),
       (EN.Certificate.SharedKeys.v17207,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove670)]⟩,
     ⟨(blockIndex 10), (blockIndex 93), ByShape.mark10, ByShape.mark93, ByShape.template76, [
       (EN.Certificate.SharedKeys.v16385,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove175),
       (EN.Certificate.SharedKeys.v17213,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove670)]⟩,
     ⟨(blockIndex 10), (blockIndex 94), ByShape.mark10, ByShape.mark94, ByShape.template76, [
       (EN.Certificate.SharedKeys.v16384,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove175),
       (EN.Certificate.SharedKeys.v17218,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove670)]⟩,
     ⟨(blockIndex 10), (blockIndex 95), ByShape.mark10, ByShape.mark95, ByShape.template76, [
       (EN.Certificate.SharedKeys.v16386,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove175),
       (EN.Certificate.SharedKeys.v17220,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove670)]⟩,
     ⟨(blockIndex 10), (blockIndex 96), ByShape.mark10, ByShape.mark96, ByShape.template76, [
       (EN.Certificate.SharedKeys.v16379,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove177),
       (EN.Certificate.SharedKeys.v17200,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove670)]⟩,
     ⟨(blockIndex 10), (blockIndex 97), ByShape.mark10, ByShape.mark97, ByShape.template76, [
       (EN.Certificate.SharedKeys.v16388,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove175),
       (EN.Certificate.SharedKeys.v17224,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove670)]⟩,
     ⟨(blockIndex 10), (blockIndex 98), ByShape.mark10, ByShape.mark98, ByShape.template76, [
       (EN.Certificate.SharedKeys.v16387,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove175),
       (EN.Certificate.SharedKeys.v17221,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove670)]⟩,
     ⟨(blockIndex 10), (blockIndex 99), ByShape.mark10, ByShape.mark99, ByShape.template76, [
       (EN.Certificate.SharedKeys.v16389,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove175),
       (EN.Certificate.SharedKeys.v17222,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove670)]⟩,
     ⟨(blockIndex 10), (blockIndex 115), ByShape.mark10, ByShape.mark115, ByShape.template79, [
       (EN.Certificate.SharedKeys.v16618,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove216),
       (EN.Certificate.SharedKeys.v17393,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove700)]⟩,
     ⟨(blockIndex 10), (blockIndex 117), ByShape.mark10, ByShape.mark117, ByShape.template79, [
       (EN.Certificate.SharedKeys.v16624,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove216),
       (EN.Certificate.SharedKeys.v17399,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove700)]⟩,
     ⟨(blockIndex 10), (blockIndex 118), ByShape.mark10, ByShape.mark118, ByShape.template79, [
       (EN.Certificate.SharedKeys.v16625,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove216),
       (EN.Certificate.SharedKeys.v17401,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove700)]⟩,
     ⟨(blockIndex 10), (blockIndex 119), ByShape.mark10, ByShape.mark119, ByShape.template79, [
       (EN.Certificate.SharedKeys.v16628,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove216),
       (EN.Certificate.SharedKeys.v17405,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove700)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives0992
end
end

section
section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives10016


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 209), (blockIndex 213), ByShape.mark209, ByShape.mark213, ByShape.template96,
      [(EN.Certificate.SharedKeys.v35065,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove543),
      (EN.Certificate.SharedKeys.v35366,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1059)]⟩,
     ⟨(blockIndex 209), (blockIndex 214), ByShape.mark209, ByShape.mark214, ByShape.template96,
       [(EN.Certificate.SharedKeys.v35073,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove543),
       (EN.Certificate.SharedKeys.v35375,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1059)]⟩,
     ⟨(blockIndex 209), (blockIndex 216), ByShape.mark209, ByShape.mark216, ByShape.template96,
       [(EN.Certificate.SharedKeys.v35086,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove543),
       (EN.Certificate.SharedKeys.v35393,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1059)]⟩,
     ⟨(blockIndex 209), (blockIndex 217), ByShape.mark209, ByShape.mark217, ByShape.template96,
       [(EN.Certificate.SharedKeys.v35077,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove543),
       (EN.Certificate.SharedKeys.v35384,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1059)]⟩,
     ⟨(blockIndex 209), (blockIndex 218), ByShape.mark209, ByShape.mark218, ByShape.template96,
       [(EN.Certificate.SharedKeys.v35082,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove543),
       (EN.Certificate.SharedKeys.v35389,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1059)]⟩,
     ⟨(blockIndex 209), (blockIndex 220), ByShape.mark209, ByShape.mark220, ByShape.template97,
       [(EN.Certificate.SharedKeys.v35110,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove547),
       (EN.Certificate.SharedKeys.v35420,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1063)]⟩,
     ⟨(blockIndex 209), (blockIndex 221), ByShape.mark209, ByShape.mark221, ByShape.template97,
       [(EN.Certificate.SharedKeys.v35116,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove547),
       (EN.Certificate.SharedKeys.v35427,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1063)]⟩,
     ⟨(blockIndex 209), (blockIndex 222), ByShape.mark209, ByShape.mark222, ByShape.template97,
       [(EN.Certificate.SharedKeys.v35124,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove547),
       (EN.Certificate.SharedKeys.v35436,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1063)]⟩,
     ⟨(blockIndex 209), (blockIndex 224), ByShape.mark209, ByShape.mark224, ByShape.template97,
       [(EN.Certificate.SharedKeys.v35095,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove547),
       (EN.Certificate.SharedKeys.v35403,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1063)]⟩,
     ⟨(blockIndex 209), (blockIndex 225), ByShape.mark209, ByShape.mark225, ByShape.template97,
       [(EN.Certificate.SharedKeys.v35137,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove547),
       (EN.Certificate.SharedKeys.v35454,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1063)]⟩,
     ⟨(blockIndex 209), (blockIndex 226), ByShape.mark209, ByShape.mark226, ByShape.template97,
       [(EN.Certificate.SharedKeys.v35128,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove547),
       (EN.Certificate.SharedKeys.v35445,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1063)]⟩,
     ⟨(blockIndex 209), (blockIndex 227), ByShape.mark209, ByShape.mark227, ByShape.template97,
       [(EN.Certificate.SharedKeys.v35133,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove547),
       (EN.Certificate.SharedKeys.v35450,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1063)]⟩,
     ⟨(blockIndex 209), (blockIndex 246), ByShape.mark209, ByShape.mark246, ByShape.template98,
       [(EN.Certificate.SharedKeys.v35512,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove571),
       (EN.Certificate.SharedKeys.v35595,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1084)]⟩,
     ⟨(blockIndex 209), (blockIndex 248), ByShape.mark209, ByShape.mark248, ByShape.template98,
       [(EN.Certificate.SharedKeys.v35520,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove571),
       (EN.Certificate.SharedKeys.v35602,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1084)]⟩,
     ⟨(blockIndex 209), (blockIndex 250), ByShape.mark209, ByShape.mark250, ByShape.template98,
       [(EN.Certificate.SharedKeys.v35534,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove571),
       (EN.Certificate.SharedKeys.v35606,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1084)]⟩,
     ⟨(blockIndex 209), (blockIndex 251), ByShape.mark209, ByShape.mark251, ByShape.template98,
       [(EN.Certificate.SharedKeys.v35525,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove571),
       (EN.Certificate.SharedKeys.v35595,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1086)]⟩,
     ⟨(blockIndex 209), (blockIndex 253), ByShape.mark209, ByShape.mark253, ByShape.template98,
       [(EN.Certificate.SharedKeys.v35530,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove571),
       (EN.Certificate.SharedKeys.v35602,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1086)]⟩,
     ⟨(blockIndex 209), (blockIndex 255), ByShape.mark209, ByShape.mark255, ByShape.template99,
       [(EN.Certificate.SharedKeys.v35557,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove577),
       (EN.Certificate.SharedKeys.v35628,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1091)]⟩,
     ⟨(blockIndex 209), (blockIndex 257), ByShape.mark209, ByShape.mark257, ByShape.template99,
       [(EN.Certificate.SharedKeys.v35565,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove577),
       (EN.Certificate.SharedKeys.v35635,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1091)]⟩,
     ⟨(blockIndex 209), (blockIndex 259), ByShape.mark209, ByShape.mark259, ByShape.template99,
       [(EN.Certificate.SharedKeys.v35542,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove577),
       (EN.Certificate.SharedKeys.v35612,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1091)]⟩,
     ⟨(blockIndex 209), (blockIndex 260), ByShape.mark209, ByShape.mark260, ByShape.template99,
       [(EN.Certificate.SharedKeys.v35579,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove577),
       (EN.Certificate.SharedKeys.v35639,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1091)]⟩,
     ⟨(blockIndex 209), (blockIndex 261), ByShape.mark209, ByShape.mark261, ByShape.template99,
       [(EN.Certificate.SharedKeys.v35570,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove577),
       (EN.Certificate.SharedKeys.v35628,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1093)]⟩,
     ⟨(blockIndex 209), (blockIndex 263), ByShape.mark209, ByShape.mark263, ByShape.template99,
       [(EN.Certificate.SharedKeys.v35575,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove577),
       (EN.Certificate.SharedKeys.v35635,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1093)]⟩,
     ⟨(blockIndex 210), (blockIndex 210), ByShape.mark210, ByShape.mark210, ByShape.template100,
       [(EN.Certificate.SharedKeys.v34712,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove537),
       (EN.Certificate.SharedKeys.v34859,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1055)]⟩,
     ⟨(blockIndex 210), (blockIndex 211), ByShape.mark210, ByShape.mark211, ByShape.template100,
       [(EN.Certificate.SharedKeys.v34713,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove537),
       (EN.Certificate.SharedKeys.v34860,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1055)]⟩,
     ⟨(blockIndex 210), (blockIndex 212), ByShape.mark210, ByShape.mark212, ByShape.template96,
       [(EN.Certificate.SharedKeys.v35058,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove543),
       (EN.Certificate.SharedKeys.v35358,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1059)]⟩,
     ⟨(blockIndex 210), (blockIndex 213), ByShape.mark210, ByShape.mark213, ByShape.template96,
       [(EN.Certificate.SharedKeys.v35064,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove543),
       (EN.Certificate.SharedKeys.v35365,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1059)]⟩,
     ⟨(blockIndex 210), (blockIndex 214), ByShape.mark210, ByShape.mark214, ByShape.template96,
       [(EN.Certificate.SharedKeys.v35071,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove543),
       (EN.Certificate.SharedKeys.v35373,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1059)]⟩,
     ⟨(blockIndex 210), (blockIndex 215), ByShape.mark210, ByShape.mark215, ByShape.template96,
       [(EN.Certificate.SharedKeys.v35072,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove544),
       (EN.Certificate.SharedKeys.v35374,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1060)]⟩,
     ⟨(blockIndex 210), (blockIndex 216), ByShape.mark210, ByShape.mark216, ByShape.template96,
       [(EN.Certificate.SharedKeys.v35085,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove543),
       (EN.Certificate.SharedKeys.v35392,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1059)]⟩,
     ⟨(blockIndex 210), (blockIndex 217), ByShape.mark210, ByShape.mark217, ByShape.template96,
       [(EN.Certificate.SharedKeys.v35076,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove543),
       (EN.Certificate.SharedKeys.v35383,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1059)]⟩,
     ⟨(blockIndex 210), (blockIndex 218), ByShape.mark210, ByShape.mark218, ByShape.template96,
       [(EN.Certificate.SharedKeys.v35080,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove543),
       (EN.Certificate.SharedKeys.v35387,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1059)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives10016
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives10048


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 210), (blockIndex 219), ByShape.mark210, ByShape.mark219, ByShape.template96,
      [(EN.Certificate.SharedKeys.v35081,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove544),
      (EN.Certificate.SharedKeys.v35388,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1060)]⟩,
     ⟨(blockIndex 210), (blockIndex 220), ByShape.mark210, ByShape.mark220, ByShape.template97,
       [(EN.Certificate.SharedKeys.v35109,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove547),
       (EN.Certificate.SharedKeys.v35419,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1063)]⟩,
     ⟨(blockIndex 210), (blockIndex 221), ByShape.mark210, ByShape.mark221, ByShape.template97,
       [(EN.Certificate.SharedKeys.v35115,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove547),
       (EN.Certificate.SharedKeys.v35426,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1063)]⟩,
     ⟨(blockIndex 210), (blockIndex 222), ByShape.mark210, ByShape.mark222, ByShape.template97,
       [(EN.Certificate.SharedKeys.v35122,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove547),
       (EN.Certificate.SharedKeys.v35434,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1063)]⟩,
     ⟨(blockIndex 210), (blockIndex 223), ByShape.mark210, ByShape.mark223, ByShape.template97,
       [(EN.Certificate.SharedKeys.v35123,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove548),
       (EN.Certificate.SharedKeys.v35435,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1064)]⟩,
     ⟨(blockIndex 210), (blockIndex 224), ByShape.mark210, ByShape.mark224, ByShape.template97,
       [(EN.Certificate.SharedKeys.v35094,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove547),
       (EN.Certificate.SharedKeys.v35402,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1063)]⟩,
     ⟨(blockIndex 210), (blockIndex 225), ByShape.mark210, ByShape.mark225, ByShape.template97,
       [(EN.Certificate.SharedKeys.v35136,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove547),
       (EN.Certificate.SharedKeys.v35453,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1063)]⟩,
     ⟨(blockIndex 210), (blockIndex 226), ByShape.mark210, ByShape.mark226, ByShape.template97,
       [(EN.Certificate.SharedKeys.v35127,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove547),
       (EN.Certificate.SharedKeys.v35444,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1063)]⟩,
     ⟨(blockIndex 210), (blockIndex 227), ByShape.mark210, ByShape.mark227, ByShape.template97,
       [(EN.Certificate.SharedKeys.v35131,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove547),
       (EN.Certificate.SharedKeys.v35448,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1063)]⟩,
     ⟨(blockIndex 210), (blockIndex 228), ByShape.mark210, ByShape.mark228, ByShape.template97,
       [(EN.Certificate.SharedKeys.v35132,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove548),
       (EN.Certificate.SharedKeys.v35449,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1064)]⟩,
     ⟨(blockIndex 210), (blockIndex 246), ByShape.mark210, ByShape.mark246, ByShape.template98,
       [(EN.Certificate.SharedKeys.v35511,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove571),
       (EN.Certificate.SharedKeys.v35594,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1084)]⟩,
     ⟨(blockIndex 210), (blockIndex 248), ByShape.mark210, ByShape.mark248, ByShape.template98,
       [(EN.Certificate.SharedKeys.v35518,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove571),
       (EN.Certificate.SharedKeys.v35600,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1084)]⟩,
     ⟨(blockIndex 210), (blockIndex 249), ByShape.mark210, ByShape.mark249, ByShape.template98,
       [(EN.Certificate.SharedKeys.v35519,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove572),
       (EN.Certificate.SharedKeys.v35601,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1085)]⟩,
     ⟨(blockIndex 210), (blockIndex 250), ByShape.mark210, ByShape.mark250, ByShape.template98,
       [(EN.Certificate.SharedKeys.v35533,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove571),
       (EN.Certificate.SharedKeys.v35605,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1084)]⟩,
     ⟨(blockIndex 210), (blockIndex 251), ByShape.mark210, ByShape.mark251, ByShape.template98,
       [(EN.Certificate.SharedKeys.v35524,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove571),
       (EN.Certificate.SharedKeys.v35594,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1086)]⟩,
     ⟨(blockIndex 210), (blockIndex 253), ByShape.mark210, ByShape.mark253, ByShape.template98,
       [(EN.Certificate.SharedKeys.v35528,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove571),
       (EN.Certificate.SharedKeys.v35600,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1086)]⟩,
     ⟨(blockIndex 210), (blockIndex 254), ByShape.mark210, ByShape.mark254, ByShape.template98,
       [(EN.Certificate.SharedKeys.v35529,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove572),
       (EN.Certificate.SharedKeys.v35601,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1087)]⟩,
     ⟨(blockIndex 210), (blockIndex 255), ByShape.mark210, ByShape.mark255, ByShape.template99,
       [(EN.Certificate.SharedKeys.v35556,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove577),
       (EN.Certificate.SharedKeys.v35627,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1091)]⟩,
     ⟨(blockIndex 210), (blockIndex 257), ByShape.mark210, ByShape.mark257, ByShape.template99,
       [(EN.Certificate.SharedKeys.v35563,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove577),
       (EN.Certificate.SharedKeys.v35633,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1091)]⟩,
     ⟨(blockIndex 210), (blockIndex 258), ByShape.mark210, ByShape.mark258, ByShape.template99,
       [(EN.Certificate.SharedKeys.v35564,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove578),
       (EN.Certificate.SharedKeys.v35634,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1092)]⟩,
     ⟨(blockIndex 210), (blockIndex 259), ByShape.mark210, ByShape.mark259, ByShape.template99,
       [(EN.Certificate.SharedKeys.v35541,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove577),
       (EN.Certificate.SharedKeys.v35611,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1091)]⟩,
     ⟨(blockIndex 210), (blockIndex 260), ByShape.mark210, ByShape.mark260, ByShape.template99,
       [(EN.Certificate.SharedKeys.v35578,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove577),
       (EN.Certificate.SharedKeys.v35638,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1091)]⟩,
     ⟨(blockIndex 210), (blockIndex 261), ByShape.mark210, ByShape.mark261, ByShape.template99,
       [(EN.Certificate.SharedKeys.v35569,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove577),
       (EN.Certificate.SharedKeys.v35627,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1093)]⟩,
     ⟨(blockIndex 210), (blockIndex 263), ByShape.mark210, ByShape.mark263, ByShape.template99,
       [(EN.Certificate.SharedKeys.v35573,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove577),
       (EN.Certificate.SharedKeys.v35633,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1093)]⟩,
     ⟨(blockIndex 210), (blockIndex 264), ByShape.mark210, ByShape.mark264, ByShape.template99,
       [(EN.Certificate.SharedKeys.v35574,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove578),
       (EN.Certificate.SharedKeys.v35634,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1094)]⟩,
     ⟨(blockIndex 212), (blockIndex 212), ByShape.mark212, ByShape.mark212, ByShape.template101,
       [(EN.Certificate.SharedKeys.v35757,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove551),
       (EN.Certificate.SharedKeys.v35998,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1065)]⟩,
     ⟨(blockIndex 212), (blockIndex 213), ByShape.mark212, ByShape.mark213, ByShape.template101,
       [(EN.Certificate.SharedKeys.v35758,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove549),
       (EN.Certificate.SharedKeys.v35999,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1065)]⟩,
     ⟨(blockIndex 212), (blockIndex 214), ByShape.mark212, ByShape.mark214, ByShape.template101,
       [(EN.Certificate.SharedKeys.v35759,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove549),
       (EN.Certificate.SharedKeys.v36000,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1065)]⟩,
     ⟨(blockIndex 212), (blockIndex 216), ByShape.mark212, ByShape.mark216, ByShape.template101,
       [(EN.Certificate.SharedKeys.v35758,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove551),
       (EN.Certificate.SharedKeys.v36004,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1065)]⟩,
     ⟨(blockIndex 212), (blockIndex 217), ByShape.mark212, ByShape.mark217, ByShape.template101,
       [(EN.Certificate.SharedKeys.v35759,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove552),
       (EN.Certificate.SharedKeys.v36002,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1066)]⟩,
     ⟨(blockIndex 212), (blockIndex 218), ByShape.mark212, ByShape.mark218, ByShape.template101,
       [(EN.Certificate.SharedKeys.v35760,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove552),
       (EN.Certificate.SharedKeys.v36003,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1066)]⟩,
     ⟨(blockIndex 212), (blockIndex 220), ByShape.mark212, ByShape.mark220, ByShape.template102,
       [(EN.Certificate.SharedKeys.v35783,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove553),
       (EN.Certificate.SharedKeys.v36043,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1067)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives10048
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives10080


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 212), (blockIndex 221), ByShape.mark212, ByShape.mark221, ByShape.template102,
      [(EN.Certificate.SharedKeys.v35784,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove553),
      (EN.Certificate.SharedKeys.v36044,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1067)]⟩,
     ⟨(blockIndex 212), (blockIndex 222), ByShape.mark212, ByShape.mark222, ByShape.template102,
       [(EN.Certificate.SharedKeys.v35785,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove553),
       (EN.Certificate.SharedKeys.v36045,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1067)]⟩,
     ⟨(blockIndex 212), (blockIndex 224), ByShape.mark212, ByShape.mark224, ByShape.template102,
       [(EN.Certificate.SharedKeys.v35775,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove553),
       (EN.Certificate.SharedKeys.v36034,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1067)]⟩,
     ⟨(blockIndex 212), (blockIndex 225), ByShape.mark212, ByShape.mark225, ByShape.template102,
       [(EN.Certificate.SharedKeys.v35790,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove553),
       (EN.Certificate.SharedKeys.v36051,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1067)]⟩,
     ⟨(blockIndex 212), (blockIndex 226), ByShape.mark212, ByShape.mark226, ByShape.template102,
       [(EN.Certificate.SharedKeys.v35786,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove553),
       (EN.Certificate.SharedKeys.v36047,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1067)]⟩,
     ⟨(blockIndex 212), (blockIndex 227), ByShape.mark212, ByShape.mark227, ByShape.template102,
       [(EN.Certificate.SharedKeys.v35787,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove553),
       (EN.Certificate.SharedKeys.v36048,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1067)]⟩,
     ⟨(blockIndex 212), (blockIndex 229), ByShape.mark212, ByShape.mark229, ByShape.template103,
       [(EN.Certificate.SharedKeys.v36140,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove561),
       (EN.Certificate.SharedKeys.v36251,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1075)]⟩,
     ⟨(blockIndex 212), (blockIndex 230), ByShape.mark212, ByShape.mark230, ByShape.template103,
       [(EN.Certificate.SharedKeys.v36141,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove562),
       (EN.Certificate.SharedKeys.v36252,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1076)]⟩,
     ⟨(blockIndex 212), (blockIndex 231), ByShape.mark212, ByShape.mark231, ByShape.template103,
       [(EN.Certificate.SharedKeys.v36142,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove561),
       (EN.Certificate.SharedKeys.v36253,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1075)]⟩,
     ⟨(blockIndex 212), (blockIndex 233), ByShape.mark212, ByShape.mark233, ByShape.template103,
       [(EN.Certificate.SharedKeys.v36147,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove561),
       (EN.Certificate.SharedKeys.v36259,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1075)]⟩,
     ⟨(blockIndex 212), (blockIndex 234), ByShape.mark212, ByShape.mark234, ByShape.template103,
       [(EN.Certificate.SharedKeys.v36143,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove561),
       (EN.Certificate.SharedKeys.v36255,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1075)]⟩,
     ⟨(blockIndex 212), (blockIndex 235), ByShape.mark212, ByShape.mark235, ByShape.template103,
       [(EN.Certificate.SharedKeys.v36144,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove561),
       (EN.Certificate.SharedKeys.v36256,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1075)]⟩,
     ⟨(blockIndex 212), (blockIndex 237), ByShape.mark212, ByShape.mark237, ByShape.template104,
       [(EN.Certificate.SharedKeys.v36174,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove563),
       (EN.Certificate.SharedKeys.v36292,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1077)]⟩,
     ⟨(blockIndex 212), (blockIndex 238), ByShape.mark212, ByShape.mark238, ByShape.template104,
       [(EN.Certificate.SharedKeys.v36175,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove563),
       (EN.Certificate.SharedKeys.v36293,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1077)]⟩,
     ⟨(blockIndex 212), (blockIndex 239), ByShape.mark212, ByShape.mark239, ByShape.template104,
       [(EN.Certificate.SharedKeys.v36176,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove563),
       (EN.Certificate.SharedKeys.v36294,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1077)]⟩,
     ⟨(blockIndex 212), (blockIndex 241), ByShape.mark212, ByShape.mark241, ByShape.template104,
       [(EN.Certificate.SharedKeys.v36166,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove563),
       (EN.Certificate.SharedKeys.v36283,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1077)]⟩,
     ⟨(blockIndex 212), (blockIndex 242), ByShape.mark212, ByShape.mark242, ByShape.template104,
       [(EN.Certificate.SharedKeys.v36181,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove563),
       (EN.Certificate.SharedKeys.v36300,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1077)]⟩,
     ⟨(blockIndex 212), (blockIndex 243), ByShape.mark212, ByShape.mark243, ByShape.template104,
       [(EN.Certificate.SharedKeys.v36177,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove563),
       (EN.Certificate.SharedKeys.v36296,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1077)]⟩,
     ⟨(blockIndex 212), (blockIndex 244), ByShape.mark212, ByShape.mark244, ByShape.template104,
       [(EN.Certificate.SharedKeys.v36178,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove563),
       (EN.Certificate.SharedKeys.v36297,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1077)]⟩,
     ⟨(blockIndex 212), (blockIndex 246), ByShape.mark212, ByShape.mark246, ByShape.template105,
       [(EN.Certificate.SharedKeys.v36385,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove579),
       (EN.Certificate.SharedKeys.v36491,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1095)]⟩,
     ⟨(blockIndex 212), (blockIndex 247), ByShape.mark212, ByShape.mark247, ByShape.template105,
       [(EN.Certificate.SharedKeys.v36386,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove579),
       (EN.Certificate.SharedKeys.v36492,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1095)]⟩,
     ⟨(blockIndex 212), (blockIndex 248), ByShape.mark212, ByShape.mark248, ByShape.template105,
       [(EN.Certificate.SharedKeys.v36387,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove579),
       (EN.Certificate.SharedKeys.v36493,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1095)]⟩,
     ⟨(blockIndex 212), (blockIndex 250), ByShape.mark212, ByShape.mark250, ByShape.template105,
       [(EN.Certificate.SharedKeys.v36393,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove579),
       (EN.Certificate.SharedKeys.v36496,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1095)]⟩,
     ⟨(blockIndex 212), (blockIndex 251), ByShape.mark212, ByShape.mark251, ByShape.template105,
       [(EN.Certificate.SharedKeys.v36388,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove579),
       (EN.Certificate.SharedKeys.v36467,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1095)]⟩,
     ⟨(blockIndex 212), (blockIndex 252), ByShape.mark212, ByShape.mark252, ByShape.template105,
       [(EN.Certificate.SharedKeys.v36389,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove579),
       (EN.Certificate.SharedKeys.v36475,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1095)]⟩,
     ⟨(blockIndex 212), (blockIndex 253), ByShape.mark212, ByShape.mark253, ByShape.template105,
       [(EN.Certificate.SharedKeys.v36390,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove579),
       (EN.Certificate.SharedKeys.v36483,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1095)]⟩,
     ⟨(blockIndex 212), (blockIndex 255), ByShape.mark212, ByShape.mark255, ByShape.template106,
       [(EN.Certificate.SharedKeys.v36423,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove585),
       (EN.Certificate.SharedKeys.v36563,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1101)]⟩,
     ⟨(blockIndex 212), (blockIndex 256), ByShape.mark212, ByShape.mark256, ByShape.template106,
       [(EN.Certificate.SharedKeys.v36424,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove585),
       (EN.Certificate.SharedKeys.v36564,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1101)]⟩,
     ⟨(blockIndex 212), (blockIndex 257), ByShape.mark212, ByShape.mark257, ByShape.template106,
       [(EN.Certificate.SharedKeys.v36425,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove585),
       (EN.Certificate.SharedKeys.v36565,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1101)]⟩,
     ⟨(blockIndex 212), (blockIndex 259), ByShape.mark212, ByShape.mark259, ByShape.template106,
       [(EN.Certificate.SharedKeys.v36417,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove585),
       (EN.Certificate.SharedKeys.v36520,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1101)]⟩,
     ⟨(blockIndex 212), (blockIndex 260), ByShape.mark212, ByShape.mark260, ByShape.template106,
       [(EN.Certificate.SharedKeys.v36431,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove585),
       (EN.Certificate.SharedKeys.v36568,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1101)]⟩,
     ⟨(blockIndex 212), (blockIndex 261), ByShape.mark212, ByShape.mark261, ByShape.template106,
       [(EN.Certificate.SharedKeys.v36426,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove585),
       (EN.Certificate.SharedKeys.v36539,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1101)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives10080
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives10112


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 212), (blockIndex 262), ByShape.mark212, ByShape.mark262, ByShape.template106,
      [(EN.Certificate.SharedKeys.v36427,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove585),
      (EN.Certificate.SharedKeys.v36547,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1101)]⟩,
     ⟨(blockIndex 212), (blockIndex 263), ByShape.mark212, ByShape.mark263, ByShape.template106,
       [(EN.Certificate.SharedKeys.v36428,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove585),
       (EN.Certificate.SharedKeys.v36555,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1101)]⟩,
     ⟨(blockIndex 213), (blockIndex 213), ByShape.mark213, ByShape.mark213, ByShape.template101,
       [(EN.Certificate.SharedKeys.v35761,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove549),
       (EN.Certificate.SharedKeys.v36005,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1065)]⟩,
     ⟨(blockIndex 213), (blockIndex 214), ByShape.mark213, ByShape.mark214, ByShape.template101,
       [(EN.Certificate.SharedKeys.v35762,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove549),
       (EN.Certificate.SharedKeys.v36006,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1065)]⟩,
     ⟨(blockIndex 213), (blockIndex 216), ByShape.mark213, ByShape.mark216, ByShape.template101,
       [(EN.Certificate.SharedKeys.v35765,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove551),
       (EN.Certificate.SharedKeys.v36010,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1065)]⟩,
     ⟨(blockIndex 213), (blockIndex 217), ByShape.mark213, ByShape.mark217, ByShape.template101,
       [(EN.Certificate.SharedKeys.v35763,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove550),
       (EN.Certificate.SharedKeys.v36008,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1066)]⟩,
     ⟨(blockIndex 213), (blockIndex 218), ByShape.mark213, ByShape.mark218, ByShape.template101,
       [(EN.Certificate.SharedKeys.v35764,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove550),
       (EN.Certificate.SharedKeys.v36009,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1066)]⟩,
     ⟨(blockIndex 213), (blockIndex 220), ByShape.mark213, ByShape.mark220, ByShape.template102,
       [(EN.Certificate.SharedKeys.v35784,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove553),
       (EN.Certificate.SharedKeys.v36044,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1067)]⟩,
     ⟨(blockIndex 213), (blockIndex 221), ByShape.mark213, ByShape.mark221, ByShape.template102,
       [(EN.Certificate.SharedKeys.v35791,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove553),
       (EN.Certificate.SharedKeys.v36052,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1067)]⟩,
     ⟨(blockIndex 213), (blockIndex 222), ByShape.mark213, ByShape.mark222, ByShape.template102,
       [(EN.Certificate.SharedKeys.v35792,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove553),
       (EN.Certificate.SharedKeys.v36053,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1067)]⟩,
     ⟨(blockIndex 213), (blockIndex 224), ByShape.mark213, ByShape.mark224, ByShape.template102,
       [(EN.Certificate.SharedKeys.v35776,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove553),
       (EN.Certificate.SharedKeys.v36035,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1067)]⟩,
     ⟨(blockIndex 213), (blockIndex 225), ByShape.mark213, ByShape.mark225, ByShape.template102,
       [(EN.Certificate.SharedKeys.v35797,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove553),
       (EN.Certificate.SharedKeys.v36059,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1067)]⟩,
     ⟨(blockIndex 213), (blockIndex 226), ByShape.mark213, ByShape.mark226, ByShape.template102,
       [(EN.Certificate.SharedKeys.v35793,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove553),
       (EN.Certificate.SharedKeys.v36055,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1067)]⟩,
     ⟨(blockIndex 213), (blockIndex 227), ByShape.mark213, ByShape.mark227, ByShape.template102,
       [(EN.Certificate.SharedKeys.v35794,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove553),
       (EN.Certificate.SharedKeys.v36056,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1067)]⟩,
     ⟨(blockIndex 213), (blockIndex 229), ByShape.mark213, ByShape.mark229, ByShape.template103,
       [(EN.Certificate.SharedKeys.v36141,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove562),
       (EN.Certificate.SharedKeys.v36252,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1076)]⟩,
     ⟨(blockIndex 213), (blockIndex 231), ByShape.mark213, ByShape.mark231, ByShape.template103,
       [(EN.Certificate.SharedKeys.v36142,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove562),
       (EN.Certificate.SharedKeys.v36253,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1076)]⟩,
     ⟨(blockIndex 213), (blockIndex 233), ByShape.mark213, ByShape.mark233, ByShape.template103,
       [(EN.Certificate.SharedKeys.v36147,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove562),
       (EN.Certificate.SharedKeys.v36259,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1076)]⟩,
     ⟨(blockIndex 213), (blockIndex 234), ByShape.mark213, ByShape.mark234, ByShape.template103,
       [(EN.Certificate.SharedKeys.v36145,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove562),
       (EN.Certificate.SharedKeys.v36257,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1076)]⟩,
     ⟨(blockIndex 213), (blockIndex 235), ByShape.mark213, ByShape.mark235, ByShape.template103,
       [(EN.Certificate.SharedKeys.v36146,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove562),
       (EN.Certificate.SharedKeys.v36258,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1076)]⟩,
     ⟨(blockIndex 213), (blockIndex 237), ByShape.mark213, ByShape.mark237, ByShape.template104,
       [(EN.Certificate.SharedKeys.v36175,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove563),
       (EN.Certificate.SharedKeys.v36293,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1077)]⟩,
     ⟨(blockIndex 213), (blockIndex 238), ByShape.mark213, ByShape.mark238, ByShape.template104,
       [(EN.Certificate.SharedKeys.v36182,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove563),
       (EN.Certificate.SharedKeys.v36301,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1077)]⟩,
     ⟨(blockIndex 213), (blockIndex 239), ByShape.mark213, ByShape.mark239, ByShape.template104,
       [(EN.Certificate.SharedKeys.v36183,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove563),
       (EN.Certificate.SharedKeys.v36302,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1077)]⟩,
     ⟨(blockIndex 213), (blockIndex 241), ByShape.mark213, ByShape.mark241, ByShape.template104,
       [(EN.Certificate.SharedKeys.v36167,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove563),
       (EN.Certificate.SharedKeys.v36284,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1077)]⟩,
     ⟨(blockIndex 213), (blockIndex 242), ByShape.mark213, ByShape.mark242, ByShape.template104,
       [(EN.Certificate.SharedKeys.v36188,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove563),
       (EN.Certificate.SharedKeys.v36308,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1077)]⟩,
     ⟨(blockIndex 213), (blockIndex 243), ByShape.mark213, ByShape.mark243, ByShape.template104,
       [(EN.Certificate.SharedKeys.v36184,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove563),
       (EN.Certificate.SharedKeys.v36304,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1077)]⟩,
     ⟨(blockIndex 213), (blockIndex 244), ByShape.mark213, ByShape.mark244, ByShape.template104,
       [(EN.Certificate.SharedKeys.v36185,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove563),
       (EN.Certificate.SharedKeys.v36305,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1077)]⟩,
     ⟨(blockIndex 213), (blockIndex 246), ByShape.mark213, ByShape.mark246, ByShape.template105,
       [(EN.Certificate.SharedKeys.v36386,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove579),
       (EN.Certificate.SharedKeys.v36492,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1095)]⟩,
     ⟨(blockIndex 213), (blockIndex 247), ByShape.mark213, ByShape.mark247, ByShape.template105,
       [(EN.Certificate.SharedKeys.v36394,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove579),
       (EN.Certificate.SharedKeys.v36497,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1095)]⟩,
     ⟨(blockIndex 213), (blockIndex 248), ByShape.mark213, ByShape.mark248, ByShape.template105,
       [(EN.Certificate.SharedKeys.v36395,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove579),
       (EN.Certificate.SharedKeys.v36498,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1095)]⟩,
     ⟨(blockIndex 213), (blockIndex 250), ByShape.mark213, ByShape.mark250, ByShape.template105,
       [(EN.Certificate.SharedKeys.v36400,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove579),
       (EN.Certificate.SharedKeys.v36501,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1095)]⟩,
     ⟨(blockIndex 213), (blockIndex 251), ByShape.mark213, ByShape.mark251, ByShape.template105,
       [(EN.Certificate.SharedKeys.v36389,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove581),
       (EN.Certificate.SharedKeys.v36468,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1095)]⟩,
     ⟨(blockIndex 213), (blockIndex 252), ByShape.mark213, ByShape.mark252, ByShape.template105,
       [(EN.Certificate.SharedKeys.v36396,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove579),
       (EN.Certificate.SharedKeys.v36476,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1095)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives10112
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives10144


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 213), (blockIndex 253), ByShape.mark213, ByShape.mark253, ByShape.template105,
      [(EN.Certificate.SharedKeys.v36397,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove579),
      (EN.Certificate.SharedKeys.v36484,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1095)]⟩,
     ⟨(blockIndex 213), (blockIndex 255), ByShape.mark213, ByShape.mark255, ByShape.template106,
       [(EN.Certificate.SharedKeys.v36424,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove585),
       (EN.Certificate.SharedKeys.v36564,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1101)]⟩,
     ⟨(blockIndex 213), (blockIndex 256), ByShape.mark213, ByShape.mark256, ByShape.template106,
       [(EN.Certificate.SharedKeys.v36432,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove585),
       (EN.Certificate.SharedKeys.v36569,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1101)]⟩,
     ⟨(blockIndex 213), (blockIndex 257), ByShape.mark213, ByShape.mark257, ByShape.template106,
       [(EN.Certificate.SharedKeys.v36433,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove585),
       (EN.Certificate.SharedKeys.v36570,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1101)]⟩,
     ⟨(blockIndex 213), (blockIndex 259), ByShape.mark213, ByShape.mark259, ByShape.template106,
       [(EN.Certificate.SharedKeys.v36418,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove585),
       (EN.Certificate.SharedKeys.v36521,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1101)]⟩,
     ⟨(blockIndex 213), (blockIndex 260), ByShape.mark213, ByShape.mark260, ByShape.template106,
       [(EN.Certificate.SharedKeys.v36438,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove585),
       (EN.Certificate.SharedKeys.v36573,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1101)]⟩,
     ⟨(blockIndex 213), (blockIndex 261), ByShape.mark213, ByShape.mark261, ByShape.template106,
       [(EN.Certificate.SharedKeys.v36427,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove587),
       (EN.Certificate.SharedKeys.v36540,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1101)]⟩,
     ⟨(blockIndex 213), (blockIndex 262), ByShape.mark213, ByShape.mark262, ByShape.template106,
       [(EN.Certificate.SharedKeys.v36434,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove585),
       (EN.Certificate.SharedKeys.v36548,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1101)]⟩,
     ⟨(blockIndex 213), (blockIndex 263), ByShape.mark213, ByShape.mark263, ByShape.template106,
       [(EN.Certificate.SharedKeys.v36435,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove585),
       (EN.Certificate.SharedKeys.v36556,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1101)]⟩,
     ⟨(blockIndex 214), (blockIndex 214), ByShape.mark214, ByShape.mark214, ByShape.template101,
       [(EN.Certificate.SharedKeys.v35766,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove549),
       (EN.Certificate.SharedKeys.v36011,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1065)]⟩,
     ⟨(blockIndex 214), (blockIndex 215), ByShape.mark214, ByShape.mark215, ByShape.template101,
       [(EN.Certificate.SharedKeys.v35767,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove549),
       (EN.Certificate.SharedKeys.v36012,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1065)]⟩,
     ⟨(blockIndex 214), (blockIndex 216), ByShape.mark214, ByShape.mark216, ByShape.template101,
       [(EN.Certificate.SharedKeys.v35763,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove551),
       (EN.Certificate.SharedKeys.v36017,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1065)]⟩,
     ⟨(blockIndex 214), (blockIndex 217), ByShape.mark214, ByShape.mark217, ByShape.template101,
       [(EN.Certificate.SharedKeys.v35768,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove552),
       (EN.Certificate.SharedKeys.v36014,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1066)]⟩,
     ⟨(blockIndex 214), (blockIndex 218), ByShape.mark214, ByShape.mark218, ByShape.template101,
       [(EN.Certificate.SharedKeys.v35769,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove550),
       (EN.Certificate.SharedKeys.v36015,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1066)]⟩,
     ⟨(blockIndex 214), (blockIndex 219), ByShape.mark214, ByShape.mark219, ByShape.template101,
       [(EN.Certificate.SharedKeys.v35770,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove550),
       (EN.Certificate.SharedKeys.v36016,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1066)]⟩,
     ⟨(blockIndex 214), (blockIndex 220), ByShape.mark214, ByShape.mark220, ByShape.template102,
       [(EN.Certificate.SharedKeys.v35785,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove553),
       (EN.Certificate.SharedKeys.v36045,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1067)]⟩,
     ⟨(blockIndex 214), (blockIndex 221), ByShape.mark214, ByShape.mark221, ByShape.template102,
       [(EN.Certificate.SharedKeys.v35792,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove553),
       (EN.Certificate.SharedKeys.v36053,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1067)]⟩,
     ⟨(blockIndex 214), (blockIndex 222), ByShape.mark214, ByShape.mark222, ByShape.template102,
       [(EN.Certificate.SharedKeys.v35798,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove553),
       (EN.Certificate.SharedKeys.v36060,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1067)]⟩,
     ⟨(blockIndex 214), (blockIndex 223), ByShape.mark214, ByShape.mark223, ByShape.template102,
       [(EN.Certificate.SharedKeys.v35799,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove553),
       (EN.Certificate.SharedKeys.v36061,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1067)]⟩,
     ⟨(blockIndex 214), (blockIndex 224), ByShape.mark214, ByShape.mark224, ByShape.template102,
       [(EN.Certificate.SharedKeys.v35777,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove553),
       (EN.Certificate.SharedKeys.v36036,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1067)]⟩,
     ⟨(blockIndex 214), (blockIndex 225), ByShape.mark214, ByShape.mark225, ByShape.template102,
       [(EN.Certificate.SharedKeys.v35806,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove553),
       (EN.Certificate.SharedKeys.v36069,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1067)]⟩,
     ⟨(blockIndex 214), (blockIndex 226), ByShape.mark214, ByShape.mark226, ByShape.template102,
       [(EN.Certificate.SharedKeys.v35800,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove553),
       (EN.Certificate.SharedKeys.v36063,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1067)]⟩,
     ⟨(blockIndex 214), (blockIndex 227), ByShape.mark214, ByShape.mark227, ByShape.template102,
       [(EN.Certificate.SharedKeys.v35801,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove553),
       (EN.Certificate.SharedKeys.v36064,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1067)]⟩,
     ⟨(blockIndex 214), (blockIndex 228), ByShape.mark214, ByShape.mark228, ByShape.template102,
       [(EN.Certificate.SharedKeys.v35802,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove553),
       (EN.Certificate.SharedKeys.v36065,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1067)]⟩,
     ⟨(blockIndex 214), (blockIndex 231), ByShape.mark214, ByShape.mark231, ByShape.template103,
       [(EN.Certificate.SharedKeys.v36148,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove562),
       (EN.Certificate.SharedKeys.v36260,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1076)]⟩,
     ⟨(blockIndex 214), (blockIndex 232), ByShape.mark214, ByShape.mark232, ByShape.template103,
       [(EN.Certificate.SharedKeys.v36149,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove562),
       (EN.Certificate.SharedKeys.v36261,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1076)]⟩,
     ⟨(blockIndex 214), (blockIndex 233), ByShape.mark214, ByShape.mark233, ByShape.template103,
       [(EN.Certificate.SharedKeys.v36153,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove562),
       (EN.Certificate.SharedKeys.v36266,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1076)]⟩,
     ⟨(blockIndex 214), (blockIndex 234), ByShape.mark214, ByShape.mark234, ByShape.template103,
       [(EN.Certificate.SharedKeys.v36150,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove561),
       (EN.Certificate.SharedKeys.v36263,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1075)]⟩,
     ⟨(blockIndex 214), (blockIndex 235), ByShape.mark214, ByShape.mark235, ByShape.template103,
       [(EN.Certificate.SharedKeys.v36151,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove561),
       (EN.Certificate.SharedKeys.v36264,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1075)]⟩,
     ⟨(blockIndex 214), (blockIndex 236), ByShape.mark214, ByShape.mark236, ByShape.template103,
       [(EN.Certificate.SharedKeys.v36152,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove561),
       (EN.Certificate.SharedKeys.v36265,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1075)]⟩,
     ⟨(blockIndex 214), (blockIndex 237), ByShape.mark214, ByShape.mark237, ByShape.template104,
       [(EN.Certificate.SharedKeys.v36176,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove563),
       (EN.Certificate.SharedKeys.v36294,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1077)]⟩,
     ⟨(blockIndex 214), (blockIndex 238), ByShape.mark214, ByShape.mark238, ByShape.template104,
       [(EN.Certificate.SharedKeys.v36183,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove563),
       (EN.Certificate.SharedKeys.v36302,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1077)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives10144
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives10176


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 214), (blockIndex 239), ByShape.mark214, ByShape.mark239, ByShape.template104,
      [(EN.Certificate.SharedKeys.v36189,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove563),
      (EN.Certificate.SharedKeys.v36309,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1077)]⟩,
     ⟨(blockIndex 214), (blockIndex 240), ByShape.mark214, ByShape.mark240, ByShape.template104,
       [(EN.Certificate.SharedKeys.v36190,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove563),
       (EN.Certificate.SharedKeys.v36310,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1077)]⟩,
     ⟨(blockIndex 214), (blockIndex 241), ByShape.mark214, ByShape.mark241, ByShape.template104,
       [(EN.Certificate.SharedKeys.v36168,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove563),
       (EN.Certificate.SharedKeys.v36285,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1077)]⟩,
     ⟨(blockIndex 214), (blockIndex 242), ByShape.mark214, ByShape.mark242, ByShape.template104,
       [(EN.Certificate.SharedKeys.v36197,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove563),
       (EN.Certificate.SharedKeys.v36318,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1077)]⟩,
     ⟨(blockIndex 214), (blockIndex 243), ByShape.mark214, ByShape.mark243, ByShape.template104,
       [(EN.Certificate.SharedKeys.v36191,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove563),
       (EN.Certificate.SharedKeys.v36312,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1077)]⟩,
     ⟨(blockIndex 214), (blockIndex 244), ByShape.mark214, ByShape.mark244, ByShape.template104,
       [(EN.Certificate.SharedKeys.v36192,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove563),
       (EN.Certificate.SharedKeys.v36313,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1077)]⟩,
     ⟨(blockIndex 214), (blockIndex 245), ByShape.mark214, ByShape.mark245, ByShape.template104,
       [(EN.Certificate.SharedKeys.v36193,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove563),
       (EN.Certificate.SharedKeys.v36314,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1077)]⟩,
     ⟨(blockIndex 214), (blockIndex 246), ByShape.mark214, ByShape.mark246, ByShape.template105,
       [(EN.Certificate.SharedKeys.v36387,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove579),
       (EN.Certificate.SharedKeys.v36493,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1095)]⟩,
     ⟨(blockIndex 214), (blockIndex 247), ByShape.mark214, ByShape.mark247, ByShape.template105,
       [(EN.Certificate.SharedKeys.v36395,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove579),
       (EN.Certificate.SharedKeys.v36498,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1095)]⟩,
     ⟨(blockIndex 214), (blockIndex 248), ByShape.mark214, ByShape.mark248, ByShape.template105,
       [(EN.Certificate.SharedKeys.v36401,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove579),
       (EN.Certificate.SharedKeys.v36502,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1095)]⟩,
     ⟨(blockIndex 214), (blockIndex 249), ByShape.mark214, ByShape.mark249, ByShape.template105,
       [(EN.Certificate.SharedKeys.v36402,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove579),
       (EN.Certificate.SharedKeys.v36503,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1095)]⟩,
     ⟨(blockIndex 214), (blockIndex 250), ByShape.mark214, ByShape.mark250, ByShape.template105,
       [(EN.Certificate.SharedKeys.v36408,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove579),
       (EN.Certificate.SharedKeys.v36507,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1095)]⟩,
     ⟨(blockIndex 214), (blockIndex 251), ByShape.mark214, ByShape.mark251, ByShape.template105,
       [(EN.Certificate.SharedKeys.v36390,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove581),
       (EN.Certificate.SharedKeys.v36469,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1095)]⟩,
     ⟨(blockIndex 214), (blockIndex 252), ByShape.mark214, ByShape.mark252, ByShape.template105,
       [(EN.Certificate.SharedKeys.v36397,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove581),
       (EN.Certificate.SharedKeys.v36477,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1095)]⟩,
     ⟨(blockIndex 214), (blockIndex 253), ByShape.mark214, ByShape.mark253, ByShape.template105,
       [(EN.Certificate.SharedKeys.v36403,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove579),
       (EN.Certificate.SharedKeys.v36485,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1095)]⟩,
     ⟨(blockIndex 214), (blockIndex 254), ByShape.mark214, ByShape.mark254, ByShape.template105,
       [(EN.Certificate.SharedKeys.v36404,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove579),
       (EN.Certificate.SharedKeys.v36486,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1096)]⟩,
     ⟨(blockIndex 214), (blockIndex 255), ByShape.mark214, ByShape.mark255, ByShape.template106,
       [(EN.Certificate.SharedKeys.v36425,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove585),
       (EN.Certificate.SharedKeys.v36565,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1101)]⟩,
     ⟨(blockIndex 214), (blockIndex 256), ByShape.mark214, ByShape.mark256, ByShape.template106,
       [(EN.Certificate.SharedKeys.v36433,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove585),
       (EN.Certificate.SharedKeys.v36570,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1101)]⟩,
     ⟨(blockIndex 214), (blockIndex 257), ByShape.mark214, ByShape.mark257, ByShape.template106,
       [(EN.Certificate.SharedKeys.v36439,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove585),
       (EN.Certificate.SharedKeys.v36574,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1101)]⟩,
     ⟨(blockIndex 214), (blockIndex 258), ByShape.mark214, ByShape.mark258, ByShape.template106,
       [(EN.Certificate.SharedKeys.v36440,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove585),
       (EN.Certificate.SharedKeys.v36575,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1101)]⟩,
     ⟨(blockIndex 214), (blockIndex 259), ByShape.mark214, ByShape.mark259, ByShape.template106,
       [(EN.Certificate.SharedKeys.v36419,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove585),
       (EN.Certificate.SharedKeys.v36522,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1101)]⟩,
     ⟨(blockIndex 214), (blockIndex 260), ByShape.mark214, ByShape.mark260, ByShape.template106,
       [(EN.Certificate.SharedKeys.v36446,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove585),
       (EN.Certificate.SharedKeys.v36579,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1101)]⟩,
     ⟨(blockIndex 214), (blockIndex 261), ByShape.mark214, ByShape.mark261, ByShape.template106,
       [(EN.Certificate.SharedKeys.v36428,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove587),
       (EN.Certificate.SharedKeys.v36541,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1101)]⟩,
     ⟨(blockIndex 214), (blockIndex 262), ByShape.mark214, ByShape.mark262, ByShape.template106,
       [(EN.Certificate.SharedKeys.v36435,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove587),
       (EN.Certificate.SharedKeys.v36549,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1101)]⟩,
     ⟨(blockIndex 214), (blockIndex 263), ByShape.mark214, ByShape.mark263, ByShape.template106,
       [(EN.Certificate.SharedKeys.v36441,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove585),
       (EN.Certificate.SharedKeys.v36557,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1101)]⟩,
     ⟨(blockIndex 214), (blockIndex 264), ByShape.mark214, ByShape.mark264, ByShape.template106,
       [(EN.Certificate.SharedKeys.v36442,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove585),
       (EN.Certificate.SharedKeys.v36558,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1102)]⟩,
     ⟨(blockIndex 216), (blockIndex 216), ByShape.mark216, ByShape.mark216, ByShape.template101,
       [(EN.Certificate.SharedKeys.v35761,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove551),
       (EN.Certificate.SharedKeys.v36032,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1065)]⟩,
     ⟨(blockIndex 216), (blockIndex 217), ByShape.mark216, ByShape.mark217, ByShape.template101,
       [(EN.Certificate.SharedKeys.v35762,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove552),
       (EN.Certificate.SharedKeys.v36026,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1066)]⟩,
     ⟨(blockIndex 216), (blockIndex 218), ByShape.mark216, ByShape.mark218, ByShape.template101,
       [(EN.Certificate.SharedKeys.v35764,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove552),
       (EN.Certificate.SharedKeys.v36031,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1066)]⟩,
     ⟨(blockIndex 216), (blockIndex 220), ByShape.mark216, ByShape.mark220, ByShape.template102,
       [(EN.Certificate.SharedKeys.v35790,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove553),
       (EN.Certificate.SharedKeys.v36051,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1067)]⟩,
     ⟨(blockIndex 216), (blockIndex 221), ByShape.mark216, ByShape.mark221, ByShape.template102,
       [(EN.Certificate.SharedKeys.v35797,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove553),
       (EN.Certificate.SharedKeys.v36059,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1067)]⟩,
     ⟨(blockIndex 216), (blockIndex 222), ByShape.mark216, ByShape.mark222, ByShape.template102,
       [(EN.Certificate.SharedKeys.v35806,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove553),
       (EN.Certificate.SharedKeys.v36069,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1067)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives10176
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives10208


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 216), (blockIndex 224), ByShape.mark216, ByShape.mark224, ByShape.template102,
      [(EN.Certificate.SharedKeys.v35782,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove553),
      (EN.Certificate.SharedKeys.v36042,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1067)]⟩,
     ⟨(blockIndex 216), (blockIndex 225), ByShape.mark216, ByShape.mark225, ByShape.template102,
       [(EN.Certificate.SharedKeys.v35824,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove553),
       (EN.Certificate.SharedKeys.v36093,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1067)]⟩,
     ⟨(blockIndex 216), (blockIndex 226), ByShape.mark216, ByShape.mark226, ByShape.template102,
       [(EN.Certificate.SharedKeys.v35811,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove553),
       (EN.Certificate.SharedKeys.v36080,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1067)]⟩,
     ⟨(blockIndex 216), (blockIndex 227), ByShape.mark216, ByShape.mark227, ByShape.template102,
       [(EN.Certificate.SharedKeys.v35817,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove553),
       (EN.Certificate.SharedKeys.v36086,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1067)]⟩,
     ⟨(blockIndex 216), (blockIndex 233), ByShape.mark216, ByShape.mark233, ByShape.template103,
       [(EN.Certificate.SharedKeys.v36164,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove562),
       (EN.Certificate.SharedKeys.v36281,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1076)]⟩,
     ⟨(blockIndex 216), (blockIndex 234), ByShape.mark216, ByShape.mark234, ByShape.template103,
       [(EN.Certificate.SharedKeys.v36158,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove561),
       (EN.Certificate.SharedKeys.v36275,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1075)]⟩,
     ⟨(blockIndex 216), (blockIndex 235), ByShape.mark216, ByShape.mark235, ByShape.template103,
       [(EN.Certificate.SharedKeys.v36163,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove561),
       (EN.Certificate.SharedKeys.v36280,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1075)]⟩,
     ⟨(blockIndex 216), (blockIndex 237), ByShape.mark216, ByShape.mark237, ByShape.template104,
       [(EN.Certificate.SharedKeys.v36181,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove563),
       (EN.Certificate.SharedKeys.v36300,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1077)]⟩,
     ⟨(blockIndex 216), (blockIndex 238), ByShape.mark216, ByShape.mark238, ByShape.template104,
       [(EN.Certificate.SharedKeys.v36188,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove563),
       (EN.Certificate.SharedKeys.v36308,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1077)]⟩,
     ⟨(blockIndex 216), (blockIndex 239), ByShape.mark216, ByShape.mark239, ByShape.template104,
       [(EN.Certificate.SharedKeys.v36197,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove563),
       (EN.Certificate.SharedKeys.v36318,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1077)]⟩,
     ⟨(blockIndex 216), (blockIndex 241), ByShape.mark216, ByShape.mark241, ByShape.template104,
       [(EN.Certificate.SharedKeys.v36173,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove563),
       (EN.Certificate.SharedKeys.v36291,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1077)]⟩,
     ⟨(blockIndex 216), (blockIndex 242), ByShape.mark216, ByShape.mark242, ByShape.template104,
       [(EN.Certificate.SharedKeys.v36215,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove563),
       (EN.Certificate.SharedKeys.v36342,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1077)]⟩,
     ⟨(blockIndex 216), (blockIndex 243), ByShape.mark216, ByShape.mark243, ByShape.template104,
       [(EN.Certificate.SharedKeys.v36202,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove563),
       (EN.Certificate.SharedKeys.v36329,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1077)]⟩,
     ⟨(blockIndex 216), (blockIndex 244), ByShape.mark216, ByShape.mark244, ByShape.template104,
       [(EN.Certificate.SharedKeys.v36208,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove563),
       (EN.Certificate.SharedKeys.v36335,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1077)]⟩,
     ⟨(blockIndex 216), (blockIndex 246), ByShape.mark216, ByShape.mark246, ByShape.template105,
       [(EN.Certificate.SharedKeys.v36393,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove579),
       (EN.Certificate.SharedKeys.v36496,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1095)]⟩,
     ⟨(blockIndex 216), (blockIndex 247), ByShape.mark216, ByShape.mark247, ByShape.template105,
       [(EN.Certificate.SharedKeys.v36400,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove579),
       (EN.Certificate.SharedKeys.v36501,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1095)]⟩,
     ⟨(blockIndex 216), (blockIndex 248), ByShape.mark216, ByShape.mark248, ByShape.template105,
       [(EN.Certificate.SharedKeys.v36408,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove579),
       (EN.Certificate.SharedKeys.v36507,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1095)]⟩,
     ⟨(blockIndex 216), (blockIndex 250), ByShape.mark216, ByShape.mark250, ByShape.template105,
       [(EN.Certificate.SharedKeys.v36415,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove579),
       (EN.Certificate.SharedKeys.v36514,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1095)]⟩,
     ⟨(blockIndex 216), (blockIndex 251), ByShape.mark216, ByShape.mark251, ByShape.template105,
       [(EN.Certificate.SharedKeys.v36393,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove581),
       (EN.Certificate.SharedKeys.v36472,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1095)]⟩,
     ⟨(blockIndex 216), (blockIndex 252), ByShape.mark216, ByShape.mark252, ByShape.template105,
       [(EN.Certificate.SharedKeys.v36400,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove581),
       (EN.Certificate.SharedKeys.v36480,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1095)]⟩,
     ⟨(blockIndex 216), (blockIndex 253), ByShape.mark216, ByShape.mark253, ByShape.template105,
       [(EN.Certificate.SharedKeys.v36408,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove581),
       (EN.Certificate.SharedKeys.v36490,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1095)]⟩,
     ⟨(blockIndex 216), (blockIndex 255), ByShape.mark216, ByShape.mark255, ByShape.template106,
       [(EN.Certificate.SharedKeys.v36431,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove585),
       (EN.Certificate.SharedKeys.v36568,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1101)]⟩,
     ⟨(blockIndex 216), (blockIndex 256), ByShape.mark216, ByShape.mark256, ByShape.template106,
       [(EN.Certificate.SharedKeys.v36438,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove585),
       (EN.Certificate.SharedKeys.v36573,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1101)]⟩,
     ⟨(blockIndex 216), (blockIndex 257), ByShape.mark216, ByShape.mark257, ByShape.template106,
       [(EN.Certificate.SharedKeys.v36446,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove585),
       (EN.Certificate.SharedKeys.v36579,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1101)]⟩,
     ⟨(blockIndex 216), (blockIndex 259), ByShape.mark216, ByShape.mark259, ByShape.template106,
       [(EN.Certificate.SharedKeys.v36422,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove585),
       (EN.Certificate.SharedKeys.v36525,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1101)]⟩,
     ⟨(blockIndex 216), (blockIndex 260), ByShape.mark216, ByShape.mark260, ByShape.template106,
       [(EN.Certificate.SharedKeys.v36453,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove585),
       (EN.Certificate.SharedKeys.v36586,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1101)]⟩,
     ⟨(blockIndex 216), (blockIndex 261), ByShape.mark216, ByShape.mark261, ByShape.template106,
       [(EN.Certificate.SharedKeys.v36431,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove587),
       (EN.Certificate.SharedKeys.v36544,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1101)]⟩,
     ⟨(blockIndex 216), (blockIndex 262), ByShape.mark216, ByShape.mark262, ByShape.template106,
       [(EN.Certificate.SharedKeys.v36438,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove587),
       (EN.Certificate.SharedKeys.v36552,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1101)]⟩,
     ⟨(blockIndex 216), (blockIndex 263), ByShape.mark216, ByShape.mark263, ByShape.template106,
       [(EN.Certificate.SharedKeys.v36446,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove587),
       (EN.Certificate.SharedKeys.v36562,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1101)]⟩,
     ⟨(blockIndex 217), (blockIndex 217), ByShape.mark217, ByShape.mark217, ByShape.template101,
       [(EN.Certificate.SharedKeys.v35767,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove551),
       (EN.Certificate.SharedKeys.v36024,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1065)]⟩,
     ⟨(blockIndex 217), (blockIndex 218), ByShape.mark217, ByShape.mark218, ByShape.template101,
       [(EN.Certificate.SharedKeys.v35770,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove551),
       (EN.Certificate.SharedKeys.v36025,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1065)]⟩,
     ⟨(blockIndex 217), (blockIndex 220), ByShape.mark217, ByShape.mark220, ByShape.template102,
       [(EN.Certificate.SharedKeys.v35788,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove553),
       (EN.Certificate.SharedKeys.v36049,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1067)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives10208
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives1024


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 10), (blockIndex 120), ByShape.mark10, ByShape.mark120, ByShape.template79, [
      (EN.Certificate.SharedKeys.v16626,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove216),
      (EN.Certificate.SharedKeys.v17402,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove700)]⟩,
     ⟨(blockIndex 10), (blockIndex 122), ByShape.mark10, ByShape.mark122, ByShape.template79, [
       (EN.Certificate.SharedKeys.v16627,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove216),
       (EN.Certificate.SharedKeys.v17403,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove700)]⟩,
     ⟨(blockIndex 10), (blockIndex 123), ByShape.mark10, ByShape.mark123, ByShape.template80, [
       (EN.Certificate.SharedKeys.v16650,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove218),
       (EN.Certificate.SharedKeys.v17427,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove702)]⟩,
     ⟨(blockIndex 10), (blockIndex 125), ByShape.mark10, ByShape.mark125, ByShape.template80, [
       (EN.Certificate.SharedKeys.v16656,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove218),
       (EN.Certificate.SharedKeys.v17433,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove702)]⟩,
     ⟨(blockIndex 10), (blockIndex 126), ByShape.mark10, ByShape.mark126, ByShape.template80, [
       (EN.Certificate.SharedKeys.v16657,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove218),
       (EN.Certificate.SharedKeys.v17435,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove702)]⟩,
     ⟨(blockIndex 10), (blockIndex 127), ByShape.mark10, ByShape.mark127, ByShape.template80, [
       (EN.Certificate.SharedKeys.v16643,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove218),
       (EN.Certificate.SharedKeys.v17420,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove702)]⟩,
     ⟨(blockIndex 10), (blockIndex 128), ByShape.mark10, ByShape.mark128, ByShape.template80, [
       (EN.Certificate.SharedKeys.v16660,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove218),
       (EN.Certificate.SharedKeys.v17439,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove702)]⟩,
     ⟨(blockIndex 10), (blockIndex 129), ByShape.mark10, ByShape.mark129, ByShape.template80, [
       (EN.Certificate.SharedKeys.v16658,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove218),
       (EN.Certificate.SharedKeys.v17436,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove702)]⟩,
     ⟨(blockIndex 10), (blockIndex 131), ByShape.mark10, ByShape.mark131, ByShape.template80, [
       (EN.Certificate.SharedKeys.v16659,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove218),
       (EN.Certificate.SharedKeys.v17437,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove702)]⟩,
     ⟨(blockIndex 10), (blockIndex 132), ByShape.mark10, ByShape.mark132, ByShape.template107, [
       (EN.Certificate.SharedKeys.v03844,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 10), (blockIndex 133), ByShape.mark10, ByShape.mark133, ByShape.template108, [
       (EN.Certificate.SharedKeys.v16193,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove287),
       (EN.Certificate.SharedKeys.v16818,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove779)]⟩,
     ⟨(blockIndex 10), (blockIndex 136), ByShape.mark10, ByShape.mark136, ByShape.template107, [
       (EN.Certificate.SharedKeys.v03855,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 10), (blockIndex 137), ByShape.mark10, ByShape.mark137, ByShape.template108, [
       (EN.Certificate.SharedKeys.v16196,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove287),
       (EN.Certificate.SharedKeys.v16827,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove779)]⟩,
     ⟨(blockIndex 10), (blockIndex 138), ByShape.mark10, ByShape.mark138, ByShape.template107, [
       (EN.Certificate.SharedKeys.v03861,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 10), (blockIndex 139), ByShape.mark10, ByShape.mark139, ByShape.template108, [
       (EN.Certificate.SharedKeys.v16188,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove287),
       (EN.Certificate.SharedKeys.v16823,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove779)]⟩,
     ⟨(blockIndex 10), (blockIndex 140), ByShape.mark10, ByShape.mark140, ByShape.template107, [
       (EN.Certificate.SharedKeys.v03865,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 10), (blockIndex 141), ByShape.mark10, ByShape.mark141, ByShape.template108, [
       (EN.Certificate.SharedKeys.v16199,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove287),
       (EN.Certificate.SharedKeys.v16829,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove779)]⟩,
     ⟨(blockIndex 10), (blockIndex 142), ByShape.mark10, ByShape.mark142, ByShape.template108, [
       (EN.Certificate.SharedKeys.v16198,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove287),
       (EN.Certificate.SharedKeys.v16828,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove779)]⟩,
     ⟨(blockIndex 10), (blockIndex 143), ByShape.mark10, ByShape.mark143, ByShape.template109, [
       (EN.Certificate.SharedKeys.v16206,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove288),
       (EN.Certificate.SharedKeys.v16843,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove780)]⟩,
     ⟨(blockIndex 10), (blockIndex 145), ByShape.mark10, ByShape.mark145, ByShape.template109, [
       (EN.Certificate.SharedKeys.v16209,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove289),
       (EN.Certificate.SharedKeys.v16852,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove780)]⟩,
     ⟨(blockIndex 10), (blockIndex 146), ByShape.mark10, ByShape.mark146, ByShape.template109, [
       (EN.Certificate.SharedKeys.v16206,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove289),
       (EN.Certificate.SharedKeys.v16848,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove780)]⟩,
     ⟨(blockIndex 10), (blockIndex 147), ByShape.mark10, ByShape.mark147, ByShape.template109, [
       (EN.Certificate.SharedKeys.v16206,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove290),
       (EN.Certificate.SharedKeys.v16837,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove780)]⟩,
     ⟨(blockIndex 10), (blockIndex 148), ByShape.mark10, ByShape.mark148, ByShape.template109, [
       (EN.Certificate.SharedKeys.v16211,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove288),
       (EN.Certificate.SharedKeys.v16854,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove780)]⟩,
     ⟨(blockIndex 10), (blockIndex 149), ByShape.mark10, ByShape.mark149, ByShape.template109, [
       (EN.Certificate.SharedKeys.v16211,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove289),
       (EN.Certificate.SharedKeys.v16853,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove780)]⟩,
     ⟨(blockIndex 10), (blockIndex 150), ByShape.mark10, ByShape.mark150, ByShape.template110, [
       (EN.Certificate.SharedKeys.v16350,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove297),
       (EN.Certificate.SharedKeys.v17169,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove787)]⟩,
     ⟨(blockIndex 10), (blockIndex 151), ByShape.mark10, ByShape.mark151, ByShape.template110, [
       (EN.Certificate.SharedKeys.v16361,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove297),
       (EN.Certificate.SharedKeys.v17175,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove787)]⟩,
     ⟨(blockIndex 10), (blockIndex 152), ByShape.mark10, ByShape.mark152, ByShape.template110, [
       (EN.Certificate.SharedKeys.v16365,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove297),
       (EN.Certificate.SharedKeys.v17186,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove787)]⟩,
     ⟨(blockIndex 10), (blockIndex 153), ByShape.mark10, ByShape.mark153, ByShape.template110, [
       (EN.Certificate.SharedKeys.v16356,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove297),
       (EN.Certificate.SharedKeys.v17181,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove787)]⟩,
     ⟨(blockIndex 10), (blockIndex 154), ByShape.mark10, ByShape.mark154, ByShape.template110, [
       (EN.Certificate.SharedKeys.v16368,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove297),
       (EN.Certificate.SharedKeys.v17189,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove787)]⟩,
     ⟨(blockIndex 10), (blockIndex 155), ByShape.mark10, ByShape.mark155, ByShape.template110, [
       (EN.Certificate.SharedKeys.v16367,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove297),
       (EN.Certificate.SharedKeys.v17187,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove787)]⟩,
     ⟨(blockIndex 10), (blockIndex 156), ByShape.mark10, ByShape.mark156, ByShape.template110, [
       (EN.Certificate.SharedKeys.v16369,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove297),
       (EN.Certificate.SharedKeys.v17188,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove787)]⟩,
     ⟨(blockIndex 10), (blockIndex 157), ByShape.mark10, ByShape.mark157, ByShape.template111, [
       (EN.Certificate.SharedKeys.v16380,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove298),
       (EN.Certificate.SharedKeys.v17208,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove788)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives1024
end
end

section
section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives10240


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 217), (blockIndex 221), ByShape.mark217, ByShape.mark221, ByShape.template102,
      [(EN.Certificate.SharedKeys.v35795,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove553),
      (EN.Certificate.SharedKeys.v36057,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1067)]⟩,
     ⟨(blockIndex 217), (blockIndex 222), ByShape.mark217, ByShape.mark222, ByShape.template102,
       [(EN.Certificate.SharedKeys.v35803,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove553),
       (EN.Certificate.SharedKeys.v36066,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1067)]⟩,
     ⟨(blockIndex 217), (blockIndex 224), ByShape.mark217, ByShape.mark224, ByShape.template102,
       [(EN.Certificate.SharedKeys.v35780,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove553),
       (EN.Certificate.SharedKeys.v36040,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1067)]⟩,
     ⟨(blockIndex 217), (blockIndex 225), ByShape.mark217, ByShape.mark225, ByShape.template102,
       [(EN.Certificate.SharedKeys.v35820,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove553),
       (EN.Certificate.SharedKeys.v36089,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1067)]⟩,
     ⟨(blockIndex 217), (blockIndex 226), ByShape.mark217, ByShape.mark226, ByShape.template102,
       [(EN.Certificate.SharedKeys.v35809,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove553),
       (EN.Certificate.SharedKeys.v36078,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1067)]⟩,
     ⟨(blockIndex 217), (blockIndex 227), ByShape.mark217, ByShape.mark227, ByShape.template102,
       [(EN.Certificate.SharedKeys.v35814,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove553),
       (EN.Certificate.SharedKeys.v36083,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1067)]⟩,
     ⟨(blockIndex 217), (blockIndex 234), ByShape.mark217, ByShape.mark234, ByShape.template103,
       [(EN.Certificate.SharedKeys.v36156,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove562),
       (EN.Certificate.SharedKeys.v36273,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1076)]⟩,
     ⟨(blockIndex 217), (blockIndex 235), ByShape.mark217, ByShape.mark235, ByShape.template103,
       [(EN.Certificate.SharedKeys.v36157,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove562),
       (EN.Certificate.SharedKeys.v36274,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1076)]⟩,
     ⟨(blockIndex 217), (blockIndex 237), ByShape.mark217, ByShape.mark237, ByShape.template104,
       [(EN.Certificate.SharedKeys.v36179,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove563),
       (EN.Certificate.SharedKeys.v36298,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1077)]⟩,
     ⟨(blockIndex 217), (blockIndex 238), ByShape.mark217, ByShape.mark238, ByShape.template104,
       [(EN.Certificate.SharedKeys.v36186,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove563),
       (EN.Certificate.SharedKeys.v36306,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1077)]⟩,
     ⟨(blockIndex 217), (blockIndex 239), ByShape.mark217, ByShape.mark239, ByShape.template104,
       [(EN.Certificate.SharedKeys.v36194,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove563),
       (EN.Certificate.SharedKeys.v36315,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1077)]⟩,
     ⟨(blockIndex 217), (blockIndex 241), ByShape.mark217, ByShape.mark241, ByShape.template104,
       [(EN.Certificate.SharedKeys.v36171,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove563),
       (EN.Certificate.SharedKeys.v36289,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1077)]⟩,
     ⟨(blockIndex 217), (blockIndex 242), ByShape.mark217, ByShape.mark242, ByShape.template104,
       [(EN.Certificate.SharedKeys.v36211,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove563),
       (EN.Certificate.SharedKeys.v36338,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1077)]⟩,
     ⟨(blockIndex 217), (blockIndex 243), ByShape.mark217, ByShape.mark243, ByShape.template104,
       [(EN.Certificate.SharedKeys.v36200,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove563),
       (EN.Certificate.SharedKeys.v36327,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1077)]⟩,
     ⟨(blockIndex 217), (blockIndex 244), ByShape.mark217, ByShape.mark244, ByShape.template104,
       [(EN.Certificate.SharedKeys.v36205,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove563),
       (EN.Certificate.SharedKeys.v36332,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1077)]⟩,
     ⟨(blockIndex 217), (blockIndex 246), ByShape.mark217, ByShape.mark246, ByShape.template105,
       [(EN.Certificate.SharedKeys.v36391,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove579),
       (EN.Certificate.SharedKeys.v36494,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1095)]⟩,
     ⟨(blockIndex 217), (blockIndex 247), ByShape.mark217, ByShape.mark247, ByShape.template105,
       [(EN.Certificate.SharedKeys.v36398,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove579),
       (EN.Certificate.SharedKeys.v36499,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1095)]⟩,
     ⟨(blockIndex 217), (blockIndex 248), ByShape.mark217, ByShape.mark248, ByShape.template105,
       [(EN.Certificate.SharedKeys.v36405,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove579),
       (EN.Certificate.SharedKeys.v36504,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1095)]⟩,
     ⟨(blockIndex 217), (blockIndex 250), ByShape.mark217, ByShape.mark250, ByShape.template105,
       [(EN.Certificate.SharedKeys.v36411,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove579),
       (EN.Certificate.SharedKeys.v36510,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1095)]⟩,
     ⟨(blockIndex 217), (blockIndex 251), ByShape.mark217, ByShape.mark251, ByShape.template105,
       [(EN.Certificate.SharedKeys.v36391,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove581),
       (EN.Certificate.SharedKeys.v36470,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1095)]⟩,
     ⟨(blockIndex 217), (blockIndex 252), ByShape.mark217, ByShape.mark252, ByShape.template105,
       [(EN.Certificate.SharedKeys.v36398,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove581),
       (EN.Certificate.SharedKeys.v36478,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1095)]⟩,
     ⟨(blockIndex 217), (blockIndex 253), ByShape.mark217, ByShape.mark253, ByShape.template105,
       [(EN.Certificate.SharedKeys.v36405,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove581),
       (EN.Certificate.SharedKeys.v36487,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1095)]⟩,
     ⟨(blockIndex 217), (blockIndex 255), ByShape.mark217, ByShape.mark255, ByShape.template106,
       [(EN.Certificate.SharedKeys.v36429,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove585),
       (EN.Certificate.SharedKeys.v36566,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1101)]⟩,
     ⟨(blockIndex 217), (blockIndex 256), ByShape.mark217, ByShape.mark256, ByShape.template106,
       [(EN.Certificate.SharedKeys.v36436,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove585),
       (EN.Certificate.SharedKeys.v36571,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1101)]⟩,
     ⟨(blockIndex 217), (blockIndex 257), ByShape.mark217, ByShape.mark257, ByShape.template106,
       [(EN.Certificate.SharedKeys.v36443,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove585),
       (EN.Certificate.SharedKeys.v36576,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1101)]⟩,
     ⟨(blockIndex 217), (blockIndex 259), ByShape.mark217, ByShape.mark259, ByShape.template106,
       [(EN.Certificate.SharedKeys.v36420,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove585),
       (EN.Certificate.SharedKeys.v36523,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1101)]⟩,
     ⟨(blockIndex 217), (blockIndex 260), ByShape.mark217, ByShape.mark260, ByShape.template106,
       [(EN.Certificate.SharedKeys.v36449,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove585),
       (EN.Certificate.SharedKeys.v36582,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1101)]⟩,
     ⟨(blockIndex 217), (blockIndex 261), ByShape.mark217, ByShape.mark261, ByShape.template106,
       [(EN.Certificate.SharedKeys.v36429,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove587),
       (EN.Certificate.SharedKeys.v36542,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1101)]⟩,
     ⟨(blockIndex 217), (blockIndex 262), ByShape.mark217, ByShape.mark262, ByShape.template106,
       [(EN.Certificate.SharedKeys.v36436,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove587),
       (EN.Certificate.SharedKeys.v36550,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1101)]⟩,
     ⟨(blockIndex 217), (blockIndex 263), ByShape.mark217, ByShape.mark263, ByShape.template106,
       [(EN.Certificate.SharedKeys.v36443,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove587),
       (EN.Certificate.SharedKeys.v36559,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1101)]⟩,
     ⟨(blockIndex 218), (blockIndex 218), ByShape.mark218, ByShape.mark218, ByShape.template101,
       [(EN.Certificate.SharedKeys.v35772,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove551),
       (EN.Certificate.SharedKeys.v36029,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1065)]⟩,
     ⟨(blockIndex 218), (blockIndex 219), ByShape.mark218, ByShape.mark219, ByShape.template101,
       [(EN.Certificate.SharedKeys.v35773,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove551),
       (EN.Certificate.SharedKeys.v36030,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1065)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives10240
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives10272


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 218), (blockIndex 220), ByShape.mark218, ByShape.mark220, ByShape.template102,
      [(EN.Certificate.SharedKeys.v35789,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove553),
      (EN.Certificate.SharedKeys.v36050,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1067)]⟩,
     ⟨(blockIndex 218), (blockIndex 221), ByShape.mark218, ByShape.mark221, ByShape.template102,
       [(EN.Certificate.SharedKeys.v35796,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove553),
       (EN.Certificate.SharedKeys.v36058,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1067)]⟩,
     ⟨(blockIndex 218), (blockIndex 222), ByShape.mark218, ByShape.mark222, ByShape.template102,
       [(EN.Certificate.SharedKeys.v35804,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove553),
       (EN.Certificate.SharedKeys.v36067,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1067)]⟩,
     ⟨(blockIndex 218), (blockIndex 223), ByShape.mark218, ByShape.mark223, ByShape.template102,
       [(EN.Certificate.SharedKeys.v35805,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove554),
       (EN.Certificate.SharedKeys.v36068,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1068)]⟩,
     ⟨(blockIndex 218), (blockIndex 224), ByShape.mark218, ByShape.mark224, ByShape.template102,
       [(EN.Certificate.SharedKeys.v35781,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove553),
       (EN.Certificate.SharedKeys.v36041,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1067)]⟩,
     ⟨(blockIndex 218), (blockIndex 225), ByShape.mark218, ByShape.mark225, ByShape.template102,
       [(EN.Certificate.SharedKeys.v35823,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove553),
       (EN.Certificate.SharedKeys.v36092,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1067)]⟩,
     ⟨(blockIndex 218), (blockIndex 226), ByShape.mark218, ByShape.mark226, ByShape.template102,
       [(EN.Certificate.SharedKeys.v35810,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove553),
       (EN.Certificate.SharedKeys.v36079,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1067)]⟩,
     ⟨(blockIndex 218), (blockIndex 227), ByShape.mark218, ByShape.mark227, ByShape.template102,
       [(EN.Certificate.SharedKeys.v35815,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove553),
       (EN.Certificate.SharedKeys.v36084,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1067)]⟩,
     ⟨(blockIndex 218), (blockIndex 228), ByShape.mark218, ByShape.mark228, ByShape.template102,
       [(EN.Certificate.SharedKeys.v35816,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove554),
       (EN.Certificate.SharedKeys.v36085,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1068)]⟩,
     ⟨(blockIndex 218), (blockIndex 235), ByShape.mark218, ByShape.mark235, ByShape.template103,
       [(EN.Certificate.SharedKeys.v36161,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove562),
       (EN.Certificate.SharedKeys.v36278,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1076)]⟩,
     ⟨(blockIndex 218), (blockIndex 236), ByShape.mark218, ByShape.mark236, ByShape.template103,
       [(EN.Certificate.SharedKeys.v36162,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove562),
       (EN.Certificate.SharedKeys.v36279,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1076)]⟩,
     ⟨(blockIndex 218), (blockIndex 237), ByShape.mark218, ByShape.mark237, ByShape.template104,
       [(EN.Certificate.SharedKeys.v36180,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove563),
       (EN.Certificate.SharedKeys.v36299,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1077)]⟩,
     ⟨(blockIndex 218), (blockIndex 238), ByShape.mark218, ByShape.mark238, ByShape.template104,
       [(EN.Certificate.SharedKeys.v36187,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove563),
       (EN.Certificate.SharedKeys.v36307,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1077)]⟩,
     ⟨(blockIndex 218), (blockIndex 239), ByShape.mark218, ByShape.mark239, ByShape.template104,
       [(EN.Certificate.SharedKeys.v36195,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove563),
       (EN.Certificate.SharedKeys.v36316,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1077)]⟩,
     ⟨(blockIndex 218), (blockIndex 240), ByShape.mark218, ByShape.mark240, ByShape.template104,
       [(EN.Certificate.SharedKeys.v36196,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove564),
       (EN.Certificate.SharedKeys.v36317,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1078)]⟩,
     ⟨(blockIndex 218), (blockIndex 241), ByShape.mark218, ByShape.mark241, ByShape.template104,
       [(EN.Certificate.SharedKeys.v36172,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove563),
       (EN.Certificate.SharedKeys.v36290,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1077)]⟩,
     ⟨(blockIndex 218), (blockIndex 242), ByShape.mark218, ByShape.mark242, ByShape.template104,
       [(EN.Certificate.SharedKeys.v36214,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove563),
       (EN.Certificate.SharedKeys.v36341,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1077)]⟩,
     ⟨(blockIndex 218), (blockIndex 243), ByShape.mark218, ByShape.mark243, ByShape.template104,
       [(EN.Certificate.SharedKeys.v36201,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove563),
       (EN.Certificate.SharedKeys.v36328,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1077)]⟩,
     ⟨(blockIndex 218), (blockIndex 244), ByShape.mark218, ByShape.mark244, ByShape.template104,
       [(EN.Certificate.SharedKeys.v36206,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove563),
       (EN.Certificate.SharedKeys.v36333,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1077)]⟩,
     ⟨(blockIndex 218), (blockIndex 245), ByShape.mark218, ByShape.mark245, ByShape.template104,
       [(EN.Certificate.SharedKeys.v36207,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove564),
       (EN.Certificate.SharedKeys.v36334,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1078)]⟩,
     ⟨(blockIndex 218), (blockIndex 246), ByShape.mark218, ByShape.mark246, ByShape.template105,
       [(EN.Certificate.SharedKeys.v36392,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove579),
       (EN.Certificate.SharedKeys.v36495,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1095)]⟩,
     ⟨(blockIndex 218), (blockIndex 247), ByShape.mark218, ByShape.mark247, ByShape.template105,
       [(EN.Certificate.SharedKeys.v36399,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove579),
       (EN.Certificate.SharedKeys.v36500,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1095)]⟩,
     ⟨(blockIndex 218), (blockIndex 248), ByShape.mark218, ByShape.mark248, ByShape.template105,
       [(EN.Certificate.SharedKeys.v36406,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove579),
       (EN.Certificate.SharedKeys.v36505,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1095)]⟩,
     ⟨(blockIndex 218), (blockIndex 249), ByShape.mark218, ByShape.mark249, ByShape.template105,
       [(EN.Certificate.SharedKeys.v36407,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove580),
       (EN.Certificate.SharedKeys.v36506,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1096)]⟩,
     ⟨(blockIndex 218), (blockIndex 250), ByShape.mark218, ByShape.mark250, ByShape.template105,
       [(EN.Certificate.SharedKeys.v36414,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove579),
       (EN.Certificate.SharedKeys.v36513,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1095)]⟩,
     ⟨(blockIndex 218), (blockIndex 251), ByShape.mark218, ByShape.mark251, ByShape.template105,
       [(EN.Certificate.SharedKeys.v36392,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove581),
       (EN.Certificate.SharedKeys.v36471,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1095)]⟩,
     ⟨(blockIndex 218), (blockIndex 252), ByShape.mark218, ByShape.mark252, ByShape.template105,
       [(EN.Certificate.SharedKeys.v36399,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove581),
       (EN.Certificate.SharedKeys.v36479,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1095)]⟩,
     ⟨(blockIndex 218), (blockIndex 253), ByShape.mark218, ByShape.mark253, ByShape.template105,
       [(EN.Certificate.SharedKeys.v36406,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove581),
       (EN.Certificate.SharedKeys.v36488,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1095)]⟩,
     ⟨(blockIndex 218), (blockIndex 254), ByShape.mark218, ByShape.mark254, ByShape.template105,
       [(EN.Certificate.SharedKeys.v36407,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove582),
       (EN.Certificate.SharedKeys.v36489,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1096)]⟩,
     ⟨(blockIndex 218), (blockIndex 255), ByShape.mark218, ByShape.mark255, ByShape.template106,
       [(EN.Certificate.SharedKeys.v36430,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove585),
       (EN.Certificate.SharedKeys.v36567,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1101)]⟩,
     ⟨(blockIndex 218), (blockIndex 256), ByShape.mark218, ByShape.mark256, ByShape.template106,
       [(EN.Certificate.SharedKeys.v36437,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove585),
       (EN.Certificate.SharedKeys.v36572,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1101)]⟩,
     ⟨(blockIndex 218), (blockIndex 257), ByShape.mark218, ByShape.mark257, ByShape.template106,
       [(EN.Certificate.SharedKeys.v36444,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove585),
       (EN.Certificate.SharedKeys.v36577,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1101)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives10272
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives10304


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 218), (blockIndex 258), ByShape.mark218, ByShape.mark258, ByShape.template106,
      [(EN.Certificate.SharedKeys.v36445,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove586),
      (EN.Certificate.SharedKeys.v36578,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1102)]⟩,
     ⟨(blockIndex 218), (blockIndex 259), ByShape.mark218, ByShape.mark259, ByShape.template106,
       [(EN.Certificate.SharedKeys.v36421,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove585),
       (EN.Certificate.SharedKeys.v36524,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1101)]⟩,
     ⟨(blockIndex 218), (blockIndex 260), ByShape.mark218, ByShape.mark260, ByShape.template106,
       [(EN.Certificate.SharedKeys.v36452,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove585),
       (EN.Certificate.SharedKeys.v36585,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1101)]⟩,
     ⟨(blockIndex 218), (blockIndex 261), ByShape.mark218, ByShape.mark261, ByShape.template106,
       [(EN.Certificate.SharedKeys.v36430,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove587),
       (EN.Certificate.SharedKeys.v36543,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1101)]⟩,
     ⟨(blockIndex 218), (blockIndex 262), ByShape.mark218, ByShape.mark262, ByShape.template106,
       [(EN.Certificate.SharedKeys.v36437,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove587),
       (EN.Certificate.SharedKeys.v36551,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1101)]⟩,
     ⟨(blockIndex 218), (blockIndex 263), ByShape.mark218, ByShape.mark263, ByShape.template106,
       [(EN.Certificate.SharedKeys.v36444,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove587),
       (EN.Certificate.SharedKeys.v36560,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1101)]⟩,
     ⟨(blockIndex 218), (blockIndex 264), ByShape.mark218, ByShape.mark264, ByShape.template106,
       [(EN.Certificate.SharedKeys.v36445,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove588),
       (EN.Certificate.SharedKeys.v36561,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1102)]⟩,
     ⟨(blockIndex 220), (blockIndex 220), ByShape.mark220, ByShape.mark220, ByShape.template112,
       [(EN.Certificate.SharedKeys.v35835,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove555),
       (EN.Certificate.SharedKeys.v36105,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1069)]⟩,
     ⟨(blockIndex 220), (blockIndex 221), ByShape.mark220, ByShape.mark221, ByShape.template112,
       [(EN.Certificate.SharedKeys.v35836,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove555),
       (EN.Certificate.SharedKeys.v36106,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1069)]⟩,
     ⟨(blockIndex 220), (blockIndex 222), ByShape.mark220, ByShape.mark222, ByShape.template112,
       [(EN.Certificate.SharedKeys.v35837,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove555),
       (EN.Certificate.SharedKeys.v36107,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1069)]⟩,
     ⟨(blockIndex 220), (blockIndex 224), ByShape.mark220, ByShape.mark224, ByShape.template112,
       [(EN.Certificate.SharedKeys.v35827,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove556),
       (EN.Certificate.SharedKeys.v36096,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1070)]⟩,
     ⟨(blockIndex 220), (blockIndex 225), ByShape.mark220, ByShape.mark225, ByShape.template112,
       [(EN.Certificate.SharedKeys.v35840,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove555),
       (EN.Certificate.SharedKeys.v36111,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1069)]⟩,
     ⟨(blockIndex 220), (blockIndex 226), ByShape.mark220, ByShape.mark226, ByShape.template112,
       [(EN.Certificate.SharedKeys.v35838,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove556),
       (EN.Certificate.SharedKeys.v36109,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1070)]⟩,
     ⟨(blockIndex 220), (blockIndex 227), ByShape.mark220, ByShape.mark227, ByShape.template112,
       [(EN.Certificate.SharedKeys.v35839,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove556),
       (EN.Certificate.SharedKeys.v36110,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1070)]⟩,
     ⟨(blockIndex 220), (blockIndex 237), ByShape.mark220, ByShape.mark237, ByShape.template113,
       [(EN.Certificate.SharedKeys.v36226,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove565),
       (EN.Certificate.SharedKeys.v36354,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1079)]⟩,
     ⟨(blockIndex 220), (blockIndex 238), ByShape.mark220, ByShape.mark238, ByShape.template113,
       [(EN.Certificate.SharedKeys.v36227,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove566),
       (EN.Certificate.SharedKeys.v36355,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1080)]⟩,
     ⟨(blockIndex 220), (blockIndex 239), ByShape.mark220, ByShape.mark239, ByShape.template113,
       [(EN.Certificate.SharedKeys.v36228,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove565),
       (EN.Certificate.SharedKeys.v36356,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1079)]⟩,
     ⟨(blockIndex 220), (blockIndex 241), ByShape.mark220, ByShape.mark241, ByShape.template113,
       [(EN.Certificate.SharedKeys.v36218,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove565),
       (EN.Certificate.SharedKeys.v36345,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1079)]⟩,
     ⟨(blockIndex 220), (blockIndex 242), ByShape.mark220, ByShape.mark242, ByShape.template113,
       [(EN.Certificate.SharedKeys.v36233,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove565),
       (EN.Certificate.SharedKeys.v36362,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1079)]⟩,
     ⟨(blockIndex 220), (blockIndex 243), ByShape.mark220, ByShape.mark243, ByShape.template113,
       [(EN.Certificate.SharedKeys.v36229,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove565),
       (EN.Certificate.SharedKeys.v36358,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1079)]⟩,
     ⟨(blockIndex 220), (blockIndex 244), ByShape.mark220, ByShape.mark244, ByShape.template113,
       [(EN.Certificate.SharedKeys.v36230,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove565),
       (EN.Certificate.SharedKeys.v36359,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1079)]⟩,
     ⟨(blockIndex 220), (blockIndex 246), ByShape.mark220, ByShape.mark246, ByShape.template114,
       [(EN.Certificate.SharedKeys.v36464,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove583),
       (EN.Certificate.SharedKeys.v36598,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1097)]⟩,
     ⟨(blockIndex 220), (blockIndex 247), ByShape.mark220, ByShape.mark247, ByShape.template114,
       [(EN.Certificate.SharedKeys.v36465,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove583),
       (EN.Certificate.SharedKeys.v36599,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1097)]⟩,
     ⟨(blockIndex 220), (blockIndex 248), ByShape.mark220, ByShape.mark248, ByShape.template114,
       [(EN.Certificate.SharedKeys.v36466,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove583),
       (EN.Certificate.SharedKeys.v36600,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1097)]⟩,
     ⟨(blockIndex 220), (blockIndex 250), ByShape.mark220, ByShape.mark250, ByShape.template114,
       [(EN.Certificate.SharedKeys.v36472,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove583),
       (EN.Certificate.SharedKeys.v36606,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1097)]⟩,
     ⟨(blockIndex 220), (blockIndex 251), ByShape.mark220, ByShape.mark251, ByShape.template114,
       [(EN.Certificate.SharedKeys.v36467,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove583),
       (EN.Certificate.SharedKeys.v36601,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1097)]⟩,
     ⟨(blockIndex 220), (blockIndex 252), ByShape.mark220, ByShape.mark252, ByShape.template114,
       [(EN.Certificate.SharedKeys.v36468,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove583),
       (EN.Certificate.SharedKeys.v36602,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1097)]⟩,
     ⟨(blockIndex 220), (blockIndex 253), ByShape.mark220, ByShape.mark253, ByShape.template114,
       [(EN.Certificate.SharedKeys.v36469,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove583),
       (EN.Certificate.SharedKeys.v36603,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1097)]⟩,
     ⟨(blockIndex 220), (blockIndex 255), ByShape.mark220, ByShape.mark255, ByShape.template115,
       [(EN.Certificate.SharedKeys.v36536,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove589),
       (EN.Certificate.SharedKeys.v36648,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1103)]⟩,
     ⟨(blockIndex 220), (blockIndex 256), ByShape.mark220, ByShape.mark256, ByShape.template115,
       [(EN.Certificate.SharedKeys.v36537,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove589),
       (EN.Certificate.SharedKeys.v36649,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1103)]⟩,
     ⟨(blockIndex 220), (blockIndex 257), ByShape.mark220, ByShape.mark257, ByShape.template115,
       [(EN.Certificate.SharedKeys.v36538,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove589),
       (EN.Certificate.SharedKeys.v36650,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1103)]⟩,
     ⟨(blockIndex 220), (blockIndex 259), ByShape.mark220, ByShape.mark259, ByShape.template115,
       [(EN.Certificate.SharedKeys.v36517,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove589),
       (EN.Certificate.SharedKeys.v36631,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1103)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives10304
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives10336


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 220), (blockIndex 260), ByShape.mark220, ByShape.mark260, ByShape.template115,
      [(EN.Certificate.SharedKeys.v36544,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove589),
      (EN.Certificate.SharedKeys.v36656,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1103)]⟩,
     ⟨(blockIndex 220), (blockIndex 261), ByShape.mark220, ByShape.mark261, ByShape.template115,
       [(EN.Certificate.SharedKeys.v36539,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove589),
       (EN.Certificate.SharedKeys.v36651,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1103)]⟩,
     ⟨(blockIndex 220), (blockIndex 262), ByShape.mark220, ByShape.mark262, ByShape.template115,
       [(EN.Certificate.SharedKeys.v36540,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove589),
       (EN.Certificate.SharedKeys.v36652,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1103)]⟩,
     ⟨(blockIndex 220), (blockIndex 263), ByShape.mark220, ByShape.mark263, ByShape.template115,
       [(EN.Certificate.SharedKeys.v36541,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove589),
       (EN.Certificate.SharedKeys.v36653,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1103)]⟩,
     ⟨(blockIndex 221), (blockIndex 221), ByShape.mark221, ByShape.mark221, ByShape.template112,
       [(EN.Certificate.SharedKeys.v35841,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove555),
       (EN.Certificate.SharedKeys.v36112,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1069)]⟩,
     ⟨(blockIndex 221), (blockIndex 222), ByShape.mark221, ByShape.mark222, ByShape.template112,
       [(EN.Certificate.SharedKeys.v35842,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove555),
       (EN.Certificate.SharedKeys.v36113,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1069)]⟩,
     ⟨(blockIndex 221), (blockIndex 224), ByShape.mark221, ByShape.mark224, ByShape.template112,
       [(EN.Certificate.SharedKeys.v35828,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove556),
       (EN.Certificate.SharedKeys.v36097,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1070)]⟩,
     ⟨(blockIndex 221), (blockIndex 225), ByShape.mark221, ByShape.mark225, ByShape.template112,
       [(EN.Certificate.SharedKeys.v35845,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove555),
       (EN.Certificate.SharedKeys.v36117,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1069)]⟩,
     ⟨(blockIndex 221), (blockIndex 226), ByShape.mark221, ByShape.mark226, ByShape.template112,
       [(EN.Certificate.SharedKeys.v35843,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove556),
       (EN.Certificate.SharedKeys.v36115,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1070)]⟩,
     ⟨(blockIndex 221), (blockIndex 227), ByShape.mark221, ByShape.mark227, ByShape.template112,
       [(EN.Certificate.SharedKeys.v35844,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove556),
       (EN.Certificate.SharedKeys.v36116,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1070)]⟩,
     ⟨(blockIndex 221), (blockIndex 237), ByShape.mark221, ByShape.mark237, ByShape.template113,
       [(EN.Certificate.SharedKeys.v36227,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove566),
       (EN.Certificate.SharedKeys.v36355,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1080)]⟩,
     ⟨(blockIndex 221), (blockIndex 239), ByShape.mark221, ByShape.mark239, ByShape.template113,
       [(EN.Certificate.SharedKeys.v36228,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove566),
       (EN.Certificate.SharedKeys.v36356,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1080)]⟩,
     ⟨(blockIndex 221), (blockIndex 241), ByShape.mark221, ByShape.mark241, ByShape.template113,
       [(EN.Certificate.SharedKeys.v36219,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove565),
       (EN.Certificate.SharedKeys.v36346,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1079)]⟩,
     ⟨(blockIndex 221), (blockIndex 242), ByShape.mark221, ByShape.mark242, ByShape.template113,
       [(EN.Certificate.SharedKeys.v36233,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove566),
       (EN.Certificate.SharedKeys.v36362,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1080)]⟩,
     ⟨(blockIndex 221), (blockIndex 243), ByShape.mark221, ByShape.mark243, ByShape.template113,
       [(EN.Certificate.SharedKeys.v36231,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove566),
       (EN.Certificate.SharedKeys.v36360,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1080)]⟩,
     ⟨(blockIndex 221), (blockIndex 244), ByShape.mark221, ByShape.mark244, ByShape.template113,
       [(EN.Certificate.SharedKeys.v36232,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove566),
       (EN.Certificate.SharedKeys.v36361,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1080)]⟩,
     ⟨(blockIndex 221), (blockIndex 246), ByShape.mark221, ByShape.mark246, ByShape.template114,
       [(EN.Certificate.SharedKeys.v36465,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove583),
       (EN.Certificate.SharedKeys.v36599,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1097)]⟩,
     ⟨(blockIndex 221), (blockIndex 247), ByShape.mark221, ByShape.mark247, ByShape.template114,
       [(EN.Certificate.SharedKeys.v36473,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove583),
       (EN.Certificate.SharedKeys.v36607,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1097)]⟩,
     ⟨(blockIndex 221), (blockIndex 248), ByShape.mark221, ByShape.mark248, ByShape.template114,
       [(EN.Certificate.SharedKeys.v36474,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove583),
       (EN.Certificate.SharedKeys.v36608,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1097)]⟩,
     ⟨(blockIndex 221), (blockIndex 250), ByShape.mark221, ByShape.mark250, ByShape.template114,
       [(EN.Certificate.SharedKeys.v36480,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove583),
       (EN.Certificate.SharedKeys.v36613,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1097)]⟩,
     ⟨(blockIndex 221), (blockIndex 251), ByShape.mark221, ByShape.mark251, ByShape.template114,
       [(EN.Certificate.SharedKeys.v36475,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove583),
       (EN.Certificate.SharedKeys.v36602,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1099)]⟩,
     ⟨(blockIndex 221), (blockIndex 252), ByShape.mark221, ByShape.mark252, ByShape.template114,
       [(EN.Certificate.SharedKeys.v36476,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove583),
       (EN.Certificate.SharedKeys.v36609,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1097)]⟩,
     ⟨(blockIndex 221), (blockIndex 253), ByShape.mark221, ByShape.mark253, ByShape.template114,
       [(EN.Certificate.SharedKeys.v36477,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove583),
       (EN.Certificate.SharedKeys.v36610,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1097)]⟩,
     ⟨(blockIndex 221), (blockIndex 255), ByShape.mark221, ByShape.mark255, ByShape.template115,
       [(EN.Certificate.SharedKeys.v36537,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove589),
       (EN.Certificate.SharedKeys.v36649,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1103)]⟩,
     ⟨(blockIndex 221), (blockIndex 256), ByShape.mark221, ByShape.mark256, ByShape.template115,
       [(EN.Certificate.SharedKeys.v36545,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove589),
       (EN.Certificate.SharedKeys.v36657,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1103)]⟩,
     ⟨(blockIndex 221), (blockIndex 257), ByShape.mark221, ByShape.mark257, ByShape.template115,
       [(EN.Certificate.SharedKeys.v36546,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove589),
       (EN.Certificate.SharedKeys.v36658,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1103)]⟩,
     ⟨(blockIndex 221), (blockIndex 259), ByShape.mark221, ByShape.mark259, ByShape.template115,
       [(EN.Certificate.SharedKeys.v36518,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove589),
       (EN.Certificate.SharedKeys.v36632,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1103)]⟩,
     ⟨(blockIndex 221), (blockIndex 260), ByShape.mark221, ByShape.mark260, ByShape.template115,
       [(EN.Certificate.SharedKeys.v36552,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove589),
       (EN.Certificate.SharedKeys.v36663,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1103)]⟩,
     ⟨(blockIndex 221), (blockIndex 261), ByShape.mark221, ByShape.mark261, ByShape.template115,
       [(EN.Certificate.SharedKeys.v36547,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove589),
       (EN.Certificate.SharedKeys.v36652,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1105)]⟩,
     ⟨(blockIndex 221), (blockIndex 262), ByShape.mark221, ByShape.mark262, ByShape.template115,
       [(EN.Certificate.SharedKeys.v36548,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove589),
       (EN.Certificate.SharedKeys.v36659,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1103)]⟩,
     ⟨(blockIndex 221), (blockIndex 263), ByShape.mark221, ByShape.mark263, ByShape.template115,
       [(EN.Certificate.SharedKeys.v36549,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove589),
       (EN.Certificate.SharedKeys.v36660,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1103)]⟩,
     ⟨(blockIndex 222), (blockIndex 222), ByShape.mark222, ByShape.mark222, ByShape.template112,
       [(EN.Certificate.SharedKeys.v35846,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove555),
       (EN.Certificate.SharedKeys.v36118,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1069)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives10336
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives10368


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 222), (blockIndex 223), ByShape.mark222, ByShape.mark223, ByShape.template112,
      [(EN.Certificate.SharedKeys.v35847,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove555),
      (EN.Certificate.SharedKeys.v36119,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1069)]⟩,
     ⟨(blockIndex 222), (blockIndex 224), ByShape.mark222, ByShape.mark224, ByShape.template112,
       [(EN.Certificate.SharedKeys.v35829,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove556),
       (EN.Certificate.SharedKeys.v36098,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1070)]⟩,
     ⟨(blockIndex 222), (blockIndex 225), ByShape.mark222, ByShape.mark225, ByShape.template112,
       [(EN.Certificate.SharedKeys.v35851,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove555),
       (EN.Certificate.SharedKeys.v36124,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1069)]⟩,
     ⟨(blockIndex 222), (blockIndex 226), ByShape.mark222, ByShape.mark226, ByShape.template112,
       [(EN.Certificate.SharedKeys.v35848,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove556),
       (EN.Certificate.SharedKeys.v36121,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1070)]⟩,
     ⟨(blockIndex 222), (blockIndex 227), ByShape.mark222, ByShape.mark227, ByShape.template112,
       [(EN.Certificate.SharedKeys.v35849,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove556),
       (EN.Certificate.SharedKeys.v36122,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1070)]⟩,
     ⟨(blockIndex 222), (blockIndex 228), ByShape.mark222, ByShape.mark228, ByShape.template112,
       [(EN.Certificate.SharedKeys.v35850,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove556),
       (EN.Certificate.SharedKeys.v36123,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1070)]⟩,
     ⟨(blockIndex 222), (blockIndex 239), ByShape.mark222, ByShape.mark239, ByShape.template113,
       [(EN.Certificate.SharedKeys.v36234,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove566),
       (EN.Certificate.SharedKeys.v36363,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1080)]⟩,
     ⟨(blockIndex 222), (blockIndex 240), ByShape.mark222, ByShape.mark240, ByShape.template113,
       [(EN.Certificate.SharedKeys.v36235,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove566),
       (EN.Certificate.SharedKeys.v36364,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1080)]⟩,
     ⟨(blockIndex 222), (blockIndex 241), ByShape.mark222, ByShape.mark241, ByShape.template113,
       [(EN.Certificate.SharedKeys.v36220,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove565),
       (EN.Certificate.SharedKeys.v36347,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1079)]⟩,
     ⟨(blockIndex 222), (blockIndex 242), ByShape.mark222, ByShape.mark242, ByShape.template113,
       [(EN.Certificate.SharedKeys.v36239,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove566),
       (EN.Certificate.SharedKeys.v36369,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1080)]⟩,
     ⟨(blockIndex 222), (blockIndex 243), ByShape.mark222, ByShape.mark243, ByShape.template113,
       [(EN.Certificate.SharedKeys.v36236,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove565),
       (EN.Certificate.SharedKeys.v36366,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1079)]⟩,
     ⟨(blockIndex 222), (blockIndex 244), ByShape.mark222, ByShape.mark244, ByShape.template113,
       [(EN.Certificate.SharedKeys.v36237,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove565),
       (EN.Certificate.SharedKeys.v36367,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1079)]⟩,
     ⟨(blockIndex 222), (blockIndex 245), ByShape.mark222, ByShape.mark245, ByShape.template113,
       [(EN.Certificate.SharedKeys.v36238,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove565),
       (EN.Certificate.SharedKeys.v36368,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1079)]⟩,
     ⟨(blockIndex 222), (blockIndex 246), ByShape.mark222, ByShape.mark246, ByShape.template114,
       [(EN.Certificate.SharedKeys.v36466,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove583),
       (EN.Certificate.SharedKeys.v36600,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1097)]⟩,
     ⟨(blockIndex 222), (blockIndex 247), ByShape.mark222, ByShape.mark247, ByShape.template114,
       [(EN.Certificate.SharedKeys.v36474,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove583),
       (EN.Certificate.SharedKeys.v36608,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1097)]⟩,
     ⟨(blockIndex 222), (blockIndex 248), ByShape.mark222, ByShape.mark248, ByShape.template114,
       [(EN.Certificate.SharedKeys.v36481,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove583),
       (EN.Certificate.SharedKeys.v36614,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1097)]⟩,
     ⟨(blockIndex 222), (blockIndex 249), ByShape.mark222, ByShape.mark249, ByShape.template114,
       [(EN.Certificate.SharedKeys.v36482,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove583),
       (EN.Certificate.SharedKeys.v36615,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1097)]⟩,
     ⟨(blockIndex 222), (blockIndex 250), ByShape.mark222, ByShape.mark250, ByShape.template114,
       [(EN.Certificate.SharedKeys.v36490,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove583),
       (EN.Certificate.SharedKeys.v36621,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1097)]⟩,
     ⟨(blockIndex 222), (blockIndex 251), ByShape.mark222, ByShape.mark251, ByShape.template114,
       [(EN.Certificate.SharedKeys.v36483,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove583),
       (EN.Certificate.SharedKeys.v36603,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1099)]⟩,
     ⟨(blockIndex 222), (blockIndex 252), ByShape.mark222, ByShape.mark252, ByShape.template114,
       [(EN.Certificate.SharedKeys.v36484,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove583),
       (EN.Certificate.SharedKeys.v36610,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1099)]⟩,
     ⟨(blockIndex 222), (blockIndex 253), ByShape.mark222, ByShape.mark253, ByShape.template114,
       [(EN.Certificate.SharedKeys.v36485,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove583),
       (EN.Certificate.SharedKeys.v36616,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1097)]⟩,
     ⟨(blockIndex 222), (blockIndex 254), ByShape.mark222, ByShape.mark254, ByShape.template114,
       [(EN.Certificate.SharedKeys.v36486,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove583),
       (EN.Certificate.SharedKeys.v36617,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1097)]⟩,
     ⟨(blockIndex 222), (blockIndex 255), ByShape.mark222, ByShape.mark255, ByShape.template115,
       [(EN.Certificate.SharedKeys.v36538,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove589),
       (EN.Certificate.SharedKeys.v36650,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1103)]⟩,
     ⟨(blockIndex 222), (blockIndex 256), ByShape.mark222, ByShape.mark256, ByShape.template115,
       [(EN.Certificate.SharedKeys.v36546,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove589),
       (EN.Certificate.SharedKeys.v36658,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1103)]⟩,
     ⟨(blockIndex 222), (blockIndex 257), ByShape.mark222, ByShape.mark257, ByShape.template115,
       [(EN.Certificate.SharedKeys.v36553,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove589),
       (EN.Certificate.SharedKeys.v36664,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1103)]⟩,
     ⟨(blockIndex 222), (blockIndex 258), ByShape.mark222, ByShape.mark258, ByShape.template115,
       [(EN.Certificate.SharedKeys.v36554,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove589),
       (EN.Certificate.SharedKeys.v36665,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1103)]⟩,
     ⟨(blockIndex 222), (blockIndex 259), ByShape.mark222, ByShape.mark259, ByShape.template115,
       [(EN.Certificate.SharedKeys.v36519,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove589),
       (EN.Certificate.SharedKeys.v36633,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1103)]⟩,
     ⟨(blockIndex 222), (blockIndex 260), ByShape.mark222, ByShape.mark260, ByShape.template115,
       [(EN.Certificate.SharedKeys.v36562,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove589),
       (EN.Certificate.SharedKeys.v36671,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1103)]⟩,
     ⟨(blockIndex 222), (blockIndex 261), ByShape.mark222, ByShape.mark261, ByShape.template115,
       [(EN.Certificate.SharedKeys.v36555,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove589),
       (EN.Certificate.SharedKeys.v36653,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1105)]⟩,
     ⟨(blockIndex 222), (blockIndex 262), ByShape.mark222, ByShape.mark262, ByShape.template115,
       [(EN.Certificate.SharedKeys.v36556,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove589),
       (EN.Certificate.SharedKeys.v36660,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1105)]⟩,
     ⟨(blockIndex 222), (blockIndex 263), ByShape.mark222, ByShape.mark263, ByShape.template115,
       [(EN.Certificate.SharedKeys.v36557,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove589),
       (EN.Certificate.SharedKeys.v36666,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1103)]⟩,
     ⟨(blockIndex 222), (blockIndex 264), ByShape.mark222, ByShape.mark264, ByShape.template115,
       [(EN.Certificate.SharedKeys.v36558,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove589),
       (EN.Certificate.SharedKeys.v36667,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1103)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives10368
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives10400


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 224), (blockIndex 224), ByShape.mark224, ByShape.mark224, ByShape.template112,
      [(EN.Certificate.SharedKeys.v35826,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove555),
      (EN.Certificate.SharedKeys.v36095,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1069)]⟩,
     ⟨(blockIndex 224), (blockIndex 225), ByShape.mark224, ByShape.mark225, ByShape.template112,
       [(EN.Certificate.SharedKeys.v35834,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove555),
       (EN.Certificate.SharedKeys.v36104,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1069)]⟩,
     ⟨(blockIndex 224), (blockIndex 226), ByShape.mark224, ByShape.mark226, ByShape.template112,
       [(EN.Certificate.SharedKeys.v35832,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove555),
       (EN.Certificate.SharedKeys.v36102,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1069)]⟩,
     ⟨(blockIndex 224), (blockIndex 227), ByShape.mark224, ByShape.mark227, ByShape.template112,
       [(EN.Certificate.SharedKeys.v35833,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove555),
       (EN.Certificate.SharedKeys.v36103,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1069)]⟩,
     ⟨(blockIndex 224), (blockIndex 241), ByShape.mark224, ByShape.mark241, ByShape.template113,
       [(EN.Certificate.SharedKeys.v36217,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove566),
       (EN.Certificate.SharedKeys.v36344,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1080)]⟩,
     ⟨(blockIndex 224), (blockIndex 242), ByShape.mark224, ByShape.mark242, ByShape.template113,
       [(EN.Certificate.SharedKeys.v36225,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove566),
       (EN.Certificate.SharedKeys.v36353,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1080)]⟩,
     ⟨(blockIndex 224), (blockIndex 243), ByShape.mark224, ByShape.mark243, ByShape.template113,
       [(EN.Certificate.SharedKeys.v36223,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove566),
       (EN.Certificate.SharedKeys.v36351,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1080)]⟩,
     ⟨(blockIndex 224), (blockIndex 244), ByShape.mark224, ByShape.mark244, ByShape.template113,
       [(EN.Certificate.SharedKeys.v36224,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove566),
       (EN.Certificate.SharedKeys.v36352,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1080)]⟩,
     ⟨(blockIndex 224), (blockIndex 246), ByShape.mark224, ByShape.mark246, ByShape.template114,
       [(EN.Certificate.SharedKeys.v36455,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove583),
       (EN.Certificate.SharedKeys.v36588,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1097)]⟩,
     ⟨(blockIndex 224), (blockIndex 247), ByShape.mark224, ByShape.mark247, ByShape.template114,
       [(EN.Certificate.SharedKeys.v36456,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove583),
       (EN.Certificate.SharedKeys.v36589,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1097)]⟩,
     ⟨(blockIndex 224), (blockIndex 248), ByShape.mark224, ByShape.mark248, ByShape.template114,
       [(EN.Certificate.SharedKeys.v36457,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove583),
       (EN.Certificate.SharedKeys.v36590,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1097)]⟩,
     ⟨(blockIndex 224), (blockIndex 250), ByShape.mark224, ByShape.mark250, ByShape.template114,
       [(EN.Certificate.SharedKeys.v36463,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove583),
       (EN.Certificate.SharedKeys.v36597,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1097)]⟩,
     ⟨(blockIndex 224), (blockIndex 251), ByShape.mark224, ByShape.mark251, ByShape.template114,
       [(EN.Certificate.SharedKeys.v36458,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove583),
       (EN.Certificate.SharedKeys.v36592,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1097)]⟩,
     ⟨(blockIndex 224), (blockIndex 252), ByShape.mark224, ByShape.mark252, ByShape.template114,
       [(EN.Certificate.SharedKeys.v36459,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove583),
       (EN.Certificate.SharedKeys.v36593,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1097)]⟩,
     ⟨(blockIndex 224), (blockIndex 253), ByShape.mark224, ByShape.mark253, ByShape.template114,
       [(EN.Certificate.SharedKeys.v36460,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove583),
       (EN.Certificate.SharedKeys.v36594,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1097)]⟩,
     ⟨(blockIndex 224), (blockIndex 255), ByShape.mark224, ByShape.mark255, ByShape.template115,
       [(EN.Certificate.SharedKeys.v36527,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove589),
       (EN.Certificate.SharedKeys.v36638,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1103)]⟩,
     ⟨(blockIndex 224), (blockIndex 256), ByShape.mark224, ByShape.mark256, ByShape.template115,
       [(EN.Certificate.SharedKeys.v36528,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove589),
       (EN.Certificate.SharedKeys.v36639,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1103)]⟩,
     ⟨(blockIndex 224), (blockIndex 257), ByShape.mark224, ByShape.mark257, ByShape.template115,
       [(EN.Certificate.SharedKeys.v36529,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove589),
       (EN.Certificate.SharedKeys.v36640,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1103)]⟩,
     ⟨(blockIndex 224), (blockIndex 259), ByShape.mark224, ByShape.mark259, ByShape.template115,
       [(EN.Certificate.SharedKeys.v36516,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove589),
       (EN.Certificate.SharedKeys.v36630,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1103)]⟩,
     ⟨(blockIndex 224), (blockIndex 260), ByShape.mark224, ByShape.mark260, ByShape.template115,
       [(EN.Certificate.SharedKeys.v36535,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove589),
       (EN.Certificate.SharedKeys.v36647,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1103)]⟩,
     ⟨(blockIndex 224), (blockIndex 261), ByShape.mark224, ByShape.mark261, ByShape.template115,
       [(EN.Certificate.SharedKeys.v36530,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove589),
       (EN.Certificate.SharedKeys.v36642,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1103)]⟩,
     ⟨(blockIndex 224), (blockIndex 262), ByShape.mark224, ByShape.mark262, ByShape.template115,
       [(EN.Certificate.SharedKeys.v36531,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove589),
       (EN.Certificate.SharedKeys.v36643,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1103)]⟩,
     ⟨(blockIndex 224), (blockIndex 263), ByShape.mark224, ByShape.mark263, ByShape.template115,
       [(EN.Certificate.SharedKeys.v36532,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove589),
       (EN.Certificate.SharedKeys.v36644,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1103)]⟩,
     ⟨(blockIndex 225), (blockIndex 225), ByShape.mark225, ByShape.mark225, ByShape.template112,
       [(EN.Certificate.SharedKeys.v35862,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove555),
       (EN.Certificate.SharedKeys.v36139,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1069)]⟩,
     ⟨(blockIndex 225), (blockIndex 226), ByShape.mark225, ByShape.mark226, ByShape.template112,
       [(EN.Certificate.SharedKeys.v35856,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove556),
       (EN.Certificate.SharedKeys.v36133,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1070)]⟩,
     ⟨(blockIndex 225), (blockIndex 227), ByShape.mark225, ByShape.mark227, ByShape.template112,
       [(EN.Certificate.SharedKeys.v35861,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove556),
       (EN.Certificate.SharedKeys.v36138,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1070)]⟩,
     ⟨(blockIndex 225), (blockIndex 242), ByShape.mark225, ByShape.mark242, ByShape.template113,
       [(EN.Certificate.SharedKeys.v36250,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove566),
       (EN.Certificate.SharedKeys.v36384,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1080)]⟩,
     ⟨(blockIndex 225), (blockIndex 243), ByShape.mark225, ByShape.mark243, ByShape.template113,
       [(EN.Certificate.SharedKeys.v36244,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove565),
       (EN.Certificate.SharedKeys.v36378,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1079)]⟩,
     ⟨(blockIndex 225), (blockIndex 244), ByShape.mark225, ByShape.mark244, ByShape.template113,
       [(EN.Certificate.SharedKeys.v36249,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove565),
       (EN.Certificate.SharedKeys.v36383,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1079)]⟩,
     ⟨(blockIndex 225), (blockIndex 246), ByShape.mark225, ByShape.mark246, ByShape.template114,
       [(EN.Certificate.SharedKeys.v36472,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove583),
       (EN.Certificate.SharedKeys.v36606,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1097)]⟩,
     ⟨(blockIndex 225), (blockIndex 247), ByShape.mark225, ByShape.mark247, ByShape.template114,
       [(EN.Certificate.SharedKeys.v36480,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove583),
       (EN.Certificate.SharedKeys.v36613,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1097)]⟩,
     ⟨(blockIndex 225), (blockIndex 248), ByShape.mark225, ByShape.mark248, ByShape.template114,
       [(EN.Certificate.SharedKeys.v36490,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove583),
       (EN.Certificate.SharedKeys.v36621,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1097)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives10400
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives10432


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 225), (blockIndex 250), ByShape.mark225, ByShape.mark250, ByShape.template114,
      [(EN.Certificate.SharedKeys.v36514,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove583),
      (EN.Certificate.SharedKeys.v36628,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1097)]⟩,
     ⟨(blockIndex 225), (blockIndex 251), ByShape.mark225, ByShape.mark251, ByShape.template114,
       [(EN.Certificate.SharedKeys.v36496,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove583),
       (EN.Certificate.SharedKeys.v36606,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1099)]⟩,
     ⟨(blockIndex 225), (blockIndex 252), ByShape.mark225, ByShape.mark252, ByShape.template114,
       [(EN.Certificate.SharedKeys.v36501,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove583),
       (EN.Certificate.SharedKeys.v36613,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1099)]⟩,
     ⟨(blockIndex 225), (blockIndex 253), ByShape.mark225, ByShape.mark253, ByShape.template114,
       [(EN.Certificate.SharedKeys.v36507,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove583),
       (EN.Certificate.SharedKeys.v36621,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1099)]⟩,
     ⟨(blockIndex 225), (blockIndex 255), ByShape.mark225, ByShape.mark255, ByShape.template115,
       [(EN.Certificate.SharedKeys.v36544,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove589),
       (EN.Certificate.SharedKeys.v36656,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1103)]⟩,
     ⟨(blockIndex 225), (blockIndex 256), ByShape.mark225, ByShape.mark256, ByShape.template115,
       [(EN.Certificate.SharedKeys.v36552,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove589),
       (EN.Certificate.SharedKeys.v36663,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1103)]⟩,
     ⟨(blockIndex 225), (blockIndex 257), ByShape.mark225, ByShape.mark257, ByShape.template115,
       [(EN.Certificate.SharedKeys.v36562,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove589),
       (EN.Certificate.SharedKeys.v36671,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1103)]⟩,
     ⟨(blockIndex 225), (blockIndex 259), ByShape.mark225, ByShape.mark259, ByShape.template115,
       [(EN.Certificate.SharedKeys.v36525,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove589),
       (EN.Certificate.SharedKeys.v36636,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1103)]⟩,
     ⟨(blockIndex 225), (blockIndex 260), ByShape.mark225, ByShape.mark260, ByShape.template115,
       [(EN.Certificate.SharedKeys.v36586,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove589),
       (EN.Certificate.SharedKeys.v36678,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1103)]⟩,
     ⟨(blockIndex 225), (blockIndex 261), ByShape.mark225, ByShape.mark261, ByShape.template115,
       [(EN.Certificate.SharedKeys.v36568,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove589),
       (EN.Certificate.SharedKeys.v36656,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1105)]⟩,
     ⟨(blockIndex 225), (blockIndex 262), ByShape.mark225, ByShape.mark262, ByShape.template115,
       [(EN.Certificate.SharedKeys.v36573,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove589),
       (EN.Certificate.SharedKeys.v36663,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1105)]⟩,
     ⟨(blockIndex 225), (blockIndex 263), ByShape.mark225, ByShape.mark263, ByShape.template115,
       [(EN.Certificate.SharedKeys.v36579,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove589),
       (EN.Certificate.SharedKeys.v36671,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1105)]⟩,
     ⟨(blockIndex 226), (blockIndex 226), ByShape.mark226, ByShape.mark226, ByShape.template112,
       [(EN.Certificate.SharedKeys.v35854,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove555),
       (EN.Certificate.SharedKeys.v36131,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1069)]⟩,
     ⟨(blockIndex 226), (blockIndex 227), ByShape.mark226, ByShape.mark227, ByShape.template112,
       [(EN.Certificate.SharedKeys.v35855,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove555),
       (EN.Certificate.SharedKeys.v36132,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1069)]⟩,
     ⟨(blockIndex 226), (blockIndex 243), ByShape.mark226, ByShape.mark243, ByShape.template113,
       [(EN.Certificate.SharedKeys.v36242,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove566),
       (EN.Certificate.SharedKeys.v36376,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1080)]⟩,
     ⟨(blockIndex 226), (blockIndex 244), ByShape.mark226, ByShape.mark244, ByShape.template113,
       [(EN.Certificate.SharedKeys.v36243,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove566),
       (EN.Certificate.SharedKeys.v36377,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1080)]⟩,
     ⟨(blockIndex 226), (blockIndex 246), ByShape.mark226, ByShape.mark246, ByShape.template114,
       [(EN.Certificate.SharedKeys.v36470,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove583),
       (EN.Certificate.SharedKeys.v36604,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1097)]⟩,
     ⟨(blockIndex 226), (blockIndex 247), ByShape.mark226, ByShape.mark247, ByShape.template114,
       [(EN.Certificate.SharedKeys.v36478,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove583),
       (EN.Certificate.SharedKeys.v36611,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1097)]⟩,
     ⟨(blockIndex 226), (blockIndex 248), ByShape.mark226, ByShape.mark248, ByShape.template114,
       [(EN.Certificate.SharedKeys.v36487,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove583),
       (EN.Certificate.SharedKeys.v36618,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1097)]⟩,
     ⟨(blockIndex 226), (blockIndex 250), ByShape.mark226, ByShape.mark250, ByShape.template114,
       [(EN.Certificate.SharedKeys.v36510,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove583),
       (EN.Certificate.SharedKeys.v36624,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1097)]⟩,
     ⟨(blockIndex 226), (blockIndex 251), ByShape.mark226, ByShape.mark251, ByShape.template114,
       [(EN.Certificate.SharedKeys.v36494,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove583),
       (EN.Certificate.SharedKeys.v36604,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1099)]⟩,
     ⟨(blockIndex 226), (blockIndex 252), ByShape.mark226, ByShape.mark252, ByShape.template114,
       [(EN.Certificate.SharedKeys.v36499,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove583),
       (EN.Certificate.SharedKeys.v36611,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1099)]⟩,
     ⟨(blockIndex 226), (blockIndex 253), ByShape.mark226, ByShape.mark253, ByShape.template114,
       [(EN.Certificate.SharedKeys.v36504,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove583),
       (EN.Certificate.SharedKeys.v36618,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1099)]⟩,
     ⟨(blockIndex 226), (blockIndex 255), ByShape.mark226, ByShape.mark255, ByShape.template115,
       [(EN.Certificate.SharedKeys.v36542,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove589),
       (EN.Certificate.SharedKeys.v36654,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1103)]⟩,
     ⟨(blockIndex 226), (blockIndex 256), ByShape.mark226, ByShape.mark256, ByShape.template115,
       [(EN.Certificate.SharedKeys.v36550,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove589),
       (EN.Certificate.SharedKeys.v36661,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1103)]⟩,
     ⟨(blockIndex 226), (blockIndex 257), ByShape.mark226, ByShape.mark257, ByShape.template115,
       [(EN.Certificate.SharedKeys.v36559,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove589),
       (EN.Certificate.SharedKeys.v36668,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1103)]⟩,
     ⟨(blockIndex 226), (blockIndex 259), ByShape.mark226, ByShape.mark259, ByShape.template115,
       [(EN.Certificate.SharedKeys.v36523,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove589),
       (EN.Certificate.SharedKeys.v36634,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1103)]⟩,
     ⟨(blockIndex 226), (blockIndex 260), ByShape.mark226, ByShape.mark260, ByShape.template115,
       [(EN.Certificate.SharedKeys.v36582,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove589),
       (EN.Certificate.SharedKeys.v36674,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1103)]⟩,
     ⟨(blockIndex 226), (blockIndex 261), ByShape.mark226, ByShape.mark261, ByShape.template115,
       [(EN.Certificate.SharedKeys.v36566,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove589),
       (EN.Certificate.SharedKeys.v36654,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1105)]⟩,
     ⟨(blockIndex 226), (blockIndex 262), ByShape.mark226, ByShape.mark262, ByShape.template115,
       [(EN.Certificate.SharedKeys.v36571,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove589),
       (EN.Certificate.SharedKeys.v36661,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1105)]⟩,
     ⟨(blockIndex 226), (blockIndex 263), ByShape.mark226, ByShape.mark263, ByShape.template115,
       [(EN.Certificate.SharedKeys.v36576,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove589),
       (EN.Certificate.SharedKeys.v36668,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1105)]⟩,
     ⟨(blockIndex 227), (blockIndex 227), ByShape.mark227, ByShape.mark227, ByShape.template112,
       [(EN.Certificate.SharedKeys.v35859,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove555),
       (EN.Certificate.SharedKeys.v36136,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1069)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives10432
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives10464


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 227), (blockIndex 228), ByShape.mark227, ByShape.mark228, ByShape.template112,
      [(EN.Certificate.SharedKeys.v35860,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove555),
      (EN.Certificate.SharedKeys.v36137,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1069)]⟩,
     ⟨(blockIndex 227), (blockIndex 244), ByShape.mark227, ByShape.mark244, ByShape.template113,
       [(EN.Certificate.SharedKeys.v36247,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove566),
       (EN.Certificate.SharedKeys.v36381,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1080)]⟩,
     ⟨(blockIndex 227), (blockIndex 245), ByShape.mark227, ByShape.mark245, ByShape.template113,
       [(EN.Certificate.SharedKeys.v36248,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove566),
       (EN.Certificate.SharedKeys.v36382,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1080)]⟩,
     ⟨(blockIndex 227), (blockIndex 246), ByShape.mark227, ByShape.mark246, ByShape.template114,
       [(EN.Certificate.SharedKeys.v36471,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove583),
       (EN.Certificate.SharedKeys.v36605,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1097)]⟩,
     ⟨(blockIndex 227), (blockIndex 247), ByShape.mark227, ByShape.mark247, ByShape.template114,
       [(EN.Certificate.SharedKeys.v36479,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove583),
       (EN.Certificate.SharedKeys.v36612,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1097)]⟩,
     ⟨(blockIndex 227), (blockIndex 248), ByShape.mark227, ByShape.mark248, ByShape.template114,
       [(EN.Certificate.SharedKeys.v36488,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove583),
       (EN.Certificate.SharedKeys.v36619,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1097)]⟩,
     ⟨(blockIndex 227), (blockIndex 249), ByShape.mark227, ByShape.mark249, ByShape.template114,
       [(EN.Certificate.SharedKeys.v36489,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove584),
       (EN.Certificate.SharedKeys.v36620,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1098)]⟩,
     ⟨(blockIndex 227), (blockIndex 250), ByShape.mark227, ByShape.mark250, ByShape.template114,
       [(EN.Certificate.SharedKeys.v36513,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove583),
       (EN.Certificate.SharedKeys.v36627,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1097)]⟩,
     ⟨(blockIndex 227), (blockIndex 251), ByShape.mark227, ByShape.mark251, ByShape.template114,
       [(EN.Certificate.SharedKeys.v36495,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove583),
       (EN.Certificate.SharedKeys.v36605,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1099)]⟩,
     ⟨(blockIndex 227), (blockIndex 252), ByShape.mark227, ByShape.mark252, ByShape.template114,
       [(EN.Certificate.SharedKeys.v36500,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove583),
       (EN.Certificate.SharedKeys.v36612,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1099)]⟩,
     ⟨(blockIndex 227), (blockIndex 253), ByShape.mark227, ByShape.mark253, ByShape.template114,
       [(EN.Certificate.SharedKeys.v36505,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove583),
       (EN.Certificate.SharedKeys.v36619,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1099)]⟩,
     ⟨(blockIndex 227), (blockIndex 254), ByShape.mark227, ByShape.mark254, ByShape.template114,
       [(EN.Certificate.SharedKeys.v36506,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove584),
       (EN.Certificate.SharedKeys.v36620,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1100)]⟩,
     ⟨(blockIndex 227), (blockIndex 255), ByShape.mark227, ByShape.mark255, ByShape.template115,
       [(EN.Certificate.SharedKeys.v36543,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove589),
       (EN.Certificate.SharedKeys.v36655,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1103)]⟩,
     ⟨(blockIndex 227), (blockIndex 256), ByShape.mark227, ByShape.mark256, ByShape.template115,
       [(EN.Certificate.SharedKeys.v36551,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove589),
       (EN.Certificate.SharedKeys.v36662,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1103)]⟩,
     ⟨(blockIndex 227), (blockIndex 257), ByShape.mark227, ByShape.mark257, ByShape.template115,
       [(EN.Certificate.SharedKeys.v36560,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove589),
       (EN.Certificate.SharedKeys.v36669,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1103)]⟩,
     ⟨(blockIndex 227), (blockIndex 258), ByShape.mark227, ByShape.mark258, ByShape.template115,
       [(EN.Certificate.SharedKeys.v36561,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove590),
       (EN.Certificate.SharedKeys.v36670,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1104)]⟩,
     ⟨(blockIndex 227), (blockIndex 259), ByShape.mark227, ByShape.mark259, ByShape.template115,
       [(EN.Certificate.SharedKeys.v36524,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove589),
       (EN.Certificate.SharedKeys.v36635,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1103)]⟩,
     ⟨(blockIndex 227), (blockIndex 260), ByShape.mark227, ByShape.mark260, ByShape.template115,
       [(EN.Certificate.SharedKeys.v36585,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove589),
       (EN.Certificate.SharedKeys.v36677,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1103)]⟩,
     ⟨(blockIndex 227), (blockIndex 261), ByShape.mark227, ByShape.mark261, ByShape.template115,
       [(EN.Certificate.SharedKeys.v36567,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove589),
       (EN.Certificate.SharedKeys.v36655,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1105)]⟩,
     ⟨(blockIndex 227), (blockIndex 262), ByShape.mark227, ByShape.mark262, ByShape.template115,
       [(EN.Certificate.SharedKeys.v36572,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove589),
       (EN.Certificate.SharedKeys.v36662,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1105)]⟩,
     ⟨(blockIndex 227), (blockIndex 263), ByShape.mark227, ByShape.mark263, ByShape.template115,
       [(EN.Certificate.SharedKeys.v36577,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove589),
       (EN.Certificate.SharedKeys.v36669,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1105)]⟩,
     ⟨(blockIndex 227), (blockIndex 264), ByShape.mark227, ByShape.mark264, ByShape.template115,
       [(EN.Certificate.SharedKeys.v36578,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove590),
       (EN.Certificate.SharedKeys.v36670,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1106)]⟩,
     ⟨(blockIndex 246), (blockIndex 246), ByShape.mark246, ByShape.mark246, ByShape.template116,
       [(EN.Certificate.SharedKeys.v36679,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove591),
       (EN.Certificate.SharedKeys.v36716,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1107)]⟩,
     ⟨(blockIndex 246), (blockIndex 247), ByShape.mark246, ByShape.mark247, ByShape.template116,
       [(EN.Certificate.SharedKeys.v36680,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove591),
       (EN.Certificate.SharedKeys.v36717,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1107)]⟩,
     ⟨(blockIndex 246), (blockIndex 248), ByShape.mark246, ByShape.mark248, ByShape.template116,
       [(EN.Certificate.SharedKeys.v36681,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove591),
       (EN.Certificate.SharedKeys.v36718,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1107)]⟩,
     ⟨(blockIndex 246), (blockIndex 250), ByShape.mark246, ByShape.mark250, ByShape.template116,
       [(EN.Certificate.SharedKeys.v36685,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove591),
       (EN.Certificate.SharedKeys.v36719,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1107)]⟩,
     ⟨(blockIndex 246), (blockIndex 251), ByShape.mark246, ByShape.mark251, ByShape.template116,
       [(EN.Certificate.SharedKeys.v36682,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove592),
       (EN.Certificate.SharedKeys.v36704,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1108)]⟩,
     ⟨(blockIndex 246), (blockIndex 252), ByShape.mark246, ByShape.mark252, ByShape.template116,
       [(EN.Certificate.SharedKeys.v36683,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove592),
       (EN.Certificate.SharedKeys.v36705,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1110)]⟩,
     ⟨(blockIndex 246), (blockIndex 253), ByShape.mark246, ByShape.mark253, ByShape.template116,
       [(EN.Certificate.SharedKeys.v36684,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove592),
       (EN.Certificate.SharedKeys.v36712,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1108)]⟩,
     ⟨(blockIndex 246), (blockIndex 255), ByShape.mark246, ByShape.mark255, ByShape.template117,
       [(EN.Certificate.SharedKeys.v36698,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove598),
       (EN.Certificate.SharedKeys.v36746,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1111)]⟩,
     ⟨(blockIndex 246), (blockIndex 256), ByShape.mark246, ByShape.mark256, ByShape.template117,
       [(EN.Certificate.SharedKeys.v36699,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove598),
       (EN.Certificate.SharedKeys.v36747,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1111)]⟩,
     ⟨(blockIndex 246), (blockIndex 257), ByShape.mark246, ByShape.mark257, ByShape.template117,
       [(EN.Certificate.SharedKeys.v36700,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove598),
       (EN.Certificate.SharedKeys.v36748,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1111)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives10464
end
end
end

/- ENReplay.Batches.ProofsBlock316.B0006 -/
section
section
section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives10496


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 246), (blockIndex 259), ByShape.mark246, ByShape.mark259, ByShape.template117,
      [(EN.Certificate.SharedKeys.v36693,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove598),
      (EN.Certificate.SharedKeys.v36728,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1111)]⟩,
     ⟨(blockIndex 246), (blockIndex 260), ByShape.mark246, ByShape.mark260, ByShape.template117,
       [(EN.Certificate.SharedKeys.v36707,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove598),
       (EN.Certificate.SharedKeys.v36752,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1111)]⟩,
     ⟨(blockIndex 246), (blockIndex 261), ByShape.mark246, ByShape.mark261, ByShape.template117,
       [(EN.Certificate.SharedKeys.v36701,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove598),
       (EN.Certificate.SharedKeys.v36736,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1111)]⟩,
     ⟨(blockIndex 246), (blockIndex 262), ByShape.mark246, ByShape.mark262, ByShape.template117,
       [(EN.Certificate.SharedKeys.v36702,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove598),
       (EN.Certificate.SharedKeys.v36737,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1113)]⟩,
     ⟨(blockIndex 246), (blockIndex 263), ByShape.mark246, ByShape.mark263, ByShape.template117,
       [(EN.Certificate.SharedKeys.v36703,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove598),
       (EN.Certificate.SharedKeys.v36742,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1111)]⟩,
     ⟨(blockIndex 248), (blockIndex 248), ByShape.mark248, ByShape.mark248, ByShape.template116,
       [(EN.Certificate.SharedKeys.v36686,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove591),
       (EN.Certificate.SharedKeys.v36720,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1107)]⟩,
     ⟨(blockIndex 248), (blockIndex 249), ByShape.mark248, ByShape.mark249, ByShape.template116,
       [(EN.Certificate.SharedKeys.v36687,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove591),
       (EN.Certificate.SharedKeys.v36721,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1107)]⟩,
     ⟨(blockIndex 248), (blockIndex 250), ByShape.mark248, ByShape.mark250, ByShape.template116,
       [(EN.Certificate.SharedKeys.v36690,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove591),
       (EN.Certificate.SharedKeys.v36722,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1107)]⟩,
     ⟨(blockIndex 248), (blockIndex 251), ByShape.mark248, ByShape.mark251, ByShape.template116,
       [(EN.Certificate.SharedKeys.v36684,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove593),
       (EN.Certificate.SharedKeys.v36706,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1108)]⟩,
     ⟨(blockIndex 248), (blockIndex 253), ByShape.mark248, ByShape.mark253, ByShape.template116,
       [(EN.Certificate.SharedKeys.v36688,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove592),
       (EN.Certificate.SharedKeys.v36713,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1108)]⟩,
     ⟨(blockIndex 248), (blockIndex 254), ByShape.mark248, ByShape.mark254, ByShape.template116,
       [(EN.Certificate.SharedKeys.v36689,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove592),
       (EN.Certificate.SharedKeys.v36714,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1109)]⟩,
     ⟨(blockIndex 248), (blockIndex 255), ByShape.mark248, ByShape.mark255, ByShape.template117,
       [(EN.Certificate.SharedKeys.v36700,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove598),
       (EN.Certificate.SharedKeys.v36748,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1111)]⟩,
     ⟨(blockIndex 248), (blockIndex 257), ByShape.mark248, ByShape.mark257, ByShape.template117,
       [(EN.Certificate.SharedKeys.v36708,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove598),
       (EN.Certificate.SharedKeys.v36753,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1111)]⟩,
     ⟨(blockIndex 248), (blockIndex 258), ByShape.mark248, ByShape.mark258, ByShape.template117,
       [(EN.Certificate.SharedKeys.v36709,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove598),
       (EN.Certificate.SharedKeys.v36754,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1111)]⟩,
     ⟨(blockIndex 248), (blockIndex 259), ByShape.mark248, ByShape.mark259, ByShape.template117,
       [(EN.Certificate.SharedKeys.v36694,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove598),
       (EN.Certificate.SharedKeys.v36729,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1111)]⟩,
     ⟨(blockIndex 248), (blockIndex 260), ByShape.mark248, ByShape.mark260, ByShape.template117,
       [(EN.Certificate.SharedKeys.v36715,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove598),
       (EN.Certificate.SharedKeys.v36757,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1111)]⟩,
     ⟨(blockIndex 248), (blockIndex 261), ByShape.mark248, ByShape.mark261, ByShape.template117,
       [(EN.Certificate.SharedKeys.v36703,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove601),
       (EN.Certificate.SharedKeys.v36738,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1111)]⟩,
     ⟨(blockIndex 248), (blockIndex 263), ByShape.mark248, ByShape.mark263, ByShape.template117,
       [(EN.Certificate.SharedKeys.v36710,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove598),
       (EN.Certificate.SharedKeys.v36743,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1111)]⟩,
     ⟨(blockIndex 248), (blockIndex 264), ByShape.mark248, ByShape.mark264, ByShape.template117,
       [(EN.Certificate.SharedKeys.v36711,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove598),
       (EN.Certificate.SharedKeys.v36744,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1112)]⟩,
     ⟨(blockIndex 250), (blockIndex 250), ByShape.mark250, ByShape.mark250, ByShape.template116,
       [(EN.Certificate.SharedKeys.v36691,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove591),
       (EN.Certificate.SharedKeys.v36723,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1107)]⟩,
     ⟨(blockIndex 250), (blockIndex 251), ByShape.mark250, ByShape.mark251, ByShape.template116,
       [(EN.Certificate.SharedKeys.v36685,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove593),
       (EN.Certificate.SharedKeys.v36707,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1108)]⟩,
     ⟨(blockIndex 250), (blockIndex 253), ByShape.mark250, ByShape.mark253, ByShape.template116,
       [(EN.Certificate.SharedKeys.v36690,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove593),
       (EN.Certificate.SharedKeys.v36715,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1108)]⟩,
     ⟨(blockIndex 250), (blockIndex 255), ByShape.mark250, ByShape.mark255, ByShape.template117,
       [(EN.Certificate.SharedKeys.v36707,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove598),
       (EN.Certificate.SharedKeys.v36752,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1111)]⟩,
     ⟨(blockIndex 250), (blockIndex 257), ByShape.mark250, ByShape.mark257, ByShape.template117,
       [(EN.Certificate.SharedKeys.v36715,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove598),
       (EN.Certificate.SharedKeys.v36757,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1111)]⟩,
     ⟨(blockIndex 250), (blockIndex 259), ByShape.mark250, ByShape.mark259, ByShape.template117,
       [(EN.Certificate.SharedKeys.v36697,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove598),
       (EN.Certificate.SharedKeys.v36732,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1111)]⟩,
     ⟨(blockIndex 250), (blockIndex 260), ByShape.mark250, ByShape.mark260, ByShape.template117,
       [(EN.Certificate.SharedKeys.v36723,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove598),
       (EN.Certificate.SharedKeys.v36758,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1111)]⟩,
     ⟨(blockIndex 250), (blockIndex 261), ByShape.mark250, ByShape.mark261, ByShape.template117,
       [(EN.Certificate.SharedKeys.v36707,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove601),
       (EN.Certificate.SharedKeys.v36739,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1111)]⟩,
     ⟨(blockIndex 250), (blockIndex 263), ByShape.mark250, ByShape.mark263, ByShape.template117,
       [(EN.Certificate.SharedKeys.v36715,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove601),
       (EN.Certificate.SharedKeys.v36745,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1111)]⟩,
     ⟨(blockIndex 251), (blockIndex 251), ByShape.mark251, ByShape.mark251, ByShape.template116,
       [(EN.Certificate.SharedKeys.v36682,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove595),
       (EN.Certificate.SharedKeys.v36701,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1107)]⟩,
     ⟨(blockIndex 251), (blockIndex 252), ByShape.mark251, ByShape.mark252, ByShape.template116,
       [(EN.Certificate.SharedKeys.v36683,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove597),
       (EN.Certificate.SharedKeys.v36702,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1107)]⟩,
     ⟨(blockIndex 251), (blockIndex 253), ByShape.mark251, ByShape.mark253, ByShape.template116,
       [(EN.Certificate.SharedKeys.v36684,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove594),
       (EN.Certificate.SharedKeys.v36703,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1107)]⟩,
     ⟨(blockIndex 251), (blockIndex 255), ByShape.mark251, ByShape.mark255, ByShape.template117,
       [(EN.Certificate.SharedKeys.v36704,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove598),
       (EN.Certificate.SharedKeys.v36749,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1111)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives10496
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives10528


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 251), (blockIndex 256), ByShape.mark251, ByShape.mark256, ByShape.template117,
      [(EN.Certificate.SharedKeys.v36705,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove600),
      (EN.Certificate.SharedKeys.v36750,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1113)]⟩,
     ⟨(blockIndex 251), (blockIndex 257), ByShape.mark251, ByShape.mark257, ByShape.template117,
       [(EN.Certificate.SharedKeys.v36712,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove598),
       (EN.Certificate.SharedKeys.v36751,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1114)]⟩,
     ⟨(blockIndex 251), (blockIndex 259), ByShape.mark251, ByShape.mark259, ByShape.template117,
       [(EN.Certificate.SharedKeys.v36695,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove598),
       (EN.Certificate.SharedKeys.v36730,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1111)]⟩,
     ⟨(blockIndex 251), (blockIndex 260), ByShape.mark251, ByShape.mark260, ByShape.template117,
       [(EN.Certificate.SharedKeys.v36719,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove598),
       (EN.Certificate.SharedKeys.v36752,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1114)]⟩,
     ⟨(blockIndex 251), (blockIndex 261), ByShape.mark251, ByShape.mark261, ByShape.template117,
       [(EN.Certificate.SharedKeys.v36704,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove601),
       (EN.Certificate.SharedKeys.v36736,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1114)]⟩,
     ⟨(blockIndex 251), (blockIndex 262), ByShape.mark251, ByShape.mark262, ByShape.template117,
       [(EN.Certificate.SharedKeys.v36705,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove603),
       (EN.Certificate.SharedKeys.v36737,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1116)]⟩,
     ⟨(blockIndex 251), (blockIndex 263), ByShape.mark251, ByShape.mark263, ByShape.template117,
       [(EN.Certificate.SharedKeys.v36712,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove601),
       (EN.Certificate.SharedKeys.v36742,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1114)]⟩,
     ⟨(blockIndex 253), (blockIndex 253), ByShape.mark253, ByShape.mark253, ByShape.template116,
       [(EN.Certificate.SharedKeys.v36688,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove595),
       (EN.Certificate.SharedKeys.v36710,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1107)]⟩,
     ⟨(blockIndex 253), (blockIndex 254), ByShape.mark253, ByShape.mark254, ByShape.template116,
       [(EN.Certificate.SharedKeys.v36689,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove596),
       (EN.Certificate.SharedKeys.v36711,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1107)]⟩,
     ⟨(blockIndex 253), (blockIndex 255), ByShape.mark253, ByShape.mark255, ByShape.template117,
       [(EN.Certificate.SharedKeys.v36706,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove598),
       (EN.Certificate.SharedKeys.v36751,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1111)]⟩,
     ⟨(blockIndex 253), (blockIndex 257), ByShape.mark253, ByShape.mark257, ByShape.template117,
       [(EN.Certificate.SharedKeys.v36713,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove598),
       (EN.Certificate.SharedKeys.v36755,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1111)]⟩,
     ⟨(blockIndex 253), (blockIndex 258), ByShape.mark253, ByShape.mark258, ByShape.template117,
       [(EN.Certificate.SharedKeys.v36714,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove599),
       (EN.Certificate.SharedKeys.v36756,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1112)]⟩,
     ⟨(blockIndex 253), (blockIndex 259), ByShape.mark253, ByShape.mark259, ByShape.template117,
       [(EN.Certificate.SharedKeys.v36696,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove598),
       (EN.Certificate.SharedKeys.v36731,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1111)]⟩,
     ⟨(blockIndex 253), (blockIndex 260), ByShape.mark253, ByShape.mark260, ByShape.template117,
       [(EN.Certificate.SharedKeys.v36722,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove598),
       (EN.Certificate.SharedKeys.v36757,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1114)]⟩,
     ⟨(blockIndex 253), (blockIndex 261), ByShape.mark253, ByShape.mark261, ByShape.template117,
       [(EN.Certificate.SharedKeys.v36706,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove601),
       (EN.Certificate.SharedKeys.v36738,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1114)]⟩,
     ⟨(blockIndex 253), (blockIndex 263), ByShape.mark253, ByShape.mark263, ByShape.template117,
       [(EN.Certificate.SharedKeys.v36713,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove601),
       (EN.Certificate.SharedKeys.v36743,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1114)]⟩,
     ⟨(blockIndex 253), (blockIndex 264), ByShape.mark253, ByShape.mark264, ByShape.template117,
       [(EN.Certificate.SharedKeys.v36714,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove602),
       (EN.Certificate.SharedKeys.v36744,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1115)]⟩,
     ⟨(blockIndex 255), (blockIndex 255), ByShape.mark255, ByShape.mark255, ByShape.template118,
       [(EN.Certificate.SharedKeys.v36733,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove604),
       (EN.Certificate.SharedKeys.v36766,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1117)]⟩,
     ⟨(blockIndex 255), (blockIndex 256), ByShape.mark255, ByShape.mark256, ByShape.template118,
       [(EN.Certificate.SharedKeys.v36734,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove604),
       (EN.Certificate.SharedKeys.v36767,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1117)]⟩,
     ⟨(blockIndex 255), (blockIndex 257), ByShape.mark255, ByShape.mark257, ByShape.template118,
       [(EN.Certificate.SharedKeys.v36735,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove604),
       (EN.Certificate.SharedKeys.v36768,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1117)]⟩,
     ⟨(blockIndex 255), (blockIndex 259), ByShape.mark255, ByShape.mark259, ByShape.template118,
       [(EN.Certificate.SharedKeys.v36726,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove605),
       (EN.Certificate.SharedKeys.v36761,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1118)]⟩,
     ⟨(blockIndex 255), (blockIndex 260), ByShape.mark255, ByShape.mark260, ByShape.template118,
       [(EN.Certificate.SharedKeys.v36739,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove604),
       (EN.Certificate.SharedKeys.v36772,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1117)]⟩,
     ⟨(blockIndex 255), (blockIndex 261), ByShape.mark255, ByShape.mark261, ByShape.template118,
       [(EN.Certificate.SharedKeys.v36736,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove605),
       (EN.Certificate.SharedKeys.v36769,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1118)]⟩,
     ⟨(blockIndex 255), (blockIndex 262), ByShape.mark255, ByShape.mark262, ByShape.template118,
       [(EN.Certificate.SharedKeys.v36737,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove605),
       (EN.Certificate.SharedKeys.v36770,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1118)]⟩,
     ⟨(blockIndex 255), (blockIndex 263), ByShape.mark255, ByShape.mark263, ByShape.template118,
       [(EN.Certificate.SharedKeys.v36738,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove605),
       (EN.Certificate.SharedKeys.v36771,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1118)]⟩,
     ⟨(blockIndex 257), (blockIndex 257), ByShape.mark257, ByShape.mark257, ByShape.template118,
       [(EN.Certificate.SharedKeys.v36740,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove604),
       (EN.Certificate.SharedKeys.v36773,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1117)]⟩,
     ⟨(blockIndex 257), (blockIndex 258), ByShape.mark257, ByShape.mark258, ByShape.template118,
       [(EN.Certificate.SharedKeys.v36741,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove604),
       (EN.Certificate.SharedKeys.v36774,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1117)]⟩,
     ⟨(blockIndex 257), (blockIndex 259), ByShape.mark257, ByShape.mark259, ByShape.template118,
       [(EN.Certificate.SharedKeys.v36727,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove605),
       (EN.Certificate.SharedKeys.v36762,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1118)]⟩,
     ⟨(blockIndex 257), (blockIndex 260), ByShape.mark257, ByShape.mark260, ByShape.template118,
       [(EN.Certificate.SharedKeys.v36745,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove604),
       (EN.Certificate.SharedKeys.v36777,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1117)]⟩,
     ⟨(blockIndex 257), (blockIndex 261), ByShape.mark257, ByShape.mark261, ByShape.template118,
       [(EN.Certificate.SharedKeys.v36742,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove605),
       (EN.Certificate.SharedKeys.v36771,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1119)]⟩,
     ⟨(blockIndex 257), (blockIndex 263), ByShape.mark257, ByShape.mark263, ByShape.template118,
       [(EN.Certificate.SharedKeys.v36743,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove605),
       (EN.Certificate.SharedKeys.v36775,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1118)]⟩,
     ⟨(blockIndex 257), (blockIndex 264), ByShape.mark257, ByShape.mark264, ByShape.template118,
       [(EN.Certificate.SharedKeys.v36744,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove605),
       (EN.Certificate.SharedKeys.v36776,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1118)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives10528
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives1056


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 10), (blockIndex 158), ByShape.mark10, ByShape.mark158, ByShape.template111, [
      (EN.Certificate.SharedKeys.v16386,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove299),
      (EN.Certificate.SharedKeys.v17214,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove788)]⟩,
     ⟨(blockIndex 10), (blockIndex 159), ByShape.mark10, ByShape.mark159, ByShape.template111, [
       (EN.Certificate.SharedKeys.v16390,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove298),
       (EN.Certificate.SharedKeys.v17225,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove788)]⟩,
     ⟨(blockIndex 10), (blockIndex 160), ByShape.mark10, ByShape.mark160, ByShape.template111, [
       (EN.Certificate.SharedKeys.v16386,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove298),
       (EN.Certificate.SharedKeys.v17220,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove788)]⟩,
     ⟨(blockIndex 10), (blockIndex 161), ByShape.mark10, ByShape.mark161, ByShape.template111, [
       (EN.Certificate.SharedKeys.v16380,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove299),
       (EN.Certificate.SharedKeys.v17201,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove788)]⟩,
     ⟨(blockIndex 10), (blockIndex 162), ByShape.mark10, ByShape.mark162, ByShape.template111, [
       (EN.Certificate.SharedKeys.v16393,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove298),
       (EN.Certificate.SharedKeys.v17228,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove788)]⟩,
     ⟨(blockIndex 10), (blockIndex 163), ByShape.mark10, ByShape.mark163, ByShape.template111, [
       (EN.Certificate.SharedKeys.v16392,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove298),
       (EN.Certificate.SharedKeys.v17226,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove788)]⟩,
     ⟨(blockIndex 10), (blockIndex 164), ByShape.mark10, ByShape.mark164, ByShape.template111, [
       (EN.Certificate.SharedKeys.v16393,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove299),
       (EN.Certificate.SharedKeys.v17227,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove788)]⟩,
     ⟨(blockIndex 10), (blockIndex 180), ByShape.mark10, ByShape.mark180, ByShape.template119, [
       (EN.Certificate.SharedKeys.v16619,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove320),
       (EN.Certificate.SharedKeys.v17394,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove807)]⟩,
     ⟨(blockIndex 10), (blockIndex 182), ByShape.mark10, ByShape.mark182, ByShape.template119, [
       (EN.Certificate.SharedKeys.v16629,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove320),
       (EN.Certificate.SharedKeys.v17406,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove807)]⟩,
     ⟨(blockIndex 10), (blockIndex 183), ByShape.mark10, ByShape.mark183, ByShape.template119, [
       (EN.Certificate.SharedKeys.v16625,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove320),
       (EN.Certificate.SharedKeys.v17401,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove807)]⟩,
     ⟨(blockIndex 10), (blockIndex 184), ByShape.mark10, ByShape.mark184, ByShape.template119, [
       (EN.Certificate.SharedKeys.v16633,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove320),
       (EN.Certificate.SharedKeys.v17409,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove807)]⟩,
     ⟨(blockIndex 10), (blockIndex 185), ByShape.mark10, ByShape.mark185, ByShape.template119, [
       (EN.Certificate.SharedKeys.v16631,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove320),
       (EN.Certificate.SharedKeys.v17407,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove807)]⟩,
     ⟨(blockIndex 10), (blockIndex 187), ByShape.mark10, ByShape.mark187, ByShape.template119, [
       (EN.Certificate.SharedKeys.v16632,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove320),
       (EN.Certificate.SharedKeys.v17408,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove807)]⟩,
     ⟨(blockIndex 10), (blockIndex 188), ByShape.mark10, ByShape.mark188, ByShape.template120, [
       (EN.Certificate.SharedKeys.v16651,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove321),
       (EN.Certificate.SharedKeys.v17428,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove808)]⟩,
     ⟨(blockIndex 10), (blockIndex 190), ByShape.mark10, ByShape.mark190, ByShape.template120, [
       (EN.Certificate.SharedKeys.v16661,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove321),
       (EN.Certificate.SharedKeys.v17440,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove808)]⟩,
     ⟨(blockIndex 10), (blockIndex 191), ByShape.mark10, ByShape.mark191, ByShape.template120, [
       (EN.Certificate.SharedKeys.v16657,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove321),
       (EN.Certificate.SharedKeys.v17435,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove808)]⟩,
     ⟨(blockIndex 10), (blockIndex 192), ByShape.mark10, ByShape.mark192, ByShape.template120, [
       (EN.Certificate.SharedKeys.v16644,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove321),
       (EN.Certificate.SharedKeys.v17421,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove808)]⟩,
     ⟨(blockIndex 10), (blockIndex 193), ByShape.mark10, ByShape.mark193, ByShape.template120, [
       (EN.Certificate.SharedKeys.v16665,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove321),
       (EN.Certificate.SharedKeys.v17443,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove808)]⟩,
     ⟨(blockIndex 10), (blockIndex 194), ByShape.mark10, ByShape.mark194, ByShape.template120, [
       (EN.Certificate.SharedKeys.v16663,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove321),
       (EN.Certificate.SharedKeys.v17441,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove808)]⟩,
     ⟨(blockIndex 10), (blockIndex 196), ByShape.mark10, ByShape.mark196, ByShape.template120, [
       (EN.Certificate.SharedKeys.v16664,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0002.maskMove321),
       (EN.Certificate.SharedKeys.v17442,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove808)]⟩,
     ⟨(blockIndex 10), (blockIndex 197), ByShape.mark10, ByShape.mark197, ByShape.template81, [
       (EN.Certificate.SharedKeys.v16817,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove391),
       (EN.Certificate.SharedKeys.v17485,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove865)]⟩,
     ⟨(blockIndex 10), (blockIndex 199), ByShape.mark10, ByShape.mark199, ByShape.template81, [
       (EN.Certificate.SharedKeys.v16821,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove391),
       (EN.Certificate.SharedKeys.v17488,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove865)]⟩,
     ⟨(blockIndex 10), (blockIndex 200), ByShape.mark10, ByShape.mark200, ByShape.template81, [
       (EN.Certificate.SharedKeys.v16822,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove391),
       (EN.Certificate.SharedKeys.v17489,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove865)]⟩,
     ⟨(blockIndex 10), (blockIndex 201), ByShape.mark10, ByShape.mark201, ByShape.template81, [
       (EN.Certificate.SharedKeys.v16826,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove391),
       (EN.Certificate.SharedKeys.v17492,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove865)]⟩,
     ⟨(blockIndex 10), (blockIndex 202), ByShape.mark10, ByShape.mark202, ByShape.template81, [
       (EN.Certificate.SharedKeys.v16824,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove391),
       (EN.Certificate.SharedKeys.v17490,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove865)]⟩,
     ⟨(blockIndex 10), (blockIndex 203), ByShape.mark10, ByShape.mark203, ByShape.template81, [
       (EN.Certificate.SharedKeys.v16825,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove391),
       (EN.Certificate.SharedKeys.v17491,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove865)]⟩,
     ⟨(blockIndex 10), (blockIndex 204), ByShape.mark10, ByShape.mark204, ByShape.template82, [
       (EN.Certificate.SharedKeys.v16842,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove392),
       (EN.Certificate.SharedKeys.v17504,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove868)]⟩,
     ⟨(blockIndex 10), (blockIndex 206), ByShape.mark10, ByShape.mark206, ByShape.template82, [
       (EN.Certificate.SharedKeys.v16846,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove392),
       (EN.Certificate.SharedKeys.v17507,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove868)]⟩,
     ⟨(blockIndex 10), (blockIndex 207), ByShape.mark10, ByShape.mark207, ByShape.template82, [
       (EN.Certificate.SharedKeys.v16847,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove392),
       (EN.Certificate.SharedKeys.v17508,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove868)]⟩,
     ⟨(blockIndex 10), (blockIndex 208), ByShape.mark10, ByShape.mark208, ByShape.template82, [
       (EN.Certificate.SharedKeys.v16836,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove392),
       (EN.Certificate.SharedKeys.v17499,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove868)]⟩,
     ⟨(blockIndex 10), (blockIndex 209), ByShape.mark10, ByShape.mark209, ByShape.template82, [
       (EN.Certificate.SharedKeys.v16851,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove392),
       (EN.Certificate.SharedKeys.v17511,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove868)]⟩,
     ⟨(blockIndex 10), (blockIndex 210), ByShape.mark10, ByShape.mark210, ByShape.template82, [
       (EN.Certificate.SharedKeys.v16849,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove392),
       (EN.Certificate.SharedKeys.v17509,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove868)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives1056
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives10560


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 259), (blockIndex 259), ByShape.mark259, ByShape.mark259, ByShape.template118,
      [(EN.Certificate.SharedKeys.v36725,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove604),
      (EN.Certificate.SharedKeys.v36760,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1117)]⟩,
     ⟨(blockIndex 259), (blockIndex 260), ByShape.mark259, ByShape.mark260, ByShape.template118,
       [(EN.Certificate.SharedKeys.v36732,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove604),
       (EN.Certificate.SharedKeys.v36765,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1117)]⟩,
     ⟨(blockIndex 259), (blockIndex 261), ByShape.mark259, ByShape.mark261, ByShape.template118,
       [(EN.Certificate.SharedKeys.v36730,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove604),
       (EN.Certificate.SharedKeys.v36763,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1117)]⟩,
     ⟨(blockIndex 259), (blockIndex 263), ByShape.mark259, ByShape.mark263, ByShape.template118,
       [(EN.Certificate.SharedKeys.v36731,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove604),
       (EN.Certificate.SharedKeys.v36764,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1117)]⟩,
     ⟨(blockIndex 260), (blockIndex 260), ByShape.mark260, ByShape.mark260, ByShape.template118,
       [(EN.Certificate.SharedKeys.v36758,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove604),
       (EN.Certificate.SharedKeys.v36778,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1117)]⟩,
     ⟨(blockIndex 260), (blockIndex 261), ByShape.mark260, ByShape.mark261, ByShape.template118,
       [(EN.Certificate.SharedKeys.v36752,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove605),
       (EN.Certificate.SharedKeys.v36772,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1119)]⟩,
     ⟨(blockIndex 260), (blockIndex 263), ByShape.mark260, ByShape.mark263, ByShape.template118,
       [(EN.Certificate.SharedKeys.v36757,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove605),
       (EN.Certificate.SharedKeys.v36777,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1119)]⟩,
     ⟨(blockIndex 261), (blockIndex 261), ByShape.mark261, ByShape.mark261, ByShape.template118,
       [(EN.Certificate.SharedKeys.v36749,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove604),
       (EN.Certificate.SharedKeys.v36769,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1121)]⟩,
     ⟨(blockIndex 261), (blockIndex 262), ByShape.mark261, ByShape.mark262, ByShape.template118,
       [(EN.Certificate.SharedKeys.v36750,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove604),
       (EN.Certificate.SharedKeys.v36770,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1123)]⟩,
     ⟨(blockIndex 261), (blockIndex 263), ByShape.mark261, ByShape.mark263, ByShape.template118,
       [(EN.Certificate.SharedKeys.v36751,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove604),
       (EN.Certificate.SharedKeys.v36771,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1120)]⟩,
     ⟨(blockIndex 263), (blockIndex 263), ByShape.mark263, ByShape.mark263, ByShape.template118,
       [(EN.Certificate.SharedKeys.v36755,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove604),
       (EN.Certificate.SharedKeys.v36775,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1121)]⟩,
     ⟨(blockIndex 263), (blockIndex 264), ByShape.mark263, ByShape.mark264, ByShape.template118,
       [(EN.Certificate.SharedKeys.v36756,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove604),
       (EN.Certificate.SharedKeys.v36776,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0008.maskMove1122)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives10560
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives1088


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 10), (blockIndex 211), ByShape.mark10, ByShape.mark211, ByShape.template82, [
      (EN.Certificate.SharedKeys.v16850,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove392),
      (EN.Certificate.SharedKeys.v17510,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove868)]⟩,
     ⟨(blockIndex 10), (blockIndex 212), ByShape.mark10, ByShape.mark212, ByShape.template83, [
       (EN.Certificate.SharedKeys.v17168,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove401),
       (EN.Certificate.SharedKeys.v17570,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove875)]⟩,
     ⟨(blockIndex 10), (blockIndex 213), ByShape.mark10, ByShape.mark213, ByShape.template83, [
       (EN.Certificate.SharedKeys.v17174,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove401),
       (EN.Certificate.SharedKeys.v17575,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove875)]⟩,
     ⟨(blockIndex 10), (blockIndex 214), ByShape.mark10, ByShape.mark214, ByShape.template83, [
       (EN.Certificate.SharedKeys.v17179,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove401),
       (EN.Certificate.SharedKeys.v17579,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove875)]⟩,
     ⟨(blockIndex 10), (blockIndex 215), ByShape.mark10, ByShape.mark215, ByShape.template83, [
       (EN.Certificate.SharedKeys.v17180,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove401),
       (EN.Certificate.SharedKeys.v17580,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove875)]⟩,
     ⟨(blockIndex 10), (blockIndex 216), ByShape.mark10, ByShape.mark216, ByShape.template83, [
       (EN.Certificate.SharedKeys.v17185,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove401),
       (EN.Certificate.SharedKeys.v17584,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove875)]⟩,
     ⟨(blockIndex 10), (blockIndex 217), ByShape.mark10, ByShape.mark217, ByShape.template83, [
       (EN.Certificate.SharedKeys.v17182,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove401),
       (EN.Certificate.SharedKeys.v17581,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove875)]⟩,
     ⟨(blockIndex 10), (blockIndex 218), ByShape.mark10, ByShape.mark218, ByShape.template83, [
       (EN.Certificate.SharedKeys.v17183,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove401),
       (EN.Certificate.SharedKeys.v17582,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove875)]⟩,
     ⟨(blockIndex 10), (blockIndex 219), ByShape.mark10, ByShape.mark219, ByShape.template83, [
       (EN.Certificate.SharedKeys.v17184,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove401),
       (EN.Certificate.SharedKeys.v17583,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove875)]⟩,
     ⟨(blockIndex 10), (blockIndex 220), ByShape.mark10, ByShape.mark220, ByShape.template84, [
       (EN.Certificate.SharedKeys.v17207,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove402),
       (EN.Certificate.SharedKeys.v17601,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove878)]⟩,
     ⟨(blockIndex 10), (blockIndex 221), ByShape.mark10, ByShape.mark221, ByShape.template84, [
       (EN.Certificate.SharedKeys.v17213,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove402),
       (EN.Certificate.SharedKeys.v17606,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove878)]⟩,
     ⟨(blockIndex 10), (blockIndex 222), ByShape.mark10, ByShape.mark222, ByShape.template84, [
       (EN.Certificate.SharedKeys.v17218,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove402),
       (EN.Certificate.SharedKeys.v17610,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove878)]⟩,
     ⟨(blockIndex 10), (blockIndex 223), ByShape.mark10, ByShape.mark223, ByShape.template84, [
       (EN.Certificate.SharedKeys.v17219,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove402),
       (EN.Certificate.SharedKeys.v17611,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove878)]⟩,
     ⟨(blockIndex 10), (blockIndex 224), ByShape.mark10, ByShape.mark224, ByShape.template84, [
       (EN.Certificate.SharedKeys.v17200,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove402),
       (EN.Certificate.SharedKeys.v17595,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove878)]⟩,
     ⟨(blockIndex 10), (blockIndex 225), ByShape.mark10, ByShape.mark225, ByShape.template84, [
       (EN.Certificate.SharedKeys.v17224,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove402),
       (EN.Certificate.SharedKeys.v17615,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove878)]⟩,
     ⟨(blockIndex 10), (blockIndex 226), ByShape.mark10, ByShape.mark226, ByShape.template84, [
       (EN.Certificate.SharedKeys.v17221,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove402),
       (EN.Certificate.SharedKeys.v17612,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove878)]⟩,
     ⟨(blockIndex 10), (blockIndex 227), ByShape.mark10, ByShape.mark227, ByShape.template84, [
       (EN.Certificate.SharedKeys.v17222,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove402),
       (EN.Certificate.SharedKeys.v17613,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove878)]⟩,
     ⟨(blockIndex 10), (blockIndex 228), ByShape.mark10, ByShape.mark228, ByShape.template84, [
       (EN.Certificate.SharedKeys.v17223,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove402),
       (EN.Certificate.SharedKeys.v17614,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove878)]⟩,
     ⟨(blockIndex 10), (blockIndex 246), ByShape.mark10, ByShape.mark246, ByShape.template87, [
       (EN.Certificate.SharedKeys.v17393,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove435),
       (EN.Certificate.SharedKeys.v17625,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove913)]⟩,
     ⟨(blockIndex 10), (blockIndex 248), ByShape.mark10, ByShape.mark248, ByShape.template87, [
       (EN.Certificate.SharedKeys.v17399,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove435),
       (EN.Certificate.SharedKeys.v17630,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove913)]⟩,
     ⟨(blockIndex 10), (blockIndex 249), ByShape.mark10, ByShape.mark249, ByShape.template87, [
       (EN.Certificate.SharedKeys.v17400,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove435),
       (EN.Certificate.SharedKeys.v17631,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove913)]⟩,
     ⟨(blockIndex 10), (blockIndex 250), ByShape.mark10, ByShape.mark250, ByShape.template87, [
       (EN.Certificate.SharedKeys.v17405,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove435),
       (EN.Certificate.SharedKeys.v17634,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove913)]⟩,
     ⟨(blockIndex 10), (blockIndex 251), ByShape.mark10, ByShape.mark251, ByShape.template87, [
       (EN.Certificate.SharedKeys.v17402,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove435),
       (EN.Certificate.SharedKeys.v17628,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove916)]⟩,
     ⟨(blockIndex 10), (blockIndex 253), ByShape.mark10, ByShape.mark253, ByShape.template87, [
       (EN.Certificate.SharedKeys.v17403,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove435),
       (EN.Certificate.SharedKeys.v17632,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove913)]⟩,
     ⟨(blockIndex 10), (blockIndex 254), ByShape.mark10, ByShape.mark254, ByShape.template87, [
       (EN.Certificate.SharedKeys.v17404,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove435),
       (EN.Certificate.SharedKeys.v17633,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove913)]⟩,
     ⟨(blockIndex 10), (blockIndex 255), ByShape.mark10, ByShape.mark255, ByShape.template88, [
       (EN.Certificate.SharedKeys.v17427,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove436),
       (EN.Certificate.SharedKeys.v17642,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove918)]⟩,
     ⟨(blockIndex 10), (blockIndex 257), ByShape.mark10, ByShape.mark257, ByShape.template88, [
       (EN.Certificate.SharedKeys.v17433,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove436),
       (EN.Certificate.SharedKeys.v17647,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove918)]⟩,
     ⟨(blockIndex 10), (blockIndex 258), ByShape.mark10, ByShape.mark258, ByShape.template88, [
       (EN.Certificate.SharedKeys.v17434,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove436),
       (EN.Certificate.SharedKeys.v17648,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove918)]⟩,
     ⟨(blockIndex 10), (blockIndex 259), ByShape.mark10, ByShape.mark259, ByShape.template88, [
       (EN.Certificate.SharedKeys.v17420,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove436),
       (EN.Certificate.SharedKeys.v17638,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove918)]⟩,
     ⟨(blockIndex 10), (blockIndex 260), ByShape.mark10, ByShape.mark260, ByShape.template88, [
       (EN.Certificate.SharedKeys.v17439,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove436),
       (EN.Certificate.SharedKeys.v17651,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove918)]⟩,
     ⟨(blockIndex 10), (blockIndex 261), ByShape.mark10, ByShape.mark261, ByShape.template88, [
       (EN.Certificate.SharedKeys.v17436,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove436),
       (EN.Certificate.SharedKeys.v17645,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove921)]⟩,
     ⟨(blockIndex 10), (blockIndex 263), ByShape.mark10, ByShape.mark263, ByShape.template88, [
       (EN.Certificate.SharedKeys.v17437,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove436),
       (EN.Certificate.SharedKeys.v17649,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove918)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives1088
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives1120


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 10), (blockIndex 264), ByShape.mark10, ByShape.mark264, ByShape.template88, [
      (EN.Certificate.SharedKeys.v17438,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove436),
      (EN.Certificate.SharedKeys.v17650,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove918)]⟩,
     ⟨(blockIndex 13), (blockIndex 13), ByShape.mark13, ByShape.mark13, ByShape.template62, [
       (EN.Certificate.SharedKeys.v15953,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove105),
       (EN.Certificate.SharedKeys.v16205,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove608)]⟩,
     ⟨(blockIndex 13), (blockIndex 14), ByShape.mark13, ByShape.mark14, ByShape.template63, [
       (EN.Certificate.SharedKeys.v03868,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove7)]⟩,
     ⟨(blockIndex 13), (blockIndex 15), ByShape.mark13, ByShape.mark15, ByShape.template62, [
       (EN.Certificate.SharedKeys.v15954,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove103),
       (EN.Certificate.SharedKeys.v16208,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove608)]⟩,
     ⟨(blockIndex 13), (blockIndex 16), ByShape.mark13, ByShape.mark16, ByShape.template64, [
       (EN.Certificate.SharedKeys.v03847,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove7)]⟩,
     ⟨(blockIndex 13), (blockIndex 17), ByShape.mark13, ByShape.mark17, ByShape.template65, [
       (EN.Certificate.SharedKeys.v15977,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove108),
       (EN.Certificate.SharedKeys.v16348,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove610)]⟩,
     ⟨(blockIndex 13), (blockIndex 18), ByShape.mark13, ByShape.mark18, ByShape.template64, [
       (EN.Certificate.SharedKeys.v03846,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove12)]⟩,
     ⟨(blockIndex 13), (blockIndex 19), ByShape.mark13, ByShape.mark19, ByShape.template65, [
       (EN.Certificate.SharedKeys.v15981,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove108),
       (EN.Certificate.SharedKeys.v16355,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove610)]⟩,
     ⟨(blockIndex 13), (blockIndex 20), ByShape.mark13, ByShape.mark20, ByShape.template64, [
       (EN.Certificate.SharedKeys.v03862,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove11)]⟩,
     ⟨(blockIndex 13), (blockIndex 21), ByShape.mark13, ByShape.mark21, ByShape.template65, [
       (EN.Certificate.SharedKeys.v15985,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove107),
       (EN.Certificate.SharedKeys.v16356,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove610)]⟩,
     ⟨(blockIndex 13), (blockIndex 24), ByShape.mark13, ByShape.mark24, ByShape.template64, [
       (EN.Certificate.SharedKeys.v03867,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove12)]⟩,
     ⟨(blockIndex 13), (blockIndex 25), ByShape.mark13, ByShape.mark25, ByShape.template65, [
       (EN.Certificate.SharedKeys.v15986,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove108),
       (EN.Certificate.SharedKeys.v16358,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove610)]⟩,
     ⟨(blockIndex 13), (blockIndex 26), ByShape.mark13, ByShape.mark26, ByShape.template65, [
       (EN.Certificate.SharedKeys.v15987,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove108),
       (EN.Certificate.SharedKeys.v16357,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove610)]⟩,
     ⟨(blockIndex 13), (blockIndex 27), ByShape.mark13, ByShape.mark27, ByShape.template66, [
       (EN.Certificate.SharedKeys.v16003,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove111),
       (EN.Certificate.SharedKeys.v16378,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove611)]⟩,
     ⟨(blockIndex 13), (blockIndex 28), ByShape.mark13, ByShape.mark28, ByShape.template66, [
       (EN.Certificate.SharedKeys.v16007,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove111),
       (EN.Certificate.SharedKeys.v16385,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove611)]⟩,
     ⟨(blockIndex 13), (blockIndex 29), ByShape.mark13, ByShape.mark29, ByShape.template66, [
       (EN.Certificate.SharedKeys.v16011,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove110),
       (EN.Certificate.SharedKeys.v16386,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove611)]⟩,
     ⟨(blockIndex 13), (blockIndex 31), ByShape.mark13, ByShape.mark31, ByShape.template66, [
       (EN.Certificate.SharedKeys.v16007,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove113),
       (EN.Certificate.SharedKeys.v16379,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove612)]⟩,
     ⟨(blockIndex 13), (blockIndex 32), ByShape.mark13, ByShape.mark32, ByShape.template66, [
       (EN.Certificate.SharedKeys.v16012,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove111),
       (EN.Certificate.SharedKeys.v16388,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove611)]⟩,
     ⟨(blockIndex 13), (blockIndex 33), ByShape.mark13, ByShape.mark33, ByShape.template66, [
       (EN.Certificate.SharedKeys.v16012,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove113),
       (EN.Certificate.SharedKeys.v16387,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove611)]⟩,
     ⟨(blockIndex 13), (blockIndex 52), ByShape.mark13, ByShape.mark52, ByShape.template70, [
       (EN.Certificate.SharedKeys.v16154,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove135),
       (EN.Certificate.SharedKeys.v16618,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove631)]⟩,
     ⟨(blockIndex 13), (blockIndex 54), ByShape.mark13, ByShape.mark54, ByShape.template70, [
       (EN.Certificate.SharedKeys.v16159,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove134),
       (EN.Certificate.SharedKeys.v16625,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove631)]⟩,
     ⟨(blockIndex 13), (blockIndex 56), ByShape.mark13, ByShape.mark56, ByShape.template70, [
       (EN.Certificate.SharedKeys.v16160,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove135),
       (EN.Certificate.SharedKeys.v16628,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove631)]⟩,
     ⟨(blockIndex 13), (blockIndex 57), ByShape.mark13, ByShape.mark57, ByShape.template70, [
       (EN.Certificate.SharedKeys.v16161,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove135),
       (EN.Certificate.SharedKeys.v16626,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove631)]⟩,
     ⟨(blockIndex 13), (blockIndex 59), ByShape.mark13, ByShape.mark59, ByShape.template71, [
       (EN.Certificate.SharedKeys.v16168,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove138),
       (EN.Certificate.SharedKeys.v16650,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove632)]⟩,
     ⟨(blockIndex 13), (blockIndex 61), ByShape.mark13, ByShape.mark61, ByShape.template71, [
       (EN.Certificate.SharedKeys.v16172,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove137),
       (EN.Certificate.SharedKeys.v16657,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove632)]⟩,
     ⟨(blockIndex 13), (blockIndex 63), ByShape.mark13, ByShape.mark63, ByShape.template71, [
       (EN.Certificate.SharedKeys.v16168,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove142),
       (EN.Certificate.SharedKeys.v16643,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove632)]⟩,
     ⟨(blockIndex 13), (blockIndex 64), ByShape.mark13, ByShape.mark64, ByShape.template71, [
       (EN.Certificate.SharedKeys.v16173,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove138),
       (EN.Certificate.SharedKeys.v16660,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove632)]⟩,
     ⟨(blockIndex 13), (blockIndex 65), ByShape.mark13, ByShape.mark65, ByShape.template71, [
       (EN.Certificate.SharedKeys.v16173,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove140),
       (EN.Certificate.SharedKeys.v16658,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove632)]⟩,
     ⟨(blockIndex 13), (blockIndex 67), ByShape.mark13, ByShape.mark67, ByShape.template72, [
       (EN.Certificate.SharedKeys.v03844,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 13), (blockIndex 68), ByShape.mark13, ByShape.mark68, ByShape.template73, [
       (EN.Certificate.SharedKeys.v16193,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove156),
       (EN.Certificate.SharedKeys.v16817,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove659)]⟩,
     ⟨(blockIndex 13), (blockIndex 71), ByShape.mark13, ByShape.mark71, ByShape.template72, [
       (EN.Certificate.SharedKeys.v03861,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove7)]⟩,
     ⟨(blockIndex 13), (blockIndex 72), ByShape.mark13, ByShape.mark72, ByShape.template73, [
       (EN.Certificate.SharedKeys.v16188,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove156),
       (EN.Certificate.SharedKeys.v16822,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove658)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives1120
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives1152


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 13), (blockIndex 73), ByShape.mark13, ByShape.mark73, ByShape.template72, [
      (EN.Certificate.SharedKeys.v03860,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 13), (blockIndex 74), ByShape.mark13, ByShape.mark74, ByShape.template73, [
       (EN.Certificate.SharedKeys.v16197,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove155),
       (EN.Certificate.SharedKeys.v16823,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove659)]⟩,
     ⟨(blockIndex 13), (blockIndex 75), ByShape.mark13, ByShape.mark75, ByShape.template72, [
       (EN.Certificate.SharedKeys.v03865,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 13), (blockIndex 76), ByShape.mark13, ByShape.mark76, ByShape.template73, [
       (EN.Certificate.SharedKeys.v16199,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove156),
       (EN.Certificate.SharedKeys.v16826,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove659)]⟩,
     ⟨(blockIndex 13), (blockIndex 77), ByShape.mark13, ByShape.mark77, ByShape.template73, [
       (EN.Certificate.SharedKeys.v16198,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove156),
       (EN.Certificate.SharedKeys.v16825,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove659)]⟩,
     ⟨(blockIndex 13), (blockIndex 78), ByShape.mark13, ByShape.mark78, ByShape.template74, [
       (EN.Certificate.SharedKeys.v16206,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove158),
       (EN.Certificate.SharedKeys.v16842,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove661)]⟩,
     ⟨(blockIndex 13), (blockIndex 80), ByShape.mark13, ByShape.mark80, ByShape.template74, [
       (EN.Certificate.SharedKeys.v16206,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove161),
       (EN.Certificate.SharedKeys.v16847,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove660)]⟩,
     ⟨(blockIndex 13), (blockIndex 81), ByShape.mark13, ByShape.mark81, ByShape.template74, [
       (EN.Certificate.SharedKeys.v16210,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove160),
       (EN.Certificate.SharedKeys.v16848,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove661)]⟩,
     ⟨(blockIndex 13), (blockIndex 82), ByShape.mark13, ByShape.mark82, ByShape.template74, [
       (EN.Certificate.SharedKeys.v16206,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove163),
       (EN.Certificate.SharedKeys.v16836,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove661)]⟩,
     ⟨(blockIndex 13), (blockIndex 83), ByShape.mark13, ByShape.mark83, ByShape.template74, [
       (EN.Certificate.SharedKeys.v16211,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove158),
       (EN.Certificate.SharedKeys.v16851,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove661)]⟩,
     ⟨(blockIndex 13), (blockIndex 84), ByShape.mark13, ByShape.mark84, ByShape.template74, [
       (EN.Certificate.SharedKeys.v16211,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove161),
       (EN.Certificate.SharedKeys.v16850,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove661)]⟩,
     ⟨(blockIndex 13), (blockIndex 85), ByShape.mark13, ByShape.mark85, ByShape.template75, [
       (EN.Certificate.SharedKeys.v16350,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove174),
       (EN.Certificate.SharedKeys.v17168,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove669)]⟩,
     ⟨(blockIndex 13), (blockIndex 86), ByShape.mark13, ByShape.mark86, ByShape.template75, [
       (EN.Certificate.SharedKeys.v16361,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove174),
       (EN.Certificate.SharedKeys.v17174,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove669)]⟩,
     ⟨(blockIndex 13), (blockIndex 87), ByShape.mark13, ByShape.mark87, ByShape.template75, [
       (EN.Certificate.SharedKeys.v16356,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove174),
       (EN.Certificate.SharedKeys.v17180,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove668)]⟩,
     ⟨(blockIndex 13), (blockIndex 88), ByShape.mark13, ByShape.mark88, ByShape.template75, [
       (EN.Certificate.SharedKeys.v16366,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove173),
       (EN.Certificate.SharedKeys.v17181,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove669)]⟩,
     ⟨(blockIndex 13), (blockIndex 89), ByShape.mark13, ByShape.mark89, ByShape.template75, [
       (EN.Certificate.SharedKeys.v16368,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove174),
       (EN.Certificate.SharedKeys.v17185,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove669)]⟩,
     ⟨(blockIndex 13), (blockIndex 90), ByShape.mark13, ByShape.mark90, ByShape.template75, [
       (EN.Certificate.SharedKeys.v16367,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove174),
       (EN.Certificate.SharedKeys.v17182,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove669)]⟩,
     ⟨(blockIndex 13), (blockIndex 91), ByShape.mark13, ByShape.mark91, ByShape.template75, [
       (EN.Certificate.SharedKeys.v16369,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove174),
       (EN.Certificate.SharedKeys.v17184,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove669)]⟩,
     ⟨(blockIndex 13), (blockIndex 92), ByShape.mark13, ByShape.mark92, ByShape.template76, [
       (EN.Certificate.SharedKeys.v16380,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove176),
       (EN.Certificate.SharedKeys.v17207,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove671)]⟩,
     ⟨(blockIndex 13), (blockIndex 93), ByShape.mark13, ByShape.mark93, ByShape.template76, [
       (EN.Certificate.SharedKeys.v16386,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove178),
       (EN.Certificate.SharedKeys.v17213,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove671)]⟩,
     ⟨(blockIndex 13), (blockIndex 94), ByShape.mark13, ByShape.mark94, ByShape.template76, [
       (EN.Certificate.SharedKeys.v16386,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove176),
       (EN.Certificate.SharedKeys.v17219,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove670)]⟩,
     ⟨(blockIndex 13), (blockIndex 95), ByShape.mark13, ByShape.mark95, ByShape.template76, [
       (EN.Certificate.SharedKeys.v16391,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove175),
       (EN.Certificate.SharedKeys.v17220,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove671)]⟩,
     ⟨(blockIndex 13), (blockIndex 96), ByShape.mark13, ByShape.mark96, ByShape.template76, [
       (EN.Certificate.SharedKeys.v16380,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove178),
       (EN.Certificate.SharedKeys.v17200,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove671)]⟩,
     ⟨(blockIndex 13), (blockIndex 97), ByShape.mark13, ByShape.mark97, ByShape.template76, [
       (EN.Certificate.SharedKeys.v16393,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove176),
       (EN.Certificate.SharedKeys.v17224,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove671)]⟩,
     ⟨(blockIndex 13), (blockIndex 98), ByShape.mark13, ByShape.mark98, ByShape.template76, [
       (EN.Certificate.SharedKeys.v16392,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove176),
       (EN.Certificate.SharedKeys.v17221,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove671)]⟩,
     ⟨(blockIndex 13), (blockIndex 99), ByShape.mark13, ByShape.mark99, ByShape.template76, [
       (EN.Certificate.SharedKeys.v16393,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove178),
       (EN.Certificate.SharedKeys.v17223,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove671)]⟩,
     ⟨(blockIndex 13), (blockIndex 115), ByShape.mark13, ByShape.mark115, ByShape.template79, [
       (EN.Certificate.SharedKeys.v16619,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove217),
       (EN.Certificate.SharedKeys.v17393,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove701)]⟩,
     ⟨(blockIndex 13), (blockIndex 117), ByShape.mark13, ByShape.mark117, ByShape.template79, [
       (EN.Certificate.SharedKeys.v16625,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove217),
       (EN.Certificate.SharedKeys.v17400,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove700)]⟩,
     ⟨(blockIndex 13), (blockIndex 118), ByShape.mark13, ByShape.mark118, ByShape.template79, [
       (EN.Certificate.SharedKeys.v16630,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove216),
       (EN.Certificate.SharedKeys.v17401,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove701)]⟩,
     ⟨(blockIndex 13), (blockIndex 119), ByShape.mark13, ByShape.mark119, ByShape.template79, [
       (EN.Certificate.SharedKeys.v16633,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove217),
       (EN.Certificate.SharedKeys.v17405,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove701)]⟩,
     ⟨(blockIndex 13), (blockIndex 120), ByShape.mark13, ByShape.mark120, ByShape.template79, [
       (EN.Certificate.SharedKeys.v16631,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove217),
       (EN.Certificate.SharedKeys.v17402,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove701)]⟩,
     ⟨(blockIndex 13), (blockIndex 122), ByShape.mark13, ByShape.mark122, ByShape.template79, [
       (EN.Certificate.SharedKeys.v16632,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove217),
       (EN.Certificate.SharedKeys.v17404,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove701)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives1152
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives1184


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 13), (blockIndex 123), ByShape.mark13, ByShape.mark123, ByShape.template80, [
      (EN.Certificate.SharedKeys.v16651,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove219),
      (EN.Certificate.SharedKeys.v17427,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove703)]⟩,
     ⟨(blockIndex 13), (blockIndex 125), ByShape.mark13, ByShape.mark125, ByShape.template80, [
       (EN.Certificate.SharedKeys.v16657,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove219),
       (EN.Certificate.SharedKeys.v17434,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove702)]⟩,
     ⟨(blockIndex 13), (blockIndex 126), ByShape.mark13, ByShape.mark126, ByShape.template80, [
       (EN.Certificate.SharedKeys.v16662,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove218),
       (EN.Certificate.SharedKeys.v17435,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove703)]⟩,
     ⟨(blockIndex 13), (blockIndex 127), ByShape.mark13, ByShape.mark127, ByShape.template80, [
       (EN.Certificate.SharedKeys.v16644,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove219),
       (EN.Certificate.SharedKeys.v17420,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove703)]⟩,
     ⟨(blockIndex 13), (blockIndex 128), ByShape.mark13, ByShape.mark128, ByShape.template80, [
       (EN.Certificate.SharedKeys.v16665,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove219),
       (EN.Certificate.SharedKeys.v17439,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove703)]⟩,
     ⟨(blockIndex 13), (blockIndex 129), ByShape.mark13, ByShape.mark129, ByShape.template80, [
       (EN.Certificate.SharedKeys.v16663,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove219),
       (EN.Certificate.SharedKeys.v17436,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove703)]⟩,
     ⟨(blockIndex 13), (blockIndex 131), ByShape.mark13, ByShape.mark131, ByShape.template80, [
       (EN.Certificate.SharedKeys.v16664,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove219),
       (EN.Certificate.SharedKeys.v17438,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove703)]⟩,
     ⟨(blockIndex 13), (blockIndex 197), ByShape.mark13, ByShape.mark197, ByShape.template81, [
       (EN.Certificate.SharedKeys.v16818,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove391),
       (EN.Certificate.SharedKeys.v17485,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove867)]⟩,
     ⟨(blockIndex 13), (blockIndex 199), ByShape.mark13, ByShape.mark199, ByShape.template81, [
       (EN.Certificate.SharedKeys.v16823,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove391),
       (EN.Certificate.SharedKeys.v17489,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove866)]⟩,
     ⟨(blockIndex 13), (blockIndex 201), ByShape.mark13, ByShape.mark201, ByShape.template81, [
       (EN.Certificate.SharedKeys.v16829,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove391),
       (EN.Certificate.SharedKeys.v17492,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove867)]⟩,
     ⟨(blockIndex 13), (blockIndex 202), ByShape.mark13, ByShape.mark202, ByShape.template81, [
       (EN.Certificate.SharedKeys.v16828,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove391),
       (EN.Certificate.SharedKeys.v17491,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove867)]⟩,
     ⟨(blockIndex 13), (blockIndex 204), ByShape.mark13, ByShape.mark204, ByShape.template82, [
       (EN.Certificate.SharedKeys.v16843,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove392),
       (EN.Certificate.SharedKeys.v17504,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove870)]⟩,
     ⟨(blockIndex 13), (blockIndex 206), ByShape.mark13, ByShape.mark206, ByShape.template82, [
       (EN.Certificate.SharedKeys.v16848,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove392),
       (EN.Certificate.SharedKeys.v17508,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove869)]⟩,
     ⟨(blockIndex 13), (blockIndex 208), ByShape.mark13, ByShape.mark208, ByShape.template82, [
       (EN.Certificate.SharedKeys.v16837,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove392),
       (EN.Certificate.SharedKeys.v17499,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove870)]⟩,
     ⟨(blockIndex 13), (blockIndex 209), ByShape.mark13, ByShape.mark209, ByShape.template82, [
       (EN.Certificate.SharedKeys.v16854,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove392),
       (EN.Certificate.SharedKeys.v17511,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove870)]⟩,
     ⟨(blockIndex 13), (blockIndex 210), ByShape.mark13, ByShape.mark210, ByShape.template82, [
       (EN.Certificate.SharedKeys.v16853,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove392),
       (EN.Certificate.SharedKeys.v17510,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove870)]⟩,
     ⟨(blockIndex 13), (blockIndex 212), ByShape.mark13, ByShape.mark212, ByShape.template83, [
       (EN.Certificate.SharedKeys.v17169,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove401),
       (EN.Certificate.SharedKeys.v17570,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove877)]⟩,
     ⟨(blockIndex 13), (blockIndex 213), ByShape.mark13, ByShape.mark213, ByShape.template83, [
       (EN.Certificate.SharedKeys.v17175,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove401),
       (EN.Certificate.SharedKeys.v17575,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove877)]⟩,
     ⟨(blockIndex 13), (blockIndex 214), ByShape.mark13, ByShape.mark214, ByShape.template83, [
       (EN.Certificate.SharedKeys.v17181,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove401),
       (EN.Certificate.SharedKeys.v17580,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove876)]⟩,
     ⟨(blockIndex 13), (blockIndex 216), ByShape.mark13, ByShape.mark216, ByShape.template83, [
       (EN.Certificate.SharedKeys.v17189,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove401),
       (EN.Certificate.SharedKeys.v17584,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove877)]⟩,
     ⟨(blockIndex 13), (blockIndex 217), ByShape.mark13, ByShape.mark217, ByShape.template83, [
       (EN.Certificate.SharedKeys.v17187,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove401),
       (EN.Certificate.SharedKeys.v17581,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove877)]⟩,
     ⟨(blockIndex 13), (blockIndex 218), ByShape.mark13, ByShape.mark218, ByShape.template83, [
       (EN.Certificate.SharedKeys.v17188,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove401),
       (EN.Certificate.SharedKeys.v17583,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove877)]⟩,
     ⟨(blockIndex 13), (blockIndex 220), ByShape.mark13, ByShape.mark220, ByShape.template84, [
       (EN.Certificate.SharedKeys.v17208,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove402),
       (EN.Certificate.SharedKeys.v17601,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove880)]⟩,
     ⟨(blockIndex 13), (blockIndex 221), ByShape.mark13, ByShape.mark221, ByShape.template84, [
       (EN.Certificate.SharedKeys.v17214,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove402),
       (EN.Certificate.SharedKeys.v17606,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove880)]⟩,
     ⟨(blockIndex 13), (blockIndex 222), ByShape.mark13, ByShape.mark222, ByShape.template84, [
       (EN.Certificate.SharedKeys.v17220,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove402),
       (EN.Certificate.SharedKeys.v17611,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove879)]⟩,
     ⟨(blockIndex 13), (blockIndex 224), ByShape.mark13, ByShape.mark224, ByShape.template84, [
       (EN.Certificate.SharedKeys.v17201,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove402),
       (EN.Certificate.SharedKeys.v17595,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove880)]⟩,
     ⟨(blockIndex 13), (blockIndex 225), ByShape.mark13, ByShape.mark225, ByShape.template84, [
       (EN.Certificate.SharedKeys.v17228,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove402),
       (EN.Certificate.SharedKeys.v17615,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove880)]⟩,
     ⟨(blockIndex 13), (blockIndex 226), ByShape.mark13, ByShape.mark226, ByShape.template84, [
       (EN.Certificate.SharedKeys.v17226,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove402),
       (EN.Certificate.SharedKeys.v17612,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove880)]⟩,
     ⟨(blockIndex 13), (blockIndex 227), ByShape.mark13, ByShape.mark227, ByShape.template84, [
       (EN.Certificate.SharedKeys.v17227,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove402),
       (EN.Certificate.SharedKeys.v17614,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove880)]⟩,
     ⟨(blockIndex 13), (blockIndex 246), ByShape.mark13, ByShape.mark246, ByShape.template87, [
       (EN.Certificate.SharedKeys.v17394,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove435),
       (EN.Certificate.SharedKeys.v17625,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove915)]⟩,
     ⟨(blockIndex 13), (blockIndex 248), ByShape.mark13, ByShape.mark248, ByShape.template87, [
       (EN.Certificate.SharedKeys.v17401,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove435),
       (EN.Certificate.SharedKeys.v17631,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove914)]⟩,
     ⟨(blockIndex 13), (blockIndex 250), ByShape.mark13, ByShape.mark250, ByShape.template87, [
       (EN.Certificate.SharedKeys.v17409,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove435),
       (EN.Certificate.SharedKeys.v17634,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove915)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives1184
end
end

section
section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives1216


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 13), (blockIndex 251), ByShape.mark13, ByShape.mark251, ByShape.template87, [
      (EN.Certificate.SharedKeys.v17407,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove435),
      (EN.Certificate.SharedKeys.v17628,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove917)]⟩,
     ⟨(blockIndex 13), (blockIndex 253), ByShape.mark13, ByShape.mark253, ByShape.template87, [
       (EN.Certificate.SharedKeys.v17408,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove435),
       (EN.Certificate.SharedKeys.v17633,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove915)]⟩,
     ⟨(blockIndex 13), (blockIndex 255), ByShape.mark13, ByShape.mark255, ByShape.template88, [
       (EN.Certificate.SharedKeys.v17428,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove436),
       (EN.Certificate.SharedKeys.v17642,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove920)]⟩,
     ⟨(blockIndex 13), (blockIndex 257), ByShape.mark13, ByShape.mark257, ByShape.template88, [
       (EN.Certificate.SharedKeys.v17435,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove436),
       (EN.Certificate.SharedKeys.v17648,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove919)]⟩,
     ⟨(blockIndex 13), (blockIndex 259), ByShape.mark13, ByShape.mark259, ByShape.template88, [
       (EN.Certificate.SharedKeys.v17421,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove436),
       (EN.Certificate.SharedKeys.v17638,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove920)]⟩,
     ⟨(blockIndex 13), (blockIndex 260), ByShape.mark13, ByShape.mark260, ByShape.template88, [
       (EN.Certificate.SharedKeys.v17443,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove436),
       (EN.Certificate.SharedKeys.v17651,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove920)]⟩,
     ⟨(blockIndex 13), (blockIndex 261), ByShape.mark13, ByShape.mark261, ByShape.template88, [
       (EN.Certificate.SharedKeys.v17441,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove436),
       (EN.Certificate.SharedKeys.v17645,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove922)]⟩,
     ⟨(blockIndex 13), (blockIndex 263), ByShape.mark13, ByShape.mark263, ByShape.template88, [
       (EN.Certificate.SharedKeys.v17442,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove436),
       (EN.Certificate.SharedKeys.v17650,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove920)]⟩,
     ⟨(blockIndex 14), (blockIndex 14), ByShape.mark14, ByShape.mark14, ByShape.template35, [
       (EN.Certificate.SharedKeys.v00996,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 14), (blockIndex 15), ByShape.mark14, ByShape.mark15, ByShape.template36, [
       (EN.Certificate.SharedKeys.v03872,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 14), (blockIndex 16), ByShape.mark14, ByShape.mark16, ByShape.template37, [
       (EN.Certificate.SharedKeys.v00939,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 14), (blockIndex 17), ByShape.mark14, ByShape.mark17, ByShape.template38, [
       (EN.Certificate.SharedKeys.v03991,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 14), (blockIndex 18), ByShape.mark14, ByShape.mark18, ByShape.template37, [
       (EN.Certificate.SharedKeys.v00938,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 14), (blockIndex 19), ByShape.mark14, ByShape.mark19, ByShape.template38, [
       (EN.Certificate.SharedKeys.v04016,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 14), (blockIndex 20), ByShape.mark14, ByShape.mark20, ByShape.template37, [
       (EN.Certificate.SharedKeys.v00983,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 14), (blockIndex 21), ByShape.mark14, ByShape.mark21, ByShape.template38, [
       (EN.Certificate.SharedKeys.v04042,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 14), (blockIndex 24), ByShape.mark14, ByShape.mark24, ByShape.template37, [
       (EN.Certificate.SharedKeys.v00995,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 14), (blockIndex 25), ByShape.mark14, ByShape.mark25, ByShape.template38, [
       (EN.Certificate.SharedKeys.v04055,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 14), (blockIndex 26), ByShape.mark14, ByShape.mark26, ByShape.template38, [
       (EN.Certificate.SharedKeys.v04061,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 14), (blockIndex 27), ByShape.mark14, ByShape.mark27, ByShape.template39, [
       (EN.Certificate.SharedKeys.v04149,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove15)]⟩,
     ⟨(blockIndex 14), (blockIndex 28), ByShape.mark14, ByShape.mark28, ByShape.template39, [
       (EN.Certificate.SharedKeys.v04173,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove15)]⟩,
     ⟨(blockIndex 14), (blockIndex 29), ByShape.mark14, ByShape.mark29, ByShape.template39, [
       (EN.Certificate.SharedKeys.v04197,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove15)]⟩,
     ⟨(blockIndex 14), (blockIndex 31), ByShape.mark14, ByShape.mark31, ByShape.template39, [
       (EN.Certificate.SharedKeys.v04179,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove17)]⟩,
     ⟨(blockIndex 14), (blockIndex 32), ByShape.mark14, ByShape.mark32, ByShape.template39, [
       (EN.Certificate.SharedKeys.v04203,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove15)]⟩,
     ⟨(blockIndex 14), (blockIndex 33), ByShape.mark14, ByShape.mark33, ByShape.template39, [
       (EN.Certificate.SharedKeys.v04208,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove15)]⟩,
     ⟨(blockIndex 14), (blockIndex 52), ByShape.mark14, ByShape.mark52, ByShape.template43, [
       (EN.Certificate.SharedKeys.v04583,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 14), (blockIndex 54), ByShape.mark14, ByShape.mark54, ByShape.template43, [
       (EN.Certificate.SharedKeys.v04612,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 14), (blockIndex 56), ByShape.mark14, ByShape.mark56, ByShape.template43, [
       (EN.Certificate.SharedKeys.v04624,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 14), (blockIndex 57), ByShape.mark14, ByShape.mark57, ByShape.template43, [
       (EN.Certificate.SharedKeys.v04630,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 14), (blockIndex 59), ByShape.mark14, ByShape.mark59, ByShape.template44, [
       (EN.Certificate.SharedKeys.v04663,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 14), (blockIndex 61), ByShape.mark14, ByShape.mark61, ByShape.template44, [
       (EN.Certificate.SharedKeys.v04683,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 14), (blockIndex 63), ByShape.mark14, ByShape.mark63, ByShape.template44, [
       (EN.Certificate.SharedKeys.v04668,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove32)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives1216
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives1248


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 14), (blockIndex 64), ByShape.mark14, ByShape.mark64, ByShape.template44, [
      (EN.Certificate.SharedKeys.v04688,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 14), (blockIndex 65), ByShape.mark14, ByShape.mark65, ByShape.template44, [
       (EN.Certificate.SharedKeys.v04693,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 14), (blockIndex 67), ByShape.mark14, ByShape.mark67, ByShape.template45, [
       (EN.Certificate.SharedKeys.v00937,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 14), (blockIndex 68), ByShape.mark14, ByShape.mark68, ByShape.template46, [
       (EN.Certificate.SharedKeys.v04815,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 14), (blockIndex 71), ByShape.mark14, ByShape.mark71, ByShape.template45, [
       (EN.Certificate.SharedKeys.v00982,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 14), (blockIndex 72), ByShape.mark14, ByShape.mark72, ByShape.template46, [
       (EN.Certificate.SharedKeys.v04781,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 14), (blockIndex 73), ByShape.mark14, ByShape.mark73, ByShape.template45, [
       (EN.Certificate.SharedKeys.v00981,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 14), (blockIndex 74), ByShape.mark14, ByShape.mark74, ByShape.template46, [
       (EN.Certificate.SharedKeys.v04833,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 14), (blockIndex 75), ByShape.mark14, ByShape.mark75, ByShape.template45, [
       (EN.Certificate.SharedKeys.v00994,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 14), (blockIndex 76), ByShape.mark14, ByShape.mark76, ByShape.template46, [
       (EN.Certificate.SharedKeys.v04851,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 14), (blockIndex 77), ByShape.mark14, ByShape.mark77, ByShape.template46, [
       (EN.Certificate.SharedKeys.v04845,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 14), (blockIndex 78), ByShape.mark14, ByShape.mark78, ByShape.template47, [
       (EN.Certificate.SharedKeys.v04879,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove38)]⟩,
     ⟨(blockIndex 14), (blockIndex 80), ByShape.mark14, ByShape.mark80, ByShape.template47, [
       (EN.Certificate.SharedKeys.v04885,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 14), (blockIndex 81), ByShape.mark14, ByShape.mark81, ByShape.template47, [
       (EN.Certificate.SharedKeys.v04894,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove38)]⟩,
     ⟨(blockIndex 14), (blockIndex 82), ByShape.mark14, ByShape.mark82, ByShape.template47, [
       (EN.Certificate.SharedKeys.v04885,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove41)]⟩,
     ⟨(blockIndex 14), (blockIndex 83), ByShape.mark14, ByShape.mark83, ByShape.template47, [
       (EN.Certificate.SharedKeys.v04899,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove38)]⟩,
     ⟨(blockIndex 14), (blockIndex 84), ByShape.mark14, ByShape.mark84, ByShape.template47, [
       (EN.Certificate.SharedKeys.v04903,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 14), (blockIndex 85), ByShape.mark14, ByShape.mark85, ByShape.template48, [
       (EN.Certificate.SharedKeys.v05531,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 14), (blockIndex 86), ByShape.mark14, ByShape.mark86, ByShape.template48, [
       (EN.Certificate.SharedKeys.v05608,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 14), (blockIndex 87), ByShape.mark14, ByShape.mark87, ByShape.template48, [
       (EN.Certificate.SharedKeys.v05573,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 14), (blockIndex 88), ByShape.mark14, ByShape.mark88, ByShape.template48, [
       (EN.Certificate.SharedKeys.v05636,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 14), (blockIndex 89), ByShape.mark14, ByShape.mark89, ByShape.template48, [
       (EN.Certificate.SharedKeys.v05671,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 14), (blockIndex 90), ByShape.mark14, ByShape.mark90, ByShape.template48, [
       (EN.Certificate.SharedKeys.v05657,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 14), (blockIndex 91), ByShape.mark14, ByShape.mark91, ByShape.template48, [
       (EN.Certificate.SharedKeys.v05678,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 14), (blockIndex 92), ByShape.mark14, ByShape.mark92, ByShape.template49, [
       (EN.Certificate.SharedKeys.v05732,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 14), (blockIndex 93), ByShape.mark14, ByShape.mark93, ByShape.template49, [
       (EN.Certificate.SharedKeys.v05779,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove48)]⟩,
     ⟨(blockIndex 14), (blockIndex 94), ByShape.mark14, ByShape.mark94, ByShape.template49, [
       (EN.Certificate.SharedKeys.v05772,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 14), (blockIndex 95), ByShape.mark14, ByShape.mark95, ByShape.template49, [
       (EN.Certificate.SharedKeys.v05796,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 14), (blockIndex 96), ByShape.mark14, ByShape.mark96, ByShape.template49, [
       (EN.Certificate.SharedKeys.v05739,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove48)]⟩,
     ⟨(blockIndex 14), (blockIndex 97), ByShape.mark14, ByShape.mark97, ByShape.template49, [
       (EN.Certificate.SharedKeys.v05815,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 14), (blockIndex 98), ByShape.mark14, ByShape.mark98, ByShape.template49, [
       (EN.Certificate.SharedKeys.v05808,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 14), (blockIndex 99), ByShape.mark14, ByShape.mark99, ByShape.template49, [
       (EN.Certificate.SharedKeys.v05820,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove47)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives1248
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives1280


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 14), (blockIndex 115), ByShape.mark14, ByShape.mark115, ByShape.template52, [
      (EN.Certificate.SharedKeys.v06709,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove52)]⟩,
     ⟨(blockIndex 14), (blockIndex 117), ByShape.mark14, ByShape.mark117, ByShape.template52, [
       (EN.Certificate.SharedKeys.v06740,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove52)]⟩,
     ⟨(blockIndex 14), (blockIndex 118), ByShape.mark14, ByShape.mark118, ByShape.template52, [
       (EN.Certificate.SharedKeys.v06765,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove52)]⟩,
     ⟨(blockIndex 14), (blockIndex 119), ByShape.mark14, ByShape.mark119, ByShape.template52, [
       (EN.Certificate.SharedKeys.v06810,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove52)]⟩,
     ⟨(blockIndex 14), (blockIndex 120), ByShape.mark14, ByShape.mark120, ByShape.template52, [
       (EN.Certificate.SharedKeys.v06792,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove52)]⟩,
     ⟨(blockIndex 14), (blockIndex 122), ByShape.mark14, ByShape.mark122, ByShape.template52, [
       (EN.Certificate.SharedKeys.v06804,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove52)]⟩,
     ⟨(blockIndex 14), (blockIndex 123), ByShape.mark14, ByShape.mark123, ByShape.template53, [
       (EN.Certificate.SharedKeys.v06909,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove54)]⟩,
     ⟨(blockIndex 14), (blockIndex 125), ByShape.mark14, ByShape.mark125, ByShape.template53, [
       (EN.Certificate.SharedKeys.v06940,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove54)]⟩,
     ⟨(blockIndex 14), (blockIndex 126), ByShape.mark14, ByShape.mark126, ByShape.template53, [
       (EN.Certificate.SharedKeys.v06965,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove54)]⟩,
     ⟨(blockIndex 14), (blockIndex 127), ByShape.mark14, ByShape.mark127, ByShape.template53, [
       (EN.Certificate.SharedKeys.v06854,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove54)]⟩,
     ⟨(blockIndex 14), (blockIndex 128), ByShape.mark14, ByShape.mark128, ByShape.template53, [
       (EN.Certificate.SharedKeys.v07010,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove54)]⟩,
     ⟨(blockIndex 14), (blockIndex 129), ByShape.mark14, ByShape.mark129, ByShape.template53, [
       (EN.Certificate.SharedKeys.v06992,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove54)]⟩,
     ⟨(blockIndex 14), (blockIndex 131), ByShape.mark14, ByShape.mark131, ByShape.template53, [
       (EN.Certificate.SharedKeys.v07004,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove54)]⟩,
     ⟨(blockIndex 14), (blockIndex 197), ByShape.mark14, ByShape.mark197, ByShape.template54, [
       (EN.Certificate.SharedKeys.v07245,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove75)]⟩,
     ⟨(blockIndex 14), (blockIndex 199), ByShape.mark14, ByShape.mark199, ByShape.template54, [
       (EN.Certificate.SharedKeys.v07274,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove75)]⟩,
     ⟨(blockIndex 14), (blockIndex 201), ByShape.mark14, ByShape.mark201, ByShape.template54, [
       (EN.Certificate.SharedKeys.v07296,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove75)]⟩,
     ⟨(blockIndex 14), (blockIndex 202), ByShape.mark14, ByShape.mark202, ByShape.template54, [
       (EN.Certificate.SharedKeys.v07291,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove75)]⟩,
     ⟨(blockIndex 14), (blockIndex 204), ByShape.mark14, ByShape.mark204, ByShape.template55, [
       (EN.Certificate.SharedKeys.v07355,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove78)]⟩,
     ⟨(blockIndex 14), (blockIndex 206), ByShape.mark14, ByShape.mark206, ByShape.template55, [
       (EN.Certificate.SharedKeys.v07384,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove78)]⟩,
     ⟨(blockIndex 14), (blockIndex 208), ByShape.mark14, ByShape.mark208, ByShape.template55, [
       (EN.Certificate.SharedKeys.v07324,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove78)]⟩,
     ⟨(blockIndex 14), (blockIndex 209), ByShape.mark14, ByShape.mark209, ByShape.template55, [
       (EN.Certificate.SharedKeys.v07406,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove78)]⟩,
     ⟨(blockIndex 14), (blockIndex 210), ByShape.mark14, ByShape.mark210, ByShape.template55, [
       (EN.Certificate.SharedKeys.v07401,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove78)]⟩,
     ⟨(blockIndex 14), (blockIndex 212), ByShape.mark14, ByShape.mark212, ByShape.template56, [
       (EN.Certificate.SharedKeys.v07748,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove81)]⟩,
     ⟨(blockIndex 14), (blockIndex 213), ByShape.mark14, ByShape.mark213, ByShape.template56, [
       (EN.Certificate.SharedKeys.v07780,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove81)]⟩,
     ⟨(blockIndex 14), (blockIndex 214), ByShape.mark14, ByShape.mark214, ByShape.template56, [
       (EN.Certificate.SharedKeys.v07821,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove81)]⟩,
     ⟨(blockIndex 14), (blockIndex 216), ByShape.mark14, ByShape.mark216, ByShape.template56, [
       (EN.Certificate.SharedKeys.v07866,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove81)]⟩,
     ⟨(blockIndex 14), (blockIndex 217), ByShape.mark14, ByShape.mark217, ByShape.template56, [
       (EN.Certificate.SharedKeys.v07840,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove81)]⟩,
     ⟨(blockIndex 14), (blockIndex 218), ByShape.mark14, ByShape.mark218, ByShape.template56, [
       (EN.Certificate.SharedKeys.v07860,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove81)]⟩,
     ⟨(blockIndex 14), (blockIndex 220), ByShape.mark14, ByShape.mark220, ByShape.template57, [
       (EN.Certificate.SharedKeys.v07948,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove83)]⟩,
     ⟨(blockIndex 14), (blockIndex 221), ByShape.mark14, ByShape.mark221, ByShape.template57, [
       (EN.Certificate.SharedKeys.v07980,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove83)]⟩,
     ⟨(blockIndex 14), (blockIndex 222), ByShape.mark14, ByShape.mark222, ByShape.template57, [
       (EN.Certificate.SharedKeys.v08021,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove83)]⟩,
     ⟨(blockIndex 14), (blockIndex 224), ByShape.mark14, ByShape.mark224, ByShape.template57, [
       (EN.Certificate.SharedKeys.v07910,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove83)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives1280
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives1312


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 14), (blockIndex 225), ByShape.mark14, ByShape.mark225, ByShape.template57, [
      (EN.Certificate.SharedKeys.v08066,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove83)]⟩,
     ⟨(blockIndex 14), (blockIndex 226), ByShape.mark14, ByShape.mark226, ByShape.template57, [
       (EN.Certificate.SharedKeys.v08040,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove83)]⟩,
     ⟨(blockIndex 14), (blockIndex 227), ByShape.mark14, ByShape.mark227, ByShape.template57, [
       (EN.Certificate.SharedKeys.v08060,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove83)]⟩,
     ⟨(blockIndex 14), (blockIndex 246), ByShape.mark14, ByShape.mark246, ByShape.template60, [
       (EN.Certificate.SharedKeys.v08106,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove89)]⟩,
     ⟨(blockIndex 14), (blockIndex 248), ByShape.mark14, ByShape.mark248, ByShape.template60, [
       (EN.Certificate.SharedKeys.v08132,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove89)]⟩,
     ⟨(blockIndex 14), (blockIndex 250), ByShape.mark14, ByShape.mark250, ByShape.template60, [
       (EN.Certificate.SharedKeys.v08136,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove92)]⟩,
     ⟨(blockIndex 14), (blockIndex 251), ByShape.mark14, ByShape.mark251, ByShape.template60, [
       (EN.Certificate.SharedKeys.v08105,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove92)]⟩,
     ⟨(blockIndex 14), (blockIndex 253), ByShape.mark14, ByShape.mark253, ByShape.template60, [
       (EN.Certificate.SharedKeys.v08131,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove92)]⟩,
     ⟨(blockIndex 14), (blockIndex 255), ByShape.mark14, ByShape.mark255, ByShape.template61, [
       (EN.Certificate.SharedKeys.v08196,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove95)]⟩,
     ⟨(blockIndex 14), (blockIndex 257), ByShape.mark14, ByShape.mark257, ByShape.template61, [
       (EN.Certificate.SharedKeys.v08222,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove95)]⟩,
     ⟨(blockIndex 14), (blockIndex 259), ByShape.mark14, ByShape.mark259, ByShape.template61, [
       (EN.Certificate.SharedKeys.v08156,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove98)]⟩,
     ⟨(blockIndex 14), (blockIndex 260), ByShape.mark14, ByShape.mark260, ByShape.template61, [
       (EN.Certificate.SharedKeys.v08226,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove98)]⟩,
     ⟨(blockIndex 14), (blockIndex 261), ByShape.mark14, ByShape.mark261, ByShape.template61, [
       (EN.Certificate.SharedKeys.v08195,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove98)]⟩,
     ⟨(blockIndex 14), (blockIndex 263), ByShape.mark14, ByShape.mark263, ByShape.template61, [
       (EN.Certificate.SharedKeys.v08221,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove98)]⟩,
     ⟨(blockIndex 15), (blockIndex 15), ByShape.mark15, ByShape.mark15, ByShape.template62, [
       (EN.Certificate.SharedKeys.v15955,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove101),
       (EN.Certificate.SharedKeys.v16212,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove606)]⟩,
     ⟨(blockIndex 15), (blockIndex 16), ByShape.mark15, ByShape.mark16, ByShape.template64, [
       (EN.Certificate.SharedKeys.v03852,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 15), (blockIndex 17), ByShape.mark15, ByShape.mark17, ByShape.template65, [
       (EN.Certificate.SharedKeys.v15978,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove106),
       (EN.Certificate.SharedKeys.v16352,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove610)]⟩,
     ⟨(blockIndex 15), (blockIndex 18), ByShape.mark15, ByShape.mark18, ByShape.template64, [
       (EN.Certificate.SharedKeys.v03851,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove10)]⟩,
     ⟨(blockIndex 15), (blockIndex 19), ByShape.mark15, ByShape.mark19, ByShape.template65, [
       (EN.Certificate.SharedKeys.v15982,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove106),
       (EN.Certificate.SharedKeys.v16363,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove610)]⟩,
     ⟨(blockIndex 15), (blockIndex 20), ByShape.mark15, ByShape.mark20, ByShape.template64, [
       (EN.Certificate.SharedKeys.v03867,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove10)]⟩,
     ⟨(blockIndex 15), (blockIndex 21), ByShape.mark15, ByShape.mark21, ByShape.template65, [
       (EN.Certificate.SharedKeys.v15986,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove106),
       (EN.Certificate.SharedKeys.v16368,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove610)]⟩,
     ⟨(blockIndex 15), (blockIndex 24), ByShape.mark15, ByShape.mark24, ByShape.template64, [
       (EN.Certificate.SharedKeys.v03871,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove10)]⟩,
     ⟨(blockIndex 15), (blockIndex 25), ByShape.mark15, ByShape.mark25, ByShape.template65, [
       (EN.Certificate.SharedKeys.v15988,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove106),
       (EN.Certificate.SharedKeys.v16373,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove610)]⟩,
     ⟨(blockIndex 15), (blockIndex 26), ByShape.mark15, ByShape.mark26, ByShape.template65, [
       (EN.Certificate.SharedKeys.v15989,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove106),
       (EN.Certificate.SharedKeys.v16371,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove610)]⟩,
     ⟨(blockIndex 15), (blockIndex 27), ByShape.mark15, ByShape.mark27, ByShape.template66, [
       (EN.Certificate.SharedKeys.v16004,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove109),
       (EN.Certificate.SharedKeys.v16382,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove611)]⟩,
     ⟨(blockIndex 15), (blockIndex 28), ByShape.mark15, ByShape.mark28, ByShape.template66, [
       (EN.Certificate.SharedKeys.v16008,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove109),
       (EN.Certificate.SharedKeys.v16389,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove612)]⟩,
     ⟨(blockIndex 15), (blockIndex 29), ByShape.mark15, ByShape.mark29, ByShape.template66, [
       (EN.Certificate.SharedKeys.v16012,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove109),
       (EN.Certificate.SharedKeys.v16393,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove611)]⟩,
     ⟨(blockIndex 15), (blockIndex 31), ByShape.mark15, ByShape.mark31, ByShape.template66, [
       (EN.Certificate.SharedKeys.v16009,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove112),
       (EN.Certificate.SharedKeys.v16383,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove612)]⟩,
     ⟨(blockIndex 15), (blockIndex 32), ByShape.mark15, ByShape.mark32, ByShape.template66, [
       (EN.Certificate.SharedKeys.v16013,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove109),
       (EN.Certificate.SharedKeys.v16396,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove611)]⟩,
     ⟨(blockIndex 15), (blockIndex 33), ByShape.mark15, ByShape.mark33, ByShape.template66, [
       (EN.Certificate.SharedKeys.v16014,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove109),
       (EN.Certificate.SharedKeys.v16395,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove611)]⟩,
     ⟨(blockIndex 15), (blockIndex 52), ByShape.mark15, ByShape.mark52, ByShape.template70, [
       (EN.Certificate.SharedKeys.v16155,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove133),
       (EN.Certificate.SharedKeys.v16623,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove631)]⟩,
     ⟨(blockIndex 15), (blockIndex 54), ByShape.mark15, ByShape.mark54, ByShape.template70, [
       (EN.Certificate.SharedKeys.v16160,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove133),
       (EN.Certificate.SharedKeys.v16633,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove631)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives1312
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives1344


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 15), (blockIndex 56), ByShape.mark15, ByShape.mark56, ByShape.template70, [
      (EN.Certificate.SharedKeys.v16162,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove133),
      (EN.Certificate.SharedKeys.v16640,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove631)]⟩,
     ⟨(blockIndex 15), (blockIndex 57), ByShape.mark15, ByShape.mark57, ByShape.template70, [
       (EN.Certificate.SharedKeys.v16163,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove133),
       (EN.Certificate.SharedKeys.v16637,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove631)]⟩,
     ⟨(blockIndex 15), (blockIndex 59), ByShape.mark15, ByShape.mark59, ByShape.template71, [
       (EN.Certificate.SharedKeys.v16169,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove136),
       (EN.Certificate.SharedKeys.v16655,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove632)]⟩,
     ⟨(blockIndex 15), (blockIndex 61), ByShape.mark15, ByShape.mark61, ByShape.template71, [
       (EN.Certificate.SharedKeys.v16173,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove136),
       (EN.Certificate.SharedKeys.v16665,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove632)]⟩,
     ⟨(blockIndex 15), (blockIndex 63), ByShape.mark15, ByShape.mark63, ByShape.template71, [
       (EN.Certificate.SharedKeys.v16170,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove141),
       (EN.Certificate.SharedKeys.v16647,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove632)]⟩,
     ⟨(blockIndex 15), (blockIndex 64), ByShape.mark15, ByShape.mark64, ByShape.template71, [
       (EN.Certificate.SharedKeys.v16174,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove136),
       (EN.Certificate.SharedKeys.v16672,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove632)]⟩,
     ⟨(blockIndex 15), (blockIndex 65), ByShape.mark15, ByShape.mark65, ByShape.template71, [
       (EN.Certificate.SharedKeys.v16175,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove136),
       (EN.Certificate.SharedKeys.v16669,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove632)]⟩,
     ⟨(blockIndex 15), (blockIndex 67), ByShape.mark15, ByShape.mark67, ByShape.template72, [
       (EN.Certificate.SharedKeys.v03850,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 15), (blockIndex 68), ByShape.mark15, ByShape.mark68, ByShape.template73, [
       (EN.Certificate.SharedKeys.v16195,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove155),
       (EN.Certificate.SharedKeys.v16820,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove658)]⟩,
     ⟨(blockIndex 15), (blockIndex 71), ByShape.mark15, ByShape.mark71, ByShape.template72, [
       (EN.Certificate.SharedKeys.v03866,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 15), (blockIndex 72), ByShape.mark15, ByShape.mark72, ByShape.template73, [
       (EN.Certificate.SharedKeys.v16190,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove155),
       (EN.Certificate.SharedKeys.v16826,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove658)]⟩,
     ⟨(blockIndex 15), (blockIndex 73), ByShape.mark15, ByShape.mark73, ByShape.template72, [
       (EN.Certificate.SharedKeys.v03865,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 15), (blockIndex 74), ByShape.mark15, ByShape.mark74, ByShape.template73, [
       (EN.Certificate.SharedKeys.v16199,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove155),
       (EN.Certificate.SharedKeys.v16829,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove658)]⟩,
     ⟨(blockIndex 15), (blockIndex 75), ByShape.mark15, ByShape.mark75, ByShape.template72, [
       (EN.Certificate.SharedKeys.v03870,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 15), (blockIndex 76), ByShape.mark15, ByShape.mark76, ByShape.template73, [
       (EN.Certificate.SharedKeys.v16202,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove155),
       (EN.Certificate.SharedKeys.v16833,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove658)]⟩,
     ⟨(blockIndex 15), (blockIndex 77), ByShape.mark15, ByShape.mark77, ByShape.template73, [
       (EN.Certificate.SharedKeys.v16201,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove155),
       (EN.Certificate.SharedKeys.v16832,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove658)]⟩,
     ⟨(blockIndex 15), (blockIndex 78), ByShape.mark15, ByShape.mark78, ByShape.template74, [
       (EN.Certificate.SharedKeys.v16207,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove157),
       (EN.Certificate.SharedKeys.v16845,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove660)]⟩,
     ⟨(blockIndex 15), (blockIndex 80), ByShape.mark15, ByShape.mark80, ByShape.template74, [
       (EN.Certificate.SharedKeys.v16208,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove160),
       (EN.Certificate.SharedKeys.v16851,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove660)]⟩,
     ⟨(blockIndex 15), (blockIndex 81), ByShape.mark15, ByShape.mark81, ByShape.template74, [
       (EN.Certificate.SharedKeys.v16211,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove157),
       (EN.Certificate.SharedKeys.v16854,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove660)]⟩,
     ⟨(blockIndex 15), (blockIndex 82), ByShape.mark15, ByShape.mark82, ByShape.template74, [
       (EN.Certificate.SharedKeys.v16208,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove162),
       (EN.Certificate.SharedKeys.v16839,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove660)]⟩,
     ⟨(blockIndex 15), (blockIndex 83), ByShape.mark15, ByShape.mark83, ByShape.template74, [
       (EN.Certificate.SharedKeys.v16212,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove157),
       (EN.Certificate.SharedKeys.v16858,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove660)]⟩,
     ⟨(blockIndex 15), (blockIndex 84), ByShape.mark15, ByShape.mark84, ByShape.template74, [
       (EN.Certificate.SharedKeys.v16213,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove160),
       (EN.Certificate.SharedKeys.v16857,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove660)]⟩,
     ⟨(blockIndex 15), (blockIndex 85), ByShape.mark15, ByShape.mark85, ByShape.template75, [
       (EN.Certificate.SharedKeys.v16352,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove173),
       (EN.Certificate.SharedKeys.v17172,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove668)]⟩,
     ⟨(blockIndex 15), (blockIndex 86), ByShape.mark15, ByShape.mark86, ByShape.template75, [
       (EN.Certificate.SharedKeys.v16363,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove173),
       (EN.Certificate.SharedKeys.v17178,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove668)]⟩,
     ⟨(blockIndex 15), (blockIndex 87), ByShape.mark15, ByShape.mark87, ByShape.template75, [
       (EN.Certificate.SharedKeys.v16358,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove173),
       (EN.Certificate.SharedKeys.v17185,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove668)]⟩,
     ⟨(blockIndex 15), (blockIndex 88), ByShape.mark15, ByShape.mark88, ByShape.template75, [
       (EN.Certificate.SharedKeys.v16368,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove173),
       (EN.Certificate.SharedKeys.v17189,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove668)]⟩,
     ⟨(blockIndex 15), (blockIndex 89), ByShape.mark15, ByShape.mark89, ByShape.template75, [
       (EN.Certificate.SharedKeys.v16373,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove173),
       (EN.Certificate.SharedKeys.v17196,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove668)]⟩,
     ⟨(blockIndex 15), (blockIndex 90), ByShape.mark15, ByShape.mark90, ByShape.template75, [
       (EN.Certificate.SharedKeys.v16371,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove173),
       (EN.Certificate.SharedKeys.v17192,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove668)]⟩,
     ⟨(blockIndex 15), (blockIndex 91), ByShape.mark15, ByShape.mark91, ByShape.template75, [
       (EN.Certificate.SharedKeys.v16374,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove173),
       (EN.Certificate.SharedKeys.v17195,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove668)]⟩,
     ⟨(blockIndex 15), (blockIndex 92), ByShape.mark15, ByShape.mark92, ByShape.template76, [
       (EN.Certificate.SharedKeys.v16382,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove175),
       (EN.Certificate.SharedKeys.v17211,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove670)]⟩,
     ⟨(blockIndex 15), (blockIndex 93), ByShape.mark15, ByShape.mark93, ByShape.template76, [
       (EN.Certificate.SharedKeys.v16389,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove177),
       (EN.Certificate.SharedKeys.v17217,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove670)]⟩,
     ⟨(blockIndex 15), (blockIndex 94), ByShape.mark15, ByShape.mark94, ByShape.template76, [
       (EN.Certificate.SharedKeys.v16388,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove175),
       (EN.Certificate.SharedKeys.v17224,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove670)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives1344
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives1376


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 15), (blockIndex 95), ByShape.mark15, ByShape.mark95, ByShape.template76, [
      (EN.Certificate.SharedKeys.v16393,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove175),
      (EN.Certificate.SharedKeys.v17228,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove670)]⟩,
     ⟨(blockIndex 15), (blockIndex 96), ByShape.mark15, ByShape.mark96, ByShape.template76, [
       (EN.Certificate.SharedKeys.v16383,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove177),
       (EN.Certificate.SharedKeys.v17204,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove670)]⟩,
     ⟨(blockIndex 15), (blockIndex 97), ByShape.mark15, ByShape.mark97, ByShape.template76, [
       (EN.Certificate.SharedKeys.v16396,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove175),
       (EN.Certificate.SharedKeys.v17235,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove670)]⟩,
     ⟨(blockIndex 15), (blockIndex 98), ByShape.mark15, ByShape.mark98, ByShape.template76, [
       (EN.Certificate.SharedKeys.v16395,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove175),
       (EN.Certificate.SharedKeys.v17231,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove670)]⟩,
     ⟨(blockIndex 15), (blockIndex 99), ByShape.mark15, ByShape.mark99, ByShape.template76, [
       (EN.Certificate.SharedKeys.v16397,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove175),
       (EN.Certificate.SharedKeys.v17234,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove670)]⟩,
     ⟨(blockIndex 15), (blockIndex 115), ByShape.mark15, ByShape.mark115, ByShape.template79, [
       (EN.Certificate.SharedKeys.v16623,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove216),
       (EN.Certificate.SharedKeys.v17398,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove700)]⟩,
     ⟨(blockIndex 15), (blockIndex 117), ByShape.mark15, ByShape.mark117, ByShape.template79, [
       (EN.Certificate.SharedKeys.v16628,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove216),
       (EN.Certificate.SharedKeys.v17405,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove700)]⟩,
     ⟨(blockIndex 15), (blockIndex 118), ByShape.mark15, ByShape.mark118, ByShape.template79, [
       (EN.Certificate.SharedKeys.v16633,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove216),
       (EN.Certificate.SharedKeys.v17409,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove700)]⟩,
     ⟨(blockIndex 15), (blockIndex 119), ByShape.mark15, ByShape.mark119, ByShape.template79, [
       (EN.Certificate.SharedKeys.v16640,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove216),
       (EN.Certificate.SharedKeys.v17417,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove700)]⟩,
     ⟨(blockIndex 15), (blockIndex 120), ByShape.mark15, ByShape.mark120, ByShape.template79, [
       (EN.Certificate.SharedKeys.v16637,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove216),
       (EN.Certificate.SharedKeys.v17413,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove700)]⟩,
     ⟨(blockIndex 15), (blockIndex 122), ByShape.mark15, ByShape.mark122, ByShape.template79, [
       (EN.Certificate.SharedKeys.v16639,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove216),
       (EN.Certificate.SharedKeys.v17416,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove700)]⟩,
     ⟨(blockIndex 15), (blockIndex 123), ByShape.mark15, ByShape.mark123, ByShape.template80, [
       (EN.Certificate.SharedKeys.v16655,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove218),
       (EN.Certificate.SharedKeys.v17432,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove702)]⟩,
     ⟨(blockIndex 15), (blockIndex 125), ByShape.mark15, ByShape.mark125, ByShape.template80, [
       (EN.Certificate.SharedKeys.v16660,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove218),
       (EN.Certificate.SharedKeys.v17439,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove702)]⟩,
     ⟨(blockIndex 15), (blockIndex 126), ByShape.mark15, ByShape.mark126, ByShape.template80, [
       (EN.Certificate.SharedKeys.v16665,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove218),
       (EN.Certificate.SharedKeys.v17443,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove702)]⟩,
     ⟨(blockIndex 15), (blockIndex 127), ByShape.mark15, ByShape.mark127, ByShape.template80, [
       (EN.Certificate.SharedKeys.v16647,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove218),
       (EN.Certificate.SharedKeys.v17424,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove702)]⟩,
     ⟨(blockIndex 15), (blockIndex 128), ByShape.mark15, ByShape.mark128, ByShape.template80, [
       (EN.Certificate.SharedKeys.v16672,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove218),
       (EN.Certificate.SharedKeys.v17451,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove702)]⟩,
     ⟨(blockIndex 15), (blockIndex 129), ByShape.mark15, ByShape.mark129, ByShape.template80, [
       (EN.Certificate.SharedKeys.v16669,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove218),
       (EN.Certificate.SharedKeys.v17447,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove702)]⟩,
     ⟨(blockIndex 15), (blockIndex 131), ByShape.mark15, ByShape.mark131, ByShape.template80, [
       (EN.Certificate.SharedKeys.v16671,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove218),
       (EN.Certificate.SharedKeys.v17450,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove702)]⟩,
     ⟨(blockIndex 15), (blockIndex 197), ByShape.mark15, ByShape.mark197, ByShape.template81, [
       (EN.Certificate.SharedKeys.v16820,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove391),
       (EN.Certificate.SharedKeys.v17487,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove865)]⟩,
     ⟨(blockIndex 15), (blockIndex 199), ByShape.mark15, ByShape.mark199, ByShape.template81, [
       (EN.Certificate.SharedKeys.v16826,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove391),
       (EN.Certificate.SharedKeys.v17492,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove865)]⟩,
     ⟨(blockIndex 15), (blockIndex 201), ByShape.mark15, ByShape.mark201, ByShape.template81, [
       (EN.Certificate.SharedKeys.v16833,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove391),
       (EN.Certificate.SharedKeys.v17496,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove865)]⟩,
     ⟨(blockIndex 15), (blockIndex 202), ByShape.mark15, ByShape.mark202, ByShape.template81, [
       (EN.Certificate.SharedKeys.v16832,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove391),
       (EN.Certificate.SharedKeys.v17495,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove865)]⟩,
     ⟨(blockIndex 15), (blockIndex 204), ByShape.mark15, ByShape.mark204, ByShape.template82, [
       (EN.Certificate.SharedKeys.v16845,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove392),
       (EN.Certificate.SharedKeys.v17506,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove868)]⟩,
     ⟨(blockIndex 15), (blockIndex 206), ByShape.mark15, ByShape.mark206, ByShape.template82, [
       (EN.Certificate.SharedKeys.v16851,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove392),
       (EN.Certificate.SharedKeys.v17511,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove868)]⟩,
     ⟨(blockIndex 15), (blockIndex 208), ByShape.mark15, ByShape.mark208, ByShape.template82, [
       (EN.Certificate.SharedKeys.v16839,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove392),
       (EN.Certificate.SharedKeys.v17501,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove868)]⟩,
     ⟨(blockIndex 15), (blockIndex 209), ByShape.mark15, ByShape.mark209, ByShape.template82, [
       (EN.Certificate.SharedKeys.v16858,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove392),
       (EN.Certificate.SharedKeys.v17515,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove868)]⟩,
     ⟨(blockIndex 15), (blockIndex 210), ByShape.mark15, ByShape.mark210, ByShape.template82, [
       (EN.Certificate.SharedKeys.v16857,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove392),
       (EN.Certificate.SharedKeys.v17514,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove868)]⟩,
     ⟨(blockIndex 15), (blockIndex 212), ByShape.mark15, ByShape.mark212, ByShape.template83, [
       (EN.Certificate.SharedKeys.v17172,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove401),
       (EN.Certificate.SharedKeys.v17573,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove875)]⟩,
     ⟨(blockIndex 15), (blockIndex 213), ByShape.mark15, ByShape.mark213, ByShape.template83, [
       (EN.Certificate.SharedKeys.v17178,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove401),
       (EN.Certificate.SharedKeys.v17578,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove875)]⟩,
     ⟨(blockIndex 15), (blockIndex 214), ByShape.mark15, ByShape.mark214, ByShape.template83, [
       (EN.Certificate.SharedKeys.v17185,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove401),
       (EN.Certificate.SharedKeys.v17584,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove875)]⟩,
     ⟨(blockIndex 15), (blockIndex 216), ByShape.mark15, ByShape.mark216, ByShape.template83, [
       (EN.Certificate.SharedKeys.v17196,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove401),
       (EN.Certificate.SharedKeys.v17591,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove875)]⟩,
     ⟨(blockIndex 15), (blockIndex 217), ByShape.mark15, ByShape.mark217, ByShape.template83, [
       (EN.Certificate.SharedKeys.v17192,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove401),
       (EN.Certificate.SharedKeys.v17587,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove875)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives1376
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives1408


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 15), (blockIndex 218), ByShape.mark15, ByShape.mark218, ByShape.template83, [
      (EN.Certificate.SharedKeys.v17195,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove401),
      (EN.Certificate.SharedKeys.v17590,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove875)]⟩,
     ⟨(blockIndex 15), (blockIndex 220), ByShape.mark15, ByShape.mark220, ByShape.template84, [
       (EN.Certificate.SharedKeys.v17211,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove402),
       (EN.Certificate.SharedKeys.v17604,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove878)]⟩,
     ⟨(blockIndex 15), (blockIndex 221), ByShape.mark15, ByShape.mark221, ByShape.template84, [
       (EN.Certificate.SharedKeys.v17217,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove402),
       (EN.Certificate.SharedKeys.v17609,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove878)]⟩,
     ⟨(blockIndex 15), (blockIndex 222), ByShape.mark15, ByShape.mark222, ByShape.template84, [
       (EN.Certificate.SharedKeys.v17224,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove402),
       (EN.Certificate.SharedKeys.v17615,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove878)]⟩,
     ⟨(blockIndex 15), (blockIndex 224), ByShape.mark15, ByShape.mark224, ByShape.template84, [
       (EN.Certificate.SharedKeys.v17204,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove402),
       (EN.Certificate.SharedKeys.v17598,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove878)]⟩,
     ⟨(blockIndex 15), (blockIndex 225), ByShape.mark15, ByShape.mark225, ByShape.template84, [
       (EN.Certificate.SharedKeys.v17235,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove402),
       (EN.Certificate.SharedKeys.v17622,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove878)]⟩,
     ⟨(blockIndex 15), (blockIndex 226), ByShape.mark15, ByShape.mark226, ByShape.template84, [
       (EN.Certificate.SharedKeys.v17231,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove402),
       (EN.Certificate.SharedKeys.v17618,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove878)]⟩,
     ⟨(blockIndex 15), (blockIndex 227), ByShape.mark15, ByShape.mark227, ByShape.template84, [
       (EN.Certificate.SharedKeys.v17234,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove402),
       (EN.Certificate.SharedKeys.v17621,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove878)]⟩,
     ⟨(blockIndex 15), (blockIndex 246), ByShape.mark15, ByShape.mark246, ByShape.template87, [
       (EN.Certificate.SharedKeys.v17398,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove435),
       (EN.Certificate.SharedKeys.v17629,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove913)]⟩,
     ⟨(blockIndex 15), (blockIndex 248), ByShape.mark15, ByShape.mark248, ByShape.template87, [
       (EN.Certificate.SharedKeys.v17405,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove435),
       (EN.Certificate.SharedKeys.v17634,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove913)]⟩,
     ⟨(blockIndex 15), (blockIndex 250), ByShape.mark15, ByShape.mark250, ByShape.template87, [
       (EN.Certificate.SharedKeys.v17417,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove435),
       (EN.Certificate.SharedKeys.v17635,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove913)]⟩,
     ⟨(blockIndex 15), (blockIndex 251), ByShape.mark15, ByShape.mark251, ByShape.template87, [
       (EN.Certificate.SharedKeys.v17413,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove435),
       (EN.Certificate.SharedKeys.v17629,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove916)]⟩,
     ⟨(blockIndex 15), (blockIndex 253), ByShape.mark15, ByShape.mark253, ByShape.template87, [
       (EN.Certificate.SharedKeys.v17416,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove435),
       (EN.Certificate.SharedKeys.v17634,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove916)]⟩,
     ⟨(blockIndex 15), (blockIndex 255), ByShape.mark15, ByShape.mark255, ByShape.template88, [
       (EN.Certificate.SharedKeys.v17432,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove436),
       (EN.Certificate.SharedKeys.v17646,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove918)]⟩,
     ⟨(blockIndex 15), (blockIndex 257), ByShape.mark15, ByShape.mark257, ByShape.template88, [
       (EN.Certificate.SharedKeys.v17439,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove436),
       (EN.Certificate.SharedKeys.v17651,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove918)]⟩,
     ⟨(blockIndex 15), (blockIndex 259), ByShape.mark15, ByShape.mark259, ByShape.template88, [
       (EN.Certificate.SharedKeys.v17424,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove436),
       (EN.Certificate.SharedKeys.v17639,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove918)]⟩,
     ⟨(blockIndex 15), (blockIndex 260), ByShape.mark15, ByShape.mark260, ByShape.template88, [
       (EN.Certificate.SharedKeys.v17451,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove436),
       (EN.Certificate.SharedKeys.v17652,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove918)]⟩,
     ⟨(blockIndex 15), (blockIndex 261), ByShape.mark15, ByShape.mark261, ByShape.template88, [
       (EN.Certificate.SharedKeys.v17447,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove436),
       (EN.Certificate.SharedKeys.v17646,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove921)]⟩,
     ⟨(blockIndex 15), (blockIndex 263), ByShape.mark15, ByShape.mark263, ByShape.template88, [
       (EN.Certificate.SharedKeys.v17450,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove436),
       (EN.Certificate.SharedKeys.v17651,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove921)]⟩,
     ⟨(blockIndex 16), (blockIndex 16), ByShape.mark16, ByShape.mark16, ByShape.template121, [
       (EN.Certificate.SharedKeys.v00886,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 16), (blockIndex 17), ByShape.mark16, ByShape.mark17, ByShape.template122, [
       (EN.Certificate.SharedKeys.v03971,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 16), (blockIndex 18), ByShape.mark16, ByShape.mark18, ByShape.template121, [
       (EN.Certificate.SharedKeys.v00898,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 16), (blockIndex 19), ByShape.mark16, ByShape.mark19, ByShape.template122, [
       (EN.Certificate.SharedKeys.v03977,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 16), (blockIndex 20), ByShape.mark16, ByShape.mark20, ByShape.template121, [
       (EN.Certificate.SharedKeys.v00918,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 16), (blockIndex 21), ByShape.mark16, ByShape.mark21, ByShape.template122, [
       (EN.Certificate.SharedKeys.v03984,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 16), (blockIndex 24), ByShape.mark16, ByShape.mark24, ByShape.template121, [
       (EN.Certificate.SharedKeys.v00935,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 16), (blockIndex 25), ByShape.mark16, ByShape.mark25, ByShape.template122, [
       (EN.Certificate.SharedKeys.v03990,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 16), (blockIndex 26), ByShape.mark16, ByShape.mark26, ByShape.template122, [
       (EN.Certificate.SharedKeys.v03996,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 16), (blockIndex 27), ByShape.mark16, ByShape.mark27, ByShape.template123, [
       (EN.Certificate.SharedKeys.v04130,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove15)]⟩,
     ⟨(blockIndex 16), (blockIndex 28), ByShape.mark16, ByShape.mark28, ByShape.template123, [
       (EN.Certificate.SharedKeys.v04136,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove15)]⟩,
     ⟨(blockIndex 16), (blockIndex 29), ByShape.mark16, ByShape.mark29, ByShape.template123, [
       (EN.Certificate.SharedKeys.v04142,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove15)]⟩,
     ⟨(blockIndex 16), (blockIndex 31), ByShape.mark16, ByShape.mark31, ByShape.template123, [
       (EN.Certificate.SharedKeys.v04136,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove17)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives1408
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives1440


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 16), (blockIndex 32), ByShape.mark16, ByShape.mark32, ByShape.template123, [
      (EN.Certificate.SharedKeys.v04148,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove15)]⟩,
     ⟨(blockIndex 16), (blockIndex 33), ByShape.mark16, ByShape.mark33, ByShape.template123, [
       (EN.Certificate.SharedKeys.v04148,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove17)]⟩,
     ⟨(blockIndex 16), (blockIndex 34), ByShape.mark16, ByShape.mark34, ByShape.template124, [
       (EN.Certificate.SharedKeys.v00885,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 16), (blockIndex 35), ByShape.mark16, ByShape.mark35, ByShape.template125, [
       (EN.Certificate.SharedKeys.v04001,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 16), (blockIndex 36), ByShape.mark16, ByShape.mark36, ByShape.template124, [
       (EN.Certificate.SharedKeys.v00899,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 16), (blockIndex 37), ByShape.mark16, ByShape.mark37, ByShape.template125, [
       (EN.Certificate.SharedKeys.v03976,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 16), (blockIndex 38), ByShape.mark16, ByShape.mark38, ByShape.template124, [
       (EN.Certificate.SharedKeys.v00917,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 16), (blockIndex 39), ByShape.mark16, ByShape.mark39, ByShape.template125, [
       (EN.Certificate.SharedKeys.v04008,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 16), (blockIndex 42), ByShape.mark16, ByShape.mark42, ByShape.template124, [
       (EN.Certificate.SharedKeys.v00934,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 16), (blockIndex 43), ByShape.mark16, ByShape.mark43, ByShape.template125, [
       (EN.Certificate.SharedKeys.v04014,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 16), (blockIndex 44), ByShape.mark16, ByShape.mark44, ByShape.template125, [
       (EN.Certificate.SharedKeys.v04020,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 16), (blockIndex 45), ByShape.mark16, ByShape.mark45, ByShape.template126, [
       (EN.Certificate.SharedKeys.v04153,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 16), (blockIndex 46), ByShape.mark16, ByShape.mark46, ByShape.template126, [
       (EN.Certificate.SharedKeys.v04135,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 16), (blockIndex 47), ByShape.mark16, ByShape.mark47, ByShape.template126, [
       (EN.Certificate.SharedKeys.v04165,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 16), (blockIndex 49), ByShape.mark16, ByShape.mark49, ByShape.template126, [
       (EN.Certificate.SharedKeys.v04158,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 16), (blockIndex 50), ByShape.mark16, ByShape.mark50, ByShape.template126, [
       (EN.Certificate.SharedKeys.v04171,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 16), (blockIndex 51), ByShape.mark16, ByShape.mark51, ByShape.template126, [
       (EN.Certificate.SharedKeys.v04177,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 16), (blockIndex 52), ByShape.mark16, ByShape.mark52, ByShape.template127, [
       (EN.Certificate.SharedKeys.v04564,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 16), (blockIndex 53), ByShape.mark16, ByShape.mark53, ByShape.template127, [
       (EN.Certificate.SharedKeys.v04569,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 16), (blockIndex 54), ByShape.mark16, ByShape.mark54, ByShape.template127, [
       (EN.Certificate.SharedKeys.v04576,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 16), (blockIndex 56), ByShape.mark16, ByShape.mark56, ByShape.template127, [
       (EN.Certificate.SharedKeys.v04582,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 16), (blockIndex 57), ByShape.mark16, ByShape.mark57, ByShape.template127, [
       (EN.Certificate.SharedKeys.v04588,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 16), (blockIndex 58), ByShape.mark16, ByShape.mark58, ByShape.template127, [
       (EN.Certificate.SharedKeys.v04594,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 16), (blockIndex 59), ByShape.mark16, ByShape.mark59, ByShape.template128, [
       (EN.Certificate.SharedKeys.v04645,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 16), (blockIndex 60), ByShape.mark16, ByShape.mark60, ByShape.template128, [
       (EN.Certificate.SharedKeys.v04650,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 16), (blockIndex 61), ByShape.mark16, ByShape.mark61, ByShape.template128, [
       (EN.Certificate.SharedKeys.v04656,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 16), (blockIndex 63), ByShape.mark16, ByShape.mark63, ByShape.template128, [
       (EN.Certificate.SharedKeys.v04650,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 16), (blockIndex 64), ByShape.mark16, ByShape.mark64, ByShape.template128, [
       (EN.Certificate.SharedKeys.v04662,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 16), (blockIndex 65), ByShape.mark16, ByShape.mark65, ByShape.template128, [
       (EN.Certificate.SharedKeys.v04662,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 16), (blockIndex 66), ByShape.mark16, ByShape.mark66, ByShape.template128, [
       (EN.Certificate.SharedKeys.v04667,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 16), (blockIndex 67), ByShape.mark16, ByShape.mark67, ByShape.template129, [
       (EN.Certificate.SharedKeys.v00884,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 16), (blockIndex 68), ByShape.mark16, ByShape.mark68, ByShape.template130, [
       (EN.Certificate.SharedKeys.v04786,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove36)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives1440
end
end

section
section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives1472


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 16), (blockIndex 69), ByShape.mark16, ByShape.mark69, ByShape.template129, [
      (EN.Certificate.SharedKeys.v00897,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove3)]⟩,
     ⟨(blockIndex 16), (blockIndex 70), ByShape.mark16, ByShape.mark70, ByShape.template130, [
       (EN.Certificate.SharedKeys.v04792,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 16), (blockIndex 71), ByShape.mark16, ByShape.mark71, ByShape.template129, [
       (EN.Certificate.SharedKeys.v00916,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 16), (blockIndex 72), ByShape.mark16, ByShape.mark72, ByShape.template130, [
       (EN.Certificate.SharedKeys.v04761,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 16), (blockIndex 73), ByShape.mark16, ByShape.mark73, ByShape.template129, [
       (EN.Certificate.SharedKeys.v00915,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 16), (blockIndex 74), ByShape.mark16, ByShape.mark74, ByShape.template130, [
       (EN.Certificate.SharedKeys.v04799,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 16), (blockIndex 75), ByShape.mark16, ByShape.mark75, ByShape.template129, [
       (EN.Certificate.SharedKeys.v00933,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 16), (blockIndex 76), ByShape.mark16, ByShape.mark76, ByShape.template130, [
       (EN.Certificate.SharedKeys.v04813,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 16), (blockIndex 77), ByShape.mark16, ByShape.mark77, ByShape.template130, [
       (EN.Certificate.SharedKeys.v04806,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 16), (blockIndex 78), ByShape.mark16, ByShape.mark78, ByShape.template131, [
       (EN.Certificate.SharedKeys.v04856,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove38)]⟩,
     ⟨(blockIndex 16), (blockIndex 79), ByShape.mark16, ByShape.mark79, ByShape.template131, [
       (EN.Certificate.SharedKeys.v04865,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 16), (blockIndex 80), ByShape.mark16, ByShape.mark80, ByShape.template131, [
       (EN.Certificate.SharedKeys.v04861,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 16), (blockIndex 81), ByShape.mark16, ByShape.mark81, ByShape.template131, [
       (EN.Certificate.SharedKeys.v04872,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove38)]⟩,
     ⟨(blockIndex 16), (blockIndex 82), ByShape.mark16, ByShape.mark82, ByShape.template131, [
       (EN.Certificate.SharedKeys.v04861,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove41)]⟩,
     ⟨(blockIndex 16), (blockIndex 83), ByShape.mark16, ByShape.mark83, ByShape.template131, [
       (EN.Certificate.SharedKeys.v04878,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove38)]⟩,
     ⟨(blockIndex 16), (blockIndex 84), ByShape.mark16, ByShape.mark84, ByShape.template131, [
       (EN.Certificate.SharedKeys.v04884,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove38)]⟩,
     ⟨(blockIndex 16), (blockIndex 85), ByShape.mark16, ByShape.mark85, ByShape.template132, [
       (EN.Certificate.SharedKeys.v05495,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 16), (blockIndex 86), ByShape.mark16, ByShape.mark86, ByShape.template132, [
       (EN.Certificate.SharedKeys.v05509,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 16), (blockIndex 87), ByShape.mark16, ByShape.mark87, ByShape.template132, [
       (EN.Certificate.SharedKeys.v05502,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 16), (blockIndex 88), ByShape.mark16, ByShape.mark88, ByShape.template132, [
       (EN.Certificate.SharedKeys.v05516,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 16), (blockIndex 89), ByShape.mark16, ByShape.mark89, ByShape.template132, [
       (EN.Certificate.SharedKeys.v05530,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 16), (blockIndex 90), ByShape.mark16, ByShape.mark90, ByShape.template132, [
       (EN.Certificate.SharedKeys.v05523,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 16), (blockIndex 91), ByShape.mark16, ByShape.mark91, ByShape.template132, [
       (EN.Certificate.SharedKeys.v05537,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 16), (blockIndex 92), ByShape.mark16, ByShape.mark92, ByShape.template133, [
       (EN.Certificate.SharedKeys.v05691,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 16), (blockIndex 93), ByShape.mark16, ByShape.mark93, ByShape.template133, [
       (EN.Certificate.SharedKeys.v05710,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 16), (blockIndex 94), ByShape.mark16, ByShape.mark94, ByShape.template133, [
       (EN.Certificate.SharedKeys.v05703,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 16), (blockIndex 95), ByShape.mark16, ByShape.mark95, ByShape.template133, [
       (EN.Certificate.SharedKeys.v05717,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 16), (blockIndex 96), ByShape.mark16, ByShape.mark96, ByShape.template133, [
       (EN.Certificate.SharedKeys.v05696,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove48)]⟩,
     ⟨(blockIndex 16), (blockIndex 97), ByShape.mark16, ByShape.mark97, ByShape.template133, [
       (EN.Certificate.SharedKeys.v05731,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 16), (blockIndex 98), ByShape.mark16, ByShape.mark98, ByShape.template133, [
       (EN.Certificate.SharedKeys.v05724,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 16), (blockIndex 99), ByShape.mark16, ByShape.mark99, ByShape.template133, [
       (EN.Certificate.SharedKeys.v05738,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 16), (blockIndex 100), ByShape.mark16, ByShape.mark100, ByShape.template134, [
       (EN.Certificate.SharedKeys.v05583,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove49)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives1472
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives1504


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 16), (blockIndex 101), ByShape.mark16, ByShape.mark101, ByShape.template134, [
      (EN.Certificate.SharedKeys.v05506,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove49)]⟩,
     ⟨(blockIndex 16), (blockIndex 102), ByShape.mark16, ByShape.mark102, ByShape.template134, [
       (EN.Certificate.SharedKeys.v05548,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove49)]⟩,
     ⟨(blockIndex 16), (blockIndex 103), ByShape.mark16, ByShape.mark103, ByShape.template134, [
       (EN.Certificate.SharedKeys.v05590,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove49)]⟩,
     ⟨(blockIndex 16), (blockIndex 104), ByShape.mark16, ByShape.mark104, ByShape.template134, [
       (EN.Certificate.SharedKeys.v05604,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove49)]⟩,
     ⟨(blockIndex 16), (blockIndex 105), ByShape.mark16, ByShape.mark105, ByShape.template134, [
       (EN.Certificate.SharedKeys.v05597,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove49)]⟩,
     ⟨(blockIndex 16), (blockIndex 106), ByShape.mark16, ByShape.mark106, ByShape.template134, [
       (EN.Certificate.SharedKeys.v05611,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove49)]⟩,
     ⟨(blockIndex 16), (blockIndex 107), ByShape.mark16, ByShape.mark107, ByShape.template135, [
       (EN.Certificate.SharedKeys.v05743,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove50)]⟩,
     ⟨(blockIndex 16), (blockIndex 108), ByShape.mark16, ByShape.mark108, ByShape.template135, [
       (EN.Certificate.SharedKeys.v05707,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove51)]⟩,
     ⟨(blockIndex 16), (blockIndex 109), ByShape.mark16, ByShape.mark109, ByShape.template135, [
       (EN.Certificate.SharedKeys.v05749,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove51)]⟩,
     ⟨(blockIndex 16), (blockIndex 110), ByShape.mark16, ByShape.mark110, ByShape.template135, [
       (EN.Certificate.SharedKeys.v05755,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove50)]⟩,
     ⟨(blockIndex 16), (blockIndex 111), ByShape.mark16, ByShape.mark111, ByShape.template135, [
       (EN.Certificate.SharedKeys.v05701,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove50)]⟩,
     ⟨(blockIndex 16), (blockIndex 112), ByShape.mark16, ByShape.mark112, ByShape.template135, [
       (EN.Certificate.SharedKeys.v05776,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove50)]⟩,
     ⟨(blockIndex 16), (blockIndex 113), ByShape.mark16, ByShape.mark113, ByShape.template135, [
       (EN.Certificate.SharedKeys.v05762,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove50)]⟩,
     ⟨(blockIndex 16), (blockIndex 114), ByShape.mark16, ByShape.mark114, ByShape.template135, [
       (EN.Certificate.SharedKeys.v05769,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove50)]⟩,
     ⟨(blockIndex 16), (blockIndex 115), ByShape.mark16, ByShape.mark115, ByShape.template136, [
       (EN.Certificate.SharedKeys.v06659,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove52)]⟩,
     ⟨(blockIndex 16), (blockIndex 116), ByShape.mark16, ByShape.mark116, ByShape.template136, [
       (EN.Certificate.SharedKeys.v06665,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove53)]⟩,
     ⟨(blockIndex 16), (blockIndex 117), ByShape.mark16, ByShape.mark117, ByShape.template136, [
       (EN.Certificate.SharedKeys.v06672,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove52)]⟩,
     ⟨(blockIndex 16), (blockIndex 118), ByShape.mark16, ByShape.mark118, ByShape.template136, [
       (EN.Certificate.SharedKeys.v06679,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove52)]⟩,
     ⟨(blockIndex 16), (blockIndex 119), ByShape.mark16, ByShape.mark119, ByShape.template136, [
       (EN.Certificate.SharedKeys.v06707,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove52)]⟩,
     ⟨(blockIndex 16), (blockIndex 120), ByShape.mark16, ByShape.mark120, ByShape.template136, [
       (EN.Certificate.SharedKeys.v06686,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove52)]⟩,
     ⟨(blockIndex 16), (blockIndex 121), ByShape.mark16, ByShape.mark121, ByShape.template136, [
       (EN.Certificate.SharedKeys.v06693,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove52)]⟩,
     ⟨(blockIndex 16), (blockIndex 122), ByShape.mark16, ByShape.mark122, ByShape.template136, [
       (EN.Certificate.SharedKeys.v06700,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove52)]⟩,
     ⟨(blockIndex 16), (blockIndex 123), ByShape.mark16, ByShape.mark123, ByShape.template137, [
       (EN.Certificate.SharedKeys.v06859,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove54)]⟩,
     ⟨(blockIndex 16), (blockIndex 124), ByShape.mark16, ByShape.mark124, ByShape.template137, [
       (EN.Certificate.SharedKeys.v06865,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove55)]⟩,
     ⟨(blockIndex 16), (blockIndex 125), ByShape.mark16, ByShape.mark125, ByShape.template137, [
       (EN.Certificate.SharedKeys.v06872,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove54)]⟩,
     ⟨(blockIndex 16), (blockIndex 126), ByShape.mark16, ByShape.mark126, ByShape.template137, [
       (EN.Certificate.SharedKeys.v06879,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove54)]⟩,
     ⟨(blockIndex 16), (blockIndex 127), ByShape.mark16, ByShape.mark127, ByShape.template137, [
       (EN.Certificate.SharedKeys.v06821,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove54)]⟩,
     ⟨(blockIndex 16), (blockIndex 128), ByShape.mark16, ByShape.mark128, ByShape.template137, [
       (EN.Certificate.SharedKeys.v06907,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove54)]⟩,
     ⟨(blockIndex 16), (blockIndex 129), ByShape.mark16, ByShape.mark129, ByShape.template137, [
       (EN.Certificate.SharedKeys.v06886,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove54)]⟩,
     ⟨(blockIndex 16), (blockIndex 130), ByShape.mark16, ByShape.mark130, ByShape.template137, [
       (EN.Certificate.SharedKeys.v06893,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove54)]⟩,
     ⟨(blockIndex 16), (blockIndex 131), ByShape.mark16, ByShape.mark131, ByShape.template137, [
       (EN.Certificate.SharedKeys.v06900,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove54)]⟩,
     ⟨(blockIndex 16), (blockIndex 197), ByShape.mark16, ByShape.mark197, ByShape.template138, [
       (EN.Certificate.SharedKeys.v07218,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove75)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives1504
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives1536


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 16), (blockIndex 198), ByShape.mark16, ByShape.mark198, ByShape.template138, [
      (EN.Certificate.SharedKeys.v07223,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove77)]⟩,
     ⟨(blockIndex 16), (blockIndex 199), ByShape.mark16, ByShape.mark199, ByShape.template138, [
       (EN.Certificate.SharedKeys.v07230,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove75)]⟩,
     ⟨(blockIndex 16), (blockIndex 201), ByShape.mark16, ByShape.mark201, ByShape.template138, [
       (EN.Certificate.SharedKeys.v07243,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove75)]⟩,
     ⟨(blockIndex 16), (blockIndex 202), ByShape.mark16, ByShape.mark202, ByShape.template138, [
       (EN.Certificate.SharedKeys.v07237,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove75)]⟩,
     ⟨(blockIndex 16), (blockIndex 204), ByShape.mark16, ByShape.mark204, ByShape.template139, [
       (EN.Certificate.SharedKeys.v07328,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove78)]⟩,
     ⟨(blockIndex 16), (blockIndex 205), ByShape.mark16, ByShape.mark205, ByShape.template139, [
       (EN.Certificate.SharedKeys.v07333,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove80)]⟩,
     ⟨(blockIndex 16), (blockIndex 206), ByShape.mark16, ByShape.mark206, ByShape.template139, [
       (EN.Certificate.SharedKeys.v07340,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove78)]⟩,
     ⟨(blockIndex 16), (blockIndex 208), ByShape.mark16, ByShape.mark208, ByShape.template139, [
       (EN.Certificate.SharedKeys.v07305,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove78)]⟩,
     ⟨(blockIndex 16), (blockIndex 209), ByShape.mark16, ByShape.mark209, ByShape.template139, [
       (EN.Certificate.SharedKeys.v07353,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove78)]⟩,
     ⟨(blockIndex 16), (blockIndex 210), ByShape.mark16, ByShape.mark210, ByShape.template139, [
       (EN.Certificate.SharedKeys.v07347,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove78)]⟩,
     ⟨(blockIndex 16), (blockIndex 212), ByShape.mark16, ByShape.mark212, ByShape.template140, [
       (EN.Certificate.SharedKeys.v07714,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove81)]⟩,
     ⟨(blockIndex 16), (blockIndex 213), ByShape.mark16, ByShape.mark213, ByShape.template140, [
       (EN.Certificate.SharedKeys.v07720,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove81)]⟩,
     ⟨(blockIndex 16), (blockIndex 214), ByShape.mark16, ByShape.mark214, ByShape.template140, [
       (EN.Certificate.SharedKeys.v07727,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove81)]⟩,
     ⟨(blockIndex 16), (blockIndex 216), ByShape.mark16, ByShape.mark216, ByShape.template140, [
       (EN.Certificate.SharedKeys.v07746,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove81)]⟩,
     ⟨(blockIndex 16), (blockIndex 217), ByShape.mark16, ByShape.mark217, ByShape.template140, [
       (EN.Certificate.SharedKeys.v07733,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove81)]⟩,
     ⟨(blockIndex 16), (blockIndex 218), ByShape.mark16, ByShape.mark218, ByShape.template140, [
       (EN.Certificate.SharedKeys.v07740,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove81)]⟩,
     ⟨(blockIndex 16), (blockIndex 220), ByShape.mark16, ByShape.mark220, ByShape.template141, [
       (EN.Certificate.SharedKeys.v07914,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove83)]⟩,
     ⟨(blockIndex 16), (blockIndex 221), ByShape.mark16, ByShape.mark221, ByShape.template141, [
       (EN.Certificate.SharedKeys.v07920,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove83)]⟩,
     ⟨(blockIndex 16), (blockIndex 222), ByShape.mark16, ByShape.mark222, ByShape.template141, [
       (EN.Certificate.SharedKeys.v07927,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove83)]⟩,
     ⟨(blockIndex 16), (blockIndex 224), ByShape.mark16, ByShape.mark224, ByShape.template141, [
       (EN.Certificate.SharedKeys.v07876,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove83)]⟩,
     ⟨(blockIndex 16), (blockIndex 225), ByShape.mark16, ByShape.mark225, ByShape.template141, [
       (EN.Certificate.SharedKeys.v07946,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove83)]⟩,
     ⟨(blockIndex 16), (blockIndex 226), ByShape.mark16, ByShape.mark226, ByShape.template141, [
       (EN.Certificate.SharedKeys.v07933,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove83)]⟩,
     ⟨(blockIndex 16), (blockIndex 227), ByShape.mark16, ByShape.mark227, ByShape.template141, [
       (EN.Certificate.SharedKeys.v07940,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove83)]⟩,
     ⟨(blockIndex 16), (blockIndex 229), ByShape.mark16, ByShape.mark229, ByShape.template142, [
       (EN.Certificate.SharedKeys.v07751,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove85)]⟩,
     ⟨(blockIndex 16), (blockIndex 230), ByShape.mark16, ByShape.mark230, ByShape.template142, [
       (EN.Certificate.SharedKeys.v07719,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove85)]⟩,
     ⟨(blockIndex 16), (blockIndex 231), ByShape.mark16, ByShape.mark231, ByShape.template142, [
       (EN.Certificate.SharedKeys.v07758,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove85)]⟩,
     ⟨(blockIndex 16), (blockIndex 233), ByShape.mark16, ByShape.mark233, ByShape.template142, [
       (EN.Certificate.SharedKeys.v07777,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove85)]⟩,
     ⟨(blockIndex 16), (blockIndex 234), ByShape.mark16, ByShape.mark234, ByShape.template142, [
       (EN.Certificate.SharedKeys.v07764,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove85)]⟩,
     ⟨(blockIndex 16), (blockIndex 235), ByShape.mark16, ByShape.mark235, ByShape.template142, [
       (EN.Certificate.SharedKeys.v07771,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove85)]⟩,
     ⟨(blockIndex 16), (blockIndex 237), ByShape.mark16, ByShape.mark237, ByShape.template143, [
       (EN.Certificate.SharedKeys.v07951,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove87)]⟩,
     ⟨(blockIndex 16), (blockIndex 238), ByShape.mark16, ByShape.mark238, ByShape.template143, [
       (EN.Certificate.SharedKeys.v07919,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove87)]⟩,
     ⟨(blockIndex 16), (blockIndex 239), ByShape.mark16, ByShape.mark239, ByShape.template143, [
       (EN.Certificate.SharedKeys.v07958,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove87)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives1536
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives1568


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 16), (blockIndex 241), ByShape.mark16, ByShape.mark241, ByShape.template143, [
      (EN.Certificate.SharedKeys.v07881,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove87)]⟩,
     ⟨(blockIndex 16), (blockIndex 242), ByShape.mark16, ByShape.mark242, ByShape.template143, [
       (EN.Certificate.SharedKeys.v07977,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove87)]⟩,
     ⟨(blockIndex 16), (blockIndex 243), ByShape.mark16, ByShape.mark243, ByShape.template143, [
       (EN.Certificate.SharedKeys.v07964,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove87)]⟩,
     ⟨(blockIndex 16), (blockIndex 244), ByShape.mark16, ByShape.mark244, ByShape.template143, [
       (EN.Certificate.SharedKeys.v07971,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove87)]⟩,
     ⟨(blockIndex 16), (blockIndex 246), ByShape.mark16, ByShape.mark246, ByShape.template144, [
       (EN.Certificate.SharedKeys.v08070,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove89)]⟩,
     ⟨(blockIndex 16), (blockIndex 247), ByShape.mark16, ByShape.mark247, ByShape.template144, [
       (EN.Certificate.SharedKeys.v08075,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove91)]⟩,
     ⟨(blockIndex 16), (blockIndex 248), ByShape.mark16, ByShape.mark248, ByShape.template144, [
       (EN.Certificate.SharedKeys.v08082,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove89)]⟩,
     ⟨(blockIndex 16), (blockIndex 250), ByShape.mark16, ByShape.mark250, ByShape.template144, [
       (EN.Certificate.SharedKeys.v08104,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove89)]⟩,
     ⟨(blockIndex 16), (blockIndex 251), ByShape.mark16, ByShape.mark251, ByShape.template144, [
       (EN.Certificate.SharedKeys.v08088,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove89)]⟩,
     ⟨(blockIndex 16), (blockIndex 252), ByShape.mark16, ByShape.mark252, ByShape.template144, [
       (EN.Certificate.SharedKeys.v08092,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove94)]⟩,
     ⟨(blockIndex 16), (blockIndex 253), ByShape.mark16, ByShape.mark253, ByShape.template144, [
       (EN.Certificate.SharedKeys.v08098,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove89)]⟩,
     ⟨(blockIndex 16), (blockIndex 255), ByShape.mark16, ByShape.mark255, ByShape.template145, [
       (EN.Certificate.SharedKeys.v08160,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove95)]⟩,
     ⟨(blockIndex 16), (blockIndex 256), ByShape.mark16, ByShape.mark256, ByShape.template145, [
       (EN.Certificate.SharedKeys.v08165,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove97)]⟩,
     ⟨(blockIndex 16), (blockIndex 257), ByShape.mark16, ByShape.mark257, ByShape.template145, [
       (EN.Certificate.SharedKeys.v08172,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove95)]⟩,
     ⟨(blockIndex 16), (blockIndex 259), ByShape.mark16, ByShape.mark259, ByShape.template145, [
       (EN.Certificate.SharedKeys.v08144,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove95)]⟩,
     ⟨(blockIndex 16), (blockIndex 260), ByShape.mark16, ByShape.mark260, ByShape.template145, [
       (EN.Certificate.SharedKeys.v08194,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove95)]⟩,
     ⟨(blockIndex 16), (blockIndex 261), ByShape.mark16, ByShape.mark261, ByShape.template145, [
       (EN.Certificate.SharedKeys.v08178,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove95)]⟩,
     ⟨(blockIndex 16), (blockIndex 262), ByShape.mark16, ByShape.mark262, ByShape.template145, [
       (EN.Certificate.SharedKeys.v08182,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove100)]⟩,
     ⟨(blockIndex 16), (blockIndex 263), ByShape.mark16, ByShape.mark263, ByShape.template145, [
       (EN.Certificate.SharedKeys.v08188,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove95)]⟩,
     ⟨(blockIndex 17), (blockIndex 17), ByShape.mark17, ByShape.mark17, ByShape.template146, [
       (EN.Certificate.SharedKeys.v16022,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove114),
       (EN.Certificate.SharedKeys.v16527,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove613)]⟩,
     ⟨(blockIndex 17), (blockIndex 18), ByShape.mark17, ByShape.mark18, ByShape.template147, [
       (EN.Certificate.SharedKeys.v03977,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 17), (blockIndex 19), ByShape.mark17, ByShape.mark19, ByShape.template146, [
       (EN.Certificate.SharedKeys.v16023,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove114),
       (EN.Certificate.SharedKeys.v16528,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove613)]⟩,
     ⟨(blockIndex 17), (blockIndex 20), ByShape.mark17, ByShape.mark20, ByShape.template147, [
       (EN.Certificate.SharedKeys.v03984,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 17), (blockIndex 21), ByShape.mark17, ByShape.mark21, ByShape.template146, [
       (EN.Certificate.SharedKeys.v16024,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove114),
       (EN.Certificate.SharedKeys.v16529,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove613)]⟩,
     ⟨(blockIndex 17), (blockIndex 24), ByShape.mark17, ByShape.mark24, ByShape.template147, [
       (EN.Certificate.SharedKeys.v03990,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 17), (blockIndex 25), ByShape.mark17, ByShape.mark25, ByShape.template146, [
       (EN.Certificate.SharedKeys.v16023,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove116),
       (EN.Certificate.SharedKeys.v16531,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove613)]⟩,
     ⟨(blockIndex 17), (blockIndex 26), ByShape.mark17, ByShape.mark26, ByShape.template146, [
       (EN.Certificate.SharedKeys.v16024,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove117),
       (EN.Certificate.SharedKeys.v16530,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove614)]⟩,
     ⟨(blockIndex 17), (blockIndex 27), ByShape.mark17, ByShape.mark27, ByShape.template148, [
       (EN.Certificate.SharedKeys.v16046,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove118),
       (EN.Certificate.SharedKeys.v16579,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove615)]⟩,
     ⟨(blockIndex 17), (blockIndex 28), ByShape.mark17, ByShape.mark28, ByShape.template148, [
       (EN.Certificate.SharedKeys.v16047,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove118),
       (EN.Certificate.SharedKeys.v16581,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove615)]⟩,
     ⟨(blockIndex 17), (blockIndex 29), ByShape.mark17, ByShape.mark29, ByShape.template148, [
       (EN.Certificate.SharedKeys.v16048,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove118),
       (EN.Certificate.SharedKeys.v16582,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove615)]⟩,
     ⟨(blockIndex 17), (blockIndex 31), ByShape.mark17, ByShape.mark31, ByShape.template148, [
       (EN.Certificate.SharedKeys.v16047,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove119),
       (EN.Certificate.SharedKeys.v16580,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove615)]⟩,
     ⟨(blockIndex 17), (blockIndex 32), ByShape.mark17, ByShape.mark32, ByShape.template148, [
       (EN.Certificate.SharedKeys.v16049,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove118),
       (EN.Certificate.SharedKeys.v16585,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove615)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives1568
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives1600


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 17), (blockIndex 33), ByShape.mark17, ByShape.mark33, ByShape.template148, [
      (EN.Certificate.SharedKeys.v16049,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove119),
      (EN.Certificate.SharedKeys.v16583,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove615)]⟩,
     ⟨(blockIndex 17), (blockIndex 34), ByShape.mark17, ByShape.mark34, ByShape.template149, [
       (EN.Certificate.SharedKeys.v03970,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 17), (blockIndex 35), ByShape.mark17, ByShape.mark35, ByShape.template150, [
       (EN.Certificate.SharedKeys.v16230,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove128),
       (EN.Certificate.SharedKeys.v17679,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove621)]⟩,
     ⟨(blockIndex 17), (blockIndex 37), ByShape.mark17, ByShape.mark37, ByShape.template150, [
       (EN.Certificate.SharedKeys.v16231,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove128),
       (EN.Certificate.SharedKeys.v17680,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove621)]⟩,
     ⟨(blockIndex 17), (blockIndex 38), ByShape.mark17, ByShape.mark38, ByShape.template149, [
       (EN.Certificate.SharedKeys.v03983,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 17), (blockIndex 39), ByShape.mark17, ByShape.mark39, ByShape.template150, [
       (EN.Certificate.SharedKeys.v16232,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove128),
       (EN.Certificate.SharedKeys.v17681,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove621)]⟩,
     ⟨(blockIndex 17), (blockIndex 42), ByShape.mark17, ByShape.mark42, ByShape.template149, [
       (EN.Certificate.SharedKeys.v03989,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 17), (blockIndex 43), ByShape.mark17, ByShape.mark43, ByShape.template150, [
       (EN.Certificate.SharedKeys.v16233,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove128),
       (EN.Certificate.SharedKeys.v17682,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove621)]⟩,
     ⟨(blockIndex 17), (blockIndex 44), ByShape.mark17, ByShape.mark44, ByShape.template150, [
       (EN.Certificate.SharedKeys.v16235,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove128),
       (EN.Certificate.SharedKeys.v17684,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove621)]⟩,
     ⟨(blockIndex 17), (blockIndex 45), ByShape.mark17, ByShape.mark45, ByShape.template151, [
       (EN.Certificate.SharedKeys.v16304,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove130),
       (EN.Certificate.SharedKeys.v17698,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove623)]⟩,
     ⟨(blockIndex 17), (blockIndex 46), ByShape.mark17, ByShape.mark46, ByShape.template151, [
       (EN.Certificate.SharedKeys.v16305,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove130),
       (EN.Certificate.SharedKeys.v17700,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove623)]⟩,
     ⟨(blockIndex 17), (blockIndex 47), ByShape.mark17, ByShape.mark47, ByShape.template151, [
       (EN.Certificate.SharedKeys.v16307,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove130),
       (EN.Certificate.SharedKeys.v17701,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove623)]⟩,
     ⟨(blockIndex 17), (blockIndex 49), ByShape.mark17, ByShape.mark49, ByShape.template151, [
       (EN.Certificate.SharedKeys.v16306,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove130),
       (EN.Certificate.SharedKeys.v17699,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove623)]⟩,
     ⟨(blockIndex 17), (blockIndex 50), ByShape.mark17, ByShape.mark50, ByShape.template151, [
       (EN.Certificate.SharedKeys.v16308,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove130),
       (EN.Certificate.SharedKeys.v17702,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove623)]⟩,
     ⟨(blockIndex 17), (blockIndex 51), ByShape.mark17, ByShape.mark51, ByShape.template151, [
       (EN.Certificate.SharedKeys.v16310,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove130),
       (EN.Certificate.SharedKeys.v17704,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove623)]⟩,
     ⟨(blockIndex 17), (blockIndex 52), ByShape.mark17, ByShape.mark52, ByShape.template152, [
       (EN.Certificate.SharedKeys.v16437,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove143),
       (EN.Certificate.SharedKeys.v17786,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove633)]⟩,
     ⟨(blockIndex 17), (blockIndex 53), ByShape.mark17, ByShape.mark53, ByShape.template152, [
       (EN.Certificate.SharedKeys.v16438,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove143),
       (EN.Certificate.SharedKeys.v17787,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove633)]⟩,
     ⟨(blockIndex 17), (blockIndex 54), ByShape.mark17, ByShape.mark54, ByShape.template152, [
       (EN.Certificate.SharedKeys.v16439,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove143),
       (EN.Certificate.SharedKeys.v17788,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove633)]⟩,
     ⟨(blockIndex 17), (blockIndex 56), ByShape.mark17, ByShape.mark56, ByShape.template152, [
       (EN.Certificate.SharedKeys.v16440,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove143),
       (EN.Certificate.SharedKeys.v17790,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove633)]⟩,
     ⟨(blockIndex 17), (blockIndex 57), ByShape.mark17, ByShape.mark57, ByShape.template152, [
       (EN.Certificate.SharedKeys.v16441,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove143),
       (EN.Certificate.SharedKeys.v17789,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove633)]⟩,
     ⟨(blockIndex 17), (blockIndex 58), ByShape.mark17, ByShape.mark58, ByShape.template152, [
       (EN.Certificate.SharedKeys.v16443,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove143),
       (EN.Certificate.SharedKeys.v17792,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove633)]⟩,
     ⟨(blockIndex 17), (blockIndex 59), ByShape.mark17, ByShape.mark59, ByShape.template153, [
       (EN.Certificate.SharedKeys.v16485,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove145),
       (EN.Certificate.SharedKeys.v17823,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove636)]⟩,
     ⟨(blockIndex 17), (blockIndex 60), ByShape.mark17, ByShape.mark60, ByShape.template153, [
       (EN.Certificate.SharedKeys.v16486,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove145),
       (EN.Certificate.SharedKeys.v17825,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove636)]⟩,
     ⟨(blockIndex 17), (blockIndex 61), ByShape.mark17, ByShape.mark61, ByShape.template153, [
       (EN.Certificate.SharedKeys.v16487,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove145),
       (EN.Certificate.SharedKeys.v17826,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove636)]⟩,
     ⟨(blockIndex 17), (blockIndex 63), ByShape.mark17, ByShape.mark63, ByShape.template153, [
       (EN.Certificate.SharedKeys.v16486,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove146),
       (EN.Certificate.SharedKeys.v17824,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove636)]⟩,
     ⟨(blockIndex 17), (blockIndex 64), ByShape.mark17, ByShape.mark64, ByShape.template153, [
       (EN.Certificate.SharedKeys.v16488,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove145),
       (EN.Certificate.SharedKeys.v17828,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove636)]⟩,
     ⟨(blockIndex 17), (blockIndex 65), ByShape.mark17, ByShape.mark65, ByShape.template153, [
       (EN.Certificate.SharedKeys.v16488,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove146),
       (EN.Certificate.SharedKeys.v17827,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove636)]⟩,
     ⟨(blockIndex 17), (blockIndex 66), ByShape.mark17, ByShape.mark66, ByShape.template153, [
       (EN.Certificate.SharedKeys.v16490,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove145),
       (EN.Certificate.SharedKeys.v17830,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0004.maskMove636)]⟩,
     ⟨(blockIndex 17), (blockIndex 67), ByShape.mark17, ByShape.mark67, ByShape.template154, [
       (EN.Certificate.SharedKeys.v03968,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 17), (blockIndex 68), ByShape.mark17, ByShape.mark68, ByShape.template155, [
       (EN.Certificate.SharedKeys.v16694,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v18216,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove662)]⟩,
     ⟨(blockIndex 17), (blockIndex 69), ByShape.mark17, ByShape.mark69, ByShape.template154, [
       (EN.Certificate.SharedKeys.v03974,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 17), (blockIndex 70), ByShape.mark17, ByShape.mark70, ByShape.template155, [
       (EN.Certificate.SharedKeys.v16696,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v18218,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove662)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives1600
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives1632


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 17), (blockIndex 71), ByShape.mark17, ByShape.mark71, ByShape.template154, [
      (EN.Certificate.SharedKeys.v03981,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 17), (blockIndex 72), ByShape.mark17, ByShape.mark72, ByShape.template155, [
       (EN.Certificate.SharedKeys.v16695,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v18217,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove662)]⟩,
     ⟨(blockIndex 17), (blockIndex 73), ByShape.mark17, ByShape.mark73, ByShape.template154, [
       (EN.Certificate.SharedKeys.v03980,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 17), (blockIndex 74), ByShape.mark17, ByShape.mark74, ByShape.template155, [
       (EN.Certificate.SharedKeys.v16697,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v18219,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove662)]⟩,
     ⟨(blockIndex 17), (blockIndex 75), ByShape.mark17, ByShape.mark75, ByShape.template154, [
       (EN.Certificate.SharedKeys.v03987,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 17), (blockIndex 76), ByShape.mark17, ByShape.mark76, ByShape.template155, [
       (EN.Certificate.SharedKeys.v16698,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v18221,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove662)]⟩,
     ⟨(blockIndex 17), (blockIndex 77), ByShape.mark17, ByShape.mark77, ByShape.template155, [
       (EN.Certificate.SharedKeys.v16700,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v18223,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove662)]⟩,
     ⟨(blockIndex 17), (blockIndex 78), ByShape.mark17, ByShape.mark78, ByShape.template156, [
       (EN.Certificate.SharedKeys.v16744,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove167),
       (EN.Certificate.SharedKeys.v18252,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove664)]⟩,
     ⟨(blockIndex 17), (blockIndex 79), ByShape.mark17, ByShape.mark79, ByShape.template156, [
       (EN.Certificate.SharedKeys.v16746,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove167),
       (EN.Certificate.SharedKeys.v18255,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove664)]⟩,
     ⟨(blockIndex 17), (blockIndex 80), ByShape.mark17, ByShape.mark80, ByShape.template156, [
       (EN.Certificate.SharedKeys.v16745,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove167),
       (EN.Certificate.SharedKeys.v18254,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove664)]⟩,
     ⟨(blockIndex 17), (blockIndex 81), ByShape.mark17, ByShape.mark81, ByShape.template156, [
       (EN.Certificate.SharedKeys.v16747,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove167),
       (EN.Certificate.SharedKeys.v18256,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove664)]⟩,
     ⟨(blockIndex 17), (blockIndex 82), ByShape.mark17, ByShape.mark82, ByShape.template156, [
       (EN.Certificate.SharedKeys.v16745,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove168),
       (EN.Certificate.SharedKeys.v18253,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove664)]⟩,
     ⟨(blockIndex 17), (blockIndex 83), ByShape.mark17, ByShape.mark83, ByShape.template156, [
       (EN.Certificate.SharedKeys.v16748,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove167),
       (EN.Certificate.SharedKeys.v18258,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove664)]⟩,
     ⟨(blockIndex 17), (blockIndex 84), ByShape.mark17, ByShape.mark84, ByShape.template156, [
       (EN.Certificate.SharedKeys.v16750,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove167),
       (EN.Certificate.SharedKeys.v18260,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove664)]⟩,
     ⟨(blockIndex 17), (blockIndex 85), ByShape.mark17, ByShape.mark85, ByShape.template157, [
       (EN.Certificate.SharedKeys.v16912,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove179),
       (EN.Certificate.SharedKeys.v18633,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove672)]⟩,
     ⟨(blockIndex 17), (blockIndex 86), ByShape.mark17, ByShape.mark86, ByShape.template157, [
       (EN.Certificate.SharedKeys.v16914,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove179),
       (EN.Certificate.SharedKeys.v18635,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove672)]⟩,
     ⟨(blockIndex 17), (blockIndex 87), ByShape.mark17, ByShape.mark87, ByShape.template157, [
       (EN.Certificate.SharedKeys.v16913,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove179),
       (EN.Certificate.SharedKeys.v18634,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove672)]⟩,
     ⟨(blockIndex 17), (blockIndex 88), ByShape.mark17, ByShape.mark88, ByShape.template157, [
       (EN.Certificate.SharedKeys.v16915,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove179),
       (EN.Certificate.SharedKeys.v18636,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove672)]⟩,
     ⟨(blockIndex 17), (blockIndex 89), ByShape.mark17, ByShape.mark89, ByShape.template157, [
       (EN.Certificate.SharedKeys.v16914,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove180),
       (EN.Certificate.SharedKeys.v18639,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove672)]⟩,
     ⟨(blockIndex 17), (blockIndex 90), ByShape.mark17, ByShape.mark90, ByShape.template157, [
       (EN.Certificate.SharedKeys.v16913,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove180),
       (EN.Certificate.SharedKeys.v18637,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove672)]⟩,
     ⟨(blockIndex 17), (blockIndex 91), ByShape.mark17, ByShape.mark91, ByShape.template157, [
       (EN.Certificate.SharedKeys.v16916,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove179),
       (EN.Certificate.SharedKeys.v18641,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove672)]⟩,
     ⟨(blockIndex 17), (blockIndex 92), ByShape.mark17, ByShape.mark92, ByShape.template158, [
       (EN.Certificate.SharedKeys.v16969,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove183),
       (EN.Certificate.SharedKeys.v18678,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove674)]⟩,
     ⟨(blockIndex 17), (blockIndex 93), ByShape.mark17, ByShape.mark93, ByShape.template158, [
       (EN.Certificate.SharedKeys.v16972,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove183),
       (EN.Certificate.SharedKeys.v18681,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove674)]⟩,
     ⟨(blockIndex 17), (blockIndex 94), ByShape.mark17, ByShape.mark94, ByShape.template158, [
       (EN.Certificate.SharedKeys.v16971,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove183),
       (EN.Certificate.SharedKeys.v18680,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove674)]⟩,
     ⟨(blockIndex 17), (blockIndex 95), ByShape.mark17, ByShape.mark95, ByShape.template158, [
       (EN.Certificate.SharedKeys.v16973,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove183),
       (EN.Certificate.SharedKeys.v18682,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove674)]⟩,
     ⟨(blockIndex 17), (blockIndex 96), ByShape.mark17, ByShape.mark96, ByShape.template158, [
       (EN.Certificate.SharedKeys.v16970,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove183),
       (EN.Certificate.SharedKeys.v18679,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove674)]⟩,
     ⟨(blockIndex 17), (blockIndex 97), ByShape.mark17, ByShape.mark97, ByShape.template158, [
       (EN.Certificate.SharedKeys.v16975,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove183),
       (EN.Certificate.SharedKeys.v18685,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove674)]⟩,
     ⟨(blockIndex 17), (blockIndex 98), ByShape.mark17, ByShape.mark98, ByShape.template158, [
       (EN.Certificate.SharedKeys.v16974,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove183),
       (EN.Certificate.SharedKeys.v18683,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove674)]⟩,
     ⟨(blockIndex 17), (blockIndex 99), ByShape.mark17, ByShape.mark99, ByShape.template158, [
       (EN.Certificate.SharedKeys.v16977,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove183),
       (EN.Certificate.SharedKeys.v18687,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove674)]⟩,
     ⟨(blockIndex 17), (blockIndex 100), ByShape.mark17, ByShape.mark100, ByShape.template159, [
       (EN.Certificate.SharedKeys.v18083,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove211),
       (EN.Certificate.SharedKeys.v19098,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove694)]⟩,
     ⟨(blockIndex 17), (blockIndex 101), ByShape.mark17, ByShape.mark101, ByShape.template159, [
       (EN.Certificate.SharedKeys.v18084,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove211),
       (EN.Certificate.SharedKeys.v19099,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove694)]⟩,
     ⟨(blockIndex 17), (blockIndex 102), ByShape.mark17, ByShape.mark102, ByShape.template159, [
       (EN.Certificate.SharedKeys.v18085,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove211),
       (EN.Certificate.SharedKeys.v19100,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove694)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives1632
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives1664


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 17), (blockIndex 103), ByShape.mark17, ByShape.mark103, ByShape.template159, [
      (EN.Certificate.SharedKeys.v18086,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove211),
      (EN.Certificate.SharedKeys.v19101,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove694)]⟩,
     ⟨(blockIndex 17), (blockIndex 104), ByShape.mark17, ByShape.mark104, ByShape.template159, [
       (EN.Certificate.SharedKeys.v18087,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove211),
       (EN.Certificate.SharedKeys.v19105,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove694)]⟩,
     ⟨(blockIndex 17), (blockIndex 105), ByShape.mark17, ByShape.mark105, ByShape.template159, [
       (EN.Certificate.SharedKeys.v18089,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove211),
       (EN.Certificate.SharedKeys.v19102,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove694)]⟩,
     ⟨(blockIndex 17), (blockIndex 106), ByShape.mark17, ByShape.mark106, ByShape.template159, [
       (EN.Certificate.SharedKeys.v18090,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove211),
       (EN.Certificate.SharedKeys.v19104,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove694)]⟩,
     ⟨(blockIndex 17), (blockIndex 107), ByShape.mark17, ByShape.mark107, ByShape.template160, [
       (EN.Certificate.SharedKeys.v18155,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove213),
       (EN.Certificate.SharedKeys.v19153,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove697)]⟩,
     ⟨(blockIndex 17), (blockIndex 108), ByShape.mark17, ByShape.mark108, ByShape.template160, [
       (EN.Certificate.SharedKeys.v18157,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove213),
       (EN.Certificate.SharedKeys.v19154,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove697)]⟩,
     ⟨(blockIndex 17), (blockIndex 109), ByShape.mark17, ByShape.mark109, ByShape.template160, [
       (EN.Certificate.SharedKeys.v18158,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove213),
       (EN.Certificate.SharedKeys.v19155,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove697)]⟩,
     ⟨(blockIndex 17), (blockIndex 110), ByShape.mark17, ByShape.mark110, ByShape.template160, [
       (EN.Certificate.SharedKeys.v18159,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove213),
       (EN.Certificate.SharedKeys.v19156,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove697)]⟩,
     ⟨(blockIndex 17), (blockIndex 111), ByShape.mark17, ByShape.mark111, ByShape.template160, [
       (EN.Certificate.SharedKeys.v18156,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove213),
       (EN.Certificate.SharedKeys.v19144,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove697)]⟩,
     ⟨(blockIndex 17), (blockIndex 112), ByShape.mark17, ByShape.mark112, ByShape.template160, [
       (EN.Certificate.SharedKeys.v18160,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove213),
       (EN.Certificate.SharedKeys.v19160,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove697)]⟩,
     ⟨(blockIndex 17), (blockIndex 113), ByShape.mark17, ByShape.mark113, ByShape.template160, [
       (EN.Certificate.SharedKeys.v18162,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove213),
       (EN.Certificate.SharedKeys.v19157,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove697)]⟩,
     ⟨(blockIndex 17), (blockIndex 114), ByShape.mark17, ByShape.mark114, ByShape.template160, [
       (EN.Certificate.SharedKeys.v18163,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove213),
       (EN.Certificate.SharedKeys.v19159,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove697)]⟩,
     ⟨(blockIndex 17), (blockIndex 115), ByShape.mark17, ByShape.mark115, ByShape.template161, [
       (EN.Certificate.SharedKeys.v18467,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove220),
       (EN.Certificate.SharedKeys.v19605,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove704)]⟩,
     ⟨(blockIndex 17), (blockIndex 116), ByShape.mark17, ByShape.mark116, ByShape.template161, [
       (EN.Certificate.SharedKeys.v18468,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove220),
       (EN.Certificate.SharedKeys.v19606,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove704)]⟩,
     ⟨(blockIndex 17), (blockIndex 117), ByShape.mark17, ByShape.mark117, ByShape.template161, [
       (EN.Certificate.SharedKeys.v18469,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove220),
       (EN.Certificate.SharedKeys.v19607,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove704)]⟩,
     ⟨(blockIndex 17), (blockIndex 118), ByShape.mark17, ByShape.mark118, ByShape.template161, [
       (EN.Certificate.SharedKeys.v18470,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove220),
       (EN.Certificate.SharedKeys.v19608,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove704)]⟩,
     ⟨(blockIndex 17), (blockIndex 119), ByShape.mark17, ByShape.mark119, ByShape.template161, [
       (EN.Certificate.SharedKeys.v18472,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove220),
       (EN.Certificate.SharedKeys.v19613,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove704)]⟩,
     ⟨(blockIndex 17), (blockIndex 120), ByShape.mark17, ByShape.mark120, ByShape.template161, [
       (EN.Certificate.SharedKeys.v18471,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove220),
       (EN.Certificate.SharedKeys.v19609,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove704)]⟩,
     ⟨(blockIndex 17), (blockIndex 121), ByShape.mark17, ByShape.mark121, ByShape.template161, [
       (EN.Certificate.SharedKeys.v18474,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove220),
       (EN.Certificate.SharedKeys.v19610,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove704)]⟩,
     ⟨(blockIndex 17), (blockIndex 122), ByShape.mark17, ByShape.mark122, ByShape.template161, [
       (EN.Certificate.SharedKeys.v18475,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove220),
       (EN.Certificate.SharedKeys.v19612,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove704)]⟩,
     ⟨(blockIndex 17), (blockIndex 123), ByShape.mark17, ByShape.mark123, ByShape.template162, [
       (EN.Certificate.SharedKeys.v18557,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove222),
       (EN.Certificate.SharedKeys.v19671,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove707)]⟩,
     ⟨(blockIndex 17), (blockIndex 124), ByShape.mark17, ByShape.mark124, ByShape.template162, [
       (EN.Certificate.SharedKeys.v18559,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove222),
       (EN.Certificate.SharedKeys.v19672,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove707)]⟩,
     ⟨(blockIndex 17), (blockIndex 125), ByShape.mark17, ByShape.mark125, ByShape.template162, [
       (EN.Certificate.SharedKeys.v18560,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove222),
       (EN.Certificate.SharedKeys.v19673,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove707)]⟩,
     ⟨(blockIndex 17), (blockIndex 126), ByShape.mark17, ByShape.mark126, ByShape.template162, [
       (EN.Certificate.SharedKeys.v18561,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove222),
       (EN.Certificate.SharedKeys.v19674,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove707)]⟩,
     ⟨(blockIndex 17), (blockIndex 127), ByShape.mark17, ByShape.mark127, ByShape.template162, [
       (EN.Certificate.SharedKeys.v18558,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove222),
       (EN.Certificate.SharedKeys.v19661,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove707)]⟩,
     ⟨(blockIndex 17), (blockIndex 128), ByShape.mark17, ByShape.mark128, ByShape.template162, [
       (EN.Certificate.SharedKeys.v18563,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove222),
       (EN.Certificate.SharedKeys.v19679,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove707)]⟩,
     ⟨(blockIndex 17), (blockIndex 129), ByShape.mark17, ByShape.mark129, ByShape.template162, [
       (EN.Certificate.SharedKeys.v18562,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove222),
       (EN.Certificate.SharedKeys.v19675,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove707)]⟩,
     ⟨(blockIndex 17), (blockIndex 130), ByShape.mark17, ByShape.mark130, ByShape.template162, [
       (EN.Certificate.SharedKeys.v18565,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove222),
       (EN.Certificate.SharedKeys.v19676,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove707)]⟩,
     ⟨(blockIndex 17), (blockIndex 131), ByShape.mark17, ByShape.mark131, ByShape.template162, [
       (EN.Certificate.SharedKeys.v18566,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0001.maskMove222),
       (EN.Certificate.SharedKeys.v19678,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0005.maskMove707)]⟩,
     ⟨(blockIndex 17), (blockIndex 197), ByShape.mark17, ByShape.mark197, ByShape.template163, [
       (EN.Certificate.SharedKeys.v18938,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove393),
       (EN.Certificate.SharedKeys.v20135,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove871)]⟩,
     ⟨(blockIndex 17), (blockIndex 198), ByShape.mark17, ByShape.mark198, ByShape.template163, [
       (EN.Certificate.SharedKeys.v18942,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove393),
       (EN.Certificate.SharedKeys.v20136,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove871)]⟩,
     ⟨(blockIndex 17), (blockIndex 199), ByShape.mark17, ByShape.mark199, ByShape.template163, [
       (EN.Certificate.SharedKeys.v18941,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove393),
       (EN.Certificate.SharedKeys.v20137,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove871)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives1664
end

section
namespace EN.Certificate.ReplayFlagActions.Block316.Representatives1696


open EN.Certificate.ReplayGluingRows.Block316

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage000325.assemble block root rootTree flagsPresent
    [⟨(blockIndex 17), (blockIndex 201), ByShape.mark17, ByShape.mark201, ByShape.template163, [
      (EN.Certificate.SharedKeys.v18939,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove393),
      (EN.Certificate.SharedKeys.v20141,
      EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove871)]⟩,
     ⟨(blockIndex 17), (blockIndex 202), ByShape.mark17, ByShape.mark202, ByShape.template163, [
       (EN.Certificate.SharedKeys.v18943,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove393),
       (EN.Certificate.SharedKeys.v20139,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove871)]⟩,
     ⟨(blockIndex 17), (blockIndex 204), ByShape.mark17, ByShape.mark204, ByShape.template164, [
       (EN.Certificate.SharedKeys.v19404,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove396),
       (EN.Certificate.SharedKeys.v20174,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove873)]⟩,
     ⟨(blockIndex 17), (blockIndex 205), ByShape.mark17, ByShape.mark205, ByShape.template164, [
       (EN.Certificate.SharedKeys.v19409,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove396),
       (EN.Certificate.SharedKeys.v20175,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove873)]⟩,
     ⟨(blockIndex 17), (blockIndex 206), ByShape.mark17, ByShape.mark206, ByShape.template164, [
       (EN.Certificate.SharedKeys.v19408,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove396),
       (EN.Certificate.SharedKeys.v20176,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove873)]⟩,
     ⟨(blockIndex 17), (blockIndex 208), ByShape.mark17, ByShape.mark208, ByShape.template164, [
       (EN.Certificate.SharedKeys.v19407,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove396),
       (EN.Certificate.SharedKeys.v20167,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove873)]⟩,
     ⟨(blockIndex 17), (blockIndex 209), ByShape.mark17, ByShape.mark209, ByShape.template164, [
       (EN.Certificate.SharedKeys.v19405,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove396),
       (EN.Certificate.SharedKeys.v20180,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove873)]⟩,
     ⟨(blockIndex 17), (blockIndex 210), ByShape.mark17, ByShape.mark210, ByShape.template164, [
       (EN.Certificate.SharedKeys.v19410,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove396),
       (EN.Certificate.SharedKeys.v20178,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove873)]⟩,
     ⟨(blockIndex 17), (blockIndex 212), ByShape.mark17, ByShape.mark212, ByShape.template165, [
       (EN.Certificate.SharedKeys.v18986,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove403),
       (EN.Certificate.SharedKeys.v20414,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove881)]⟩,
     ⟨(blockIndex 17), (blockIndex 213), ByShape.mark17, ByShape.mark213, ByShape.template165, [
       (EN.Certificate.SharedKeys.v18991,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove403),
       (EN.Certificate.SharedKeys.v20415,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove881)]⟩,
     ⟨(blockIndex 17), (blockIndex 214), ByShape.mark17, ByShape.mark214, ByShape.template165, [
       (EN.Certificate.SharedKeys.v18990,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove403),
       (EN.Certificate.SharedKeys.v20416,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove881)]⟩,
     ⟨(blockIndex 17), (blockIndex 216), ByShape.mark17, ByShape.mark216, ByShape.template165, [
       (EN.Certificate.SharedKeys.v18988,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove403),
       (EN.Certificate.SharedKeys.v20421,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove881)]⟩,
     ⟨(blockIndex 17), (blockIndex 217), ByShape.mark17, ByShape.mark217, ByShape.template165, [
       (EN.Certificate.SharedKeys.v18987,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove403),
       (EN.Certificate.SharedKeys.v20417,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove881)]⟩,
     ⟨(blockIndex 17), (blockIndex 218), ByShape.mark17, ByShape.mark218, ByShape.template165, [
       (EN.Certificate.SharedKeys.v18992,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove403),
       (EN.Certificate.SharedKeys.v20419,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove881)]⟩,
     ⟨(blockIndex 17), (blockIndex 220), ByShape.mark17, ByShape.mark220, ByShape.template166, [
       (EN.Certificate.SharedKeys.v19466,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove406),
       (EN.Certificate.SharedKeys.v20441,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove884)]⟩,
     ⟨(blockIndex 17), (blockIndex 221), ByShape.mark17, ByShape.mark221, ByShape.template166, [
       (EN.Certificate.SharedKeys.v19472,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove406),
       (EN.Certificate.SharedKeys.v20442,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove884)]⟩,
     ⟨(blockIndex 17), (blockIndex 222), ByShape.mark17, ByShape.mark222, ByShape.template166, [
       (EN.Certificate.SharedKeys.v19471,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove406),
       (EN.Certificate.SharedKeys.v20443,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove884)]⟩,
     ⟨(blockIndex 17), (blockIndex 224), ByShape.mark17, ByShape.mark224, ByShape.template166, [
       (EN.Certificate.SharedKeys.v19470,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove406),
       (EN.Certificate.SharedKeys.v20437,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove884)]⟩,
     ⟨(blockIndex 17), (blockIndex 225), ByShape.mark17, ByShape.mark225, ByShape.template166, [
       (EN.Certificate.SharedKeys.v19468,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove406),
       (EN.Certificate.SharedKeys.v20448,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove884)]⟩,
     ⟨(blockIndex 17), (blockIndex 226), ByShape.mark17, ByShape.mark226, ByShape.template166, [
       (EN.Certificate.SharedKeys.v19467,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove406),
       (EN.Certificate.SharedKeys.v20444,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove884)]⟩,
     ⟨(blockIndex 17), (blockIndex 227), ByShape.mark17, ByShape.mark227, ByShape.template166, [
       (EN.Certificate.SharedKeys.v19473,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove406),
       (EN.Certificate.SharedKeys.v20446,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0006.maskMove884)]⟩,
     ⟨(blockIndex 17), (blockIndex 229), ByShape.mark17, ByShape.mark229, ByShape.template167, [
       (EN.Certificate.SharedKeys.v20033,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove431),
       (EN.Certificate.SharedKeys.v20486,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove905)]⟩,
     ⟨(blockIndex 17), (blockIndex 230), ByShape.mark17, ByShape.mark230, ByShape.template167, [
       (EN.Certificate.SharedKeys.v20034,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove431),
       (EN.Certificate.SharedKeys.v20487,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove905)]⟩,
     ⟨(blockIndex 17), (blockIndex 231), ByShape.mark17, ByShape.mark231, ByShape.template167, [
       (EN.Certificate.SharedKeys.v20035,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove431),
       (EN.Certificate.SharedKeys.v20488,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove905)]⟩,
     ⟨(blockIndex 17), (blockIndex 233), ByShape.mark17, ByShape.mark233, ByShape.template167, [
       (EN.Certificate.SharedKeys.v20038,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove431),
       (EN.Certificate.SharedKeys.v20489,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove905)]⟩,
     ⟨(blockIndex 17), (blockIndex 234), ByShape.mark17, ByShape.mark234, ByShape.template167, [
       (EN.Certificate.SharedKeys.v20036,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove431),
       (EN.Certificate.SharedKeys.v20466,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove905)]⟩,
     ⟨(blockIndex 17), (blockIndex 235), ByShape.mark17, ByShape.mark235, ByShape.template167, [
       (EN.Certificate.SharedKeys.v20037,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove431),
       (EN.Certificate.SharedKeys.v20480,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove905)]⟩,
     ⟨(blockIndex 17), (blockIndex 237), ByShape.mark17, ByShape.mark237, ByShape.template168, [
       (EN.Certificate.SharedKeys.v20072,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove433),
       (EN.Certificate.SharedKeys.v20534,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove909)]⟩,
     ⟨(blockIndex 17), (blockIndex 238), ByShape.mark17, ByShape.mark238, ByShape.template168, [
       (EN.Certificate.SharedKeys.v20073,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove433),
       (EN.Certificate.SharedKeys.v20535,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove909)]⟩,
     ⟨(blockIndex 17), (blockIndex 239), ByShape.mark17, ByShape.mark239, ByShape.template168, [
       (EN.Certificate.SharedKeys.v20074,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove433),
       (EN.Certificate.SharedKeys.v20536,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove909)]⟩,
     ⟨(blockIndex 17), (blockIndex 241), ByShape.mark17, ByShape.mark241, ByShape.template168, [
       (EN.Certificate.SharedKeys.v20065,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove433),
       (EN.Certificate.SharedKeys.v20506,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove909)]⟩,
     ⟨(blockIndex 17), (blockIndex 242), ByShape.mark17, ByShape.mark242, ByShape.template168, [
       (EN.Certificate.SharedKeys.v20077,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0003.maskMove433),
       (EN.Certificate.SharedKeys.v20537,
       EN.Certificate.ReplayFlagActions.Block316.MaskMoves.Part0007.maskMove909)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block316.Representatives1696
end
end
end
