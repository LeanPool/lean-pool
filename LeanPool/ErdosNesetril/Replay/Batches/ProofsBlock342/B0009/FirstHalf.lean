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
public import LeanPool.ErdosNesetril.Replay.Keys.P019
public import LeanPool.ErdosNesetril.Replay.Keys.P023
public import LeanPool.ErdosNesetril.Replay.Keys.P024
public import LeanPool.ErdosNesetril.Replay.Keys.P006
public import LeanPool.ErdosNesetril.Replay.Keys.P012
public import LeanPool.ErdosNesetril.Replay.Keys.P014
public import LeanPool.ErdosNesetril.Replay.Keys.P018
public import LeanPool.ErdosNesetril.Replay.Keys.P026
public import LeanPool.ErdosNesetril.Replay.Keys.P029
public import LeanPool.ErdosNesetril.Replay.Keys.P031
public import LeanPool.ErdosNesetril.Replay.Keys.P032
public import LeanPool.ErdosNesetril.Replay.Keys.P033
public import LeanPool.ErdosNesetril.Replay.Keys.P034
public import LeanPool.ErdosNesetril.Replay.Keys.P042
public import LeanPool.ErdosNesetril.Replay.Keys.P046
public import LeanPool.ErdosNesetril.Replay.Keys.P047
public import LeanPool.ErdosNesetril.Replay.Keys.P039
public import LeanPool.ErdosNesetril.Replay.Keys.P040
public import LeanPool.ErdosNesetril.Replay.Keys.P052
public import LeanPool.ErdosNesetril.Replay.Keys.P037
public import LeanPool.ErdosNesetril.Replay.Keys.P038
public import LeanPool.ErdosNesetril.Replay.Keys.P041
public import LeanPool.ErdosNesetril.Replay.Keys.P053
public import LeanPool.ErdosNesetril.Replay.Keys.P054
public import LeanPool.ErdosNesetril.Replay.Keys.P043
public import LeanPool.ErdosNesetril.Replay.Keys.P044
public import LeanPool.ErdosNesetril.Replay.Keys.P045
public import LeanPool.ErdosNesetril.Replay.Keys.P050
public import LeanPool.ErdosNesetril.Replay.Keys.P051
public import LeanPool.ErdosNesetril.Replay.Keys.P035
public import LeanPool.ErdosNesetril.Replay.Keys.P048
public import LeanPool.ErdosNesetril.Replay.Keys.P057
public import LeanPool.ErdosNesetril.Replay.Keys.P058
public import LeanPool.ErdosNesetril.Replay.Keys.P036
public import LeanPool.ErdosNesetril.Replay.Keys.P061
public import LeanPool.ErdosNesetril.Replay.Keys.P049
public import LeanPool.ErdosNesetril.Replay.Keys.P062
public import LeanPool.ErdosNesetril.Replay.Keys.P063
public import LeanPool.ErdosNesetril.Replay.Keys.P064
public import LeanPool.ErdosNesetril.Replay.Keys.P060
public import LeanPool.ErdosNesetril.Replay.Keys.P067
public import LeanPool.ErdosNesetril.Replay.Keys.P065

/-! Check a batch of rooted flag data and its contribution to the gluing sum. -/

@[expose] public section

/- ENReplay.Batches.ProofsBlock342.B0009 -/
section
section
section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives2304


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 27), (blockIndex 70), ByShape.mark27, ByShape.mark70, ByShape.template89, [
      (EN.Certificate.SharedKeys.v10109,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove27)]⟩,
     ⟨(blockIndex 27), (blockIndex 71), ByShape.mark27, ByShape.mark71, ByShape.template89, [
       (EN.Certificate.SharedKeys.v10162,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 27), (blockIndex 72), ByShape.mark27, ByShape.mark72, ByShape.template89, [
       (EN.Certificate.SharedKeys.v10175,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove27)]⟩,
     ⟨(blockIndex 27), (blockIndex 73), ByShape.mark27, ByShape.mark73, ByShape.template89, [
       (EN.Certificate.SharedKeys.v10136,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 27), (blockIndex 74), ByShape.mark27, ByShape.mark74, ByShape.template89, [
       (EN.Certificate.SharedKeys.v10209,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 27), (blockIndex 75), ByShape.mark27, ByShape.mark75, ByShape.template89, [
       (EN.Certificate.SharedKeys.v10190,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 27), (blockIndex 76), ByShape.mark27, ByShape.mark76, ByShape.template89, [
       (EN.Certificate.SharedKeys.v10214,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove27)]⟩,
     ⟨(blockIndex 27), (blockIndex 77), ByShape.mark27, ByShape.mark77, ByShape.template89, [
       (EN.Certificate.SharedKeys.v10201,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove27)]⟩,
     ⟨(blockIndex 27), (blockIndex 116), ByShape.mark27, ByShape.mark116, ByShape.template90, [
       (EN.Certificate.SharedKeys.v12357,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 27), (blockIndex 117), ByShape.mark27, ByShape.mark117, ByShape.template90, [
       (EN.Certificate.SharedKeys.v12384,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 27), (blockIndex 119), ByShape.mark27, ByShape.mark119, ByShape.template90, [
       (EN.Certificate.SharedKeys.v12354,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 27), (blockIndex 120), ByShape.mark27, ByShape.mark120, ByShape.template90, [
       (EN.Certificate.SharedKeys.v12408,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 27), (blockIndex 121), ByShape.mark27, ByShape.mark121, ByShape.template90, [
       (EN.Certificate.SharedKeys.v12413,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 27), (blockIndex 122), ByShape.mark27, ByShape.mark122, ByShape.template90, [
       (EN.Certificate.SharedKeys.v12418,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 27), (blockIndex 124), ByShape.mark27, ByShape.mark124, ByShape.template91, [
       (EN.Certificate.SharedKeys.v12463,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove38)]⟩,
     ⟨(blockIndex 27), (blockIndex 125), ByShape.mark27, ByShape.mark125, ByShape.template91, [
       (EN.Certificate.SharedKeys.v12482,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove41)]⟩,
     ⟨(blockIndex 27), (blockIndex 127), ByShape.mark27, ByShape.mark127, ByShape.template91, [
       (EN.Certificate.SharedKeys.v12461,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove41)]⟩,
     ⟨(blockIndex 27), (blockIndex 128), ByShape.mark27, ByShape.mark128, ByShape.template91, [
       (EN.Certificate.SharedKeys.v12482,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove43)]⟩,
     ⟨(blockIndex 27), (blockIndex 129), ByShape.mark27, ByShape.mark129, ByShape.template91, [
       (EN.Certificate.SharedKeys.v12498,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove41)]⟩,
     ⟨(blockIndex 27), (blockIndex 130), ByShape.mark27, ByShape.mark130, ByShape.template91, [
       (EN.Certificate.SharedKeys.v12502,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove41)]⟩,
     ⟨(blockIndex 27), (blockIndex 131), ByShape.mark27, ByShape.mark131, ByShape.template91, [
       (EN.Certificate.SharedKeys.v12502,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 27), (blockIndex 133), ByShape.mark27, ByShape.mark133, ByShape.template92, [
       (EN.Certificate.SharedKeys.v12859,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 27), (blockIndex 134), ByShape.mark27, ByShape.mark134, ByShape.template92, [
       (EN.Certificate.SharedKeys.v12906,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 27), (blockIndex 136), ByShape.mark27, ByShape.mark136, ByShape.template92, [
       (EN.Certificate.SharedKeys.v12945,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 27), (blockIndex 137), ByShape.mark27, ByShape.mark137, ByShape.template92, [
       (EN.Certificate.SharedKeys.v12989,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 27), (blockIndex 138), ByShape.mark27, ByShape.mark138, ByShape.template92, [
       (EN.Certificate.SharedKeys.v12970,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 27), (blockIndex 139), ByShape.mark27, ByShape.mark139, ByShape.template92, [
       (EN.Certificate.SharedKeys.v13002,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 27), (blockIndex 140), ByShape.mark27, ByShape.mark140, ByShape.template92, [
       (EN.Certificate.SharedKeys.v12996,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 27), (blockIndex 142), ByShape.mark27, ByShape.mark142, ByShape.template93, [
       (EN.Certificate.SharedKeys.v13174,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove45)]⟩,
     ⟨(blockIndex 27), (blockIndex 143), ByShape.mark27, ByShape.mark143, ByShape.template93, [
       (EN.Certificate.SharedKeys.v13265,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove45)]⟩,
     ⟨(blockIndex 27), (blockIndex 145), ByShape.mark27, ByShape.mark145, ByShape.template93, [
       (EN.Certificate.SharedKeys.v13304,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove45)]⟩,
     ⟨(blockIndex 27), (blockIndex 146), ByShape.mark27, ByShape.mark146, ByShape.template93, [
       (EN.Certificate.SharedKeys.v13218,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove45)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives2304
end

section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives2336


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 27), (blockIndex 147), ByShape.mark27, ByShape.mark147, ByShape.template93, [
      (EN.Certificate.SharedKeys.v13348,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove45)]⟩,
     ⟨(blockIndex 27), (blockIndex 148), ByShape.mark27, ByShape.mark148, ByShape.template93, [
       (EN.Certificate.SharedKeys.v13329,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove45)]⟩,
     ⟨(blockIndex 27), (blockIndex 149), ByShape.mark27, ByShape.mark149, ByShape.template93, [
       (EN.Certificate.SharedKeys.v13361,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove45)]⟩,
     ⟨(blockIndex 27), (blockIndex 150), ByShape.mark27, ByShape.mark150, ByShape.template93, [
       (EN.Certificate.SharedKeys.v13355,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove45)]⟩,
     ⟨(blockIndex 27), (blockIndex 160), ByShape.mark27, ByShape.mark160, ByShape.template94, [
       (EN.Certificate.SharedKeys.v02500,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 27), (blockIndex 161), ByShape.mark27, ByShape.mark161, ByShape.template95, [
       (EN.Certificate.SharedKeys.v06108,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 27), (blockIndex 162), ByShape.mark27, ByShape.mark162, ByShape.template94, [
       (EN.Certificate.SharedKeys.v02509,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 27), (blockIndex 163), ByShape.mark27, ByShape.mark163, ByShape.template95, [
       (EN.Certificate.SharedKeys.v06133,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 27), (blockIndex 164), ByShape.mark27, ByShape.mark164, ByShape.template95, [
       (EN.Certificate.SharedKeys.v06114,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 27), (blockIndex 165), ByShape.mark27, ByShape.mark165, ByShape.template96, [
       (EN.Certificate.SharedKeys.v07369,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 27), (blockIndex 166), ByShape.mark27, ByShape.mark166, ByShape.template96, [
       (EN.Certificate.SharedKeys.v07345,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 27), (blockIndex 168), ByShape.mark27, ByShape.mark168, ByShape.template96, [
       (EN.Certificate.SharedKeys.v07316,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 27), (blockIndex 169), ByShape.mark27, ByShape.mark169, ByShape.template96, [
       (EN.Certificate.SharedKeys.v07374,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove48)]⟩,
     ⟨(blockIndex 27), (blockIndex 170), ByShape.mark27, ByShape.mark170, ByShape.template96, [
       (EN.Certificate.SharedKeys.v07387,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 27), (blockIndex 171), ByShape.mark27, ByShape.mark171, ByShape.template96, [
       (EN.Certificate.SharedKeys.v07398,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 27), (blockIndex 172), ByShape.mark27, ByShape.mark172, ByShape.template96, [
       (EN.Certificate.SharedKeys.v07392,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove48)]⟩,
     ⟨(blockIndex 27), (blockIndex 173), ByShape.mark27, ByShape.mark173, ByShape.template97, [
       (EN.Certificate.SharedKeys.v12393,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove49)]⟩,
     ⟨(blockIndex 27), (blockIndex 174), ByShape.mark27, ByShape.mark174, ByShape.template97, [
       (EN.Certificate.SharedKeys.v12362,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove50)]⟩,
     ⟨(blockIndex 27), (blockIndex 176), ByShape.mark27, ByShape.mark176, ByShape.template97, [
       (EN.Certificate.SharedKeys.v12392,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove50)]⟩,
     ⟨(blockIndex 27), (blockIndex 177), ByShape.mark27, ByShape.mark177, ByShape.template97, [
       (EN.Certificate.SharedKeys.v12426,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove50)]⟩,
     ⟨(blockIndex 27), (blockIndex 178), ByShape.mark27, ByShape.mark178, ByShape.template97, [
       (EN.Certificate.SharedKeys.v12432,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove49)]⟩,
     ⟨(blockIndex 27), (blockIndex 179), ByShape.mark27, ByShape.mark179, ByShape.template97, [
       (EN.Certificate.SharedKeys.v12415,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove50)]⟩,
     ⟨(blockIndex 27), (blockIndex 180), ByShape.mark27, ByShape.mark180, ByShape.template97, [
       (EN.Certificate.SharedKeys.v12431,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove50)]⟩,
     ⟨(blockIndex 27), (blockIndex 181), ByShape.mark27, ByShape.mark181, ByShape.template98, [
       (EN.Certificate.SharedKeys.v12490,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove51)]⟩,
     ⟨(blockIndex 27), (blockIndex 182), ByShape.mark27, ByShape.mark182, ByShape.template98, [
       (EN.Certificate.SharedKeys.v12468,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove53)]⟩,
     ⟨(blockIndex 27), (blockIndex 184), ByShape.mark27, ByShape.mark184, ByShape.template98, [
       (EN.Certificate.SharedKeys.v12489,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove53)]⟩,
     ⟨(blockIndex 27), (blockIndex 185), ByShape.mark27, ByShape.mark185, ByShape.template98, [
       (EN.Certificate.SharedKeys.v12494,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove56)]⟩,
     ⟨(blockIndex 27), (blockIndex 186), ByShape.mark27, ByShape.mark186, ByShape.template98, [
       (EN.Certificate.SharedKeys.v12509,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove53)]⟩,
     ⟨(blockIndex 27), (blockIndex 187), ByShape.mark27, ByShape.mark187, ByShape.template98, [
       (EN.Certificate.SharedKeys.v12514,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove51)]⟩,
     ⟨(blockIndex 27), (blockIndex 188), ByShape.mark27, ByShape.mark188, ByShape.template98, [
       (EN.Certificate.SharedKeys.v12504,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove53)]⟩,
     ⟨(blockIndex 27), (blockIndex 189), ByShape.mark27, ByShape.mark189, ByShape.template98, [
       (EN.Certificate.SharedKeys.v12513,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove55)]⟩,
     ⟨(blockIndex 27), (blockIndex 190), ByShape.mark27, ByShape.mark190, ByShape.template99, [
       (EN.Certificate.SharedKeys.v09701,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove57)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives2336
end

section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives2368


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 27), (blockIndex 191), ByShape.mark27, ByShape.mark191, ByShape.template99, [
      (EN.Certificate.SharedKeys.v09661,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove57)]⟩,
     ⟨(blockIndex 27), (blockIndex 192), ByShape.mark27, ByShape.mark192, ByShape.template99, [
       (EN.Certificate.SharedKeys.v09686,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove58)]⟩,
     ⟨(blockIndex 27), (blockIndex 193), ByShape.mark27, ByShape.mark193, ByShape.template99, [
       (EN.Certificate.SharedKeys.v09646,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove58)]⟩,
     ⟨(blockIndex 27), (blockIndex 194), ByShape.mark27, ByShape.mark194, ByShape.template99, [
       (EN.Certificate.SharedKeys.v09733,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove58)]⟩,
     ⟨(blockIndex 27), (blockIndex 195), ByShape.mark27, ByShape.mark195, ByShape.template99, [
       (EN.Certificate.SharedKeys.v09740,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove58)]⟩,
     ⟨(blockIndex 27), (blockIndex 196), ByShape.mark27, ByShape.mark196, ByShape.template99, [
       (EN.Certificate.SharedKeys.v09727,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove57)]⟩,
     ⟨(blockIndex 27), (blockIndex 197), ByShape.mark27, ByShape.mark197, ByShape.template99, [
       (EN.Certificate.SharedKeys.v09714,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove58)]⟩,
     ⟨(blockIndex 27), (blockIndex 198), ByShape.mark27, ByShape.mark198, ByShape.template100, [
       (EN.Certificate.SharedKeys.v10173,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove59)]⟩,
     ⟨(blockIndex 27), (blockIndex 199), ByShape.mark27, ByShape.mark199, ByShape.template100, [
       (EN.Certificate.SharedKeys.v10107,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove59)]⟩,
     ⟨(blockIndex 27), (blockIndex 200), ByShape.mark27, ByShape.mark200, ByShape.template100, [
       (EN.Certificate.SharedKeys.v10158,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 27), (blockIndex 201), ByShape.mark27, ByShape.mark201, ByShape.template100, [
       (EN.Certificate.SharedKeys.v10092,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 27), (blockIndex 202), ByShape.mark27, ByShape.mark202, ByShape.template100, [
       (EN.Certificate.SharedKeys.v10132,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 27), (blockIndex 203), ByShape.mark27, ByShape.mark203, ByShape.template100, [
       (EN.Certificate.SharedKeys.v10205,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 27), (blockIndex 204), ByShape.mark27, ByShape.mark204, ByShape.template100, [
       (EN.Certificate.SharedKeys.v10212,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 27), (blockIndex 205), ByShape.mark27, ByShape.mark205, ByShape.template100, [
       (EN.Certificate.SharedKeys.v10199,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove59)]⟩,
     ⟨(blockIndex 27), (blockIndex 206), ByShape.mark27, ByShape.mark206, ByShape.template100, [
       (EN.Certificate.SharedKeys.v10186,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 27), (blockIndex 207), ByShape.mark27, ByShape.mark207, ByShape.template101, [
       (EN.Certificate.SharedKeys.v12925,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove61)]⟩,
     ⟨(blockIndex 27), (blockIndex 208), ByShape.mark27, ByShape.mark208, ByShape.template101, [
       (EN.Certificate.SharedKeys.v12870,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove62)]⟩,
     ⟨(blockIndex 27), (blockIndex 209), ByShape.mark27, ByShape.mark209, ByShape.template101, [
       (EN.Certificate.SharedKeys.v12956,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove62)]⟩,
     ⟨(blockIndex 27), (blockIndex 210), ByShape.mark27, ByShape.mark210, ByShape.template101, [
       (EN.Certificate.SharedKeys.v12924,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove62)]⟩,
     ⟨(blockIndex 27), (blockIndex 211), ByShape.mark27, ByShape.mark211, ByShape.template101, [
       (EN.Certificate.SharedKeys.v13026,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove62)]⟩,
     ⟨(blockIndex 27), (blockIndex 212), ByShape.mark27, ByShape.mark212, ByShape.template101, [
       (EN.Certificate.SharedKeys.v13020,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove61)]⟩,
     ⟨(blockIndex 27), (blockIndex 213), ByShape.mark27, ByShape.mark213, ByShape.template101, [
       (EN.Certificate.SharedKeys.v13000,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove62)]⟩,
     ⟨(blockIndex 27), (blockIndex 214), ByShape.mark27, ByShape.mark214, ByShape.template101, [
       (EN.Certificate.SharedKeys.v12981,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove62)]⟩,
     ⟨(blockIndex 27), (blockIndex 215), ByShape.mark27, ByShape.mark215, ByShape.template101, [
       (EN.Certificate.SharedKeys.v13019,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove62)]⟩,
     ⟨(blockIndex 27), (blockIndex 216), ByShape.mark27, ByShape.mark216, ByShape.template102, [
       (EN.Certificate.SharedKeys.v13284,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove63)]⟩,
     ⟨(blockIndex 27), (blockIndex 217), ByShape.mark27, ByShape.mark217, ByShape.template102, [
       (EN.Certificate.SharedKeys.v13185,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove64)]⟩,
     ⟨(blockIndex 27), (blockIndex 218), ByShape.mark27, ByShape.mark218, ByShape.template102, [
       (EN.Certificate.SharedKeys.v13315,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove64)]⟩,
     ⟨(blockIndex 27), (blockIndex 219), ByShape.mark27, ByShape.mark219, ByShape.template102, [
       (EN.Certificate.SharedKeys.v13283,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove64)]⟩,
     ⟨(blockIndex 27), (blockIndex 220), ByShape.mark27, ByShape.mark220, ByShape.template102, [
       (EN.Certificate.SharedKeys.v13229,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove64)]⟩,
     ⟨(blockIndex 27), (blockIndex 221), ByShape.mark27, ByShape.mark221, ByShape.template102, [
       (EN.Certificate.SharedKeys.v13385,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove64)]⟩,
     ⟨(blockIndex 27), (blockIndex 222), ByShape.mark27, ByShape.mark222, ByShape.template102, [
       (EN.Certificate.SharedKeys.v13379,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove63)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives2368
end

section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives2400


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 27), (blockIndex 223), ByShape.mark27, ByShape.mark223, ByShape.template102, [
      (EN.Certificate.SharedKeys.v13359,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove64)]⟩,
     ⟨(blockIndex 27), (blockIndex 224), ByShape.mark27, ByShape.mark224, ByShape.template102, [
       (EN.Certificate.SharedKeys.v13340,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove64)]⟩,
     ⟨(blockIndex 27), (blockIndex 225), ByShape.mark27, ByShape.mark225, ByShape.template102, [
       (EN.Certificate.SharedKeys.v13378,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove64)]⟩,
     ⟨(blockIndex 27), (blockIndex 262), ByShape.mark27, ByShape.mark262, ByShape.template103, [
       (EN.Certificate.SharedKeys.v12942,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove73)]⟩,
     ⟨(blockIndex 27), (blockIndex 263), ByShape.mark27, ByShape.mark263, ByShape.template103, [
       (EN.Certificate.SharedKeys.v12902,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove73)]⟩,
     ⟨(blockIndex 27), (blockIndex 265), ByShape.mark27, ByShape.mark265, ByShape.template103, [
       (EN.Certificate.SharedKeys.v12856,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove73)]⟩,
     ⟨(blockIndex 27), (blockIndex 266), ByShape.mark27, ByShape.mark266, ByShape.template103, [
       (EN.Certificate.SharedKeys.v12986,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove73)]⟩,
     ⟨(blockIndex 27), (blockIndex 267), ByShape.mark27, ByShape.mark267, ByShape.template103, [
       (EN.Certificate.SharedKeys.v12999,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove73)]⟩,
     ⟨(blockIndex 27), (blockIndex 268), ByShape.mark27, ByShape.mark268, ByShape.template103, [
       (EN.Certificate.SharedKeys.v12992,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove73)]⟩,
     ⟨(blockIndex 27), (blockIndex 270), ByShape.mark27, ByShape.mark270, ByShape.template103, [
       (EN.Certificate.SharedKeys.v12967,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove73)]⟩,
     ⟨(blockIndex 27), (blockIndex 271), ByShape.mark27, ByShape.mark271, ByShape.template104, [
       (EN.Certificate.SharedKeys.v13301,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove74)]⟩,
     ⟨(blockIndex 27), (blockIndex 272), ByShape.mark27, ByShape.mark272, ByShape.template104, [
       (EN.Certificate.SharedKeys.v13261,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove74)]⟩,
     ⟨(blockIndex 27), (blockIndex 274), ByShape.mark27, ByShape.mark274, ByShape.template104, [
       (EN.Certificate.SharedKeys.v13171,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove74)]⟩,
     ⟨(blockIndex 27), (blockIndex 275), ByShape.mark27, ByShape.mark275, ByShape.template104, [
       (EN.Certificate.SharedKeys.v13215,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove74)]⟩,
     ⟨(blockIndex 27), (blockIndex 276), ByShape.mark27, ByShape.mark276, ByShape.template104, [
       (EN.Certificate.SharedKeys.v13345,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove74)]⟩,
     ⟨(blockIndex 27), (blockIndex 277), ByShape.mark27, ByShape.mark277, ByShape.template104, [
       (EN.Certificate.SharedKeys.v13358,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove74)]⟩,
     ⟨(blockIndex 27), (blockIndex 278), ByShape.mark27, ByShape.mark278, ByShape.template104, [
       (EN.Certificate.SharedKeys.v13351,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove74)]⟩,
     ⟨(blockIndex 27), (blockIndex 280), ByShape.mark27, ByShape.mark280, ByShape.template104, [
       (EN.Certificate.SharedKeys.v13326,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove74)]⟩,
     ⟨(blockIndex 27), (blockIndex 281), ByShape.mark27, ByShape.mark281, ByShape.template105, [
       (EN.Certificate.SharedKeys.v14523,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove75)]⟩,
     ⟨(blockIndex 27), (blockIndex 282), ByShape.mark27, ByShape.mark282, ByShape.template105, [
       (EN.Certificate.SharedKeys.v14528,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove77)]⟩,
     ⟨(blockIndex 27), (blockIndex 284), ByShape.mark27, ByShape.mark284, ByShape.template105, [
       (EN.Certificate.SharedKeys.v14521,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove78)]⟩,
     ⟨(blockIndex 27), (blockIndex 285), ByShape.mark27, ByShape.mark285, ByShape.template105, [
       (EN.Certificate.SharedKeys.v14533,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove78)]⟩,
     ⟨(blockIndex 27), (blockIndex 286), ByShape.mark27, ByShape.mark286, ByShape.template105, [
       (EN.Certificate.SharedKeys.v14523,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove79)]⟩,
     ⟨(blockIndex 27), (blockIndex 287), ByShape.mark27, ByShape.mark287, ByShape.template105, [
       (EN.Certificate.SharedKeys.v14537,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove78)]⟩,
     ⟨(blockIndex 27), (blockIndex 288), ByShape.mark27, ByShape.mark288, ByShape.template105, [
       (EN.Certificate.SharedKeys.v14528,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove81)]⟩,
     ⟨(blockIndex 27), (blockIndex 290), ByShape.mark27, ByShape.mark290, ByShape.template105, [
       (EN.Certificate.SharedKeys.v14521,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove82)]⟩,
     ⟨(blockIndex 27), (blockIndex 291), ByShape.mark27, ByShape.mark291, ByShape.template106, [
       (EN.Certificate.SharedKeys.v14584,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove83)]⟩,
     ⟨(blockIndex 27), (blockIndex 292), ByShape.mark27, ByShape.mark292, ByShape.template106, [
       (EN.Certificate.SharedKeys.v14589,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove85)]⟩,
     ⟨(blockIndex 27), (blockIndex 294), ByShape.mark27, ByShape.mark294, ByShape.template106, [
       (EN.Certificate.SharedKeys.v14582,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove86)]⟩,
     ⟨(blockIndex 27), (blockIndex 295), ByShape.mark27, ByShape.mark295, ByShape.template106, [
       (EN.Certificate.SharedKeys.v14549,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove86)]⟩,
     ⟨(blockIndex 27), (blockIndex 296), ByShape.mark27, ByShape.mark296, ByShape.template106, [
       (EN.Certificate.SharedKeys.v14594,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove86)]⟩,
     ⟨(blockIndex 27), (blockIndex 297), ByShape.mark27, ByShape.mark297, ByShape.template106, [
       (EN.Certificate.SharedKeys.v14584,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove87)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives2400
end

section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives2432


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 27), (blockIndex 298), ByShape.mark27, ByShape.mark298, ByShape.template106, [
      (EN.Certificate.SharedKeys.v14598,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove86)]⟩,
     ⟨(blockIndex 27), (blockIndex 299), ByShape.mark27, ByShape.mark299, ByShape.template106, [
       (EN.Certificate.SharedKeys.v14589,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove89)]⟩,
     ⟨(blockIndex 27), (blockIndex 301), ByShape.mark27, ByShape.mark301, ByShape.template106, [
       (EN.Certificate.SharedKeys.v14582,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove90)]⟩,
     ⟨(blockIndex 28), (blockIndex 28), ByShape.mark28, ByShape.mark28, ByShape.template107, [
       (EN.Certificate.SharedKeys.v16533,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove96),
       (EN.Certificate.SharedKeys.v25149,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove414)]⟩,
     ⟨(blockIndex 28), (blockIndex 29), ByShape.mark28, ByShape.mark29, ByShape.template107, [
       (EN.Certificate.SharedKeys.v16534,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove97),
       (EN.Certificate.SharedKeys.v25144,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove415)]⟩,
     ⟨(blockIndex 28), (blockIndex 30), ByShape.mark28, ByShape.mark30, ByShape.template108, [
       (EN.Certificate.SharedKeys.v06136,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 28), (blockIndex 31), ByShape.mark28, ByShape.mark31, ByShape.template107, [
       (EN.Certificate.SharedKeys.v16537,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove96),
       (EN.Certificate.SharedKeys.v25152,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove414)]⟩,
     ⟨(blockIndex 28), (blockIndex 32), ByShape.mark28, ByShape.mark32, ByShape.template109, [
       (EN.Certificate.SharedKeys.v17297,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove98),
       (EN.Certificate.SharedKeys.v25198,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove416)]⟩,
     ⟨(blockIndex 28), (blockIndex 33), ByShape.mark28, ByShape.mark33, ByShape.template109, [
       (EN.Certificate.SharedKeys.v17305,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove98),
       (EN.Certificate.SharedKeys.v25207,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove416)]⟩,
     ⟨(blockIndex 28), (blockIndex 35), ByShape.mark28, ByShape.mark35, ByShape.template109, [
       (EN.Certificate.SharedKeys.v17306,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove98),
       (EN.Certificate.SharedKeys.v25220,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove416)]⟩,
     ⟨(blockIndex 28), (blockIndex 36), ByShape.mark28, ByShape.mark36, ByShape.template109, [
       (EN.Certificate.SharedKeys.v17307,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove98),
       (EN.Certificate.SharedKeys.v25214,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove416)]⟩,
     ⟨(blockIndex 28), (blockIndex 37), ByShape.mark28, ByShape.mark37, ByShape.template109, [
       (EN.Certificate.SharedKeys.v17302,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove98),
       (EN.Certificate.SharedKeys.v25232,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove416)]⟩,
     ⟨(blockIndex 28), (blockIndex 38), ByShape.mark28, ByShape.mark38, ByShape.template109, [
       (EN.Certificate.SharedKeys.v17303,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove98),
       (EN.Certificate.SharedKeys.v25225,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove416)]⟩,
     ⟨(blockIndex 28), (blockIndex 39), ByShape.mark28, ByShape.mark39, ByShape.template109, [
       (EN.Certificate.SharedKeys.v17308,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove98),
       (EN.Certificate.SharedKeys.v25233,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove416)]⟩,
     ⟨(blockIndex 28), (blockIndex 48), ByShape.mark28, ByShape.mark48, ByShape.template110, [
       (EN.Certificate.SharedKeys.v06109,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove15)]⟩,
     ⟨(blockIndex 28), (blockIndex 49), ByShape.mark28, ByShape.mark49, ByShape.template111, [
       (EN.Certificate.SharedKeys.v18394,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove109),
       (EN.Certificate.SharedKeys.v27440,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove422)]⟩,
     ⟨(blockIndex 28), (blockIndex 51), ByShape.mark28, ByShape.mark51, ByShape.template111, [
       (EN.Certificate.SharedKeys.v18396,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove109),
       (EN.Certificate.SharedKeys.v27441,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove422)]⟩,
     ⟨(blockIndex 28), (blockIndex 52), ByShape.mark28, ByShape.mark52, ByShape.template111, [
       (EN.Certificate.SharedKeys.v18397,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove109),
       (EN.Certificate.SharedKeys.v27438,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove423)]⟩,
     ⟨(blockIndex 28), (blockIndex 53), ByShape.mark28, ByShape.mark53, ByShape.template112, [
       (EN.Certificate.SharedKeys.v19405,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove111),
       (EN.Certificate.SharedKeys.v27561,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove424)]⟩,
     ⟨(blockIndex 28), (blockIndex 54), ByShape.mark28, ByShape.mark54, ByShape.template112, [
       (EN.Certificate.SharedKeys.v19413,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove111),
       (EN.Certificate.SharedKeys.v27570,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove424)]⟩,
     ⟨(blockIndex 28), (blockIndex 55), ByShape.mark28, ByShape.mark55, ByShape.template112, [
       (EN.Certificate.SharedKeys.v19414,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove111),
       (EN.Certificate.SharedKeys.v27585,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove424)]⟩,
     ⟨(blockIndex 28), (blockIndex 56), ByShape.mark28, ByShape.mark56, ByShape.template112, [
       (EN.Certificate.SharedKeys.v19415,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove111),
       (EN.Certificate.SharedKeys.v27591,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove424)]⟩,
     ⟨(blockIndex 28), (blockIndex 57), ByShape.mark28, ByShape.mark57, ByShape.template112, [
       (EN.Certificate.SharedKeys.v19414,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove112),
       (EN.Certificate.SharedKeys.v27578,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove424)]⟩,
     ⟨(blockIndex 28), (blockIndex 58), ByShape.mark28, ByShape.mark58, ByShape.template112, [
       (EN.Certificate.SharedKeys.v19411,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove111),
       (EN.Certificate.SharedKeys.v27600,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove424)]⟩,
     ⟨(blockIndex 28), (blockIndex 59), ByShape.mark28, ByShape.mark59, ByShape.template112, [
       (EN.Certificate.SharedKeys.v19416,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove111),
       (EN.Certificate.SharedKeys.v27602,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove424)]⟩,
     ⟨(blockIndex 28), (blockIndex 60), ByShape.mark28, ByShape.mark60, ByShape.template112, [
       (EN.Certificate.SharedKeys.v19416,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove112),
       (EN.Certificate.SharedKeys.v27601,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove424)]⟩,
     ⟨(blockIndex 28), (blockIndex 61), ByShape.mark28, ByShape.mark61, ByShape.template113, [
       (EN.Certificate.SharedKeys.v18635,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove124),
       (EN.Certificate.SharedKeys.v28284,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove432)]⟩,
     ⟨(blockIndex 28), (blockIndex 62), ByShape.mark28, ByShape.mark62, ByShape.template113, [
       (EN.Certificate.SharedKeys.v18652,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove124),
       (EN.Certificate.SharedKeys.v28292,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove431)]⟩,
     ⟨(blockIndex 28), (blockIndex 63), ByShape.mark28, ByShape.mark63, ByShape.template113, [
       (EN.Certificate.SharedKeys.v18653,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove124),
       (EN.Certificate.SharedKeys.v28299,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove431)]⟩,
     ⟨(blockIndex 28), (blockIndex 64), ByShape.mark28, ByShape.mark64, ByShape.template113, [
       (EN.Certificate.SharedKeys.v18654,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove124),
       (EN.Certificate.SharedKeys.v28304,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove432)]⟩,
     ⟨(blockIndex 28), (blockIndex 65), ByShape.mark28, ByShape.mark65, ByShape.template113, [
       (EN.Certificate.SharedKeys.v18650,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove124),
       (EN.Certificate.SharedKeys.v28303,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove432)]⟩,
     ⟨(blockIndex 28), (blockIndex 66), ByShape.mark28, ByShape.mark66, ByShape.template113, [
       (EN.Certificate.SharedKeys.v18643,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove124),
       (EN.Certificate.SharedKeys.v28289,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove432)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives2432
end

section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives2464


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 28), (blockIndex 67), ByShape.mark28, ByShape.mark67, ByShape.template113, [
      (EN.Certificate.SharedKeys.v18655,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove124),
      (EN.Certificate.SharedKeys.v28307,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove432)]⟩,
     ⟨(blockIndex 28), (blockIndex 68), ByShape.mark28, ByShape.mark68, ByShape.template113, [
       (EN.Certificate.SharedKeys.v18656,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove124),
       (EN.Certificate.SharedKeys.v28305,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove432)]⟩,
     ⟨(blockIndex 28), (blockIndex 69), ByShape.mark28, ByShape.mark69, ByShape.template114, [
       (EN.Certificate.SharedKeys.v19552,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove127),
       (EN.Certificate.SharedKeys.v28374,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove434)]⟩,
     ⟨(blockIndex 28), (blockIndex 70), ByShape.mark28, ByShape.mark70, ByShape.template114, [
       (EN.Certificate.SharedKeys.v19571,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove127),
       (EN.Certificate.SharedKeys.v28384,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove434)]⟩,
     ⟨(blockIndex 28), (blockIndex 71), ByShape.mark28, ByShape.mark71, ByShape.template114, [
       (EN.Certificate.SharedKeys.v19573,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove127),
       (EN.Certificate.SharedKeys.v28401,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove434)]⟩,
     ⟨(blockIndex 28), (blockIndex 72), ByShape.mark28, ByShape.mark72, ByShape.template114, [
       (EN.Certificate.SharedKeys.v19574,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove127),
       (EN.Certificate.SharedKeys.v28408,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove434)]⟩,
     ⟨(blockIndex 28), (blockIndex 73), ByShape.mark28, ByShape.mark73, ByShape.template114, [
       (EN.Certificate.SharedKeys.v19572,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove127),
       (EN.Certificate.SharedKeys.v28393,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove434)]⟩,
     ⟨(blockIndex 28), (blockIndex 74), ByShape.mark28, ByShape.mark74, ByShape.template114, [
       (EN.Certificate.SharedKeys.v19569,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove127),
       (EN.Certificate.SharedKeys.v28423,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove434)]⟩,
     ⟨(blockIndex 28), (blockIndex 75), ByShape.mark28, ByShape.mark75, ByShape.template114, [
       (EN.Certificate.SharedKeys.v19561,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove127),
       (EN.Certificate.SharedKeys.v28414,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove434)]⟩,
     ⟨(blockIndex 28), (blockIndex 76), ByShape.mark28, ByShape.mark76, ByShape.template114, [
       (EN.Certificate.SharedKeys.v19576,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove127),
       (EN.Certificate.SharedKeys.v28425,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove434)]⟩,
     ⟨(blockIndex 28), (blockIndex 77), ByShape.mark28, ByShape.mark77, ByShape.template114, [
       (EN.Certificate.SharedKeys.v19575,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove127),
       (EN.Certificate.SharedKeys.v28424,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove434)]⟩,
     ⟨(blockIndex 28), (blockIndex 116), ByShape.mark28, ByShape.mark116, ByShape.template115, [
       (EN.Certificate.SharedKeys.v22679,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove156),
       (EN.Certificate.SharedKeys.v31312,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove461)]⟩,
     ⟨(blockIndex 28), (blockIndex 117), ByShape.mark28, ByShape.mark117, ByShape.template115, [
       (EN.Certificate.SharedKeys.v22687,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove156),
       (EN.Certificate.SharedKeys.v31326,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove461)]⟩,
     ⟨(blockIndex 28), (blockIndex 119), ByShape.mark28, ByShape.mark119, ByShape.template115, [
       (EN.Certificate.SharedKeys.v22688,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove156),
       (EN.Certificate.SharedKeys.v31327,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove461)]⟩,
     ⟨(blockIndex 28), (blockIndex 120), ByShape.mark28, ByShape.mark120, ByShape.template115, [
       (EN.Certificate.SharedKeys.v22685,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove156),
       (EN.Certificate.SharedKeys.v31325,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove461)]⟩,
     ⟨(blockIndex 28), (blockIndex 121), ByShape.mark28, ByShape.mark121, ByShape.template115, [
       (EN.Certificate.SharedKeys.v22689,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove156),
       (EN.Certificate.SharedKeys.v31330,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove461)]⟩,
     ⟨(blockIndex 28), (blockIndex 122), ByShape.mark28, ByShape.mark122, ByShape.template115, [
       (EN.Certificate.SharedKeys.v22690,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove156),
       (EN.Certificate.SharedKeys.v31328,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove461)]⟩,
     ⟨(blockIndex 28), (blockIndex 124), ByShape.mark28, ByShape.mark124, ByShape.template116, [
       (EN.Certificate.SharedKeys.v23218,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove159),
       (EN.Certificate.SharedKeys.v31652,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove463)]⟩,
     ⟨(blockIndex 28), (blockIndex 125), ByShape.mark28, ByShape.mark125, ByShape.template116, [
       (EN.Certificate.SharedKeys.v23225,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove159),
       (EN.Certificate.SharedKeys.v31669,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove463)]⟩,
     ⟨(blockIndex 28), (blockIndex 127), ByShape.mark28, ByShape.mark127, ByShape.template116, [
       (EN.Certificate.SharedKeys.v23226,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove159),
       (EN.Certificate.SharedKeys.v31670,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove463)]⟩,
     ⟨(blockIndex 28), (blockIndex 128), ByShape.mark28, ByShape.mark128, ByShape.template116, [
       (EN.Certificate.SharedKeys.v23225,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove161),
       (EN.Certificate.SharedKeys.v31668,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove463)]⟩,
     ⟨(blockIndex 28), (blockIndex 129), ByShape.mark28, ByShape.mark129, ByShape.template116, [
       (EN.Certificate.SharedKeys.v23223,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove159),
       (EN.Certificate.SharedKeys.v31667,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove463)]⟩,
     ⟨(blockIndex 28), (blockIndex 130), ByShape.mark28, ByShape.mark130, ByShape.template116, [
       (EN.Certificate.SharedKeys.v23227,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove159),
       (EN.Certificate.SharedKeys.v31673,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove463)]⟩,
     ⟨(blockIndex 28), (blockIndex 131), ByShape.mark28, ByShape.mark131, ByShape.template116, [
       (EN.Certificate.SharedKeys.v23227,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove160),
       (EN.Certificate.SharedKeys.v31671,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove463)]⟩,
     ⟨(blockIndex 28), (blockIndex 133), ByShape.mark28, ByShape.mark133, ByShape.template117, [
       (EN.Certificate.SharedKeys.v22918,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v31352,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove467)]⟩,
     ⟨(blockIndex 28), (blockIndex 134), ByShape.mark28, ByShape.mark134, ByShape.template117, [
       (EN.Certificate.SharedKeys.v22933,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v31362,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove468)]⟩,
     ⟨(blockIndex 28), (blockIndex 136), ByShape.mark28, ByShape.mark136, ByShape.template117, [
       (EN.Certificate.SharedKeys.v22934,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v31363,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove468)]⟩,
     ⟨(blockIndex 28), (blockIndex 137), ByShape.mark28, ByShape.mark137, ByShape.template117, [
       (EN.Certificate.SharedKeys.v22931,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v31358,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove468)]⟩,
     ⟨(blockIndex 28), (blockIndex 138), ByShape.mark28, ByShape.mark138, ByShape.template117, [
       (EN.Certificate.SharedKeys.v22925,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v31351,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove468)]⟩,
     ⟨(blockIndex 28), (blockIndex 139), ByShape.mark28, ByShape.mark139, ByShape.template117, [
       (EN.Certificate.SharedKeys.v22935,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v31364,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove468)]⟩,
     ⟨(blockIndex 28), (blockIndex 140), ByShape.mark28, ByShape.mark140, ByShape.template117, [
       (EN.Certificate.SharedKeys.v22936,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v31360,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove468)]⟩,
     ⟨(blockIndex 28), (blockIndex 142), ByShape.mark28, ByShape.mark142, ByShape.template118, [
       (EN.Certificate.SharedKeys.v23282,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove173),
       (EN.Certificate.SharedKeys.v31701,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove470)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives2464
end

section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives2496


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 28), (blockIndex 143), ByShape.mark28, ByShape.mark143, ByShape.template118, [
      (EN.Certificate.SharedKeys.v23300,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove173),
      (EN.Certificate.SharedKeys.v31713,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove471)]⟩,
     ⟨(blockIndex 28), (blockIndex 145), ByShape.mark28, ByShape.mark145, ByShape.template118, [
       (EN.Certificate.SharedKeys.v23301,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove173),
       (EN.Certificate.SharedKeys.v31714,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove471)]⟩,
     ⟨(blockIndex 28), (blockIndex 146), ByShape.mark28, ByShape.mark146, ByShape.template118, [
       (EN.Certificate.SharedKeys.v23299,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove173),
       (EN.Certificate.SharedKeys.v31710,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove471)]⟩,
     ⟨(blockIndex 28), (blockIndex 147), ByShape.mark28, ByShape.mark147, ByShape.template118, [
       (EN.Certificate.SharedKeys.v23297,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove173),
       (EN.Certificate.SharedKeys.v31708,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove471)]⟩,
     ⟨(blockIndex 28), (blockIndex 148), ByShape.mark28, ByShape.mark148, ByShape.template118, [
       (EN.Certificate.SharedKeys.v23290,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove173),
       (EN.Certificate.SharedKeys.v31700,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove471)]⟩,
     ⟨(blockIndex 28), (blockIndex 149), ByShape.mark28, ByShape.mark149, ByShape.template118, [
       (EN.Certificate.SharedKeys.v23303,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove173),
       (EN.Certificate.SharedKeys.v31715,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove471)]⟩,
     ⟨(blockIndex 28), (blockIndex 150), ByShape.mark28, ByShape.mark150, ByShape.template118, [
       (EN.Certificate.SharedKeys.v23302,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove173),
       (EN.Certificate.SharedKeys.v31711,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove471)]⟩,
     ⟨(blockIndex 28), (blockIndex 161), ByShape.mark28, ByShape.mark161, ByShape.template120, [
       (EN.Certificate.SharedKeys.v21766,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove208),
       (EN.Certificate.SharedKeys.v32065,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove525)]⟩,
     ⟨(blockIndex 28), (blockIndex 162), ByShape.mark28, ByShape.mark162, ByShape.template119, [
       (EN.Certificate.SharedKeys.v06133,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 28), (blockIndex 163), ByShape.mark28, ByShape.mark163, ByShape.template120, [
       (EN.Certificate.SharedKeys.v21770,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove208),
       (EN.Certificate.SharedKeys.v32069,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove525)]⟩,
     ⟨(blockIndex 28), (blockIndex 164), ByShape.mark28, ByShape.mark164, ByShape.template120, [
       (EN.Certificate.SharedKeys.v21768,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove209),
       (EN.Certificate.SharedKeys.v32066,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove525)]⟩,
     ⟨(blockIndex 28), (blockIndex 165), ByShape.mark28, ByShape.mark165, ByShape.template121, [
       (EN.Certificate.SharedKeys.v24176,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove210),
       (EN.Certificate.SharedKeys.v32525,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove526)]⟩,
     ⟨(blockIndex 28), (blockIndex 166), ByShape.mark28, ByShape.mark166, ByShape.template121, [
       (EN.Certificate.SharedKeys.v24186,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove210),
       (EN.Certificate.SharedKeys.v32537,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove526)]⟩,
     ⟨(blockIndex 28), (blockIndex 168), ByShape.mark28, ByShape.mark168, ByShape.template121, [
       (EN.Certificate.SharedKeys.v24185,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove210),
       (EN.Certificate.SharedKeys.v32538,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove526)]⟩,
     ⟨(blockIndex 28), (blockIndex 169), ByShape.mark28, ByShape.mark169, ByShape.template121, [
       (EN.Certificate.SharedKeys.v24187,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove210),
       (EN.Certificate.SharedKeys.v32528,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove527)]⟩,
     ⟨(blockIndex 28), (blockIndex 170), ByShape.mark28, ByShape.mark170, ByShape.template121, [
       (EN.Certificate.SharedKeys.v24183,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove210),
       (EN.Certificate.SharedKeys.v32533,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove526)]⟩,
     ⟨(blockIndex 28), (blockIndex 171), ByShape.mark28, ByShape.mark171, ByShape.template121, [
       (EN.Certificate.SharedKeys.v24189,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove210),
       (EN.Certificate.SharedKeys.v32539,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove526)]⟩,
     ⟨(blockIndex 28), (blockIndex 172), ByShape.mark28, ByShape.mark172, ByShape.template121, [
       (EN.Certificate.SharedKeys.v24188,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove210),
       (EN.Certificate.SharedKeys.v32535,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove526)]⟩,
     ⟨(blockIndex 28), (blockIndex 173), ByShape.mark28, ByShape.mark173, ByShape.template122, [
       (EN.Certificate.SharedKeys.v22109,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove217),
       (EN.Certificate.SharedKeys.v32092,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove536)]⟩,
     ⟨(blockIndex 28), (blockIndex 174), ByShape.mark28, ByShape.mark174, ByShape.template122, [
       (EN.Certificate.SharedKeys.v22114,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove217),
       (EN.Certificate.SharedKeys.v32103,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove536)]⟩,
     ⟨(blockIndex 28), (blockIndex 176), ByShape.mark28, ByShape.mark176, ByShape.template122, [
       (EN.Certificate.SharedKeys.v22112,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove217),
       (EN.Certificate.SharedKeys.v32104,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove536)]⟩,
     ⟨(blockIndex 28), (blockIndex 177), ByShape.mark28, ByShape.mark177, ByShape.template122, [
       (EN.Certificate.SharedKeys.v22108,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove217),
       (EN.Certificate.SharedKeys.v32099,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove536)]⟩,
     ⟨(blockIndex 28), (blockIndex 178), ByShape.mark28, ByShape.mark178, ByShape.template122, [
       (EN.Certificate.SharedKeys.v22110,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove217),
       (EN.Certificate.SharedKeys.v32084,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove536)]⟩,
     ⟨(blockIndex 28), (blockIndex 179), ByShape.mark28, ByShape.mark179, ByShape.template122, [
       (EN.Certificate.SharedKeys.v22115,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove217),
       (EN.Certificate.SharedKeys.v32105,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove536)]⟩,
     ⟨(blockIndex 28), (blockIndex 180), ByShape.mark28, ByShape.mark180, ByShape.template122, [
       (EN.Certificate.SharedKeys.v22113,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove217),
       (EN.Certificate.SharedKeys.v32101,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove536)]⟩,
     ⟨(blockIndex 28), (blockIndex 181), ByShape.mark28, ByShape.mark181, ByShape.template123, [
       (EN.Certificate.SharedKeys.v24294,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove219),
       (EN.Certificate.SharedKeys.v32560,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove539)]⟩,
     ⟨(blockIndex 28), (blockIndex 182), ByShape.mark28, ByShape.mark182, ByShape.template123, [
       (EN.Certificate.SharedKeys.v24303,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove219),
       (EN.Certificate.SharedKeys.v32572,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove539)]⟩,
     ⟨(blockIndex 28), (blockIndex 184), ByShape.mark28, ByShape.mark184, ByShape.template123, [
       (EN.Certificate.SharedKeys.v24304,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove219),
       (EN.Certificate.SharedKeys.v32573,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove539)]⟩,
     ⟨(blockIndex 28), (blockIndex 185), ByShape.mark28, ByShape.mark185, ByShape.template123, [
       (EN.Certificate.SharedKeys.v24305,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove219),
       (EN.Certificate.SharedKeys.v32563,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove540)]⟩,
     ⟨(blockIndex 28), (blockIndex 186), ByShape.mark28, ByShape.mark186, ByShape.template123, [
       (EN.Certificate.SharedKeys.v24300,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove219),
       (EN.Certificate.SharedKeys.v32568,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove539)]⟩,
     ⟨(blockIndex 28), (blockIndex 187), ByShape.mark28, ByShape.mark187, ByShape.template123, [
       (EN.Certificate.SharedKeys.v24301,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove219),
       (EN.Certificate.SharedKeys.v32554,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove539)]⟩,
     ⟨(blockIndex 28), (blockIndex 188), ByShape.mark28, ByShape.mark188, ByShape.template123, [
       (EN.Certificate.SharedKeys.v24306,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove219),
       (EN.Certificate.SharedKeys.v32574,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove539)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives2496
end

section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives2528


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 28), (blockIndex 189), ByShape.mark28, ByShape.mark189, ByShape.template123, [
      (EN.Certificate.SharedKeys.v24307,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove219),
      (EN.Certificate.SharedKeys.v32570,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove539)]⟩,
     ⟨(blockIndex 28), (blockIndex 190), ByShape.mark28, ByShape.mark190, ByShape.template124, [
       (EN.Certificate.SharedKeys.v25739,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove233),
       (EN.Certificate.SharedKeys.v32615,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove555)]⟩,
     ⟨(blockIndex 28), (blockIndex 191), ByShape.mark28, ByShape.mark191, ByShape.template124, [
       (EN.Certificate.SharedKeys.v25749,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove233),
       (EN.Certificate.SharedKeys.v32623,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove555)]⟩,
     ⟨(blockIndex 28), (blockIndex 192), ByShape.mark28, ByShape.mark192, ByShape.template124, [
       (EN.Certificate.SharedKeys.v25753,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove233),
       (EN.Certificate.SharedKeys.v32624,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove555)]⟩,
     ⟨(blockIndex 28), (blockIndex 193), ByShape.mark28, ByShape.mark193, ByShape.template124, [
       (EN.Certificate.SharedKeys.v25752,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove233),
       (EN.Certificate.SharedKeys.v32625,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove555)]⟩,
     ⟨(blockIndex 28), (blockIndex 194), ByShape.mark28, ByShape.mark194, ByShape.template124, [
       (EN.Certificate.SharedKeys.v25747,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove233),
       (EN.Certificate.SharedKeys.v32621,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove555)]⟩,
     ⟨(blockIndex 28), (blockIndex 195), ByShape.mark28, ByShape.mark195, ByShape.template124, [
       (EN.Certificate.SharedKeys.v25751,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove233),
       (EN.Certificate.SharedKeys.v32626,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove555)]⟩,
     ⟨(blockIndex 28), (blockIndex 196), ByShape.mark28, ByShape.mark196, ByShape.template124, [
       (EN.Certificate.SharedKeys.v25750,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove233),
       (EN.Certificate.SharedKeys.v32591,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove555)]⟩,
     ⟨(blockIndex 28), (blockIndex 197), ByShape.mark28, ByShape.mark197, ByShape.template124, [
       (EN.Certificate.SharedKeys.v25754,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove233),
       (EN.Certificate.SharedKeys.v32600,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove555)]⟩,
     ⟨(blockIndex 28), (blockIndex 198), ByShape.mark28, ByShape.mark198, ByShape.template125, [
       (EN.Certificate.SharedKeys.v26543,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove235),
       (EN.Certificate.SharedKeys.v32747,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove558)]⟩,
     ⟨(blockIndex 28), (blockIndex 199), ByShape.mark28, ByShape.mark199, ByShape.template125, [
       (EN.Certificate.SharedKeys.v26554,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove235),
       (EN.Certificate.SharedKeys.v32755,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove558)]⟩,
     ⟨(blockIndex 28), (blockIndex 200), ByShape.mark28, ByShape.mark200, ByShape.template125, [
       (EN.Certificate.SharedKeys.v26557,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove235),
       (EN.Certificate.SharedKeys.v32756,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove558)]⟩,
     ⟨(blockIndex 28), (blockIndex 201), ByShape.mark28, ByShape.mark201, ByShape.template125, [
       (EN.Certificate.SharedKeys.v26556,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove235),
       (EN.Certificate.SharedKeys.v32757,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove558)]⟩,
     ⟨(blockIndex 28), (blockIndex 202), ByShape.mark28, ByShape.mark202, ByShape.template125, [
       (EN.Certificate.SharedKeys.v26555,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove235),
       (EN.Certificate.SharedKeys.v32713,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove558)]⟩,
     ⟨(blockIndex 28), (blockIndex 203), ByShape.mark28, ByShape.mark203, ByShape.template125, [
       (EN.Certificate.SharedKeys.v26552,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove235),
       (EN.Certificate.SharedKeys.v32753,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove558)]⟩,
     ⟨(blockIndex 28), (blockIndex 204), ByShape.mark28, ByShape.mark204, ByShape.template125, [
       (EN.Certificate.SharedKeys.v26559,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove235),
       (EN.Certificate.SharedKeys.v32758,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove558)]⟩,
     ⟨(blockIndex 28), (blockIndex 205), ByShape.mark28, ByShape.mark205, ByShape.template125, [
       (EN.Certificate.SharedKeys.v26558,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove235),
       (EN.Certificate.SharedKeys.v32723,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove558)]⟩,
     ⟨(blockIndex 28), (blockIndex 206), ByShape.mark28, ByShape.mark206, ByShape.template125, [
       (EN.Certificate.SharedKeys.v26560,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove235),
       (EN.Certificate.SharedKeys.v32732,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove558)]⟩,
     ⟨(blockIndex 28), (blockIndex 207), ByShape.mark28, ByShape.mark207, ByShape.template126, [
       (EN.Certificate.SharedKeys.v25867,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove240),
       (EN.Certificate.SharedKeys.v32681,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove563)]⟩,
     ⟨(blockIndex 28), (blockIndex 208), ByShape.mark28, ByShape.mark208, ByShape.template126, [
       (EN.Certificate.SharedKeys.v25886,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove240),
       (EN.Certificate.SharedKeys.v32689,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove563)]⟩,
     ⟨(blockIndex 28), (blockIndex 209), ByShape.mark28, ByShape.mark209, ByShape.template126, [
       (EN.Certificate.SharedKeys.v25888,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove240),
       (EN.Certificate.SharedKeys.v32690,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove563)]⟩,
     ⟨(blockIndex 28), (blockIndex 210), ByShape.mark28, ByShape.mark210, ByShape.template126, [
       (EN.Certificate.SharedKeys.v25887,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove240),
       (EN.Certificate.SharedKeys.v32691,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove563)]⟩,
     ⟨(blockIndex 28), (blockIndex 211), ByShape.mark28, ByShape.mark211, ByShape.template126, [
       (EN.Certificate.SharedKeys.v25884,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove240),
       (EN.Certificate.SharedKeys.v32687,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove563)]⟩,
     ⟨(blockIndex 28), (blockIndex 212), ByShape.mark28, ByShape.mark212, ByShape.template126, [
       (EN.Certificate.SharedKeys.v25876,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove240),
       (EN.Certificate.SharedKeys.v32647,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove563)]⟩,
     ⟨(blockIndex 28), (blockIndex 213), ByShape.mark28, ByShape.mark213, ByShape.template126, [
       (EN.Certificate.SharedKeys.v25890,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove240),
       (EN.Certificate.SharedKeys.v32692,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove563)]⟩,
     ⟨(blockIndex 28), (blockIndex 214), ByShape.mark28, ByShape.mark214, ByShape.template126, [
       (EN.Certificate.SharedKeys.v25889,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove240),
       (EN.Certificate.SharedKeys.v32657,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove563)]⟩,
     ⟨(blockIndex 28), (blockIndex 215), ByShape.mark28, ByShape.mark215, ByShape.template126, [
       (EN.Certificate.SharedKeys.v25891,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove240),
       (EN.Certificate.SharedKeys.v32666,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove563)]⟩,
     ⟨(blockIndex 28), (blockIndex 216), ByShape.mark28, ByShape.mark216, ByShape.template127, [
       (EN.Certificate.SharedKeys.v26775,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove242),
       (EN.Certificate.SharedKeys.v32825,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove566)]⟩,
     ⟨(blockIndex 28), (blockIndex 217), ByShape.mark28, ByShape.mark217, ByShape.template127, [
       (EN.Certificate.SharedKeys.v26796,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove242),
       (EN.Certificate.SharedKeys.v32833,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove566)]⟩,
     ⟨(blockIndex 28), (blockIndex 218), ByShape.mark28, ByShape.mark218, ByShape.template127, [
       (EN.Certificate.SharedKeys.v26799,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove242),
       (EN.Certificate.SharedKeys.v32834,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove566)]⟩,
     ⟨(blockIndex 28), (blockIndex 219), ByShape.mark28, ByShape.mark219, ByShape.template127, [
       (EN.Certificate.SharedKeys.v26798,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove242),
       (EN.Certificate.SharedKeys.v32835,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove566)]⟩,
     ⟨(blockIndex 28), (blockIndex 220), ByShape.mark28, ByShape.mark220, ByShape.template127, [
       (EN.Certificate.SharedKeys.v26797,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove242),
       (EN.Certificate.SharedKeys.v32791,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove566)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives2528
end
end

section
section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives2560


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 28), (blockIndex 221), ByShape.mark28, ByShape.mark221, ByShape.template127, [
      (EN.Certificate.SharedKeys.v26794,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove242),
      (EN.Certificate.SharedKeys.v32831,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove566)]⟩,
     ⟨(blockIndex 28), (blockIndex 222), ByShape.mark28, ByShape.mark222, ByShape.template127, [
       (EN.Certificate.SharedKeys.v26785,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove242),
       (EN.Certificate.SharedKeys.v32780,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove566)]⟩,
     ⟨(blockIndex 28), (blockIndex 223), ByShape.mark28, ByShape.mark223, ByShape.template127, [
       (EN.Certificate.SharedKeys.v26801,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove242),
       (EN.Certificate.SharedKeys.v32836,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove566)]⟩,
     ⟨(blockIndex 28), (blockIndex 224), ByShape.mark28, ByShape.mark224, ByShape.template127, [
       (EN.Certificate.SharedKeys.v26800,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove242),
       (EN.Certificate.SharedKeys.v32801,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove566)]⟩,
     ⟨(blockIndex 28), (blockIndex 225), ByShape.mark28, ByShape.mark225, ByShape.template127, [
       (EN.Certificate.SharedKeys.v26802,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove242),
       (EN.Certificate.SharedKeys.v32810,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove566)]⟩,
     ⟨(blockIndex 28), (blockIndex 262), ByShape.mark28, ByShape.mark262, ByShape.template128, [
       (EN.Certificate.SharedKeys.v30418,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove313),
       (EN.Certificate.SharedKeys.v32879,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove623)]⟩,
     ⟨(blockIndex 28), (blockIndex 263), ByShape.mark28, ByShape.mark263, ByShape.template128, [
       (EN.Certificate.SharedKeys.v30427,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove313),
       (EN.Certificate.SharedKeys.v32886,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove623)]⟩,
     ⟨(blockIndex 28), (blockIndex 265), ByShape.mark28, ByShape.mark265, ByShape.template128, [
       (EN.Certificate.SharedKeys.v30428,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove313),
       (EN.Certificate.SharedKeys.v32887,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove623)]⟩,
     ⟨(blockIndex 28), (blockIndex 266), ByShape.mark28, ByShape.mark266, ByShape.template128, [
       (EN.Certificate.SharedKeys.v30425,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove313),
       (EN.Certificate.SharedKeys.v32884,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove623)]⟩,
     ⟨(blockIndex 28), (blockIndex 267), ByShape.mark28, ByShape.mark267, ByShape.template128, [
       (EN.Certificate.SharedKeys.v30431,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove313),
       (EN.Certificate.SharedKeys.v32888,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove623)]⟩,
     ⟨(blockIndex 28), (blockIndex 268), ByShape.mark28, ByShape.mark268, ByShape.template128, [
       (EN.Certificate.SharedKeys.v30429,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove313),
       (EN.Certificate.SharedKeys.v32857,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove623)]⟩,
     ⟨(blockIndex 28), (blockIndex 270), ByShape.mark28, ByShape.mark270, ByShape.template128, [
       (EN.Certificate.SharedKeys.v30430,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove313),
       (EN.Certificate.SharedKeys.v32866,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove623)]⟩,
     ⟨(blockIndex 28), (blockIndex 271), ByShape.mark28, ByShape.mark271, ByShape.template129, [
       (EN.Certificate.SharedKeys.v30892,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v32995,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove627)]⟩,
     ⟨(blockIndex 28), (blockIndex 272), ByShape.mark28, ByShape.mark272, ByShape.template129, [
       (EN.Certificate.SharedKeys.v30903,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v33002,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove627)]⟩,
     ⟨(blockIndex 28), (blockIndex 274), ByShape.mark28, ByShape.mark274, ByShape.template129, [
       (EN.Certificate.SharedKeys.v30904,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v33003,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove627)]⟩,
     ⟨(blockIndex 28), (blockIndex 275), ByShape.mark28, ByShape.mark275, ByShape.template129, [
       (EN.Certificate.SharedKeys.v30902,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v32963,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove627)]⟩,
     ⟨(blockIndex 28), (blockIndex 276), ByShape.mark28, ByShape.mark276, ByShape.template129, [
       (EN.Certificate.SharedKeys.v30900,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v33000,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove627)]⟩,
     ⟨(blockIndex 28), (blockIndex 277), ByShape.mark28, ByShape.mark277, ByShape.template129, [
       (EN.Certificate.SharedKeys.v30907,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v33004,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove627)]⟩,
     ⟨(blockIndex 28), (blockIndex 278), ByShape.mark28, ByShape.mark278, ByShape.template129, [
       (EN.Certificate.SharedKeys.v30905,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v32973,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove627)]⟩,
     ⟨(blockIndex 28), (blockIndex 280), ByShape.mark28, ByShape.mark280, ByShape.template129, [
       (EN.Certificate.SharedKeys.v30906,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v32982,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove627)]⟩,
     ⟨(blockIndex 28), (blockIndex 281), ByShape.mark28, ByShape.mark281, ByShape.template130, [
       (EN.Certificate.SharedKeys.v30458,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove321),
       (EN.Certificate.SharedKeys.v32937,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove639)]⟩,
     ⟨(blockIndex 28), (blockIndex 282), ByShape.mark28, ByShape.mark282, ByShape.template130, [
       (EN.Certificate.SharedKeys.v30467,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove321),
       (EN.Certificate.SharedKeys.v32944,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove639)]⟩,
     ⟨(blockIndex 28), (blockIndex 284), ByShape.mark28, ByShape.mark284, ByShape.template130, [
       (EN.Certificate.SharedKeys.v30468,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove321),
       (EN.Certificate.SharedKeys.v32945,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove639)]⟩,
     ⟨(blockIndex 28), (blockIndex 285), ByShape.mark28, ByShape.mark285, ByShape.template130, [
       (EN.Certificate.SharedKeys.v30465,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove321),
       (EN.Certificate.SharedKeys.v32942,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove639)]⟩,
     ⟨(blockIndex 28), (blockIndex 286), ByShape.mark28, ByShape.mark286, ByShape.template130, [
       (EN.Certificate.SharedKeys.v30458,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove322),
       (EN.Certificate.SharedKeys.v32905,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove639)]⟩,
     ⟨(blockIndex 28), (blockIndex 287), ByShape.mark28, ByShape.mark287, ByShape.template130, [
       (EN.Certificate.SharedKeys.v30469,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove321),
       (EN.Certificate.SharedKeys.v32946,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove639)]⟩,
     ⟨(blockIndex 28), (blockIndex 288), ByShape.mark28, ByShape.mark288, ByShape.template130, [
       (EN.Certificate.SharedKeys.v30467,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove322),
       (EN.Certificate.SharedKeys.v32915,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove639)]⟩,
     ⟨(blockIndex 28), (blockIndex 290), ByShape.mark28, ByShape.mark290, ByShape.template130, [
       (EN.Certificate.SharedKeys.v30468,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove322),
       (EN.Certificate.SharedKeys.v32924,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove639)]⟩,
     ⟨(blockIndex 28), (blockIndex 291), ByShape.mark28, ByShape.mark291, ByShape.template131, [
       (EN.Certificate.SharedKeys.v30941,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove324),
       (EN.Certificate.SharedKeys.v33064,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove645)]⟩,
     ⟨(blockIndex 28), (blockIndex 292), ByShape.mark28, ByShape.mark292, ByShape.template131, [
       (EN.Certificate.SharedKeys.v30952,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove324),
       (EN.Certificate.SharedKeys.v33071,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove645)]⟩,
     ⟨(blockIndex 28), (blockIndex 294), ByShape.mark28, ByShape.mark294, ByShape.template131, [
       (EN.Certificate.SharedKeys.v30953,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove324),
       (EN.Certificate.SharedKeys.v33072,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove645)]⟩,
     ⟨(blockIndex 28), (blockIndex 295), ByShape.mark28, ByShape.mark295, ByShape.template131, [
       (EN.Certificate.SharedKeys.v30951,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove324),
       (EN.Certificate.SharedKeys.v33032,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove645)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives2560
end

section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives2592


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 28), (blockIndex 296), ByShape.mark28, ByShape.mark296, ByShape.template131, [
      (EN.Certificate.SharedKeys.v30949,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove324),
      (EN.Certificate.SharedKeys.v33069,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove645)]⟩,
     ⟨(blockIndex 28), (blockIndex 297), ByShape.mark28, ByShape.mark297, ByShape.template131, [
       (EN.Certificate.SharedKeys.v30941,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove325),
       (EN.Certificate.SharedKeys.v33022,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove645)]⟩,
     ⟨(blockIndex 28), (blockIndex 298), ByShape.mark28, ByShape.mark298, ByShape.template131, [
       (EN.Certificate.SharedKeys.v30954,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove324),
       (EN.Certificate.SharedKeys.v33073,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove645)]⟩,
     ⟨(blockIndex 28), (blockIndex 299), ByShape.mark28, ByShape.mark299, ByShape.template131, [
       (EN.Certificate.SharedKeys.v30952,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove325),
       (EN.Certificate.SharedKeys.v33042,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove645)]⟩,
     ⟨(blockIndex 28), (blockIndex 301), ByShape.mark28, ByShape.mark301, ByShape.template131, [
       (EN.Certificate.SharedKeys.v30953,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove325),
       (EN.Certificate.SharedKeys.v33051,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove645)]⟩,
     ⟨(blockIndex 29), (blockIndex 29), ByShape.mark29, ByShape.mark29, ByShape.template107, [
       (EN.Certificate.SharedKeys.v16539,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove96),
       (EN.Certificate.SharedKeys.v25143,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove414)]⟩,
     ⟨(blockIndex 29), (blockIndex 30), ByShape.mark29, ByShape.mark30, ByShape.template108, [
       (EN.Certificate.SharedKeys.v06161,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 29), (blockIndex 31), ByShape.mark29, ByShape.mark31, ByShape.template107, [
       (EN.Certificate.SharedKeys.v16542,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove96),
       (EN.Certificate.SharedKeys.v25148,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove414)]⟩,
     ⟨(blockIndex 29), (blockIndex 32), ByShape.mark29, ByShape.mark32, ByShape.template109, [
       (EN.Certificate.SharedKeys.v17298,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove98),
       (EN.Certificate.SharedKeys.v25197,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove416)]⟩,
     ⟨(blockIndex 29), (blockIndex 33), ByShape.mark29, ByShape.mark33, ByShape.template109, [
       (EN.Certificate.SharedKeys.v17310,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove98),
       (EN.Certificate.SharedKeys.v25206,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove416)]⟩,
     ⟨(blockIndex 29), (blockIndex 35), ByShape.mark29, ByShape.mark35, ByShape.template109, [
       (EN.Certificate.SharedKeys.v17311,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove98),
       (EN.Certificate.SharedKeys.v25219,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove416)]⟩,
     ⟨(blockIndex 29), (blockIndex 36), ByShape.mark29, ByShape.mark36, ByShape.template109, [
       (EN.Certificate.SharedKeys.v17311,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove99),
       (EN.Certificate.SharedKeys.v25213,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove416)]⟩,
     ⟨(blockIndex 29), (blockIndex 37), ByShape.mark29, ByShape.mark37, ByShape.template109, [
       (EN.Certificate.SharedKeys.v17304,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove98),
       (EN.Certificate.SharedKeys.v25229,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove416)]⟩,
     ⟨(blockIndex 29), (blockIndex 38), ByShape.mark29, ByShape.mark38, ByShape.template109, [
       (EN.Certificate.SharedKeys.v17304,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove99),
       (EN.Certificate.SharedKeys.v25224,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove416)]⟩,
     ⟨(blockIndex 29), (blockIndex 39), ByShape.mark29, ByShape.mark39, ByShape.template109, [
       (EN.Certificate.SharedKeys.v17312,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove98),
       (EN.Certificate.SharedKeys.v25230,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove416)]⟩,
     ⟨(blockIndex 29), (blockIndex 48), ByShape.mark29, ByShape.mark48, ByShape.template110, [
       (EN.Certificate.SharedKeys.v06115,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove15)]⟩,
     ⟨(blockIndex 29), (blockIndex 49), ByShape.mark29, ByShape.mark49, ByShape.template111, [
       (EN.Certificate.SharedKeys.v18395,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove109),
       (EN.Certificate.SharedKeys.v27436,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove422)]⟩,
     ⟨(blockIndex 29), (blockIndex 52), ByShape.mark29, ByShape.mark52, ByShape.template111, [
       (EN.Certificate.SharedKeys.v18401,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove109),
       (EN.Certificate.SharedKeys.v27437,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove422)]⟩,
     ⟨(blockIndex 29), (blockIndex 53), ByShape.mark29, ByShape.mark53, ByShape.template112, [
       (EN.Certificate.SharedKeys.v19406,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove111),
       (EN.Certificate.SharedKeys.v27560,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove424)]⟩,
     ⟨(blockIndex 29), (blockIndex 54), ByShape.mark29, ByShape.mark54, ByShape.template112, [
       (EN.Certificate.SharedKeys.v19418,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove111),
       (EN.Certificate.SharedKeys.v27569,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove424)]⟩,
     ⟨(blockIndex 29), (blockIndex 55), ByShape.mark29, ByShape.mark55, ByShape.template112, [
       (EN.Certificate.SharedKeys.v19419,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove111),
       (EN.Certificate.SharedKeys.v27584,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove424)]⟩,
     ⟨(blockIndex 29), (blockIndex 56), ByShape.mark29, ByShape.mark56, ByShape.template112, [
       (EN.Certificate.SharedKeys.v19420,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove111),
       (EN.Certificate.SharedKeys.v27590,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove424)]⟩,
     ⟨(blockIndex 29), (blockIndex 57), ByShape.mark29, ByShape.mark57, ByShape.template112, [
       (EN.Certificate.SharedKeys.v19419,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove112),
       (EN.Certificate.SharedKeys.v27577,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove424)]⟩,
     ⟨(blockIndex 29), (blockIndex 58), ByShape.mark29, ByShape.mark58, ByShape.template112, [
       (EN.Certificate.SharedKeys.v19412,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove111),
       (EN.Certificate.SharedKeys.v27596,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove424)]⟩,
     ⟨(blockIndex 29), (blockIndex 59), ByShape.mark29, ByShape.mark59, ByShape.template112, [
       (EN.Certificate.SharedKeys.v19421,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove111),
       (EN.Certificate.SharedKeys.v27598,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove424)]⟩,
     ⟨(blockIndex 29), (blockIndex 60), ByShape.mark29, ByShape.mark60, ByShape.template112, [
       (EN.Certificate.SharedKeys.v19421,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove112),
       (EN.Certificate.SharedKeys.v27597,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove424)]⟩,
     ⟨(blockIndex 29), (blockIndex 61), ByShape.mark29, ByShape.mark61, ByShape.template113, [
       (EN.Certificate.SharedKeys.v18636,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove124),
       (EN.Certificate.SharedKeys.v28283,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove432)]⟩,
     ⟨(blockIndex 29), (blockIndex 62), ByShape.mark29, ByShape.mark62, ByShape.template113, [
       (EN.Certificate.SharedKeys.v18658,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove124),
       (EN.Certificate.SharedKeys.v28291,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove431)]⟩,
     ⟨(blockIndex 29), (blockIndex 63), ByShape.mark29, ByShape.mark63, ByShape.template113, [
       (EN.Certificate.SharedKeys.v18659,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove124),
       (EN.Certificate.SharedKeys.v28298,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove432)]⟩,
     ⟨(blockIndex 29), (blockIndex 64), ByShape.mark29, ByShape.mark64, ByShape.template113, [
       (EN.Certificate.SharedKeys.v18660,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove124),
       (EN.Certificate.SharedKeys.v28299,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove432)]⟩,
     ⟨(blockIndex 29), (blockIndex 65), ByShape.mark29, ByShape.mark65, ByShape.template113, [
       (EN.Certificate.SharedKeys.v18651,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove124),
       (EN.Certificate.SharedKeys.v28297,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove432)]⟩,
     ⟨(blockIndex 29), (blockIndex 66), ByShape.mark29, ByShape.mark66, ByShape.template113, [
       (EN.Certificate.SharedKeys.v18644,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove124),
       (EN.Certificate.SharedKeys.v28288,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove432)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives2592
end

section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives2624


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 29), (blockIndex 67), ByShape.mark29, ByShape.mark67, ByShape.template113, [
      (EN.Certificate.SharedKeys.v18661,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove124),
      (EN.Certificate.SharedKeys.v28302,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove432)]⟩,
     ⟨(blockIndex 29), (blockIndex 68), ByShape.mark29, ByShape.mark68, ByShape.template113, [
       (EN.Certificate.SharedKeys.v18662,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove124),
       (EN.Certificate.SharedKeys.v28300,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove432)]⟩,
     ⟨(blockIndex 29), (blockIndex 69), ByShape.mark29, ByShape.mark69, ByShape.template114, [
       (EN.Certificate.SharedKeys.v19553,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove127),
       (EN.Certificate.SharedKeys.v28373,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove434)]⟩,
     ⟨(blockIndex 29), (blockIndex 70), ByShape.mark29, ByShape.mark70, ByShape.template114, [
       (EN.Certificate.SharedKeys.v19578,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove127),
       (EN.Certificate.SharedKeys.v28383,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove434)]⟩,
     ⟨(blockIndex 29), (blockIndex 71), ByShape.mark29, ByShape.mark71, ByShape.template114, [
       (EN.Certificate.SharedKeys.v19580,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove127),
       (EN.Certificate.SharedKeys.v28400,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove434)]⟩,
     ⟨(blockIndex 29), (blockIndex 72), ByShape.mark29, ByShape.mark72, ByShape.template114, [
       (EN.Certificate.SharedKeys.v19581,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove127),
       (EN.Certificate.SharedKeys.v28407,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove434)]⟩,
     ⟨(blockIndex 29), (blockIndex 73), ByShape.mark29, ByShape.mark73, ByShape.template114, [
       (EN.Certificate.SharedKeys.v19579,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove127),
       (EN.Certificate.SharedKeys.v28392,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove434)]⟩,
     ⟨(blockIndex 29), (blockIndex 74), ByShape.mark29, ByShape.mark74, ByShape.template114, [
       (EN.Certificate.SharedKeys.v19570,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove127),
       (EN.Certificate.SharedKeys.v28419,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove434)]⟩,
     ⟨(blockIndex 29), (blockIndex 75), ByShape.mark29, ByShape.mark75, ByShape.template114, [
       (EN.Certificate.SharedKeys.v19562,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove127),
       (EN.Certificate.SharedKeys.v28413,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove434)]⟩,
     ⟨(blockIndex 29), (blockIndex 76), ByShape.mark29, ByShape.mark76, ByShape.template114, [
       (EN.Certificate.SharedKeys.v19583,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove127),
       (EN.Certificate.SharedKeys.v28421,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove434)]⟩,
     ⟨(blockIndex 29), (blockIndex 77), ByShape.mark29, ByShape.mark77, ByShape.template114, [
       (EN.Certificate.SharedKeys.v19582,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove127),
       (EN.Certificate.SharedKeys.v28420,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove434)]⟩,
     ⟨(blockIndex 29), (blockIndex 116), ByShape.mark29, ByShape.mark116, ByShape.template115, [
       (EN.Certificate.SharedKeys.v22680,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove156),
       (EN.Certificate.SharedKeys.v31311,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove461)]⟩,
     ⟨(blockIndex 29), (blockIndex 117), ByShape.mark29, ByShape.mark117, ByShape.template115, [
       (EN.Certificate.SharedKeys.v22692,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove156),
       (EN.Certificate.SharedKeys.v31320,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove461)]⟩,
     ⟨(blockIndex 29), (blockIndex 119), ByShape.mark29, ByShape.mark119, ByShape.template115, [
       (EN.Certificate.SharedKeys.v22693,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove156),
       (EN.Certificate.SharedKeys.v31321,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove461)]⟩,
     ⟨(blockIndex 29), (blockIndex 120), ByShape.mark29, ByShape.mark120, ByShape.template115, [
       (EN.Certificate.SharedKeys.v22686,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove156),
       (EN.Certificate.SharedKeys.v31319,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove461)]⟩,
     ⟨(blockIndex 29), (blockIndex 121), ByShape.mark29, ByShape.mark121, ByShape.template115, [
       (EN.Certificate.SharedKeys.v22694,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove156),
       (EN.Certificate.SharedKeys.v31324,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove461)]⟩,
     ⟨(blockIndex 29), (blockIndex 122), ByShape.mark29, ByShape.mark122, ByShape.template115, [
       (EN.Certificate.SharedKeys.v22695,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove156),
       (EN.Certificate.SharedKeys.v31322,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove461)]⟩,
     ⟨(blockIndex 29), (blockIndex 124), ByShape.mark29, ByShape.mark124, ByShape.template116, [
       (EN.Certificate.SharedKeys.v23219,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove159),
       (EN.Certificate.SharedKeys.v31651,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove463)]⟩,
     ⟨(blockIndex 29), (blockIndex 125), ByShape.mark29, ByShape.mark125, ByShape.template116, [
       (EN.Certificate.SharedKeys.v23229,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove159),
       (EN.Certificate.SharedKeys.v31662,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove463)]⟩,
     ⟨(blockIndex 29), (blockIndex 127), ByShape.mark29, ByShape.mark127, ByShape.template116, [
       (EN.Certificate.SharedKeys.v23230,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove159),
       (EN.Certificate.SharedKeys.v31663,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove463)]⟩,
     ⟨(blockIndex 29), (blockIndex 128), ByShape.mark29, ByShape.mark128, ByShape.template116, [
       (EN.Certificate.SharedKeys.v23229,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove161),
       (EN.Certificate.SharedKeys.v31661,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove463)]⟩,
     ⟨(blockIndex 29), (blockIndex 129), ByShape.mark29, ByShape.mark129, ByShape.template116, [
       (EN.Certificate.SharedKeys.v23224,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove159),
       (EN.Certificate.SharedKeys.v31660,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove463)]⟩,
     ⟨(blockIndex 29), (blockIndex 130), ByShape.mark29, ByShape.mark130, ByShape.template116, [
       (EN.Certificate.SharedKeys.v23231,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove159),
       (EN.Certificate.SharedKeys.v31666,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove463)]⟩,
     ⟨(blockIndex 29), (blockIndex 131), ByShape.mark29, ByShape.mark131, ByShape.template116, [
       (EN.Certificate.SharedKeys.v23231,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove160),
       (EN.Certificate.SharedKeys.v31664,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove463)]⟩,
     ⟨(blockIndex 29), (blockIndex 133), ByShape.mark29, ByShape.mark133, ByShape.template117, [
       (EN.Certificate.SharedKeys.v22919,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v31351,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove467)]⟩,
     ⟨(blockIndex 29), (blockIndex 134), ByShape.mark29, ByShape.mark134, ByShape.template117, [
       (EN.Certificate.SharedKeys.v22938,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v31360,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove467)]⟩,
     ⟨(blockIndex 29), (blockIndex 136), ByShape.mark29, ByShape.mark136, ByShape.template117, [
       (EN.Certificate.SharedKeys.v22939,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v31361,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove467)]⟩,
     ⟨(blockIndex 29), (blockIndex 137), ByShape.mark29, ByShape.mark137, ByShape.template117, [
       (EN.Certificate.SharedKeys.v22932,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v31359,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove467)]⟩,
     ⟨(blockIndex 29), (blockIndex 138), ByShape.mark29, ByShape.mark138, ByShape.template117, [
       (EN.Certificate.SharedKeys.v22926,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v31352,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove468)]⟩,
     ⟨(blockIndex 29), (blockIndex 139), ByShape.mark29, ByShape.mark139, ByShape.template117, [
       (EN.Certificate.SharedKeys.v22940,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v31364,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove467)]⟩,
     ⟨(blockIndex 29), (blockIndex 140), ByShape.mark29, ByShape.mark140, ByShape.template117, [
       (EN.Certificate.SharedKeys.v22941,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v31362,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove467)]⟩,
     ⟨(blockIndex 29), (blockIndex 142), ByShape.mark29, ByShape.mark142, ByShape.template118, [
       (EN.Certificate.SharedKeys.v23283,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove173),
       (EN.Certificate.SharedKeys.v31700,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove470)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives2624
end

section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives2656


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 29), (blockIndex 143), ByShape.mark29, ByShape.mark143, ByShape.template118, [
      (EN.Certificate.SharedKeys.v23306,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove173),
      (EN.Certificate.SharedKeys.v31711,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove470)]⟩,
     ⟨(blockIndex 29), (blockIndex 145), ByShape.mark29, ByShape.mark145, ByShape.template118, [
       (EN.Certificate.SharedKeys.v23307,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove173),
       (EN.Certificate.SharedKeys.v31712,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove470)]⟩,
     ⟨(blockIndex 29), (blockIndex 146), ByShape.mark29, ByShape.mark146, ByShape.template118, [
       (EN.Certificate.SharedKeys.v23305,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove173),
       (EN.Certificate.SharedKeys.v31710,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove470)]⟩,
     ⟨(blockIndex 29), (blockIndex 147), ByShape.mark29, ByShape.mark147, ByShape.template118, [
       (EN.Certificate.SharedKeys.v23298,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove173),
       (EN.Certificate.SharedKeys.v31709,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove470)]⟩,
     ⟨(blockIndex 29), (blockIndex 148), ByShape.mark29, ByShape.mark148, ByShape.template118, [
       (EN.Certificate.SharedKeys.v23291,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove173),
       (EN.Certificate.SharedKeys.v31701,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove471)]⟩,
     ⟨(blockIndex 29), (blockIndex 149), ByShape.mark29, ByShape.mark149, ByShape.template118, [
       (EN.Certificate.SharedKeys.v23309,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove173),
       (EN.Certificate.SharedKeys.v31715,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove470)]⟩,
     ⟨(blockIndex 29), (blockIndex 150), ByShape.mark29, ByShape.mark150, ByShape.template118, [
       (EN.Certificate.SharedKeys.v23308,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove173),
       (EN.Certificate.SharedKeys.v31713,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove470)]⟩,
     ⟨(blockIndex 29), (blockIndex 162), ByShape.mark29, ByShape.mark162, ByShape.template119, [
       (EN.Certificate.SharedKeys.v06158,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 29), (blockIndex 163), ByShape.mark29, ByShape.mark163, ByShape.template120, [
       (EN.Certificate.SharedKeys.v21780,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove208),
       (EN.Certificate.SharedKeys.v32074,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove524)]⟩,
     ⟨(blockIndex 29), (blockIndex 164), ByShape.mark29, ByShape.mark164, ByShape.template120, [
       (EN.Certificate.SharedKeys.v21778,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove208),
       (EN.Certificate.SharedKeys.v32071,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove525)]⟩,
     ⟨(blockIndex 29), (blockIndex 165), ByShape.mark29, ByShape.mark165, ByShape.template121, [
       (EN.Certificate.SharedKeys.v24177,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove210),
       (EN.Certificate.SharedKeys.v32526,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove526)]⟩,
     ⟨(blockIndex 29), (blockIndex 166), ByShape.mark29, ByShape.mark166, ByShape.template121, [
       (EN.Certificate.SharedKeys.v24192,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove210),
       (EN.Certificate.SharedKeys.v32542,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove526)]⟩,
     ⟨(blockIndex 29), (blockIndex 168), ByShape.mark29, ByShape.mark168, ByShape.template121, [
       (EN.Certificate.SharedKeys.v24191,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove210),
       (EN.Certificate.SharedKeys.v32543,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove526)]⟩,
     ⟨(blockIndex 29), (blockIndex 169), ByShape.mark29, ByShape.mark169, ByShape.template121, [
       (EN.Certificate.SharedKeys.v24193,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove210),
       (EN.Certificate.SharedKeys.v32529,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove527)]⟩,
     ⟨(blockIndex 29), (blockIndex 170), ByShape.mark29, ByShape.mark170, ByShape.template121, [
       (EN.Certificate.SharedKeys.v24184,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove210),
       (EN.Certificate.SharedKeys.v32534,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove526)]⟩,
     ⟨(blockIndex 29), (blockIndex 171), ByShape.mark29, ByShape.mark171, ByShape.template121, [
       (EN.Certificate.SharedKeys.v24195,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove210),
       (EN.Certificate.SharedKeys.v32544,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove526)]⟩,
     ⟨(blockIndex 29), (blockIndex 172), ByShape.mark29, ByShape.mark172, ByShape.template121, [
       (EN.Certificate.SharedKeys.v24194,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove210),
       (EN.Certificate.SharedKeys.v32536,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove527)]⟩,
     ⟨(blockIndex 29), (blockIndex 173), ByShape.mark29, ByShape.mark173, ByShape.template122, [
       (EN.Certificate.SharedKeys.v22118,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove217),
       (EN.Certificate.SharedKeys.v32093,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove536)]⟩,
     ⟨(blockIndex 29), (blockIndex 174), ByShape.mark29, ByShape.mark174, ByShape.template122, [
       (EN.Certificate.SharedKeys.v22132,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove217),
       (EN.Certificate.SharedKeys.v32109,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove536)]⟩,
     ⟨(blockIndex 29), (blockIndex 176), ByShape.mark29, ByShape.mark176, ByShape.template122, [
       (EN.Certificate.SharedKeys.v22130,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove217),
       (EN.Certificate.SharedKeys.v32110,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove536)]⟩,
     ⟨(blockIndex 29), (blockIndex 177), ByShape.mark29, ByShape.mark177, ByShape.template122, [
       (EN.Certificate.SharedKeys.v22111,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove217),
       (EN.Certificate.SharedKeys.v32100,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove536)]⟩,
     ⟨(blockIndex 29), (blockIndex 178), ByShape.mark29, ByShape.mark178, ByShape.template122, [
       (EN.Certificate.SharedKeys.v22124,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove217),
       (EN.Certificate.SharedKeys.v32085,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove536)]⟩,
     ⟨(blockIndex 29), (blockIndex 179), ByShape.mark29, ByShape.mark179, ByShape.template122, [
       (EN.Certificate.SharedKeys.v22133,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove217),
       (EN.Certificate.SharedKeys.v32111,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove536)]⟩,
     ⟨(blockIndex 29), (blockIndex 180), ByShape.mark29, ByShape.mark180, ByShape.template122, [
       (EN.Certificate.SharedKeys.v22131,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove217),
       (EN.Certificate.SharedKeys.v32107,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove536)]⟩,
     ⟨(blockIndex 29), (blockIndex 181), ByShape.mark29, ByShape.mark181, ByShape.template123, [
       (EN.Certificate.SharedKeys.v24295,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove219),
       (EN.Certificate.SharedKeys.v32561,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove539)]⟩,
     ⟨(blockIndex 29), (blockIndex 182), ByShape.mark29, ByShape.mark182, ByShape.template123, [
       (EN.Certificate.SharedKeys.v24309,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove219),
       (EN.Certificate.SharedKeys.v32577,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove539)]⟩,
     ⟨(blockIndex 29), (blockIndex 184), ByShape.mark29, ByShape.mark184, ByShape.template123, [
       (EN.Certificate.SharedKeys.v24310,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove219),
       (EN.Certificate.SharedKeys.v32578,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove539)]⟩,
     ⟨(blockIndex 29), (blockIndex 185), ByShape.mark29, ByShape.mark185, ByShape.template123, [
       (EN.Certificate.SharedKeys.v24310,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove220),
       (EN.Certificate.SharedKeys.v32564,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove540)]⟩,
     ⟨(blockIndex 29), (blockIndex 186), ByShape.mark29, ByShape.mark186, ByShape.template123, [
       (EN.Certificate.SharedKeys.v24302,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove219),
       (EN.Certificate.SharedKeys.v32569,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove539)]⟩,
     ⟨(blockIndex 29), (blockIndex 187), ByShape.mark29, ByShape.mark187, ByShape.template123, [
       (EN.Certificate.SharedKeys.v24302,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove220),
       (EN.Certificate.SharedKeys.v32555,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove539)]⟩,
     ⟨(blockIndex 29), (blockIndex 188), ByShape.mark29, ByShape.mark188, ByShape.template123, [
       (EN.Certificate.SharedKeys.v24311,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove219),
       (EN.Certificate.SharedKeys.v32579,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove539)]⟩,
     ⟨(blockIndex 29), (blockIndex 189), ByShape.mark29, ByShape.mark189, ByShape.template123, [
       (EN.Certificate.SharedKeys.v24312,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove219),
       (EN.Certificate.SharedKeys.v32571,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove540)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives2656
end

section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives2688


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 29), (blockIndex 190), ByShape.mark29, ByShape.mark190, ByShape.template124, [
      (EN.Certificate.SharedKeys.v25740,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove233),
      (EN.Certificate.SharedKeys.v32616,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove555)]⟩,
     ⟨(blockIndex 29), (blockIndex 191), ByShape.mark29, ByShape.mark191, ByShape.template124, [
       (EN.Certificate.SharedKeys.v25756,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove233),
       (EN.Certificate.SharedKeys.v32628,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove555)]⟩,
     ⟨(blockIndex 29), (blockIndex 192), ByShape.mark29, ByShape.mark192, ByShape.template124, [
       (EN.Certificate.SharedKeys.v25760,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove233),
       (EN.Certificate.SharedKeys.v32629,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove555)]⟩,
     ⟨(blockIndex 29), (blockIndex 193), ByShape.mark29, ByShape.mark193, ByShape.template124, [
       (EN.Certificate.SharedKeys.v25759,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove233),
       (EN.Certificate.SharedKeys.v32630,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove555)]⟩,
     ⟨(blockIndex 29), (blockIndex 194), ByShape.mark29, ByShape.mark194, ByShape.template124, [
       (EN.Certificate.SharedKeys.v25748,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove233),
       (EN.Certificate.SharedKeys.v32622,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove555)]⟩,
     ⟨(blockIndex 29), (blockIndex 195), ByShape.mark29, ByShape.mark195, ByShape.template124, [
       (EN.Certificate.SharedKeys.v25758,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove233),
       (EN.Certificate.SharedKeys.v32631,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove555)]⟩,
     ⟨(blockIndex 29), (blockIndex 196), ByShape.mark29, ByShape.mark196, ByShape.template124, [
       (EN.Certificate.SharedKeys.v25757,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove233),
       (EN.Certificate.SharedKeys.v32592,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove555)]⟩,
     ⟨(blockIndex 29), (blockIndex 197), ByShape.mark29, ByShape.mark197, ByShape.template124, [
       (EN.Certificate.SharedKeys.v25761,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove233),
       (EN.Certificate.SharedKeys.v32601,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove555)]⟩,
     ⟨(blockIndex 29), (blockIndex 198), ByShape.mark29, ByShape.mark198, ByShape.template125, [
       (EN.Certificate.SharedKeys.v26544,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove235),
       (EN.Certificate.SharedKeys.v32748,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove558)]⟩,
     ⟨(blockIndex 29), (blockIndex 199), ByShape.mark29, ByShape.mark199, ByShape.template125, [
       (EN.Certificate.SharedKeys.v26562,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove235),
       (EN.Certificate.SharedKeys.v32760,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove558)]⟩,
     ⟨(blockIndex 29), (blockIndex 200), ByShape.mark29, ByShape.mark200, ByShape.template125, [
       (EN.Certificate.SharedKeys.v26565,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove235),
       (EN.Certificate.SharedKeys.v32761,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove558)]⟩,
     ⟨(blockIndex 29), (blockIndex 201), ByShape.mark29, ByShape.mark201, ByShape.template125, [
       (EN.Certificate.SharedKeys.v26564,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove235),
       (EN.Certificate.SharedKeys.v32762,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove558)]⟩,
     ⟨(blockIndex 29), (blockIndex 202), ByShape.mark29, ByShape.mark202, ByShape.template125, [
       (EN.Certificate.SharedKeys.v26563,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove235),
       (EN.Certificate.SharedKeys.v32714,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove558)]⟩,
     ⟨(blockIndex 29), (blockIndex 203), ByShape.mark29, ByShape.mark203, ByShape.template125, [
       (EN.Certificate.SharedKeys.v26553,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove235),
       (EN.Certificate.SharedKeys.v32754,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove558)]⟩,
     ⟨(blockIndex 29), (blockIndex 204), ByShape.mark29, ByShape.mark204, ByShape.template125, [
       (EN.Certificate.SharedKeys.v26567,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove235),
       (EN.Certificate.SharedKeys.v32763,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove558)]⟩,
     ⟨(blockIndex 29), (blockIndex 205), ByShape.mark29, ByShape.mark205, ByShape.template125, [
       (EN.Certificate.SharedKeys.v26566,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove235),
       (EN.Certificate.SharedKeys.v32724,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove558)]⟩,
     ⟨(blockIndex 29), (blockIndex 206), ByShape.mark29, ByShape.mark206, ByShape.template125, [
       (EN.Certificate.SharedKeys.v26568,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove235),
       (EN.Certificate.SharedKeys.v32733,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove558)]⟩,
     ⟨(blockIndex 29), (blockIndex 207), ByShape.mark29, ByShape.mark207, ByShape.template126, [
       (EN.Certificate.SharedKeys.v25868,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove240),
       (EN.Certificate.SharedKeys.v32682,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove563)]⟩,
     ⟨(blockIndex 29), (blockIndex 208), ByShape.mark29, ByShape.mark208, ByShape.template126, [
       (EN.Certificate.SharedKeys.v25893,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove240),
       (EN.Certificate.SharedKeys.v32694,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove563)]⟩,
     ⟨(blockIndex 29), (blockIndex 209), ByShape.mark29, ByShape.mark209, ByShape.template126, [
       (EN.Certificate.SharedKeys.v25895,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove240),
       (EN.Certificate.SharedKeys.v32695,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove563)]⟩,
     ⟨(blockIndex 29), (blockIndex 210), ByShape.mark29, ByShape.mark210, ByShape.template126, [
       (EN.Certificate.SharedKeys.v25894,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove240),
       (EN.Certificate.SharedKeys.v32696,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove563)]⟩,
     ⟨(blockIndex 29), (blockIndex 211), ByShape.mark29, ByShape.mark211, ByShape.template126, [
       (EN.Certificate.SharedKeys.v25885,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove240),
       (EN.Certificate.SharedKeys.v32688,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove563)]⟩,
     ⟨(blockIndex 29), (blockIndex 212), ByShape.mark29, ByShape.mark212, ByShape.template126, [
       (EN.Certificate.SharedKeys.v25877,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove240),
       (EN.Certificate.SharedKeys.v32648,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove563)]⟩,
     ⟨(blockIndex 29), (blockIndex 213), ByShape.mark29, ByShape.mark213, ByShape.template126, [
       (EN.Certificate.SharedKeys.v25897,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove240),
       (EN.Certificate.SharedKeys.v32697,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove563)]⟩,
     ⟨(blockIndex 29), (blockIndex 214), ByShape.mark29, ByShape.mark214, ByShape.template126, [
       (EN.Certificate.SharedKeys.v25896,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove240),
       (EN.Certificate.SharedKeys.v32658,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove563)]⟩,
     ⟨(blockIndex 29), (blockIndex 215), ByShape.mark29, ByShape.mark215, ByShape.template126, [
       (EN.Certificate.SharedKeys.v25898,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove240),
       (EN.Certificate.SharedKeys.v32667,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove563)]⟩,
     ⟨(blockIndex 29), (blockIndex 216), ByShape.mark29, ByShape.mark216, ByShape.template127, [
       (EN.Certificate.SharedKeys.v26776,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove242),
       (EN.Certificate.SharedKeys.v32826,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove566)]⟩,
     ⟨(blockIndex 29), (blockIndex 217), ByShape.mark29, ByShape.mark217, ByShape.template127, [
       (EN.Certificate.SharedKeys.v26804,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove242),
       (EN.Certificate.SharedKeys.v32838,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove566)]⟩,
     ⟨(blockIndex 29), (blockIndex 218), ByShape.mark29, ByShape.mark218, ByShape.template127, [
       (EN.Certificate.SharedKeys.v26807,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove242),
       (EN.Certificate.SharedKeys.v32839,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove566)]⟩,
     ⟨(blockIndex 29), (blockIndex 219), ByShape.mark29, ByShape.mark219, ByShape.template127, [
       (EN.Certificate.SharedKeys.v26806,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove242),
       (EN.Certificate.SharedKeys.v32840,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove566)]⟩,
     ⟨(blockIndex 29), (blockIndex 220), ByShape.mark29, ByShape.mark220, ByShape.template127, [
       (EN.Certificate.SharedKeys.v26805,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove242),
       (EN.Certificate.SharedKeys.v32792,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove566)]⟩,
     ⟨(blockIndex 29), (blockIndex 221), ByShape.mark29, ByShape.mark221, ByShape.template127, [
       (EN.Certificate.SharedKeys.v26795,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove242),
       (EN.Certificate.SharedKeys.v32832,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove566)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives2688
end

section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives2720


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 29), (blockIndex 222), ByShape.mark29, ByShape.mark222, ByShape.template127, [
      (EN.Certificate.SharedKeys.v26786,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove242),
      (EN.Certificate.SharedKeys.v32781,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove566)]⟩,
     ⟨(blockIndex 29), (blockIndex 223), ByShape.mark29, ByShape.mark223, ByShape.template127, [
       (EN.Certificate.SharedKeys.v26809,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove242),
       (EN.Certificate.SharedKeys.v32841,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove566)]⟩,
     ⟨(blockIndex 29), (blockIndex 224), ByShape.mark29, ByShape.mark224, ByShape.template127, [
       (EN.Certificate.SharedKeys.v26808,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove242),
       (EN.Certificate.SharedKeys.v32802,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove566)]⟩,
     ⟨(blockIndex 29), (blockIndex 225), ByShape.mark29, ByShape.mark225, ByShape.template127, [
       (EN.Certificate.SharedKeys.v26810,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove242),
       (EN.Certificate.SharedKeys.v32811,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove566)]⟩,
     ⟨(blockIndex 29), (blockIndex 262), ByShape.mark29, ByShape.mark262, ByShape.template128, [
       (EN.Certificate.SharedKeys.v30419,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove313),
       (EN.Certificate.SharedKeys.v32880,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove623)]⟩,
     ⟨(blockIndex 29), (blockIndex 263), ByShape.mark29, ByShape.mark263, ByShape.template128, [
       (EN.Certificate.SharedKeys.v30433,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove313),
       (EN.Certificate.SharedKeys.v32890,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove623)]⟩,
     ⟨(blockIndex 29), (blockIndex 265), ByShape.mark29, ByShape.mark265, ByShape.template128, [
       (EN.Certificate.SharedKeys.v30434,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove313),
       (EN.Certificate.SharedKeys.v32891,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove623)]⟩,
     ⟨(blockIndex 29), (blockIndex 266), ByShape.mark29, ByShape.mark266, ByShape.template128, [
       (EN.Certificate.SharedKeys.v30426,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove313),
       (EN.Certificate.SharedKeys.v32885,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove623)]⟩,
     ⟨(blockIndex 29), (blockIndex 267), ByShape.mark29, ByShape.mark267, ByShape.template128, [
       (EN.Certificate.SharedKeys.v30437,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove313),
       (EN.Certificate.SharedKeys.v32892,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove623)]⟩,
     ⟨(blockIndex 29), (blockIndex 268), ByShape.mark29, ByShape.mark268, ByShape.template128, [
       (EN.Certificate.SharedKeys.v30435,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove313),
       (EN.Certificate.SharedKeys.v32858,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove623)]⟩,
     ⟨(blockIndex 29), (blockIndex 270), ByShape.mark29, ByShape.mark270, ByShape.template128, [
       (EN.Certificate.SharedKeys.v30436,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove313),
       (EN.Certificate.SharedKeys.v32867,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove623)]⟩,
     ⟨(blockIndex 29), (blockIndex 271), ByShape.mark29, ByShape.mark271, ByShape.template129, [
       (EN.Certificate.SharedKeys.v30893,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v32996,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove627)]⟩,
     ⟨(blockIndex 29), (blockIndex 272), ByShape.mark29, ByShape.mark272, ByShape.template129, [
       (EN.Certificate.SharedKeys.v30910,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v33006,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove627)]⟩,
     ⟨(blockIndex 29), (blockIndex 274), ByShape.mark29, ByShape.mark274, ByShape.template129, [
       (EN.Certificate.SharedKeys.v30911,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v33007,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove627)]⟩,
     ⟨(blockIndex 29), (blockIndex 275), ByShape.mark29, ByShape.mark275, ByShape.template129, [
       (EN.Certificate.SharedKeys.v30909,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v32964,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove627)]⟩,
     ⟨(blockIndex 29), (blockIndex 276), ByShape.mark29, ByShape.mark276, ByShape.template129, [
       (EN.Certificate.SharedKeys.v30901,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v33001,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove627)]⟩,
     ⟨(blockIndex 29), (blockIndex 277), ByShape.mark29, ByShape.mark277, ByShape.template129, [
       (EN.Certificate.SharedKeys.v30914,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v33008,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove627)]⟩,
     ⟨(blockIndex 29), (blockIndex 278), ByShape.mark29, ByShape.mark278, ByShape.template129, [
       (EN.Certificate.SharedKeys.v30912,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v32974,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove627)]⟩,
     ⟨(blockIndex 29), (blockIndex 280), ByShape.mark29, ByShape.mark280, ByShape.template129, [
       (EN.Certificate.SharedKeys.v30913,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v32983,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove627)]⟩,
     ⟨(blockIndex 29), (blockIndex 281), ByShape.mark29, ByShape.mark281, ByShape.template130, [
       (EN.Certificate.SharedKeys.v30459,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove321),
       (EN.Certificate.SharedKeys.v32938,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove639)]⟩,
     ⟨(blockIndex 29), (blockIndex 282), ByShape.mark29, ByShape.mark282, ByShape.template130, [
       (EN.Certificate.SharedKeys.v30471,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove321),
       (EN.Certificate.SharedKeys.v32948,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove639)]⟩,
     ⟨(blockIndex 29), (blockIndex 284), ByShape.mark29, ByShape.mark284, ByShape.template130, [
       (EN.Certificate.SharedKeys.v30472,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove321),
       (EN.Certificate.SharedKeys.v32949,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove639)]⟩,
     ⟨(blockIndex 29), (blockIndex 285), ByShape.mark29, ByShape.mark285, ByShape.template130, [
       (EN.Certificate.SharedKeys.v30466,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove321),
       (EN.Certificate.SharedKeys.v32943,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove639)]⟩,
     ⟨(blockIndex 29), (blockIndex 286), ByShape.mark29, ByShape.mark286, ByShape.template130, [
       (EN.Certificate.SharedKeys.v30459,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove322),
       (EN.Certificate.SharedKeys.v32906,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove639)]⟩,
     ⟨(blockIndex 29), (blockIndex 287), ByShape.mark29, ByShape.mark287, ByShape.template130, [
       (EN.Certificate.SharedKeys.v30473,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove321),
       (EN.Certificate.SharedKeys.v32950,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove639)]⟩,
     ⟨(blockIndex 29), (blockIndex 288), ByShape.mark29, ByShape.mark288, ByShape.template130, [
       (EN.Certificate.SharedKeys.v30471,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove322),
       (EN.Certificate.SharedKeys.v32916,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove639)]⟩,
     ⟨(blockIndex 29), (blockIndex 290), ByShape.mark29, ByShape.mark290, ByShape.template130, [
       (EN.Certificate.SharedKeys.v30472,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove322),
       (EN.Certificate.SharedKeys.v32925,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove639)]⟩,
     ⟨(blockIndex 29), (blockIndex 291), ByShape.mark29, ByShape.mark291, ByShape.template131, [
       (EN.Certificate.SharedKeys.v30942,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove324),
       (EN.Certificate.SharedKeys.v33065,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove645)]⟩,
     ⟨(blockIndex 29), (blockIndex 292), ByShape.mark29, ByShape.mark292, ByShape.template131, [
       (EN.Certificate.SharedKeys.v30957,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove324),
       (EN.Certificate.SharedKeys.v33075,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove645)]⟩,
     ⟨(blockIndex 29), (blockIndex 294), ByShape.mark29, ByShape.mark294, ByShape.template131, [
       (EN.Certificate.SharedKeys.v30958,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove324),
       (EN.Certificate.SharedKeys.v33076,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove645)]⟩,
     ⟨(blockIndex 29), (blockIndex 295), ByShape.mark29, ByShape.mark295, ByShape.template131, [
       (EN.Certificate.SharedKeys.v30956,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove324),
       (EN.Certificate.SharedKeys.v33033,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove645)]⟩,
     ⟨(blockIndex 29), (blockIndex 296), ByShape.mark29, ByShape.mark296, ByShape.template131, [
       (EN.Certificate.SharedKeys.v30950,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove324),
       (EN.Certificate.SharedKeys.v33070,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove645)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives2720
end

section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives2752


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 29), (blockIndex 297), ByShape.mark29, ByShape.mark297, ByShape.template131, [
      (EN.Certificate.SharedKeys.v30942,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove325),
      (EN.Certificate.SharedKeys.v33023,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove645)]⟩,
     ⟨(blockIndex 29), (blockIndex 298), ByShape.mark29, ByShape.mark298, ByShape.template131, [
       (EN.Certificate.SharedKeys.v30959,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove324),
       (EN.Certificate.SharedKeys.v33077,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove645)]⟩,
     ⟨(blockIndex 29), (blockIndex 299), ByShape.mark29, ByShape.mark299, ByShape.template131, [
       (EN.Certificate.SharedKeys.v30957,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove325),
       (EN.Certificate.SharedKeys.v33043,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove645)]⟩,
     ⟨(blockIndex 29), (blockIndex 301), ByShape.mark29, ByShape.mark301, ByShape.template131, [
       (EN.Certificate.SharedKeys.v30958,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove325),
       (EN.Certificate.SharedKeys.v33052,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove645)]⟩,
     ⟨(blockIndex 30), (blockIndex 30), ByShape.mark30, ByShape.mark30, ByShape.template82, [
       (EN.Certificate.SharedKeys.v02498,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 30), (blockIndex 31), ByShape.mark30, ByShape.mark31, ByShape.template83, [
       (EN.Certificate.SharedKeys.v06206,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 30), (blockIndex 32), ByShape.mark30, ByShape.mark32, ByShape.template84, [
       (EN.Certificate.SharedKeys.v07323,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 30), (blockIndex 33), ByShape.mark30, ByShape.mark33, ByShape.template84, [
       (EN.Certificate.SharedKeys.v07354,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 30), (blockIndex 35), ByShape.mark30, ByShape.mark35, ByShape.template84, [
       (EN.Certificate.SharedKeys.v07383,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 30), (blockIndex 36), ByShape.mark30, ByShape.mark36, ByShape.template84, [
       (EN.Certificate.SharedKeys.v07383,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove17)]⟩,
     ⟨(blockIndex 30), (blockIndex 37), ByShape.mark30, ByShape.mark37, ByShape.template84, [
       (EN.Certificate.SharedKeys.v07400,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 30), (blockIndex 38), ByShape.mark30, ByShape.mark38, ByShape.template84, [
       (EN.Certificate.SharedKeys.v07400,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove17)]⟩,
     ⟨(blockIndex 30), (blockIndex 39), ByShape.mark30, ByShape.mark39, ByShape.template84, [
       (EN.Certificate.SharedKeys.v07405,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 30), (blockIndex 48), ByShape.mark30, ByShape.mark48, ByShape.template85, [
       (EN.Certificate.SharedKeys.v02508,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 30), (blockIndex 49), ByShape.mark30, ByShape.mark49, ByShape.template86, [
       (EN.Certificate.SharedKeys.v06134,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 30), (blockIndex 53), ByShape.mark30, ByShape.mark53, ByShape.template87, [
       (EN.Certificate.SharedKeys.v07347,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 30), (blockIndex 54), ByShape.mark30, ByShape.mark54, ByShape.template87, [
       (EN.Certificate.SharedKeys.v07317,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 30), (blockIndex 55), ByShape.mark30, ByShape.mark55, ByShape.template87, [
       (EN.Certificate.SharedKeys.v07370,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 30), (blockIndex 56), ByShape.mark30, ByShape.mark56, ByShape.template87, [
       (EN.Certificate.SharedKeys.v07346,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 30), (blockIndex 57), ByShape.mark30, ByShape.mark57, ByShape.template87, [
       (EN.Certificate.SharedKeys.v07376,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove23)]⟩,
     ⟨(blockIndex 30), (blockIndex 58), ByShape.mark30, ByShape.mark58, ByShape.template87, [
       (EN.Certificate.SharedKeys.v07399,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 30), (blockIndex 59), ByShape.mark30, ByShape.mark59, ByShape.template87, [
       (EN.Certificate.SharedKeys.v07388,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 30), (blockIndex 60), ByShape.mark30, ByShape.mark60, ByShape.template87, [
       (EN.Certificate.SharedKeys.v07393,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 30), (blockIndex 61), ByShape.mark30, ByShape.mark61, ByShape.template88, [
       (EN.Certificate.SharedKeys.v09664,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 30), (blockIndex 62), ByShape.mark30, ByShape.mark62, ByShape.template88, [
       (EN.Certificate.SharedKeys.v09649,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove25)]⟩,
     ⟨(blockIndex 30), (blockIndex 63), ByShape.mark30, ByShape.mark63, ByShape.template88, [
       (EN.Certificate.SharedKeys.v09704,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 30), (blockIndex 64), ByShape.mark30, ByShape.mark64, ByShape.template88, [
       (EN.Certificate.SharedKeys.v09689,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove25)]⟩,
     ⟨(blockIndex 30), (blockIndex 65), ByShape.mark30, ByShape.mark65, ByShape.template88, [
       (EN.Certificate.SharedKeys.v09742,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove25)]⟩,
     ⟨(blockIndex 30), (blockIndex 66), ByShape.mark30, ByShape.mark66, ByShape.template88, [
       (EN.Certificate.SharedKeys.v09730,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 30), (blockIndex 67), ByShape.mark30, ByShape.mark67, ByShape.template88, [
       (EN.Certificate.SharedKeys.v09736,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove25)]⟩,
     ⟨(blockIndex 30), (blockIndex 68), ByShape.mark30, ByShape.mark68, ByShape.template88, [
       (EN.Certificate.SharedKeys.v09717,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove25)]⟩,
     ⟨(blockIndex 30), (blockIndex 69), ByShape.mark30, ByShape.mark69, ByShape.template89, [
       (EN.Certificate.SharedKeys.v10110,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove26)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives2752
end

section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives2784


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 30), (blockIndex 70), ByShape.mark30, ByShape.mark70, ByShape.template89, [
      (EN.Certificate.SharedKeys.v10095,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove27)]⟩,
     ⟨(blockIndex 30), (blockIndex 71), ByShape.mark30, ByShape.mark71, ByShape.template89, [
       (EN.Certificate.SharedKeys.v10176,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 30), (blockIndex 72), ByShape.mark30, ByShape.mark72, ByShape.template89, [
       (EN.Certificate.SharedKeys.v10161,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove27)]⟩,
     ⟨(blockIndex 30), (blockIndex 73), ByShape.mark30, ByShape.mark73, ByShape.template89, [
       (EN.Certificate.SharedKeys.v10135,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove27)]⟩,
     ⟨(blockIndex 30), (blockIndex 74), ByShape.mark30, ByShape.mark74, ByShape.template89, [
       (EN.Certificate.SharedKeys.v10214,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove27)]⟩,
     ⟨(blockIndex 30), (blockIndex 75), ByShape.mark30, ByShape.mark75, ByShape.template89, [
       (EN.Certificate.SharedKeys.v10202,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 30), (blockIndex 76), ByShape.mark30, ByShape.mark76, ByShape.template89, [
       (EN.Certificate.SharedKeys.v10208,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove27)]⟩,
     ⟨(blockIndex 30), (blockIndex 77), ByShape.mark30, ByShape.mark77, ByShape.template89, [
       (EN.Certificate.SharedKeys.v10189,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove27)]⟩,
     ⟨(blockIndex 30), (blockIndex 116), ByShape.mark30, ByShape.mark116, ByShape.template90, [
       (EN.Certificate.SharedKeys.v12363,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 30), (blockIndex 117), ByShape.mark30, ByShape.mark117, ByShape.template90, [
       (EN.Certificate.SharedKeys.v12390,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 30), (blockIndex 119), ByShape.mark30, ByShape.mark119, ByShape.template90, [
       (EN.Certificate.SharedKeys.v12360,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 30), (blockIndex 120), ByShape.mark30, ByShape.mark120, ByShape.template90, [
       (EN.Certificate.SharedKeys.v12413,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 30), (blockIndex 121), ByShape.mark30, ByShape.mark121, ByShape.template90, [
       (EN.Certificate.SharedKeys.v12424,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 30), (blockIndex 122), ByShape.mark30, ByShape.mark122, ByShape.template90, [
       (EN.Certificate.SharedKeys.v12429,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 30), (blockIndex 124), ByShape.mark30, ByShape.mark124, ByShape.template91, [
       (EN.Certificate.SharedKeys.v12469,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove38)]⟩,
     ⟨(blockIndex 30), (blockIndex 125), ByShape.mark30, ByShape.mark125, ByShape.template91, [
       (EN.Certificate.SharedKeys.v12487,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove41)]⟩,
     ⟨(blockIndex 30), (blockIndex 127), ByShape.mark30, ByShape.mark127, ByShape.template91, [
       (EN.Certificate.SharedKeys.v12466,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove41)]⟩,
     ⟨(blockIndex 30), (blockIndex 128), ByShape.mark30, ByShape.mark128, ByShape.template91, [
       (EN.Certificate.SharedKeys.v12493,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove43)]⟩,
     ⟨(blockIndex 30), (blockIndex 129), ByShape.mark30, ByShape.mark129, ByShape.template91, [
       (EN.Certificate.SharedKeys.v12502,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove41)]⟩,
     ⟨(blockIndex 30), (blockIndex 130), ByShape.mark30, ByShape.mark130, ByShape.template91, [
       (EN.Certificate.SharedKeys.v12507,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove41)]⟩,
     ⟨(blockIndex 30), (blockIndex 131), ByShape.mark30, ByShape.mark131, ByShape.template91, [
       (EN.Certificate.SharedKeys.v12512,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove41)]⟩,
     ⟨(blockIndex 30), (blockIndex 133), ByShape.mark30, ByShape.mark133, ByShape.template92, [
       (EN.Certificate.SharedKeys.v12872,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 30), (blockIndex 134), ByShape.mark30, ByShape.mark134, ByShape.template92, [
       (EN.Certificate.SharedKeys.v12927,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 30), (blockIndex 136), ByShape.mark30, ByShape.mark136, ByShape.template92, [
       (EN.Certificate.SharedKeys.v12958,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 30), (blockIndex 137), ByShape.mark30, ByShape.mark137, ByShape.template92, [
       (EN.Certificate.SharedKeys.v13002,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 30), (blockIndex 138), ByShape.mark30, ByShape.mark138, ByShape.template92, [
       (EN.Certificate.SharedKeys.v12983,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 30), (blockIndex 139), ByShape.mark30, ByShape.mark139, ByShape.template92, [
       (EN.Certificate.SharedKeys.v13028,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 30), (blockIndex 140), ByShape.mark30, ByShape.mark140, ByShape.template92, [
       (EN.Certificate.SharedKeys.v13022,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 30), (blockIndex 142), ByShape.mark30, ByShape.mark142, ByShape.template93, [
       (EN.Certificate.SharedKeys.v13187,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove45)]⟩,
     ⟨(blockIndex 30), (blockIndex 143), ByShape.mark30, ByShape.mark143, ByShape.template93, [
       (EN.Certificate.SharedKeys.v13286,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove45)]⟩,
     ⟨(blockIndex 30), (blockIndex 145), ByShape.mark30, ByShape.mark145, ByShape.template93, [
       (EN.Certificate.SharedKeys.v13317,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove45)]⟩,
     ⟨(blockIndex 30), (blockIndex 146), ByShape.mark30, ByShape.mark146, ByShape.template93, [
       (EN.Certificate.SharedKeys.v13231,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove45)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives2784
end
end

section
section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives2816


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 30), (blockIndex 147), ByShape.mark30, ByShape.mark147, ByShape.template93, [
      (EN.Certificate.SharedKeys.v13361,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove45)]⟩,
     ⟨(blockIndex 30), (blockIndex 148), ByShape.mark30, ByShape.mark148, ByShape.template93, [
       (EN.Certificate.SharedKeys.v13342,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove45)]⟩,
     ⟨(blockIndex 30), (blockIndex 149), ByShape.mark30, ByShape.mark149, ByShape.template93, [
       (EN.Certificate.SharedKeys.v13387,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove45)]⟩,
     ⟨(blockIndex 30), (blockIndex 150), ByShape.mark30, ByShape.mark150, ByShape.template93, [
       (EN.Certificate.SharedKeys.v13381,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove45)]⟩,
     ⟨(blockIndex 30), (blockIndex 162), ByShape.mark30, ByShape.mark162, ByShape.template94, [
       (EN.Certificate.SharedKeys.v02499,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 30), (blockIndex 163), ByShape.mark30, ByShape.mark163, ByShape.template95, [
       (EN.Certificate.SharedKeys.v06203,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 30), (blockIndex 165), ByShape.mark30, ByShape.mark165, ByShape.template96, [
       (EN.Certificate.SharedKeys.v07381,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 30), (blockIndex 166), ByShape.mark30, ByShape.mark166, ByShape.template96, [
       (EN.Certificate.SharedKeys.v07351,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove48)]⟩,
     ⟨(blockIndex 30), (blockIndex 168), ByShape.mark30, ByShape.mark168, ByShape.template96, [
       (EN.Certificate.SharedKeys.v07321,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove48)]⟩,
     ⟨(blockIndex 30), (blockIndex 169), ByShape.mark30, ByShape.mark169, ByShape.template96, [
       (EN.Certificate.SharedKeys.v07380,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove48)]⟩,
     ⟨(blockIndex 30), (blockIndex 170), ByShape.mark30, ByShape.mark170, ByShape.template96, [
       (EN.Certificate.SharedKeys.v07398,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 30), (blockIndex 171), ByShape.mark30, ByShape.mark171, ByShape.template96, [
       (EN.Certificate.SharedKeys.v07403,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove48)]⟩,
     ⟨(blockIndex 30), (blockIndex 172), ByShape.mark30, ByShape.mark172, ByShape.template96, [
       (EN.Certificate.SharedKeys.v07397,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove48)]⟩,
     ⟨(blockIndex 30), (blockIndex 173), ByShape.mark30, ByShape.mark173, ByShape.template97, [
       (EN.Certificate.SharedKeys.v12387,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove49)]⟩,
     ⟨(blockIndex 30), (blockIndex 174), ByShape.mark30, ByShape.mark174, ByShape.template97, [
       (EN.Certificate.SharedKeys.v12356,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove50)]⟩,
     ⟨(blockIndex 30), (blockIndex 176), ByShape.mark30, ByShape.mark176, ByShape.template97, [
       (EN.Certificate.SharedKeys.v12386,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove50)]⟩,
     ⟨(blockIndex 30), (blockIndex 177), ByShape.mark30, ByShape.mark177, ByShape.template97, [
       (EN.Certificate.SharedKeys.v12415,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove50)]⟩,
     ⟨(blockIndex 30), (blockIndex 178), ByShape.mark30, ByShape.mark178, ByShape.template97, [
       (EN.Certificate.SharedKeys.v12421,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove49)]⟩,
     ⟨(blockIndex 30), (blockIndex 179), ByShape.mark30, ByShape.mark179, ByShape.template97, [
       (EN.Certificate.SharedKeys.v12410,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove50)]⟩,
     ⟨(blockIndex 30), (blockIndex 180), ByShape.mark30, ByShape.mark180, ByShape.template97, [
       (EN.Certificate.SharedKeys.v12420,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove50)]⟩,
     ⟨(blockIndex 30), (blockIndex 181), ByShape.mark30, ByShape.mark181, ByShape.template98, [
       (EN.Certificate.SharedKeys.v12484,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove51)]⟩,
     ⟨(blockIndex 30), (blockIndex 182), ByShape.mark30, ByShape.mark182, ByShape.template98, [
       (EN.Certificate.SharedKeys.v12462,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove56)]⟩,
     ⟨(blockIndex 30), (blockIndex 184), ByShape.mark30, ByShape.mark184, ByShape.template98, [
       (EN.Certificate.SharedKeys.v12483,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove55)]⟩,
     ⟨(blockIndex 30), (blockIndex 185), ByShape.mark30, ByShape.mark185, ByShape.template98, [
       (EN.Certificate.SharedKeys.v12483,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove56)]⟩,
     ⟨(blockIndex 30), (blockIndex 186), ByShape.mark30, ByShape.mark186, ByShape.template98, [
       (EN.Certificate.SharedKeys.v12504,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove53)]⟩,
     ⟨(blockIndex 30), (blockIndex 187), ByShape.mark30, ByShape.mark187, ByShape.template98, [
       (EN.Certificate.SharedKeys.v12504,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove54)]⟩,
     ⟨(blockIndex 30), (blockIndex 188), ByShape.mark30, ByShape.mark188, ByShape.template98, [
       (EN.Certificate.SharedKeys.v12499,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove56)]⟩,
     ⟨(blockIndex 30), (blockIndex 189), ByShape.mark30, ByShape.mark189, ByShape.template98, [
       (EN.Certificate.SharedKeys.v12503,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove56)]⟩,
     ⟨(blockIndex 30), (blockIndex 190), ByShape.mark30, ByShape.mark190, ByShape.template99, [
       (EN.Certificate.SharedKeys.v09687,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove57)]⟩,
     ⟨(blockIndex 30), (blockIndex 191), ByShape.mark30, ByShape.mark191, ByShape.template99, [
       (EN.Certificate.SharedKeys.v09647,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove57)]⟩,
     ⟨(blockIndex 30), (blockIndex 192), ByShape.mark30, ByShape.mark192, ByShape.template99, [
       (EN.Certificate.SharedKeys.v09700,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove58)]⟩,
     ⟨(blockIndex 30), (blockIndex 193), ByShape.mark30, ByShape.mark193, ByShape.template99, [
       (EN.Certificate.SharedKeys.v09660,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove58)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives2816
end

section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives2848


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 30), (blockIndex 194), ByShape.mark30, ByShape.mark194, ByShape.template99, [
      (EN.Certificate.SharedKeys.v09740,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove58)]⟩,
     ⟨(blockIndex 30), (blockIndex 195), ByShape.mark30, ByShape.mark195, ByShape.template99, [
       (EN.Certificate.SharedKeys.v09734,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove57)]⟩,
     ⟨(blockIndex 30), (blockIndex 196), ByShape.mark30, ByShape.mark196, ByShape.template99, [
       (EN.Certificate.SharedKeys.v09715,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove57)]⟩,
     ⟨(blockIndex 30), (blockIndex 197), ByShape.mark30, ByShape.mark197, ByShape.template99, [
       (EN.Certificate.SharedKeys.v09726,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove58)]⟩,
     ⟨(blockIndex 30), (blockIndex 198), ByShape.mark30, ByShape.mark198, ByShape.template100, [
       (EN.Certificate.SharedKeys.v10159,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove59)]⟩,
     ⟨(blockIndex 30), (blockIndex 199), ByShape.mark30, ByShape.mark199, ByShape.template100, [
       (EN.Certificate.SharedKeys.v10093,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove59)]⟩,
     ⟨(blockIndex 30), (blockIndex 200), ByShape.mark30, ByShape.mark200, ByShape.template100, [
       (EN.Certificate.SharedKeys.v10172,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 30), (blockIndex 201), ByShape.mark30, ByShape.mark201, ByShape.template100, [
       (EN.Certificate.SharedKeys.v10106,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 30), (blockIndex 202), ByShape.mark30, ByShape.mark202, ByShape.template100, [
       (EN.Certificate.SharedKeys.v10133,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove59)]⟩,
     ⟨(blockIndex 30), (blockIndex 203), ByShape.mark30, ByShape.mark203, ByShape.template100, [
       (EN.Certificate.SharedKeys.v10212,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 30), (blockIndex 204), ByShape.mark30, ByShape.mark204, ByShape.template100, [
       (EN.Certificate.SharedKeys.v10206,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove59)]⟩,
     ⟨(blockIndex 30), (blockIndex 205), ByShape.mark30, ByShape.mark205, ByShape.template100, [
       (EN.Certificate.SharedKeys.v10187,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove59)]⟩,
     ⟨(blockIndex 30), (blockIndex 206), ByShape.mark30, ByShape.mark206, ByShape.template100, [
       (EN.Certificate.SharedKeys.v10198,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 30), (blockIndex 207), ByShape.mark30, ByShape.mark207, ByShape.template101, [
       (EN.Certificate.SharedKeys.v12904,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove61)]⟩,
     ⟨(blockIndex 30), (blockIndex 208), ByShape.mark30, ByShape.mark208, ByShape.template101, [
       (EN.Certificate.SharedKeys.v12857,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove62)]⟩,
     ⟨(blockIndex 30), (blockIndex 209), ByShape.mark30, ByShape.mark209, ByShape.template101, [
       (EN.Certificate.SharedKeys.v12943,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove62)]⟩,
     ⟨(blockIndex 30), (blockIndex 210), ByShape.mark30, ByShape.mark210, ByShape.template101, [
       (EN.Certificate.SharedKeys.v12903,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove62)]⟩,
     ⟨(blockIndex 30), (blockIndex 211), ByShape.mark30, ByShape.mark211, ByShape.template101, [
       (EN.Certificate.SharedKeys.v13000,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove62)]⟩,
     ⟨(blockIndex 30), (blockIndex 212), ByShape.mark30, ByShape.mark212, ByShape.template101, [
       (EN.Certificate.SharedKeys.v12994,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove61)]⟩,
     ⟨(blockIndex 30), (blockIndex 213), ByShape.mark30, ByShape.mark213, ByShape.template101, [
       (EN.Certificate.SharedKeys.v12987,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove62)]⟩,
     ⟨(blockIndex 30), (blockIndex 214), ByShape.mark30, ByShape.mark214, ByShape.template101, [
       (EN.Certificate.SharedKeys.v12968,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove62)]⟩,
     ⟨(blockIndex 30), (blockIndex 215), ByShape.mark30, ByShape.mark215, ByShape.template101, [
       (EN.Certificate.SharedKeys.v12993,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove62)]⟩,
     ⟨(blockIndex 30), (blockIndex 216), ByShape.mark30, ByShape.mark216, ByShape.template102, [
       (EN.Certificate.SharedKeys.v13263,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove63)]⟩,
     ⟨(blockIndex 30), (blockIndex 217), ByShape.mark30, ByShape.mark217, ByShape.template102, [
       (EN.Certificate.SharedKeys.v13172,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove64)]⟩,
     ⟨(blockIndex 30), (blockIndex 218), ByShape.mark30, ByShape.mark218, ByShape.template102, [
       (EN.Certificate.SharedKeys.v13302,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove64)]⟩,
     ⟨(blockIndex 30), (blockIndex 219), ByShape.mark30, ByShape.mark219, ByShape.template102, [
       (EN.Certificate.SharedKeys.v13262,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove64)]⟩,
     ⟨(blockIndex 30), (blockIndex 220), ByShape.mark30, ByShape.mark220, ByShape.template102, [
       (EN.Certificate.SharedKeys.v13216,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove64)]⟩,
     ⟨(blockIndex 30), (blockIndex 221), ByShape.mark30, ByShape.mark221, ByShape.template102, [
       (EN.Certificate.SharedKeys.v13359,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove64)]⟩,
     ⟨(blockIndex 30), (blockIndex 222), ByShape.mark30, ByShape.mark222, ByShape.template102, [
       (EN.Certificate.SharedKeys.v13353,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove63)]⟩,
     ⟨(blockIndex 30), (blockIndex 223), ByShape.mark30, ByShape.mark223, ByShape.template102, [
       (EN.Certificate.SharedKeys.v13346,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove64)]⟩,
     ⟨(blockIndex 30), (blockIndex 224), ByShape.mark30, ByShape.mark224, ByShape.template102, [
       (EN.Certificate.SharedKeys.v13327,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove64)]⟩,
     ⟨(blockIndex 30), (blockIndex 225), ByShape.mark30, ByShape.mark225, ByShape.template102, [
       (EN.Certificate.SharedKeys.v13352,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove64)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives2848
end

section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives2880


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 30), (blockIndex 262), ByShape.mark30, ByShape.mark262, ByShape.template103, [
      (EN.Certificate.SharedKeys.v12955,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove73)]⟩,
     ⟨(blockIndex 30), (blockIndex 263), ByShape.mark30, ByShape.mark263, ByShape.template103, [
       (EN.Certificate.SharedKeys.v12923,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove73)]⟩,
     ⟨(blockIndex 30), (blockIndex 265), ByShape.mark30, ByShape.mark265, ByShape.template103, [
       (EN.Certificate.SharedKeys.v12869,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove73)]⟩,
     ⟨(blockIndex 30), (blockIndex 266), ByShape.mark30, ByShape.mark266, ByShape.template103, [
       (EN.Certificate.SharedKeys.v12999,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove73)]⟩,
     ⟨(blockIndex 30), (blockIndex 267), ByShape.mark30, ByShape.mark267, ByShape.template103, [
       (EN.Certificate.SharedKeys.v13025,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove73)]⟩,
     ⟨(blockIndex 30), (blockIndex 268), ByShape.mark30, ByShape.mark268, ByShape.template103, [
       (EN.Certificate.SharedKeys.v13018,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove73)]⟩,
     ⟨(blockIndex 30), (blockIndex 270), ByShape.mark30, ByShape.mark270, ByShape.template103, [
       (EN.Certificate.SharedKeys.v12980,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove73)]⟩,
     ⟨(blockIndex 30), (blockIndex 271), ByShape.mark30, ByShape.mark271, ByShape.template104, [
       (EN.Certificate.SharedKeys.v13314,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove74)]⟩,
     ⟨(blockIndex 30), (blockIndex 272), ByShape.mark30, ByShape.mark272, ByShape.template104, [
       (EN.Certificate.SharedKeys.v13282,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove74)]⟩,
     ⟨(blockIndex 30), (blockIndex 274), ByShape.mark30, ByShape.mark274, ByShape.template104, [
       (EN.Certificate.SharedKeys.v13184,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove74)]⟩,
     ⟨(blockIndex 30), (blockIndex 275), ByShape.mark30, ByShape.mark275, ByShape.template104, [
       (EN.Certificate.SharedKeys.v13228,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove74)]⟩,
     ⟨(blockIndex 30), (blockIndex 276), ByShape.mark30, ByShape.mark276, ByShape.template104, [
       (EN.Certificate.SharedKeys.v13358,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove74)]⟩,
     ⟨(blockIndex 30), (blockIndex 277), ByShape.mark30, ByShape.mark277, ByShape.template104, [
       (EN.Certificate.SharedKeys.v13384,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove74)]⟩,
     ⟨(blockIndex 30), (blockIndex 278), ByShape.mark30, ByShape.mark278, ByShape.template104, [
       (EN.Certificate.SharedKeys.v13377,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove74)]⟩,
     ⟨(blockIndex 30), (blockIndex 280), ByShape.mark30, ByShape.mark280, ByShape.template104, [
       (EN.Certificate.SharedKeys.v13339,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove74)]⟩,
     ⟨(blockIndex 30), (blockIndex 281), ByShape.mark30, ByShape.mark281, ByShape.template105, [
       (EN.Certificate.SharedKeys.v14529,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove75)]⟩,
     ⟨(blockIndex 30), (blockIndex 282), ByShape.mark30, ByShape.mark282, ByShape.template105, [
       (EN.Certificate.SharedKeys.v14522,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove77)]⟩,
     ⟨(blockIndex 30), (blockIndex 284), ByShape.mark30, ByShape.mark284, ByShape.template105, [
       (EN.Certificate.SharedKeys.v14527,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove78)]⟩,
     ⟨(blockIndex 30), (blockIndex 285), ByShape.mark30, ByShape.mark285, ByShape.template105, [
       (EN.Certificate.SharedKeys.v14537,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove78)]⟩,
     ⟨(blockIndex 30), (blockIndex 286), ByShape.mark30, ByShape.mark286, ByShape.template105, [
       (EN.Certificate.SharedKeys.v14529,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove79)]⟩,
     ⟨(blockIndex 30), (blockIndex 287), ByShape.mark30, ByShape.mark287, ByShape.template105, [
       (EN.Certificate.SharedKeys.v14534,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove77)]⟩,
     ⟨(blockIndex 30), (blockIndex 288), ByShape.mark30, ByShape.mark288, ByShape.template105, [
       (EN.Certificate.SharedKeys.v14522,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove81)]⟩,
     ⟨(blockIndex 30), (blockIndex 290), ByShape.mark30, ByShape.mark290, ByShape.template105, [
       (EN.Certificate.SharedKeys.v14527,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove82)]⟩,
     ⟨(blockIndex 30), (blockIndex 291), ByShape.mark30, ByShape.mark291, ByShape.template106, [
       (EN.Certificate.SharedKeys.v14590,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove83)]⟩,
     ⟨(blockIndex 30), (blockIndex 292), ByShape.mark30, ByShape.mark292, ByShape.template106, [
       (EN.Certificate.SharedKeys.v14583,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove85)]⟩,
     ⟨(blockIndex 30), (blockIndex 294), ByShape.mark30, ByShape.mark294, ByShape.template106, [
       (EN.Certificate.SharedKeys.v14588,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove86)]⟩,
     ⟨(blockIndex 30), (blockIndex 295), ByShape.mark30, ByShape.mark295, ByShape.template106, [
       (EN.Certificate.SharedKeys.v14550,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove85)]⟩,
     ⟨(blockIndex 30), (blockIndex 296), ByShape.mark30, ByShape.mark296, ByShape.template106, [
       (EN.Certificate.SharedKeys.v14598,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove86)]⟩,
     ⟨(blockIndex 30), (blockIndex 297), ByShape.mark30, ByShape.mark297, ByShape.template106, [
       (EN.Certificate.SharedKeys.v14590,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove87)]⟩,
     ⟨(blockIndex 30), (blockIndex 298), ByShape.mark30, ByShape.mark298, ByShape.template106, [
       (EN.Certificate.SharedKeys.v14595,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove85)]⟩,
     ⟨(blockIndex 30), (blockIndex 299), ByShape.mark30, ByShape.mark299, ByShape.template106, [
       (EN.Certificate.SharedKeys.v14583,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove89)]⟩,
     ⟨(blockIndex 30), (blockIndex 301), ByShape.mark30, ByShape.mark301, ByShape.template106, [
       (EN.Certificate.SharedKeys.v14588,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove90)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives2880
end

section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives2912


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 31), (blockIndex 31), ByShape.mark31, ByShape.mark31, ByShape.template107, [
      (EN.Certificate.SharedKeys.v16549,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove96),
      (EN.Certificate.SharedKeys.v25153,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove413)]⟩,
     ⟨(blockIndex 31), (blockIndex 32), ByShape.mark31, ByShape.mark32, ByShape.template109, [
       (EN.Certificate.SharedKeys.v17301,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove98),
       (EN.Certificate.SharedKeys.v25199,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove416)]⟩,
     ⟨(blockIndex 31), (blockIndex 33), ByShape.mark31, ByShape.mark33, ByShape.template109, [
       (EN.Certificate.SharedKeys.v17316,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove98),
       (EN.Certificate.SharedKeys.v25208,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove416)]⟩,
     ⟨(blockIndex 31), (blockIndex 35), ByShape.mark31, ByShape.mark35, ByShape.template109, [
       (EN.Certificate.SharedKeys.v17319,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove98),
       (EN.Certificate.SharedKeys.v25221,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove416)]⟩,
     ⟨(blockIndex 31), (blockIndex 36), ByShape.mark31, ByShape.mark36, ByShape.template109, [
       (EN.Certificate.SharedKeys.v17319,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove99),
       (EN.Certificate.SharedKeys.v25215,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove416)]⟩,
     ⟨(blockIndex 31), (blockIndex 37), ByShape.mark31, ByShape.mark37, ByShape.template109, [
       (EN.Certificate.SharedKeys.v17308,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove98),
       (EN.Certificate.SharedKeys.v25233,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove416)]⟩,
     ⟨(blockIndex 31), (blockIndex 38), ByShape.mark31, ByShape.mark38, ByShape.template109, [
       (EN.Certificate.SharedKeys.v17308,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove99),
       (EN.Certificate.SharedKeys.v25226,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove416)]⟩,
     ⟨(blockIndex 31), (blockIndex 39), ByShape.mark31, ByShape.mark39, ByShape.template109, [
       (EN.Certificate.SharedKeys.v17320,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove98),
       (EN.Certificate.SharedKeys.v25235,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove416)]⟩,
     ⟨(blockIndex 31), (blockIndex 49), ByShape.mark31, ByShape.mark49, ByShape.template111, [
       (EN.Certificate.SharedKeys.v18396,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove109),
       (EN.Certificate.SharedKeys.v27441,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove422)]⟩,
     ⟨(blockIndex 31), (blockIndex 53), ByShape.mark31, ByShape.mark53, ByShape.template112, [
       (EN.Certificate.SharedKeys.v19410,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove111),
       (EN.Certificate.SharedKeys.v27563,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove424)]⟩,
     ⟨(blockIndex 31), (blockIndex 54), ByShape.mark31, ByShape.mark54, ByShape.template112, [
       (EN.Certificate.SharedKeys.v19425,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove111),
       (EN.Certificate.SharedKeys.v27572,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove424)]⟩,
     ⟨(blockIndex 31), (blockIndex 55), ByShape.mark31, ByShape.mark55, ByShape.template112, [
       (EN.Certificate.SharedKeys.v19429,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove111),
       (EN.Certificate.SharedKeys.v27587,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove424)]⟩,
     ⟨(blockIndex 31), (blockIndex 56), ByShape.mark31, ByShape.mark56, ByShape.template112, [
       (EN.Certificate.SharedKeys.v19432,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove111),
       (EN.Certificate.SharedKeys.v27593,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove424)]⟩,
     ⟨(blockIndex 31), (blockIndex 57), ByShape.mark31, ByShape.mark57, ByShape.template112, [
       (EN.Certificate.SharedKeys.v19430,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove112),
       (EN.Certificate.SharedKeys.v27580,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove424)]⟩,
     ⟨(blockIndex 31), (blockIndex 58), ByShape.mark31, ByShape.mark58, ByShape.template112, [
       (EN.Certificate.SharedKeys.v19416,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove111),
       (EN.Certificate.SharedKeys.v27602,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove424)]⟩,
     ⟨(blockIndex 31), (blockIndex 59), ByShape.mark31, ByShape.mark59, ByShape.template112, [
       (EN.Certificate.SharedKeys.v19433,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove111),
       (EN.Certificate.SharedKeys.v27607,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove424)]⟩,
     ⟨(blockIndex 31), (blockIndex 60), ByShape.mark31, ByShape.mark60, ByShape.template112, [
       (EN.Certificate.SharedKeys.v19434,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove111),
       (EN.Certificate.SharedKeys.v27605,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove424)]⟩,
     ⟨(blockIndex 31), (blockIndex 61), ByShape.mark31, ByShape.mark61, ByShape.template113, [
       (EN.Certificate.SharedKeys.v18640,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove124),
       (EN.Certificate.SharedKeys.v28286,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove431)]⟩,
     ⟨(blockIndex 31), (blockIndex 62), ByShape.mark31, ByShape.mark62, ByShape.template113, [
       (EN.Certificate.SharedKeys.v18666,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove124),
       (EN.Certificate.SharedKeys.v28294,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove431)]⟩,
     ⟨(blockIndex 31), (blockIndex 63), ByShape.mark31, ByShape.mark63, ByShape.template113, [
       (EN.Certificate.SharedKeys.v18670,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove124),
       (EN.Certificate.SharedKeys.v28301,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove431)]⟩,
     ⟨(blockIndex 31), (blockIndex 64), ByShape.mark31, ByShape.mark64, ByShape.template113, [
       (EN.Certificate.SharedKeys.v18673,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove124),
       (EN.Certificate.SharedKeys.v28306,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove431)]⟩,
     ⟨(blockIndex 31), (blockIndex 65), ByShape.mark31, ByShape.mark65, ByShape.template113, [
       (EN.Certificate.SharedKeys.v18655,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove124),
       (EN.Certificate.SharedKeys.v28307,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove432)]⟩,
     ⟨(blockIndex 31), (blockIndex 66), ByShape.mark31, ByShape.mark66, ByShape.template113, [
       (EN.Certificate.SharedKeys.v18648,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove124),
       (EN.Certificate.SharedKeys.v28295,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove432)]⟩,
     ⟨(blockIndex 31), (blockIndex 67), ByShape.mark31, ByShape.mark67, ByShape.template113, [
       (EN.Certificate.SharedKeys.v18675,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove124),
       (EN.Certificate.SharedKeys.v28310,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove431)]⟩,
     ⟨(blockIndex 31), (blockIndex 68), ByShape.mark31, ByShape.mark68, ByShape.template113, [
       (EN.Certificate.SharedKeys.v18676,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove124),
       (EN.Certificate.SharedKeys.v28309,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove431)]⟩,
     ⟨(blockIndex 31), (blockIndex 69), ByShape.mark31, ByShape.mark69, ByShape.template114, [
       (EN.Certificate.SharedKeys.v19559,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove127),
       (EN.Certificate.SharedKeys.v28376,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove434)]⟩,
     ⟨(blockIndex 31), (blockIndex 70), ByShape.mark31, ByShape.mark70, ByShape.template114, [
       (EN.Certificate.SharedKeys.v19589,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove127),
       (EN.Certificate.SharedKeys.v28386,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove434)]⟩,
     ⟨(blockIndex 31), (blockIndex 71), ByShape.mark31, ByShape.mark71, ByShape.template114, [
       (EN.Certificate.SharedKeys.v19598,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove127),
       (EN.Certificate.SharedKeys.v28403,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove434)]⟩,
     ⟨(blockIndex 31), (blockIndex 72), ByShape.mark31, ByShape.mark72, ByShape.template114, [
       (EN.Certificate.SharedKeys.v19601,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove127),
       (EN.Certificate.SharedKeys.v28410,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove434)]⟩,
     ⟨(blockIndex 31), (blockIndex 73), ByShape.mark31, ByShape.mark73, ByShape.template114, [
       (EN.Certificate.SharedKeys.v19594,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove127),
       (EN.Certificate.SharedKeys.v28395,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove434)]⟩,
     ⟨(blockIndex 31), (blockIndex 74), ByShape.mark31, ByShape.mark74, ByShape.template114, [
       (EN.Certificate.SharedKeys.v19576,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove127),
       (EN.Certificate.SharedKeys.v28425,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove434)]⟩,
     ⟨(blockIndex 31), (blockIndex 75), ByShape.mark31, ByShape.mark75, ByShape.template114, [
       (EN.Certificate.SharedKeys.v19568,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove127),
       (EN.Certificate.SharedKeys.v28416,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove434)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives2912
end

section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives2944


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 31), (blockIndex 76), ByShape.mark31, ByShape.mark76, ByShape.template114, [
      (EN.Certificate.SharedKeys.v19604,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove127),
      (EN.Certificate.SharedKeys.v28430,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove434)]⟩,
     ⟨(blockIndex 31), (blockIndex 77), ByShape.mark31, ByShape.mark77, ByShape.template114, [
       (EN.Certificate.SharedKeys.v19603,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove127),
       (EN.Certificate.SharedKeys.v28428,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove434)]⟩,
     ⟨(blockIndex 31), (blockIndex 116), ByShape.mark31, ByShape.mark116, ByShape.template115, [
       (EN.Certificate.SharedKeys.v22683,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove156),
       (EN.Certificate.SharedKeys.v31317,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove461)]⟩,
     ⟨(blockIndex 31), (blockIndex 117), ByShape.mark31, ByShape.mark117, ByShape.template115, [
       (EN.Certificate.SharedKeys.v22699,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove156),
       (EN.Certificate.SharedKeys.v31337,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove461)]⟩,
     ⟨(blockIndex 31), (blockIndex 119), ByShape.mark31, ByShape.mark119, ByShape.template115, [
       (EN.Certificate.SharedKeys.v22703,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove156),
       (EN.Certificate.SharedKeys.v31341,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove461)]⟩,
     ⟨(blockIndex 31), (blockIndex 120), ByShape.mark31, ByShape.mark120, ByShape.template115, [
       (EN.Certificate.SharedKeys.v22689,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove156),
       (EN.Certificate.SharedKeys.v31330,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove461)]⟩,
     ⟨(blockIndex 31), (blockIndex 121), ByShape.mark31, ByShape.mark121, ByShape.template115, [
       (EN.Certificate.SharedKeys.v22705,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove156),
       (EN.Certificate.SharedKeys.v31348,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove461)]⟩,
     ⟨(blockIndex 31), (blockIndex 122), ByShape.mark31, ByShape.mark122, ByShape.template115, [
       (EN.Certificate.SharedKeys.v22706,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove156),
       (EN.Certificate.SharedKeys.v31345,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove461)]⟩,
     ⟨(blockIndex 31), (blockIndex 124), ByShape.mark31, ByShape.mark124, ByShape.template116, [
       (EN.Certificate.SharedKeys.v23222,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove159),
       (EN.Certificate.SharedKeys.v31658,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove463)]⟩,
     ⟨(blockIndex 31), (blockIndex 125), ByShape.mark31, ByShape.mark125, ByShape.template116, [
       (EN.Certificate.SharedKeys.v23235,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove159),
       (EN.Certificate.SharedKeys.v31686,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove463)]⟩,
     ⟨(blockIndex 31), (blockIndex 127), ByShape.mark31, ByShape.mark127, ByShape.template116, [
       (EN.Certificate.SharedKeys.v23238,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove159),
       (EN.Certificate.SharedKeys.v31690,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove463)]⟩,
     ⟨(blockIndex 31), (blockIndex 128), ByShape.mark31, ByShape.mark128, ByShape.template116, [
       (EN.Certificate.SharedKeys.v23236,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove161),
       (EN.Certificate.SharedKeys.v31679,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove463)]⟩,
     ⟨(blockIndex 31), (blockIndex 129), ByShape.mark31, ByShape.mark129, ByShape.template116, [
       (EN.Certificate.SharedKeys.v23227,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove159),
       (EN.Certificate.SharedKeys.v31673,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove463)]⟩,
     ⟨(blockIndex 31), (blockIndex 130), ByShape.mark31, ByShape.mark130, ByShape.template116, [
       (EN.Certificate.SharedKeys.v23239,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove159),
       (EN.Certificate.SharedKeys.v31697,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove463)]⟩,
     ⟨(blockIndex 31), (blockIndex 131), ByShape.mark31, ByShape.mark131, ByShape.template116, [
       (EN.Certificate.SharedKeys.v23240,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove159),
       (EN.Certificate.SharedKeys.v31694,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove463)]⟩,
     ⟨(blockIndex 31), (blockIndex 133), ByShape.mark31, ByShape.mark133, ByShape.template117, [
       (EN.Certificate.SharedKeys.v22922,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v31357,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove467)]⟩,
     ⟨(blockIndex 31), (blockIndex 134), ByShape.mark31, ByShape.mark134, ByShape.template117, [
       (EN.Certificate.SharedKeys.v22945,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v31371,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove467)]⟩,
     ⟨(blockIndex 31), (blockIndex 136), ByShape.mark31, ByShape.mark136, ByShape.template117, [
       (EN.Certificate.SharedKeys.v22949,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v31374,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove467)]⟩,
     ⟨(blockIndex 31), (blockIndex 137), ByShape.mark31, ByShape.mark137, ByShape.template117, [
       (EN.Certificate.SharedKeys.v22935,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v31364,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove468)]⟩,
     ⟨(blockIndex 31), (blockIndex 138), ByShape.mark31, ByShape.mark138, ByShape.template117, [
       (EN.Certificate.SharedKeys.v22929,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v31357,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove468)]⟩,
     ⟨(blockIndex 31), (blockIndex 139), ByShape.mark31, ByShape.mark139, ByShape.template117, [
       (EN.Certificate.SharedKeys.v22951,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v31375,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove467)]⟩,
     ⟨(blockIndex 31), (blockIndex 140), ByShape.mark31, ByShape.mark140, ByShape.template117, [
       (EN.Certificate.SharedKeys.v22952,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v31371,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove468)]⟩,
     ⟨(blockIndex 31), (blockIndex 142), ByShape.mark31, ByShape.mark142, ByShape.template118, [
       (EN.Certificate.SharedKeys.v23288,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove173),
       (EN.Certificate.SharedKeys.v31707,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove470)]⟩,
     ⟨(blockIndex 31), (blockIndex 143), ByShape.mark31, ByShape.mark143, ByShape.template118, [
       (EN.Certificate.SharedKeys.v23320,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove173),
       (EN.Certificate.SharedKeys.v31726,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove470)]⟩,
     ⟨(blockIndex 31), (blockIndex 145), ByShape.mark31, ByShape.mark145, ByShape.template118, [
       (EN.Certificate.SharedKeys.v23323,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove173),
       (EN.Certificate.SharedKeys.v31729,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove470)]⟩,
     ⟨(blockIndex 31), (blockIndex 146), ByShape.mark31, ByShape.mark146, ByShape.template118, [
       (EN.Certificate.SharedKeys.v23314,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove173),
       (EN.Certificate.SharedKeys.v31719,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove470)]⟩,
     ⟨(blockIndex 31), (blockIndex 147), ByShape.mark31, ByShape.mark147, ByShape.template118, [
       (EN.Certificate.SharedKeys.v23303,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove173),
       (EN.Certificate.SharedKeys.v31715,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove471)]⟩,
     ⟨(blockIndex 31), (blockIndex 148), ByShape.mark31, ByShape.mark148, ByShape.template118, [
       (EN.Certificate.SharedKeys.v23296,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove173),
       (EN.Certificate.SharedKeys.v31707,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove471)]⟩,
     ⟨(blockIndex 31), (blockIndex 149), ByShape.mark31, ByShape.mark149, ByShape.template118, [
       (EN.Certificate.SharedKeys.v23327,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove173),
       (EN.Certificate.SharedKeys.v31730,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove470)]⟩,
     ⟨(blockIndex 31), (blockIndex 150), ByShape.mark31, ByShape.mark150, ByShape.template118, [
       (EN.Certificate.SharedKeys.v23326,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove173),
       (EN.Certificate.SharedKeys.v31726,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove471)]⟩,
     ⟨(blockIndex 31), (blockIndex 163), ByShape.mark31, ByShape.mark163, ByShape.template120, [
       (EN.Certificate.SharedKeys.v21784,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove208),
       (EN.Certificate.SharedKeys.v32081,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove525)]⟩,
     ⟨(blockIndex 31), (blockIndex 165), ByShape.mark31, ByShape.mark165, ByShape.template121, [
       (EN.Certificate.SharedKeys.v24182,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove210),
       (EN.Certificate.SharedKeys.v32532,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove526)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives2944
end

section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives2976


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 31), (blockIndex 166), ByShape.mark31, ByShape.mark166, ByShape.template121, [
      (EN.Certificate.SharedKeys.v24205,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove210),
      (EN.Certificate.SharedKeys.v32548,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove526)]⟩,
     ⟨(blockIndex 31), (blockIndex 168), ByShape.mark31, ByShape.mark168, ByShape.template121, [
       (EN.Certificate.SharedKeys.v24200,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove210),
       (EN.Certificate.SharedKeys.v32550,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove526)]⟩,
     ⟨(blockIndex 31), (blockIndex 169), ByShape.mark31, ByShape.mark169, ByShape.template121, [
       (EN.Certificate.SharedKeys.v24208,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove210),
       (EN.Certificate.SharedKeys.v32532,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove527)]⟩,
     ⟨(blockIndex 31), (blockIndex 170), ByShape.mark31, ByShape.mark170, ByShape.template121, [
       (EN.Certificate.SharedKeys.v24189,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove210),
       (EN.Certificate.SharedKeys.v32539,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove526)]⟩,
     ⟨(blockIndex 31), (blockIndex 171), ByShape.mark31, ByShape.mark171, ByShape.template121, [
       (EN.Certificate.SharedKeys.v24211,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove210),
       (EN.Certificate.SharedKeys.v32551,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove526)]⟩,
     ⟨(blockIndex 31), (blockIndex 172), ByShape.mark31, ByShape.mark172, ByShape.template121, [
       (EN.Certificate.SharedKeys.v24210,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove210),
       (EN.Certificate.SharedKeys.v32539,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove527)]⟩,
     ⟨(blockIndex 31), (blockIndex 173), ByShape.mark31, ByShape.mark173, ByShape.template122, [
       (EN.Certificate.SharedKeys.v22122,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove217),
       (EN.Certificate.SharedKeys.v32098,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove536)]⟩,
     ⟨(blockIndex 31), (blockIndex 174), ByShape.mark31, ByShape.mark174, ByShape.template122, [
       (EN.Certificate.SharedKeys.v22143,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove217),
       (EN.Certificate.SharedKeys.v32124,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove536)]⟩,
     ⟨(blockIndex 31), (blockIndex 176), ByShape.mark31, ByShape.mark176, ByShape.template122, [
       (EN.Certificate.SharedKeys.v22137,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove217),
       (EN.Certificate.SharedKeys.v32126,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove536)]⟩,
     ⟨(blockIndex 31), (blockIndex 177), ByShape.mark31, ByShape.mark177, ByShape.template122, [
       (EN.Certificate.SharedKeys.v22115,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove217),
       (EN.Certificate.SharedKeys.v32105,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove536)]⟩,
     ⟨(blockIndex 31), (blockIndex 178), ByShape.mark31, ByShape.mark178, ByShape.template122, [
       (EN.Certificate.SharedKeys.v22128,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove217),
       (EN.Certificate.SharedKeys.v32090,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove536)]⟩,
     ⟨(blockIndex 31), (blockIndex 179), ByShape.mark31, ByShape.mark179, ByShape.template122, [
       (EN.Certificate.SharedKeys.v22144,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove217),
       (EN.Certificate.SharedKeys.v32127,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove536)]⟩,
     ⟨(blockIndex 31), (blockIndex 180), ByShape.mark31, ByShape.mark180, ByShape.template122, [
       (EN.Certificate.SharedKeys.v22140,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove217),
       (EN.Certificate.SharedKeys.v32116,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove536)]⟩,
     ⟨(blockIndex 31), (blockIndex 181), ByShape.mark31, ByShape.mark181, ByShape.template123, [
       (EN.Certificate.SharedKeys.v24298,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove219),
       (EN.Certificate.SharedKeys.v32567,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove539)]⟩,
     ⟨(blockIndex 31), (blockIndex 182), ByShape.mark31, ByShape.mark182, ByShape.template123, [
       (EN.Certificate.SharedKeys.v24316,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove219),
       (EN.Certificate.SharedKeys.v32583,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove539)]⟩,
     ⟨(blockIndex 31), (blockIndex 184), ByShape.mark31, ByShape.mark184, ByShape.template123, [
       (EN.Certificate.SharedKeys.v24320,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove219),
       (EN.Certificate.SharedKeys.v32585,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove539)]⟩,
     ⟨(blockIndex 31), (blockIndex 185), ByShape.mark31, ByShape.mark185, ByShape.template123, [
       (EN.Certificate.SharedKeys.v24320,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove220),
       (EN.Certificate.SharedKeys.v32567,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove540)]⟩,
     ⟨(blockIndex 31), (blockIndex 186), ByShape.mark31, ByShape.mark186, ByShape.template123, [
       (EN.Certificate.SharedKeys.v24306,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove219),
       (EN.Certificate.SharedKeys.v32574,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove539)]⟩,
     ⟨(blockIndex 31), (blockIndex 187), ByShape.mark31, ByShape.mark187, ByShape.template123, [
       (EN.Certificate.SharedKeys.v24306,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove220),
       (EN.Certificate.SharedKeys.v32558,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove539)]⟩,
     ⟨(blockIndex 31), (blockIndex 188), ByShape.mark31, ByShape.mark188, ByShape.template123, [
       (EN.Certificate.SharedKeys.v24322,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove219),
       (EN.Certificate.SharedKeys.v32586,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove539)]⟩,
     ⟨(blockIndex 31), (blockIndex 189), ByShape.mark31, ByShape.mark189, ByShape.template123, [
       (EN.Certificate.SharedKeys.v24323,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove219),
       (EN.Certificate.SharedKeys.v32574,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove540)]⟩,
     ⟨(blockIndex 31), (blockIndex 190), ByShape.mark31, ByShape.mark190, ByShape.template124, [
       (EN.Certificate.SharedKeys.v25743,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove233),
       (EN.Certificate.SharedKeys.v32620,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove555)]⟩,
     ⟨(blockIndex 31), (blockIndex 191), ByShape.mark31, ByShape.mark191, ByShape.template124, [
       (EN.Certificate.SharedKeys.v25764,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove233),
       (EN.Certificate.SharedKeys.v32635,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove555)]⟩,
     ⟨(blockIndex 31), (blockIndex 192), ByShape.mark31, ByShape.mark192, ByShape.template124, [
       (EN.Certificate.SharedKeys.v25775,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove233),
       (EN.Certificate.SharedKeys.v32638,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove555)]⟩,
     ⟨(blockIndex 31), (blockIndex 193), ByShape.mark31, ByShape.mark193, ByShape.template124, [
       (EN.Certificate.SharedKeys.v25774,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove233),
       (EN.Certificate.SharedKeys.v32640,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove555)]⟩,
     ⟨(blockIndex 31), (blockIndex 194), ByShape.mark31, ByShape.mark194, ByShape.template124, [
       (EN.Certificate.SharedKeys.v25751,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove233),
       (EN.Certificate.SharedKeys.v32626,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove555)]⟩,
     ⟨(blockIndex 31), (blockIndex 195), ByShape.mark31, ByShape.mark195, ByShape.template124, [
       (EN.Certificate.SharedKeys.v25773,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove233),
       (EN.Certificate.SharedKeys.v32641,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove555)]⟩,
     ⟨(blockIndex 31), (blockIndex 196), ByShape.mark31, ByShape.mark196, ByShape.template124, [
       (EN.Certificate.SharedKeys.v25769,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove233),
       (EN.Certificate.SharedKeys.v32596,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove555)]⟩,
     ⟨(blockIndex 31), (blockIndex 197), ByShape.mark31, ByShape.mark197, ByShape.template124, [
       (EN.Certificate.SharedKeys.v25776,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove233),
       (EN.Certificate.SharedKeys.v32605,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove555)]⟩,
     ⟨(blockIndex 31), (blockIndex 198), ByShape.mark31, ByShape.mark198, ByShape.template125, [
       (EN.Certificate.SharedKeys.v26550,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove235),
       (EN.Certificate.SharedKeys.v32752,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove558)]⟩,
     ⟨(blockIndex 31), (blockIndex 199), ByShape.mark31, ByShape.mark199, ByShape.template125, [
       (EN.Certificate.SharedKeys.v26574,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove235),
       (EN.Certificate.SharedKeys.v32767,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove558)]⟩,
     ⟨(blockIndex 31), (blockIndex 200), ByShape.mark31, ByShape.mark200, ByShape.template125, [
       (EN.Certificate.SharedKeys.v26589,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove235),
       (EN.Certificate.SharedKeys.v32770,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove558)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives2976
end

section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives3008


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 31), (blockIndex 201), ByShape.mark31, ByShape.mark201, ByShape.template125, [
      (EN.Certificate.SharedKeys.v26585,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove235),
      (EN.Certificate.SharedKeys.v32772,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove558)]⟩,
     ⟨(blockIndex 31), (blockIndex 202), ByShape.mark31, ByShape.mark202, ByShape.template125, [
       (EN.Certificate.SharedKeys.v26580,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove235),
       (EN.Certificate.SharedKeys.v32718,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove558)]⟩,
     ⟨(blockIndex 31), (blockIndex 203), ByShape.mark31, ByShape.mark203, ByShape.template125, [
       (EN.Certificate.SharedKeys.v26559,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove235),
       (EN.Certificate.SharedKeys.v32758,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove558)]⟩,
     ⟨(blockIndex 31), (blockIndex 204), ByShape.mark31, ByShape.mark204, ByShape.template125, [
       (EN.Certificate.SharedKeys.v26594,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove235),
       (EN.Certificate.SharedKeys.v32773,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove558)]⟩,
     ⟨(blockIndex 31), (blockIndex 205), ByShape.mark31, ByShape.mark205, ByShape.template125, [
       (EN.Certificate.SharedKeys.v26592,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove235),
       (EN.Certificate.SharedKeys.v32728,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove558)]⟩,
     ⟨(blockIndex 31), (blockIndex 206), ByShape.mark31, ByShape.mark206, ByShape.template125, [
       (EN.Certificate.SharedKeys.v26595,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove235),
       (EN.Certificate.SharedKeys.v32737,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove558)]⟩,
     ⟨(blockIndex 31), (blockIndex 207), ByShape.mark31, ByShape.mark207, ByShape.template126, [
       (EN.Certificate.SharedKeys.v25873,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove240),
       (EN.Certificate.SharedKeys.v32686,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove563)]⟩,
     ⟨(blockIndex 31), (blockIndex 208), ByShape.mark31, ByShape.mark208, ByShape.template126, [
       (EN.Certificate.SharedKeys.v25903,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove240),
       (EN.Certificate.SharedKeys.v32701,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove563)]⟩,
     ⟨(blockIndex 31), (blockIndex 209), ByShape.mark31, ByShape.mark209, ByShape.template126, [
       (EN.Certificate.SharedKeys.v25912,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove240),
       (EN.Certificate.SharedKeys.v32704,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove563)]⟩,
     ⟨(blockIndex 31), (blockIndex 210), ByShape.mark31, ByShape.mark210, ByShape.template126, [
       (EN.Certificate.SharedKeys.v25908,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove240),
       (EN.Certificate.SharedKeys.v32706,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove563)]⟩,
     ⟨(blockIndex 31), (blockIndex 211), ByShape.mark31, ByShape.mark211, ByShape.template126, [
       (EN.Certificate.SharedKeys.v25890,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove240),
       (EN.Certificate.SharedKeys.v32692,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove563)]⟩,
     ⟨(blockIndex 31), (blockIndex 212), ByShape.mark31, ByShape.mark212, ByShape.template126, [
       (EN.Certificate.SharedKeys.v25882,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove240),
       (EN.Certificate.SharedKeys.v32652,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove563)]⟩,
     ⟨(blockIndex 31), (blockIndex 213), ByShape.mark31, ByShape.mark213, ByShape.template126, [
       (EN.Certificate.SharedKeys.v25917,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove240),
       (EN.Certificate.SharedKeys.v32707,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove563)]⟩,
     ⟨(blockIndex 31), (blockIndex 214), ByShape.mark31, ByShape.mark214, ByShape.template126, [
       (EN.Certificate.SharedKeys.v25915,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove240),
       (EN.Certificate.SharedKeys.v32662,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove563)]⟩,
     ⟨(blockIndex 31), (blockIndex 215), ByShape.mark31, ByShape.mark215, ByShape.template126, [
       (EN.Certificate.SharedKeys.v25918,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove240),
       (EN.Certificate.SharedKeys.v32671,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove563)]⟩,
     ⟨(blockIndex 31), (blockIndex 216), ByShape.mark31, ByShape.mark216, ByShape.template127, [
       (EN.Certificate.SharedKeys.v26782,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove242),
       (EN.Certificate.SharedKeys.v32830,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove566)]⟩,
     ⟨(blockIndex 31), (blockIndex 217), ByShape.mark31, ByShape.mark217, ByShape.template127, [
       (EN.Certificate.SharedKeys.v26816,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove242),
       (EN.Certificate.SharedKeys.v32845,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove566)]⟩,
     ⟨(blockIndex 31), (blockIndex 218), ByShape.mark31, ByShape.mark218, ByShape.template127, [
       (EN.Certificate.SharedKeys.v26831,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove242),
       (EN.Certificate.SharedKeys.v32848,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove566)]⟩,
     ⟨(blockIndex 31), (blockIndex 219), ByShape.mark31, ByShape.mark219, ByShape.template127, [
       (EN.Certificate.SharedKeys.v26827,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove242),
       (EN.Certificate.SharedKeys.v32850,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove566)]⟩,
     ⟨(blockIndex 31), (blockIndex 220), ByShape.mark31, ByShape.mark220, ByShape.template127, [
       (EN.Certificate.SharedKeys.v26822,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove242),
       (EN.Certificate.SharedKeys.v32796,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove566)]⟩,
     ⟨(blockIndex 31), (blockIndex 221), ByShape.mark31, ByShape.mark221, ByShape.template127, [
       (EN.Certificate.SharedKeys.v26801,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove242),
       (EN.Certificate.SharedKeys.v32836,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove566)]⟩,
     ⟨(blockIndex 31), (blockIndex 222), ByShape.mark31, ByShape.mark222, ByShape.template127, [
       (EN.Certificate.SharedKeys.v26792,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove242),
       (EN.Certificate.SharedKeys.v32785,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove566)]⟩,
     ⟨(blockIndex 31), (blockIndex 223), ByShape.mark31, ByShape.mark223, ByShape.template127, [
       (EN.Certificate.SharedKeys.v26836,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove242),
       (EN.Certificate.SharedKeys.v32851,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove566)]⟩,
     ⟨(blockIndex 31), (blockIndex 224), ByShape.mark31, ByShape.mark224, ByShape.template127, [
       (EN.Certificate.SharedKeys.v26834,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove242),
       (EN.Certificate.SharedKeys.v32806,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove566)]⟩,
     ⟨(blockIndex 31), (blockIndex 225), ByShape.mark31, ByShape.mark225, ByShape.template127, [
       (EN.Certificate.SharedKeys.v26837,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove242),
       (EN.Certificate.SharedKeys.v32815,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove566)]⟩,
     ⟨(blockIndex 31), (blockIndex 262), ByShape.mark31, ByShape.mark262, ByShape.template128, [
       (EN.Certificate.SharedKeys.v30424,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove313),
       (EN.Certificate.SharedKeys.v32883,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove623)]⟩,
     ⟨(blockIndex 31), (blockIndex 263), ByShape.mark31, ByShape.mark263, ByShape.template128, [
       (EN.Certificate.SharedKeys.v30444,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove313),
       (EN.Certificate.SharedKeys.v32896,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove623)]⟩,
     ⟨(blockIndex 31), (blockIndex 265), ByShape.mark31, ByShape.mark265, ByShape.template128, [
       (EN.Certificate.SharedKeys.v30448,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove313),
       (EN.Certificate.SharedKeys.v32898,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove623)]⟩,
     ⟨(blockIndex 31), (blockIndex 266), ByShape.mark31, ByShape.mark266, ByShape.template128, [
       (EN.Certificate.SharedKeys.v30431,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove313),
       (EN.Certificate.SharedKeys.v32888,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove623)]⟩,
     ⟨(blockIndex 31), (blockIndex 267), ByShape.mark31, ByShape.mark267, ByShape.template128, [
       (EN.Certificate.SharedKeys.v30455,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove313),
       (EN.Certificate.SharedKeys.v32899,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove623)]⟩,
     ⟨(blockIndex 31), (blockIndex 268), ByShape.mark31, ByShape.mark268, ByShape.template128, [
       (EN.Certificate.SharedKeys.v30452,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove313),
       (EN.Certificate.SharedKeys.v32862,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove623)]⟩,
     ⟨(blockIndex 31), (blockIndex 270), ByShape.mark31, ByShape.mark270, ByShape.template128, [
       (EN.Certificate.SharedKeys.v30454,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove313),
       (EN.Certificate.SharedKeys.v32870,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove623)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives3008
end

section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives3040


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 31), (blockIndex 271), ByShape.mark31, ByShape.mark271, ByShape.template129, [
      (EN.Certificate.SharedKeys.v30899,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove315),
      (EN.Certificate.SharedKeys.v32999,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove627)]⟩,
     ⟨(blockIndex 31), (blockIndex 272), ByShape.mark31, ByShape.mark272, ByShape.template129, [
       (EN.Certificate.SharedKeys.v30927,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v33012,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove627)]⟩,
     ⟨(blockIndex 31), (blockIndex 274), ByShape.mark31, ByShape.mark274, ByShape.template129, [
       (EN.Certificate.SharedKeys.v30931,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v33014,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove627)]⟩,
     ⟨(blockIndex 31), (blockIndex 275), ByShape.mark31, ByShape.mark275, ByShape.template129, [
       (EN.Certificate.SharedKeys.v30920,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v32967,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove627)]⟩,
     ⟨(blockIndex 31), (blockIndex 276), ByShape.mark31, ByShape.mark276, ByShape.template129, [
       (EN.Certificate.SharedKeys.v30907,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v33004,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove627)]⟩,
     ⟨(blockIndex 31), (blockIndex 277), ByShape.mark31, ByShape.mark277, ByShape.template129, [
       (EN.Certificate.SharedKeys.v30938,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v33015,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove627)]⟩,
     ⟨(blockIndex 31), (blockIndex 278), ByShape.mark31, ByShape.mark278, ByShape.template129, [
       (EN.Certificate.SharedKeys.v30935,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v32978,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove627)]⟩,
     ⟨(blockIndex 31), (blockIndex 280), ByShape.mark31, ByShape.mark280, ByShape.template129, [
       (EN.Certificate.SharedKeys.v30937,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove315),
       (EN.Certificate.SharedKeys.v32986,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove627)]⟩,
     ⟨(blockIndex 31), (blockIndex 281), ByShape.mark31, ByShape.mark281, ByShape.template130, [
       (EN.Certificate.SharedKeys.v30464,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove321),
       (EN.Certificate.SharedKeys.v32941,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove639)]⟩,
     ⟨(blockIndex 31), (blockIndex 282), ByShape.mark31, ByShape.mark282, ByShape.template130, [
       (EN.Certificate.SharedKeys.v30480,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove321),
       (EN.Certificate.SharedKeys.v32954,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove639)]⟩,
     ⟨(blockIndex 31), (blockIndex 284), ByShape.mark31, ByShape.mark284, ByShape.template130, [
       (EN.Certificate.SharedKeys.v30483,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove321),
       (EN.Certificate.SharedKeys.v32956,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove639)]⟩,
     ⟨(blockIndex 31), (blockIndex 285), ByShape.mark31, ByShape.mark285, ByShape.template130, [
       (EN.Certificate.SharedKeys.v30469,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove321),
       (EN.Certificate.SharedKeys.v32946,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove639)]⟩,
     ⟨(blockIndex 31), (blockIndex 286), ByShape.mark31, ByShape.mark286, ByShape.template130, [
       (EN.Certificate.SharedKeys.v30464,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove322),
       (EN.Certificate.SharedKeys.v32909,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove639)]⟩,
     ⟨(blockIndex 31), (blockIndex 287), ByShape.mark31, ByShape.mark287, ByShape.template130, [
       (EN.Certificate.SharedKeys.v30484,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove321),
       (EN.Certificate.SharedKeys.v32957,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove639)]⟩,
     ⟨(blockIndex 31), (blockIndex 288), ByShape.mark31, ByShape.mark288, ByShape.template130, [
       (EN.Certificate.SharedKeys.v30480,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove322),
       (EN.Certificate.SharedKeys.v32920,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove639)]⟩,
     ⟨(blockIndex 31), (blockIndex 290), ByShape.mark31, ByShape.mark290, ByShape.template130, [
       (EN.Certificate.SharedKeys.v30483,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove322),
       (EN.Certificate.SharedKeys.v32928,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove639)]⟩,
     ⟨(blockIndex 31), (blockIndex 291), ByShape.mark31, ByShape.mark291, ByShape.template131, [
       (EN.Certificate.SharedKeys.v30948,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove324),
       (EN.Certificate.SharedKeys.v33068,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove645)]⟩,
     ⟨(blockIndex 31), (blockIndex 292), ByShape.mark31, ByShape.mark292, ByShape.template131, [
       (EN.Certificate.SharedKeys.v30970,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove324),
       (EN.Certificate.SharedKeys.v33081,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove645)]⟩,
     ⟨(blockIndex 31), (blockIndex 294), ByShape.mark31, ByShape.mark294, ByShape.template131, [
       (EN.Certificate.SharedKeys.v30973,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove324),
       (EN.Certificate.SharedKeys.v33083,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove645)]⟩,
     ⟨(blockIndex 31), (blockIndex 295), ByShape.mark31, ByShape.mark295, ByShape.template131, [
       (EN.Certificate.SharedKeys.v30963,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove324),
       (EN.Certificate.SharedKeys.v33036,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove645)]⟩,
     ⟨(blockIndex 31), (blockIndex 296), ByShape.mark31, ByShape.mark296, ByShape.template131, [
       (EN.Certificate.SharedKeys.v30954,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove324),
       (EN.Certificate.SharedKeys.v33073,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove645)]⟩,
     ⟨(blockIndex 31), (blockIndex 297), ByShape.mark31, ByShape.mark297, ByShape.template131, [
       (EN.Certificate.SharedKeys.v30948,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove325),
       (EN.Certificate.SharedKeys.v33026,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove645)]⟩,
     ⟨(blockIndex 31), (blockIndex 298), ByShape.mark31, ByShape.mark298, ByShape.template131, [
       (EN.Certificate.SharedKeys.v30974,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove324),
       (EN.Certificate.SharedKeys.v33084,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove645)]⟩,
     ⟨(blockIndex 31), (blockIndex 299), ByShape.mark31, ByShape.mark299, ByShape.template131, [
       (EN.Certificate.SharedKeys.v30970,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove325),
       (EN.Certificate.SharedKeys.v33047,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove645)]⟩,
     ⟨(blockIndex 31), (blockIndex 301), ByShape.mark31, ByShape.mark301, ByShape.template131, [
       (EN.Certificate.SharedKeys.v30973,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove325),
       (EN.Certificate.SharedKeys.v33055,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove645)]⟩,
     ⟨(blockIndex 32), (blockIndex 32), ByShape.mark32, ByShape.mark32, ByShape.template150, [
       (EN.Certificate.SharedKeys.v17497,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove100),
       (EN.Certificate.SharedKeys.v25270,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove417)]⟩,
     ⟨(blockIndex 32), (blockIndex 33), ByShape.mark32, ByShape.mark33, ByShape.template150, [
       (EN.Certificate.SharedKeys.v17498,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove100),
       (EN.Certificate.SharedKeys.v25271,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove417)]⟩,
     ⟨(blockIndex 32), (blockIndex 35), ByShape.mark32, ByShape.mark35, ByShape.template150, [
       (EN.Certificate.SharedKeys.v17499,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove100),
       (EN.Certificate.SharedKeys.v25273,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove417)]⟩,
     ⟨(blockIndex 32), (blockIndex 36), ByShape.mark32, ByShape.mark36, ByShape.template150, [
       (EN.Certificate.SharedKeys.v17499,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove103),
       (EN.Certificate.SharedKeys.v25272,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove418)]⟩,
     ⟨(blockIndex 32), (blockIndex 37), ByShape.mark32, ByShape.mark37, ByShape.template150, [
       (EN.Certificate.SharedKeys.v17500,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove100),
       (EN.Certificate.SharedKeys.v25275,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove417)]⟩,
     ⟨(blockIndex 32), (blockIndex 38), ByShape.mark32, ByShape.mark38, ByShape.template150, [
       (EN.Certificate.SharedKeys.v17500,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove103),
       (EN.Certificate.SharedKeys.v25274,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove418)]⟩,
     ⟨(blockIndex 32), (blockIndex 39), ByShape.mark32, ByShape.mark39, ByShape.template150, [
       (EN.Certificate.SharedKeys.v17501,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove100),
       (EN.Certificate.SharedKeys.v25276,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove417)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives3040
end
end
end

/- ENReplay.Batches.ProofsBlock342.B0012 -/
section
section
section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives3072


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 32), (blockIndex 53), ByShape.mark32, ByShape.mark53, ByShape.template151, [
      (EN.Certificate.SharedKeys.v19925,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove113),
      (EN.Certificate.SharedKeys.v27690,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove425)]⟩,
     ⟨(blockIndex 32), (blockIndex 54), ByShape.mark32, ByShape.mark54, ByShape.template151, [
       (EN.Certificate.SharedKeys.v19926,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove113),
       (EN.Certificate.SharedKeys.v27691,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove425)]⟩,
     ⟨(blockIndex 32), (blockIndex 55), ByShape.mark32, ByShape.mark55, ByShape.template151, [
       (EN.Certificate.SharedKeys.v19927,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove113),
       (EN.Certificate.SharedKeys.v27694,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove425)]⟩,
     ⟨(blockIndex 32), (blockIndex 56), ByShape.mark32, ByShape.mark56, ByShape.template151, [
       (EN.Certificate.SharedKeys.v19928,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove113),
       (EN.Certificate.SharedKeys.v27695,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove425)]⟩,
     ⟨(blockIndex 32), (blockIndex 57), ByShape.mark32, ByShape.mark57, ByShape.template151, [
       (EN.Certificate.SharedKeys.v19927,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove114),
       (EN.Certificate.SharedKeys.v27692,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove425)]⟩,
     ⟨(blockIndex 32), (blockIndex 58), ByShape.mark32, ByShape.mark58, ByShape.template151, [
       (EN.Certificate.SharedKeys.v19929,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove113),
       (EN.Certificate.SharedKeys.v27697,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove425)]⟩,
     ⟨(blockIndex 32), (blockIndex 59), ByShape.mark32, ByShape.mark59, ByShape.template151, [
       (EN.Certificate.SharedKeys.v19930,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove113),
       (EN.Certificate.SharedKeys.v27699,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove425)]⟩,
     ⟨(blockIndex 32), (blockIndex 60), ByShape.mark32, ByShape.mark60, ByShape.template151, [
       (EN.Certificate.SharedKeys.v19930,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove114),
       (EN.Certificate.SharedKeys.v27698,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove425)]⟩,
     ⟨(blockIndex 32), (blockIndex 61), ByShape.mark32, ByShape.mark61, ByShape.template152, [
       (EN.Certificate.SharedKeys.v20166,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove125),
       (EN.Certificate.SharedKeys.v28588,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove433)]⟩,
     ⟨(blockIndex 32), (blockIndex 62), ByShape.mark32, ByShape.mark62, ByShape.template152, [
       (EN.Certificate.SharedKeys.v20167,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove125),
       (EN.Certificate.SharedKeys.v28589,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove433)]⟩,
     ⟨(blockIndex 32), (blockIndex 63), ByShape.mark32, ByShape.mark63, ByShape.template152, [
       (EN.Certificate.SharedKeys.v20168,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove125),
       (EN.Certificate.SharedKeys.v28591,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove433)]⟩,
     ⟨(blockIndex 32), (blockIndex 64), ByShape.mark32, ByShape.mark64, ByShape.template152, [
       (EN.Certificate.SharedKeys.v20169,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove125),
       (EN.Certificate.SharedKeys.v28592,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove433)]⟩,
     ⟨(blockIndex 32), (blockIndex 65), ByShape.mark32, ByShape.mark65, ByShape.template152, [
       (EN.Certificate.SharedKeys.v20171,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove125),
       (EN.Certificate.SharedKeys.v28595,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove433)]⟩,
     ⟨(blockIndex 32), (blockIndex 66), ByShape.mark32, ByShape.mark66, ByShape.template152, [
       (EN.Certificate.SharedKeys.v20170,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove125),
       (EN.Certificate.SharedKeys.v28593,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove433)]⟩,
     ⟨(blockIndex 32), (blockIndex 67), ByShape.mark32, ByShape.mark67, ByShape.template152, [
       (EN.Certificate.SharedKeys.v20173,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove125),
       (EN.Certificate.SharedKeys.v28597,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove433)]⟩,
     ⟨(blockIndex 32), (blockIndex 68), ByShape.mark32, ByShape.mark68, ByShape.template152, [
       (EN.Certificate.SharedKeys.v20172,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove125),
       (EN.Certificate.SharedKeys.v28596,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove433)]⟩,
     ⟨(blockIndex 32), (blockIndex 69), ByShape.mark32, ByShape.mark69, ByShape.template153, [
       (EN.Certificate.SharedKeys.v20314,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove128),
       (EN.Certificate.SharedKeys.v28841,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove435)]⟩,
     ⟨(blockIndex 32), (blockIndex 70), ByShape.mark32, ByShape.mark70, ByShape.template153, [
       (EN.Certificate.SharedKeys.v20315,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove128),
       (EN.Certificate.SharedKeys.v28842,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove435)]⟩,
     ⟨(blockIndex 32), (blockIndex 71), ByShape.mark32, ByShape.mark71, ByShape.template153, [
       (EN.Certificate.SharedKeys.v20317,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove128),
       (EN.Certificate.SharedKeys.v28845,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove435)]⟩,
     ⟨(blockIndex 32), (blockIndex 72), ByShape.mark32, ByShape.mark72, ByShape.template153, [
       (EN.Certificate.SharedKeys.v20318,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove128),
       (EN.Certificate.SharedKeys.v28846,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove435)]⟩,
     ⟨(blockIndex 32), (blockIndex 73), ByShape.mark32, ByShape.mark73, ByShape.template153, [
       (EN.Certificate.SharedKeys.v20316,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove128),
       (EN.Certificate.SharedKeys.v28843,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove435)]⟩,
     ⟨(blockIndex 32), (blockIndex 74), ByShape.mark32, ByShape.mark74, ByShape.template153, [
       (EN.Certificate.SharedKeys.v20320,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove128),
       (EN.Certificate.SharedKeys.v28849,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove435)]⟩,
     ⟨(blockIndex 32), (blockIndex 75), ByShape.mark32, ByShape.mark75, ByShape.template153, [
       (EN.Certificate.SharedKeys.v20319,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove128),
       (EN.Certificate.SharedKeys.v28847,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove435)]⟩,
     ⟨(blockIndex 32), (blockIndex 76), ByShape.mark32, ByShape.mark76, ByShape.template153, [
       (EN.Certificate.SharedKeys.v20322,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove128),
       (EN.Certificate.SharedKeys.v28851,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove435)]⟩,
     ⟨(blockIndex 32), (blockIndex 77), ByShape.mark32, ByShape.mark77, ByShape.template153, [
       (EN.Certificate.SharedKeys.v20321,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove128),
       (EN.Certificate.SharedKeys.v28850,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove435)]⟩,
     ⟨(blockIndex 32), (blockIndex 116), ByShape.mark32, ByShape.mark116, ByShape.template154, [
       (EN.Certificate.SharedKeys.v23547,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove157),
       (EN.Certificate.SharedKeys.v32370,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove462)]⟩,
     ⟨(blockIndex 32), (blockIndex 117), ByShape.mark32, ByShape.mark117, ByShape.template154, [
       (EN.Certificate.SharedKeys.v23548,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove157),
       (EN.Certificate.SharedKeys.v32371,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove462)]⟩,
     ⟨(blockIndex 32), (blockIndex 119), ByShape.mark32, ByShape.mark119, ByShape.template154, [
       (EN.Certificate.SharedKeys.v23549,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove157),
       (EN.Certificate.SharedKeys.v32373,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove462)]⟩,
     ⟨(blockIndex 32), (blockIndex 120), ByShape.mark32, ByShape.mark120, ByShape.template154, [
       (EN.Certificate.SharedKeys.v23550,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove157),
       (EN.Certificate.SharedKeys.v32375,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove462)]⟩,
     ⟨(blockIndex 32), (blockIndex 121), ByShape.mark32, ByShape.mark121, ByShape.template154, [
       (EN.Certificate.SharedKeys.v23551,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove157),
       (EN.Certificate.SharedKeys.v32378,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove462)]⟩,
     ⟨(blockIndex 32), (blockIndex 122), ByShape.mark32, ByShape.mark122, ByShape.template154, [
       (EN.Certificate.SharedKeys.v23552,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove157),
       (EN.Certificate.SharedKeys.v32376,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove462)]⟩,
     ⟨(blockIndex 32), (blockIndex 124), ByShape.mark32, ByShape.mark124, ByShape.template155, [
       (EN.Certificate.SharedKeys.v23590,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove162),
       (EN.Certificate.SharedKeys.v32466,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove464)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives3072
end

section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives3104


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 32), (blockIndex 125), ByShape.mark32, ByShape.mark125, ByShape.template155, [
      (EN.Certificate.SharedKeys.v23591,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove162),
      (EN.Certificate.SharedKeys.v32468,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove464)]⟩,
     ⟨(blockIndex 32), (blockIndex 127), ByShape.mark32, ByShape.mark127, ByShape.template155, [
       (EN.Certificate.SharedKeys.v23592,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove162),
       (EN.Certificate.SharedKeys.v32470,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove464)]⟩,
     ⟨(blockIndex 32), (blockIndex 128), ByShape.mark32, ByShape.mark128, ByShape.template155, [
       (EN.Certificate.SharedKeys.v23591,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove166),
       (EN.Certificate.SharedKeys.v32467,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove464)]⟩,
     ⟨(blockIndex 32), (blockIndex 129), ByShape.mark32, ByShape.mark129, ByShape.template155, [
       (EN.Certificate.SharedKeys.v23593,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove162),
       (EN.Certificate.SharedKeys.v32472,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove464)]⟩,
     ⟨(blockIndex 32), (blockIndex 130), ByShape.mark32, ByShape.mark130, ByShape.template155, [
       (EN.Certificate.SharedKeys.v23594,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove162),
       (EN.Certificate.SharedKeys.v32475,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove464)]⟩,
     ⟨(blockIndex 32), (blockIndex 131), ByShape.mark32, ByShape.mark131, ByShape.template155, [
       (EN.Certificate.SharedKeys.v23594,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v32473,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove464)]⟩,
     ⟨(blockIndex 32), (blockIndex 133), ByShape.mark32, ByShape.mark133, ByShape.template156, [
       (EN.Certificate.SharedKeys.v23803,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove171),
       (EN.Certificate.SharedKeys.v32900,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove469)]⟩,
     ⟨(blockIndex 32), (blockIndex 134), ByShape.mark32, ByShape.mark134, ByShape.template156, [
       (EN.Certificate.SharedKeys.v23804,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove171),
       (EN.Certificate.SharedKeys.v32901,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove469)]⟩,
     ⟨(blockIndex 32), (blockIndex 136), ByShape.mark32, ByShape.mark136, ByShape.template156, [
       (EN.Certificate.SharedKeys.v23805,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove171),
       (EN.Certificate.SharedKeys.v32903,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove469)]⟩,
     ⟨(blockIndex 32), (blockIndex 137), ByShape.mark32, ByShape.mark137, ByShape.template156, [
       (EN.Certificate.SharedKeys.v23807,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove171),
       (EN.Certificate.SharedKeys.v32906,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove469)]⟩,
     ⟨(blockIndex 32), (blockIndex 138), ByShape.mark32, ByShape.mark138, ByShape.template156, [
       (EN.Certificate.SharedKeys.v23806,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove171),
       (EN.Certificate.SharedKeys.v32904,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove469)]⟩,
     ⟨(blockIndex 32), (blockIndex 139), ByShape.mark32, ByShape.mark139, ByShape.template156, [
       (EN.Certificate.SharedKeys.v23809,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove171),
       (EN.Certificate.SharedKeys.v32909,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove469)]⟩,
     ⟨(blockIndex 32), (blockIndex 140), ByShape.mark32, ByShape.mark140, ByShape.template156, [
       (EN.Certificate.SharedKeys.v23808,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove171),
       (EN.Certificate.SharedKeys.v32907,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove469)]⟩,
     ⟨(blockIndex 32), (blockIndex 142), ByShape.mark32, ByShape.mark142, ByShape.template157, [
       (EN.Certificate.SharedKeys.v23871,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove174),
       (EN.Certificate.SharedKeys.v33016,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove472)]⟩,
     ⟨(blockIndex 32), (blockIndex 143), ByShape.mark32, ByShape.mark143, ByShape.template157, [
       (EN.Certificate.SharedKeys.v23873,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove174),
       (EN.Certificate.SharedKeys.v33018,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove472)]⟩,
     ⟨(blockIndex 32), (blockIndex 145), ByShape.mark32, ByShape.mark145, ByShape.template157, [
       (EN.Certificate.SharedKeys.v23874,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove174),
       (EN.Certificate.SharedKeys.v33020,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove472)]⟩,
     ⟨(blockIndex 32), (blockIndex 146), ByShape.mark32, ByShape.mark146, ByShape.template157, [
       (EN.Certificate.SharedKeys.v23872,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove174),
       (EN.Certificate.SharedKeys.v33017,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove472)]⟩,
     ⟨(blockIndex 32), (blockIndex 147), ByShape.mark32, ByShape.mark147, ByShape.template157, [
       (EN.Certificate.SharedKeys.v23876,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove174),
       (EN.Certificate.SharedKeys.v33023,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove472)]⟩,
     ⟨(blockIndex 32), (blockIndex 148), ByShape.mark32, ByShape.mark148, ByShape.template157, [
       (EN.Certificate.SharedKeys.v23875,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove174),
       (EN.Certificate.SharedKeys.v33021,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove472)]⟩,
     ⟨(blockIndex 32), (blockIndex 149), ByShape.mark32, ByShape.mark149, ByShape.template157, [
       (EN.Certificate.SharedKeys.v23878,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove174),
       (EN.Certificate.SharedKeys.v33026,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove472)]⟩,
     ⟨(blockIndex 32), (blockIndex 150), ByShape.mark32, ByShape.mark150, ByShape.template157, [
       (EN.Certificate.SharedKeys.v23877,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove174),
       (EN.Certificate.SharedKeys.v33024,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove472)]⟩,
     ⟨(blockIndex 32), (blockIndex 165), ByShape.mark32, ByShape.mark165, ByShape.template158, [
       (EN.Certificate.SharedKeys.v24599,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove211),
       (EN.Certificate.SharedKeys.v34700,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove528)]⟩,
     ⟨(blockIndex 32), (blockIndex 166), ByShape.mark32, ByShape.mark166, ByShape.template158, [
       (EN.Certificate.SharedKeys.v24601,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove211),
       (EN.Certificate.SharedKeys.v34702,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove528)]⟩,
     ⟨(blockIndex 32), (blockIndex 168), ByShape.mark32, ByShape.mark168, ByShape.template158, [
       (EN.Certificate.SharedKeys.v24600,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove211),
       (EN.Certificate.SharedKeys.v34703,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove530)]⟩,
     ⟨(blockIndex 32), (blockIndex 169), ByShape.mark32, ByShape.mark169, ByShape.template158, [
       (EN.Certificate.SharedKeys.v24602,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove211),
       (EN.Certificate.SharedKeys.v34701,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove528)]⟩,
     ⟨(blockIndex 32), (blockIndex 170), ByShape.mark32, ByShape.mark170, ByShape.template158, [
       (EN.Certificate.SharedKeys.v24604,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove211),
       (EN.Certificate.SharedKeys.v34704,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove528)]⟩,
     ⟨(blockIndex 32), (blockIndex 171), ByShape.mark32, ByShape.mark171, ByShape.template158, [
       (EN.Certificate.SharedKeys.v24607,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove211),
       (EN.Certificate.SharedKeys.v34706,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove528)]⟩,
     ⟨(blockIndex 32), (blockIndex 172), ByShape.mark32, ByShape.mark172, ByShape.template158, [
       (EN.Certificate.SharedKeys.v24606,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove211),
       (EN.Certificate.SharedKeys.v34705,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove528)]⟩,
     ⟨(blockIndex 32), (blockIndex 173), ByShape.mark32, ByShape.mark173, ByShape.template159, [
       (EN.Certificate.SharedKeys.v25192,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove218),
       (EN.Certificate.SharedKeys.v34799,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove537)]⟩,
     ⟨(blockIndex 32), (blockIndex 174), ByShape.mark32, ByShape.mark174, ByShape.template159, [
       (EN.Certificate.SharedKeys.v25193,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove218),
       (EN.Certificate.SharedKeys.v34800,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove537)]⟩,
     ⟨(blockIndex 32), (blockIndex 176), ByShape.mark32, ByShape.mark176, ByShape.template159, [
       (EN.Certificate.SharedKeys.v25194,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove218),
       (EN.Certificate.SharedKeys.v34801,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove537)]⟩,
     ⟨(blockIndex 32), (blockIndex 177), ByShape.mark32, ByShape.mark177, ByShape.template159, [
       (EN.Certificate.SharedKeys.v25196,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove218),
       (EN.Certificate.SharedKeys.v34803,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove537)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives3104
end

section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives3136


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 32), (blockIndex 178), ByShape.mark32, ByShape.mark178, ByShape.template159, [
      (EN.Certificate.SharedKeys.v25197,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove218),
      (EN.Certificate.SharedKeys.v34802,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove537)]⟩,
     ⟨(blockIndex 32), (blockIndex 179), ByShape.mark32, ByShape.mark179, ByShape.template159, [
       (EN.Certificate.SharedKeys.v25199,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove218),
       (EN.Certificate.SharedKeys.v34805,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove537)]⟩,
     ⟨(blockIndex 32), (blockIndex 180), ByShape.mark32, ByShape.mark180, ByShape.template159, [
       (EN.Certificate.SharedKeys.v25200,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove218),
       (EN.Certificate.SharedKeys.v34804,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove537)]⟩,
     ⟨(blockIndex 32), (blockIndex 181), ByShape.mark32, ByShape.mark181, ByShape.template160, [
       (EN.Certificate.SharedKeys.v25270,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove221),
       (EN.Certificate.SharedKeys.v34834,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove541)]⟩,
     ⟨(blockIndex 32), (blockIndex 182), ByShape.mark32, ByShape.mark182, ByShape.template160, [
       (EN.Certificate.SharedKeys.v25271,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove221),
       (EN.Certificate.SharedKeys.v34836,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove541)]⟩,
     ⟨(blockIndex 32), (blockIndex 184), ByShape.mark32, ByShape.mark184, ByShape.template160, [
       (EN.Certificate.SharedKeys.v25272,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove221),
       (EN.Certificate.SharedKeys.v34837,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove541)]⟩,
     ⟨(blockIndex 32), (blockIndex 185), ByShape.mark32, ByShape.mark185, ByShape.template160, [
       (EN.Certificate.SharedKeys.v25272,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove222),
       (EN.Certificate.SharedKeys.v34835,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove541)]⟩,
     ⟨(blockIndex 32), (blockIndex 186), ByShape.mark32, ByShape.mark186, ByShape.template160, [
       (EN.Certificate.SharedKeys.v25274,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove221),
       (EN.Certificate.SharedKeys.v34839,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove541)]⟩,
     ⟨(blockIndex 32), (blockIndex 187), ByShape.mark32, ByShape.mark187, ByShape.template160, [
       (EN.Certificate.SharedKeys.v25274,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove222),
       (EN.Certificate.SharedKeys.v34838,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove541)]⟩,
     ⟨(blockIndex 32), (blockIndex 188), ByShape.mark32, ByShape.mark188, ByShape.template160, [
       (EN.Certificate.SharedKeys.v25276,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove221),
       (EN.Certificate.SharedKeys.v34841,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove541)]⟩,
     ⟨(blockIndex 32), (blockIndex 189), ByShape.mark32, ByShape.mark189, ByShape.template160, [
       (EN.Certificate.SharedKeys.v25277,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove221),
       (EN.Certificate.SharedKeys.v34840,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove541)]⟩,
     ⟨(blockIndex 32), (blockIndex 190), ByShape.mark32, ByShape.mark190, ByShape.template161, [
       (EN.Certificate.SharedKeys.v27565,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove234),
       (EN.Certificate.SharedKeys.v35045,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove556)]⟩,
     ⟨(blockIndex 32), (blockIndex 191), ByShape.mark32, ByShape.mark191, ByShape.template161, [
       (EN.Certificate.SharedKeys.v27556,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove234),
       (EN.Certificate.SharedKeys.v35046,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove556)]⟩,
     ⟨(blockIndex 32), (blockIndex 192), ByShape.mark32, ByShape.mark192, ByShape.template161, [
       (EN.Certificate.SharedKeys.v27568,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove234),
       (EN.Certificate.SharedKeys.v35047,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove556)]⟩,
     ⟨(blockIndex 32), (blockIndex 193), ByShape.mark32, ByShape.mark193, ByShape.template161, [
       (EN.Certificate.SharedKeys.v27566,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove234),
       (EN.Certificate.SharedKeys.v35048,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove556)]⟩,
     ⟨(blockIndex 32), (blockIndex 194), ByShape.mark32, ByShape.mark194, ByShape.template161, [
       (EN.Certificate.SharedKeys.v27571,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove234),
       (EN.Certificate.SharedKeys.v35051,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove556)]⟩,
     ⟨(blockIndex 32), (blockIndex 195), ByShape.mark32, ByShape.mark195, ByShape.template161, [
       (EN.Certificate.SharedKeys.v27570,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove234),
       (EN.Certificate.SharedKeys.v35052,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove556)]⟩,
     ⟨(blockIndex 32), (blockIndex 196), ByShape.mark32, ByShape.mark196, ByShape.template161, [
       (EN.Certificate.SharedKeys.v27569,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove234),
       (EN.Certificate.SharedKeys.v35049,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove556)]⟩,
     ⟨(blockIndex 32), (blockIndex 197), ByShape.mark32, ByShape.mark197, ByShape.template161, [
       (EN.Certificate.SharedKeys.v27573,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove234),
       (EN.Certificate.SharedKeys.v35050,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove556)]⟩,
     ⟨(blockIndex 32), (blockIndex 198), ByShape.mark32, ByShape.mark198, ByShape.template162, [
       (EN.Certificate.SharedKeys.v27690,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove236),
       (EN.Certificate.SharedKeys.v35096,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove559)]⟩,
     ⟨(blockIndex 32), (blockIndex 199), ByShape.mark32, ByShape.mark199, ByShape.template162, [
       (EN.Certificate.SharedKeys.v27691,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove236),
       (EN.Certificate.SharedKeys.v35097,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove559)]⟩,
     ⟨(blockIndex 32), (blockIndex 200), ByShape.mark32, ByShape.mark200, ByShape.template162, [
       (EN.Certificate.SharedKeys.v27694,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove236),
       (EN.Certificate.SharedKeys.v35098,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove559)]⟩,
     ⟨(blockIndex 32), (blockIndex 201), ByShape.mark32, ByShape.mark201, ByShape.template162, [
       (EN.Certificate.SharedKeys.v27693,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove236),
       (EN.Certificate.SharedKeys.v35099,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove559)]⟩,
     ⟨(blockIndex 32), (blockIndex 202), ByShape.mark32, ByShape.mark202, ByShape.template162, [
       (EN.Certificate.SharedKeys.v27692,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove236),
       (EN.Certificate.SharedKeys.v35088,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove559)]⟩,
     ⟨(blockIndex 32), (blockIndex 203), ByShape.mark32, ByShape.mark203, ByShape.template162, [
       (EN.Certificate.SharedKeys.v27696,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove236),
       (EN.Certificate.SharedKeys.v35102,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove559)]⟩,
     ⟨(blockIndex 32), (blockIndex 204), ByShape.mark32, ByShape.mark204, ByShape.template162, [
       (EN.Certificate.SharedKeys.v27699,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove236),
       (EN.Certificate.SharedKeys.v35103,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove559)]⟩,
     ⟨(blockIndex 32), (blockIndex 205), ByShape.mark32, ByShape.mark205, ByShape.template162, [
       (EN.Certificate.SharedKeys.v27698,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove236),
       (EN.Certificate.SharedKeys.v35100,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove559)]⟩,
     ⟨(blockIndex 32), (blockIndex 206), ByShape.mark32, ByShape.mark206, ByShape.template162, [
       (EN.Certificate.SharedKeys.v27700,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove236),
       (EN.Certificate.SharedKeys.v35101,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove559)]⟩,
     ⟨(blockIndex 32), (blockIndex 207), ByShape.mark32, ByShape.mark207, ByShape.template163, [
       (EN.Certificate.SharedKeys.v28588,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove241),
       (EN.Certificate.SharedKeys.v35343,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove564)]⟩,
     ⟨(blockIndex 32), (blockIndex 208), ByShape.mark32, ByShape.mark208, ByShape.template163, [
       (EN.Certificate.SharedKeys.v28589,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove241),
       (EN.Certificate.SharedKeys.v35344,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove564)]⟩,
     ⟨(blockIndex 32), (blockIndex 209), ByShape.mark32, ByShape.mark209, ByShape.template163, [
       (EN.Certificate.SharedKeys.v28591,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove241),
       (EN.Certificate.SharedKeys.v35345,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove564)]⟩,
     ⟨(blockIndex 32), (blockIndex 210), ByShape.mark32, ByShape.mark210, ByShape.template163, [
       (EN.Certificate.SharedKeys.v28590,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove241),
       (EN.Certificate.SharedKeys.v35346,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove564)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives3136
end

section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives3168


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 32), (blockIndex 211), ByShape.mark32, ByShape.mark211, ByShape.template163, [
      (EN.Certificate.SharedKeys.v28594,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove241),
      (EN.Certificate.SharedKeys.v35350,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove564)]⟩,
     ⟨(blockIndex 32), (blockIndex 212), ByShape.mark32, ByShape.mark212, ByShape.template163, [
       (EN.Certificate.SharedKeys.v28593,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove241),
       (EN.Certificate.SharedKeys.v35347,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove564)]⟩,
     ⟨(blockIndex 32), (blockIndex 213), ByShape.mark32, ByShape.mark213, ByShape.template163, [
       (EN.Certificate.SharedKeys.v28597,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove241),
       (EN.Certificate.SharedKeys.v35351,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove564)]⟩,
     ⟨(blockIndex 32), (blockIndex 214), ByShape.mark32, ByShape.mark214, ByShape.template163, [
       (EN.Certificate.SharedKeys.v28596,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove241),
       (EN.Certificate.SharedKeys.v35348,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove564)]⟩,
     ⟨(blockIndex 32), (blockIndex 215), ByShape.mark32, ByShape.mark215, ByShape.template163, [
       (EN.Certificate.SharedKeys.v28598,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove241),
       (EN.Certificate.SharedKeys.v35349,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove564)]⟩,
     ⟨(blockIndex 32), (blockIndex 216), ByShape.mark32, ByShape.mark216, ByShape.template164, [
       (EN.Certificate.SharedKeys.v28841,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove243),
       (EN.Certificate.SharedKeys.v35404,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove567)]⟩,
     ⟨(blockIndex 32), (blockIndex 217), ByShape.mark32, ByShape.mark217, ByShape.template164, [
       (EN.Certificate.SharedKeys.v28842,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove243),
       (EN.Certificate.SharedKeys.v35405,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove567)]⟩,
     ⟨(blockIndex 32), (blockIndex 218), ByShape.mark32, ByShape.mark218, ByShape.template164, [
       (EN.Certificate.SharedKeys.v28845,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove243),
       (EN.Certificate.SharedKeys.v35406,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove567)]⟩,
     ⟨(blockIndex 32), (blockIndex 219), ByShape.mark32, ByShape.mark219, ByShape.template164, [
       (EN.Certificate.SharedKeys.v28844,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove243),
       (EN.Certificate.SharedKeys.v35407,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove567)]⟩,
     ⟨(blockIndex 32), (blockIndex 220), ByShape.mark32, ByShape.mark220, ByShape.template164, [
       (EN.Certificate.SharedKeys.v28843,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove243),
       (EN.Certificate.SharedKeys.v35395,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove567)]⟩,
     ⟨(blockIndex 32), (blockIndex 221), ByShape.mark32, ByShape.mark221, ByShape.template164, [
       (EN.Certificate.SharedKeys.v28848,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove243),
       (EN.Certificate.SharedKeys.v35411,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove567)]⟩,
     ⟨(blockIndex 32), (blockIndex 222), ByShape.mark32, ByShape.mark222, ByShape.template164, [
       (EN.Certificate.SharedKeys.v28847,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove243),
       (EN.Certificate.SharedKeys.v35408,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove567)]⟩,
     ⟨(blockIndex 32), (blockIndex 223), ByShape.mark32, ByShape.mark223, ByShape.template164, [
       (EN.Certificate.SharedKeys.v28851,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove243),
       (EN.Certificate.SharedKeys.v35412,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove567)]⟩,
     ⟨(blockIndex 32), (blockIndex 224), ByShape.mark32, ByShape.mark224, ByShape.template164, [
       (EN.Certificate.SharedKeys.v28850,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove243),
       (EN.Certificate.SharedKeys.v35409,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove567)]⟩,
     ⟨(blockIndex 32), (blockIndex 225), ByShape.mark32, ByShape.mark225, ByShape.template164, [
       (EN.Certificate.SharedKeys.v28852,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove243),
       (EN.Certificate.SharedKeys.v35410,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove567)]⟩,
     ⟨(blockIndex 32), (blockIndex 262), ByShape.mark32, ByShape.mark262, ByShape.template165, [
       (EN.Certificate.SharedKeys.v32370,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove314),
       (EN.Certificate.SharedKeys.v35498,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove625)]⟩,
     ⟨(blockIndex 32), (blockIndex 263), ByShape.mark32, ByShape.mark263, ByShape.template165, [
       (EN.Certificate.SharedKeys.v32371,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove314),
       (EN.Certificate.SharedKeys.v35499,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove625)]⟩,
     ⟨(blockIndex 32), (blockIndex 265), ByShape.mark32, ByShape.mark265, ByShape.template165, [
       (EN.Certificate.SharedKeys.v32372,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove314),
       (EN.Certificate.SharedKeys.v35500,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove625)]⟩,
     ⟨(blockIndex 32), (blockIndex 266), ByShape.mark32, ByShape.mark266, ByShape.template165, [
       (EN.Certificate.SharedKeys.v32374,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove314),
       (EN.Certificate.SharedKeys.v35503,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove625)]⟩,
     ⟨(blockIndex 32), (blockIndex 267), ByShape.mark32, ByShape.mark267, ByShape.template165, [
       (EN.Certificate.SharedKeys.v32378,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove314),
       (EN.Certificate.SharedKeys.v35504,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove625)]⟩,
     ⟨(blockIndex 32), (blockIndex 268), ByShape.mark32, ByShape.mark268, ByShape.template165, [
       (EN.Certificate.SharedKeys.v32376,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove314),
       (EN.Certificate.SharedKeys.v35501,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove625)]⟩,
     ⟨(blockIndex 32), (blockIndex 270), ByShape.mark32, ByShape.mark270, ByShape.template165, [
       (EN.Certificate.SharedKeys.v32377,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove314),
       (EN.Certificate.SharedKeys.v35502,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove625)]⟩,
     ⟨(blockIndex 32), (blockIndex 271), ByShape.mark32, ByShape.mark271, ByShape.template166, [
       (EN.Certificate.SharedKeys.v32466,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v35543,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove629)]⟩,
     ⟨(blockIndex 32), (blockIndex 272), ByShape.mark32, ByShape.mark272, ByShape.template166, [
       (EN.Certificate.SharedKeys.v32468,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v35544,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove629)]⟩,
     ⟨(blockIndex 32), (blockIndex 274), ByShape.mark32, ByShape.mark274, ByShape.template166, [
       (EN.Certificate.SharedKeys.v32469,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v35545,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove629)]⟩,
     ⟨(blockIndex 32), (blockIndex 275), ByShape.mark32, ByShape.mark275, ByShape.template166, [
       (EN.Certificate.SharedKeys.v32467,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v35536,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove629)]⟩,
     ⟨(blockIndex 32), (blockIndex 276), ByShape.mark32, ByShape.mark276, ByShape.template166, [
       (EN.Certificate.SharedKeys.v32471,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v35548,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove629)]⟩,
     ⟨(blockIndex 32), (blockIndex 277), ByShape.mark32, ByShape.mark277, ByShape.template166, [
       (EN.Certificate.SharedKeys.v32475,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v35549,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove629)]⟩,
     ⟨(blockIndex 32), (blockIndex 278), ByShape.mark32, ByShape.mark278, ByShape.template166, [
       (EN.Certificate.SharedKeys.v32473,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v35546,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove629)]⟩,
     ⟨(blockIndex 32), (blockIndex 280), ByShape.mark32, ByShape.mark280, ByShape.template166, [
       (EN.Certificate.SharedKeys.v32474,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v35547,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove629)]⟩,
     ⟨(blockIndex 32), (blockIndex 281), ByShape.mark32, ByShape.mark281, ByShape.template167, [
       (EN.Certificate.SharedKeys.v32900,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v35580,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove641)]⟩,
     ⟨(blockIndex 32), (blockIndex 282), ByShape.mark32, ByShape.mark282, ByShape.template167, [
       (EN.Certificate.SharedKeys.v32901,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v35581,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove641)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives3168
end

section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives3200


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 32), (blockIndex 284), ByShape.mark32, ByShape.mark284, ByShape.template167, [
      (EN.Certificate.SharedKeys.v32902,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove323),
      (EN.Certificate.SharedKeys.v35582,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove641)]⟩,
     ⟨(blockIndex 32), (blockIndex 285), ByShape.mark32, ByShape.mark285, ByShape.template167, [
       (EN.Certificate.SharedKeys.v32905,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v35586,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove641)]⟩,
     ⟨(blockIndex 32), (blockIndex 286), ByShape.mark32, ByShape.mark286, ByShape.template167, [
       (EN.Certificate.SharedKeys.v32904,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v35583,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove641)]⟩,
     ⟨(blockIndex 32), (blockIndex 287), ByShape.mark32, ByShape.mark287, ByShape.template167, [
       (EN.Certificate.SharedKeys.v32909,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v35587,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove641)]⟩,
     ⟨(blockIndex 32), (blockIndex 288), ByShape.mark32, ByShape.mark288, ByShape.template167, [
       (EN.Certificate.SharedKeys.v32907,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v35584,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove641)]⟩,
     ⟨(blockIndex 32), (blockIndex 290), ByShape.mark32, ByShape.mark290, ByShape.template167, [
       (EN.Certificate.SharedKeys.v32908,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v35585,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove641)]⟩,
     ⟨(blockIndex 32), (blockIndex 291), ByShape.mark32, ByShape.mark291, ByShape.template168, [
       (EN.Certificate.SharedKeys.v33016,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove326),
       (EN.Certificate.SharedKeys.v35613,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove647)]⟩,
     ⟨(blockIndex 32), (blockIndex 292), ByShape.mark32, ByShape.mark292, ByShape.template168, [
       (EN.Certificate.SharedKeys.v33018,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove326),
       (EN.Certificate.SharedKeys.v35614,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove647)]⟩,
     ⟨(blockIndex 32), (blockIndex 294), ByShape.mark32, ByShape.mark294, ByShape.template168, [
       (EN.Certificate.SharedKeys.v33019,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove326),
       (EN.Certificate.SharedKeys.v35615,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove647)]⟩,
     ⟨(blockIndex 32), (blockIndex 295), ByShape.mark32, ByShape.mark295, ByShape.template168, [
       (EN.Certificate.SharedKeys.v33017,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove326),
       (EN.Certificate.SharedKeys.v35608,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove647)]⟩,
     ⟨(blockIndex 32), (blockIndex 296), ByShape.mark32, ByShape.mark296, ByShape.template168, [
       (EN.Certificate.SharedKeys.v33022,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove326),
       (EN.Certificate.SharedKeys.v35619,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove647)]⟩,
     ⟨(blockIndex 32), (blockIndex 297), ByShape.mark32, ByShape.mark297, ByShape.template168, [
       (EN.Certificate.SharedKeys.v33021,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove326),
       (EN.Certificate.SharedKeys.v35616,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove647)]⟩,
     ⟨(blockIndex 32), (blockIndex 298), ByShape.mark32, ByShape.mark298, ByShape.template168, [
       (EN.Certificate.SharedKeys.v33026,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove326),
       (EN.Certificate.SharedKeys.v35620,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove647)]⟩,
     ⟨(blockIndex 32), (blockIndex 299), ByShape.mark32, ByShape.mark299, ByShape.template168, [
       (EN.Certificate.SharedKeys.v33024,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove326),
       (EN.Certificate.SharedKeys.v35617,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove647)]⟩,
     ⟨(blockIndex 32), (blockIndex 301), ByShape.mark32, ByShape.mark301, ByShape.template168, [
       (EN.Certificate.SharedKeys.v33025,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove326),
       (EN.Certificate.SharedKeys.v35618,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove647)]⟩,
     ⟨(blockIndex 33), (blockIndex 33), ByShape.mark33, ByShape.mark33, ByShape.template150, [
       (EN.Certificate.SharedKeys.v17502,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove100),
       (EN.Certificate.SharedKeys.v25278,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove417)]⟩,
     ⟨(blockIndex 33), (blockIndex 34), ByShape.mark33, ByShape.mark34, ByShape.template150, [
       (EN.Certificate.SharedKeys.v17503,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove100),
       (EN.Certificate.SharedKeys.v25280,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove417)]⟩,
     ⟨(blockIndex 33), (blockIndex 35), ByShape.mark33, ByShape.mark35, ByShape.template150, [
       (EN.Certificate.SharedKeys.v17504,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove100),
       (EN.Certificate.SharedKeys.v25281,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove417)]⟩,
     ⟨(blockIndex 33), (blockIndex 36), ByShape.mark33, ByShape.mark36, ByShape.template150, [
       (EN.Certificate.SharedKeys.v17504,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove103),
       (EN.Certificate.SharedKeys.v25279,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove418)]⟩,
     ⟨(blockIndex 33), (blockIndex 37), ByShape.mark33, ByShape.mark37, ByShape.template150, [
       (EN.Certificate.SharedKeys.v17505,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove100),
       (EN.Certificate.SharedKeys.v25283,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove417)]⟩,
     ⟨(blockIndex 33), (blockIndex 38), ByShape.mark33, ByShape.mark38, ByShape.template150, [
       (EN.Certificate.SharedKeys.v17505,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove103),
       (EN.Certificate.SharedKeys.v25282,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove418)]⟩,
     ⟨(blockIndex 33), (blockIndex 39), ByShape.mark33, ByShape.mark39, ByShape.template150, [
       (EN.Certificate.SharedKeys.v17506,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove100),
       (EN.Certificate.SharedKeys.v25284,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove417)]⟩,
     ⟨(blockIndex 33), (blockIndex 53), ByShape.mark33, ByShape.mark53, ByShape.template151, [
       (EN.Certificate.SharedKeys.v19926,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove113),
       (EN.Certificate.SharedKeys.v27691,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove425)]⟩,
     ⟨(blockIndex 33), (blockIndex 55), ByShape.mark33, ByShape.mark55, ByShape.template151, [
       (EN.Certificate.SharedKeys.v19928,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove116),
       (EN.Certificate.SharedKeys.v27695,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove426)]⟩,
     ⟨(blockIndex 33), (blockIndex 56), ByShape.mark33, ByShape.mark56, ByShape.template151, [
       (EN.Certificate.SharedKeys.v19927,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove116),
       (EN.Certificate.SharedKeys.v27694,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove426)]⟩,
     ⟨(blockIndex 33), (blockIndex 57), ByShape.mark33, ByShape.mark57, ByShape.template151, [
       (EN.Certificate.SharedKeys.v19928,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove119),
       (EN.Certificate.SharedKeys.v27693,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove426)]⟩,
     ⟨(blockIndex 33), (blockIndex 58), ByShape.mark33, ByShape.mark58, ByShape.template151, [
       (EN.Certificate.SharedKeys.v19930,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove116),
       (EN.Certificate.SharedKeys.v27699,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove426)]⟩,
     ⟨(blockIndex 33), (blockIndex 59), ByShape.mark33, ByShape.mark59, ByShape.template151, [
       (EN.Certificate.SharedKeys.v19929,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove116),
       (EN.Certificate.SharedKeys.v27697,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove426)]⟩,
     ⟨(blockIndex 33), (blockIndex 60), ByShape.mark33, ByShape.mark60, ByShape.template151, [
       (EN.Certificate.SharedKeys.v19929,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove119),
       (EN.Certificate.SharedKeys.v27696,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove426)]⟩,
     ⟨(blockIndex 33), (blockIndex 61), ByShape.mark33, ByShape.mark61, ByShape.template152, [
       (EN.Certificate.SharedKeys.v20167,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove125),
       (EN.Certificate.SharedKeys.v28589,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove433)]⟩,
     ⟨(blockIndex 33), (blockIndex 62), ByShape.mark33, ByShape.mark62, ByShape.template152, [
       (EN.Certificate.SharedKeys.v20174,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove125),
       (EN.Certificate.SharedKeys.v28599,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove433)]⟩,
     ⟨(blockIndex 33), (blockIndex 63), ByShape.mark33, ByShape.mark63, ByShape.template152, [
       (EN.Certificate.SharedKeys.v20175,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove125),
       (EN.Certificate.SharedKeys.v28601,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove433)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives3200
end

section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives3232


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 33), (blockIndex 64), ByShape.mark33, ByShape.mark64, ByShape.template152, [
      (EN.Certificate.SharedKeys.v20176,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove125),
      (EN.Certificate.SharedKeys.v28602,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove433)]⟩,
     ⟨(blockIndex 33), (blockIndex 65), ByShape.mark33, ByShape.mark65, ByShape.template152, [
       (EN.Certificate.SharedKeys.v20178,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove125),
       (EN.Certificate.SharedKeys.v28605,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove433)]⟩,
     ⟨(blockIndex 33), (blockIndex 66), ByShape.mark33, ByShape.mark66, ByShape.template152, [
       (EN.Certificate.SharedKeys.v20177,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove125),
       (EN.Certificate.SharedKeys.v28603,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove433)]⟩,
     ⟨(blockIndex 33), (blockIndex 67), ByShape.mark33, ByShape.mark67, ByShape.template152, [
       (EN.Certificate.SharedKeys.v20180,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove125),
       (EN.Certificate.SharedKeys.v28607,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove433)]⟩,
     ⟨(blockIndex 33), (blockIndex 68), ByShape.mark33, ByShape.mark68, ByShape.template152, [
       (EN.Certificate.SharedKeys.v20179,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove125),
       (EN.Certificate.SharedKeys.v28606,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove433)]⟩,
     ⟨(blockIndex 33), (blockIndex 69), ByShape.mark33, ByShape.mark69, ByShape.template153, [
       (EN.Certificate.SharedKeys.v20315,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove128),
       (EN.Certificate.SharedKeys.v28842,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove435)]⟩,
     ⟨(blockIndex 33), (blockIndex 70), ByShape.mark33, ByShape.mark70, ByShape.template153, [
       (EN.Certificate.SharedKeys.v20323,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove128),
       (EN.Certificate.SharedKeys.v28853,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove435)]⟩,
     ⟨(blockIndex 33), (blockIndex 71), ByShape.mark33, ByShape.mark71, ByShape.template153, [
       (EN.Certificate.SharedKeys.v20325,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove128),
       (EN.Certificate.SharedKeys.v28856,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove435)]⟩,
     ⟨(blockIndex 33), (blockIndex 72), ByShape.mark33, ByShape.mark72, ByShape.template153, [
       (EN.Certificate.SharedKeys.v20326,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove128),
       (EN.Certificate.SharedKeys.v28857,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove435)]⟩,
     ⟨(blockIndex 33), (blockIndex 73), ByShape.mark33, ByShape.mark73, ByShape.template153, [
       (EN.Certificate.SharedKeys.v20324,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove128),
       (EN.Certificate.SharedKeys.v28854,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove435)]⟩,
     ⟨(blockIndex 33), (blockIndex 74), ByShape.mark33, ByShape.mark74, ByShape.template153, [
       (EN.Certificate.SharedKeys.v20328,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove128),
       (EN.Certificate.SharedKeys.v28860,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove435)]⟩,
     ⟨(blockIndex 33), (blockIndex 75), ByShape.mark33, ByShape.mark75, ByShape.template153, [
       (EN.Certificate.SharedKeys.v20327,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove128),
       (EN.Certificate.SharedKeys.v28858,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove435)]⟩,
     ⟨(blockIndex 33), (blockIndex 76), ByShape.mark33, ByShape.mark76, ByShape.template153, [
       (EN.Certificate.SharedKeys.v20330,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove128),
       (EN.Certificate.SharedKeys.v28862,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove435)]⟩,
     ⟨(blockIndex 33), (blockIndex 77), ByShape.mark33, ByShape.mark77, ByShape.template153, [
       (EN.Certificate.SharedKeys.v20329,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove128),
       (EN.Certificate.SharedKeys.v28861,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove435)]⟩,
     ⟨(blockIndex 33), (blockIndex 92), ByShape.mark33, ByShape.mark92, ByShape.template169, [
       (EN.Certificate.SharedKeys.v19931,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove142),
       (EN.Certificate.SharedKeys.v27710,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove446)]⟩,
     ⟨(blockIndex 33), (blockIndex 94), ByShape.mark33, ByShape.mark94, ByShape.template169, [
       (EN.Certificate.SharedKeys.v19933,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove142),
       (EN.Certificate.SharedKeys.v27711,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove446)]⟩,
     ⟨(blockIndex 33), (blockIndex 95), ByShape.mark33, ByShape.mark95, ByShape.template169, [
       (EN.Certificate.SharedKeys.v19932,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove142),
       (EN.Certificate.SharedKeys.v27703,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove446)]⟩,
     ⟨(blockIndex 33), (blockIndex 96), ByShape.mark33, ByShape.mark96, ByShape.template169, [
       (EN.Certificate.SharedKeys.v19934,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove142),
       (EN.Certificate.SharedKeys.v27713,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove446)]⟩,
     ⟨(blockIndex 33), (blockIndex 97), ByShape.mark33, ByShape.mark97, ByShape.template169, [
       (EN.Certificate.SharedKeys.v19935,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove142),
       (EN.Certificate.SharedKeys.v27715,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove446)]⟩,
     ⟨(blockIndex 33), (blockIndex 98), ByShape.mark33, ByShape.mark98, ByShape.template169, [
       (EN.Certificate.SharedKeys.v19936,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove142),
       (EN.Certificate.SharedKeys.v27714,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove446)]⟩,
     ⟨(blockIndex 33), (blockIndex 99), ByShape.mark33, ByShape.mark99, ByShape.template170, [
       (EN.Certificate.SharedKeys.v20168,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove144),
       (EN.Certificate.SharedKeys.v28591,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove449)]⟩,
     ⟨(blockIndex 33), (blockIndex 100), ByShape.mark33, ByShape.mark100, ByShape.template170, [
       (EN.Certificate.SharedKeys.v20181,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove144),
       (EN.Certificate.SharedKeys.v28618,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove449)]⟩,
     ⟨(blockIndex 33), (blockIndex 101), ByShape.mark33, ByShape.mark101, ByShape.template170, [
       (EN.Certificate.SharedKeys.v20175,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove144),
       (EN.Certificate.SharedKeys.v28601,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove449)]⟩,
     ⟨(blockIndex 33), (blockIndex 102), ByShape.mark33, ByShape.mark102, ByShape.template170, [
       (EN.Certificate.SharedKeys.v20182,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove144),
       (EN.Certificate.SharedKeys.v28619,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove449)]⟩,
     ⟨(blockIndex 33), (blockIndex 103), ByShape.mark33, ByShape.mark103, ByShape.template170, [
       (EN.Certificate.SharedKeys.v20184,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove144),
       (EN.Certificate.SharedKeys.v28622,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove449)]⟩,
     ⟨(blockIndex 33), (blockIndex 104), ByShape.mark33, ByShape.mark104, ByShape.template170, [
       (EN.Certificate.SharedKeys.v20183,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove144),
       (EN.Certificate.SharedKeys.v28620,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove449)]⟩,
     ⟨(blockIndex 33), (blockIndex 105), ByShape.mark33, ByShape.mark105, ByShape.template170, [
       (EN.Certificate.SharedKeys.v20186,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove144),
       (EN.Certificate.SharedKeys.v28624,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove449)]⟩,
     ⟨(blockIndex 33), (blockIndex 106), ByShape.mark33, ByShape.mark106, ByShape.template170, [
       (EN.Certificate.SharedKeys.v20185,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove144),
       (EN.Certificate.SharedKeys.v28623,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove449)]⟩,
     ⟨(blockIndex 33), (blockIndex 107), ByShape.mark33, ByShape.mark107, ByShape.template171, [
       (EN.Certificate.SharedKeys.v20317,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove146),
       (EN.Certificate.SharedKeys.v28845,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove451)]⟩,
     ⟨(blockIndex 33), (blockIndex 108), ByShape.mark33, ByShape.mark108, ByShape.template171, [
       (EN.Certificate.SharedKeys.v20338,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove146),
       (EN.Certificate.SharedKeys.v28883,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove451)]⟩,
     ⟨(blockIndex 33), (blockIndex 109), ByShape.mark33, ByShape.mark109, ByShape.template171, [
       (EN.Certificate.SharedKeys.v20325,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove146),
       (EN.Certificate.SharedKeys.v28856,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove451)]⟩,
     ⟨(blockIndex 33), (blockIndex 110), ByShape.mark33, ByShape.mark110, ByShape.template171, [
       (EN.Certificate.SharedKeys.v20339,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove146),
       (EN.Certificate.SharedKeys.v28884,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove451)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives3232
end

section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives3264


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 33), (blockIndex 111), ByShape.mark33, ByShape.mark111, ByShape.template171, [
      (EN.Certificate.SharedKeys.v20332,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove146),
      (EN.Certificate.SharedKeys.v28866,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove451)]⟩,
     ⟨(blockIndex 33), (blockIndex 112), ByShape.mark33, ByShape.mark112, ByShape.template171, [
       (EN.Certificate.SharedKeys.v20341,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove146),
       (EN.Certificate.SharedKeys.v28887,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove451)]⟩,
     ⟨(blockIndex 33), (blockIndex 113), ByShape.mark33, ByShape.mark113, ByShape.template171, [
       (EN.Certificate.SharedKeys.v20340,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove146),
       (EN.Certificate.SharedKeys.v28885,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove451)]⟩,
     ⟨(blockIndex 33), (blockIndex 114), ByShape.mark33, ByShape.mark114, ByShape.template171, [
       (EN.Certificate.SharedKeys.v20343,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove146),
       (EN.Certificate.SharedKeys.v28889,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove451)]⟩,
     ⟨(blockIndex 33), (blockIndex 115), ByShape.mark33, ByShape.mark115, ByShape.template171, [
       (EN.Certificate.SharedKeys.v20342,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove146),
       (EN.Certificate.SharedKeys.v28888,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove451)]⟩,
     ⟨(blockIndex 33), (blockIndex 116), ByShape.mark33, ByShape.mark116, ByShape.template154, [
       (EN.Certificate.SharedKeys.v23548,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove157),
       (EN.Certificate.SharedKeys.v32371,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove462)]⟩,
     ⟨(blockIndex 33), (blockIndex 117), ByShape.mark33, ByShape.mark117, ByShape.template154, [
       (EN.Certificate.SharedKeys.v23553,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove157),
       (EN.Certificate.SharedKeys.v32379,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove462)]⟩,
     ⟨(blockIndex 33), (blockIndex 118), ByShape.mark33, ByShape.mark118, ByShape.template154, [
       (EN.Certificate.SharedKeys.v23554,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove157),
       (EN.Certificate.SharedKeys.v32380,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove462)]⟩,
     ⟨(blockIndex 33), (blockIndex 119), ByShape.mark33, ByShape.mark119, ByShape.template154, [
       (EN.Certificate.SharedKeys.v23555,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove157),
       (EN.Certificate.SharedKeys.v32382,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove462)]⟩,
     ⟨(blockIndex 33), (blockIndex 120), ByShape.mark33, ByShape.mark120, ByShape.template154, [
       (EN.Certificate.SharedKeys.v23556,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove157),
       (EN.Certificate.SharedKeys.v32384,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove462)]⟩,
     ⟨(blockIndex 33), (blockIndex 121), ByShape.mark33, ByShape.mark121, ByShape.template154, [
       (EN.Certificate.SharedKeys.v23557,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove157),
       (EN.Certificate.SharedKeys.v32388,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove462)]⟩,
     ⟨(blockIndex 33), (blockIndex 122), ByShape.mark33, ByShape.mark122, ByShape.template154, [
       (EN.Certificate.SharedKeys.v23558,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove157),
       (EN.Certificate.SharedKeys.v32385,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove462)]⟩,
     ⟨(blockIndex 33), (blockIndex 123), ByShape.mark33, ByShape.mark123, ByShape.template154, [
       (EN.Certificate.SharedKeys.v23559,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove157),
       (EN.Certificate.SharedKeys.v32386,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove462)]⟩,
     ⟨(blockIndex 33), (blockIndex 124), ByShape.mark33, ByShape.mark124, ByShape.template155, [
       (EN.Certificate.SharedKeys.v23591,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove162),
       (EN.Certificate.SharedKeys.v32468,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove464)]⟩,
     ⟨(blockIndex 33), (blockIndex 125), ByShape.mark33, ByShape.mark125, ByShape.template155, [
       (EN.Certificate.SharedKeys.v23595,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove162),
       (EN.Certificate.SharedKeys.v32485,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove464)]⟩,
     ⟨(blockIndex 33), (blockIndex 126), ByShape.mark33, ByShape.mark126, ByShape.template155, [
       (EN.Certificate.SharedKeys.v23596,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove162),
       (EN.Certificate.SharedKeys.v32486,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove464)]⟩,
     ⟨(blockIndex 33), (blockIndex 127), ByShape.mark33, ByShape.mark127, ByShape.template155, [
       (EN.Certificate.SharedKeys.v23597,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove162),
       (EN.Certificate.SharedKeys.v32488,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove464)]⟩,
     ⟨(blockIndex 33), (blockIndex 128), ByShape.mark33, ByShape.mark128, ByShape.template155, [
       (EN.Certificate.SharedKeys.v23596,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v32477,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove464)]⟩,
     ⟨(blockIndex 33), (blockIndex 129), ByShape.mark33, ByShape.mark129, ByShape.template155, [
       (EN.Certificate.SharedKeys.v23598,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove162),
       (EN.Certificate.SharedKeys.v32490,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove464)]⟩,
     ⟨(blockIndex 33), (blockIndex 130), ByShape.mark33, ByShape.mark130, ByShape.template155, [
       (EN.Certificate.SharedKeys.v23599,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove162),
       (EN.Certificate.SharedKeys.v32494,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove464)]⟩,
     ⟨(blockIndex 33), (blockIndex 131), ByShape.mark33, ByShape.mark131, ByShape.template155, [
       (EN.Certificate.SharedKeys.v23599,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v32491,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove464)]⟩,
     ⟨(blockIndex 33), (blockIndex 132), ByShape.mark33, ByShape.mark132, ByShape.template155, [
       (EN.Certificate.SharedKeys.v23600,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove162),
       (EN.Certificate.SharedKeys.v32492,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove464)]⟩,
     ⟨(blockIndex 33), (blockIndex 133), ByShape.mark33, ByShape.mark133, ByShape.template156, [
       (EN.Certificate.SharedKeys.v23804,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove171),
       (EN.Certificate.SharedKeys.v32901,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove469)]⟩,
     ⟨(blockIndex 33), (blockIndex 134), ByShape.mark33, ByShape.mark134, ByShape.template156, [
       (EN.Certificate.SharedKeys.v23810,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove171),
       (EN.Certificate.SharedKeys.v32910,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove469)]⟩,
     ⟨(blockIndex 33), (blockIndex 135), ByShape.mark33, ByShape.mark135, ByShape.template156, [
       (EN.Certificate.SharedKeys.v23811,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove171),
       (EN.Certificate.SharedKeys.v32911,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove469)]⟩,
     ⟨(blockIndex 33), (blockIndex 136), ByShape.mark33, ByShape.mark136, ByShape.template156, [
       (EN.Certificate.SharedKeys.v23812,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove171),
       (EN.Certificate.SharedKeys.v32913,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove469)]⟩,
     ⟨(blockIndex 33), (blockIndex 137), ByShape.mark33, ByShape.mark137, ByShape.template156, [
       (EN.Certificate.SharedKeys.v23814,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove171),
       (EN.Certificate.SharedKeys.v32916,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove469)]⟩,
     ⟨(blockIndex 33), (blockIndex 138), ByShape.mark33, ByShape.mark138, ByShape.template156, [
       (EN.Certificate.SharedKeys.v23813,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove171),
       (EN.Certificate.SharedKeys.v32914,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove469)]⟩,
     ⟨(blockIndex 33), (blockIndex 139), ByShape.mark33, ByShape.mark139, ByShape.template156, [
       (EN.Certificate.SharedKeys.v23817,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove171),
       (EN.Certificate.SharedKeys.v32920,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove469)]⟩,
     ⟨(blockIndex 33), (blockIndex 140), ByShape.mark33, ByShape.mark140, ByShape.template156, [
       (EN.Certificate.SharedKeys.v23815,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove171),
       (EN.Certificate.SharedKeys.v32917,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove469)]⟩,
     ⟨(blockIndex 33), (blockIndex 141), ByShape.mark33, ByShape.mark141, ByShape.template156, [
       (EN.Certificate.SharedKeys.v23816,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove171),
       (EN.Certificate.SharedKeys.v32918,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove469)]⟩,
     ⟨(blockIndex 33), (blockIndex 142), ByShape.mark33, ByShape.mark142, ByShape.template157, [
       (EN.Certificate.SharedKeys.v23873,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove174),
       (EN.Certificate.SharedKeys.v33018,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove472)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives3264
end

section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives3296


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 33), (blockIndex 143), ByShape.mark33, ByShape.mark143, ByShape.template157, [
      (EN.Certificate.SharedKeys.v23886,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove174),
      (EN.Certificate.SharedKeys.v33037,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove472)]⟩,
     ⟨(blockIndex 33), (blockIndex 144), ByShape.mark33, ByShape.mark144, ByShape.template157, [
       (EN.Certificate.SharedKeys.v23887,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove174),
       (EN.Certificate.SharedKeys.v33038,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove472)]⟩,
     ⟨(blockIndex 33), (blockIndex 145), ByShape.mark33, ByShape.mark145, ByShape.template157, [
       (EN.Certificate.SharedKeys.v23888,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove174),
       (EN.Certificate.SharedKeys.v33040,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove472)]⟩,
     ⟨(blockIndex 33), (blockIndex 146), ByShape.mark33, ByShape.mark146, ByShape.template157, [
       (EN.Certificate.SharedKeys.v23880,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove174),
       (EN.Certificate.SharedKeys.v33028,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove472)]⟩,
     ⟨(blockIndex 33), (blockIndex 147), ByShape.mark33, ByShape.mark147, ByShape.template157, [
       (EN.Certificate.SharedKeys.v23890,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove174),
       (EN.Certificate.SharedKeys.v33043,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove472)]⟩,
     ⟨(blockIndex 33), (blockIndex 148), ByShape.mark33, ByShape.mark148, ByShape.template157, [
       (EN.Certificate.SharedKeys.v23889,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove174),
       (EN.Certificate.SharedKeys.v33041,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove472)]⟩,
     ⟨(blockIndex 33), (blockIndex 149), ByShape.mark33, ByShape.mark149, ByShape.template157, [
       (EN.Certificate.SharedKeys.v23893,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove174),
       (EN.Certificate.SharedKeys.v33047,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove472)]⟩,
     ⟨(blockIndex 33), (blockIndex 150), ByShape.mark33, ByShape.mark150, ByShape.template157, [
       (EN.Certificate.SharedKeys.v23891,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove174),
       (EN.Certificate.SharedKeys.v33044,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove472)]⟩,
     ⟨(blockIndex 33), (blockIndex 151), ByShape.mark33, ByShape.mark151, ByShape.template157, [
       (EN.Certificate.SharedKeys.v23892,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove174),
       (EN.Certificate.SharedKeys.v33045,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove472)]⟩,
     ⟨(blockIndex 33), (blockIndex 165), ByShape.mark33, ByShape.mark165, ByShape.template158, [
       (EN.Certificate.SharedKeys.v24601,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove211),
       (EN.Certificate.SharedKeys.v34702,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove528)]⟩,
     ⟨(blockIndex 33), (blockIndex 166), ByShape.mark33, ByShape.mark166, ByShape.template158, [
       (EN.Certificate.SharedKeys.v24608,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove211),
       (EN.Certificate.SharedKeys.v34707,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove530)]⟩,
     ⟨(blockIndex 33), (blockIndex 167), ByShape.mark33, ByShape.mark167, ByShape.template158, [
       (EN.Certificate.SharedKeys.v24609,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove211),
       (EN.Certificate.SharedKeys.v34708,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove530)]⟩,
     ⟨(blockIndex 33), (blockIndex 169), ByShape.mark33, ByShape.mark169, ByShape.template158, [
       (EN.Certificate.SharedKeys.v24610,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove211),
       (EN.Certificate.SharedKeys.v34702,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove529)]⟩,
     ⟨(blockIndex 33), (blockIndex 170), ByShape.mark33, ByShape.mark170, ByShape.template158, [
       (EN.Certificate.SharedKeys.v24611,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove211),
       (EN.Certificate.SharedKeys.v34709,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove530)]⟩,
     ⟨(blockIndex 33), (blockIndex 171), ByShape.mark33, ByShape.mark171, ByShape.template158, [
       (EN.Certificate.SharedKeys.v24613,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove211),
       (EN.Certificate.SharedKeys.v34710,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove530)]⟩,
     ⟨(blockIndex 33), (blockIndex 172), ByShape.mark33, ByShape.mark172, ByShape.template158, [
       (EN.Certificate.SharedKeys.v24612,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove212),
       (EN.Certificate.SharedKeys.v34709,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove532)]⟩,
     ⟨(blockIndex 33), (blockIndex 173), ByShape.mark33, ByShape.mark173, ByShape.template159, [
       (EN.Certificate.SharedKeys.v25193,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove218),
       (EN.Certificate.SharedKeys.v34800,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove537)]⟩,
     ⟨(blockIndex 33), (blockIndex 174), ByShape.mark33, ByShape.mark174, ByShape.template159, [
       (EN.Certificate.SharedKeys.v25201,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove218),
       (EN.Certificate.SharedKeys.v34806,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove537)]⟩,
     ⟨(blockIndex 33), (blockIndex 175), ByShape.mark33, ByShape.mark175, ByShape.template159, [
       (EN.Certificate.SharedKeys.v25203,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove218),
       (EN.Certificate.SharedKeys.v34807,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove537)]⟩,
     ⟨(blockIndex 33), (blockIndex 176), ByShape.mark33, ByShape.mark176, ByShape.template159, [
       (EN.Certificate.SharedKeys.v25202,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove218),
       (EN.Certificate.SharedKeys.v34808,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove537)]⟩,
     ⟨(blockIndex 33), (blockIndex 177), ByShape.mark33, ByShape.mark177, ByShape.template159, [
       (EN.Certificate.SharedKeys.v25205,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove218),
       (EN.Certificate.SharedKeys.v34810,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove537)]⟩,
     ⟨(blockIndex 33), (blockIndex 178), ByShape.mark33, ByShape.mark178, ByShape.template159, [
       (EN.Certificate.SharedKeys.v25206,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove218),
       (EN.Certificate.SharedKeys.v34809,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove537)]⟩,
     ⟨(blockIndex 33), (blockIndex 179), ByShape.mark33, ByShape.mark179, ByShape.template159, [
       (EN.Certificate.SharedKeys.v25208,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove218),
       (EN.Certificate.SharedKeys.v34812,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove537)]⟩,
     ⟨(blockIndex 33), (blockIndex 180), ByShape.mark33, ByShape.mark180, ByShape.template159, [
       (EN.Certificate.SharedKeys.v25209,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove218),
       (EN.Certificate.SharedKeys.v34811,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove537)]⟩,
     ⟨(blockIndex 33), (blockIndex 181), ByShape.mark33, ByShape.mark181, ByShape.template160, [
       (EN.Certificate.SharedKeys.v25271,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove221),
       (EN.Certificate.SharedKeys.v34836,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove541)]⟩,
     ⟨(blockIndex 33), (blockIndex 182), ByShape.mark33, ByShape.mark182, ByShape.template160, [
       (EN.Certificate.SharedKeys.v25278,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove221),
       (EN.Certificate.SharedKeys.v34842,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove541)]⟩,
     ⟨(blockIndex 33), (blockIndex 183), ByShape.mark33, ByShape.mark183, ByShape.template160, [
       (EN.Certificate.SharedKeys.v25280,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove221),
       (EN.Certificate.SharedKeys.v34843,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove541)]⟩,
     ⟨(blockIndex 33), (blockIndex 184), ByShape.mark33, ByShape.mark184, ByShape.template160, [
       (EN.Certificate.SharedKeys.v25279,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove221),
       (EN.Certificate.SharedKeys.v34844,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove541)]⟩,
     ⟨(blockIndex 33), (blockIndex 185), ByShape.mark33, ByShape.mark185, ByShape.template160, [
       (EN.Certificate.SharedKeys.v25279,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove222),
       (EN.Certificate.SharedKeys.v34836,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove543)]⟩,
     ⟨(blockIndex 33), (blockIndex 186), ByShape.mark33, ByShape.mark186, ByShape.template160, [
       (EN.Certificate.SharedKeys.v25282,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove221),
       (EN.Certificate.SharedKeys.v34846,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove541)]⟩,
     ⟨(blockIndex 33), (blockIndex 187), ByShape.mark33, ByShape.mark187, ByShape.template160, [
       (EN.Certificate.SharedKeys.v25282,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove222),
       (EN.Certificate.SharedKeys.v34845,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove541)]⟩,
     ⟨(blockIndex 33), (blockIndex 188), ByShape.mark33, ByShape.mark188, ByShape.template160, [
       (EN.Certificate.SharedKeys.v25284,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove221),
       (EN.Certificate.SharedKeys.v34847,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove541)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives3296
end
end

section
section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives3328


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 33), (blockIndex 189), ByShape.mark33, ByShape.mark189, ByShape.template160, [
      (EN.Certificate.SharedKeys.v25285,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove221),
      (EN.Certificate.SharedKeys.v34846,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove543)]⟩,
     ⟨(blockIndex 33), (blockIndex 190), ByShape.mark33, ByShape.mark190, ByShape.template161, [
       (EN.Certificate.SharedKeys.v27556,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove234),
       (EN.Certificate.SharedKeys.v35046,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove556)]⟩,
     ⟨(blockIndex 33), (blockIndex 191), ByShape.mark33, ByShape.mark191, ByShape.template161, [
       (EN.Certificate.SharedKeys.v27555,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove234),
       (EN.Certificate.SharedKeys.v35053,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove556)]⟩,
     ⟨(blockIndex 33), (blockIndex 192), ByShape.mark33, ByShape.mark192, ByShape.template161, [
       (EN.Certificate.SharedKeys.v27559,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove234),
       (EN.Certificate.SharedKeys.v35054,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove556)]⟩,
     ⟨(blockIndex 33), (blockIndex 193), ByShape.mark33, ByShape.mark193, ByShape.template161, [
       (EN.Certificate.SharedKeys.v27557,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove234),
       (EN.Certificate.SharedKeys.v35055,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove556)]⟩,
     ⟨(blockIndex 33), (blockIndex 194), ByShape.mark33, ByShape.mark194, ByShape.template161, [
       (EN.Certificate.SharedKeys.v27562,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove234),
       (EN.Certificate.SharedKeys.v35058,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove556)]⟩,
     ⟨(blockIndex 33), (blockIndex 195), ByShape.mark33, ByShape.mark195, ByShape.template161, [
       (EN.Certificate.SharedKeys.v27561,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove234),
       (EN.Certificate.SharedKeys.v35059,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove556)]⟩,
     ⟨(blockIndex 33), (blockIndex 196), ByShape.mark33, ByShape.mark196, ByShape.template161, [
       (EN.Certificate.SharedKeys.v27560,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove234),
       (EN.Certificate.SharedKeys.v35056,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove556)]⟩,
     ⟨(blockIndex 33), (blockIndex 197), ByShape.mark33, ByShape.mark197, ByShape.template161, [
       (EN.Certificate.SharedKeys.v27564,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove234),
       (EN.Certificate.SharedKeys.v35057,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove556)]⟩,
     ⟨(blockIndex 33), (blockIndex 198), ByShape.mark33, ByShape.mark198, ByShape.template162, [
       (EN.Certificate.SharedKeys.v27691,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove236),
       (EN.Certificate.SharedKeys.v35097,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove559)]⟩,
     ⟨(blockIndex 33), (blockIndex 199), ByShape.mark33, ByShape.mark199, ByShape.template162, [
       (EN.Certificate.SharedKeys.v27690,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove237),
       (EN.Certificate.SharedKeys.v35104,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove559)]⟩,
     ⟨(blockIndex 33), (blockIndex 200), ByShape.mark33, ByShape.mark200, ByShape.template162, [
       (EN.Certificate.SharedKeys.v27695,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove237),
       (EN.Certificate.SharedKeys.v35105,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove559)]⟩,
     ⟨(blockIndex 33), (blockIndex 201), ByShape.mark33, ByShape.mark201, ByShape.template162, [
       (EN.Certificate.SharedKeys.v27692,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove237),
       (EN.Certificate.SharedKeys.v35106,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove559)]⟩,
     ⟨(blockIndex 33), (blockIndex 202), ByShape.mark33, ByShape.mark202, ByShape.template162, [
       (EN.Certificate.SharedKeys.v27693,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove237),
       (EN.Certificate.SharedKeys.v35089,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove559)]⟩,
     ⟨(blockIndex 33), (blockIndex 203), ByShape.mark33, ByShape.mark203, ByShape.template162, [
       (EN.Certificate.SharedKeys.v27698,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove237),
       (EN.Certificate.SharedKeys.v35109,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove559)]⟩,
     ⟨(blockIndex 33), (blockIndex 204), ByShape.mark33, ByShape.mark204, ByShape.template162, [
       (EN.Certificate.SharedKeys.v27697,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove237),
       (EN.Certificate.SharedKeys.v35110,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove559)]⟩,
     ⟨(blockIndex 33), (blockIndex 205), ByShape.mark33, ByShape.mark205, ByShape.template162, [
       (EN.Certificate.SharedKeys.v27696,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove237),
       (EN.Certificate.SharedKeys.v35107,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove559)]⟩,
     ⟨(blockIndex 33), (blockIndex 206), ByShape.mark33, ByShape.mark206, ByShape.template162, [
       (EN.Certificate.SharedKeys.v27700,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove237),
       (EN.Certificate.SharedKeys.v35108,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove559)]⟩,
     ⟨(blockIndex 33), (blockIndex 207), ByShape.mark33, ByShape.mark207, ByShape.template163, [
       (EN.Certificate.SharedKeys.v28589,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove241),
       (EN.Certificate.SharedKeys.v35344,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove564)]⟩,
     ⟨(blockIndex 33), (blockIndex 208), ByShape.mark33, ByShape.mark208, ByShape.template163, [
       (EN.Certificate.SharedKeys.v28599,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove241),
       (EN.Certificate.SharedKeys.v35352,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove564)]⟩,
     ⟨(blockIndex 33), (blockIndex 209), ByShape.mark33, ByShape.mark209, ByShape.template163, [
       (EN.Certificate.SharedKeys.v28601,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove241),
       (EN.Certificate.SharedKeys.v35353,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove564)]⟩,
     ⟨(blockIndex 33), (blockIndex 210), ByShape.mark33, ByShape.mark210, ByShape.template163, [
       (EN.Certificate.SharedKeys.v28600,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove241),
       (EN.Certificate.SharedKeys.v35354,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove564)]⟩,
     ⟨(blockIndex 33), (blockIndex 211), ByShape.mark33, ByShape.mark211, ByShape.template163, [
       (EN.Certificate.SharedKeys.v28604,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove241),
       (EN.Certificate.SharedKeys.v35358,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove564)]⟩,
     ⟨(blockIndex 33), (blockIndex 212), ByShape.mark33, ByShape.mark212, ByShape.template163, [
       (EN.Certificate.SharedKeys.v28603,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove241),
       (EN.Certificate.SharedKeys.v35355,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove564)]⟩,
     ⟨(blockIndex 33), (blockIndex 213), ByShape.mark33, ByShape.mark213, ByShape.template163, [
       (EN.Certificate.SharedKeys.v28607,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove241),
       (EN.Certificate.SharedKeys.v35359,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove564)]⟩,
     ⟨(blockIndex 33), (blockIndex 214), ByShape.mark33, ByShape.mark214, ByShape.template163, [
       (EN.Certificate.SharedKeys.v28606,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove241),
       (EN.Certificate.SharedKeys.v35356,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove564)]⟩,
     ⟨(blockIndex 33), (blockIndex 215), ByShape.mark33, ByShape.mark215, ByShape.template163, [
       (EN.Certificate.SharedKeys.v28608,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove241),
       (EN.Certificate.SharedKeys.v35357,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove564)]⟩,
     ⟨(blockIndex 33), (blockIndex 216), ByShape.mark33, ByShape.mark216, ByShape.template164, [
       (EN.Certificate.SharedKeys.v28842,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove243),
       (EN.Certificate.SharedKeys.v35405,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove567)]⟩,
     ⟨(blockIndex 33), (blockIndex 217), ByShape.mark33, ByShape.mark217, ByShape.template164, [
       (EN.Certificate.SharedKeys.v28853,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove243),
       (EN.Certificate.SharedKeys.v35413,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove567)]⟩,
     ⟨(blockIndex 33), (blockIndex 218), ByShape.mark33, ByShape.mark218, ByShape.template164, [
       (EN.Certificate.SharedKeys.v28856,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove243),
       (EN.Certificate.SharedKeys.v35414,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove567)]⟩,
     ⟨(blockIndex 33), (blockIndex 219), ByShape.mark33, ByShape.mark219, ByShape.template164, [
       (EN.Certificate.SharedKeys.v28855,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove243),
       (EN.Certificate.SharedKeys.v35415,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove567)]⟩,
     ⟨(blockIndex 33), (blockIndex 220), ByShape.mark33, ByShape.mark220, ByShape.template164, [
       (EN.Certificate.SharedKeys.v28854,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove243),
       (EN.Certificate.SharedKeys.v35396,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove567)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives3328
end

section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives3360


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 33), (blockIndex 221), ByShape.mark33, ByShape.mark221, ByShape.template164, [
      (EN.Certificate.SharedKeys.v28859,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove243),
      (EN.Certificate.SharedKeys.v35419,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove567)]⟩,
     ⟨(blockIndex 33), (blockIndex 222), ByShape.mark33, ByShape.mark222, ByShape.template164, [
       (EN.Certificate.SharedKeys.v28858,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove243),
       (EN.Certificate.SharedKeys.v35416,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove567)]⟩,
     ⟨(blockIndex 33), (blockIndex 223), ByShape.mark33, ByShape.mark223, ByShape.template164, [
       (EN.Certificate.SharedKeys.v28862,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove243),
       (EN.Certificate.SharedKeys.v35420,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove567)]⟩,
     ⟨(blockIndex 33), (blockIndex 224), ByShape.mark33, ByShape.mark224, ByShape.template164, [
       (EN.Certificate.SharedKeys.v28861,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove243),
       (EN.Certificate.SharedKeys.v35417,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove567)]⟩,
     ⟨(blockIndex 33), (blockIndex 225), ByShape.mark33, ByShape.mark225, ByShape.template164, [
       (EN.Certificate.SharedKeys.v28863,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove243),
       (EN.Certificate.SharedKeys.v35418,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove567)]⟩,
     ⟨(blockIndex 33), (blockIndex 226), ByShape.mark33, ByShape.mark226, ByShape.template172, [
       (EN.Certificate.SharedKeys.v27568,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove284),
       (EN.Certificate.SharedKeys.v35047,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove601)]⟩,
     ⟨(blockIndex 33), (blockIndex 227), ByShape.mark33, ByShape.mark227, ByShape.template172, [
       (EN.Certificate.SharedKeys.v27589,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove284),
       (EN.Certificate.SharedKeys.v35060,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove601)]⟩,
     ⟨(blockIndex 33), (blockIndex 228), ByShape.mark33, ByShape.mark228, ByShape.template172, [
       (EN.Certificate.SharedKeys.v27559,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove284),
       (EN.Certificate.SharedKeys.v35054,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove601)]⟩,
     ⟨(blockIndex 33), (blockIndex 229), ByShape.mark33, ByShape.mark229, ByShape.template172, [
       (EN.Certificate.SharedKeys.v27576,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove284),
       (EN.Certificate.SharedKeys.v35061,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove601)]⟩,
     ⟨(blockIndex 33), (blockIndex 230), ByShape.mark33, ByShape.mark230, ByShape.template172, [
       (EN.Certificate.SharedKeys.v27592,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove284),
       (EN.Certificate.SharedKeys.v35064,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove601)]⟩,
     ⟨(blockIndex 33), (blockIndex 231), ByShape.mark33, ByShape.mark231, ByShape.template172, [
       (EN.Certificate.SharedKeys.v27591,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove284),
       (EN.Certificate.SharedKeys.v35065,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove601)]⟩,
     ⟨(blockIndex 33), (blockIndex 232), ByShape.mark33, ByShape.mark232, ByShape.template172, [
       (EN.Certificate.SharedKeys.v27590,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove284),
       (EN.Certificate.SharedKeys.v35062,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove601)]⟩,
     ⟨(blockIndex 33), (blockIndex 233), ByShape.mark33, ByShape.mark233, ByShape.template172, [
       (EN.Certificate.SharedKeys.v27594,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove284),
       (EN.Certificate.SharedKeys.v35063,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove601)]⟩,
     ⟨(blockIndex 33), (blockIndex 234), ByShape.mark33, ByShape.mark234, ByShape.template173, [
       (EN.Certificate.SharedKeys.v27694,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove286),
       (EN.Certificate.SharedKeys.v35098,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove603)]⟩,
     ⟨(blockIndex 33), (blockIndex 235), ByShape.mark33, ByShape.mark235, ByShape.template173, [
       (EN.Certificate.SharedKeys.v27710,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove286),
       (EN.Certificate.SharedKeys.v35111,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove603)]⟩,
     ⟨(blockIndex 33), (blockIndex 236), ByShape.mark33, ByShape.mark236, ByShape.template173, [
       (EN.Certificate.SharedKeys.v27695,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove287),
       (EN.Certificate.SharedKeys.v35105,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove603)]⟩,
     ⟨(blockIndex 33), (blockIndex 237), ByShape.mark33, ByShape.mark237, ByShape.template173, [
       (EN.Certificate.SharedKeys.v27704,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove287),
       (EN.Certificate.SharedKeys.v35112,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove603)]⟩,
     ⟨(blockIndex 33), (blockIndex 238), ByShape.mark33, ByShape.mark238, ByShape.template173, [
       (EN.Certificate.SharedKeys.v27703,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove286),
       (EN.Certificate.SharedKeys.v35090,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove603)]⟩,
     ⟨(blockIndex 33), (blockIndex 239), ByShape.mark33, ByShape.mark239, ByShape.template173, [
       (EN.Certificate.SharedKeys.v27712,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove286),
       (EN.Certificate.SharedKeys.v35115,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove603)]⟩,
     ⟨(blockIndex 33), (blockIndex 240), ByShape.mark33, ByShape.mark240, ByShape.template173, [
       (EN.Certificate.SharedKeys.v27715,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove286),
       (EN.Certificate.SharedKeys.v35116,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove603)]⟩,
     ⟨(blockIndex 33), (blockIndex 241), ByShape.mark33, ByShape.mark241, ByShape.template173, [
       (EN.Certificate.SharedKeys.v27714,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove286),
       (EN.Certificate.SharedKeys.v35113,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove603)]⟩,
     ⟨(blockIndex 33), (blockIndex 242), ByShape.mark33, ByShape.mark242, ByShape.template173, [
       (EN.Certificate.SharedKeys.v27716,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove286),
       (EN.Certificate.SharedKeys.v35114,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove603)]⟩,
     ⟨(blockIndex 33), (blockIndex 243), ByShape.mark33, ByShape.mark243, ByShape.template174, [
       (EN.Certificate.SharedKeys.v28591,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove289),
       (EN.Certificate.SharedKeys.v35345,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove605)]⟩,
     ⟨(blockIndex 33), (blockIndex 244), ByShape.mark33, ByShape.mark244, ByShape.template174, [
       (EN.Certificate.SharedKeys.v28618,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove289),
       (EN.Certificate.SharedKeys.v35360,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove605)]⟩,
     ⟨(blockIndex 33), (blockIndex 245), ByShape.mark33, ByShape.mark245, ByShape.template174, [
       (EN.Certificate.SharedKeys.v28601,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove289),
       (EN.Certificate.SharedKeys.v35353,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove605)]⟩,
     ⟨(blockIndex 33), (blockIndex 246), ByShape.mark33, ByShape.mark246, ByShape.template174, [
       (EN.Certificate.SharedKeys.v28610,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove289),
       (EN.Certificate.SharedKeys.v35361,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove605)]⟩,
     ⟨(blockIndex 33), (blockIndex 247), ByShape.mark33, ByShape.mark247, ByShape.template174, [
       (EN.Certificate.SharedKeys.v28621,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove289),
       (EN.Certificate.SharedKeys.v35365,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove605)]⟩,
     ⟨(blockIndex 33), (blockIndex 248), ByShape.mark33, ByShape.mark248, ByShape.template174, [
       (EN.Certificate.SharedKeys.v28620,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove289),
       (EN.Certificate.SharedKeys.v35362,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove605)]⟩,
     ⟨(blockIndex 33), (blockIndex 249), ByShape.mark33, ByShape.mark249, ByShape.template174, [
       (EN.Certificate.SharedKeys.v28624,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove289),
       (EN.Certificate.SharedKeys.v35366,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove605)]⟩,
     ⟨(blockIndex 33), (blockIndex 250), ByShape.mark33, ByShape.mark250, ByShape.template174, [
       (EN.Certificate.SharedKeys.v28623,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove289),
       (EN.Certificate.SharedKeys.v35363,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove605)]⟩,
     ⟨(blockIndex 33), (blockIndex 251), ByShape.mark33, ByShape.mark251, ByShape.template174, [
       (EN.Certificate.SharedKeys.v28625,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove289),
       (EN.Certificate.SharedKeys.v35364,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove605)]⟩,
     ⟨(blockIndex 33), (blockIndex 252), ByShape.mark33, ByShape.mark252, ByShape.template175, [
       (EN.Certificate.SharedKeys.v28845,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove291),
       (EN.Certificate.SharedKeys.v35406,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove607)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives3360
end

section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives3392


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 33), (blockIndex 253), ByShape.mark33, ByShape.mark253, ByShape.template175, [
      (EN.Certificate.SharedKeys.v28883,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove291),
      (EN.Certificate.SharedKeys.v35421,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove607)]⟩,
     ⟨(blockIndex 33), (blockIndex 254), ByShape.mark33, ByShape.mark254, ByShape.template175, [
       (EN.Certificate.SharedKeys.v28856,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove291),
       (EN.Certificate.SharedKeys.v35414,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove607)]⟩,
     ⟨(blockIndex 33), (blockIndex 255), ByShape.mark33, ByShape.mark255, ByShape.template175, [
       (EN.Certificate.SharedKeys.v28875,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove291),
       (EN.Certificate.SharedKeys.v35422,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove607)]⟩,
     ⟨(blockIndex 33), (blockIndex 256), ByShape.mark33, ByShape.mark256, ByShape.template175, [
       (EN.Certificate.SharedKeys.v28866,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove291),
       (EN.Certificate.SharedKeys.v35397,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove607)]⟩,
     ⟨(blockIndex 33), (blockIndex 257), ByShape.mark33, ByShape.mark257, ByShape.template175, [
       (EN.Certificate.SharedKeys.v28886,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove291),
       (EN.Certificate.SharedKeys.v35426,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove607)]⟩,
     ⟨(blockIndex 33), (blockIndex 258), ByShape.mark33, ByShape.mark258, ByShape.template175, [
       (EN.Certificate.SharedKeys.v28885,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove291),
       (EN.Certificate.SharedKeys.v35423,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove607)]⟩,
     ⟨(blockIndex 33), (blockIndex 259), ByShape.mark33, ByShape.mark259, ByShape.template175, [
       (EN.Certificate.SharedKeys.v28889,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove291),
       (EN.Certificate.SharedKeys.v35427,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove607)]⟩,
     ⟨(blockIndex 33), (blockIndex 260), ByShape.mark33, ByShape.mark260, ByShape.template175, [
       (EN.Certificate.SharedKeys.v28888,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove291),
       (EN.Certificate.SharedKeys.v35424,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove607)]⟩,
     ⟨(blockIndex 33), (blockIndex 261), ByShape.mark33, ByShape.mark261, ByShape.template175, [
       (EN.Certificate.SharedKeys.v28890,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove291),
       (EN.Certificate.SharedKeys.v35425,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove607)]⟩,
     ⟨(blockIndex 33), (blockIndex 262), ByShape.mark33, ByShape.mark262, ByShape.template165, [
       (EN.Certificate.SharedKeys.v32371,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove314),
       (EN.Certificate.SharedKeys.v35499,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove625)]⟩,
     ⟨(blockIndex 33), (blockIndex 263), ByShape.mark33, ByShape.mark263, ByShape.template165, [
       (EN.Certificate.SharedKeys.v32379,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove314),
       (EN.Certificate.SharedKeys.v35505,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove625)]⟩,
     ⟨(blockIndex 33), (blockIndex 264), ByShape.mark33, ByShape.mark264, ByShape.template165, [
       (EN.Certificate.SharedKeys.v32380,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove314),
       (EN.Certificate.SharedKeys.v35506,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove625)]⟩,
     ⟨(blockIndex 33), (blockIndex 265), ByShape.mark33, ByShape.mark265, ByShape.template165, [
       (EN.Certificate.SharedKeys.v32381,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove314),
       (EN.Certificate.SharedKeys.v35507,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove625)]⟩,
     ⟨(blockIndex 33), (blockIndex 266), ByShape.mark33, ByShape.mark266, ByShape.template165, [
       (EN.Certificate.SharedKeys.v32383,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove314),
       (EN.Certificate.SharedKeys.v35511,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove625)]⟩,
     ⟨(blockIndex 33), (blockIndex 267), ByShape.mark33, ByShape.mark267, ByShape.template165, [
       (EN.Certificate.SharedKeys.v32388,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove314),
       (EN.Certificate.SharedKeys.v35512,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove625)]⟩,
     ⟨(blockIndex 33), (blockIndex 268), ByShape.mark33, ByShape.mark268, ByShape.template165, [
       (EN.Certificate.SharedKeys.v32385,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove314),
       (EN.Certificate.SharedKeys.v35508,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove625)]⟩,
     ⟨(blockIndex 33), (blockIndex 269), ByShape.mark33, ByShape.mark269, ByShape.template165, [
       (EN.Certificate.SharedKeys.v32386,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove314),
       (EN.Certificate.SharedKeys.v35509,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove625)]⟩,
     ⟨(blockIndex 33), (blockIndex 270), ByShape.mark33, ByShape.mark270, ByShape.template165, [
       (EN.Certificate.SharedKeys.v32387,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove314),
       (EN.Certificate.SharedKeys.v35510,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove625)]⟩,
     ⟨(blockIndex 33), (blockIndex 271), ByShape.mark33, ByShape.mark271, ByShape.template166, [
       (EN.Certificate.SharedKeys.v32468,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v35544,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove629)]⟩,
     ⟨(blockIndex 33), (blockIndex 272), ByShape.mark33, ByShape.mark272, ByShape.template166, [
       (EN.Certificate.SharedKeys.v32485,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v35550,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove629)]⟩,
     ⟨(blockIndex 33), (blockIndex 273), ByShape.mark33, ByShape.mark273, ByShape.template166, [
       (EN.Certificate.SharedKeys.v32486,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v35551,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove629)]⟩,
     ⟨(blockIndex 33), (blockIndex 274), ByShape.mark33, ByShape.mark274, ByShape.template166, [
       (EN.Certificate.SharedKeys.v32487,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v35552,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove629)]⟩,
     ⟨(blockIndex 33), (blockIndex 275), ByShape.mark33, ByShape.mark275, ByShape.template166, [
       (EN.Certificate.SharedKeys.v32477,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v35537,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove629)]⟩,
     ⟨(blockIndex 33), (blockIndex 276), ByShape.mark33, ByShape.mark276, ByShape.template166, [
       (EN.Certificate.SharedKeys.v32489,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v35556,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove629)]⟩,
     ⟨(blockIndex 33), (blockIndex 277), ByShape.mark33, ByShape.mark277, ByShape.template166, [
       (EN.Certificate.SharedKeys.v32494,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v35557,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove629)]⟩,
     ⟨(blockIndex 33), (blockIndex 278), ByShape.mark33, ByShape.mark278, ByShape.template166, [
       (EN.Certificate.SharedKeys.v32491,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v35553,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove629)]⟩,
     ⟨(blockIndex 33), (blockIndex 279), ByShape.mark33, ByShape.mark279, ByShape.template166, [
       (EN.Certificate.SharedKeys.v32492,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v35554,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove629)]⟩,
     ⟨(blockIndex 33), (blockIndex 280), ByShape.mark33, ByShape.mark280, ByShape.template166, [
       (EN.Certificate.SharedKeys.v32493,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v35555,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove629)]⟩,
     ⟨(blockIndex 33), (blockIndex 281), ByShape.mark33, ByShape.mark281, ByShape.template167, [
       (EN.Certificate.SharedKeys.v32901,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v35581,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove641)]⟩,
     ⟨(blockIndex 33), (blockIndex 282), ByShape.mark33, ByShape.mark282, ByShape.template167, [
       (EN.Certificate.SharedKeys.v32910,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v35588,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove641)]⟩,
     ⟨(blockIndex 33), (blockIndex 283), ByShape.mark33, ByShape.mark283, ByShape.template167, [
       (EN.Certificate.SharedKeys.v32911,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v35589,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove641)]⟩,
     ⟨(blockIndex 33), (blockIndex 284), ByShape.mark33, ByShape.mark284, ByShape.template167, [
       (EN.Certificate.SharedKeys.v32912,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v35590,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove641)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives3392
end

section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives3424


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 33), (blockIndex 285), ByShape.mark33, ByShape.mark285, ByShape.template167, [
      (EN.Certificate.SharedKeys.v32915,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove323),
      (EN.Certificate.SharedKeys.v35594,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove641)]⟩,
     ⟨(blockIndex 33), (blockIndex 286), ByShape.mark33, ByShape.mark286, ByShape.template167, [
       (EN.Certificate.SharedKeys.v32914,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v35584,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove643)]⟩,
     ⟨(blockIndex 33), (blockIndex 287), ByShape.mark33, ByShape.mark287, ByShape.template167, [
       (EN.Certificate.SharedKeys.v32920,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v35595,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove641)]⟩,
     ⟨(blockIndex 33), (blockIndex 288), ByShape.mark33, ByShape.mark288, ByShape.template167, [
       (EN.Certificate.SharedKeys.v32917,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v35591,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove641)]⟩,
     ⟨(blockIndex 33), (blockIndex 289), ByShape.mark33, ByShape.mark289, ByShape.template167, [
       (EN.Certificate.SharedKeys.v32918,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v35592,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove641)]⟩,
     ⟨(blockIndex 33), (blockIndex 290), ByShape.mark33, ByShape.mark290, ByShape.template167, [
       (EN.Certificate.SharedKeys.v32919,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v35593,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove641)]⟩,
     ⟨(blockIndex 33), (blockIndex 291), ByShape.mark33, ByShape.mark291, ByShape.template168, [
       (EN.Certificate.SharedKeys.v33018,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove326),
       (EN.Certificate.SharedKeys.v35614,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove647)]⟩,
     ⟨(blockIndex 33), (blockIndex 292), ByShape.mark33, ByShape.mark292, ByShape.template168, [
       (EN.Certificate.SharedKeys.v33037,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove326),
       (EN.Certificate.SharedKeys.v35621,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove647)]⟩,
     ⟨(blockIndex 33), (blockIndex 293), ByShape.mark33, ByShape.mark293, ByShape.template168, [
       (EN.Certificate.SharedKeys.v33038,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove326),
       (EN.Certificate.SharedKeys.v35622,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove647)]⟩,
     ⟨(blockIndex 33), (blockIndex 294), ByShape.mark33, ByShape.mark294, ByShape.template168, [
       (EN.Certificate.SharedKeys.v33039,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove326),
       (EN.Certificate.SharedKeys.v35623,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove647)]⟩,
     ⟨(blockIndex 33), (blockIndex 295), ByShape.mark33, ByShape.mark295, ByShape.template168, [
       (EN.Certificate.SharedKeys.v33028,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove326),
       (EN.Certificate.SharedKeys.v35609,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove647)]⟩,
     ⟨(blockIndex 33), (blockIndex 296), ByShape.mark33, ByShape.mark296, ByShape.template168, [
       (EN.Certificate.SharedKeys.v33042,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove326),
       (EN.Certificate.SharedKeys.v35627,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove647)]⟩,
     ⟨(blockIndex 33), (blockIndex 297), ByShape.mark33, ByShape.mark297, ByShape.template168, [
       (EN.Certificate.SharedKeys.v33041,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove326),
       (EN.Certificate.SharedKeys.v35617,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove649)]⟩,
     ⟨(blockIndex 33), (blockIndex 298), ByShape.mark33, ByShape.mark298, ByShape.template168, [
       (EN.Certificate.SharedKeys.v33047,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove326),
       (EN.Certificate.SharedKeys.v35628,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove647)]⟩,
     ⟨(blockIndex 33), (blockIndex 299), ByShape.mark33, ByShape.mark299, ByShape.template168, [
       (EN.Certificate.SharedKeys.v33044,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove326),
       (EN.Certificate.SharedKeys.v35624,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove647)]⟩,
     ⟨(blockIndex 33), (blockIndex 300), ByShape.mark33, ByShape.mark300, ByShape.template168, [
       (EN.Certificate.SharedKeys.v33045,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove326),
       (EN.Certificate.SharedKeys.v35625,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove647)]⟩,
     ⟨(blockIndex 33), (blockIndex 301), ByShape.mark33, ByShape.mark301, ByShape.template168, [
       (EN.Certificate.SharedKeys.v33046,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0002.maskMove326),
       (EN.Certificate.SharedKeys.v35626,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0005.maskMove647)]⟩,
     ⟨(blockIndex 35), (blockIndex 35), ByShape.mark35, ByShape.mark35, ByShape.template150, [
       (EN.Certificate.SharedKeys.v17507,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove100),
       (EN.Certificate.SharedKeys.v25294,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove417)]⟩,
     ⟨(blockIndex 35), (blockIndex 36), ByShape.mark35, ByShape.mark36, ByShape.template150, [
       (EN.Certificate.SharedKeys.v17508,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove101),
       (EN.Certificate.SharedKeys.v25288,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove418)]⟩,
     ⟨(blockIndex 35), (blockIndex 37), ByShape.mark35, ByShape.mark37, ByShape.template150, [
       (EN.Certificate.SharedKeys.v17509,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove100),
       (EN.Certificate.SharedKeys.v25296,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove417)]⟩,
     ⟨(blockIndex 35), (blockIndex 38), ByShape.mark35, ByShape.mark38, ByShape.template150, [
       (EN.Certificate.SharedKeys.v17510,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove101),
       (EN.Certificate.SharedKeys.v25295,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove418)]⟩,
     ⟨(blockIndex 35), (blockIndex 39), ByShape.mark35, ByShape.mark39, ByShape.template150, [
       (EN.Certificate.SharedKeys.v17511,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove100),
       (EN.Certificate.SharedKeys.v25297,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove417)]⟩,
     ⟨(blockIndex 35), (blockIndex 55), ByShape.mark35, ByShape.mark55, ByShape.template151, [
       (EN.Certificate.SharedKeys.v19933,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove113),
       (EN.Certificate.SharedKeys.v27711,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove425)]⟩,
     ⟨(blockIndex 35), (blockIndex 57), ByShape.mark35, ByShape.mark57, ByShape.template151, [
       (EN.Certificate.SharedKeys.v19933,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove114),
       (EN.Certificate.SharedKeys.v27704,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove425)]⟩,
     ⟨(blockIndex 35), (blockIndex 58), ByShape.mark35, ByShape.mark58, ByShape.template151, [
       (EN.Certificate.SharedKeys.v19935,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove116),
       (EN.Certificate.SharedKeys.v27715,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove426)]⟩,
     ⟨(blockIndex 35), (blockIndex 59), ByShape.mark35, ByShape.mark59, ByShape.template151, [
       (EN.Certificate.SharedKeys.v19934,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove116),
       (EN.Certificate.SharedKeys.v27713,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove426)]⟩,
     ⟨(blockIndex 35), (blockIndex 60), ByShape.mark35, ByShape.mark60, ByShape.template151, [
       (EN.Certificate.SharedKeys.v19934,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove118),
       (EN.Certificate.SharedKeys.v27712,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove426)]⟩,
     ⟨(blockIndex 35), (blockIndex 61), ByShape.mark35, ByShape.mark61, ByShape.template152, [
       (EN.Certificate.SharedKeys.v20169,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove125),
       (EN.Certificate.SharedKeys.v28592,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove433)]⟩,
     ⟨(blockIndex 35), (blockIndex 62), ByShape.mark35, ByShape.mark62, ByShape.template152, [
       (EN.Certificate.SharedKeys.v20176,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove125),
       (EN.Certificate.SharedKeys.v28602,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove433)]⟩,
     ⟨(blockIndex 35), (blockIndex 63), ByShape.mark35, ByShape.mark63, ByShape.template152, [
       (EN.Certificate.SharedKeys.v20182,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove125),
       (EN.Certificate.SharedKeys.v28619,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove433)]⟩,
     ⟨(blockIndex 35), (blockIndex 64), ByShape.mark35, ByShape.mark64, ByShape.template152, [
       (EN.Certificate.SharedKeys.v20187,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove125),
       (EN.Certificate.SharedKeys.v28626,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove433)]⟩,
     ⟨(blockIndex 35), (blockIndex 65), ByShape.mark35, ByShape.mark65, ByShape.template152, [
       (EN.Certificate.SharedKeys.v20190,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove125),
       (EN.Certificate.SharedKeys.v28629,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove433)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives3424
end

section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives3456


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 35), (blockIndex 66), ByShape.mark35, ByShape.mark66, ByShape.template152, [
      (EN.Certificate.SharedKeys.v20189,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove125),
      (EN.Certificate.SharedKeys.v28627,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove433)]⟩,
     ⟨(blockIndex 35), (blockIndex 67), ByShape.mark35, ByShape.mark67, ByShape.template152, [
       (EN.Certificate.SharedKeys.v20193,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove125),
       (EN.Certificate.SharedKeys.v28631,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove433)]⟩,
     ⟨(blockIndex 35), (blockIndex 68), ByShape.mark35, ByShape.mark68, ByShape.template152, [
       (EN.Certificate.SharedKeys.v20192,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0000.maskMove125),
       (EN.Certificate.SharedKeys.v28630,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove433)]⟩,
     ⟨(blockIndex 35), (blockIndex 69), ByShape.mark35, ByShape.mark69, ByShape.template153, [
       (EN.Certificate.SharedKeys.v20318,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove128),
       (EN.Certificate.SharedKeys.v28846,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove435)]⟩,
     ⟨(blockIndex 35), (blockIndex 70), ByShape.mark35, ByShape.mark70, ByShape.template153, [
       (EN.Certificate.SharedKeys.v20326,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove128),
       (EN.Certificate.SharedKeys.v28857,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove435)]⟩,
     ⟨(blockIndex 35), (blockIndex 71), ByShape.mark35, ByShape.mark71, ByShape.template153, [
       (EN.Certificate.SharedKeys.v20339,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove128),
       (EN.Certificate.SharedKeys.v28884,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove435)]⟩,
     ⟨(blockIndex 35), (blockIndex 72), ByShape.mark35, ByShape.mark72, ByShape.template153, [
       (EN.Certificate.SharedKeys.v20344,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove128),
       (EN.Certificate.SharedKeys.v28891,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove435)]⟩,
     ⟨(blockIndex 35), (blockIndex 73), ByShape.mark35, ByShape.mark73, ByShape.template153, [
       (EN.Certificate.SharedKeys.v20333,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove128),
       (EN.Certificate.SharedKeys.v28867,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove435)]⟩,
     ⟨(blockIndex 35), (blockIndex 74), ByShape.mark35, ByShape.mark74, ByShape.template153, [
       (EN.Certificate.SharedKeys.v20347,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove128),
       (EN.Certificate.SharedKeys.v28894,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove435)]⟩,
     ⟨(blockIndex 35), (blockIndex 75), ByShape.mark35, ByShape.mark75, ByShape.template153, [
       (EN.Certificate.SharedKeys.v20346,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove128),
       (EN.Certificate.SharedKeys.v28892,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove435)]⟩,
     ⟨(blockIndex 35), (blockIndex 76), ByShape.mark35, ByShape.mark76, ByShape.template153, [
       (EN.Certificate.SharedKeys.v20350,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove128),
       (EN.Certificate.SharedKeys.v28896,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove435)]⟩,
     ⟨(blockIndex 35), (blockIndex 77), ByShape.mark35, ByShape.mark77, ByShape.template153, [
       (EN.Certificate.SharedKeys.v20349,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove128),
       (EN.Certificate.SharedKeys.v28895,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove435)]⟩,
     ⟨(blockIndex 35), (blockIndex 116), ByShape.mark35, ByShape.mark116, ByShape.template154, [
       (EN.Certificate.SharedKeys.v23549,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove157),
       (EN.Certificate.SharedKeys.v32373,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove462)]⟩,
     ⟨(blockIndex 35), (blockIndex 117), ByShape.mark35, ByShape.mark117, ByShape.template154, [
       (EN.Certificate.SharedKeys.v23555,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove157),
       (EN.Certificate.SharedKeys.v32382,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove462)]⟩,
     ⟨(blockIndex 35), (blockIndex 119), ByShape.mark35, ByShape.mark119, ByShape.template154, [
       (EN.Certificate.SharedKeys.v23560,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove157),
       (EN.Certificate.SharedKeys.v32396,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove462)]⟩,
     ⟨(blockIndex 35), (blockIndex 120), ByShape.mark35, ByShape.mark120, ByShape.template154, [
       (EN.Certificate.SharedKeys.v23562,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove157),
       (EN.Certificate.SharedKeys.v32398,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove462)]⟩,
     ⟨(blockIndex 35), (blockIndex 121), ByShape.mark35, ByShape.mark121, ByShape.template154, [
       (EN.Certificate.SharedKeys.v23564,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove157),
       (EN.Certificate.SharedKeys.v32401,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove462)]⟩,
     ⟨(blockIndex 35), (blockIndex 122), ByShape.mark35, ByShape.mark122, ByShape.template154, [
       (EN.Certificate.SharedKeys.v23565,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove157),
       (EN.Certificate.SharedKeys.v32399,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove462)]⟩,
     ⟨(blockIndex 35), (blockIndex 124), ByShape.mark35, ByShape.mark124, ByShape.template155, [
       (EN.Certificate.SharedKeys.v23592,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove162),
       (EN.Certificate.SharedKeys.v32470,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove464)]⟩,
     ⟨(blockIndex 35), (blockIndex 125), ByShape.mark35, ByShape.mark125, ByShape.template155, [
       (EN.Certificate.SharedKeys.v23597,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove162),
       (EN.Certificate.SharedKeys.v32488,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove464)]⟩,
     ⟨(blockIndex 35), (blockIndex 127), ByShape.mark35, ByShape.mark127, ByShape.template155, [
       (EN.Certificate.SharedKeys.v23601,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove162),
       (EN.Certificate.SharedKeys.v32502,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove464)]⟩,
     ⟨(blockIndex 35), (blockIndex 128), ByShape.mark35, ByShape.mark128, ByShape.template155, [
       (EN.Certificate.SharedKeys.v23597,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove166),
       (EN.Certificate.SharedKeys.v32479,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove464)]⟩,
     ⟨(blockIndex 35), (blockIndex 129), ByShape.mark35, ByShape.mark129, ByShape.template155, [
       (EN.Certificate.SharedKeys.v23603,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove162),
       (EN.Certificate.SharedKeys.v32504,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove464)]⟩,
     ⟨(blockIndex 35), (blockIndex 130), ByShape.mark35, ByShape.mark130, ByShape.template155, [
       (EN.Certificate.SharedKeys.v23605,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove162),
       (EN.Certificate.SharedKeys.v32507,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove464)]⟩,
     ⟨(blockIndex 35), (blockIndex 131), ByShape.mark35, ByShape.mark131, ByShape.template155, [
       (EN.Certificate.SharedKeys.v23605,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v32505,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove464)]⟩,
     ⟨(blockIndex 35), (blockIndex 133), ByShape.mark35, ByShape.mark133, ByShape.template156, [
       (EN.Certificate.SharedKeys.v23805,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove171),
       (EN.Certificate.SharedKeys.v32903,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove469)]⟩,
     ⟨(blockIndex 35), (blockIndex 134), ByShape.mark35, ByShape.mark134, ByShape.template156, [
       (EN.Certificate.SharedKeys.v23812,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove171),
       (EN.Certificate.SharedKeys.v32913,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove469)]⟩,
     ⟨(blockIndex 35), (blockIndex 136), ByShape.mark35, ByShape.mark136, ByShape.template156, [
       (EN.Certificate.SharedKeys.v23818,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove171),
       (EN.Certificate.SharedKeys.v32929,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove469)]⟩,
     ⟨(blockIndex 35), (blockIndex 137), ByShape.mark35, ByShape.mark137, ByShape.template156, [
       (EN.Certificate.SharedKeys.v23821,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove171),
       (EN.Certificate.SharedKeys.v32932,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove469)]⟩,
     ⟨(blockIndex 35), (blockIndex 138), ByShape.mark35, ByShape.mark138, ByShape.template156, [
       (EN.Certificate.SharedKeys.v23820,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove171),
       (EN.Certificate.SharedKeys.v32930,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove469)]⟩,
     ⟨(blockIndex 35), (blockIndex 139), ByShape.mark35, ByShape.mark139, ByShape.template156, [
       (EN.Certificate.SharedKeys.v23824,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove171),
       (EN.Certificate.SharedKeys.v32935,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove469)]⟩,
     ⟨(blockIndex 35), (blockIndex 140), ByShape.mark35, ByShape.mark140, ByShape.template156, [
       (EN.Certificate.SharedKeys.v23823,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove171),
       (EN.Certificate.SharedKeys.v32933,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove469)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives3456
end

section
namespace EN.Certificate.ReplayFlagActions.Block342.Representatives3488


open EN.Certificate.ReplayGluingRows.Block342

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 35), (blockIndex 142), ByShape.mark35, ByShape.mark142, ByShape.template157, [
      (EN.Certificate.SharedKeys.v23874,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove174),
      (EN.Certificate.SharedKeys.v33020,
      EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove472)]⟩,
     ⟨(blockIndex 35), (blockIndex 143), ByShape.mark35, ByShape.mark143, ByShape.template157, [
       (EN.Certificate.SharedKeys.v23888,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove174),
       (EN.Certificate.SharedKeys.v33040,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove472)]⟩,
     ⟨(blockIndex 35), (blockIndex 145), ByShape.mark35, ByShape.mark145, ByShape.template157, [
       (EN.Certificate.SharedKeys.v23894,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove174),
       (EN.Certificate.SharedKeys.v33056,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove472)]⟩,
     ⟨(blockIndex 35), (blockIndex 146), ByShape.mark35, ByShape.mark146, ByShape.template157, [
       (EN.Certificate.SharedKeys.v23881,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove174),
       (EN.Certificate.SharedKeys.v33030,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove472)]⟩,
     ⟨(blockIndex 35), (blockIndex 147), ByShape.mark35, ByShape.mark147, ByShape.template157, [
       (EN.Certificate.SharedKeys.v23897,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove174),
       (EN.Certificate.SharedKeys.v33059,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove472)]⟩,
     ⟨(blockIndex 35), (blockIndex 148), ByShape.mark35, ByShape.mark148, ByShape.template157, [
       (EN.Certificate.SharedKeys.v23896,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove174),
       (EN.Certificate.SharedKeys.v33057,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove472)]⟩,
     ⟨(blockIndex 35), (blockIndex 149), ByShape.mark35, ByShape.mark149, ByShape.template157, [
       (EN.Certificate.SharedKeys.v23900,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove174),
       (EN.Certificate.SharedKeys.v33062,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove472)]⟩,
     ⟨(blockIndex 35), (blockIndex 150), ByShape.mark35, ByShape.mark150, ByShape.template157, [
       (EN.Certificate.SharedKeys.v23899,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove174),
       (EN.Certificate.SharedKeys.v33060,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0003.maskMove472)]⟩,
     ⟨(blockIndex 35), (blockIndex 165), ByShape.mark35, ByShape.mark165, ByShape.template158, [
       (EN.Certificate.SharedKeys.v24600,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove211),
       (EN.Certificate.SharedKeys.v34703,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove530)]⟩,
     ⟨(blockIndex 35), (blockIndex 169), ByShape.mark35, ByShape.mark169, ByShape.template158, [
       (EN.Certificate.SharedKeys.v24603,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove212),
       (EN.Certificate.SharedKeys.v34703,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove532)]⟩,
     ⟨(blockIndex 35), (blockIndex 170), ByShape.mark35, ByShape.mark170, ByShape.template158, [
       (EN.Certificate.SharedKeys.v24604,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove212),
       (EN.Certificate.SharedKeys.v34704,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove530)]⟩,
     ⟨(blockIndex 35), (blockIndex 171), ByShape.mark35, ByShape.mark171, ByShape.template158, [
       (EN.Certificate.SharedKeys.v24607,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove212),
       (EN.Certificate.SharedKeys.v34706,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove530)]⟩,
     ⟨(blockIndex 35), (blockIndex 172), ByShape.mark35, ByShape.mark172, ByShape.template158, [
       (EN.Certificate.SharedKeys.v24605,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove212),
       (EN.Certificate.SharedKeys.v34704,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove532)]⟩,
     ⟨(blockIndex 35), (blockIndex 173), ByShape.mark35, ByShape.mark173, ByShape.template159, [
       (EN.Certificate.SharedKeys.v25194,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove218),
       (EN.Certificate.SharedKeys.v34801,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove537)]⟩,
     ⟨(blockIndex 35), (blockIndex 174), ByShape.mark35, ByShape.mark174, ByShape.template159, [
       (EN.Certificate.SharedKeys.v25202,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove218),
       (EN.Certificate.SharedKeys.v34808,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove537)]⟩,
     ⟨(blockIndex 35), (blockIndex 176), ByShape.mark35, ByShape.mark176, ByShape.template159, [
       (EN.Certificate.SharedKeys.v25210,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove218),
       (EN.Certificate.SharedKeys.v34813,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove537)]⟩,
     ⟨(blockIndex 35), (blockIndex 177), ByShape.mark35, ByShape.mark177, ByShape.template159, [
       (EN.Certificate.SharedKeys.v25212,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove218),
       (EN.Certificate.SharedKeys.v34816,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove537)]⟩,
     ⟨(blockIndex 35), (blockIndex 178), ByShape.mark35, ByShape.mark178, ByShape.template159, [
       (EN.Certificate.SharedKeys.v25213,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove218),
       (EN.Certificate.SharedKeys.v34815,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove537)]⟩,
     ⟨(blockIndex 35), (blockIndex 179), ByShape.mark35, ByShape.mark179, ByShape.template159, [
       (EN.Certificate.SharedKeys.v25215,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove218),
       (EN.Certificate.SharedKeys.v34820,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove537)]⟩,
     ⟨(blockIndex 35), (blockIndex 180), ByShape.mark35, ByShape.mark180, ByShape.template159, [
       (EN.Certificate.SharedKeys.v25216,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove218),
       (EN.Certificate.SharedKeys.v34818,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove537)]⟩,
     ⟨(blockIndex 35), (blockIndex 181), ByShape.mark35, ByShape.mark181, ByShape.template160, [
       (EN.Certificate.SharedKeys.v25272,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove221),
       (EN.Certificate.SharedKeys.v34837,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove541)]⟩,
     ⟨(blockIndex 35), (blockIndex 182), ByShape.mark35, ByShape.mark182, ByShape.template160, [
       (EN.Certificate.SharedKeys.v25279,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove221),
       (EN.Certificate.SharedKeys.v34844,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove541)]⟩,
     ⟨(blockIndex 35), (blockIndex 184), ByShape.mark35, ByShape.mark184, ByShape.template160, [
       (EN.Certificate.SharedKeys.v25286,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove221),
       (EN.Certificate.SharedKeys.v34848,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove541)]⟩,
     ⟨(blockIndex 35), (blockIndex 185), ByShape.mark35, ByShape.mark185, ByShape.template160, [
       (EN.Certificate.SharedKeys.v25287,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove221),
       (EN.Certificate.SharedKeys.v34837,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove543)]⟩,
     ⟨(blockIndex 35), (blockIndex 186), ByShape.mark35, ByShape.mark186, ByShape.template160, [
       (EN.Certificate.SharedKeys.v25289,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove221),
       (EN.Certificate.SharedKeys.v34851,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove541)]⟩,
     ⟨(blockIndex 35), (blockIndex 187), ByShape.mark35, ByShape.mark187, ByShape.template160, [
       (EN.Certificate.SharedKeys.v25290,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove221),
       (EN.Certificate.SharedKeys.v34850,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove541)]⟩,
     ⟨(blockIndex 35), (blockIndex 188), ByShape.mark35, ByShape.mark188, ByShape.template160, [
       (EN.Certificate.SharedKeys.v25292,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove221),
       (EN.Certificate.SharedKeys.v34853,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove541)]⟩,
     ⟨(blockIndex 35), (blockIndex 189), ByShape.mark35, ByShape.mark189, ByShape.template160, [
       (EN.Certificate.SharedKeys.v25293,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove221),
       (EN.Certificate.SharedKeys.v34851,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove543)]⟩,
     ⟨(blockIndex 35), (blockIndex 190), ByShape.mark35, ByShape.mark190, ByShape.template161, [
       (EN.Certificate.SharedKeys.v27566,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove234),
       (EN.Certificate.SharedKeys.v35048,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove556)]⟩,
     ⟨(blockIndex 35), (blockIndex 191), ByShape.mark35, ByShape.mark191, ByShape.template161, [
       (EN.Certificate.SharedKeys.v27557,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove234),
       (EN.Certificate.SharedKeys.v35055,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove556)]⟩,
     ⟨(blockIndex 35), (blockIndex 192), ByShape.mark35, ByShape.mark192, ByShape.template161, [
       (EN.Certificate.SharedKeys.v27576,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove234),
       (EN.Certificate.SharedKeys.v35061,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove556)]⟩,
     ⟨(blockIndex 35), (blockIndex 193), ByShape.mark35, ByShape.mark193, ByShape.template161, [
       (EN.Certificate.SharedKeys.v27574,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0001.maskMove234),
       (EN.Certificate.SharedKeys.v35066,
       EN.Certificate.ReplayFlagActions.Block342.MaskMoves.Part0004.maskMove556)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block342.Representatives3488
end
end
end
