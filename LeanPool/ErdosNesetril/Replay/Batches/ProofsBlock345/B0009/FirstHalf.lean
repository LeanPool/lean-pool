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

/- ENReplay.Batches.ProofsBlock345.B0009 -/
section
section
section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives1120


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 5), (blockIndex 275), ByShape.mark5, ByShape.mark275, ByShape.template31, [
      (EN.Certificate.SharedKeys.v14801,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove58)]⟩,
     ⟨(blockIndex 5), (blockIndex 276), ByShape.mark5, ByShape.mark276, ByShape.template31, [
       (EN.Certificate.SharedKeys.v14752,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove58)]⟩,
     ⟨(blockIndex 5), (blockIndex 277), ByShape.mark5, ByShape.mark277, ByShape.template31, [
       (EN.Certificate.SharedKeys.v14794,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove59)]⟩,
     ⟨(blockIndex 5), (blockIndex 278), ByShape.mark5, ByShape.mark278, ByShape.template31, [
       (EN.Certificate.SharedKeys.v14787,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove59)]⟩,
     ⟨(blockIndex 5), (blockIndex 279), ByShape.mark5, ByShape.mark279, ByShape.template31, [
       (EN.Certificate.SharedKeys.v14780,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove59)]⟩,
     ⟨(blockIndex 5), (blockIndex 280), ByShape.mark5, ByShape.mark280, ByShape.template31, [
       (EN.Certificate.SharedKeys.v14727,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove59)]⟩,
     ⟨(blockIndex 5), (blockIndex 281), ByShape.mark5, ByShape.mark281, ByShape.template31, [
       (EN.Certificate.SharedKeys.v14812,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove59)]⟩,
     ⟨(blockIndex 5), (blockIndex 282), ByShape.mark5, ByShape.mark282, ByShape.template31, [
       (EN.Certificate.SharedKeys.v14805,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove59)]⟩,
     ⟨(blockIndex 5), (blockIndex 283), ByShape.mark5, ByShape.mark283, ByShape.template31, [
       (EN.Certificate.SharedKeys.v14819,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove59)]⟩,
     ⟨(blockIndex 5), (blockIndex 284), ByShape.mark5, ByShape.mark284, ByShape.template32, [
       (EN.Certificate.SharedKeys.v14927,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 5), (blockIndex 285), ByShape.mark5, ByShape.mark285, ByShape.template32, [
       (EN.Certificate.SharedKeys.v15002,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove61)]⟩,
     ⟨(blockIndex 5), (blockIndex 286), ByShape.mark5, ByShape.mark286, ByShape.template32, [
       (EN.Certificate.SharedKeys.v14988,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 5), (blockIndex 287), ByShape.mark5, ByShape.mark287, ByShape.template32, [
       (EN.Certificate.SharedKeys.v15033,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 5), (blockIndex 288), ByShape.mark5, ByShape.mark288, ByShape.template32, [
       (EN.Certificate.SharedKeys.v14941,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove61)]⟩,
     ⟨(blockIndex 5), (blockIndex 289), ByShape.mark5, ByShape.mark289, ByShape.template32, [
       (EN.Certificate.SharedKeys.v15076,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 5), (blockIndex 290), ByShape.mark5, ByShape.mark290, ByShape.template32, [
       (EN.Certificate.SharedKeys.v15102,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 5), (blockIndex 291), ByShape.mark5, ByShape.mark291, ByShape.template32, [
       (EN.Certificate.SharedKeys.v15057,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 5), (blockIndex 292), ByShape.mark5, ByShape.mark292, ByShape.template32, [
       (EN.Certificate.SharedKeys.v15114,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 5), (blockIndex 293), ByShape.mark5, ByShape.mark293, ByShape.template32, [
       (EN.Certificate.SharedKeys.v15088,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove61)]⟩,
     ⟨(blockIndex 5), (blockIndex 294), ByShape.mark5, ByShape.mark294, ByShape.template32, [
       (EN.Certificate.SharedKeys.v15109,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 5), (blockIndex 295), ByShape.mark5, ByShape.mark295, ByShape.template33, [
       (EN.Certificate.SharedKeys.v14819,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove62)]⟩,
     ⟨(blockIndex 5), (blockIndex 296), ByShape.mark5, ByShape.mark296, ByShape.template33, [
       (EN.Certificate.SharedKeys.v14713,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove63)]⟩,
     ⟨(blockIndex 5), (blockIndex 297), ByShape.mark5, ByShape.mark297, ByShape.template33, [
       (EN.Certificate.SharedKeys.v14851,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove62)]⟩,
     ⟨(blockIndex 5), (blockIndex 298), ByShape.mark5, ByShape.mark298, ByShape.template33, [
       (EN.Certificate.SharedKeys.v14773,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove62)]⟩,
     ⟨(blockIndex 5), (blockIndex 299), ByShape.mark5, ByShape.mark299, ByShape.template33, [
       (EN.Certificate.SharedKeys.v14844,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove63)]⟩,
     ⟨(blockIndex 5), (blockIndex 300), ByShape.mark5, ByShape.mark300, ByShape.template33, [
       (EN.Certificate.SharedKeys.v14869,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove63)]⟩,
     ⟨(blockIndex 5), (blockIndex 301), ByShape.mark5, ByShape.mark301, ByShape.template33, [
       (EN.Certificate.SharedKeys.v14812,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove63)]⟩,
     ⟨(blockIndex 5), (blockIndex 302), ByShape.mark5, ByShape.mark302, ByShape.template33, [
       (EN.Certificate.SharedKeys.v14766,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove63)]⟩,
     ⟨(blockIndex 5), (blockIndex 303), ByShape.mark5, ByShape.mark303, ByShape.template33, [
       (EN.Certificate.SharedKeys.v14876,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove62)]⟩,
     ⟨(blockIndex 5), (blockIndex 304), ByShape.mark5, ByShape.mark304, ByShape.template33, [
       (EN.Certificate.SharedKeys.v14862,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove63)]⟩,
     ⟨(blockIndex 5), (blockIndex 305), ByShape.mark5, ByShape.mark305, ByShape.template34, [
       (EN.Certificate.SharedKeys.v15009,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove64)]⟩,
     ⟨(blockIndex 5), (blockIndex 306), ByShape.mark5, ByShape.mark306, ByShape.template34, [
       (EN.Certificate.SharedKeys.v14948,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove65)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives1120
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives11200


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 70), (blockIndex 276), ByShape.mark70, ByShape.mark276, ByShape.template96, [
      (EN.Certificate.SharedKeys.v37335,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove486),
      (EN.Certificate.SharedKeys.v41955,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1150)]⟩,
     ⟨(blockIndex 70), (blockIndex 277), ByShape.mark70, ByShape.mark277, ByShape.template96, [
       (EN.Certificate.SharedKeys.v37336,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove486),
       (EN.Certificate.SharedKeys.v41956,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1150)]⟩,
     ⟨(blockIndex 70), (blockIndex 278), ByShape.mark70, ByShape.mark278, ByShape.template96, [
       (EN.Certificate.SharedKeys.v37317,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove486),
       (EN.Certificate.SharedKeys.v41951,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1150)]⟩,
     ⟨(blockIndex 70), (blockIndex 279), ByShape.mark70, ByShape.mark279, ByShape.template96, [
       (EN.Certificate.SharedKeys.v37330,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove486),
       (EN.Certificate.SharedKeys.v41953,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1150)]⟩,
     ⟨(blockIndex 70), (blockIndex 280), ByShape.mark70, ByShape.mark280, ByShape.template96, [
       (EN.Certificate.SharedKeys.v37329,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove486),
       (EN.Certificate.SharedKeys.v41927,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1150)]⟩,
     ⟨(blockIndex 70), (blockIndex 281), ByShape.mark70, ByShape.mark281, ByShape.template96, [
       (EN.Certificate.SharedKeys.v37333,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove486),
       (EN.Certificate.SharedKeys.v41957,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1150)]⟩,
     ⟨(blockIndex 70), (blockIndex 282), ByShape.mark70, ByShape.mark282, ByShape.template96, [
       (EN.Certificate.SharedKeys.v37337,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove486),
       (EN.Certificate.SharedKeys.v41934,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1150)]⟩,
     ⟨(blockIndex 70), (blockIndex 283), ByShape.mark70, ByShape.mark283, ByShape.template96, [
       (EN.Certificate.SharedKeys.v37338,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove486),
       (EN.Certificate.SharedKeys.v41942,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1151)]⟩,
     ⟨(blockIndex 70), (blockIndex 284), ByShape.mark70, ByShape.mark284, ByShape.template97, [
       (EN.Certificate.SharedKeys.v39045,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove488),
       (EN.Certificate.SharedKeys.v42007,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1153)]⟩,
     ⟨(blockIndex 70), (blockIndex 285), ByShape.mark70, ByShape.mark285, ByShape.template97, [
       (EN.Certificate.SharedKeys.v39049,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove488),
       (EN.Certificate.SharedKeys.v42008,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1153)]⟩,
     ⟨(blockIndex 70), (blockIndex 286), ByShape.mark70, ByShape.mark286, ByShape.template97, [
       (EN.Certificate.SharedKeys.v39053,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove488),
       (EN.Certificate.SharedKeys.v42009,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1153)]⟩,
     ⟨(blockIndex 70), (blockIndex 287), ByShape.mark70, ByShape.mark287, ByShape.template97, [
       (EN.Certificate.SharedKeys.v39054,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove488),
       (EN.Certificate.SharedKeys.v42010,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1153)]⟩,
     ⟨(blockIndex 70), (blockIndex 288), ByShape.mark70, ByShape.mark288, ByShape.template97, [
       (EN.Certificate.SharedKeys.v39052,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove488),
       (EN.Certificate.SharedKeys.v41980,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1153)]⟩,
     ⟨(blockIndex 70), (blockIndex 289), ByShape.mark70, ByShape.mark289, ByShape.template97, [
       (EN.Certificate.SharedKeys.v39033,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove488),
       (EN.Certificate.SharedKeys.v42008,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1154)]⟩,
     ⟨(blockIndex 70), (blockIndex 290), ByShape.mark70, ByShape.mark290, ByShape.template97, [
       (EN.Certificate.SharedKeys.v39047,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove488),
       (EN.Certificate.SharedKeys.v42010,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1154)]⟩,
     ⟨(blockIndex 70), (blockIndex 291), ByShape.mark70, ByShape.mark291, ByShape.template97, [
       (EN.Certificate.SharedKeys.v39046,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove488),
       (EN.Certificate.SharedKeys.v41980,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1154)]⟩,
     ⟨(blockIndex 70), (blockIndex 292), ByShape.mark70, ByShape.mark292, ByShape.template97, [
       (EN.Certificate.SharedKeys.v39050,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove488),
       (EN.Certificate.SharedKeys.v42011,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1154)]⟩,
     ⟨(blockIndex 70), (blockIndex 293), ByShape.mark70, ByShape.mark293, ByShape.template97, [
       (EN.Certificate.SharedKeys.v39055,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove488),
       (EN.Certificate.SharedKeys.v41992,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1154)]⟩,
     ⟨(blockIndex 70), (blockIndex 294), ByShape.mark70, ByShape.mark294, ByShape.template97, [
       (EN.Certificate.SharedKeys.v39056,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove488),
       (EN.Certificate.SharedKeys.v42002,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1153)]⟩,
     ⟨(blockIndex 70), (blockIndex 295), ByShape.mark70, ByShape.mark295, ByShape.template98, [
       (EN.Certificate.SharedKeys.v37366,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove508),
       (EN.Certificate.SharedKeys.v41966,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1182)]⟩,
     ⟨(blockIndex 70), (blockIndex 296), ByShape.mark70, ByShape.mark296, ByShape.template98, [
       (EN.Certificate.SharedKeys.v37332,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove508),
       (EN.Certificate.SharedKeys.v41954,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1182)]⟩,
     ⟨(blockIndex 70), (blockIndex 297), ByShape.mark70, ByShape.mark297, ByShape.template98, [
       (EN.Certificate.SharedKeys.v37370,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove508),
       (EN.Certificate.SharedKeys.v41968,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1182)]⟩,
     ⟨(blockIndex 70), (blockIndex 298), ByShape.mark70, ByShape.mark298, ByShape.template98, [
       (EN.Certificate.SharedKeys.v37369,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove508),
       (EN.Certificate.SharedKeys.v41967,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1182)]⟩,
     ⟨(blockIndex 70), (blockIndex 299), ByShape.mark70, ByShape.mark299, ByShape.template98, [
       (EN.Certificate.SharedKeys.v37321,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove508),
       (EN.Certificate.SharedKeys.v41954,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1183)]⟩,
     ⟨(blockIndex 70), (blockIndex 300), ByShape.mark70, ByShape.mark300, ByShape.template98, [
       (EN.Certificate.SharedKeys.v37367,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove508),
       (EN.Certificate.SharedKeys.v41967,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1183)]⟩,
     ⟨(blockIndex 70), (blockIndex 301), ByShape.mark70, ByShape.mark301, ByShape.template98, [
       (EN.Certificate.SharedKeys.v37351,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove508),
       (EN.Certificate.SharedKeys.v41961,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1183)]⟩,
     ⟨(blockIndex 70), (blockIndex 302), ByShape.mark70, ByShape.mark302, ByShape.template98, [
       (EN.Certificate.SharedKeys.v37342,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove508),
       (EN.Certificate.SharedKeys.v41929,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1182)]⟩,
     ⟨(blockIndex 70), (blockIndex 303), ByShape.mark70, ByShape.mark303, ByShape.template98, [
       (EN.Certificate.SharedKeys.v37372,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove508),
       (EN.Certificate.SharedKeys.v41945,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1183)]⟩,
     ⟨(blockIndex 70), (blockIndex 304), ByShape.mark70, ByShape.mark304, ByShape.template98, [
       (EN.Certificate.SharedKeys.v37371,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove508),
       (EN.Certificate.SharedKeys.v41936,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1182)]⟩,
     ⟨(blockIndex 70), (blockIndex 305), ByShape.mark70, ByShape.mark305, ByShape.template99, [
       (EN.Certificate.SharedKeys.v39087,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove510),
       (EN.Certificate.SharedKeys.v42012,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1185)]⟩,
     ⟨(blockIndex 70), (blockIndex 306), ByShape.mark70, ByShape.mark306, ByShape.template99, [
       (EN.Certificate.SharedKeys.v39049,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove510),
       (EN.Certificate.SharedKeys.v42008,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1185)]⟩,
     ⟨(blockIndex 70), (blockIndex 307), ByShape.mark70, ByShape.mark307, ByShape.template99, [
       (EN.Certificate.SharedKeys.v39092,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove510),
       (EN.Certificate.SharedKeys.v42014,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1185)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives11200
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives11232


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 70), (blockIndex 308), ByShape.mark70, ByShape.mark308, ByShape.template99, [
      (EN.Certificate.SharedKeys.v39091,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove510),
      (EN.Certificate.SharedKeys.v42013,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1185)]⟩,
     ⟨(blockIndex 70), (blockIndex 309), ByShape.mark70, ByShape.mark309, ByShape.template99, [
       (EN.Certificate.SharedKeys.v39090,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove510),
       (EN.Certificate.SharedKeys.v41981,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1185)]⟩,
     ⟨(blockIndex 70), (blockIndex 310), ByShape.mark70, ByShape.mark310, ByShape.template99, [
       (EN.Certificate.SharedKeys.v39037,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove510),
       (EN.Certificate.SharedKeys.v42015,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1185)]⟩,
     ⟨(blockIndex 70), (blockIndex 311), ByShape.mark70, ByShape.mark311, ByShape.template99, [
       (EN.Certificate.SharedKeys.v39088,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove510),
       (EN.Certificate.SharedKeys.v42019,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1185)]⟩,
     ⟨(blockIndex 70), (blockIndex 312), ByShape.mark70, ByShape.mark312, ByShape.template99, [
       (EN.Certificate.SharedKeys.v39070,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove510),
       (EN.Certificate.SharedKeys.v42017,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1185)]⟩,
     ⟨(blockIndex 70), (blockIndex 313), ByShape.mark70, ByShape.mark313, ByShape.template99, [
       (EN.Certificate.SharedKeys.v39060,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove510),
       (EN.Certificate.SharedKeys.v41984,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1186)]⟩,
     ⟨(blockIndex 70), (blockIndex 314), ByShape.mark70, ByShape.mark314, ByShape.template99, [
       (EN.Certificate.SharedKeys.v39094,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove510),
       (EN.Certificate.SharedKeys.v42003,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1185)]⟩,
     ⟨(blockIndex 70), (blockIndex 315), ByShape.mark70, ByShape.mark315, ByShape.template99, [
       (EN.Certificate.SharedKeys.v39093,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove510),
       (EN.Certificate.SharedKeys.v41996,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1186)]⟩,
     ⟨(blockIndex 70), (blockIndex 316), ByShape.mark70, ByShape.mark316, ByShape.template100, [
       (EN.Certificate.SharedKeys.v37576,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove513),
       (EN.Certificate.SharedKeys.v42012,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1188)]⟩,
     ⟨(blockIndex 70), (blockIndex 317), ByShape.mark70, ByShape.mark317, ByShape.template100, [
       (EN.Certificate.SharedKeys.v37580,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove513),
       (EN.Certificate.SharedKeys.v42015,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1188)]⟩,
     ⟨(blockIndex 70), (blockIndex 318), ByShape.mark70, ByShape.mark318, ByShape.template100, [
       (EN.Certificate.SharedKeys.v37584,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove513),
       (EN.Certificate.SharedKeys.v42018,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1188)]⟩,
     ⟨(blockIndex 70), (blockIndex 319), ByShape.mark70, ByShape.mark319, ByShape.template100, [
       (EN.Certificate.SharedKeys.v37585,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove513),
       (EN.Certificate.SharedKeys.v42019,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1188)]⟩,
     ⟨(blockIndex 70), (blockIndex 320), ByShape.mark70, ByShape.mark320, ByShape.template100, [
       (EN.Certificate.SharedKeys.v37572,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove513),
       (EN.Certificate.SharedKeys.v42008,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1188)]⟩,
     ⟨(blockIndex 70), (blockIndex 321), ByShape.mark70, ByShape.mark321, ByShape.template100, [
       (EN.Certificate.SharedKeys.v37578,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove513),
       (EN.Certificate.SharedKeys.v42013,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1188)]⟩,
     ⟨(blockIndex 70), (blockIndex 322), ByShape.mark70, ByShape.mark322, ByShape.template100, [
       (EN.Certificate.SharedKeys.v37577,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove513),
       (EN.Certificate.SharedKeys.v41981,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1188)]⟩,
     ⟨(blockIndex 70), (blockIndex 323), ByShape.mark70, ByShape.mark323, ByShape.template100, [
       (EN.Certificate.SharedKeys.v37582,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove513),
       (EN.Certificate.SharedKeys.v42016,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1188)]⟩,
     ⟨(blockIndex 70), (blockIndex 324), ByShape.mark70, ByShape.mark324, ByShape.template100, [
       (EN.Certificate.SharedKeys.v37581,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove513),
       (EN.Certificate.SharedKeys.v41984,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1189)]⟩,
     ⟨(blockIndex 70), (blockIndex 325), ByShape.mark70, ByShape.mark325, ByShape.template100, [
       (EN.Certificate.SharedKeys.v37586,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove513),
       (EN.Certificate.SharedKeys.v41993,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1188)]⟩,
     ⟨(blockIndex 70), (blockIndex 326), ByShape.mark70, ByShape.mark326, ByShape.template100, [
       (EN.Certificate.SharedKeys.v37587,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove513),
       (EN.Certificate.SharedKeys.v41996,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1189)]⟩,
     ⟨(blockIndex 70), (blockIndex 327), ByShape.mark70, ByShape.mark327, ByShape.template101, [
       (EN.Certificate.SharedKeys.v39861,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove519),
       (EN.Certificate.SharedKeys.v42048,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1194)]⟩,
     ⟨(blockIndex 70), (blockIndex 328), ByShape.mark70, ByShape.mark328, ByShape.template101, [
       (EN.Certificate.SharedKeys.v39865,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove519),
       (EN.Certificate.SharedKeys.v42049,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1194)]⟩,
     ⟨(blockIndex 70), (blockIndex 329), ByShape.mark70, ByShape.mark329, ByShape.template101, [
       (EN.Certificate.SharedKeys.v39870,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove519),
       (EN.Certificate.SharedKeys.v42050,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1194)]⟩,
     ⟨(blockIndex 70), (blockIndex 330), ByShape.mark70, ByShape.mark330, ByShape.template101, [
       (EN.Certificate.SharedKeys.v39871,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove519),
       (EN.Certificate.SharedKeys.v42051,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1194)]⟩,
     ⟨(blockIndex 70), (blockIndex 331), ByShape.mark70, ByShape.mark331, ByShape.template101, [
       (EN.Certificate.SharedKeys.v39869,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove519),
       (EN.Certificate.SharedKeys.v42036,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1194)]⟩,
     ⟨(blockIndex 70), (blockIndex 332), ByShape.mark70, ByShape.mark332, ByShape.template101, [
       (EN.Certificate.SharedKeys.v39856,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove519),
       (EN.Certificate.SharedKeys.v42049,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1196)]⟩,
     ⟨(blockIndex 70), (blockIndex 333), ByShape.mark70, ByShape.mark333, ByShape.template101, [
       (EN.Certificate.SharedKeys.v39863,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove519),
       (EN.Certificate.SharedKeys.v42051,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1196)]⟩,
     ⟨(blockIndex 70), (blockIndex 334), ByShape.mark70, ByShape.mark334, ByShape.template101, [
       (EN.Certificate.SharedKeys.v39862,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove519),
       (EN.Certificate.SharedKeys.v42036,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1196)]⟩,
     ⟨(blockIndex 70), (blockIndex 335), ByShape.mark70, ByShape.mark335, ByShape.template101, [
       (EN.Certificate.SharedKeys.v39867,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove519),
       (EN.Certificate.SharedKeys.v42052,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1196)]⟩,
     ⟨(blockIndex 70), (blockIndex 336), ByShape.mark70, ByShape.mark336, ByShape.template101, [
       (EN.Certificate.SharedKeys.v39866,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove519),
       (EN.Certificate.SharedKeys.v42038,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1197)]⟩,
     ⟨(blockIndex 70), (blockIndex 337), ByShape.mark70, ByShape.mark337, ByShape.template101, [
       (EN.Certificate.SharedKeys.v39872,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove519),
       (EN.Certificate.SharedKeys.v42043,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1196)]⟩,
     ⟨(blockIndex 70), (blockIndex 338), ByShape.mark70, ByShape.mark338, ByShape.template101, [
       (EN.Certificate.SharedKeys.v39873,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove519),
       (EN.Certificate.SharedKeys.v42045,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1197)]⟩,
     ⟨(blockIndex 72), (blockIndex 72), ByShape.mark72, ByShape.mark72, ByShape.template74, [
       (EN.Certificate.SharedKeys.v20461,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove123),
       (EN.Certificate.SharedKeys.v31708,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove770)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives11232
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives11264


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 72), (blockIndex 73), ByShape.mark72, ByShape.mark73, ByShape.template74, [
      (EN.Certificate.SharedKeys.v20462,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove123),
      (EN.Certificate.SharedKeys.v31709,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove770)]⟩,
     ⟨(blockIndex 72), (blockIndex 74), ByShape.mark72, ByShape.mark74, ByShape.template74, [
       (EN.Certificate.SharedKeys.v20440,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove123),
       (EN.Certificate.SharedKeys.v31710,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove770)]⟩,
     ⟨(blockIndex 72), (blockIndex 75), ByShape.mark72, ByShape.mark75, ByShape.template74, [
       (EN.Certificate.SharedKeys.v20453,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove123),
       (EN.Certificate.SharedKeys.v31712,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove770)]⟩,
     ⟨(blockIndex 72), (blockIndex 76), ByShape.mark72, ByShape.mark76, ByShape.template74, [
       (EN.Certificate.SharedKeys.v20459,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove124),
       (EN.Certificate.SharedKeys.v31711,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove771)]⟩,
     ⟨(blockIndex 72), (blockIndex 77), ByShape.mark72, ByShape.mark77, ByShape.template74, [
       (EN.Certificate.SharedKeys.v20454,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove125),
       (EN.Certificate.SharedKeys.v31714,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove770)]⟩,
     ⟨(blockIndex 72), (blockIndex 78), ByShape.mark72, ByShape.mark78, ByShape.template74, [
       (EN.Certificate.SharedKeys.v20460,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove126),
       (EN.Certificate.SharedKeys.v31713,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove771)]⟩,
     ⟨(blockIndex 72), (blockIndex 79), ByShape.mark72, ByShape.mark79, ByShape.template75, [
       (EN.Certificate.SharedKeys.v21261,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove127),
       (EN.Certificate.SharedKeys.v31850,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove773)]⟩,
     ⟨(blockIndex 72), (blockIndex 80), ByShape.mark72, ByShape.mark80, ByShape.template75, [
       (EN.Certificate.SharedKeys.v21262,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove128),
       (EN.Certificate.SharedKeys.v31851,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove774)]⟩,
     ⟨(blockIndex 72), (blockIndex 81), ByShape.mark72, ByShape.mark81, ByShape.template75, [
       (EN.Certificate.SharedKeys.v21270,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove127),
       (EN.Certificate.SharedKeys.v31867,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove773)]⟩,
     ⟨(blockIndex 72), (blockIndex 82), ByShape.mark72, ByShape.mark82, ByShape.template75, [
       (EN.Certificate.SharedKeys.v21271,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove127),
       (EN.Certificate.SharedKeys.v31868,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove773)]⟩,
     ⟨(blockIndex 72), (blockIndex 83), ByShape.mark72, ByShape.mark83, ByShape.template75, [
       (EN.Certificate.SharedKeys.v21266,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove127),
       (EN.Certificate.SharedKeys.v31861,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove773)]⟩,
     ⟨(blockIndex 72), (blockIndex 84), ByShape.mark72, ByShape.mark84, ByShape.template75, [
       (EN.Certificate.SharedKeys.v21264,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove131),
       (EN.Certificate.SharedKeys.v31869,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove773)]⟩,
     ⟨(blockIndex 72), (blockIndex 85), ByShape.mark72, ByShape.mark85, ByShape.template75, [
       (EN.Certificate.SharedKeys.v21273,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove127),
       (EN.Certificate.SharedKeys.v31872,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove773)]⟩,
     ⟨(blockIndex 72), (blockIndex 86), ByShape.mark72, ByShape.mark86, ByShape.template75, [
       (EN.Certificate.SharedKeys.v21268,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove129),
       (EN.Certificate.SharedKeys.v31870,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove773)]⟩,
     ⟨(blockIndex 72), (blockIndex 87), ByShape.mark72, ByShape.mark87, ByShape.template75, [
       (EN.Certificate.SharedKeys.v21274,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove127),
       (EN.Certificate.SharedKeys.v31875,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove773)]⟩,
     ⟨(blockIndex 72), (blockIndex 88), ByShape.mark72, ByShape.mark88, ByShape.template75, [
       (EN.Certificate.SharedKeys.v21269,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove130),
       (EN.Certificate.SharedKeys.v31873,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove773)]⟩,
     ⟨(blockIndex 72), (blockIndex 89), ByShape.mark72, ByShape.mark89, ByShape.template76, [
       (EN.Certificate.SharedKeys.v10228,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove10)]⟩,
     ⟨(blockIndex 72), (blockIndex 90), ByShape.mark72, ByShape.mark90, ByShape.template77, [
       (EN.Certificate.SharedKeys.v26431,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove157),
       (EN.Certificate.SharedKeys.v37056,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove794)]⟩,
     ⟨(blockIndex 72), (blockIndex 91), ByShape.mark72, ByShape.mark91, ByShape.template76, [
       (EN.Certificate.SharedKeys.v10234,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove11)]⟩,
     ⟨(blockIndex 72), (blockIndex 92), ByShape.mark72, ByShape.mark92, ByShape.template77, [
       (EN.Certificate.SharedKeys.v26435,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove157),
       (EN.Certificate.SharedKeys.v37062,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove794)]⟩,
     ⟨(blockIndex 72), (blockIndex 93), ByShape.mark72, ByShape.mark93, ByShape.template76, [
       (EN.Certificate.SharedKeys.v10249,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove10)]⟩,
     ⟨(blockIndex 72), (blockIndex 94), ByShape.mark72, ByShape.mark94, ByShape.template77, [
       (EN.Certificate.SharedKeys.v26428,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove157),
       (EN.Certificate.SharedKeys.v37061,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove794)]⟩,
     ⟨(blockIndex 72), (blockIndex 95), ByShape.mark72, ByShape.mark95, ByShape.template76, [
       (EN.Certificate.SharedKeys.v10255,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove11)]⟩,
     ⟨(blockIndex 72), (blockIndex 96), ByShape.mark72, ByShape.mark96, ByShape.template77, [
       (EN.Certificate.SharedKeys.v26436,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove157),
       (EN.Certificate.SharedKeys.v37063,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove794)]⟩,
     ⟨(blockIndex 72), (blockIndex 97), ByShape.mark72, ByShape.mark97, ByShape.template76, [
       (EN.Certificate.SharedKeys.v10243,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 72), (blockIndex 98), ByShape.mark72, ByShape.mark98, ByShape.template77, [
       (EN.Certificate.SharedKeys.v26432,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove157),
       (EN.Certificate.SharedKeys.v37065,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove794)]⟩,
     ⟨(blockIndex 72), (blockIndex 99), ByShape.mark72, ByShape.mark99, ByShape.template76, [
       (EN.Certificate.SharedKeys.v10266,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove10)]⟩,
     ⟨(blockIndex 72), (blockIndex 100), ByShape.mark72, ByShape.mark100, ByShape.template77, [
       (EN.Certificate.SharedKeys.v26434,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove157),
       (EN.Certificate.SharedKeys.v37066,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove794)]⟩,
     ⟨(blockIndex 72), (blockIndex 101), ByShape.mark72, ByShape.mark101, ByShape.template76, [
       (EN.Certificate.SharedKeys.v10273,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove10)]⟩,
     ⟨(blockIndex 72), (blockIndex 102), ByShape.mark72, ByShape.mark102, ByShape.template77, [
       (EN.Certificate.SharedKeys.v26429,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove157),
       (EN.Certificate.SharedKeys.v37069,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove794)]⟩,
     ⟨(blockIndex 72), (blockIndex 103), ByShape.mark72, ByShape.mark103, ByShape.template77, [
       (EN.Certificate.SharedKeys.v26430,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove157),
       (EN.Certificate.SharedKeys.v37070,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove794)]⟩,
     ⟨(blockIndex 72), (blockIndex 104), ByShape.mark72, ByShape.mark104, ByShape.template78, [
       (EN.Certificate.SharedKeys.v28368,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove160),
       (EN.Certificate.SharedKeys.v37319,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove797)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives11264
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives11296


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 72), (blockIndex 105), ByShape.mark72, ByShape.mark105, ByShape.template78, [
      (EN.Certificate.SharedKeys.v28379,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove160),
      (EN.Certificate.SharedKeys.v37330,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove797)]⟩,
     ⟨(blockIndex 72), (blockIndex 106), ByShape.mark72, ByShape.mark106, ByShape.template78, [
       (EN.Certificate.SharedKeys.v28378,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove160),
       (EN.Certificate.SharedKeys.v37349,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove797)]⟩,
     ⟨(blockIndex 72), (blockIndex 107), ByShape.mark72, ByShape.mark107, ByShape.template78, [
       (EN.Certificate.SharedKeys.v28381,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove160),
       (EN.Certificate.SharedKeys.v37350,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove797)]⟩,
     ⟨(blockIndex 72), (blockIndex 108), ByShape.mark72, ByShape.mark108, ByShape.template78, [
       (EN.Certificate.SharedKeys.v28380,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove160),
       (EN.Certificate.SharedKeys.v37340,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove797)]⟩,
     ⟨(blockIndex 72), (blockIndex 109), ByShape.mark72, ByShape.mark109, ByShape.template78, [
       (EN.Certificate.SharedKeys.v28382,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove160),
       (EN.Certificate.SharedKeys.v37351,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove797)]⟩,
     ⟨(blockIndex 72), (blockIndex 110), ByShape.mark72, ByShape.mark110, ByShape.template78, [
       (EN.Certificate.SharedKeys.v28384,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove160),
       (EN.Certificate.SharedKeys.v37353,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove797)]⟩,
     ⟨(blockIndex 72), (blockIndex 111), ByShape.mark72, ByShape.mark111, ByShape.template78, [
       (EN.Certificate.SharedKeys.v28385,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove160),
       (EN.Certificate.SharedKeys.v37355,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove797)]⟩,
     ⟨(blockIndex 72), (blockIndex 112), ByShape.mark72, ByShape.mark112, ByShape.template78, [
       (EN.Certificate.SharedKeys.v28386,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove160),
       (EN.Certificate.SharedKeys.v37357,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove797)]⟩,
     ⟨(blockIndex 72), (blockIndex 113), ByShape.mark72, ByShape.mark113, ByShape.template79, [
       (EN.Certificate.SharedKeys.v27342,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove162),
       (EN.Certificate.SharedKeys.v37322,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove800)]⟩,
     ⟨(blockIndex 72), (blockIndex 114), ByShape.mark72, ByShape.mark114, ByShape.template79, [
       (EN.Certificate.SharedKeys.v27362,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove162),
       (EN.Certificate.SharedKeys.v37367,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove800)]⟩,
     ⟨(blockIndex 72), (blockIndex 115), ByShape.mark72, ByShape.mark115, ByShape.template79, [
       (EN.Certificate.SharedKeys.v27365,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove162),
       (EN.Certificate.SharedKeys.v37373,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove800)]⟩,
     ⟨(blockIndex 72), (blockIndex 116), ByShape.mark72, ByShape.mark116, ByShape.template79, [
       (EN.Certificate.SharedKeys.v27366,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove162),
       (EN.Certificate.SharedKeys.v37374,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove800)]⟩,
     ⟨(blockIndex 72), (blockIndex 117), ByShape.mark72, ByShape.mark117, ByShape.template79, [
       (EN.Certificate.SharedKeys.v27344,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove163),
       (EN.Certificate.SharedKeys.v37333,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove800)]⟩,
     ⟨(blockIndex 72), (blockIndex 118), ByShape.mark72, ByShape.mark118, ByShape.template79, [
       (EN.Certificate.SharedKeys.v27358,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove163),
       (EN.Certificate.SharedKeys.v37360,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove800)]⟩,
     ⟨(blockIndex 72), (blockIndex 119), ByShape.mark72, ByShape.mark119, ByShape.template79, [
       (EN.Certificate.SharedKeys.v27350,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove162),
       (EN.Certificate.SharedKeys.v37343,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove800)]⟩,
     ⟨(blockIndex 72), (blockIndex 120), ByShape.mark72, ByShape.mark120, ByShape.template79, [
       (EN.Certificate.SharedKeys.v27367,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove162),
       (EN.Certificate.SharedKeys.v37375,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove800)]⟩,
     ⟨(blockIndex 72), (blockIndex 121), ByShape.mark72, ByShape.mark121, ByShape.template79, [
       (EN.Certificate.SharedKeys.v27369,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove162),
       (EN.Certificate.SharedKeys.v37377,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove800)]⟩,
     ⟨(blockIndex 72), (blockIndex 122), ByShape.mark72, ByShape.mark122, ByShape.template80, [
       (EN.Certificate.SharedKeys.v29275,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove165),
       (EN.Certificate.SharedKeys.v37573,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove803)]⟩,
     ⟨(blockIndex 72), (blockIndex 123), ByShape.mark72, ByShape.mark123, ByShape.template80, [
       (EN.Certificate.SharedKeys.v29320,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove165),
       (EN.Certificate.SharedKeys.v37578,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove803)]⟩,
     ⟨(blockIndex 72), (blockIndex 124), ByShape.mark72, ByShape.mark124, ByShape.template80, [
       (EN.Certificate.SharedKeys.v29326,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove165),
       (EN.Certificate.SharedKeys.v37588,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove803)]⟩,
     ⟨(blockIndex 72), (blockIndex 125), ByShape.mark72, ByShape.mark125, ByShape.template80, [
       (EN.Certificate.SharedKeys.v29328,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove165),
       (EN.Certificate.SharedKeys.v37589,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove803)]⟩,
     ⟨(blockIndex 72), (blockIndex 126), ByShape.mark72, ByShape.mark126, ByShape.template80, [
       (EN.Certificate.SharedKeys.v29327,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove165),
       (EN.Certificate.SharedKeys.v37578,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove804)]⟩,
     ⟨(blockIndex 72), (blockIndex 127), ByShape.mark72, ByShape.mark127, ByShape.template80, [
       (EN.Certificate.SharedKeys.v29286,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove165),
       (EN.Certificate.SharedKeys.v37582,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove805)]⟩,
     ⟨(blockIndex 72), (blockIndex 128), ByShape.mark72, ByShape.mark128, ByShape.template80, [
       (EN.Certificate.SharedKeys.v29313,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove165),
       (EN.Certificate.SharedKeys.v37591,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove803)]⟩,
     ⟨(blockIndex 72), (blockIndex 129), ByShape.mark72, ByShape.mark129, ByShape.template80, [
       (EN.Certificate.SharedKeys.v29296,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove165),
       (EN.Certificate.SharedKeys.v37582,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove806)]⟩,
     ⟨(blockIndex 72), (blockIndex 130), ByShape.mark72, ByShape.mark130, ByShape.template80, [
       (EN.Certificate.SharedKeys.v29329,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove165),
       (EN.Certificate.SharedKeys.v37593,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove803)]⟩,
     ⟨(blockIndex 72), (blockIndex 131), ByShape.mark72, ByShape.mark131, ByShape.template80, [
       (EN.Certificate.SharedKeys.v29331,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove165),
       (EN.Certificate.SharedKeys.v37593,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove804)]⟩,
     ⟨(blockIndex 72), (blockIndex 132), ByShape.mark72, ByShape.mark132, ByShape.template81, [
       (EN.Certificate.SharedKeys.v28415,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove193),
       (EN.Certificate.SharedKeys.v38834,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove823)]⟩,
     ⟨(blockIndex 72), (blockIndex 133), ByShape.mark72, ByShape.mark133, ByShape.template81, [
       (EN.Certificate.SharedKeys.v28394,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove193),
       (EN.Certificate.SharedKeys.v38840,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove823)]⟩,
     ⟨(blockIndex 72), (blockIndex 134), ByShape.mark72, ByShape.mark134, ByShape.template81, [
       (EN.Certificate.SharedKeys.v28427,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove193),
       (EN.Certificate.SharedKeys.v38850,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove823)]⟩,
     ⟨(blockIndex 72), (blockIndex 135), ByShape.mark72, ByShape.mark135, ByShape.template81, [
       (EN.Certificate.SharedKeys.v28429,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove193),
       (EN.Certificate.SharedKeys.v38851,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove823)]⟩,
     ⟨(blockIndex 72), (blockIndex 136), ByShape.mark72, ByShape.mark136, ByShape.template81, [
       (EN.Certificate.SharedKeys.v28375,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove193),
       (EN.Certificate.SharedKeys.v38843,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove824)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives11296
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives11328


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 72), (blockIndex 137), ByShape.mark72, ByShape.mark137, ByShape.template81, [
      (EN.Certificate.SharedKeys.v28420,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove193),
      (EN.Certificate.SharedKeys.v38853,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove823)]⟩,
     ⟨(blockIndex 72), (blockIndex 138), ByShape.mark72, ByShape.mark138, ByShape.template81, [
       (EN.Certificate.SharedKeys.v28385,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove193),
       (EN.Certificate.SharedKeys.v38856,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove823)]⟩,
     ⟨(blockIndex 72), (blockIndex 139), ByShape.mark72, ByShape.mark139, ByShape.template81, [
       (EN.Certificate.SharedKeys.v28402,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove193),
       (EN.Certificate.SharedKeys.v38854,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove823)]⟩,
     ⟨(blockIndex 72), (blockIndex 140), ByShape.mark72, ByShape.mark140, ByShape.template81, [
       (EN.Certificate.SharedKeys.v28428,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove193),
       (EN.Certificate.SharedKeys.v38858,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove823)]⟩,
     ⟨(blockIndex 72), (blockIndex 141), ByShape.mark72, ByShape.mark141, ByShape.template82, [
       (EN.Certificate.SharedKeys.v31703,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove195),
       (EN.Certificate.SharedKeys.v39035,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove826)]⟩,
     ⟨(blockIndex 72), (blockIndex 142), ByShape.mark72, ByShape.mark142, ByShape.template82, [
       (EN.Certificate.SharedKeys.v31717,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove195),
       (EN.Certificate.SharedKeys.v39047,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove826)]⟩,
     ⟨(blockIndex 72), (blockIndex 143), ByShape.mark72, ByShape.mark143, ByShape.template82, [
       (EN.Certificate.SharedKeys.v31720,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove195),
       (EN.Certificate.SharedKeys.v39068,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove826)]⟩,
     ⟨(blockIndex 72), (blockIndex 144), ByShape.mark72, ByShape.mark144, ByShape.template82, [
       (EN.Certificate.SharedKeys.v31722,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove195),
       (EN.Certificate.SharedKeys.v39069,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove826)]⟩,
     ⟨(blockIndex 72), (blockIndex 145), ByShape.mark72, ByShape.mark145, ByShape.template82, [
       (EN.Certificate.SharedKeys.v31721,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove195),
       (EN.Certificate.SharedKeys.v39058,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove826)]⟩,
     ⟨(blockIndex 72), (blockIndex 146), ByShape.mark72, ByShape.mark146, ByShape.template82, [
       (EN.Certificate.SharedKeys.v31705,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove197),
       (EN.Certificate.SharedKeys.v39070,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove826)]⟩,
     ⟨(blockIndex 72), (blockIndex 147), ByShape.mark72, ByShape.mark147, ByShape.template82, [
       (EN.Certificate.SharedKeys.v31713,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove197),
       (EN.Certificate.SharedKeys.v39072,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove826)]⟩,
     ⟨(blockIndex 72), (blockIndex 148), ByShape.mark72, ByShape.mark148, ByShape.template82, [
       (EN.Certificate.SharedKeys.v31723,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove195),
       (EN.Certificate.SharedKeys.v39075,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove826)]⟩,
     ⟨(blockIndex 72), (blockIndex 149), ByShape.mark72, ByShape.mark149, ByShape.template82, [
       (EN.Certificate.SharedKeys.v31724,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove195),
       (EN.Certificate.SharedKeys.v39073,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove826)]⟩,
     ⟨(blockIndex 72), (blockIndex 150), ByShape.mark72, ByShape.mark150, ByShape.template82, [
       (EN.Certificate.SharedKeys.v31726,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove195),
       (EN.Certificate.SharedKeys.v39077,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove826)]⟩,
     ⟨(blockIndex 72), (blockIndex 151), ByShape.mark72, ByShape.mark151, ByShape.template83, [
       (EN.Certificate.SharedKeys.v29289,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove201),
       (EN.Certificate.SharedKeys.v39038,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove828)]⟩,
     ⟨(blockIndex 72), (blockIndex 152), ByShape.mark72, ByShape.mark152, ByShape.template83, [
       (EN.Certificate.SharedKeys.v29323,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove201),
       (EN.Certificate.SharedKeys.v39088,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove828)]⟩,
     ⟨(blockIndex 72), (blockIndex 153), ByShape.mark72, ByShape.mark153, ByShape.template83, [
       (EN.Certificate.SharedKeys.v29341,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove201),
       (EN.Certificate.SharedKeys.v39095,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove828)]⟩,
     ⟨(blockIndex 72), (blockIndex 154), ByShape.mark72, ByShape.mark154, ByShape.template83, [
       (EN.Certificate.SharedKeys.v29342,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove201),
       (EN.Certificate.SharedKeys.v39096,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove828)]⟩,
     ⟨(blockIndex 72), (blockIndex 155), ByShape.mark72, ByShape.mark155, ByShape.template83, [
       (EN.Certificate.SharedKeys.v29278,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove201),
       (EN.Certificate.SharedKeys.v39050,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove828)]⟩,
     ⟨(blockIndex 72), (blockIndex 156), ByShape.mark72, ByShape.mark156, ByShape.template83, [
       (EN.Certificate.SharedKeys.v29308,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove201),
       (EN.Certificate.SharedKeys.v39080,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove828)]⟩,
     ⟨(blockIndex 72), (blockIndex 157), ByShape.mark72, ByShape.mark157, ByShape.template83, [
       (EN.Certificate.SharedKeys.v29299,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove201),
       (EN.Certificate.SharedKeys.v39061,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove828)]⟩,
     ⟨(blockIndex 72), (blockIndex 158), ByShape.mark72, ByShape.mark158, ByShape.template83, [
       (EN.Certificate.SharedKeys.v29329,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove201),
       (EN.Certificate.SharedKeys.v39098,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove828)]⟩,
     ⟨(blockIndex 72), (blockIndex 159), ByShape.mark72, ByShape.mark159, ByShape.template83, [
       (EN.Certificate.SharedKeys.v29334,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove201),
       (EN.Certificate.SharedKeys.v39097,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove828)]⟩,
     ⟨(blockIndex 72), (blockIndex 160), ByShape.mark72, ByShape.mark160, ByShape.template83, [
       (EN.Certificate.SharedKeys.v29343,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove201),
       (EN.Certificate.SharedKeys.v39100,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove828)]⟩,
     ⟨(blockIndex 72), (blockIndex 161), ByShape.mark72, ByShape.mark161, ByShape.template84, [
       (EN.Certificate.SharedKeys.v31854,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove204),
       (EN.Certificate.SharedKeys.v39857,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove830)]⟩,
     ⟨(blockIndex 72), (blockIndex 162), ByShape.mark72, ByShape.mark162, ByShape.template84, [
       (EN.Certificate.SharedKeys.v31879,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove204),
       (EN.Certificate.SharedKeys.v39863,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove830)]⟩,
     ⟨(blockIndex 72), (blockIndex 163), ByShape.mark72, ByShape.mark163, ByShape.template84, [
       (EN.Certificate.SharedKeys.v31889,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove204),
       (EN.Certificate.SharedKeys.v39874,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove830)]⟩,
     ⟨(blockIndex 72), (blockIndex 164), ByShape.mark72, ByShape.mark164, ByShape.template84, [
       (EN.Certificate.SharedKeys.v31890,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove204),
       (EN.Certificate.SharedKeys.v39875,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove830)]⟩,
     ⟨(blockIndex 72), (blockIndex 165), ByShape.mark72, ByShape.mark165, ByShape.template84, [
       (EN.Certificate.SharedKeys.v31883,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove204),
       (EN.Certificate.SharedKeys.v39863,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove831)]⟩,
     ⟨(blockIndex 72), (blockIndex 166), ByShape.mark72, ByShape.mark166, ByShape.template84, [
       (EN.Certificate.SharedKeys.v31857,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove205),
       (EN.Certificate.SharedKeys.v39867,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove832)]⟩,
     ⟨(blockIndex 72), (blockIndex 167), ByShape.mark72, ByShape.mark167, ByShape.template84, [
       (EN.Certificate.SharedKeys.v31874,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove205),
       (EN.Certificate.SharedKeys.v39877,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove830)]⟩,
     ⟨(blockIndex 72), (blockIndex 168), ByShape.mark72, ByShape.mark168, ByShape.template84, [
       (EN.Certificate.SharedKeys.v31864,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove204),
       (EN.Certificate.SharedKeys.v39867,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove833)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives11328
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives11360


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 72), (blockIndex 169), ByShape.mark72, ByShape.mark169, ByShape.template84, [
      (EN.Certificate.SharedKeys.v31891,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove204),
      (EN.Certificate.SharedKeys.v39880,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove830)]⟩,
     ⟨(blockIndex 72), (blockIndex 170), ByShape.mark72, ByShape.mark170, ByShape.template84, [
       (EN.Certificate.SharedKeys.v31886,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove205),
       (EN.Certificate.SharedKeys.v39878,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove830)]⟩,
     ⟨(blockIndex 72), (blockIndex 171), ByShape.mark72, ByShape.mark171, ByShape.template84, [
       (EN.Certificate.SharedKeys.v31893,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove204),
       (EN.Certificate.SharedKeys.v39880,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove831)]⟩,
     ⟨(blockIndex 72), (blockIndex 172), ByShape.mark72, ByShape.mark172, ByShape.template85, [
       (EN.Certificate.SharedKeys.v10227,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove10)]⟩,
     ⟨(blockIndex 72), (blockIndex 173), ByShape.mark72, ByShape.mark173, ByShape.template86, [
       (EN.Certificate.SharedKeys.v26456,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove289),
       (EN.Certificate.SharedKeys.v37072,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove931)]⟩,
     ⟨(blockIndex 72), (blockIndex 174), ByShape.mark72, ByShape.mark174, ByShape.template85, [
       (EN.Certificate.SharedKeys.v10235,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove11)]⟩,
     ⟨(blockIndex 72), (blockIndex 175), ByShape.mark72, ByShape.mark175, ByShape.template86, [
       (EN.Certificate.SharedKeys.v26448,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove289),
       (EN.Certificate.SharedKeys.v37058,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove931)]⟩,
     ⟨(blockIndex 72), (blockIndex 176), ByShape.mark72, ByShape.mark176, ByShape.template85, [
       (EN.Certificate.SharedKeys.v10248,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove10)]⟩,
     ⟨(blockIndex 72), (blockIndex 177), ByShape.mark72, ByShape.mark177, ByShape.template86, [
       (EN.Certificate.SharedKeys.v26457,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove289),
       (EN.Certificate.SharedKeys.v37079,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove931)]⟩,
     ⟨(blockIndex 72), (blockIndex 178), ByShape.mark72, ByShape.mark178, ByShape.template85, [
       (EN.Certificate.SharedKeys.v10255,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove10)]⟩,
     ⟨(blockIndex 72), (blockIndex 179), ByShape.mark72, ByShape.mark179, ByShape.template86, [
       (EN.Certificate.SharedKeys.v26436,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove289),
       (EN.Certificate.SharedKeys.v37063,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove931)]⟩,
     ⟨(blockIndex 72), (blockIndex 180), ByShape.mark72, ByShape.mark180, ByShape.template85, [
       (EN.Certificate.SharedKeys.v10242,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 72), (blockIndex 181), ByShape.mark72, ByShape.mark181, ByShape.template86, [
       (EN.Certificate.SharedKeys.v26449,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove290),
       (EN.Certificate.SharedKeys.v37074,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove932)]⟩,
     ⟨(blockIndex 72), (blockIndex 182), ByShape.mark72, ByShape.mark182, ByShape.template85, [
       (EN.Certificate.SharedKeys.v10265,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove10)]⟩,
     ⟨(blockIndex 72), (blockIndex 183), ByShape.mark72, ByShape.mark183, ByShape.template86, [
       (EN.Certificate.SharedKeys.v26437,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove290),
       (EN.Certificate.SharedKeys.v37083,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove931)]⟩,
     ⟨(blockIndex 72), (blockIndex 184), ByShape.mark72, ByShape.mark184, ByShape.template85, [
       (EN.Certificate.SharedKeys.v10272,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove10)]⟩,
     ⟨(blockIndex 72), (blockIndex 185), ByShape.mark72, ByShape.mark185, ByShape.template86, [
       (EN.Certificate.SharedKeys.v26454,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove290),
       (EN.Certificate.SharedKeys.v37080,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove931)]⟩,
     ⟨(blockIndex 72), (blockIndex 186), ByShape.mark72, ByShape.mark186, ByShape.template86, [
       (EN.Certificate.SharedKeys.v26442,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove289),
       (EN.Certificate.SharedKeys.v37084,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove931)]⟩,
     ⟨(blockIndex 72), (blockIndex 187), ByShape.mark72, ByShape.mark187, ByShape.template87, [
       (EN.Certificate.SharedKeys.v28390,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove292),
       (EN.Certificate.SharedKeys.v37331,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove934)]⟩,
     ⟨(blockIndex 72), (blockIndex 188), ByShape.mark72, ByShape.mark188, ByShape.template87, [
       (EN.Certificate.SharedKeys.v28371,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove292),
       (EN.Certificate.SharedKeys.v37320,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove934)]⟩,
     ⟨(blockIndex 72), (blockIndex 189), ByShape.mark72, ByShape.mark189, ByShape.template87, [
       (EN.Certificate.SharedKeys.v28405,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove292),
       (EN.Certificate.SharedKeys.v37358,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove934)]⟩,
     ⟨(blockIndex 72), (blockIndex 190), ByShape.mark72, ByShape.mark190, ByShape.template87, [
       (EN.Certificate.SharedKeys.v28381,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove292),
       (EN.Certificate.SharedKeys.v37350,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove934)]⟩,
     ⟨(blockIndex 72), (blockIndex 191), ByShape.mark72, ByShape.mark191, ByShape.template87, [
       (EN.Certificate.SharedKeys.v28398,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove292),
       (EN.Certificate.SharedKeys.v37341,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove934)]⟩,
     ⟨(blockIndex 72), (blockIndex 192), ByShape.mark72, ByShape.mark192, ByShape.template87, [
       (EN.Certificate.SharedKeys.v28406,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove292),
       (EN.Certificate.SharedKeys.v37359,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove934)]⟩,
     ⟨(blockIndex 72), (blockIndex 193), ByShape.mark72, ByShape.mark193, ByShape.template87, [
       (EN.Certificate.SharedKeys.v28409,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove292),
       (EN.Certificate.SharedKeys.v37363,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove934)]⟩,
     ⟨(blockIndex 72), (blockIndex 194), ByShape.mark72, ByShape.mark194, ByShape.template87, [
       (EN.Certificate.SharedKeys.v28408,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove292),
       (EN.Certificate.SharedKeys.v37361,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove934)]⟩,
     ⟨(blockIndex 72), (blockIndex 195), ByShape.mark72, ByShape.mark195, ByShape.template87, [
       (EN.Certificate.SharedKeys.v28410,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove292),
       (EN.Certificate.SharedKeys.v37365,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove934)]⟩,
     ⟨(blockIndex 72), (blockIndex 196), ByShape.mark72, ByShape.mark196, ByShape.template88, [
       (EN.Certificate.SharedKeys.v28396,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove294),
       (EN.Certificate.SharedKeys.v38841,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove937)]⟩,
     ⟨(blockIndex 72), (blockIndex 197), ByShape.mark72, ByShape.mark197, ByShape.template88, [
       (EN.Certificate.SharedKeys.v28417,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove294),
       (EN.Certificate.SharedKeys.v38835,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove937)]⟩,
     ⟨(blockIndex 72), (blockIndex 198), ByShape.mark72, ByShape.mark198, ByShape.template88, [
       (EN.Certificate.SharedKeys.v28432,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove294),
       (EN.Certificate.SharedKeys.v38859,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove937)]⟩,
     ⟨(blockIndex 72), (blockIndex 199), ByShape.mark72, ByShape.mark199, ByShape.template88, [
       (EN.Certificate.SharedKeys.v28429,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove294),
       (EN.Certificate.SharedKeys.v38851,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove937)]⟩,
     ⟨(blockIndex 72), (blockIndex 200), ByShape.mark72, ByShape.mark200, ByShape.template88, [
       (EN.Certificate.SharedKeys.v28377,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove294),
       (EN.Certificate.SharedKeys.v38844,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove938)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives11360
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives11392


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 72), (blockIndex 201), ByShape.mark72, ByShape.mark201, ByShape.template88, [
      (EN.Certificate.SharedKeys.v28387,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove294),
      (EN.Certificate.SharedKeys.v38863,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove937)]⟩,
     ⟨(blockIndex 72), (blockIndex 202), ByShape.mark72, ByShape.mark202, ByShape.template88, [
       (EN.Certificate.SharedKeys.v28404,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove294),
       (EN.Certificate.SharedKeys.v38861,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove937)]⟩,
     ⟨(blockIndex 72), (blockIndex 203), ByShape.mark72, ByShape.mark203, ByShape.template88, [
       (EN.Certificate.SharedKeys.v28422,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove294),
       (EN.Certificate.SharedKeys.v38860,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove937)]⟩,
     ⟨(blockIndex 72), (blockIndex 204), ByShape.mark72, ByShape.mark204, ByShape.template88, [
       (EN.Certificate.SharedKeys.v28431,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove294),
       (EN.Certificate.SharedKeys.v38865,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove937)]⟩,
     ⟨(blockIndex 72), (blockIndex 205), ByShape.mark72, ByShape.mark205, ByShape.template89, [
       (EN.Certificate.SharedKeys.v31718,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove296),
       (EN.Certificate.SharedKeys.v39048,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove940)]⟩,
     ⟨(blockIndex 72), (blockIndex 206), ByShape.mark72, ByShape.mark206, ByShape.template89, [
       (EN.Certificate.SharedKeys.v31704,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove296),
       (EN.Certificate.SharedKeys.v39036,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove940)]⟩,
     ⟨(blockIndex 72), (blockIndex 207), ByShape.mark72, ByShape.mark207, ByShape.template89, [
       (EN.Certificate.SharedKeys.v31727,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove296),
       (EN.Certificate.SharedKeys.v39078,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove940)]⟩,
     ⟨(blockIndex 72), (blockIndex 208), ByShape.mark72, ByShape.mark208, ByShape.template89, [
       (EN.Certificate.SharedKeys.v31722,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove296),
       (EN.Certificate.SharedKeys.v39069,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove940)]⟩,
     ⟨(blockIndex 72), (blockIndex 209), ByShape.mark72, ByShape.mark209, ByShape.template89, [
       (EN.Certificate.SharedKeys.v31722,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove297),
       (EN.Certificate.SharedKeys.v39059,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove940)]⟩,
     ⟨(blockIndex 72), (blockIndex 210), ByShape.mark72, ByShape.mark210, ByShape.template89, [
       (EN.Certificate.SharedKeys.v31706,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove298),
       (EN.Certificate.SharedKeys.v39079,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove940)]⟩,
     ⟨(blockIndex 72), (blockIndex 211), ByShape.mark72, ByShape.mark211, ByShape.template89, [
       (EN.Certificate.SharedKeys.v31725,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove298),
       (EN.Certificate.SharedKeys.v39084,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove940)]⟩,
     ⟨(blockIndex 72), (blockIndex 212), ByShape.mark72, ByShape.mark212, ByShape.template89, [
       (EN.Certificate.SharedKeys.v31725,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove299),
       (EN.Certificate.SharedKeys.v39082,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove940)]⟩,
     ⟨(blockIndex 72), (blockIndex 213), ByShape.mark72, ByShape.mark213, ByShape.template89, [
       (EN.Certificate.SharedKeys.v31714,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove298),
       (EN.Certificate.SharedKeys.v39081,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove940)]⟩,
     ⟨(blockIndex 72), (blockIndex 214), ByShape.mark72, ByShape.mark214, ByShape.template89, [
       (EN.Certificate.SharedKeys.v31729,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove296),
       (EN.Certificate.SharedKeys.v39086,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove940)]⟩,
     ⟨(blockIndex 72), (blockIndex 215), ByShape.mark72, ByShape.mark215, ByShape.template90, [
       (EN.Certificate.SharedKeys.v27363,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove318),
       (EN.Certificate.SharedKeys.v37368,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove965)]⟩,
     ⟨(blockIndex 72), (blockIndex 216), ByShape.mark72, ByShape.mark216, ByShape.template90, [
       (EN.Certificate.SharedKeys.v27343,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove318),
       (EN.Certificate.SharedKeys.v37323,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove965)]⟩,
     ⟨(blockIndex 72), (blockIndex 217), ByShape.mark72, ByShape.mark217, ByShape.template90, [
       (EN.Certificate.SharedKeys.v27370,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove318),
       (EN.Certificate.SharedKeys.v37379,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove965)]⟩,
     ⟨(blockIndex 72), (blockIndex 218), ByShape.mark72, ByShape.mark218, ByShape.template90, [
       (EN.Certificate.SharedKeys.v27366,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove318),
       (EN.Certificate.SharedKeys.v37374,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove965)]⟩,
     ⟨(blockIndex 72), (blockIndex 219), ByShape.mark72, ByShape.mark219, ByShape.template90, [
       (EN.Certificate.SharedKeys.v27345,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove319),
       (EN.Certificate.SharedKeys.v37334,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove965)]⟩,
     ⟨(blockIndex 72), (blockIndex 220), ByShape.mark72, ByShape.mark220, ByShape.template90, [
       (EN.Certificate.SharedKeys.v27368,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove319),
       (EN.Certificate.SharedKeys.v37380,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove965)]⟩,
     ⟨(blockIndex 72), (blockIndex 221), ByShape.mark72, ByShape.mark221, ByShape.template90, [
       (EN.Certificate.SharedKeys.v27359,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove319),
       (EN.Certificate.SharedKeys.v37361,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove965)]⟩,
     ⟨(blockIndex 72), (blockIndex 222), ByShape.mark72, ByShape.mark222, ByShape.template90, [
       (EN.Certificate.SharedKeys.v27351,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove318),
       (EN.Certificate.SharedKeys.v37344,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove965)]⟩,
     ⟨(blockIndex 72), (blockIndex 223), ByShape.mark72, ByShape.mark223, ByShape.template90, [
       (EN.Certificate.SharedKeys.v27372,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove318),
       (EN.Certificate.SharedKeys.v37382,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove965)]⟩,
     ⟨(blockIndex 72), (blockIndex 224), ByShape.mark72, ByShape.mark224, ByShape.template91, [
       (EN.Certificate.SharedKeys.v29322,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove321),
       (EN.Certificate.SharedKeys.v37579,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove968)]⟩,
     ⟨(blockIndex 72), (blockIndex 225), ByShape.mark72, ByShape.mark225, ByShape.template91, [
       (EN.Certificate.SharedKeys.v29277,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove321),
       (EN.Certificate.SharedKeys.v37574,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove968)]⟩,
     ⟨(blockIndex 72), (blockIndex 226), ByShape.mark72, ByShape.mark226, ByShape.template91, [
       (EN.Certificate.SharedKeys.v29337,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove321),
       (EN.Certificate.SharedKeys.v37594,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove968)]⟩,
     ⟨(blockIndex 72), (blockIndex 227), ByShape.mark72, ByShape.mark227, ByShape.template91, [
       (EN.Certificate.SharedKeys.v29328,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove321),
       (EN.Certificate.SharedKeys.v37589,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove968)]⟩,
     ⟨(blockIndex 72), (blockIndex 228), ByShape.mark72, ByShape.mark228, ByShape.template91, [
       (EN.Certificate.SharedKeys.v29333,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove321),
       (EN.Certificate.SharedKeys.v37579,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove969)]⟩,
     ⟨(blockIndex 72), (blockIndex 229), ByShape.mark72, ByShape.mark229, ByShape.template91, [
       (EN.Certificate.SharedKeys.v29288,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove321),
       (EN.Certificate.SharedKeys.v37583,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove970)]⟩,
     ⟨(blockIndex 72), (blockIndex 230), ByShape.mark72, ByShape.mark230, ByShape.template91, [
       (EN.Certificate.SharedKeys.v29338,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove321),
       (EN.Certificate.SharedKeys.v37597,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove968)]⟩,
     ⟨(blockIndex 72), (blockIndex 231), ByShape.mark72, ByShape.mark231, ByShape.template91, [
       (EN.Certificate.SharedKeys.v29315,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove321),
       (EN.Certificate.SharedKeys.v37595,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove968)]⟩,
     ⟨(blockIndex 72), (blockIndex 232), ByShape.mark72, ByShape.mark232, ByShape.template91, [
       (EN.Certificate.SharedKeys.v29298,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove321),
       (EN.Certificate.SharedKeys.v37583,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove971)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives11392
end
end

section
section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives11424


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 72), (blockIndex 233), ByShape.mark72, ByShape.mark233, ByShape.template91, [
      (EN.Certificate.SharedKeys.v29340,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove321),
      (EN.Certificate.SharedKeys.v37597,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove969)]⟩,
     ⟨(blockIndex 72), (blockIndex 234), ByShape.mark72, ByShape.mark234, ByShape.template92, [
       (EN.Certificate.SharedKeys.v29324,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v39089,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove974)]⟩,
     ⟨(blockIndex 72), (blockIndex 235), ByShape.mark72, ByShape.mark235, ByShape.template92, [
       (EN.Certificate.SharedKeys.v29290,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v39039,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove974)]⟩,
     ⟨(blockIndex 72), (blockIndex 236), ByShape.mark72, ByShape.mark236, ByShape.template92, [
       (EN.Certificate.SharedKeys.v29344,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v39102,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove974)]⟩,
     ⟨(blockIndex 72), (blockIndex 237), ByShape.mark72, ByShape.mark237, ByShape.template92, [
       (EN.Certificate.SharedKeys.v29342,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v39096,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove974)]⟩,
     ⟨(blockIndex 72), (blockIndex 238), ByShape.mark72, ByShape.mark238, ByShape.template92, [
       (EN.Certificate.SharedKeys.v29279,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v39051,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove974)]⟩,
     ⟨(blockIndex 72), (blockIndex 239), ByShape.mark72, ByShape.mark239, ByShape.template92, [
       (EN.Certificate.SharedKeys.v29330,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v39104,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove974)]⟩,
     ⟨(blockIndex 72), (blockIndex 240), ByShape.mark72, ByShape.mark240, ByShape.template92, [
       (EN.Certificate.SharedKeys.v29335,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v39103,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove974)]⟩,
     ⟨(blockIndex 72), (blockIndex 241), ByShape.mark72, ByShape.mark241, ByShape.template92, [
       (EN.Certificate.SharedKeys.v29309,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v39081,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove974)]⟩,
     ⟨(blockIndex 72), (blockIndex 242), ByShape.mark72, ByShape.mark242, ByShape.template92, [
       (EN.Certificate.SharedKeys.v29300,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v39062,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove974)]⟩,
     ⟨(blockIndex 72), (blockIndex 243), ByShape.mark72, ByShape.mark243, ByShape.template92, [
       (EN.Certificate.SharedKeys.v29345,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v39106,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove974)]⟩,
     ⟨(blockIndex 72), (blockIndex 244), ByShape.mark72, ByShape.mark244, ByShape.template93, [
       (EN.Certificate.SharedKeys.v31880,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove326),
       (EN.Certificate.SharedKeys.v39864,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove976)]⟩,
     ⟨(blockIndex 72), (blockIndex 245), ByShape.mark72, ByShape.mark245, ByShape.template93, [
       (EN.Certificate.SharedKeys.v31855,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove326),
       (EN.Certificate.SharedKeys.v39858,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove976)]⟩,
     ⟨(blockIndex 72), (blockIndex 246), ByShape.mark72, ByShape.mark246, ByShape.template93, [
       (EN.Certificate.SharedKeys.v31894,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove326),
       (EN.Certificate.SharedKeys.v39881,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove976)]⟩,
     ⟨(blockIndex 72), (blockIndex 247), ByShape.mark72, ByShape.mark247, ByShape.template93, [
       (EN.Certificate.SharedKeys.v31890,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove326),
       (EN.Certificate.SharedKeys.v39875,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove976)]⟩,
     ⟨(blockIndex 72), (blockIndex 248), ByShape.mark72, ByShape.mark248, ByShape.template93, [
       (EN.Certificate.SharedKeys.v31884,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove326),
       (EN.Certificate.SharedKeys.v39864,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove977)]⟩,
     ⟨(blockIndex 72), (blockIndex 249), ByShape.mark72, ByShape.mark249, ByShape.template93, [
       (EN.Certificate.SharedKeys.v31858,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove327),
       (EN.Certificate.SharedKeys.v39868,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove978)]⟩,
     ⟨(blockIndex 72), (blockIndex 250), ByShape.mark72, ByShape.mark250, ByShape.template93, [
       (EN.Certificate.SharedKeys.v31892,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove327),
       (EN.Certificate.SharedKeys.v39885,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove976)]⟩,
     ⟨(blockIndex 72), (blockIndex 251), ByShape.mark72, ByShape.mark251, ByShape.template93, [
       (EN.Certificate.SharedKeys.v31887,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove327),
       (EN.Certificate.SharedKeys.v39883,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove976)]⟩,
     ⟨(blockIndex 72), (blockIndex 252), ByShape.mark72, ByShape.mark252, ByShape.template93, [
       (EN.Certificate.SharedKeys.v31875,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove327),
       (EN.Certificate.SharedKeys.v39882,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove976)]⟩,
     ⟨(blockIndex 72), (blockIndex 253), ByShape.mark72, ByShape.mark253, ByShape.template93, [
       (EN.Certificate.SharedKeys.v31865,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove326),
       (EN.Certificate.SharedKeys.v39868,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove979)]⟩,
     ⟨(blockIndex 72), (blockIndex 254), ByShape.mark72, ByShape.mark254, ByShape.template93, [
       (EN.Certificate.SharedKeys.v31896,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove326),
       (EN.Certificate.SharedKeys.v39885,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove977)]⟩,
     ⟨(blockIndex 72), (blockIndex 255), ByShape.mark72, ByShape.mark255, ByShape.template94, [
       (EN.Certificate.SharedKeys.v37075,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove478),
       (EN.Certificate.SharedKeys.v41916,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1138)]⟩,
     ⟨(blockIndex 72), (blockIndex 256), ByShape.mark72, ByShape.mark256, ByShape.template94, [
       (EN.Certificate.SharedKeys.v37077,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove479),
       (EN.Certificate.SharedKeys.v41917,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1139)]⟩,
     ⟨(blockIndex 72), (blockIndex 257), ByShape.mark72, ByShape.mark257, ByShape.template94, [
       (EN.Certificate.SharedKeys.v37085,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove478),
       (EN.Certificate.SharedKeys.v41919,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1138)]⟩,
     ⟨(blockIndex 72), (blockIndex 258), ByShape.mark72, ByShape.mark258, ByShape.template94, [
       (EN.Certificate.SharedKeys.v37087,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove478),
       (EN.Certificate.SharedKeys.v41920,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1138)]⟩,
     ⟨(blockIndex 72), (blockIndex 259), ByShape.mark72, ByShape.mark259, ByShape.template94, [
       (EN.Certificate.SharedKeys.v37059,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove478),
       (EN.Certificate.SharedKeys.v41918,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1142)]⟩,
     ⟨(blockIndex 72), (blockIndex 260), ByShape.mark72, ByShape.mark260, ByShape.template94, [
       (EN.Certificate.SharedKeys.v37067,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove478),
       (EN.Certificate.SharedKeys.v41922,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1138)]⟩,
     ⟨(blockIndex 72), (blockIndex 261), ByShape.mark72, ByShape.mark261, ByShape.template94, [
       (EN.Certificate.SharedKeys.v37069,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove479),
       (EN.Certificate.SharedKeys.v41923,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1138)]⟩,
     ⟨(blockIndex 72), (blockIndex 262), ByShape.mark72, ByShape.mark262, ByShape.template94, [
       (EN.Certificate.SharedKeys.v37086,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove478),
       (EN.Certificate.SharedKeys.v41912,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1140)]⟩,
     ⟨(blockIndex 72), (blockIndex 263), ByShape.mark72, ByShape.mark263, ByShape.template94, [
       (EN.Certificate.SharedKeys.v37088,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove478),
       (EN.Certificate.SharedKeys.v41913,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1141)]⟩,
     ⟨(blockIndex 72), (blockIndex 264), ByShape.mark72, ByShape.mark264, ByShape.template95, [
       (EN.Certificate.SharedKeys.v38846,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove482),
       (EN.Certificate.SharedKeys.v41952,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1146)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives11424
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives11456


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 72), (blockIndex 265), ByShape.mark72, ByShape.mark265, ByShape.template95, [
      (EN.Certificate.SharedKeys.v38847,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove483),
      (EN.Certificate.SharedKeys.v41953,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1147)]⟩,
     ⟨(blockIndex 72), (blockIndex 266), ByShape.mark72, ByShape.mark266, ByShape.template95, [
       (EN.Certificate.SharedKeys.v38869,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove482),
       (EN.Certificate.SharedKeys.v41959,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1146)]⟩,
     ⟨(blockIndex 72), (blockIndex 267), ByShape.mark72, ByShape.mark267, ByShape.template95, [
       (EN.Certificate.SharedKeys.v38870,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove482),
       (EN.Certificate.SharedKeys.v41960,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1146)]⟩,
     ⟨(blockIndex 72), (blockIndex 268), ByShape.mark72, ByShape.mark268, ByShape.template95, [
       (EN.Certificate.SharedKeys.v38867,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove482),
       (EN.Certificate.SharedKeys.v41928,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1146)]⟩,
     ⟨(blockIndex 72), (blockIndex 269), ByShape.mark72, ByShape.mark269, ByShape.template95, [
       (EN.Certificate.SharedKeys.v38837,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove482),
       (EN.Certificate.SharedKeys.v41961,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1146)]⟩,
     ⟨(blockIndex 72), (blockIndex 270), ByShape.mark72, ByShape.mark270, ByShape.template95, [
       (EN.Certificate.SharedKeys.v38855,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove482),
       (EN.Certificate.SharedKeys.v41963,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1146)]⟩,
     ⟨(blockIndex 72), (blockIndex 271), ByShape.mark72, ByShape.mark271, ByShape.template95, [
       (EN.Certificate.SharedKeys.v38856,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove483),
       (EN.Certificate.SharedKeys.v41965,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1146)]⟩,
     ⟨(blockIndex 72), (blockIndex 272), ByShape.mark72, ByShape.mark272, ByShape.template95, [
       (EN.Certificate.SharedKeys.v38871,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove482),
       (EN.Certificate.SharedKeys.v41943,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1146)]⟩,
     ⟨(blockIndex 72), (blockIndex 273), ByShape.mark72, ByShape.mark273, ByShape.template95, [
       (EN.Certificate.SharedKeys.v38872,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove482),
       (EN.Certificate.SharedKeys.v41944,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1147)]⟩,
     ⟨(blockIndex 72), (blockIndex 274), ByShape.mark72, ByShape.mark274, ByShape.template96, [
       (EN.Certificate.SharedKeys.v37335,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove486),
       (EN.Certificate.SharedKeys.v41955,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1150)]⟩,
     ⟨(blockIndex 72), (blockIndex 275), ByShape.mark72, ByShape.mark275, ByShape.template96, [
       (EN.Certificate.SharedKeys.v37369,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove486),
       (EN.Certificate.SharedKeys.v41967,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1150)]⟩,
     ⟨(blockIndex 72), (blockIndex 276), ByShape.mark72, ByShape.mark276, ByShape.template96, [
       (EN.Certificate.SharedKeys.v37384,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove486),
       (EN.Certificate.SharedKeys.v41969,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1150)]⟩,
     ⟨(blockIndex 72), (blockIndex 277), ByShape.mark72, ByShape.mark277, ByShape.template96, [
       (EN.Certificate.SharedKeys.v37385,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove486),
       (EN.Certificate.SharedKeys.v41970,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1150)]⟩,
     ⟨(blockIndex 72), (blockIndex 278), ByShape.mark72, ByShape.mark278, ByShape.template96, [
       (EN.Certificate.SharedKeys.v37324,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove486),
       (EN.Certificate.SharedKeys.v41957,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1151)]⟩,
     ⟨(blockIndex 72), (blockIndex 279), ByShape.mark72, ByShape.mark279, ByShape.template96, [
       (EN.Certificate.SharedKeys.v37354,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove486),
       (EN.Certificate.SharedKeys.v41964,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1151)]⟩,
     ⟨(blockIndex 72), (blockIndex 280), ByShape.mark72, ByShape.mark280, ByShape.template96, [
       (EN.Certificate.SharedKeys.v37345,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove486),
       (EN.Certificate.SharedKeys.v41930,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1150)]⟩,
     ⟨(blockIndex 72), (blockIndex 281), ByShape.mark72, ByShape.mark281, ByShape.template96, [
       (EN.Certificate.SharedKeys.v37375,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove486),
       (EN.Certificate.SharedKeys.v41971,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1150)]⟩,
     ⟨(blockIndex 72), (blockIndex 282), ByShape.mark72, ByShape.mark282, ByShape.template96, [
       (EN.Certificate.SharedKeys.v37386,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove486),
       (EN.Certificate.SharedKeys.v41937,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1150)]⟩,
     ⟨(blockIndex 72), (blockIndex 283), ByShape.mark72, ByShape.mark283, ByShape.template96, [
       (EN.Certificate.SharedKeys.v37387,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove486),
       (EN.Certificate.SharedKeys.v41948,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1151)]⟩,
     ⟨(blockIndex 72), (blockIndex 284), ByShape.mark72, ByShape.mark284, ByShape.template97, [
       (EN.Certificate.SharedKeys.v39053,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove488),
       (EN.Certificate.SharedKeys.v42009,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1153)]⟩,
     ⟨(blockIndex 72), (blockIndex 285), ByShape.mark72, ByShape.mark285, ByShape.template97, [
       (EN.Certificate.SharedKeys.v39091,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove488),
       (EN.Certificate.SharedKeys.v42013,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1153)]⟩,
     ⟨(blockIndex 72), (blockIndex 286), ByShape.mark72, ByShape.mark286, ByShape.template97, [
       (EN.Certificate.SharedKeys.v39113,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove488),
       (EN.Certificate.SharedKeys.v42020,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1153)]⟩,
     ⟨(blockIndex 72), (blockIndex 287), ByShape.mark72, ByShape.mark287, ByShape.template97, [
       (EN.Certificate.SharedKeys.v39114,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove488),
       (EN.Certificate.SharedKeys.v42021,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1153)]⟩,
     ⟨(blockIndex 72), (blockIndex 288), ByShape.mark72, ByShape.mark288, ByShape.template97, [
       (EN.Certificate.SharedKeys.v39109,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove488),
       (EN.Certificate.SharedKeys.v41982,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1153)]⟩,
     ⟨(blockIndex 72), (blockIndex 289), ByShape.mark72, ByShape.mark289, ByShape.template97, [
       (EN.Certificate.SharedKeys.v39041,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove488),
       (EN.Certificate.SharedKeys.v42016,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1154)]⟩,
     ⟨(blockIndex 72), (blockIndex 290), ByShape.mark72, ByShape.mark290, ByShape.template97, [
       (EN.Certificate.SharedKeys.v39074,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove488),
       (EN.Certificate.SharedKeys.v42023,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1153)]⟩,
     ⟨(blockIndex 72), (blockIndex 291), ByShape.mark72, ByShape.mark291, ByShape.template97, [
       (EN.Certificate.SharedKeys.v39064,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove488),
       (EN.Certificate.SharedKeys.v41985,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1154)]⟩,
     ⟨(blockIndex 72), (blockIndex 292), ByShape.mark72, ByShape.mark292, ByShape.template97, [
       (EN.Certificate.SharedKeys.v39098,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove488),
       (EN.Certificate.SharedKeys.v42025,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1153)]⟩,
     ⟨(blockIndex 72), (blockIndex 293), ByShape.mark72, ByShape.mark293, ByShape.template97, [
       (EN.Certificate.SharedKeys.v39115,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove488),
       (EN.Certificate.SharedKeys.v41997,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1154)]⟩,
     ⟨(blockIndex 72), (blockIndex 294), ByShape.mark72, ByShape.mark294, ByShape.template97, [
       (EN.Certificate.SharedKeys.v39116,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove488),
       (EN.Certificate.SharedKeys.v42004,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1153)]⟩,
     ⟨(blockIndex 72), (blockIndex 295), ByShape.mark72, ByShape.mark295, ByShape.template98, [
       (EN.Certificate.SharedKeys.v37370,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove508),
       (EN.Certificate.SharedKeys.v41968,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1182)]⟩,
     ⟨(blockIndex 72), (blockIndex 296), ByShape.mark72, ByShape.mark296, ByShape.template98, [
       (EN.Certificate.SharedKeys.v37336,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove508),
       (EN.Certificate.SharedKeys.v41956,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1182)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives11456
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives11488


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 72), (blockIndex 297), ByShape.mark72, ByShape.mark297, ByShape.template98, [
      (EN.Certificate.SharedKeys.v37388,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove508),
      (EN.Certificate.SharedKeys.v41973,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1182)]⟩,
     ⟨(blockIndex 72), (blockIndex 298), ByShape.mark72, ByShape.mark298, ByShape.template98, [
       (EN.Certificate.SharedKeys.v37385,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove508),
       (EN.Certificate.SharedKeys.v41970,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1182)]⟩,
     ⟨(blockIndex 72), (blockIndex 299), ByShape.mark72, ByShape.mark299, ByShape.template98, [
       (EN.Certificate.SharedKeys.v37325,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove508),
       (EN.Certificate.SharedKeys.v41958,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1183)]⟩,
     ⟨(blockIndex 72), (blockIndex 300), ByShape.mark72, ByShape.mark300, ByShape.template98, [
       (EN.Certificate.SharedKeys.v37376,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove508),
       (EN.Certificate.SharedKeys.v41972,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1183)]⟩,
     ⟨(blockIndex 72), (blockIndex 301), ByShape.mark72, ByShape.mark301, ByShape.template98, [
       (EN.Certificate.SharedKeys.v37355,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove508),
       (EN.Certificate.SharedKeys.v41965,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1183)]⟩,
     ⟨(blockIndex 72), (blockIndex 302), ByShape.mark72, ByShape.mark302, ByShape.template98, [
       (EN.Certificate.SharedKeys.v37346,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove508),
       (EN.Certificate.SharedKeys.v41931,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1182)]⟩,
     ⟨(blockIndex 72), (blockIndex 303), ByShape.mark72, ByShape.mark303, ByShape.template98, [
       (EN.Certificate.SharedKeys.v37390,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove508),
       (EN.Certificate.SharedKeys.v41949,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1183)]⟩,
     ⟨(blockIndex 72), (blockIndex 304), ByShape.mark72, ByShape.mark304, ByShape.template98, [
       (EN.Certificate.SharedKeys.v37389,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove508),
       (EN.Certificate.SharedKeys.v41938,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1182)]⟩,
     ⟨(blockIndex 72), (blockIndex 305), ByShape.mark72, ByShape.mark305, ByShape.template99, [
       (EN.Certificate.SharedKeys.v39092,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove510),
       (EN.Certificate.SharedKeys.v42014,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1185)]⟩,
     ⟨(blockIndex 72), (blockIndex 306), ByShape.mark72, ByShape.mark306, ByShape.template99, [
       (EN.Certificate.SharedKeys.v39054,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove510),
       (EN.Certificate.SharedKeys.v42010,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1185)]⟩,
     ⟨(blockIndex 72), (blockIndex 307), ByShape.mark72, ByShape.mark307, ByShape.template99, [
       (EN.Certificate.SharedKeys.v39117,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove510),
       (EN.Certificate.SharedKeys.v42026,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1185)]⟩,
     ⟨(blockIndex 72), (blockIndex 308), ByShape.mark72, ByShape.mark308, ByShape.template99, [
       (EN.Certificate.SharedKeys.v39114,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove510),
       (EN.Certificate.SharedKeys.v42021,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1185)]⟩,
     ⟨(blockIndex 72), (blockIndex 309), ByShape.mark72, ByShape.mark309, ByShape.template99, [
       (EN.Certificate.SharedKeys.v39110,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove510),
       (EN.Certificate.SharedKeys.v41983,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1185)]⟩,
     ⟨(blockIndex 72), (blockIndex 310), ByShape.mark72, ByShape.mark310, ByShape.template99, [
       (EN.Certificate.SharedKeys.v39042,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove510),
       (EN.Certificate.SharedKeys.v42017,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1186)]⟩,
     ⟨(blockIndex 72), (blockIndex 311), ByShape.mark72, ByShape.mark311, ByShape.template99, [
       (EN.Certificate.SharedKeys.v39099,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove510),
       (EN.Certificate.SharedKeys.v42029,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1185)]⟩,
     ⟨(blockIndex 72), (blockIndex 312), ByShape.mark72, ByShape.mark312, ByShape.template99, [
       (EN.Certificate.SharedKeys.v39075,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove510),
       (EN.Certificate.SharedKeys.v42027,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1185)]⟩,
     ⟨(blockIndex 72), (blockIndex 313), ByShape.mark72, ByShape.mark313, ByShape.template99, [
       (EN.Certificate.SharedKeys.v39065,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove510),
       (EN.Certificate.SharedKeys.v41986,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1186)]⟩,
     ⟨(blockIndex 72), (blockIndex 314), ByShape.mark72, ByShape.mark314, ByShape.template99, [
       (EN.Certificate.SharedKeys.v39119,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove510),
       (EN.Certificate.SharedKeys.v42005,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1185)]⟩,
     ⟨(blockIndex 72), (blockIndex 315), ByShape.mark72, ByShape.mark315, ByShape.template99, [
       (EN.Certificate.SharedKeys.v39118,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove510),
       (EN.Certificate.SharedKeys.v41998,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1186)]⟩,
     ⟨(blockIndex 72), (blockIndex 316), ByShape.mark72, ByShape.mark316, ByShape.template100, [
       (EN.Certificate.SharedKeys.v37584,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove513),
       (EN.Certificate.SharedKeys.v42018,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1188)]⟩,
     ⟨(blockIndex 72), (blockIndex 317), ByShape.mark72, ByShape.mark317, ByShape.template100, [
       (EN.Certificate.SharedKeys.v37585,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove514),
       (EN.Certificate.SharedKeys.v42019,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1189)]⟩,
     ⟨(blockIndex 72), (blockIndex 318), ByShape.mark72, ByShape.mark318, ByShape.template100, [
       (EN.Certificate.SharedKeys.v37598,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove513),
       (EN.Certificate.SharedKeys.v42030,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1188)]⟩,
     ⟨(blockIndex 72), (blockIndex 319), ByShape.mark72, ByShape.mark319, ByShape.template100, [
       (EN.Certificate.SharedKeys.v37599,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove513),
       (EN.Certificate.SharedKeys.v42031,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1188)]⟩,
     ⟨(blockIndex 72), (blockIndex 320), ByShape.mark72, ByShape.mark320, ByShape.template100, [
       (EN.Certificate.SharedKeys.v37575,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove513),
       (EN.Certificate.SharedKeys.v42011,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1188)]⟩,
     ⟨(blockIndex 72), (blockIndex 321), ByShape.mark72, ByShape.mark321, ByShape.template100, [
       (EN.Certificate.SharedKeys.v37592,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove513),
       (EN.Certificate.SharedKeys.v42024,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1188)]⟩,
     ⟨(blockIndex 72), (blockIndex 322), ByShape.mark72, ByShape.mark322, ByShape.template100, [
       (EN.Certificate.SharedKeys.v37586,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove515),
       (EN.Certificate.SharedKeys.v41987,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1188)]⟩,
     ⟨(blockIndex 72), (blockIndex 323), ByShape.mark72, ByShape.mark323, ByShape.template100, [
       (EN.Certificate.SharedKeys.v37593,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove514),
       (EN.Certificate.SharedKeys.v42025,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1189)]⟩,
     ⟨(blockIndex 72), (blockIndex 324), ByShape.mark72, ByShape.mark324, ByShape.template100, [
       (EN.Certificate.SharedKeys.v37587,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove516),
       (EN.Certificate.SharedKeys.v41988,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1189)]⟩,
     ⟨(blockIndex 72), (blockIndex 325), ByShape.mark72, ByShape.mark325, ByShape.template100, [
       (EN.Certificate.SharedKeys.v37600,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove513),
       (EN.Certificate.SharedKeys.v41999,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1188)]⟩,
     ⟨(blockIndex 72), (blockIndex 326), ByShape.mark72, ByShape.mark326, ByShape.template100, [
       (EN.Certificate.SharedKeys.v37601,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove513),
       (EN.Certificate.SharedKeys.v42000,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1189)]⟩,
     ⟨(blockIndex 72), (blockIndex 327), ByShape.mark72, ByShape.mark327, ByShape.template101, [
       (EN.Certificate.SharedKeys.v39870,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove519),
       (EN.Certificate.SharedKeys.v42050,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1194)]⟩,
     ⟨(blockIndex 72), (blockIndex 328), ByShape.mark72, ByShape.mark328, ByShape.template101, [
       (EN.Certificate.SharedKeys.v39871,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove520),
       (EN.Certificate.SharedKeys.v42051,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1195)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives11488
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives1152


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 5), (blockIndex 307), ByShape.mark5, ByShape.mark307, ByShape.template34, [
      (EN.Certificate.SharedKeys.v15040,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 5), (blockIndex 308), ByShape.mark5, ByShape.mark308, ByShape.template34, [
       (EN.Certificate.SharedKeys.v15009,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 5), (blockIndex 309), ByShape.mark5, ByShape.mark309, ByShape.template34, [
       (EN.Certificate.SharedKeys.v14948,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove64)]⟩,
     ⟨(blockIndex 5), (blockIndex 310), ByShape.mark5, ByShape.mark310, ByShape.template34, [
       (EN.Certificate.SharedKeys.v15095,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 5), (blockIndex 311), ByShape.mark5, ByShape.mark311, ByShape.template34, [
       (EN.Certificate.SharedKeys.v15121,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 5), (blockIndex 312), ByShape.mark5, ByShape.mark312, ByShape.template34, [
       (EN.Certificate.SharedKeys.v15114,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 5), (blockIndex 313), ByShape.mark5, ByShape.mark313, ByShape.template34, [
       (EN.Certificate.SharedKeys.v15064,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 5), (blockIndex 314), ByShape.mark5, ByShape.mark314, ByShape.template34, [
       (EN.Certificate.SharedKeys.v15114,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove64)]⟩,
     ⟨(blockIndex 5), (blockIndex 315), ByShape.mark5, ByShape.mark315, ByShape.template34, [
       (EN.Certificate.SharedKeys.v15095,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove64)]⟩,
     ⟨(blockIndex 5), (blockIndex 316), ByShape.mark5, ByShape.mark316, ByShape.template35, [
       (EN.Certificate.SharedKeys.v15183,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 5), (blockIndex 317), ByShape.mark5, ByShape.mark317, ByShape.template35, [
       (EN.Certificate.SharedKeys.v15190,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove67)]⟩,
     ⟨(blockIndex 5), (blockIndex 318), ByShape.mark5, ByShape.mark318, ByShape.template35, [
       (EN.Certificate.SharedKeys.v15226,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 5), (blockIndex 319), ByShape.mark5, ByShape.mark319, ByShape.template35, [
       (EN.Certificate.SharedKeys.v15233,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove67)]⟩,
     ⟨(blockIndex 5), (blockIndex 320), ByShape.mark5, ByShape.mark320, ByShape.template35, [
       (EN.Certificate.SharedKeys.v15244,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 5), (blockIndex 321), ByShape.mark5, ByShape.mark321, ByShape.template35, [
       (EN.Certificate.SharedKeys.v15250,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 5), (blockIndex 322), ByShape.mark5, ByShape.mark322, ByShape.template35, [
       (EN.Certificate.SharedKeys.v15183,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove68)]⟩,
     ⟨(blockIndex 5), (blockIndex 323), ByShape.mark5, ByShape.mark323, ByShape.template35, [
       (EN.Certificate.SharedKeys.v15256,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 5), (blockIndex 324), ByShape.mark5, ByShape.mark324, ByShape.template35, [
       (EN.Certificate.SharedKeys.v15190,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove69)]⟩,
     ⟨(blockIndex 5), (blockIndex 325), ByShape.mark5, ByShape.mark325, ByShape.template35, [
       (EN.Certificate.SharedKeys.v15226,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove68)]⟩,
     ⟨(blockIndex 5), (blockIndex 326), ByShape.mark5, ByShape.mark326, ByShape.template35, [
       (EN.Certificate.SharedKeys.v15233,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove69)]⟩,
     ⟨(blockIndex 5), (blockIndex 327), ByShape.mark5, ByShape.mark327, ByShape.template36, [
       (EN.Certificate.SharedKeys.v15345,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 5), (blockIndex 328), ByShape.mark5, ByShape.mark328, ByShape.template36, [
       (EN.Certificate.SharedKeys.v15352,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 5), (blockIndex 329), ByShape.mark5, ByShape.mark329, ByShape.template36, [
       (EN.Certificate.SharedKeys.v15388,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 5), (blockIndex 330), ByShape.mark5, ByShape.mark330, ByShape.template36, [
       (EN.Certificate.SharedKeys.v15395,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 5), (blockIndex 331), ByShape.mark5, ByShape.mark331, ByShape.template36, [
       (EN.Certificate.SharedKeys.v15282,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 5), (blockIndex 332), ByShape.mark5, ByShape.mark332, ByShape.template36, [
       (EN.Certificate.SharedKeys.v15406,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 5), (blockIndex 333), ByShape.mark5, ByShape.mark333, ByShape.template36, [
       (EN.Certificate.SharedKeys.v15412,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 5), (blockIndex 334), ByShape.mark5, ByShape.mark334, ByShape.template36, [
       (EN.Certificate.SharedKeys.v15345,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove72)]⟩,
     ⟨(blockIndex 5), (blockIndex 335), ByShape.mark5, ByShape.mark335, ByShape.template36, [
       (EN.Certificate.SharedKeys.v15418,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 5), (blockIndex 336), ByShape.mark5, ByShape.mark336, ByShape.template36, [
       (EN.Certificate.SharedKeys.v15352,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove73)]⟩,
     ⟨(blockIndex 5), (blockIndex 337), ByShape.mark5, ByShape.mark337, ByShape.template36, [
       (EN.Certificate.SharedKeys.v15388,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove72)]⟩,
     ⟨(blockIndex 5), (blockIndex 338), ByShape.mark5, ByShape.mark338, ByShape.template36, [
       (EN.Certificate.SharedKeys.v15395,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove73)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives1152
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives11520


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 72), (blockIndex 329), ByShape.mark72, ByShape.mark329, ByShape.template101, [
      (EN.Certificate.SharedKeys.v39888,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove519),
      (EN.Certificate.SharedKeys.v42053,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1194)]⟩,
     ⟨(blockIndex 72), (blockIndex 330), ByShape.mark72, ByShape.mark330, ByShape.template101, [
       (EN.Certificate.SharedKeys.v39889,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove519),
       (EN.Certificate.SharedKeys.v42054,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1194)]⟩,
     ⟨(blockIndex 72), (blockIndex 331), ByShape.mark72, ByShape.mark331, ByShape.template101, [
       (EN.Certificate.SharedKeys.v39887,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove519),
       (EN.Certificate.SharedKeys.v42037,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1194)]⟩,
     ⟨(blockIndex 72), (blockIndex 332), ByShape.mark72, ByShape.mark332, ByShape.template101, [
       (EN.Certificate.SharedKeys.v39860,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove519),
       (EN.Certificate.SharedKeys.v42052,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1198)]⟩,
     ⟨(blockIndex 72), (blockIndex 333), ByShape.mark72, ByShape.mark333, ByShape.template101, [
       (EN.Certificate.SharedKeys.v39879,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove519),
       (EN.Certificate.SharedKeys.v42056,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1194)]⟩,
     ⟨(blockIndex 72), (blockIndex 334), ByShape.mark72, ByShape.mark334, ByShape.template101, [
       (EN.Certificate.SharedKeys.v39872,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove521),
       (EN.Certificate.SharedKeys.v42039,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1196)]⟩,
     ⟨(blockIndex 72), (blockIndex 335), ByShape.mark72, ByShape.mark335, ByShape.template101, [
       (EN.Certificate.SharedKeys.v39880,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove520),
       (EN.Certificate.SharedKeys.v42057,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1194)]⟩,
     ⟨(blockIndex 72), (blockIndex 336), ByShape.mark72, ByShape.mark336, ByShape.template101, [
       (EN.Certificate.SharedKeys.v39873,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove522),
       (EN.Certificate.SharedKeys.v42040,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1197)]⟩,
     ⟨(blockIndex 72), (blockIndex 337), ByShape.mark72, ByShape.mark337, ByShape.template101, [
       (EN.Certificate.SharedKeys.v39890,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove519),
       (EN.Certificate.SharedKeys.v42046,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1196)]⟩,
     ⟨(blockIndex 72), (blockIndex 338), ByShape.mark72, ByShape.mark338, ByShape.template101, [
       (EN.Certificate.SharedKeys.v39891,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove519),
       (EN.Certificate.SharedKeys.v42047,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1197)]⟩,
     ⟨(blockIndex 74), (blockIndex 74), ByShape.mark74, ByShape.mark74, ByShape.template74, [
       (EN.Certificate.SharedKeys.v20436,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove123),
       (EN.Certificate.SharedKeys.v31716,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove770)]⟩,
     ⟨(blockIndex 74), (blockIndex 75), ByShape.mark74, ByShape.mark75, ByShape.template74, [
       (EN.Certificate.SharedKeys.v20438,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove123),
       (EN.Certificate.SharedKeys.v31718,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove770)]⟩,
     ⟨(blockIndex 74), (blockIndex 76), ByShape.mark74, ByShape.mark76, ByShape.template74, [
       (EN.Certificate.SharedKeys.v20439,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove124),
       (EN.Certificate.SharedKeys.v31717,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove771)]⟩,
     ⟨(blockIndex 74), (blockIndex 79), ByShape.mark74, ByShape.mark79, ByShape.template75, [
       (EN.Certificate.SharedKeys.v21259,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove129),
       (EN.Certificate.SharedKeys.v31852,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove773)]⟩,
     ⟨(blockIndex 74), (blockIndex 81), ByShape.mark74, ByShape.mark81, ByShape.template75, [
       (EN.Certificate.SharedKeys.v21264,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove131),
       (EN.Certificate.SharedKeys.v31869,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove773)]⟩,
     ⟨(blockIndex 74), (blockIndex 83), ByShape.mark74, ByShape.mark83, ByShape.template75, [
       (EN.Certificate.SharedKeys.v21263,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove132),
       (EN.Certificate.SharedKeys.v31862,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove773)]⟩,
     ⟨(blockIndex 74), (blockIndex 84), ByShape.mark74, ByShape.mark84, ByShape.template75, [
       (EN.Certificate.SharedKeys.v21258,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove132),
       (EN.Certificate.SharedKeys.v31877,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove773)]⟩,
     ⟨(blockIndex 74), (blockIndex 85), ByShape.mark74, ByShape.mark85, ByShape.template75, [
       (EN.Certificate.SharedKeys.v21261,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove131),
       (EN.Certificate.SharedKeys.v31880,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove773)]⟩,
     ⟨(blockIndex 74), (blockIndex 86), ByShape.mark74, ByShape.mark86, ByShape.template75, [
       (EN.Certificate.SharedKeys.v21260,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove131),
       (EN.Certificate.SharedKeys.v31878,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove773)]⟩,
     ⟨(blockIndex 74), (blockIndex 89), ByShape.mark74, ByShape.mark89, ByShape.template76, [
       (EN.Certificate.SharedKeys.v10223,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove12)]⟩,
     ⟨(blockIndex 74), (blockIndex 90), ByShape.mark74, ByShape.mark90, ByShape.template77, [
       (EN.Certificate.SharedKeys.v26444,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove157),
       (EN.Certificate.SharedKeys.v37057,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove795)]⟩,
     ⟨(blockIndex 74), (blockIndex 91), ByShape.mark74, ByShape.mark91, ByShape.template76, [
       (EN.Certificate.SharedKeys.v10222,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 74), (blockIndex 92), ByShape.mark74, ByShape.mark92, ByShape.template77, [
       (EN.Certificate.SharedKeys.v26447,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove158),
       (EN.Certificate.SharedKeys.v37073,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove794)]⟩,
     ⟨(blockIndex 74), (blockIndex 93), ByShape.mark74, ByShape.mark93, ByShape.template76, [
       (EN.Certificate.SharedKeys.v10243,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 74), (blockIndex 94), ByShape.mark74, ByShape.mark94, ByShape.template77, [
       (EN.Certificate.SharedKeys.v26432,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove157),
       (EN.Certificate.SharedKeys.v37065,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove794)]⟩,
     ⟨(blockIndex 74), (blockIndex 95), ByShape.mark74, ByShape.mark95, ByShape.template76, [
       (EN.Certificate.SharedKeys.v10242,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove15)]⟩,
     ⟨(blockIndex 74), (blockIndex 96), ByShape.mark74, ByShape.mark96, ByShape.template77, [
       (EN.Certificate.SharedKeys.v26449,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove158),
       (EN.Certificate.SharedKeys.v37074,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove795)]⟩,
     ⟨(blockIndex 74), (blockIndex 97), ByShape.mark74, ByShape.mark97, ByShape.template76, [
       (EN.Certificate.SharedKeys.v10218,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove15)]⟩,
     ⟨(blockIndex 74), (blockIndex 98), ByShape.mark74, ByShape.mark98, ByShape.template77, [
       (EN.Certificate.SharedKeys.v26443,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove158),
       (EN.Certificate.SharedKeys.v37071,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove795)]⟩,
     ⟨(blockIndex 74), (blockIndex 99), ByShape.mark74, ByShape.mark99, ByShape.template76, [
       (EN.Certificate.SharedKeys.v10229,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 74), (blockIndex 100), ByShape.mark74, ByShape.mark100, ByShape.template77, [
       (EN.Certificate.SharedKeys.v26445,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove158),
       (EN.Certificate.SharedKeys.v37072,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove795)]⟩,
     ⟨(blockIndex 74), (blockIndex 101), ByShape.mark74, ByShape.mark101, ByShape.template76, [
       (EN.Certificate.SharedKeys.v10228,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove15)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives11520
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives11552


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 74), (blockIndex 102), ByShape.mark74, ByShape.mark102, ByShape.template77, [
      (EN.Certificate.SharedKeys.v26431,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove158),
      (EN.Certificate.SharedKeys.v37075,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove795)]⟩,
     ⟨(blockIndex 74), (blockIndex 103), ByShape.mark74, ByShape.mark103, ByShape.template77, [
       (EN.Certificate.SharedKeys.v26439,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove158),
       (EN.Certificate.SharedKeys.v37076,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove795)]⟩,
     ⟨(blockIndex 74), (blockIndex 104), ByShape.mark74, ByShape.mark104, ByShape.template78, [
       (EN.Certificate.SharedKeys.v28372,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove160),
       (EN.Certificate.SharedKeys.v37321,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove797)]⟩,
     ⟨(blockIndex 74), (blockIndex 105), ByShape.mark74, ByShape.mark105, ByShape.template78, [
       (EN.Certificate.SharedKeys.v28391,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove160),
       (EN.Certificate.SharedKeys.v37332,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove797)]⟩,
     ⟨(blockIndex 74), (blockIndex 106), ByShape.mark74, ByShape.mark106, ByShape.template78, [
       (EN.Certificate.SharedKeys.v28382,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove160),
       (EN.Certificate.SharedKeys.v37351,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove797)]⟩,
     ⟨(blockIndex 74), (blockIndex 107), ByShape.mark74, ByShape.mark107, ByShape.template78, [
       (EN.Certificate.SharedKeys.v28406,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove160),
       (EN.Certificate.SharedKeys.v37359,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove797)]⟩,
     ⟨(blockIndex 74), (blockIndex 108), ByShape.mark74, ByShape.mark108, ByShape.template78, [
       (EN.Certificate.SharedKeys.v28399,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove160),
       (EN.Certificate.SharedKeys.v37342,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove797)]⟩,
     ⟨(blockIndex 74), (blockIndex 109), ByShape.mark74, ByShape.mark109, ByShape.template78, [
       (EN.Certificate.SharedKeys.v28412,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove160),
       (EN.Certificate.SharedKeys.v37366,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove797)]⟩,
     ⟨(blockIndex 74), (blockIndex 110), ByShape.mark74, ByShape.mark110, ByShape.template78, [
       (EN.Certificate.SharedKeys.v28414,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove160),
       (EN.Certificate.SharedKeys.v37368,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove797)]⟩,
     ⟨(blockIndex 74), (blockIndex 111), ByShape.mark74, ByShape.mark111, ByShape.template78, [
       (EN.Certificate.SharedKeys.v28415,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove160),
       (EN.Certificate.SharedKeys.v37370,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove797)]⟩,
     ⟨(blockIndex 74), (blockIndex 112), ByShape.mark74, ByShape.mark112, ByShape.template78, [
       (EN.Certificate.SharedKeys.v28416,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove160),
       (EN.Certificate.SharedKeys.v37372,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove797)]⟩,
     ⟨(blockIndex 74), (blockIndex 113), ByShape.mark74, ByShape.mark113, ByShape.template79, [
       (EN.Certificate.SharedKeys.v27337,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove162),
       (EN.Certificate.SharedKeys.v37317,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove800)]⟩,
     ⟨(blockIndex 74), (blockIndex 114), ByShape.mark74, ByShape.mark114, ByShape.template79, [
       (EN.Certificate.SharedKeys.v27341,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove163),
       (EN.Certificate.SharedKeys.v37332,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove800)]⟩,
     ⟨(blockIndex 74), (blockIndex 115), ByShape.mark74, ByShape.mark115, ByShape.template79, [
       (EN.Certificate.SharedKeys.v27344,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove163),
       (EN.Certificate.SharedKeys.v37333,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove800)]⟩,
     ⟨(blockIndex 74), (blockIndex 116), ByShape.mark74, ByShape.mark116, ByShape.template79, [
       (EN.Certificate.SharedKeys.v27345,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove163),
       (EN.Certificate.SharedKeys.v37334,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove800)]⟩,
     ⟨(blockIndex 74), (blockIndex 117), ByShape.mark74, ByShape.mark117, ByShape.template79, [
       (EN.Certificate.SharedKeys.v27336,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove163),
       (EN.Certificate.SharedKeys.v37328,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove800)]⟩,
     ⟨(blockIndex 74), (blockIndex 118), ByShape.mark74, ByShape.mark118, ByShape.template79, [
       (EN.Certificate.SharedKeys.v27339,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove163),
       (EN.Certificate.SharedKeys.v37331,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove800)]⟩,
     ⟨(blockIndex 74), (blockIndex 119), ByShape.mark74, ByShape.mark119, ByShape.template79, [
       (EN.Certificate.SharedKeys.v27338,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove163),
       (EN.Certificate.SharedKeys.v37329,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove800)]⟩,
     ⟨(blockIndex 74), (blockIndex 120), ByShape.mark74, ByShape.mark120, ByShape.template79, [
       (EN.Certificate.SharedKeys.v27342,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove163),
       (EN.Certificate.SharedKeys.v37335,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove800)]⟩,
     ⟨(blockIndex 74), (blockIndex 121), ByShape.mark74, ByShape.mark121, ByShape.template79, [
       (EN.Certificate.SharedKeys.v27346,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove163),
       (EN.Certificate.SharedKeys.v37337,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove800)]⟩,
     ⟨(blockIndex 74), (blockIndex 122), ByShape.mark74, ByShape.mark122, ByShape.template80, [
       (EN.Certificate.SharedKeys.v29270,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove165),
       (EN.Certificate.SharedKeys.v37572,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove805)]⟩,
     ⟨(blockIndex 74), (blockIndex 123), ByShape.mark74, ByShape.mark123, ByShape.template80, [
       (EN.Certificate.SharedKeys.v29285,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove165),
       (EN.Certificate.SharedKeys.v37580,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove803)]⟩,
     ⟨(blockIndex 74), (blockIndex 124), ByShape.mark74, ByShape.mark124, ByShape.template80, [
       (EN.Certificate.SharedKeys.v29286,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove165),
       (EN.Certificate.SharedKeys.v37582,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove805)]⟩,
     ⟨(blockIndex 74), (blockIndex 125), ByShape.mark74, ByShape.mark125, ByShape.template80, [
       (EN.Certificate.SharedKeys.v29288,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove165),
       (EN.Certificate.SharedKeys.v37583,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove805)]⟩,
     ⟨(blockIndex 74), (blockIndex 126), ByShape.mark74, ByShape.mark126, ByShape.template80, [
       (EN.Certificate.SharedKeys.v29287,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove165),
       (EN.Certificate.SharedKeys.v37581,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove804)]⟩,
     ⟨(blockIndex 74), (blockIndex 127), ByShape.mark74, ByShape.mark127, ByShape.template80, [
       (EN.Certificate.SharedKeys.v29281,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove165),
       (EN.Certificate.SharedKeys.v37576,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove805)]⟩,
     ⟨(blockIndex 74), (blockIndex 128), ByShape.mark74, ByShape.mark128, ByShape.template80, [
       (EN.Certificate.SharedKeys.v29284,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove165),
       (EN.Certificate.SharedKeys.v37579,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove805)]⟩,
     ⟨(blockIndex 74), (blockIndex 129), ByShape.mark74, ByShape.mark129, ByShape.template80, [
       (EN.Certificate.SharedKeys.v29282,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove165),
       (EN.Certificate.SharedKeys.v37577,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove805)]⟩,
     ⟨(blockIndex 74), (blockIndex 130), ByShape.mark74, ByShape.mark130, ByShape.template80, [
       (EN.Certificate.SharedKeys.v29289,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove165),
       (EN.Certificate.SharedKeys.v37584,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove805)]⟩,
     ⟨(blockIndex 74), (blockIndex 131), ByShape.mark74, ByShape.mark131, ByShape.template80, [
       (EN.Certificate.SharedKeys.v29291,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove165),
       (EN.Certificate.SharedKeys.v37586,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove805)]⟩,
     ⟨(blockIndex 74), (blockIndex 132), ByShape.mark74, ByShape.mark132, ByShape.template81, [
       (EN.Certificate.SharedKeys.v28372,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove193),
       (EN.Certificate.SharedKeys.v38833,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove824)]⟩,
     ⟨(blockIndex 74), (blockIndex 133), ByShape.mark74, ByShape.mark133, ByShape.template81, [
       (EN.Certificate.SharedKeys.v28369,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove193),
       (EN.Certificate.SharedKeys.v38842,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove823)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives11552
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives11584


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 74), (blockIndex 134), ByShape.mark74, ByShape.mark134, ByShape.template81, [
      (EN.Certificate.SharedKeys.v28375,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove193),
      (EN.Certificate.SharedKeys.v38843,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove824)]⟩,
     ⟨(blockIndex 74), (blockIndex 135), ByShape.mark74, ByShape.mark135, ByShape.template81, [
       (EN.Certificate.SharedKeys.v28377,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove193),
       (EN.Certificate.SharedKeys.v38844,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove824)]⟩,
     ⟨(blockIndex 74), (blockIndex 136), ByShape.mark74, ByShape.mark136, ByShape.template81, [
       (EN.Certificate.SharedKeys.v28367,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove193),
       (EN.Certificate.SharedKeys.v38839,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove824)]⟩,
     ⟨(blockIndex 74), (blockIndex 137), ByShape.mark74, ByShape.mark137, ByShape.template81, [
       (EN.Certificate.SharedKeys.v28373,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove193),
       (EN.Certificate.SharedKeys.v38841,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove824)]⟩,
     ⟨(blockIndex 74), (blockIndex 138), ByShape.mark74, ByShape.mark138, ByShape.template81, [
       (EN.Certificate.SharedKeys.v28368,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove193),
       (EN.Certificate.SharedKeys.v38846,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove824)]⟩,
     ⟨(blockIndex 74), (blockIndex 139), ByShape.mark74, ByShape.mark139, ByShape.template81, [
       (EN.Certificate.SharedKeys.v28370,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove193),
       (EN.Certificate.SharedKeys.v38845,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove824)]⟩,
     ⟨(blockIndex 74), (blockIndex 140), ByShape.mark74, ByShape.mark140, ByShape.template81, [
       (EN.Certificate.SharedKeys.v28376,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove193),
       (EN.Certificate.SharedKeys.v38848,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove824)]⟩,
     ⟨(blockIndex 74), (blockIndex 141), ByShape.mark74, ByShape.mark141, ByShape.template82, [
       (EN.Certificate.SharedKeys.v31699,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove195),
       (EN.Certificate.SharedKeys.v39037,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove826)]⟩,
     ⟨(blockIndex 74), (blockIndex 142), ByShape.mark74, ByShape.mark142, ByShape.template82, [
       (EN.Certificate.SharedKeys.v31702,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove197),
       (EN.Certificate.SharedKeys.v39049,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove826)]⟩,
     ⟨(blockIndex 74), (blockIndex 143), ByShape.mark74, ByShape.mark143, ByShape.template82, [
       (EN.Certificate.SharedKeys.v31705,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove197),
       (EN.Certificate.SharedKeys.v39070,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove826)]⟩,
     ⟨(blockIndex 74), (blockIndex 144), ByShape.mark74, ByShape.mark144, ByShape.template82, [
       (EN.Certificate.SharedKeys.v31706,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove197),
       (EN.Certificate.SharedKeys.v39079,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove826)]⟩,
     ⟨(blockIndex 74), (blockIndex 145), ByShape.mark74, ByShape.mark145, ByShape.template82, [
       (EN.Certificate.SharedKeys.v31705,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove198),
       (EN.Certificate.SharedKeys.v39060,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove826)]⟩,
     ⟨(blockIndex 74), (blockIndex 146), ByShape.mark74, ByShape.mark146, ByShape.template82, [
       (EN.Certificate.SharedKeys.v31698,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove197),
       (EN.Certificate.SharedKeys.v39087,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove826)]⟩,
     ⟨(blockIndex 74), (blockIndex 147), ByShape.mark74, ByShape.mark147, ByShape.template82, [
       (EN.Certificate.SharedKeys.v31700,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove197),
       (EN.Certificate.SharedKeys.v39089,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove826)]⟩,
     ⟨(blockIndex 74), (blockIndex 148), ByShape.mark74, ByShape.mark148, ByShape.template82, [
       (EN.Certificate.SharedKeys.v31703,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove197),
       (EN.Certificate.SharedKeys.v39092,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove826)]⟩,
     ⟨(blockIndex 74), (blockIndex 149), ByShape.mark74, ByShape.mark149, ByShape.template82, [
       (EN.Certificate.SharedKeys.v31703,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove198),
       (EN.Certificate.SharedKeys.v39090,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove826)]⟩,
     ⟨(blockIndex 74), (blockIndex 150), ByShape.mark74, ByShape.mark150, ByShape.template82, [
       (EN.Certificate.SharedKeys.v31707,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove197),
       (EN.Certificate.SharedKeys.v39094,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove826)]⟩,
     ⟨(blockIndex 74), (blockIndex 151), ByShape.mark74, ByShape.mark151, ByShape.template83, [
       (EN.Certificate.SharedKeys.v29270,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove201),
       (EN.Certificate.SharedKeys.v39033,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove828)]⟩,
     ⟨(blockIndex 74), (blockIndex 152), ByShape.mark74, ByShape.mark152, ByShape.template83, [
       (EN.Certificate.SharedKeys.v29274,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove201),
       (EN.Certificate.SharedKeys.v39049,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove828)]⟩,
     ⟨(blockIndex 74), (blockIndex 153), ByShape.mark74, ByShape.mark153, ByShape.template83, [
       (EN.Certificate.SharedKeys.v29278,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove201),
       (EN.Certificate.SharedKeys.v39050,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove828)]⟩,
     ⟨(blockIndex 74), (blockIndex 154), ByShape.mark74, ByShape.mark154, ByShape.template83, [
       (EN.Certificate.SharedKeys.v29279,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove201),
       (EN.Certificate.SharedKeys.v39051,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove828)]⟩,
     ⟨(blockIndex 74), (blockIndex 155), ByShape.mark74, ByShape.mark155, ByShape.template83, [
       (EN.Certificate.SharedKeys.v29269,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove201),
       (EN.Certificate.SharedKeys.v39045,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove828)]⟩,
     ⟨(blockIndex 74), (blockIndex 156), ByShape.mark74, ByShape.mark156, ByShape.template83, [
       (EN.Certificate.SharedKeys.v29272,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove201),
       (EN.Certificate.SharedKeys.v39048,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove828)]⟩,
     ⟨(blockIndex 74), (blockIndex 157), ByShape.mark74, ByShape.mark157, ByShape.template83, [
       (EN.Certificate.SharedKeys.v29271,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove201),
       (EN.Certificate.SharedKeys.v39046,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove828)]⟩,
     ⟨(blockIndex 74), (blockIndex 158), ByShape.mark74, ByShape.mark158, ByShape.template83, [
       (EN.Certificate.SharedKeys.v29275,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove201),
       (EN.Certificate.SharedKeys.v39053,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove828)]⟩,
     ⟨(blockIndex 74), (blockIndex 159), ByShape.mark74, ByShape.mark159, ByShape.template83, [
       (EN.Certificate.SharedKeys.v29276,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove201),
       (EN.Certificate.SharedKeys.v39052,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove828)]⟩,
     ⟨(blockIndex 74), (blockIndex 160), ByShape.mark74, ByShape.mark160, ByShape.template83, [
       (EN.Certificate.SharedKeys.v29280,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove201),
       (EN.Certificate.SharedKeys.v39055,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove828)]⟩,
     ⟨(blockIndex 74), (blockIndex 161), ByShape.mark74, ByShape.mark161, ByShape.template84, [
       (EN.Certificate.SharedKeys.v31848,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove204),
       (EN.Certificate.SharedKeys.v39856,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove832)]⟩,
     ⟨(blockIndex 74), (blockIndex 162), ByShape.mark74, ByShape.mark162, ByShape.template84, [
       (EN.Certificate.SharedKeys.v31852,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove205),
       (EN.Certificate.SharedKeys.v39865,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove830)]⟩,
     ⟨(blockIndex 74), (blockIndex 163), ByShape.mark74, ByShape.mark163, ByShape.template84, [
       (EN.Certificate.SharedKeys.v31857,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove205),
       (EN.Certificate.SharedKeys.v39867,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove832)]⟩,
     ⟨(blockIndex 74), (blockIndex 164), ByShape.mark74, ByShape.mark164, ByShape.template84, [
       (EN.Certificate.SharedKeys.v31858,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove205),
       (EN.Certificate.SharedKeys.v39868,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove832)]⟩,
     ⟨(blockIndex 74), (blockIndex 165), ByShape.mark74, ByShape.mark165, ByShape.template84, [
       (EN.Certificate.SharedKeys.v31856,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove205),
       (EN.Certificate.SharedKeys.v39866,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove831)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives11584
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives11616


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 74), (blockIndex 166), ByShape.mark74, ByShape.mark166, ByShape.template84, [
      (EN.Certificate.SharedKeys.v31847,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove205),
      (EN.Certificate.SharedKeys.v39861,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove832)]⟩,
     ⟨(blockIndex 74), (blockIndex 167), ByShape.mark74, ByShape.mark167, ByShape.template84, [
       (EN.Certificate.SharedKeys.v31850,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove205),
       (EN.Certificate.SharedKeys.v39864,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove832)]⟩,
     ⟨(blockIndex 74), (blockIndex 168), ByShape.mark74, ByShape.mark168, ByShape.template84, [
       (EN.Certificate.SharedKeys.v31849,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove205),
       (EN.Certificate.SharedKeys.v39862,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove832)]⟩,
     ⟨(blockIndex 74), (blockIndex 169), ByShape.mark74, ByShape.mark169, ByShape.template84, [
       (EN.Certificate.SharedKeys.v31854,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove205),
       (EN.Certificate.SharedKeys.v39870,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove832)]⟩,
     ⟨(blockIndex 74), (blockIndex 170), ByShape.mark74, ByShape.mark170, ByShape.template84, [
       (EN.Certificate.SharedKeys.v31853,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove205),
       (EN.Certificate.SharedKeys.v39869,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove832)]⟩,
     ⟨(blockIndex 74), (blockIndex 171), ByShape.mark74, ByShape.mark171, ByShape.template84, [
       (EN.Certificate.SharedKeys.v31859,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove205),
       (EN.Certificate.SharedKeys.v39872,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove832)]⟩,
     ⟨(blockIndex 74), (blockIndex 255), ByShape.mark74, ByShape.mark255, ByShape.template94, [
       (EN.Certificate.SharedKeys.v37057,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove478),
       (EN.Certificate.SharedKeys.v41915,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1140)]⟩,
     ⟨(blockIndex 74), (blockIndex 257), ByShape.mark74, ByShape.mark257, ByShape.template94, [
       (EN.Certificate.SharedKeys.v37059,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove478),
       (EN.Certificate.SharedKeys.v41918,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1142)]⟩,
     ⟨(blockIndex 74), (blockIndex 259), ByShape.mark74, ByShape.mark259, ByShape.template94, [
       (EN.Certificate.SharedKeys.v37055,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove478),
       (EN.Certificate.SharedKeys.v41914,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1143)]⟩,
     ⟨(blockIndex 74), (blockIndex 260), ByShape.mark74, ByShape.mark260, ByShape.template94, [
       (EN.Certificate.SharedKeys.v37056,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove478),
       (EN.Certificate.SharedKeys.v41916,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1142)]⟩,
     ⟨(blockIndex 74), (blockIndex 262), ByShape.mark74, ByShape.mark262, ByShape.template94, [
       (EN.Certificate.SharedKeys.v37060,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove478),
       (EN.Certificate.SharedKeys.v41909,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1142)]⟩,
     ⟨(blockIndex 74), (blockIndex 264), ByShape.mark74, ByShape.mark264, ByShape.template95, [
       (EN.Certificate.SharedKeys.v38833,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove482),
       (EN.Certificate.SharedKeys.v41954,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1146)]⟩,
     ⟨(blockIndex 74), (blockIndex 266), ByShape.mark74, ByShape.mark266, ByShape.template95, [
       (EN.Certificate.SharedKeys.v38837,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove482),
       (EN.Certificate.SharedKeys.v41961,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1146)]⟩,
     ⟨(blockIndex 74), (blockIndex 268), ByShape.mark74, ByShape.mark268, ByShape.template95, [
       (EN.Certificate.SharedKeys.v38836,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove482),
       (EN.Certificate.SharedKeys.v41929,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1146)]⟩,
     ⟨(blockIndex 74), (blockIndex 269), ByShape.mark74, ByShape.mark269, ByShape.template95, [
       (EN.Certificate.SharedKeys.v38832,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove482),
       (EN.Certificate.SharedKeys.v41966,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1146)]⟩,
     ⟨(blockIndex 74), (blockIndex 270), ByShape.mark74, ByShape.mark270, ByShape.template95, [
       (EN.Certificate.SharedKeys.v38834,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove482),
       (EN.Certificate.SharedKeys.v41968,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1146)]⟩,
     ⟨(blockIndex 74), (blockIndex 272), ByShape.mark74, ByShape.mark272, ByShape.template95, [
       (EN.Certificate.SharedKeys.v38838,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove482),
       (EN.Certificate.SharedKeys.v41945,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1146)]⟩,
     ⟨(blockIndex 74), (blockIndex 274), ByShape.mark74, ByShape.mark274, ByShape.template96, [
       (EN.Certificate.SharedKeys.v37317,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove486),
       (EN.Certificate.SharedKeys.v41951,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1150)]⟩,
     ⟨(blockIndex 74), (blockIndex 275), ByShape.mark74, ByShape.mark275, ByShape.template96, [
       (EN.Certificate.SharedKeys.v37321,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove486),
       (EN.Certificate.SharedKeys.v41954,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1151)]⟩,
     ⟨(blockIndex 74), (blockIndex 276), ByShape.mark74, ByShape.mark276, ByShape.template96, [
       (EN.Certificate.SharedKeys.v37324,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove486),
       (EN.Certificate.SharedKeys.v41957,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1151)]⟩,
     ⟨(blockIndex 74), (blockIndex 277), ByShape.mark74, ByShape.mark277, ByShape.template96, [
       (EN.Certificate.SharedKeys.v37325,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove486),
       (EN.Certificate.SharedKeys.v41958,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1151)]⟩,
     ⟨(blockIndex 74), (blockIndex 278), ByShape.mark74, ByShape.mark278, ByShape.template96, [
       (EN.Certificate.SharedKeys.v37316,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove486),
       (EN.Certificate.SharedKeys.v41950,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1151)]⟩,
     ⟨(blockIndex 74), (blockIndex 279), ByShape.mark74, ByShape.mark279, ByShape.template96, [
       (EN.Certificate.SharedKeys.v37319,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove486),
       (EN.Certificate.SharedKeys.v41952,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1151)]⟩,
     ⟨(blockIndex 74), (blockIndex 280), ByShape.mark74, ByShape.mark280, ByShape.template96, [
       (EN.Certificate.SharedKeys.v37318,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove486),
       (EN.Certificate.SharedKeys.v41927,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1151)]⟩,
     ⟨(blockIndex 74), (blockIndex 281), ByShape.mark74, ByShape.mark281, ByShape.template96, [
       (EN.Certificate.SharedKeys.v37322,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove486),
       (EN.Certificate.SharedKeys.v41955,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1151)]⟩,
     ⟨(blockIndex 74), (blockIndex 282), ByShape.mark74, ByShape.mark282, ByShape.template96, [
       (EN.Certificate.SharedKeys.v37326,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove486),
       (EN.Certificate.SharedKeys.v41934,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1151)]⟩,
     ⟨(blockIndex 74), (blockIndex 283), ByShape.mark74, ByShape.mark283, ByShape.template96, [
       (EN.Certificate.SharedKeys.v37327,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove486),
       (EN.Certificate.SharedKeys.v41941,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1151)]⟩,
     ⟨(blockIndex 74), (blockIndex 284), ByShape.mark74, ByShape.mark284, ByShape.template97, [
       (EN.Certificate.SharedKeys.v39033,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove488),
       (EN.Certificate.SharedKeys.v42008,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1154)]⟩,
     ⟨(blockIndex 74), (blockIndex 285), ByShape.mark74, ByShape.mark285, ByShape.template97, [
       (EN.Certificate.SharedKeys.v39037,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove488),
       (EN.Certificate.SharedKeys.v42015,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1153)]⟩,
     ⟨(blockIndex 74), (blockIndex 286), ByShape.mark74, ByShape.mark286, ByShape.template97, [
       (EN.Certificate.SharedKeys.v39041,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove488),
       (EN.Certificate.SharedKeys.v42016,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1154)]⟩,
     ⟨(blockIndex 74), (blockIndex 287), ByShape.mark74, ByShape.mark287, ByShape.template97, [
       (EN.Certificate.SharedKeys.v39042,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove488),
       (EN.Certificate.SharedKeys.v42017,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1154)]⟩,
     ⟨(blockIndex 74), (blockIndex 288), ByShape.mark74, ByShape.mark288, ByShape.template97, [
       (EN.Certificate.SharedKeys.v39040,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove488),
       (EN.Certificate.SharedKeys.v41984,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1153)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives11616
end
end

section
section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives11648


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 74), (blockIndex 289), ByShape.mark74, ByShape.mark289, ByShape.template97, [
      (EN.Certificate.SharedKeys.v39032,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove488),
      (EN.Certificate.SharedKeys.v42012,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1154)]⟩,
     ⟨(blockIndex 74), (blockIndex 290), ByShape.mark74, ByShape.mark290, ByShape.template97, [
       (EN.Certificate.SharedKeys.v39035,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove488),
       (EN.Certificate.SharedKeys.v42014,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1154)]⟩,
     ⟨(blockIndex 74), (blockIndex 291), ByShape.mark74, ByShape.mark291, ByShape.template97, [
       (EN.Certificate.SharedKeys.v39034,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove488),
       (EN.Certificate.SharedKeys.v41981,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1154)]⟩,
     ⟨(blockIndex 74), (blockIndex 292), ByShape.mark74, ByShape.mark292, ByShape.template97, [
       (EN.Certificate.SharedKeys.v39038,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove488),
       (EN.Certificate.SharedKeys.v42018,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1154)]⟩,
     ⟨(blockIndex 74), (blockIndex 293), ByShape.mark74, ByShape.mark293, ByShape.template97, [
       (EN.Certificate.SharedKeys.v39043,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove488),
       (EN.Certificate.SharedKeys.v41993,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1154)]⟩,
     ⟨(blockIndex 74), (blockIndex 294), ByShape.mark74, ByShape.mark294, ByShape.template97, [
       (EN.Certificate.SharedKeys.v39044,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove488),
       (EN.Certificate.SharedKeys.v42003,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1154)]⟩,
     ⟨(blockIndex 74), (blockIndex 316), ByShape.mark74, ByShape.mark316, ByShape.template100, [
       (EN.Certificate.SharedKeys.v37572,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove513),
       (EN.Certificate.SharedKeys.v42008,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1188)]⟩,
     ⟨(blockIndex 74), (blockIndex 318), ByShape.mark74, ByShape.mark318, ByShape.template100, [
       (EN.Certificate.SharedKeys.v37575,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove513),
       (EN.Certificate.SharedKeys.v42011,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1188)]⟩,
     ⟨(blockIndex 74), (blockIndex 320), ByShape.mark74, ByShape.mark320, ByShape.template100, [
       (EN.Certificate.SharedKeys.v37571,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove513),
       (EN.Certificate.SharedKeys.v42007,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1188)]⟩,
     ⟨(blockIndex 74), (blockIndex 321), ByShape.mark74, ByShape.mark321, ByShape.template100, [
       (EN.Certificate.SharedKeys.v37573,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove513),
       (EN.Certificate.SharedKeys.v42009,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1188)]⟩,
     ⟨(blockIndex 74), (blockIndex 322), ByShape.mark74, ByShape.mark322, ByShape.template100, [
       (EN.Certificate.SharedKeys.v37572,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove515),
       (EN.Certificate.SharedKeys.v41980,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1188)]⟩,
     ⟨(blockIndex 74), (blockIndex 325), ByShape.mark74, ByShape.mark325, ByShape.template100, [
       (EN.Certificate.SharedKeys.v37575,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove515),
       (EN.Certificate.SharedKeys.v41992,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1188)]⟩,
     ⟨(blockIndex 74), (blockIndex 327), ByShape.mark74, ByShape.mark327, ByShape.template101, [
       (EN.Certificate.SharedKeys.v39856,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove519),
       (EN.Certificate.SharedKeys.v42049,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1196)]⟩,
     ⟨(blockIndex 74), (blockIndex 329), ByShape.mark74, ByShape.mark329, ByShape.template101, [
       (EN.Certificate.SharedKeys.v39860,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove519),
       (EN.Certificate.SharedKeys.v42052,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1198)]⟩,
     ⟨(blockIndex 74), (blockIndex 331), ByShape.mark74, ByShape.mark331, ByShape.template101, [
       (EN.Certificate.SharedKeys.v39859,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove519),
       (EN.Certificate.SharedKeys.v42038,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1194)]⟩,
     ⟨(blockIndex 74), (blockIndex 332), ByShape.mark74, ByShape.mark332, ByShape.template101, [
       (EN.Certificate.SharedKeys.v39855,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove519),
       (EN.Certificate.SharedKeys.v42048,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1199)]⟩,
     ⟨(blockIndex 74), (blockIndex 333), ByShape.mark74, ByShape.mark333, ByShape.template101, [
       (EN.Certificate.SharedKeys.v39857,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove519),
       (EN.Certificate.SharedKeys.v42050,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1198)]⟩,
     ⟨(blockIndex 74), (blockIndex 334), ByShape.mark74, ByShape.mark334, ByShape.template101, [
       (EN.Certificate.SharedKeys.v39856,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove521),
       (EN.Certificate.SharedKeys.v42036,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1198)]⟩,
     ⟨(blockIndex 74), (blockIndex 337), ByShape.mark74, ByShape.mark337, ByShape.template101, [
       (EN.Certificate.SharedKeys.v39860,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove521),
       (EN.Certificate.SharedKeys.v42043,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1198)]⟩,
     ⟨(blockIndex 75), (blockIndex 75), ByShape.mark75, ByShape.mark75, ByShape.template74, [
       (EN.Certificate.SharedKeys.v20449,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove123),
       (EN.Certificate.SharedKeys.v31727,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove770)]⟩,
     ⟨(blockIndex 75), (blockIndex 76), ByShape.mark75, ByShape.mark76, ByShape.template74, [
       (EN.Certificate.SharedKeys.v20450,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove124),
       (EN.Certificate.SharedKeys.v31722,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove771)]⟩,
     ⟨(blockIndex 75), (blockIndex 77), ByShape.mark75, ByShape.mark77, ByShape.template74, [
       (EN.Certificate.SharedKeys.v20451,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove123),
       (EN.Certificate.SharedKeys.v31728,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove770)]⟩,
     ⟨(blockIndex 75), (blockIndex 78), ByShape.mark75, ByShape.mark78, ByShape.template74, [
       (EN.Certificate.SharedKeys.v20452,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove124),
       (EN.Certificate.SharedKeys.v31725,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove772)]⟩,
     ⟨(blockIndex 75), (blockIndex 79), ByShape.mark75, ByShape.mark79, ByShape.template75, [
       (EN.Certificate.SharedKeys.v21262,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove129),
       (EN.Certificate.SharedKeys.v31855,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove773)]⟩,
     ⟨(blockIndex 75), (blockIndex 80), ByShape.mark75, ByShape.mark80, ByShape.template75, [
       (EN.Certificate.SharedKeys.v21264,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove130),
       (EN.Certificate.SharedKeys.v31858,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove774)]⟩,
     ⟨(blockIndex 75), (blockIndex 81), ByShape.mark75, ByShape.mark81, ByShape.template75, [
       (EN.Certificate.SharedKeys.v21273,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove127),
       (EN.Certificate.SharedKeys.v31872,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove773)]⟩,
     ⟨(blockIndex 75), (blockIndex 82), ByShape.mark75, ByShape.mark82, ByShape.template75, [
       (EN.Certificate.SharedKeys.v21274,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove128),
       (EN.Certificate.SharedKeys.v31875,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove774)]⟩,
     ⟨(blockIndex 75), (blockIndex 83), ByShape.mark75, ByShape.mark83, ByShape.template75, [
       (EN.Certificate.SharedKeys.v21269,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove127),
       (EN.Certificate.SharedKeys.v31865,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove773)]⟩,
     ⟨(blockIndex 75), (blockIndex 84), ByShape.mark75, ByShape.mark84, ByShape.template75, [
       (EN.Certificate.SharedKeys.v21261,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove131),
       (EN.Certificate.SharedKeys.v31880,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove773)]⟩,
     ⟨(blockIndex 75), (blockIndex 85), ByShape.mark75, ByShape.mark85, ByShape.template75, [
       (EN.Certificate.SharedKeys.v21270,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove131),
       (EN.Certificate.SharedKeys.v31894,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove773)]⟩,
     ⟨(blockIndex 75), (blockIndex 86), ByShape.mark75, ByShape.mark86, ByShape.template75, [
       (EN.Certificate.SharedKeys.v21266,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove131),
       (EN.Certificate.SharedKeys.v31884,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove773)]⟩,
     ⟨(blockIndex 75), (blockIndex 87), ByShape.mark75, ByShape.mark87, ByShape.template75, [
       (EN.Certificate.SharedKeys.v21272,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove132),
       (EN.Certificate.SharedKeys.v31895,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove773)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives11648
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives11680


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 75), (blockIndex 88), ByShape.mark75, ByShape.mark88, ByShape.template75, [
      (EN.Certificate.SharedKeys.v21268,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove132),
      (EN.Certificate.SharedKeys.v31887,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove774)]⟩,
     ⟨(blockIndex 75), (blockIndex 89), ByShape.mark75, ByShape.mark89, ByShape.template76, [
       (EN.Certificate.SharedKeys.v10236,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove12)]⟩,
     ⟨(blockIndex 75), (blockIndex 90), ByShape.mark75, ByShape.mark90, ByShape.template77, [
       (EN.Certificate.SharedKeys.v26446,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove157),
       (EN.Certificate.SharedKeys.v37058,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove795)]⟩,
     ⟨(blockIndex 75), (blockIndex 91), ByShape.mark75, ByShape.mark91, ByShape.template76, [
       (EN.Certificate.SharedKeys.v10241,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 75), (blockIndex 92), ByShape.mark75, ByShape.mark92, ByShape.template77, [
       (EN.Certificate.SharedKeys.v26452,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove158),
       (EN.Certificate.SharedKeys.v37074,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove794)]⟩,
     ⟨(blockIndex 75), (blockIndex 93), ByShape.mark75, ByShape.mark93, ByShape.template76, [
       (EN.Certificate.SharedKeys.v10266,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove10)]⟩,
     ⟨(blockIndex 75), (blockIndex 94), ByShape.mark75, ByShape.mark94, ByShape.template77, [
       (EN.Certificate.SharedKeys.v26434,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove157),
       (EN.Certificate.SharedKeys.v37066,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove794)]⟩,
     ⟨(blockIndex 75), (blockIndex 95), ByShape.mark75, ByShape.mark95, ByShape.template76, [
       (EN.Certificate.SharedKeys.v10272,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove11)]⟩,
     ⟨(blockIndex 75), (blockIndex 96), ByShape.mark75, ByShape.mark96, ByShape.template77, [
       (EN.Certificate.SharedKeys.v26454,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove158),
       (EN.Certificate.SharedKeys.v37080,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove794)]⟩,
     ⟨(blockIndex 75), (blockIndex 97), ByShape.mark75, ByShape.mark97, ByShape.template76, [
       (EN.Certificate.SharedKeys.v10229,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 75), (blockIndex 98), ByShape.mark75, ByShape.mark98, ByShape.template77, [
       (EN.Certificate.SharedKeys.v26445,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove158),
       (EN.Certificate.SharedKeys.v37072,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove795)]⟩,
     ⟨(blockIndex 75), (blockIndex 99), ByShape.mark75, ByShape.mark99, ByShape.template76, [
       (EN.Certificate.SharedKeys.v10250,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 75), (blockIndex 100), ByShape.mark75, ByShape.mark100, ByShape.template77, [
       (EN.Certificate.SharedKeys.v26450,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove158),
       (EN.Certificate.SharedKeys.v37079,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove795)]⟩,
     ⟨(blockIndex 75), (blockIndex 101), ByShape.mark75, ByShape.mark101, ByShape.template76, [
       (EN.Certificate.SharedKeys.v10261,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove15)]⟩,
     ⟨(blockIndex 75), (blockIndex 102), ByShape.mark75, ByShape.mark102, ByShape.template77, [
       (EN.Certificate.SharedKeys.v26433,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove158),
       (EN.Certificate.SharedKeys.v37081,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove795)]⟩,
     ⟨(blockIndex 75), (blockIndex 103), ByShape.mark75, ByShape.mark103, ByShape.template77, [
       (EN.Certificate.SharedKeys.v26440,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove158),
       (EN.Certificate.SharedKeys.v37082,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove795)]⟩,
     ⟨(blockIndex 75), (blockIndex 104), ByShape.mark75, ByShape.mark104, ByShape.template78, [
       (EN.Certificate.SharedKeys.v28374,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove160),
       (EN.Certificate.SharedKeys.v37323,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove797)]⟩,
     ⟨(blockIndex 75), (blockIndex 105), ByShape.mark75, ByShape.mark105, ByShape.template78, [
       (EN.Certificate.SharedKeys.v28393,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove160),
       (EN.Certificate.SharedKeys.v37334,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove797)]⟩,
     ⟨(blockIndex 75), (blockIndex 106), ByShape.mark75, ByShape.mark106, ByShape.template78, [
       (EN.Certificate.SharedKeys.v28384,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove160),
       (EN.Certificate.SharedKeys.v37353,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove797)]⟩,
     ⟨(blockIndex 75), (blockIndex 107), ByShape.mark75, ByShape.mark107, ByShape.template78, [
       (EN.Certificate.SharedKeys.v28408,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove160),
       (EN.Certificate.SharedKeys.v37361,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove797)]⟩,
     ⟨(blockIndex 75), (blockIndex 108), ByShape.mark75, ByShape.mark108, ByShape.template78, [
       (EN.Certificate.SharedKeys.v28401,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove160),
       (EN.Certificate.SharedKeys.v37344,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove797)]⟩,
     ⟨(blockIndex 75), (blockIndex 109), ByShape.mark75, ByShape.mark109, ByShape.template78, [
       (EN.Certificate.SharedKeys.v28414,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove160),
       (EN.Certificate.SharedKeys.v37368,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove797)]⟩,
     ⟨(blockIndex 75), (blockIndex 110), ByShape.mark75, ByShape.mark110, ByShape.template78, [
       (EN.Certificate.SharedKeys.v28423,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove160),
       (EN.Certificate.SharedKeys.v37379,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove797)]⟩,
     ⟨(blockIndex 75), (blockIndex 111), ByShape.mark75, ByShape.mark111, ByShape.template78, [
       (EN.Certificate.SharedKeys.v28424,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove160),
       (EN.Certificate.SharedKeys.v37381,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove797)]⟩,
     ⟨(blockIndex 75), (blockIndex 112), ByShape.mark75, ByShape.mark112, ByShape.template78, [
       (EN.Certificate.SharedKeys.v28425,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove160),
       (EN.Certificate.SharedKeys.v37383,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove797)]⟩,
     ⟨(blockIndex 75), (blockIndex 113), ByShape.mark75, ByShape.mark113, ByShape.template79, [
       (EN.Certificate.SharedKeys.v27340,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove162),
       (EN.Certificate.SharedKeys.v37320,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove800)]⟩,
     ⟨(blockIndex 75), (blockIndex 114), ByShape.mark75, ByShape.mark114, ByShape.template79, [
       (EN.Certificate.SharedKeys.v27355,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove163),
       (EN.Certificate.SharedKeys.v37359,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove800)]⟩,
     ⟨(blockIndex 75), (blockIndex 115), ByShape.mark75, ByShape.mark115, ByShape.template79, [
       (EN.Certificate.SharedKeys.v27358,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove163),
       (EN.Certificate.SharedKeys.v37360,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove800)]⟩,
     ⟨(blockIndex 75), (blockIndex 116), ByShape.mark75, ByShape.mark116, ByShape.template79, [
       (EN.Certificate.SharedKeys.v27359,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove163),
       (EN.Certificate.SharedKeys.v37361,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove800)]⟩,
     ⟨(blockIndex 75), (blockIndex 117), ByShape.mark75, ByShape.mark117, ByShape.template79, [
       (EN.Certificate.SharedKeys.v27339,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove163),
       (EN.Certificate.SharedKeys.v37331,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove800)]⟩,
     ⟨(blockIndex 75), (blockIndex 118), ByShape.mark75, ByShape.mark118, ByShape.template79, [
       (EN.Certificate.SharedKeys.v27353,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove163),
       (EN.Certificate.SharedKeys.v37358,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove800)]⟩,
     ⟨(blockIndex 75), (blockIndex 119), ByShape.mark75, ByShape.mark119, ByShape.template79, [
       (EN.Certificate.SharedKeys.v27348,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove163),
       (EN.Certificate.SharedKeys.v37341,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove800)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives11680
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives11712


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 75), (blockIndex 120), ByShape.mark75, ByShape.mark120, ByShape.template79, [
      (EN.Certificate.SharedKeys.v27356,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove163),
      (EN.Certificate.SharedKeys.v37362,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove800)]⟩,
     ⟨(blockIndex 75), (blockIndex 121), ByShape.mark75, ByShape.mark121, ByShape.template79, [
       (EN.Certificate.SharedKeys.v27360,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove163),
       (EN.Certificate.SharedKeys.v37364,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove800)]⟩,
     ⟨(blockIndex 75), (blockIndex 122), ByShape.mark75, ByShape.mark122, ByShape.template80, [
       (EN.Certificate.SharedKeys.v29273,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove165),
       (EN.Certificate.SharedKeys.v37574,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove805)]⟩,
     ⟨(blockIndex 75), (blockIndex 123), ByShape.mark75, ByShape.mark123, ByShape.template80, [
       (EN.Certificate.SharedKeys.v29312,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove165),
       (EN.Certificate.SharedKeys.v37583,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove803)]⟩,
     ⟨(blockIndex 75), (blockIndex 124), ByShape.mark75, ByShape.mark124, ByShape.template80, [
       (EN.Certificate.SharedKeys.v29313,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove165),
       (EN.Certificate.SharedKeys.v37591,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove803)]⟩,
     ⟨(blockIndex 75), (blockIndex 125), ByShape.mark75, ByShape.mark125, ByShape.template80, [
       (EN.Certificate.SharedKeys.v29315,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove165),
       (EN.Certificate.SharedKeys.v37595,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove803)]⟩,
     ⟨(blockIndex 75), (blockIndex 126), ByShape.mark75, ByShape.mark126, ByShape.template80, [
       (EN.Certificate.SharedKeys.v29314,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove165),
       (EN.Certificate.SharedKeys.v37583,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove804)]⟩,
     ⟨(blockIndex 75), (blockIndex 127), ByShape.mark75, ByShape.mark127, ByShape.template80, [
       (EN.Certificate.SharedKeys.v29284,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove165),
       (EN.Certificate.SharedKeys.v37579,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove805)]⟩,
     ⟨(blockIndex 75), (blockIndex 128), ByShape.mark75, ByShape.mark128, ByShape.template80, [
       (EN.Certificate.SharedKeys.v29311,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove165),
       (EN.Certificate.SharedKeys.v37594,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove805)]⟩,
     ⟨(blockIndex 75), (blockIndex 129), ByShape.mark75, ByShape.mark129, ByShape.template80, [
       (EN.Certificate.SharedKeys.v29294,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove165),
       (EN.Certificate.SharedKeys.v37579,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove806)]⟩,
     ⟨(blockIndex 75), (blockIndex 130), ByShape.mark75, ByShape.mark130, ByShape.template80, [
       (EN.Certificate.SharedKeys.v29316,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove165),
       (EN.Certificate.SharedKeys.v37596,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove805)]⟩,
     ⟨(blockIndex 75), (blockIndex 131), ByShape.mark75, ByShape.mark131, ByShape.template80, [
       (EN.Certificate.SharedKeys.v29318,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove165),
       (EN.Certificate.SharedKeys.v37596,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove806)]⟩,
     ⟨(blockIndex 75), (blockIndex 132), ByShape.mark75, ByShape.mark132, ByShape.template81, [
       (EN.Certificate.SharedKeys.v28413,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove193),
       (EN.Certificate.SharedKeys.v38835,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove824)]⟩,
     ⟨(blockIndex 75), (blockIndex 133), ByShape.mark75, ByShape.mark133, ByShape.template81, [
       (EN.Certificate.SharedKeys.v28392,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove193),
       (EN.Certificate.SharedKeys.v38844,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove823)]⟩,
     ⟨(blockIndex 75), (blockIndex 134), ByShape.mark75, ByShape.mark134, ByShape.template81, [
       (EN.Certificate.SharedKeys.v28420,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove193),
       (EN.Certificate.SharedKeys.v38853,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove823)]⟩,
     ⟨(blockIndex 75), (blockIndex 135), ByShape.mark75, ByShape.mark135, ByShape.template81, [
       (EN.Certificate.SharedKeys.v28422,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove193),
       (EN.Certificate.SharedKeys.v38860,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove823)]⟩,
     ⟨(blockIndex 75), (blockIndex 136), ByShape.mark75, ByShape.mark136, ByShape.template81, [
       (EN.Certificate.SharedKeys.v28373,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove193),
       (EN.Certificate.SharedKeys.v38841,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove824)]⟩,
     ⟨(blockIndex 75), (blockIndex 137), ByShape.mark75, ByShape.mark137, ByShape.template81, [
       (EN.Certificate.SharedKeys.v28418,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove193),
       (EN.Certificate.SharedKeys.v38859,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove824)]⟩,
     ⟨(blockIndex 75), (blockIndex 138), ByShape.mark75, ByShape.mark138, ByShape.template81, [
       (EN.Certificate.SharedKeys.v28383,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove193),
       (EN.Certificate.SharedKeys.v38862,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove824)]⟩,
     ⟨(blockIndex 75), (blockIndex 139), ByShape.mark75, ByShape.mark139, ByShape.template81, [
       (EN.Certificate.SharedKeys.v28400,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove193),
       (EN.Certificate.SharedKeys.v38861,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove824)]⟩,
     ⟨(blockIndex 75), (blockIndex 140), ByShape.mark75, ByShape.mark140, ByShape.template81, [
       (EN.Certificate.SharedKeys.v28421,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove193),
       (EN.Certificate.SharedKeys.v38864,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove824)]⟩,
     ⟨(blockIndex 75), (blockIndex 141), ByShape.mark75, ByShape.mark141, ByShape.template82, [
       (EN.Certificate.SharedKeys.v31701,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove195),
       (EN.Certificate.SharedKeys.v39039,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove826)]⟩,
     ⟨(blockIndex 75), (blockIndex 142), ByShape.mark75, ByShape.mark142, ByShape.template82, [
       (EN.Certificate.SharedKeys.v31710,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove197),
       (EN.Certificate.SharedKeys.v39051,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove826)]⟩,
     ⟨(blockIndex 75), (blockIndex 143), ByShape.mark75, ByShape.mark143, ByShape.template82, [
       (EN.Certificate.SharedKeys.v31713,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove197),
       (EN.Certificate.SharedKeys.v39072,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove826)]⟩,
     ⟨(blockIndex 75), (blockIndex 144), ByShape.mark75, ByShape.mark144, ByShape.template82, [
       (EN.Certificate.SharedKeys.v31714,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove197),
       (EN.Certificate.SharedKeys.v39081,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove826)]⟩,
     ⟨(blockIndex 75), (blockIndex 145), ByShape.mark75, ByShape.mark145, ByShape.template82, [
       (EN.Certificate.SharedKeys.v31713,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove198),
       (EN.Certificate.SharedKeys.v39062,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove826)]⟩,
     ⟨(blockIndex 75), (blockIndex 146), ByShape.mark75, ByShape.mark146, ByShape.template82, [
       (EN.Certificate.SharedKeys.v31700,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove197),
       (EN.Certificate.SharedKeys.v39089,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove826)]⟩,
     ⟨(blockIndex 75), (blockIndex 147), ByShape.mark75, ByShape.mark147, ByShape.template82, [
       (EN.Certificate.SharedKeys.v31708,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove197),
       (EN.Certificate.SharedKeys.v39102,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove826)]⟩,
     ⟨(blockIndex 75), (blockIndex 148), ByShape.mark75, ByShape.mark148, ByShape.template82, [
       (EN.Certificate.SharedKeys.v31711,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove197),
       (EN.Certificate.SharedKeys.v39105,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove826)]⟩,
     ⟨(blockIndex 75), (blockIndex 149), ByShape.mark75, ByShape.mark149, ByShape.template82, [
       (EN.Certificate.SharedKeys.v31711,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove198),
       (EN.Certificate.SharedKeys.v39103,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove826)]⟩,
     ⟨(blockIndex 75), (blockIndex 150), ByShape.mark75, ByShape.mark150, ByShape.template82, [
       (EN.Certificate.SharedKeys.v31715,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove197),
       (EN.Certificate.SharedKeys.v39107,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove826)]⟩,
     ⟨(blockIndex 75), (blockIndex 151), ByShape.mark75, ByShape.mark151, ByShape.template83, [
       (EN.Certificate.SharedKeys.v29283,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove201),
       (EN.Certificate.SharedKeys.v39036,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove828)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives11712
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives11744


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 75), (blockIndex 152), ByShape.mark75, ByShape.mark152, ByShape.template83, [
      (EN.Certificate.SharedKeys.v29304,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove201),
      (EN.Certificate.SharedKeys.v39079,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove828)]⟩,
     ⟨(blockIndex 75), (blockIndex 153), ByShape.mark75, ByShape.mark153, ByShape.template83, [
       (EN.Certificate.SharedKeys.v29308,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove201),
       (EN.Certificate.SharedKeys.v39080,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove828)]⟩,
     ⟨(blockIndex 75), (blockIndex 154), ByShape.mark75, ByShape.mark154, ByShape.template83, [
       (EN.Certificate.SharedKeys.v29309,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove201),
       (EN.Certificate.SharedKeys.v39081,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove828)]⟩,
     ⟨(blockIndex 75), (blockIndex 155), ByShape.mark75, ByShape.mark155, ByShape.template83, [
       (EN.Certificate.SharedKeys.v29272,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove201),
       (EN.Certificate.SharedKeys.v39048,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove828)]⟩,
     ⟨(blockIndex 75), (blockIndex 156), ByShape.mark75, ByShape.mark156, ByShape.template83, [
       (EN.Certificate.SharedKeys.v29302,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove201),
       (EN.Certificate.SharedKeys.v39078,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove828)]⟩,
     ⟨(blockIndex 75), (blockIndex 157), ByShape.mark75, ByShape.mark157, ByShape.template83, [
       (EN.Certificate.SharedKeys.v29293,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove201),
       (EN.Certificate.SharedKeys.v39059,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove828)]⟩,
     ⟨(blockIndex 75), (blockIndex 158), ByShape.mark75, ByShape.mark158, ByShape.template83, [
       (EN.Certificate.SharedKeys.v29305,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove201),
       (EN.Certificate.SharedKeys.v39083,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove828)]⟩,
     ⟨(blockIndex 75), (blockIndex 159), ByShape.mark75, ByShape.mark159, ByShape.template83, [
       (EN.Certificate.SharedKeys.v29306,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove201),
       (EN.Certificate.SharedKeys.v39082,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove828)]⟩,
     ⟨(blockIndex 75), (blockIndex 160), ByShape.mark75, ByShape.mark160, ByShape.template83, [
       (EN.Certificate.SharedKeys.v29310,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove201),
       (EN.Certificate.SharedKeys.v39085,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove828)]⟩,
     ⟨(blockIndex 75), (blockIndex 161), ByShape.mark75, ByShape.mark161, ByShape.template84, [
       (EN.Certificate.SharedKeys.v31851,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove204),
       (EN.Certificate.SharedKeys.v39858,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove832)]⟩,
     ⟨(blockIndex 75), (blockIndex 162), ByShape.mark75, ByShape.mark162, ByShape.template84, [
       (EN.Certificate.SharedKeys.v31869,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove205),
       (EN.Certificate.SharedKeys.v39868,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove830)]⟩,
     ⟨(blockIndex 75), (blockIndex 163), ByShape.mark75, ByShape.mark163, ByShape.template84, [
       (EN.Certificate.SharedKeys.v31874,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove205),
       (EN.Certificate.SharedKeys.v39877,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove830)]⟩,
     ⟨(blockIndex 75), (blockIndex 164), ByShape.mark75, ByShape.mark164, ByShape.template84, [
       (EN.Certificate.SharedKeys.v31875,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove205),
       (EN.Certificate.SharedKeys.v39882,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove830)]⟩,
     ⟨(blockIndex 75), (blockIndex 165), ByShape.mark75, ByShape.mark165, ByShape.template84, [
       (EN.Certificate.SharedKeys.v31873,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove205),
       (EN.Certificate.SharedKeys.v39868,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove831)]⟩,
     ⟨(blockIndex 75), (blockIndex 166), ByShape.mark75, ByShape.mark166, ByShape.template84, [
       (EN.Certificate.SharedKeys.v31850,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove205),
       (EN.Certificate.SharedKeys.v39864,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove832)]⟩,
     ⟨(blockIndex 75), (blockIndex 167), ByShape.mark75, ByShape.mark167, ByShape.template84, [
       (EN.Certificate.SharedKeys.v31867,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove205),
       (EN.Certificate.SharedKeys.v39881,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove832)]⟩,
     ⟨(blockIndex 75), (blockIndex 168), ByShape.mark75, ByShape.mark168, ByShape.template84, [
       (EN.Certificate.SharedKeys.v31861,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove205),
       (EN.Certificate.SharedKeys.v39864,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove833)]⟩,
     ⟨(blockIndex 75), (blockIndex 169), ByShape.mark75, ByShape.mark169, ByShape.template84, [
       (EN.Certificate.SharedKeys.v31871,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove205),
       (EN.Certificate.SharedKeys.v39884,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove832)]⟩,
     ⟨(blockIndex 75), (blockIndex 170), ByShape.mark75, ByShape.mark170, ByShape.template84, [
       (EN.Certificate.SharedKeys.v31870,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove205),
       (EN.Certificate.SharedKeys.v39883,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove832)]⟩,
     ⟨(blockIndex 75), (blockIndex 171), ByShape.mark75, ByShape.mark171, ByShape.template84, [
       (EN.Certificate.SharedKeys.v31876,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove205),
       (EN.Certificate.SharedKeys.v39884,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove833)]⟩,
     ⟨(blockIndex 75), (blockIndex 172), ByShape.mark75, ByShape.mark172, ByShape.template85, [
       (EN.Certificate.SharedKeys.v10234,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove12)]⟩,
     ⟨(blockIndex 75), (blockIndex 173), ByShape.mark75, ByShape.mark173, ByShape.template86, [
       (EN.Certificate.SharedKeys.v26435,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove290),
       (EN.Certificate.SharedKeys.v37077,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove931)]⟩,
     ⟨(blockIndex 75), (blockIndex 174), ByShape.mark75, ByShape.mark174, ByShape.template85, [
       (EN.Certificate.SharedKeys.v10243,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 75), (blockIndex 175), ByShape.mark75, ByShape.mark175, ByShape.template86, [
       (EN.Certificate.SharedKeys.v26432,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove290),
       (EN.Certificate.SharedKeys.v37059,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove932)]⟩,
     ⟨(blockIndex 75), (blockIndex 176), ByShape.mark75, ByShape.mark176, ByShape.template85, [
       (EN.Certificate.SharedKeys.v10265,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove10)]⟩,
     ⟨(blockIndex 75), (blockIndex 177), ByShape.mark75, ByShape.mark177, ByShape.template86, [
       (EN.Certificate.SharedKeys.v26437,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove290),
       (EN.Certificate.SharedKeys.v37083,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove931)]⟩,
     ⟨(blockIndex 75), (blockIndex 178), ByShape.mark75, ByShape.mark178, ByShape.template85, [
       (EN.Certificate.SharedKeys.v10273,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove11)]⟩,
     ⟨(blockIndex 75), (blockIndex 179), ByShape.mark75, ByShape.mark179, ByShape.template86, [
       (EN.Certificate.SharedKeys.v26429,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove289),
       (EN.Certificate.SharedKeys.v37069,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove931)]⟩,
     ⟨(blockIndex 75), (blockIndex 180), ByShape.mark75, ByShape.mark180, ByShape.template85, [
       (EN.Certificate.SharedKeys.v10228,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 75), (blockIndex 181), ByShape.mark75, ByShape.mark181, ByShape.template86, [
       (EN.Certificate.SharedKeys.v26431,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove290),
       (EN.Certificate.SharedKeys.v37075,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove932)]⟩,
     ⟨(blockIndex 75), (blockIndex 182), ByShape.mark75, ByShape.mark182, ByShape.template85, [
       (EN.Certificate.SharedKeys.v10249,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 75), (blockIndex 183), ByShape.mark75, ByShape.mark183, ByShape.template86, [
       (EN.Certificate.SharedKeys.v26428,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove290),
       (EN.Certificate.SharedKeys.v37085,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove932)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives11744
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives11776


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 75), (blockIndex 184), ByShape.mark75, ByShape.mark184, ByShape.template85, [
      (EN.Certificate.SharedKeys.v10261,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 75), (blockIndex 185), ByShape.mark75, ByShape.mark185, ByShape.template86, [
       (EN.Certificate.SharedKeys.v26433,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove290),
       (EN.Certificate.SharedKeys.v37081,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove932)]⟩,
     ⟨(blockIndex 75), (blockIndex 186), ByShape.mark75, ByShape.mark186, ByShape.template86, [
       (EN.Certificate.SharedKeys.v26430,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove290),
       (EN.Certificate.SharedKeys.v37086,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove932)]⟩,
     ⟨(blockIndex 75), (blockIndex 187), ByShape.mark75, ByShape.mark187, ByShape.template87, [
       (EN.Certificate.SharedKeys.v28394,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove292),
       (EN.Certificate.SharedKeys.v37336,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove934)]⟩,
     ⟨(blockIndex 75), (blockIndex 188), ByShape.mark75, ByShape.mark188, ByShape.template87, [
       (EN.Certificate.SharedKeys.v28375,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove292),
       (EN.Certificate.SharedKeys.v37325,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove934)]⟩,
     ⟨(blockIndex 75), (blockIndex 189), ByShape.mark75, ByShape.mark189, ByShape.template87, [
       (EN.Certificate.SharedKeys.v28409,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove292),
       (EN.Certificate.SharedKeys.v37363,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove934)]⟩,
     ⟨(blockIndex 75), (blockIndex 190), ByShape.mark75, ByShape.mark190, ByShape.template87, [
       (EN.Certificate.SharedKeys.v28385,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove292),
       (EN.Certificate.SharedKeys.v37355,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove934)]⟩,
     ⟨(blockIndex 75), (blockIndex 191), ByShape.mark75, ByShape.mark191, ByShape.template87, [
       (EN.Certificate.SharedKeys.v28402,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove292),
       (EN.Certificate.SharedKeys.v37346,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove934)]⟩,
     ⟨(blockIndex 75), (blockIndex 192), ByShape.mark75, ByShape.mark192, ByShape.template87, [
       (EN.Certificate.SharedKeys.v28415,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove292),
       (EN.Certificate.SharedKeys.v37370,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove934)]⟩,
     ⟨(blockIndex 75), (blockIndex 193), ByShape.mark75, ByShape.mark193, ByShape.template87, [
       (EN.Certificate.SharedKeys.v28427,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove292),
       (EN.Certificate.SharedKeys.v37388,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove934)]⟩,
     ⟨(blockIndex 75), (blockIndex 194), ByShape.mark75, ByShape.mark194, ByShape.template87, [
       (EN.Certificate.SharedKeys.v28424,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove292),
       (EN.Certificate.SharedKeys.v37381,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove934)]⟩,
     ⟨(blockIndex 75), (blockIndex 195), ByShape.mark75, ByShape.mark195, ByShape.template87, [
       (EN.Certificate.SharedKeys.v28428,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove292),
       (EN.Certificate.SharedKeys.v37390,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove934)]⟩,
     ⟨(blockIndex 75), (blockIndex 196), ByShape.mark75, ByShape.mark196, ByShape.template88, [
       (EN.Certificate.SharedKeys.v28379,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove294),
       (EN.Certificate.SharedKeys.v38847,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove937)]⟩,
     ⟨(blockIndex 75), (blockIndex 197), ByShape.mark75, ByShape.mark197, ByShape.template88, [
       (EN.Certificate.SharedKeys.v28382,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove294),
       (EN.Certificate.SharedKeys.v38837,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove938)]⟩,
     ⟨(blockIndex 75), (blockIndex 198), ByShape.mark75, ByShape.mark198, ByShape.template88, [
       (EN.Certificate.SharedKeys.v28387,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove294),
       (EN.Certificate.SharedKeys.v38863,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove937)]⟩,
     ⟨(blockIndex 75), (blockIndex 199), ByShape.mark75, ByShape.mark199, ByShape.template88, [
       (EN.Certificate.SharedKeys.v28385,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove294),
       (EN.Certificate.SharedKeys.v38856,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove937)]⟩,
     ⟨(blockIndex 75), (blockIndex 200), ByShape.mark75, ByShape.mark200, ByShape.template88, [
       (EN.Certificate.SharedKeys.v28368,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove294),
       (EN.Certificate.SharedKeys.v38846,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove938)]⟩,
     ⟨(blockIndex 75), (blockIndex 201), ByShape.mark75, ByShape.mark201, ByShape.template88, [
       (EN.Certificate.SharedKeys.v28378,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove294),
       (EN.Certificate.SharedKeys.v38869,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove938)]⟩,
     ⟨(blockIndex 75), (blockIndex 202), ByShape.mark75, ByShape.mark202, ByShape.template88, [
       (EN.Certificate.SharedKeys.v28380,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove294),
       (EN.Certificate.SharedKeys.v38867,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove938)]⟩,
     ⟨(blockIndex 75), (blockIndex 203), ByShape.mark75, ByShape.mark203, ByShape.template88, [
       (EN.Certificate.SharedKeys.v28383,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove294),
       (EN.Certificate.SharedKeys.v38862,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove938)]⟩,
     ⟨(blockIndex 75), (blockIndex 204), ByShape.mark75, ByShape.mark204, ByShape.template88, [
       (EN.Certificate.SharedKeys.v28386,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove294),
       (EN.Certificate.SharedKeys.v38871,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove938)]⟩,
     ⟨(blockIndex 75), (blockIndex 205), ByShape.mark75, ByShape.mark205, ByShape.template89, [
       (EN.Certificate.SharedKeys.v31717,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove298),
       (EN.Certificate.SharedKeys.v39054,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove940)]⟩,
     ⟨(blockIndex 75), (blockIndex 206), ByShape.mark75, ByShape.mark206, ByShape.template89, [
       (EN.Certificate.SharedKeys.v31705,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove296),
       (EN.Certificate.SharedKeys.v39042,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove940)]⟩,
     ⟨(blockIndex 75), (blockIndex 207), ByShape.mark75, ByShape.mark207, ByShape.template89, [
       (EN.Certificate.SharedKeys.v31725,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove298),
       (EN.Certificate.SharedKeys.v39084,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove940)]⟩,
     ⟨(blockIndex 75), (blockIndex 208), ByShape.mark75, ByShape.mark208, ByShape.template89, [
       (EN.Certificate.SharedKeys.v31723,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove296),
       (EN.Certificate.SharedKeys.v39075,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove940)]⟩,
     ⟨(blockIndex 75), (blockIndex 209), ByShape.mark75, ByShape.mark209, ByShape.template89, [
       (EN.Certificate.SharedKeys.v31724,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove297),
       (EN.Certificate.SharedKeys.v39065,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove940)]⟩,
     ⟨(blockIndex 75), (blockIndex 210), ByShape.mark75, ByShape.mark210, ByShape.template89, [
       (EN.Certificate.SharedKeys.v31703,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove298),
       (EN.Certificate.SharedKeys.v39092,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove940)]⟩,
     ⟨(blockIndex 75), (blockIndex 211), ByShape.mark75, ByShape.mark211, ByShape.template89, [
       (EN.Certificate.SharedKeys.v31720,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove298),
       (EN.Certificate.SharedKeys.v39117,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove940)]⟩,
     ⟨(blockIndex 75), (blockIndex 212), ByShape.mark75, ByShape.mark212, ByShape.template89, [
       (EN.Certificate.SharedKeys.v31721,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove298),
       (EN.Certificate.SharedKeys.v39110,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove940)]⟩,
     ⟨(blockIndex 75), (blockIndex 213), ByShape.mark75, ByShape.mark213, ByShape.template89, [
       (EN.Certificate.SharedKeys.v31711,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove298),
       (EN.Certificate.SharedKeys.v39105,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove940)]⟩,
     ⟨(blockIndex 75), (blockIndex 214), ByShape.mark75, ByShape.mark214, ByShape.template89, [
       (EN.Certificate.SharedKeys.v31726,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove298),
       (EN.Certificate.SharedKeys.v39119,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove940)]⟩,
     ⟨(blockIndex 75), (blockIndex 215), ByShape.mark75, ByShape.mark215, ByShape.template90, [
       (EN.Certificate.SharedKeys.v27362,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove319),
       (EN.Certificate.SharedKeys.v37369,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove965)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives11776
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives11808


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 75), (blockIndex 216), ByShape.mark75, ByShape.mark216, ByShape.template90, [
      (EN.Certificate.SharedKeys.v27344,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove318),
      (EN.Certificate.SharedKeys.v37324,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove965)]⟩,
     ⟨(blockIndex 75), (blockIndex 217), ByShape.mark75, ByShape.mark217, ByShape.template90, [
       (EN.Certificate.SharedKeys.v27368,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove319),
       (EN.Certificate.SharedKeys.v37380,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove965)]⟩,
     ⟨(blockIndex 75), (blockIndex 218), ByShape.mark75, ByShape.mark218, ByShape.template90, [
       (EN.Certificate.SharedKeys.v27367,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove318),
       (EN.Certificate.SharedKeys.v37375,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove965)]⟩,
     ⟨(blockIndex 75), (blockIndex 219), ByShape.mark75, ByShape.mark219, ByShape.template90, [
       (EN.Certificate.SharedKeys.v27342,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove319),
       (EN.Certificate.SharedKeys.v37335,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove965)]⟩,
     ⟨(blockIndex 75), (blockIndex 220), ByShape.mark75, ByShape.mark220, ByShape.template90, [
       (EN.Certificate.SharedKeys.v27365,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove319),
       (EN.Certificate.SharedKeys.v37384,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove965)]⟩,
     ⟨(blockIndex 75), (blockIndex 221), ByShape.mark75, ByShape.mark221, ByShape.template90, [
       (EN.Certificate.SharedKeys.v27356,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove319),
       (EN.Certificate.SharedKeys.v37362,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove965)]⟩,
     ⟨(blockIndex 75), (blockIndex 222), ByShape.mark75, ByShape.mark222, ByShape.template90, [
       (EN.Certificate.SharedKeys.v27350,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove319),
       (EN.Certificate.SharedKeys.v37345,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove965)]⟩,
     ⟨(blockIndex 75), (blockIndex 223), ByShape.mark75, ByShape.mark223, ByShape.template90, [
       (EN.Certificate.SharedKeys.v27369,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove319),
       (EN.Certificate.SharedKeys.v37386,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove965)]⟩,
     ⟨(blockIndex 75), (blockIndex 224), ByShape.mark75, ByShape.mark224, ByShape.template91, [
       (EN.Certificate.SharedKeys.v29323,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove321),
       (EN.Certificate.SharedKeys.v37585,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove968)]⟩,
     ⟨(blockIndex 75), (blockIndex 225), ByShape.mark75, ByShape.mark225, ByShape.template91, [
       (EN.Certificate.SharedKeys.v29278,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove321),
       (EN.Certificate.SharedKeys.v37575,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove970)]⟩,
     ⟨(blockIndex 75), (blockIndex 226), ByShape.mark75, ByShape.mark226, ByShape.template91, [
       (EN.Certificate.SharedKeys.v29338,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove321),
       (EN.Certificate.SharedKeys.v37597,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove968)]⟩,
     ⟨(blockIndex 75), (blockIndex 227), ByShape.mark75, ByShape.mark227, ByShape.template91, [
       (EN.Certificate.SharedKeys.v29329,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove321),
       (EN.Certificate.SharedKeys.v37593,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove968)]⟩,
     ⟨(blockIndex 75), (blockIndex 228), ByShape.mark75, ByShape.mark228, ByShape.template91, [
       (EN.Certificate.SharedKeys.v29334,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove321),
       (EN.Certificate.SharedKeys.v37587,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove969)]⟩,
     ⟨(blockIndex 75), (blockIndex 229), ByShape.mark75, ByShape.mark229, ByShape.template91, [
       (EN.Certificate.SharedKeys.v29289,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove321),
       (EN.Certificate.SharedKeys.v37584,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove970)]⟩,
     ⟨(blockIndex 75), (blockIndex 230), ByShape.mark75, ByShape.mark230, ByShape.template91, [
       (EN.Certificate.SharedKeys.v29341,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove321),
       (EN.Certificate.SharedKeys.v37598,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove970)]⟩,
     ⟨(blockIndex 75), (blockIndex 231), ByShape.mark75, ByShape.mark231, ByShape.template91, [
       (EN.Certificate.SharedKeys.v29316,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove321),
       (EN.Certificate.SharedKeys.v37596,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove970)]⟩,
     ⟨(blockIndex 75), (blockIndex 232), ByShape.mark75, ByShape.mark232, ByShape.template91, [
       (EN.Certificate.SharedKeys.v29299,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove321),
       (EN.Certificate.SharedKeys.v37586,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove971)]⟩,
     ⟨(blockIndex 75), (blockIndex 233), ByShape.mark75, ByShape.mark233, ByShape.template91, [
       (EN.Certificate.SharedKeys.v29343,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove321),
       (EN.Certificate.SharedKeys.v37600,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove970)]⟩,
     ⟨(blockIndex 75), (blockIndex 234), ByShape.mark75, ByShape.mark234, ByShape.template92, [
       (EN.Certificate.SharedKeys.v29320,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v39091,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove974)]⟩,
     ⟨(blockIndex 75), (blockIndex 235), ByShape.mark75, ByShape.mark235, ByShape.template92, [
       (EN.Certificate.SharedKeys.v29286,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v39041,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove974)]⟩,
     ⟨(blockIndex 75), (blockIndex 236), ByShape.mark75, ByShape.mark236, ByShape.template92, [
       (EN.Certificate.SharedKeys.v29330,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v39104,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove974)]⟩,
     ⟨(blockIndex 75), (blockIndex 237), ByShape.mark75, ByShape.mark237, ByShape.template92, [
       (EN.Certificate.SharedKeys.v29329,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v39098,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove974)]⟩,
     ⟨(blockIndex 75), (blockIndex 238), ByShape.mark75, ByShape.mark238, ByShape.template92, [
       (EN.Certificate.SharedKeys.v29275,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v39053,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove974)]⟩,
     ⟨(blockIndex 75), (blockIndex 239), ByShape.mark75, ByShape.mark239, ByShape.template92, [
       (EN.Certificate.SharedKeys.v29326,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v39113,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove974)]⟩,
     ⟨(blockIndex 75), (blockIndex 240), ByShape.mark75, ByShape.mark240, ByShape.template92, [
       (EN.Certificate.SharedKeys.v29327,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v39109,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove974)]⟩,
     ⟨(blockIndex 75), (blockIndex 241), ByShape.mark75, ByShape.mark241, ByShape.template92, [
       (EN.Certificate.SharedKeys.v29305,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v39083,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove974)]⟩,
     ⟨(blockIndex 75), (blockIndex 242), ByShape.mark75, ByShape.mark242, ByShape.template92, [
       (EN.Certificate.SharedKeys.v29296,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v39064,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove974)]⟩,
     ⟨(blockIndex 75), (blockIndex 243), ByShape.mark75, ByShape.mark243, ByShape.template92, [
       (EN.Certificate.SharedKeys.v29331,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v39115,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove974)]⟩,
     ⟨(blockIndex 75), (blockIndex 244), ByShape.mark75, ByShape.mark244, ByShape.template93, [
       (EN.Certificate.SharedKeys.v31879,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove327),
       (EN.Certificate.SharedKeys.v39871,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove976)]⟩,
     ⟨(blockIndex 75), (blockIndex 245), ByShape.mark75, ByShape.mark245, ByShape.template93, [
       (EN.Certificate.SharedKeys.v31857,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove326),
       (EN.Certificate.SharedKeys.v39860,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove978)]⟩,
     ⟨(blockIndex 75), (blockIndex 246), ByShape.mark75, ByShape.mark246, ByShape.template93, [
       (EN.Certificate.SharedKeys.v31892,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove327),
       (EN.Certificate.SharedKeys.v39885,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove976)]⟩,
     ⟨(blockIndex 75), (blockIndex 247), ByShape.mark75, ByShape.mark247, ByShape.template93, [
       (EN.Certificate.SharedKeys.v31891,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove326),
       (EN.Certificate.SharedKeys.v39880,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove976)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives11808
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives1184


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 7), (blockIndex 7), ByShape.mark7, ByShape.mark7, ByShape.template102, [
      (EN.Certificate.SharedKeys.v02805,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 7), (blockIndex 8), ByShape.mark7, ByShape.mark8, ByShape.template103, [
       (EN.Certificate.SharedKeys.v05692,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 7), (blockIndex 9), ByShape.mark7, ByShape.mark9, ByShape.template102, [
       (EN.Certificate.SharedKeys.v02818,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 7), (blockIndex 10), ByShape.mark7, ByShape.mark10, ByShape.template103, [
       (EN.Certificate.SharedKeys.v05697,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 7), (blockIndex 11), ByShape.mark7, ByShape.mark11, ByShape.template102, [
       (EN.Certificate.SharedKeys.v02839,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 7), (blockIndex 12), ByShape.mark7, ByShape.mark12, ByShape.template103, [
       (EN.Certificate.SharedKeys.v05704,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 7), (blockIndex 13), ByShape.mark7, ByShape.mark13, ByShape.template102, [
       (EN.Certificate.SharedKeys.v02860,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 7), (blockIndex 14), ByShape.mark7, ByShape.mark14, ByShape.template103, [
       (EN.Certificate.SharedKeys.v05711,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 7), (blockIndex 15), ByShape.mark7, ByShape.mark15, ByShape.template103, [
       (EN.Certificate.SharedKeys.v05718,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 7), (blockIndex 16), ByShape.mark7, ByShape.mark16, ByShape.template102, [
       (EN.Certificate.SharedKeys.v02881,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 7), (blockIndex 17), ByShape.mark7, ByShape.mark17, ByShape.template103, [
       (EN.Certificate.SharedKeys.v05725,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 7), (blockIndex 18), ByShape.mark7, ByShape.mark18, ByShape.template102, [
       (EN.Certificate.SharedKeys.v02902,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 7), (blockIndex 19), ByShape.mark7, ByShape.mark19, ByShape.template103, [
       (EN.Certificate.SharedKeys.v05732,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 7), (blockIndex 20), ByShape.mark7, ByShape.mark20, ByShape.template102, [
       (EN.Certificate.SharedKeys.v02923,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 7), (blockIndex 21), ByShape.mark7, ByShape.mark21, ByShape.template103, [
       (EN.Certificate.SharedKeys.v05739,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 7), (blockIndex 22), ByShape.mark7, ByShape.mark22, ByShape.template104, [
       (EN.Certificate.SharedKeys.v02804,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 7), (blockIndex 23), ByShape.mark7, ByShape.mark23, ByShape.template105, [
       (EN.Certificate.SharedKeys.v06408,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 7), (blockIndex 24), ByShape.mark7, ByShape.mark24, ByShape.template104, [
       (EN.Certificate.SharedKeys.v02817,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 7), (blockIndex 25), ByShape.mark7, ByShape.mark25, ByShape.template105, [
       (EN.Certificate.SharedKeys.v06436,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 7), (blockIndex 26), ByShape.mark7, ByShape.mark26, ByShape.template104, [
       (EN.Certificate.SharedKeys.v02838,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 7), (blockIndex 27), ByShape.mark7, ByShape.mark27, ByShape.template105, [
       (EN.Certificate.SharedKeys.v06443,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 7), (blockIndex 28), ByShape.mark7, ByShape.mark28, ByShape.template104, [
       (EN.Certificate.SharedKeys.v02859,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 7), (blockIndex 29), ByShape.mark7, ByShape.mark29, ByShape.template105, [
       (EN.Certificate.SharedKeys.v06450,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 7), (blockIndex 30), ByShape.mark7, ByShape.mark30, ByShape.template104, [
       (EN.Certificate.SharedKeys.v02880,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 7), (blockIndex 31), ByShape.mark7, ByShape.mark31, ByShape.template105, [
       (EN.Certificate.SharedKeys.v06415,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 7), (blockIndex 32), ByShape.mark7, ByShape.mark32, ByShape.template104, [
       (EN.Certificate.SharedKeys.v02901,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 7), (blockIndex 33), ByShape.mark7, ByShape.mark33, ByShape.template105, [
       (EN.Certificate.SharedKeys.v06422,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 7), (blockIndex 34), ByShape.mark7, ByShape.mark34, ByShape.template105, [
       (EN.Certificate.SharedKeys.v06429,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 7), (blockIndex 35), ByShape.mark7, ByShape.mark35, ByShape.template104, [
       (EN.Certificate.SharedKeys.v02922,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 7), (blockIndex 36), ByShape.mark7, ByShape.mark36, ByShape.template105, [
       (EN.Certificate.SharedKeys.v06457,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 7), (blockIndex 37), ByShape.mark7, ByShape.mark37, ByShape.template106, [
       (EN.Certificate.SharedKeys.v07872,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 7), (blockIndex 38), ByShape.mark7, ByShape.mark38, ByShape.template106, [
       (EN.Certificate.SharedKeys.v07878,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives1184
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives11840


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 75), (blockIndex 248), ByShape.mark75, ByShape.mark248, ByShape.template93, [
      (EN.Certificate.SharedKeys.v31886,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove326),
      (EN.Certificate.SharedKeys.v39873,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove977)]⟩,
     ⟨(blockIndex 75), (blockIndex 249), ByShape.mark75, ByShape.mark249, ByShape.template93, [
       (EN.Certificate.SharedKeys.v31854,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove327),
       (EN.Certificate.SharedKeys.v39870,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove978)]⟩,
     ⟨(blockIndex 75), (blockIndex 250), ByShape.mark75, ByShape.mark250, ByShape.template93, [
       (EN.Certificate.SharedKeys.v31889,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove327),
       (EN.Certificate.SharedKeys.v39888,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove978)]⟩,
     ⟨(blockIndex 75), (blockIndex 251), ByShape.mark75, ByShape.mark251, ByShape.template93, [
       (EN.Certificate.SharedKeys.v31883,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove327),
       (EN.Certificate.SharedKeys.v39887,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove978)]⟩,
     ⟨(blockIndex 75), (blockIndex 252), ByShape.mark75, ByShape.mark252, ByShape.template93, [
       (EN.Certificate.SharedKeys.v31871,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove327),
       (EN.Certificate.SharedKeys.v39884,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove978)]⟩,
     ⟨(blockIndex 75), (blockIndex 253), ByShape.mark75, ByShape.mark253, ByShape.template93, [
       (EN.Certificate.SharedKeys.v31864,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove327),
       (EN.Certificate.SharedKeys.v39872,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove979)]⟩,
     ⟨(blockIndex 75), (blockIndex 254), ByShape.mark75, ByShape.mark254, ByShape.template93, [
       (EN.Certificate.SharedKeys.v31893,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove327),
       (EN.Certificate.SharedKeys.v39890,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove978)]⟩,
     ⟨(blockIndex 75), (blockIndex 255), ByShape.mark75, ByShape.mark255, ByShape.template94, [
       (EN.Certificate.SharedKeys.v37062,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove478),
       (EN.Certificate.SharedKeys.v41917,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1140)]⟩,
     ⟨(blockIndex 75), (blockIndex 256), ByShape.mark75, ByShape.mark256, ByShape.template94, [
       (EN.Certificate.SharedKeys.v37065,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove478),
       (EN.Certificate.SharedKeys.v41918,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1141)]⟩,
     ⟨(blockIndex 75), (blockIndex 257), ByShape.mark75, ByShape.mark257, ByShape.template94, [
       (EN.Certificate.SharedKeys.v37067,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove478),
       (EN.Certificate.SharedKeys.v41922,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1138)]⟩,
     ⟨(blockIndex 75), (blockIndex 258), ByShape.mark75, ByShape.mark258, ByShape.template94, [
       (EN.Certificate.SharedKeys.v37069,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove478),
       (EN.Certificate.SharedKeys.v41923,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1139)]⟩,
     ⟨(blockIndex 75), (blockIndex 259), ByShape.mark75, ByShape.mark259, ByShape.template94, [
       (EN.Certificate.SharedKeys.v37056,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove478),
       (EN.Certificate.SharedKeys.v41916,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1142)]⟩,
     ⟨(blockIndex 75), (blockIndex 260), ByShape.mark75, ByShape.mark260, ByShape.template94, [
       (EN.Certificate.SharedKeys.v37061,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove478),
       (EN.Certificate.SharedKeys.v41919,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1142)]⟩,
     ⟨(blockIndex 75), (blockIndex 261), ByShape.mark75, ByShape.mark261, ByShape.template94, [
       (EN.Certificate.SharedKeys.v37064,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove478),
       (EN.Certificate.SharedKeys.v41921,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1143)]⟩,
     ⟨(blockIndex 75), (blockIndex 262), ByShape.mark75, ByShape.mark262, ByShape.template94, [
       (EN.Certificate.SharedKeys.v37068,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove478),
       (EN.Certificate.SharedKeys.v41910,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1142)]⟩,
     ⟨(blockIndex 75), (blockIndex 263), ByShape.mark75, ByShape.mark263, ByShape.template94, [
       (EN.Certificate.SharedKeys.v37070,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove478),
       (EN.Certificate.SharedKeys.v41912,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1143)]⟩,
     ⟨(blockIndex 75), (blockIndex 264), ByShape.mark75, ByShape.mark264, ByShape.template95, [
       (EN.Certificate.SharedKeys.v38840,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove482),
       (EN.Certificate.SharedKeys.v41956,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1146)]⟩,
     ⟨(blockIndex 75), (blockIndex 265), ByShape.mark75, ByShape.mark265, ByShape.template95, [
       (EN.Certificate.SharedKeys.v38843,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove483),
       (EN.Certificate.SharedKeys.v41958,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1147)]⟩,
     ⟨(blockIndex 75), (blockIndex 266), ByShape.mark75, ByShape.mark266, ByShape.template95, [
       (EN.Certificate.SharedKeys.v38855,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove482),
       (EN.Certificate.SharedKeys.v41963,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1146)]⟩,
     ⟨(blockIndex 75), (blockIndex 267), ByShape.mark75, ByShape.mark267, ByShape.template95, [
       (EN.Certificate.SharedKeys.v38856,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove482),
       (EN.Certificate.SharedKeys.v41965,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1147)]⟩,
     ⟨(blockIndex 75), (blockIndex 268), ByShape.mark75, ByShape.mark268, ByShape.template95, [
       (EN.Certificate.SharedKeys.v38854,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove482),
       (EN.Certificate.SharedKeys.v41931,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1146)]⟩,
     ⟨(blockIndex 75), (blockIndex 269), ByShape.mark75, ByShape.mark269, ByShape.template95, [
       (EN.Certificate.SharedKeys.v38834,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove482),
       (EN.Certificate.SharedKeys.v41968,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1146)]⟩,
     ⟨(blockIndex 75), (blockIndex 270), ByShape.mark75, ByShape.mark270, ByShape.template95, [
       (EN.Certificate.SharedKeys.v38850,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove482),
       (EN.Certificate.SharedKeys.v41973,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1146)]⟩,
     ⟨(blockIndex 75), (blockIndex 271), ByShape.mark75, ByShape.mark271, ByShape.template95, [
       (EN.Certificate.SharedKeys.v38852,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove482),
       (EN.Certificate.SharedKeys.v41974,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1146)]⟩,
     ⟨(blockIndex 75), (blockIndex 272), ByShape.mark75, ByShape.mark272, ByShape.template95, [
       (EN.Certificate.SharedKeys.v38857,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove482),
       (EN.Certificate.SharedKeys.v41947,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1146)]⟩,
     ⟨(blockIndex 75), (blockIndex 273), ByShape.mark75, ByShape.mark273, ByShape.template95, [
       (EN.Certificate.SharedKeys.v38858,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove482),
       (EN.Certificate.SharedKeys.v41949,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1147)]⟩,
     ⟨(blockIndex 75), (blockIndex 274), ByShape.mark75, ByShape.mark274, ByShape.template96, [
       (EN.Certificate.SharedKeys.v37330,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove486),
       (EN.Certificate.SharedKeys.v41953,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1150)]⟩,
     ⟨(blockIndex 75), (blockIndex 275), ByShape.mark75, ByShape.mark275, ByShape.template96, [
       (EN.Certificate.SharedKeys.v37351,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove486),
       (EN.Certificate.SharedKeys.v41961,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1151)]⟩,
     ⟨(blockIndex 75), (blockIndex 276), ByShape.mark75, ByShape.mark276, ByShape.template96, [
       (EN.Certificate.SharedKeys.v37354,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove486),
       (EN.Certificate.SharedKeys.v41964,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1151)]⟩,
     ⟨(blockIndex 75), (blockIndex 277), ByShape.mark75, ByShape.mark277, ByShape.template96, [
       (EN.Certificate.SharedKeys.v37355,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove486),
       (EN.Certificate.SharedKeys.v41965,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1151)]⟩,
     ⟨(blockIndex 75), (blockIndex 278), ByShape.mark75, ByShape.mark278, ByShape.template96, [
       (EN.Certificate.SharedKeys.v37319,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove486),
       (EN.Certificate.SharedKeys.v41952,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1151)]⟩,
     ⟨(blockIndex 75), (blockIndex 279), ByShape.mark75, ByShape.mark279, ByShape.template96, [
       (EN.Certificate.SharedKeys.v37349,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove486),
       (EN.Certificate.SharedKeys.v41959,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1151)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives11840
end
end
end

/- ENReplay.Batches.ProofsBlock345.B0012 -/
section
section
section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives11872


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 75), (blockIndex 280), ByShape.mark75, ByShape.mark280, ByShape.template96, [
      (EN.Certificate.SharedKeys.v37340,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove486),
      (EN.Certificate.SharedKeys.v41928,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1151)]⟩,
     ⟨(blockIndex 75), (blockIndex 281), ByShape.mark75, ByShape.mark281, ByShape.template96, [
       (EN.Certificate.SharedKeys.v37352,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove486),
       (EN.Certificate.SharedKeys.v41962,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1151)]⟩,
     ⟨(blockIndex 75), (blockIndex 282), ByShape.mark75, ByShape.mark282, ByShape.template96, [
       (EN.Certificate.SharedKeys.v37356,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove486),
       (EN.Certificate.SharedKeys.v41935,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1151)]⟩,
     ⟨(blockIndex 75), (blockIndex 283), ByShape.mark75, ByShape.mark283, ByShape.template96, [
       (EN.Certificate.SharedKeys.v37357,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove486),
       (EN.Certificate.SharedKeys.v41943,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1151)]⟩,
     ⟨(blockIndex 75), (blockIndex 284), ByShape.mark75, ByShape.mark284, ByShape.template97, [
       (EN.Certificate.SharedKeys.v39047,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove488),
       (EN.Certificate.SharedKeys.v42010,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1154)]⟩,
     ⟨(blockIndex 75), (blockIndex 285), ByShape.mark75, ByShape.mark285, ByShape.template97, [
       (EN.Certificate.SharedKeys.v39070,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove488),
       (EN.Certificate.SharedKeys.v42017,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1153)]⟩,
     ⟨(blockIndex 75), (blockIndex 286), ByShape.mark75, ByShape.mark286, ByShape.template97, [
       (EN.Certificate.SharedKeys.v39074,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove488),
       (EN.Certificate.SharedKeys.v42023,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1153)]⟩,
     ⟨(blockIndex 75), (blockIndex 287), ByShape.mark75, ByShape.mark287, ByShape.template97, [
       (EN.Certificate.SharedKeys.v39075,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove488),
       (EN.Certificate.SharedKeys.v42027,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1153)]⟩,
     ⟨(blockIndex 75), (blockIndex 288), ByShape.mark75, ByShape.mark288, ByShape.template97, [
       (EN.Certificate.SharedKeys.v39073,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove488),
       (EN.Certificate.SharedKeys.v41986,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1153)]⟩,
     ⟨(blockIndex 75), (blockIndex 289), ByShape.mark75, ByShape.mark289, ByShape.template97, [
       (EN.Certificate.SharedKeys.v39035,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove488),
       (EN.Certificate.SharedKeys.v42014,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1154)]⟩,
     ⟨(blockIndex 75), (blockIndex 290), ByShape.mark75, ByShape.mark290, ByShape.template97, [
       (EN.Certificate.SharedKeys.v39068,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove488),
       (EN.Certificate.SharedKeys.v42026,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1154)]⟩,
     ⟨(blockIndex 75), (blockIndex 291), ByShape.mark75, ByShape.mark291, ByShape.template97, [
       (EN.Certificate.SharedKeys.v39058,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove488),
       (EN.Certificate.SharedKeys.v41983,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1154)]⟩,
     ⟨(blockIndex 75), (blockIndex 292), ByShape.mark75, ByShape.mark292, ByShape.template97, [
       (EN.Certificate.SharedKeys.v39071,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove488),
       (EN.Certificate.SharedKeys.v42028,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1154)]⟩,
     ⟨(blockIndex 75), (blockIndex 293), ByShape.mark75, ByShape.mark293, ByShape.template97, [
       (EN.Certificate.SharedKeys.v39076,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove488),
       (EN.Certificate.SharedKeys.v41995,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1154)]⟩,
     ⟨(blockIndex 75), (blockIndex 294), ByShape.mark75, ByShape.mark294, ByShape.template97, [
       (EN.Certificate.SharedKeys.v39077,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove488),
       (EN.Certificate.SharedKeys.v42005,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1154)]⟩,
     ⟨(blockIndex 75), (blockIndex 295), ByShape.mark75, ByShape.mark295, ByShape.template98, [
       (EN.Certificate.SharedKeys.v37367,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove508),
       (EN.Certificate.SharedKeys.v41967,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1183)]⟩,
     ⟨(blockIndex 75), (blockIndex 296), ByShape.mark75, ByShape.mark296, ByShape.template98, [
       (EN.Certificate.SharedKeys.v37333,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove508),
       (EN.Certificate.SharedKeys.v41957,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1182)]⟩,
     ⟨(blockIndex 75), (blockIndex 297), ByShape.mark75, ByShape.mark297, ByShape.template98, [
       (EN.Certificate.SharedKeys.v37376,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove508),
       (EN.Certificate.SharedKeys.v41972,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1183)]⟩,
     ⟨(blockIndex 75), (blockIndex 298), ByShape.mark75, ByShape.mark298, ByShape.template98, [
       (EN.Certificate.SharedKeys.v37375,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove508),
       (EN.Certificate.SharedKeys.v41971,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1182)]⟩,
     ⟨(blockIndex 75), (blockIndex 299), ByShape.mark75, ByShape.mark299, ByShape.template98, [
       (EN.Certificate.SharedKeys.v37322,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove508),
       (EN.Certificate.SharedKeys.v41955,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1183)]⟩,
     ⟨(blockIndex 75), (blockIndex 300), ByShape.mark75, ByShape.mark300, ByShape.template98, [
       (EN.Certificate.SharedKeys.v37373,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove508),
       (EN.Certificate.SharedKeys.v41969,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1183)]⟩,
     ⟨(blockIndex 75), (blockIndex 301), ByShape.mark75, ByShape.mark301, ByShape.template98, [
       (EN.Certificate.SharedKeys.v37352,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove508),
       (EN.Certificate.SharedKeys.v41962,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1183)]⟩,
     ⟨(blockIndex 75), (blockIndex 302), ByShape.mark75, ByShape.mark302, ByShape.template98, [
       (EN.Certificate.SharedKeys.v37343,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove508),
       (EN.Certificate.SharedKeys.v41930,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1183)]⟩,
     ⟨(blockIndex 75), (blockIndex 303), ByShape.mark75, ByShape.mark303, ByShape.template98, [
       (EN.Certificate.SharedKeys.v37378,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove508),
       (EN.Certificate.SharedKeys.v41946,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1183)]⟩,
     ⟨(blockIndex 75), (blockIndex 304), ByShape.mark75, ByShape.mark304, ByShape.template98, [
       (EN.Certificate.SharedKeys.v37377,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove508),
       (EN.Certificate.SharedKeys.v41937,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1183)]⟩,
     ⟨(blockIndex 75), (blockIndex 305), ByShape.mark75, ByShape.mark305, ByShape.template99, [
       (EN.Certificate.SharedKeys.v39088,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove510),
       (EN.Certificate.SharedKeys.v42019,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1185)]⟩,
     ⟨(blockIndex 75), (blockIndex 306), ByShape.mark75, ByShape.mark306, ByShape.template99, [
       (EN.Certificate.SharedKeys.v39050,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove510),
       (EN.Certificate.SharedKeys.v42011,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1186)]⟩,
     ⟨(blockIndex 75), (blockIndex 307), ByShape.mark75, ByShape.mark307, ByShape.template99, [
       (EN.Certificate.SharedKeys.v39099,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove510),
       (EN.Certificate.SharedKeys.v42029,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1185)]⟩,
     ⟨(blockIndex 75), (blockIndex 308), ByShape.mark75, ByShape.mark308, ByShape.template99, [
       (EN.Certificate.SharedKeys.v39098,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove510),
       (EN.Certificate.SharedKeys.v42025,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1185)]⟩,
     ⟨(blockIndex 75), (blockIndex 309), ByShape.mark75, ByShape.mark309, ByShape.template99, [
       (EN.Certificate.SharedKeys.v39097,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove510),
       (EN.Certificate.SharedKeys.v41988,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1185)]⟩,
     ⟨(blockIndex 75), (blockIndex 310), ByShape.mark75, ByShape.mark310, ByShape.template99, [
       (EN.Certificate.SharedKeys.v39038,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove510),
       (EN.Certificate.SharedKeys.v42018,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1186)]⟩,
     ⟨(blockIndex 75), (blockIndex 311), ByShape.mark75, ByShape.mark311, ByShape.template99, [
       (EN.Certificate.SharedKeys.v39095,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove510),
       (EN.Certificate.SharedKeys.v42030,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1186)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives11872
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives11904


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 75), (blockIndex 312), ByShape.mark75, ByShape.mark312, ByShape.template99, [
      (EN.Certificate.SharedKeys.v39071,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove510),
      (EN.Certificate.SharedKeys.v42028,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1186)]⟩,
     ⟨(blockIndex 75), (blockIndex 313), ByShape.mark75, ByShape.mark313, ByShape.template99, [
       (EN.Certificate.SharedKeys.v39061,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove510),
       (EN.Certificate.SharedKeys.v41987,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1186)]⟩,
     ⟨(blockIndex 75), (blockIndex 314), ByShape.mark75, ByShape.mark314, ByShape.template99, [
       (EN.Certificate.SharedKeys.v39101,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove510),
       (EN.Certificate.SharedKeys.v42006,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1186)]⟩,
     ⟨(blockIndex 75), (blockIndex 315), ByShape.mark75, ByShape.mark315, ByShape.template99, [
       (EN.Certificate.SharedKeys.v39100,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove510),
       (EN.Certificate.SharedKeys.v41999,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1186)]⟩,
     ⟨(blockIndex 75), (blockIndex 316), ByShape.mark75, ByShape.mark316, ByShape.template100, [
       (EN.Certificate.SharedKeys.v37578,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove513),
       (EN.Certificate.SharedKeys.v42013,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1188)]⟩,
     ⟨(blockIndex 75), (blockIndex 317), ByShape.mark75, ByShape.mark317, ByShape.template100, [
       (EN.Certificate.SharedKeys.v37582,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove514),
       (EN.Certificate.SharedKeys.v42016,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1189)]⟩,
     ⟨(blockIndex 75), (blockIndex 318), ByShape.mark75, ByShape.mark318, ByShape.template100, [
       (EN.Certificate.SharedKeys.v37592,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove513),
       (EN.Certificate.SharedKeys.v42024,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1188)]⟩,
     ⟨(blockIndex 75), (blockIndex 319), ByShape.mark75, ByShape.mark319, ByShape.template100, [
       (EN.Certificate.SharedKeys.v37593,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove513),
       (EN.Certificate.SharedKeys.v42025,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1188)]⟩,
     ⟨(blockIndex 75), (blockIndex 320), ByShape.mark75, ByShape.mark320, ByShape.template100, [
       (EN.Certificate.SharedKeys.v37573,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove513),
       (EN.Certificate.SharedKeys.v42009,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1188)]⟩,
     ⟨(blockIndex 75), (blockIndex 321), ByShape.mark75, ByShape.mark321, ByShape.template100, [
       (EN.Certificate.SharedKeys.v37588,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove513),
       (EN.Certificate.SharedKeys.v42020,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1188)]⟩,
     ⟨(blockIndex 75), (blockIndex 322), ByShape.mark75, ByShape.mark322, ByShape.template100, [
       (EN.Certificate.SharedKeys.v37578,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove515),
       (EN.Certificate.SharedKeys.v41982,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1188)]⟩,
     ⟨(blockIndex 75), (blockIndex 323), ByShape.mark75, ByShape.mark323, ByShape.template100, [
       (EN.Certificate.SharedKeys.v37590,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove513),
       (EN.Certificate.SharedKeys.v42022,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1188)]⟩,
     ⟨(blockIndex 75), (blockIndex 324), ByShape.mark75, ByShape.mark324, ByShape.template100, [
       (EN.Certificate.SharedKeys.v37582,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove516),
       (EN.Certificate.SharedKeys.v41985,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1189)]⟩,
     ⟨(blockIndex 75), (blockIndex 325), ByShape.mark75, ByShape.mark325, ByShape.template100, [
       (EN.Certificate.SharedKeys.v37592,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove515),
       (EN.Certificate.SharedKeys.v41994,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1188)]⟩,
     ⟨(blockIndex 75), (blockIndex 326), ByShape.mark75, ByShape.mark326, ByShape.template100, [
       (EN.Certificate.SharedKeys.v37593,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove515),
       (EN.Certificate.SharedKeys.v41997,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1189)]⟩,
     ⟨(blockIndex 75), (blockIndex 327), ByShape.mark75, ByShape.mark327, ByShape.template101, [
       (EN.Certificate.SharedKeys.v39863,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove519),
       (EN.Certificate.SharedKeys.v42051,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1196)]⟩,
     ⟨(blockIndex 75), (blockIndex 328), ByShape.mark75, ByShape.mark328, ByShape.template101, [
       (EN.Certificate.SharedKeys.v39867,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove520),
       (EN.Certificate.SharedKeys.v42052,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1197)]⟩,
     ⟨(blockIndex 75), (blockIndex 329), ByShape.mark75, ByShape.mark329, ByShape.template101, [
       (EN.Certificate.SharedKeys.v39879,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove519),
       (EN.Certificate.SharedKeys.v42056,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1194)]⟩,
     ⟨(blockIndex 75), (blockIndex 330), ByShape.mark75, ByShape.mark330, ByShape.template101, [
       (EN.Certificate.SharedKeys.v39880,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove519),
       (EN.Certificate.SharedKeys.v42057,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1195)]⟩,
     ⟨(blockIndex 75), (blockIndex 331), ByShape.mark75, ByShape.mark331, ByShape.template101, [
       (EN.Certificate.SharedKeys.v39878,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove519),
       (EN.Certificate.SharedKeys.v42040,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1194)]⟩,
     ⟨(blockIndex 75), (blockIndex 332), ByShape.mark75, ByShape.mark332, ByShape.template101, [
       (EN.Certificate.SharedKeys.v39857,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove519),
       (EN.Certificate.SharedKeys.v42050,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1198)]⟩,
     ⟨(blockIndex 75), (blockIndex 333), ByShape.mark75, ByShape.mark333, ByShape.template101, [
       (EN.Certificate.SharedKeys.v39874,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove519),
       (EN.Certificate.SharedKeys.v42053,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1198)]⟩,
     ⟨(blockIndex 75), (blockIndex 334), ByShape.mark75, ByShape.mark334, ByShape.template101, [
       (EN.Certificate.SharedKeys.v39863,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove521),
       (EN.Certificate.SharedKeys.v42037,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1198)]⟩,
     ⟨(blockIndex 75), (blockIndex 335), ByShape.mark75, ByShape.mark335, ByShape.template101, [
       (EN.Certificate.SharedKeys.v39876,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove519),
       (EN.Certificate.SharedKeys.v42055,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1199)]⟩,
     ⟨(blockIndex 75), (blockIndex 336), ByShape.mark75, ByShape.mark336, ByShape.template101, [
       (EN.Certificate.SharedKeys.v39867,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove522),
       (EN.Certificate.SharedKeys.v42039,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1199)]⟩,
     ⟨(blockIndex 75), (blockIndex 337), ByShape.mark75, ByShape.mark337, ByShape.template101, [
       (EN.Certificate.SharedKeys.v39879,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove521),
       (EN.Certificate.SharedKeys.v42044,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1198)]⟩,
     ⟨(blockIndex 75), (blockIndex 338), ByShape.mark75, ByShape.mark338, ByShape.template101, [
       (EN.Certificate.SharedKeys.v39880,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove521),
       (EN.Certificate.SharedKeys.v42046,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1199)]⟩,
     ⟨(blockIndex 76), (blockIndex 76), ByShape.mark76, ByShape.mark76, ByShape.template74, [
       (EN.Certificate.SharedKeys.v20456,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove123),
       (EN.Certificate.SharedKeys.v31721,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove770)]⟩,
     ⟨(blockIndex 76), (blockIndex 77), ByShape.mark76, ByShape.mark77, ByShape.template74, [
       (EN.Certificate.SharedKeys.v20452,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove125),
       (EN.Certificate.SharedKeys.v31725,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove770)]⟩,
     ⟨(blockIndex 76), (blockIndex 78), ByShape.mark76, ByShape.mark78, ByShape.template74, [
       (EN.Certificate.SharedKeys.v20458,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove123),
       (EN.Certificate.SharedKeys.v31724,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove770)]⟩,
     ⟨(blockIndex 76), (blockIndex 79), ByShape.mark76, ByShape.mark79, ByShape.template75, [
       (EN.Certificate.SharedKeys.v21261,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove129),
       (EN.Certificate.SharedKeys.v31854,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove773)]⟩,
     ⟨(blockIndex 76), (blockIndex 80), ByShape.mark76, ByShape.mark80, ByShape.template75, [
       (EN.Certificate.SharedKeys.v21264,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove128),
       (EN.Certificate.SharedKeys.v31857,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove774)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives11904
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives11936


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 76), (blockIndex 81), ByShape.mark76, ByShape.mark81, ByShape.template75, [
      (EN.Certificate.SharedKeys.v21272,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove127),
      (EN.Certificate.SharedKeys.v31871,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove773)]⟩,
     ⟨(blockIndex 76), (blockIndex 82), ByShape.mark76, ByShape.mark82, ByShape.template75, [
       (EN.Certificate.SharedKeys.v21273,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove129),
       (EN.Certificate.SharedKeys.v31874,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove774)]⟩,
     ⟨(blockIndex 76), (blockIndex 83), ByShape.mark76, ByShape.mark83, ByShape.template75, [
       (EN.Certificate.SharedKeys.v21268,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove127),
       (EN.Certificate.SharedKeys.v31864,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove773)]⟩,
     ⟨(blockIndex 76), (blockIndex 84), ByShape.mark76, ByShape.mark84, ByShape.template75, [
       (EN.Certificate.SharedKeys.v21262,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove131),
       (EN.Certificate.SharedKeys.v31879,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove773)]⟩,
     ⟨(blockIndex 76), (blockIndex 85), ByShape.mark76, ByShape.mark85, ByShape.template75, [
       (EN.Certificate.SharedKeys.v21271,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove129),
       (EN.Certificate.SharedKeys.v31890,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove773)]⟩,
     ⟨(blockIndex 76), (blockIndex 86), ByShape.mark76, ByShape.mark86, ByShape.template75, [
       (EN.Certificate.SharedKeys.v21266,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove129),
       (EN.Certificate.SharedKeys.v31883,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove773)]⟩,
     ⟨(blockIndex 76), (blockIndex 87), ByShape.mark76, ByShape.mark87, ByShape.template75, [
       (EN.Certificate.SharedKeys.v21273,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove132),
       (EN.Certificate.SharedKeys.v31892,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove773)]⟩,
     ⟨(blockIndex 76), (blockIndex 88), ByShape.mark76, ByShape.mark88, ByShape.template75, [
       (EN.Certificate.SharedKeys.v21269,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove132),
       (EN.Certificate.SharedKeys.v31886,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove774)]⟩,
     ⟨(blockIndex 76), (blockIndex 89), ByShape.mark76, ByShape.mark89, ByShape.template76, [
       (EN.Certificate.SharedKeys.v10229,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove12)]⟩,
     ⟨(blockIndex 76), (blockIndex 90), ByShape.mark76, ByShape.mark90, ByShape.template77, [
       (EN.Certificate.SharedKeys.v26445,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove157),
       (EN.Certificate.SharedKeys.v37056,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove795)]⟩,
     ⟨(blockIndex 76), (blockIndex 91), ByShape.mark76, ByShape.mark91, ByShape.template76, [
       (EN.Certificate.SharedKeys.v10241,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove11)]⟩,
     ⟨(blockIndex 76), (blockIndex 92), ByShape.mark76, ByShape.mark92, ByShape.template77, [
       (EN.Certificate.SharedKeys.v26452,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove157),
       (EN.Certificate.SharedKeys.v37065,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove795)]⟩,
     ⟨(blockIndex 76), (blockIndex 93), ByShape.mark76, ByShape.mark93, ByShape.template76, [
       (EN.Certificate.SharedKeys.v10261,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove10)]⟩,
     ⟨(blockIndex 76), (blockIndex 94), ByShape.mark76, ByShape.mark94, ByShape.template77, [
       (EN.Certificate.SharedKeys.v26433,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove157),
       (EN.Certificate.SharedKeys.v37064,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove794)]⟩,
     ⟨(blockIndex 76), (blockIndex 95), ByShape.mark76, ByShape.mark95, ByShape.template76, [
       (EN.Certificate.SharedKeys.v10267,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove12)]⟩,
     ⟨(blockIndex 76), (blockIndex 96), ByShape.mark76, ByShape.mark96, ByShape.template77, [
       (EN.Certificate.SharedKeys.v26453,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove157),
       (EN.Certificate.SharedKeys.v37066,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove795)]⟩,
     ⟨(blockIndex 76), (blockIndex 97), ByShape.mark76, ByShape.mark97, ByShape.template76, [
       (EN.Certificate.SharedKeys.v10236,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 76), (blockIndex 98), ByShape.mark76, ByShape.mark98, ByShape.template77, [
       (EN.Certificate.SharedKeys.v26446,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove158),
       (EN.Certificate.SharedKeys.v37062,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove795)]⟩,
     ⟨(blockIndex 76), (blockIndex 99), ByShape.mark76, ByShape.mark99, ByShape.template76, [
       (EN.Certificate.SharedKeys.v10256,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove12)]⟩,
     ⟨(blockIndex 76), (blockIndex 100), ByShape.mark76, ByShape.mark100, ByShape.template77, [
       (EN.Certificate.SharedKeys.v26451,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove157),
       (EN.Certificate.SharedKeys.v37063,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove795)]⟩,
     ⟨(blockIndex 76), (blockIndex 101), ByShape.mark76, ByShape.mark101, ByShape.template76, [
       (EN.Certificate.SharedKeys.v10266,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove15)]⟩,
     ⟨(blockIndex 76), (blockIndex 102), ByShape.mark76, ByShape.mark102, ByShape.template77, [
       (EN.Certificate.SharedKeys.v26434,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove158),
       (EN.Certificate.SharedKeys.v37067,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove795)]⟩,
     ⟨(blockIndex 76), (blockIndex 103), ByShape.mark76, ByShape.mark103, ByShape.template77, [
       (EN.Certificate.SharedKeys.v26440,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove157),
       (EN.Certificate.SharedKeys.v37068,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove795)]⟩,
     ⟨(blockIndex 76), (blockIndex 104), ByShape.mark76, ByShape.mark104, ByShape.template78, [
       (EN.Certificate.SharedKeys.v28373,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove160),
       (EN.Certificate.SharedKeys.v37322,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove797)]⟩,
     ⟨(blockIndex 76), (blockIndex 105), ByShape.mark76, ByShape.mark105, ByShape.template78, [
       (EN.Certificate.SharedKeys.v28392,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove160),
       (EN.Certificate.SharedKeys.v37333,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove797)]⟩,
     ⟨(blockIndex 76), (blockIndex 106), ByShape.mark76, ByShape.mark106, ByShape.template78, [
       (EN.Certificate.SharedKeys.v28383,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove160),
       (EN.Certificate.SharedKeys.v37352,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove797)]⟩,
     ⟨(blockIndex 76), (blockIndex 107), ByShape.mark76, ByShape.mark107, ByShape.template78, [
       (EN.Certificate.SharedKeys.v28407,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove160),
       (EN.Certificate.SharedKeys.v37360,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove797)]⟩,
     ⟨(blockIndex 76), (blockIndex 108), ByShape.mark76, ByShape.mark108, ByShape.template78, [
       (EN.Certificate.SharedKeys.v28400,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove160),
       (EN.Certificate.SharedKeys.v37343,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove797)]⟩,
     ⟨(blockIndex 76), (blockIndex 109), ByShape.mark76, ByShape.mark109, ByShape.template78, [
       (EN.Certificate.SharedKeys.v28413,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove160),
       (EN.Certificate.SharedKeys.v37367,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove797)]⟩,
     ⟨(blockIndex 76), (blockIndex 110), ByShape.mark76, ByShape.mark110, ByShape.template78, [
       (EN.Certificate.SharedKeys.v28419,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove160),
       (EN.Certificate.SharedKeys.v37374,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove797)]⟩,
     ⟨(blockIndex 76), (blockIndex 111), ByShape.mark76, ByShape.mark111, ByShape.template78, [
       (EN.Certificate.SharedKeys.v28420,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove160),
       (EN.Certificate.SharedKeys.v37376,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove797)]⟩,
     ⟨(blockIndex 76), (blockIndex 112), ByShape.mark76, ByShape.mark112, ByShape.template78, [
       (EN.Certificate.SharedKeys.v28421,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove160),
       (EN.Certificate.SharedKeys.v37378,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove797)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives11936
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives11968


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 76), (blockIndex 113), ByShape.mark76, ByShape.mark113, ByShape.template79, [
      (EN.Certificate.SharedKeys.v27339,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove162),
      (EN.Certificate.SharedKeys.v37319,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove800)]⟩,
     ⟨(blockIndex 76), (blockIndex 114), ByShape.mark76, ByShape.mark114, ByShape.template79, [
       (EN.Certificate.SharedKeys.v27355,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove162),
       (EN.Certificate.SharedKeys.v37351,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove800)]⟩,
     ⟨(blockIndex 76), (blockIndex 115), ByShape.mark76, ByShape.mark115, ByShape.template79, [
       (EN.Certificate.SharedKeys.v27356,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove162),
       (EN.Certificate.SharedKeys.v37352,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove800)]⟩,
     ⟨(blockIndex 76), (blockIndex 116), ByShape.mark76, ByShape.mark116, ByShape.template79, [
       (EN.Certificate.SharedKeys.v27357,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove162),
       (EN.Certificate.SharedKeys.v37353,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove800)]⟩,
     ⟨(blockIndex 76), (blockIndex 117), ByShape.mark76, ByShape.mark117, ByShape.template79, [
       (EN.Certificate.SharedKeys.v27340,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove163),
       (EN.Certificate.SharedKeys.v37330,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove800)]⟩,
     ⟨(blockIndex 76), (blockIndex 118), ByShape.mark76, ByShape.mark118, ByShape.template79, [
       (EN.Certificate.SharedKeys.v27354,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove162),
       (EN.Certificate.SharedKeys.v37350,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove800)]⟩,
     ⟨(blockIndex 76), (blockIndex 119), ByShape.mark76, ByShape.mark119, ByShape.template79, [
       (EN.Certificate.SharedKeys.v27348,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove162),
       (EN.Certificate.SharedKeys.v37340,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove800)]⟩,
     ⟨(blockIndex 76), (blockIndex 120), ByShape.mark76, ByShape.mark120, ByShape.template79, [
       (EN.Certificate.SharedKeys.v27358,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove162),
       (EN.Certificate.SharedKeys.v37354,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove800)]⟩,
     ⟨(blockIndex 76), (blockIndex 121), ByShape.mark76, ByShape.mark121, ByShape.template79, [
       (EN.Certificate.SharedKeys.v27360,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove162),
       (EN.Certificate.SharedKeys.v37356,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove800)]⟩,
     ⟨(blockIndex 76), (blockIndex 122), ByShape.mark76, ByShape.mark122, ByShape.template80, [
       (EN.Certificate.SharedKeys.v29272,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove165),
       (EN.Certificate.SharedKeys.v37573,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove805)]⟩,
     ⟨(blockIndex 76), (blockIndex 123), ByShape.mark76, ByShape.mark123, ByShape.template80, [
       (EN.Certificate.SharedKeys.v29304,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove165),
       (EN.Certificate.SharedKeys.v37582,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove803)]⟩,
     ⟨(blockIndex 76), (blockIndex 124), ByShape.mark76, ByShape.mark124, ByShape.template80, [
       (EN.Certificate.SharedKeys.v29305,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove165),
       (EN.Certificate.SharedKeys.v37590,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove803)]⟩,
     ⟨(blockIndex 76), (blockIndex 125), ByShape.mark76, ByShape.mark125, ByShape.template80, [
       (EN.Certificate.SharedKeys.v29307,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove165),
       (EN.Certificate.SharedKeys.v37591,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove805)]⟩,
     ⟨(blockIndex 76), (blockIndex 126), ByShape.mark76, ByShape.mark126, ByShape.template80, [
       (EN.Certificate.SharedKeys.v29306,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove165),
       (EN.Certificate.SharedKeys.v37582,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove804)]⟩,
     ⟨(blockIndex 76), (blockIndex 127), ByShape.mark76, ByShape.mark127, ByShape.template80, [
       (EN.Certificate.SharedKeys.v29283,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove165),
       (EN.Certificate.SharedKeys.v37578,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove805)]⟩,
     ⟨(blockIndex 76), (blockIndex 128), ByShape.mark76, ByShape.mark128, ByShape.template80, [
       (EN.Certificate.SharedKeys.v29303,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove165),
       (EN.Certificate.SharedKeys.v37589,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove805)]⟩,
     ⟨(blockIndex 76), (blockIndex 129), ByShape.mark76, ByShape.mark129, ByShape.template80, [
       (EN.Certificate.SharedKeys.v29293,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove165),
       (EN.Certificate.SharedKeys.v37578,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove806)]⟩,
     ⟨(blockIndex 76), (blockIndex 130), ByShape.mark76, ByShape.mark130, ByShape.template80, [
       (EN.Certificate.SharedKeys.v29308,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove165),
       (EN.Certificate.SharedKeys.v37592,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove805)]⟩,
     ⟨(blockIndex 76), (blockIndex 131), ByShape.mark76, ByShape.mark131, ByShape.template80, [
       (EN.Certificate.SharedKeys.v29310,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove165),
       (EN.Certificate.SharedKeys.v37592,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove806)]⟩,
     ⟨(blockIndex 76), (blockIndex 132), ByShape.mark76, ByShape.mark132, ByShape.template81, [
       (EN.Certificate.SharedKeys.v28414,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove193),
       (EN.Certificate.SharedKeys.v38834,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove824)]⟩,
     ⟨(blockIndex 76), (blockIndex 133), ByShape.mark76, ByShape.mark133, ByShape.template81, [
       (EN.Certificate.SharedKeys.v28393,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove193),
       (EN.Certificate.SharedKeys.v38843,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove823)]⟩,
     ⟨(blockIndex 76), (blockIndex 134), ByShape.mark76, ByShape.mark134, ByShape.template81, [
       (EN.Certificate.SharedKeys.v28424,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove193),
       (EN.Certificate.SharedKeys.v38852,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove823)]⟩,
     ⟨(blockIndex 76), (blockIndex 135), ByShape.mark76, ByShape.mark135, ByShape.template81, [
       (EN.Certificate.SharedKeys.v28426,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove193),
       (EN.Certificate.SharedKeys.v38853,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove824)]⟩,
     ⟨(blockIndex 76), (blockIndex 136), ByShape.mark76, ByShape.mark136, ByShape.template81, [
       (EN.Certificate.SharedKeys.v28374,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove193),
       (EN.Certificate.SharedKeys.v38840,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove824)]⟩,
     ⟨(blockIndex 76), (blockIndex 137), ByShape.mark76, ByShape.mark137, ByShape.template81, [
       (EN.Certificate.SharedKeys.v28419,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove193),
       (EN.Certificate.SharedKeys.v38851,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove824)]⟩,
     ⟨(blockIndex 76), (blockIndex 138), ByShape.mark76, ByShape.mark138, ByShape.template81, [
       (EN.Certificate.SharedKeys.v28384,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove193),
       (EN.Certificate.SharedKeys.v38855,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove824)]⟩,
     ⟨(blockIndex 76), (blockIndex 139), ByShape.mark76, ByShape.mark139, ByShape.template81, [
       (EN.Certificate.SharedKeys.v28401,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove193),
       (EN.Certificate.SharedKeys.v38854,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove824)]⟩,
     ⟨(blockIndex 76), (blockIndex 140), ByShape.mark76, ByShape.mark140, ByShape.template81, [
       (EN.Certificate.SharedKeys.v28425,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove193),
       (EN.Certificate.SharedKeys.v38857,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove824)]⟩,
     ⟨(blockIndex 76), (blockIndex 141), ByShape.mark76, ByShape.mark141, ByShape.template82, [
       (EN.Certificate.SharedKeys.v31700,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove195),
       (EN.Certificate.SharedKeys.v39038,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove826)]⟩,
     ⟨(blockIndex 76), (blockIndex 142), ByShape.mark76, ByShape.mark142, ByShape.template82, [
       (EN.Certificate.SharedKeys.v31710,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove195),
       (EN.Certificate.SharedKeys.v39050,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove826)]⟩,
     ⟨(blockIndex 76), (blockIndex 143), ByShape.mark76, ByShape.mark143, ByShape.template82, [
       (EN.Certificate.SharedKeys.v31711,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove195),
       (EN.Certificate.SharedKeys.v39071,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove826)]⟩,
     ⟨(blockIndex 76), (blockIndex 144), ByShape.mark76, ByShape.mark144, ByShape.template82, [
       (EN.Certificate.SharedKeys.v31712,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove195),
       (EN.Certificate.SharedKeys.v39080,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove826)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives11968
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives12000


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 76), (blockIndex 145), ByShape.mark76, ByShape.mark145, ByShape.template82, [
      (EN.Certificate.SharedKeys.v31711,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove196),
      (EN.Certificate.SharedKeys.v39061,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove826)]⟩,
     ⟨(blockIndex 76), (blockIndex 146), ByShape.mark76, ByShape.mark146, ByShape.template82, [
       (EN.Certificate.SharedKeys.v31701,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove197),
       (EN.Certificate.SharedKeys.v39088,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove826)]⟩,
     ⟨(blockIndex 76), (blockIndex 147), ByShape.mark76, ByShape.mark147, ByShape.template82, [
       (EN.Certificate.SharedKeys.v31709,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove195),
       (EN.Certificate.SharedKeys.v39096,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove826)]⟩,
     ⟨(blockIndex 76), (blockIndex 148), ByShape.mark76, ByShape.mark148, ByShape.template82, [
       (EN.Certificate.SharedKeys.v31713,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove195),
       (EN.Certificate.SharedKeys.v39099,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove826)]⟩,
     ⟨(blockIndex 76), (blockIndex 149), ByShape.mark76, ByShape.mark149, ByShape.template82, [
       (EN.Certificate.SharedKeys.v31713,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove196),
       (EN.Certificate.SharedKeys.v39097,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove826)]⟩,
     ⟨(blockIndex 76), (blockIndex 150), ByShape.mark76, ByShape.mark150, ByShape.template82, [
       (EN.Certificate.SharedKeys.v31715,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove195),
       (EN.Certificate.SharedKeys.v39101,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove826)]⟩,
     ⟨(blockIndex 76), (blockIndex 151), ByShape.mark76, ByShape.mark151, ByShape.template83, [
       (EN.Certificate.SharedKeys.v29284,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove201),
       (EN.Certificate.SharedKeys.v39035,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove828)]⟩,
     ⟨(blockIndex 76), (blockIndex 152), ByShape.mark76, ByShape.mark152, ByShape.template83, [
       (EN.Certificate.SharedKeys.v29312,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove201),
       (EN.Certificate.SharedKeys.v39070,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove828)]⟩,
     ⟨(blockIndex 76), (blockIndex 153), ByShape.mark76, ByShape.mark153, ByShape.template83, [
       (EN.Certificate.SharedKeys.v29316,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove201),
       (EN.Certificate.SharedKeys.v39071,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove828)]⟩,
     ⟨(blockIndex 76), (blockIndex 154), ByShape.mark76, ByShape.mark154, ByShape.template83, [
       (EN.Certificate.SharedKeys.v29317,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove201),
       (EN.Certificate.SharedKeys.v39072,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove828)]⟩,
     ⟨(blockIndex 76), (blockIndex 155), ByShape.mark76, ByShape.mark155, ByShape.template83, [
       (EN.Certificate.SharedKeys.v29273,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove201),
       (EN.Certificate.SharedKeys.v39047,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove828)]⟩,
     ⟨(blockIndex 76), (blockIndex 156), ByShape.mark76, ByShape.mark156, ByShape.template83, [
       (EN.Certificate.SharedKeys.v29303,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove201),
       (EN.Certificate.SharedKeys.v39069,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove828)]⟩,
     ⟨(blockIndex 76), (blockIndex 157), ByShape.mark76, ByShape.mark157, ByShape.template83, [
       (EN.Certificate.SharedKeys.v29294,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove201),
       (EN.Certificate.SharedKeys.v39058,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove828)]⟩,
     ⟨(blockIndex 76), (blockIndex 158), ByShape.mark76, ByShape.mark158, ByShape.template83, [
       (EN.Certificate.SharedKeys.v29313,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove201),
       (EN.Certificate.SharedKeys.v39074,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove828)]⟩,
     ⟨(blockIndex 76), (blockIndex 159), ByShape.mark76, ByShape.mark159, ByShape.template83, [
       (EN.Certificate.SharedKeys.v29314,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove201),
       (EN.Certificate.SharedKeys.v39073,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove828)]⟩,
     ⟨(blockIndex 76), (blockIndex 160), ByShape.mark76, ByShape.mark160, ByShape.template83, [
       (EN.Certificate.SharedKeys.v29318,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove201),
       (EN.Certificate.SharedKeys.v39076,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove828)]⟩,
     ⟨(blockIndex 76), (blockIndex 161), ByShape.mark76, ByShape.mark161, ByShape.template84, [
       (EN.Certificate.SharedKeys.v31850,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove204),
       (EN.Certificate.SharedKeys.v39857,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove832)]⟩,
     ⟨(blockIndex 76), (blockIndex 162), ByShape.mark76, ByShape.mark162, ByShape.template84, [
       (EN.Certificate.SharedKeys.v31869,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove204),
       (EN.Certificate.SharedKeys.v39867,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove830)]⟩,
     ⟨(blockIndex 76), (blockIndex 163), ByShape.mark76, ByShape.mark163, ByShape.template84, [
       (EN.Certificate.SharedKeys.v31871,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove204),
       (EN.Certificate.SharedKeys.v39876,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove830)]⟩,
     ⟨(blockIndex 76), (blockIndex 164), ByShape.mark76, ByShape.mark164, ByShape.template84, [
       (EN.Certificate.SharedKeys.v31872,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove204),
       (EN.Certificate.SharedKeys.v39877,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove832)]⟩,
     ⟨(blockIndex 76), (blockIndex 165), ByShape.mark76, ByShape.mark165, ByShape.template84, [
       (EN.Certificate.SharedKeys.v31870,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove204),
       (EN.Certificate.SharedKeys.v39867,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove831)]⟩,
     ⟨(blockIndex 76), (blockIndex 166), ByShape.mark76, ByShape.mark166, ByShape.template84, [
       (EN.Certificate.SharedKeys.v31851,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove205),
       (EN.Certificate.SharedKeys.v39863,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove832)]⟩,
     ⟨(blockIndex 76), (blockIndex 167), ByShape.mark76, ByShape.mark167, ByShape.template84, [
       (EN.Certificate.SharedKeys.v31868,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove204),
       (EN.Certificate.SharedKeys.v39875,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove832)]⟩,
     ⟨(blockIndex 76), (blockIndex 168), ByShape.mark76, ByShape.mark168, ByShape.template84, [
       (EN.Certificate.SharedKeys.v31861,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove204),
       (EN.Certificate.SharedKeys.v39863,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove833)]⟩,
     ⟨(blockIndex 76), (blockIndex 169), ByShape.mark76, ByShape.mark169, ByShape.template84, [
       (EN.Certificate.SharedKeys.v31874,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove204),
       (EN.Certificate.SharedKeys.v39879,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove832)]⟩,
     ⟨(blockIndex 76), (blockIndex 170), ByShape.mark76, ByShape.mark170, ByShape.template84, [
       (EN.Certificate.SharedKeys.v31873,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove204),
       (EN.Certificate.SharedKeys.v39878,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove832)]⟩,
     ⟨(blockIndex 76), (blockIndex 171), ByShape.mark76, ByShape.mark171, ByShape.template84, [
       (EN.Certificate.SharedKeys.v31876,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove204),
       (EN.Certificate.SharedKeys.v39879,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove833)]⟩,
     ⟨(blockIndex 76), (blockIndex 172), ByShape.mark76, ByShape.mark172, ByShape.template85, [
       (EN.Certificate.SharedKeys.v10227,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove12)]⟩,
     ⟨(blockIndex 76), (blockIndex 173), ByShape.mark76, ByShape.mark173, ByShape.template86, [
       (EN.Certificate.SharedKeys.v26456,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove290),
       (EN.Certificate.SharedKeys.v37075,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove931)]⟩,
     ⟨(blockIndex 76), (blockIndex 174), ByShape.mark76, ByShape.mark174, ByShape.template85, [
       (EN.Certificate.SharedKeys.v10242,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove11)]⟩,
     ⟨(blockIndex 76), (blockIndex 175), ByShape.mark76, ByShape.mark175, ByShape.template86, [
       (EN.Certificate.SharedKeys.v26449,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove289),
       (EN.Certificate.SharedKeys.v37059,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove931)]⟩,
     ⟨(blockIndex 76), (blockIndex 176), ByShape.mark76, ByShape.mark176, ByShape.template85, [
       (EN.Certificate.SharedKeys.v10260,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove10)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives12000
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives12032


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 76), (blockIndex 177), ByShape.mark76, ByShape.mark177, ByShape.template86, [
      (EN.Certificate.SharedKeys.v26458,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove289),
      (EN.Certificate.SharedKeys.v37081,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove931)]⟩,
     ⟨(blockIndex 76), (blockIndex 178), ByShape.mark76, ByShape.mark178, ByShape.template85, [
       (EN.Certificate.SharedKeys.v10265,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove12)]⟩,
     ⟨(blockIndex 76), (blockIndex 179), ByShape.mark76, ByShape.mark179, ByShape.template86, [
       (EN.Certificate.SharedKeys.v26437,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove289),
       (EN.Certificate.SharedKeys.v37067,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove931)]⟩,
     ⟨(blockIndex 76), (blockIndex 180), ByShape.mark76, ByShape.mark180, ByShape.template85, [
       (EN.Certificate.SharedKeys.v10235,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 76), (blockIndex 181), ByShape.mark76, ByShape.mark181, ByShape.template86, [
       (EN.Certificate.SharedKeys.v26448,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove290),
       (EN.Certificate.SharedKeys.v37077,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove932)]⟩,
     ⟨(blockIndex 76), (blockIndex 182), ByShape.mark76, ByShape.mark182, ByShape.template85, [
       (EN.Certificate.SharedKeys.v10255,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove12)]⟩,
     ⟨(blockIndex 76), (blockIndex 183), ByShape.mark76, ByShape.mark183, ByShape.template86, [
       (EN.Certificate.SharedKeys.v26436,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove290),
       (EN.Certificate.SharedKeys.v37087,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove931)]⟩,
     ⟨(blockIndex 76), (blockIndex 184), ByShape.mark76, ByShape.mark184, ByShape.template85, [
       (EN.Certificate.SharedKeys.v10267,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove15)]⟩,
     ⟨(blockIndex 76), (blockIndex 185), ByShape.mark76, ByShape.mark185, ByShape.template86, [
       (EN.Certificate.SharedKeys.v26453,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove290),
       (EN.Certificate.SharedKeys.v37083,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove932)]⟩,
     ⟨(blockIndex 76), (blockIndex 186), ByShape.mark76, ByShape.mark186, ByShape.template86, [
       (EN.Certificate.SharedKeys.v26442,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove290),
       (EN.Certificate.SharedKeys.v37088,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove931)]⟩,
     ⟨(blockIndex 76), (blockIndex 187), ByShape.mark76, ByShape.mark187, ByShape.template87, [
       (EN.Certificate.SharedKeys.v28396,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove292),
       (EN.Certificate.SharedKeys.v37335,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove934)]⟩,
     ⟨(blockIndex 76), (blockIndex 188), ByShape.mark76, ByShape.mark188, ByShape.template87, [
       (EN.Certificate.SharedKeys.v28377,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove292),
       (EN.Certificate.SharedKeys.v37324,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove934)]⟩,
     ⟨(blockIndex 76), (blockIndex 189), ByShape.mark76, ByShape.mark189, ByShape.template87, [
       (EN.Certificate.SharedKeys.v28411,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove292),
       (EN.Certificate.SharedKeys.v37362,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove934)]⟩,
     ⟨(blockIndex 76), (blockIndex 190), ByShape.mark76, ByShape.mark190, ByShape.template87, [
       (EN.Certificate.SharedKeys.v28387,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove292),
       (EN.Certificate.SharedKeys.v37354,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove934)]⟩,
     ⟨(blockIndex 76), (blockIndex 191), ByShape.mark76, ByShape.mark191, ByShape.template87, [
       (EN.Certificate.SharedKeys.v28404,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove292),
       (EN.Certificate.SharedKeys.v37345,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove934)]⟩,
     ⟨(blockIndex 76), (blockIndex 192), ByShape.mark76, ByShape.mark192, ByShape.template87, [
       (EN.Certificate.SharedKeys.v28417,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove292),
       (EN.Certificate.SharedKeys.v37369,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove934)]⟩,
     ⟨(blockIndex 76), (blockIndex 193), ByShape.mark76, ByShape.mark193, ByShape.template87, [
       (EN.Certificate.SharedKeys.v28429,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove292),
       (EN.Certificate.SharedKeys.v37385,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove934)]⟩,
     ⟨(blockIndex 76), (blockIndex 194), ByShape.mark76, ByShape.mark194, ByShape.template87, [
       (EN.Certificate.SharedKeys.v28426,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove292),
       (EN.Certificate.SharedKeys.v37380,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove934)]⟩,
     ⟨(blockIndex 76), (blockIndex 195), ByShape.mark76, ByShape.mark195, ByShape.template87, [
       (EN.Certificate.SharedKeys.v28431,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove292),
       (EN.Certificate.SharedKeys.v37387,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove934)]⟩,
     ⟨(blockIndex 76), (blockIndex 196), ByShape.mark76, ByShape.mark196, ByShape.template88, [
       (EN.Certificate.SharedKeys.v28390,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove294),
       (EN.Certificate.SharedKeys.v38846,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove937)]⟩,
     ⟨(blockIndex 76), (blockIndex 197), ByShape.mark76, ByShape.mark197, ByShape.template88, [
       (EN.Certificate.SharedKeys.v28406,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove294),
       (EN.Certificate.SharedKeys.v38837,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove937)]⟩,
     ⟨(blockIndex 76), (blockIndex 198), ByShape.mark76, ByShape.mark198, ByShape.template88, [
       (EN.Certificate.SharedKeys.v28411,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove294),
       (EN.Certificate.SharedKeys.v38862,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove937)]⟩,
     ⟨(blockIndex 76), (blockIndex 199), ByShape.mark76, ByShape.mark199, ByShape.template88, [
       (EN.Certificate.SharedKeys.v28409,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove294),
       (EN.Certificate.SharedKeys.v38855,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove937)]⟩,
     ⟨(blockIndex 76), (blockIndex 200), ByShape.mark76, ByShape.mark200, ByShape.template88, [
       (EN.Certificate.SharedKeys.v28371,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove294),
       (EN.Certificate.SharedKeys.v38847,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove938)]⟩,
     ⟨(blockIndex 76), (blockIndex 201), ByShape.mark76, ByShape.mark201, ByShape.template88, [
       (EN.Certificate.SharedKeys.v28381,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove294),
       (EN.Certificate.SharedKeys.v38870,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove937)]⟩,
     ⟨(blockIndex 76), (blockIndex 202), ByShape.mark76, ByShape.mark202, ByShape.template88, [
       (EN.Certificate.SharedKeys.v28398,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove294),
       (EN.Certificate.SharedKeys.v38867,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove937)]⟩,
     ⟨(blockIndex 76), (blockIndex 203), ByShape.mark76, ByShape.mark203, ByShape.template88, [
       (EN.Certificate.SharedKeys.v28407,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove294),
       (EN.Certificate.SharedKeys.v38863,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove938)]⟩,
     ⟨(blockIndex 76), (blockIndex 204), ByShape.mark76, ByShape.mark204, ByShape.template88, [
       (EN.Certificate.SharedKeys.v28410,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove294),
       (EN.Certificate.SharedKeys.v38872,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove937)]⟩,
     ⟨(blockIndex 76), (blockIndex 205), ByShape.mark76, ByShape.mark205, ByShape.template89, [
       (EN.Certificate.SharedKeys.v31718,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove298),
       (EN.Certificate.SharedKeys.v39053,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove940)]⟩,
     ⟨(blockIndex 76), (blockIndex 206), ByShape.mark76, ByShape.mark206, ByShape.template89, [
       (EN.Certificate.SharedKeys.v31706,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove296),
       (EN.Certificate.SharedKeys.v39041,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove940)]⟩,
     ⟨(blockIndex 76), (blockIndex 207), ByShape.mark76, ByShape.mark207, ByShape.template89, [
       (EN.Certificate.SharedKeys.v31728,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove296),
       (EN.Certificate.SharedKeys.v39083,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove940)]⟩,
     ⟨(blockIndex 76), (blockIndex 208), ByShape.mark76, ByShape.mark208, ByShape.template89, [
       (EN.Certificate.SharedKeys.v31725,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove296),
       (EN.Certificate.SharedKeys.v39074,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove940)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives12032
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives12064


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 76), (blockIndex 209), ByShape.mark76, ByShape.mark209, ByShape.template89, [
      (EN.Certificate.SharedKeys.v31725,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove297),
      (EN.Certificate.SharedKeys.v39064,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove940)]⟩,
     ⟨(blockIndex 76), (blockIndex 210), ByShape.mark76, ByShape.mark210, ByShape.template89, [
       (EN.Certificate.SharedKeys.v31704,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove298),
       (EN.Certificate.SharedKeys.v39091,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove940)]⟩,
     ⟨(blockIndex 76), (blockIndex 211), ByShape.mark76, ByShape.mark211, ByShape.template89, [
       (EN.Certificate.SharedKeys.v31722,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove298),
       (EN.Certificate.SharedKeys.v39114,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove940)]⟩,
     ⟨(blockIndex 76), (blockIndex 212), ByShape.mark76, ByShape.mark212, ByShape.template89, [
       (EN.Certificate.SharedKeys.v31722,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove299),
       (EN.Certificate.SharedKeys.v39109,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove940)]⟩,
     ⟨(blockIndex 76), (blockIndex 213), ByShape.mark76, ByShape.mark213, ByShape.template89, [
       (EN.Certificate.SharedKeys.v31712,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove298),
       (EN.Certificate.SharedKeys.v39104,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove940)]⟩,
     ⟨(blockIndex 76), (blockIndex 214), ByShape.mark76, ByShape.mark214, ByShape.template89, [
       (EN.Certificate.SharedKeys.v31729,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove298),
       (EN.Certificate.SharedKeys.v39116,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove940)]⟩,
     ⟨(blockIndex 76), (blockIndex 215), ByShape.mark76, ByShape.mark215, ByShape.template90, [
       (EN.Certificate.SharedKeys.v27363,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove319),
       (EN.Certificate.SharedKeys.v37370,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove965)]⟩,
     ⟨(blockIndex 76), (blockIndex 216), ByShape.mark76, ByShape.mark216, ByShape.template90, [
       (EN.Certificate.SharedKeys.v27345,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove318),
       (EN.Certificate.SharedKeys.v37325,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove965)]⟩,
     ⟨(blockIndex 76), (blockIndex 217), ByShape.mark76, ByShape.mark217, ByShape.template90, [
       (EN.Certificate.SharedKeys.v27371,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove318),
       (EN.Certificate.SharedKeys.v37381,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove965)]⟩,
     ⟨(blockIndex 76), (blockIndex 218), ByShape.mark76, ByShape.mark218, ByShape.template90, [
       (EN.Certificate.SharedKeys.v27368,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove318),
       (EN.Certificate.SharedKeys.v37376,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove965)]⟩,
     ⟨(blockIndex 76), (blockIndex 219), ByShape.mark76, ByShape.mark219, ByShape.template90, [
       (EN.Certificate.SharedKeys.v27343,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove319),
       (EN.Certificate.SharedKeys.v37336,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove965)]⟩,
     ⟨(blockIndex 76), (blockIndex 220), ByShape.mark76, ByShape.mark220, ByShape.template90, [
       (EN.Certificate.SharedKeys.v27366,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove319),
       (EN.Certificate.SharedKeys.v37385,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove965)]⟩,
     ⟨(blockIndex 76), (blockIndex 221), ByShape.mark76, ByShape.mark221, ByShape.template90, [
       (EN.Certificate.SharedKeys.v27357,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove319),
       (EN.Certificate.SharedKeys.v37363,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove965)]⟩,
     ⟨(blockIndex 76), (blockIndex 222), ByShape.mark76, ByShape.mark222, ByShape.template90, [
       (EN.Certificate.SharedKeys.v27351,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove319),
       (EN.Certificate.SharedKeys.v37346,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove965)]⟩,
     ⟨(blockIndex 76), (blockIndex 223), ByShape.mark76, ByShape.mark223, ByShape.template90, [
       (EN.Certificate.SharedKeys.v27372,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove319),
       (EN.Certificate.SharedKeys.v37389,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove965)]⟩,
     ⟨(blockIndex 76), (blockIndex 224), ByShape.mark76, ByShape.mark224, ByShape.template91, [
       (EN.Certificate.SharedKeys.v29324,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove321),
       (EN.Certificate.SharedKeys.v37584,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove968)]⟩,
     ⟨(blockIndex 76), (blockIndex 225), ByShape.mark76, ByShape.mark225, ByShape.template91, [
       (EN.Certificate.SharedKeys.v29279,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove321),
       (EN.Certificate.SharedKeys.v37575,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove968)]⟩,
     ⟨(blockIndex 76), (blockIndex 226), ByShape.mark76, ByShape.mark226, ByShape.template91, [
       (EN.Certificate.SharedKeys.v29339,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove321),
       (EN.Certificate.SharedKeys.v37596,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove968)]⟩,
     ⟨(blockIndex 76), (blockIndex 227), ByShape.mark76, ByShape.mark227, ByShape.template91, [
       (EN.Certificate.SharedKeys.v29330,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove321),
       (EN.Certificate.SharedKeys.v37592,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove968)]⟩,
     ⟨(blockIndex 76), (blockIndex 228), ByShape.mark76, ByShape.mark228, ByShape.template91, [
       (EN.Certificate.SharedKeys.v29335,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove321),
       (EN.Certificate.SharedKeys.v37586,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove969)]⟩,
     ⟨(blockIndex 76), (blockIndex 229), ByShape.mark76, ByShape.mark229, ByShape.template91, [
       (EN.Certificate.SharedKeys.v29290,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove321),
       (EN.Certificate.SharedKeys.v37585,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove970)]⟩,
     ⟨(blockIndex 76), (blockIndex 230), ByShape.mark76, ByShape.mark230, ByShape.template91, [
       (EN.Certificate.SharedKeys.v29342,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove321),
       (EN.Certificate.SharedKeys.v37599,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove968)]⟩,
     ⟨(blockIndex 76), (blockIndex 231), ByShape.mark76, ByShape.mark231, ByShape.template91, [
       (EN.Certificate.SharedKeys.v29317,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove321),
       (EN.Certificate.SharedKeys.v37597,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove970)]⟩,
     ⟨(blockIndex 76), (blockIndex 232), ByShape.mark76, ByShape.mark232, ByShape.template91, [
       (EN.Certificate.SharedKeys.v29300,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove321),
       (EN.Certificate.SharedKeys.v37587,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove971)]⟩,
     ⟨(blockIndex 76), (blockIndex 233), ByShape.mark76, ByShape.mark233, ByShape.template91, [
       (EN.Certificate.SharedKeys.v29345,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove321),
       (EN.Certificate.SharedKeys.v37601,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove968)]⟩,
     ⟨(blockIndex 76), (blockIndex 234), ByShape.mark76, ByShape.mark234, ByShape.template92, [
       (EN.Certificate.SharedKeys.v29322,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v39092,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove974)]⟩,
     ⟨(blockIndex 76), (blockIndex 235), ByShape.mark76, ByShape.mark235, ByShape.template92, [
       (EN.Certificate.SharedKeys.v29288,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v39042,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove974)]⟩,
     ⟨(blockIndex 76), (blockIndex 236), ByShape.mark76, ByShape.mark236, ByShape.template92, [
       (EN.Certificate.SharedKeys.v29339,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v39105,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove974)]⟩,
     ⟨(blockIndex 76), (blockIndex 237), ByShape.mark76, ByShape.mark237, ByShape.template92, [
       (EN.Certificate.SharedKeys.v29338,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v39099,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove974)]⟩,
     ⟨(blockIndex 76), (blockIndex 238), ByShape.mark76, ByShape.mark238, ByShape.template92, [
       (EN.Certificate.SharedKeys.v29277,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v39054,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove974)]⟩,
     ⟨(blockIndex 76), (blockIndex 239), ByShape.mark76, ByShape.mark239, ByShape.template92, [
       (EN.Certificate.SharedKeys.v29328,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v39114,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove974)]⟩,
     ⟨(blockIndex 76), (blockIndex 240), ByShape.mark76, ByShape.mark240, ByShape.template92, [
       (EN.Certificate.SharedKeys.v29333,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v39110,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove974)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives12064
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives12096


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 76), (blockIndex 241), ByShape.mark76, ByShape.mark241, ByShape.template92, [
      (EN.Certificate.SharedKeys.v29307,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove323),
      (EN.Certificate.SharedKeys.v39084,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove974)]⟩,
     ⟨(blockIndex 76), (blockIndex 242), ByShape.mark76, ByShape.mark242, ByShape.template92, [
       (EN.Certificate.SharedKeys.v29298,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v39065,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove974)]⟩,
     ⟨(blockIndex 76), (blockIndex 243), ByShape.mark76, ByShape.mark243, ByShape.template92, [
       (EN.Certificate.SharedKeys.v29340,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v39118,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove974)]⟩,
     ⟨(blockIndex 76), (blockIndex 244), ByShape.mark76, ByShape.mark244, ByShape.template93, [
       (EN.Certificate.SharedKeys.v31880,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove327),
       (EN.Certificate.SharedKeys.v39870,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove976)]⟩,
     ⟨(blockIndex 76), (blockIndex 245), ByShape.mark76, ByShape.mark245, ByShape.template93, [
       (EN.Certificate.SharedKeys.v31858,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove326),
       (EN.Certificate.SharedKeys.v39860,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove976)]⟩,
     ⟨(blockIndex 76), (blockIndex 246), ByShape.mark76, ByShape.mark246, ByShape.template93, [
       (EN.Certificate.SharedKeys.v31895,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove326),
       (EN.Certificate.SharedKeys.v39884,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove976)]⟩,
     ⟨(blockIndex 76), (blockIndex 247), ByShape.mark76, ByShape.mark247, ByShape.template93, [
       (EN.Certificate.SharedKeys.v31892,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove326),
       (EN.Certificate.SharedKeys.v39879,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove976)]⟩,
     ⟨(blockIndex 76), (blockIndex 248), ByShape.mark76, ByShape.mark248, ByShape.template93, [
       (EN.Certificate.SharedKeys.v31887,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove326),
       (EN.Certificate.SharedKeys.v39872,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove977)]⟩,
     ⟨(blockIndex 76), (blockIndex 249), ByShape.mark76, ByShape.mark249, ByShape.template93, [
       (EN.Certificate.SharedKeys.v31855,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove327),
       (EN.Certificate.SharedKeys.v39871,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove978)]⟩,
     ⟨(blockIndex 76), (blockIndex 250), ByShape.mark76, ByShape.mark250, ByShape.template93, [
       (EN.Certificate.SharedKeys.v31890,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove327),
       (EN.Certificate.SharedKeys.v39889,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove976)]⟩,
     ⟨(blockIndex 76), (blockIndex 251), ByShape.mark76, ByShape.mark251, ByShape.template93, [
       (EN.Certificate.SharedKeys.v31884,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove327),
       (EN.Certificate.SharedKeys.v39887,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove976)]⟩,
     ⟨(blockIndex 76), (blockIndex 252), ByShape.mark76, ByShape.mark252, ByShape.template93, [
       (EN.Certificate.SharedKeys.v31872,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove327),
       (EN.Certificate.SharedKeys.v39885,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove978)]⟩,
     ⟨(blockIndex 76), (blockIndex 253), ByShape.mark76, ByShape.mark253, ByShape.template93, [
       (EN.Certificate.SharedKeys.v31865,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove327),
       (EN.Certificate.SharedKeys.v39873,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove979)]⟩,
     ⟨(blockIndex 76), (blockIndex 254), ByShape.mark76, ByShape.mark254, ByShape.template93, [
       (EN.Certificate.SharedKeys.v31896,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove327),
       (EN.Certificate.SharedKeys.v39891,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove976)]⟩,
     ⟨(blockIndex 76), (blockIndex 255), ByShape.mark76, ByShape.mark255, ByShape.template94, [
       (EN.Certificate.SharedKeys.v37072,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove478),
       (EN.Certificate.SharedKeys.v41916,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1140)]⟩,
     ⟨(blockIndex 76), (blockIndex 256), ByShape.mark76, ByShape.mark256, ByShape.template94, [
       (EN.Certificate.SharedKeys.v37074,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove479),
       (EN.Certificate.SharedKeys.v41918,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1139)]⟩,
     ⟨(blockIndex 76), (blockIndex 257), ByShape.mark76, ByShape.mark257, ByShape.template94, [
       (EN.Certificate.SharedKeys.v37081,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove478),
       (EN.Certificate.SharedKeys.v41921,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1138)]⟩,
     ⟨(blockIndex 76), (blockIndex 258), ByShape.mark76, ByShape.mark258, ByShape.template94, [
       (EN.Certificate.SharedKeys.v37083,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove478),
       (EN.Certificate.SharedKeys.v41922,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1140)]⟩,
     ⟨(blockIndex 76), (blockIndex 259), ByShape.mark76, ByShape.mark259, ByShape.template94, [
       (EN.Certificate.SharedKeys.v37058,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove478),
       (EN.Certificate.SharedKeys.v41917,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1142)]⟩,
     ⟨(blockIndex 76), (blockIndex 260), ByShape.mark76, ByShape.mark260, ByShape.template94, [
       (EN.Certificate.SharedKeys.v37063,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove478),
       (EN.Certificate.SharedKeys.v41920,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1140)]⟩,
     ⟨(blockIndex 76), (blockIndex 261), ByShape.mark76, ByShape.mark261, ByShape.template94, [
       (EN.Certificate.SharedKeys.v37066,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove479),
       (EN.Certificate.SharedKeys.v41922,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1143)]⟩,
     ⟨(blockIndex 76), (blockIndex 262), ByShape.mark76, ByShape.mark262, ByShape.template94, [
       (EN.Certificate.SharedKeys.v37082,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove478),
       (EN.Certificate.SharedKeys.v41910,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1140)]⟩,
     ⟨(blockIndex 76), (blockIndex 263), ByShape.mark76, ByShape.mark263, ByShape.template94, [
       (EN.Certificate.SharedKeys.v37084,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove478),
       (EN.Certificate.SharedKeys.v41913,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1143)]⟩,
     ⟨(blockIndex 76), (blockIndex 264), ByShape.mark76, ByShape.mark264, ByShape.template95, [
       (EN.Certificate.SharedKeys.v38841,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove482),
       (EN.Certificate.SharedKeys.v41955,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1146)]⟩,
     ⟨(blockIndex 76), (blockIndex 265), ByShape.mark76, ByShape.mark265, ByShape.template95, [
       (EN.Certificate.SharedKeys.v38844,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove483),
       (EN.Certificate.SharedKeys.v41957,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1147)]⟩,
     ⟨(blockIndex 76), (blockIndex 266), ByShape.mark76, ByShape.mark266, ByShape.template95, [
       (EN.Certificate.SharedKeys.v38862,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove482),
       (EN.Certificate.SharedKeys.v41962,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1146)]⟩,
     ⟨(blockIndex 76), (blockIndex 267), ByShape.mark76, ByShape.mark267, ByShape.template95, [
       (EN.Certificate.SharedKeys.v38863,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove482),
       (EN.Certificate.SharedKeys.v41964,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1147)]⟩,
     ⟨(blockIndex 76), (blockIndex 268), ByShape.mark76, ByShape.mark268, ByShape.template95, [
       (EN.Certificate.SharedKeys.v38861,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove482),
       (EN.Certificate.SharedKeys.v41930,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1146)]⟩,
     ⟨(blockIndex 76), (blockIndex 269), ByShape.mark76, ByShape.mark269, ByShape.template95, [
       (EN.Certificate.SharedKeys.v38835,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove482),
       (EN.Certificate.SharedKeys.v41967,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1146)]⟩,
     ⟨(blockIndex 76), (blockIndex 270), ByShape.mark76, ByShape.mark270, ByShape.template95, [
       (EN.Certificate.SharedKeys.v38851,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove482),
       (EN.Certificate.SharedKeys.v41970,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1146)]⟩,
     ⟨(blockIndex 76), (blockIndex 271), ByShape.mark76, ByShape.mark271, ByShape.template95, [
       (EN.Certificate.SharedKeys.v38853,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove483),
       (EN.Certificate.SharedKeys.v41972,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1146)]⟩,
     ⟨(blockIndex 76), (blockIndex 272), ByShape.mark76, ByShape.mark272, ByShape.template95, [
       (EN.Certificate.SharedKeys.v38864,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove482),
       (EN.Certificate.SharedKeys.v41946,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1146)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives12096
end
end

section
section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives12128


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 76), (blockIndex 273), ByShape.mark76, ByShape.mark273, ByShape.template95, [
      (EN.Certificate.SharedKeys.v38865,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove482),
      (EN.Certificate.SharedKeys.v41948,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1147)]⟩,
     ⟨(blockIndex 76), (blockIndex 274), ByShape.mark76, ByShape.mark274, ByShape.template96, [
       (EN.Certificate.SharedKeys.v37331,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove486),
       (EN.Certificate.SharedKeys.v41952,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1150)]⟩,
     ⟨(blockIndex 76), (blockIndex 275), ByShape.mark76, ByShape.mark275, ByShape.template96, [
       (EN.Certificate.SharedKeys.v37359,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove486),
       (EN.Certificate.SharedKeys.v41961,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1150)]⟩,
     ⟨(blockIndex 76), (blockIndex 276), ByShape.mark76, ByShape.mark276, ByShape.template96, [
       (EN.Certificate.SharedKeys.v37362,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove486),
       (EN.Certificate.SharedKeys.v41962,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1150)]⟩,
     ⟨(blockIndex 76), (blockIndex 277), ByShape.mark76, ByShape.mark277, ByShape.template96, [
       (EN.Certificate.SharedKeys.v37363,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove486),
       (EN.Certificate.SharedKeys.v41963,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1150)]⟩,
     ⟨(blockIndex 76), (blockIndex 278), ByShape.mark76, ByShape.mark278, ByShape.template96, [
       (EN.Certificate.SharedKeys.v37320,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove486),
       (EN.Certificate.SharedKeys.v41953,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1151)]⟩,
     ⟨(blockIndex 76), (blockIndex 279), ByShape.mark76, ByShape.mark279, ByShape.template96, [
       (EN.Certificate.SharedKeys.v37350,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove486),
       (EN.Certificate.SharedKeys.v41960,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1150)]⟩,
     ⟨(blockIndex 76), (blockIndex 280), ByShape.mark76, ByShape.mark280, ByShape.template96, [
       (EN.Certificate.SharedKeys.v37341,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove486),
       (EN.Certificate.SharedKeys.v41928,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1150)]⟩,
     ⟨(blockIndex 76), (blockIndex 281), ByShape.mark76, ByShape.mark281, ByShape.template96, [
       (EN.Certificate.SharedKeys.v37360,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove486),
       (EN.Certificate.SharedKeys.v41964,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1150)]⟩,
     ⟨(blockIndex 76), (blockIndex 282), ByShape.mark76, ByShape.mark282, ByShape.template96, [
       (EN.Certificate.SharedKeys.v37364,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove486),
       (EN.Certificate.SharedKeys.v41935,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1150)]⟩,
     ⟨(blockIndex 76), (blockIndex 283), ByShape.mark76, ByShape.mark283, ByShape.template96, [
       (EN.Certificate.SharedKeys.v37365,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove486),
       (EN.Certificate.SharedKeys.v41944,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1151)]⟩,
     ⟨(blockIndex 76), (blockIndex 284), ByShape.mark76, ByShape.mark284, ByShape.template97, [
       (EN.Certificate.SharedKeys.v39048,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove488),
       (EN.Certificate.SharedKeys.v42009,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1154)]⟩,
     ⟨(blockIndex 76), (blockIndex 285), ByShape.mark76, ByShape.mark285, ByShape.template97, [
       (EN.Certificate.SharedKeys.v39079,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove488),
       (EN.Certificate.SharedKeys.v42016,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1153)]⟩,
     ⟨(blockIndex 76), (blockIndex 286), ByShape.mark76, ByShape.mark286, ByShape.template97, [
       (EN.Certificate.SharedKeys.v39083,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove488),
       (EN.Certificate.SharedKeys.v42022,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1153)]⟩,
     ⟨(blockIndex 76), (blockIndex 287), ByShape.mark76, ByShape.mark287, ByShape.template97, [
       (EN.Certificate.SharedKeys.v39084,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove488),
       (EN.Certificate.SharedKeys.v42023,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1154)]⟩,
     ⟨(blockIndex 76), (blockIndex 288), ByShape.mark76, ByShape.mark288, ByShape.template97, [
       (EN.Certificate.SharedKeys.v39082,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove488),
       (EN.Certificate.SharedKeys.v41985,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1153)]⟩,
     ⟨(blockIndex 76), (blockIndex 289), ByShape.mark76, ByShape.mark289, ByShape.template97, [
       (EN.Certificate.SharedKeys.v39036,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove488),
       (EN.Certificate.SharedKeys.v42013,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1154)]⟩,
     ⟨(blockIndex 76), (blockIndex 290), ByShape.mark76, ByShape.mark290, ByShape.template97, [
       (EN.Certificate.SharedKeys.v39069,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove488),
       (EN.Certificate.SharedKeys.v42021,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1154)]⟩,
     ⟨(blockIndex 76), (blockIndex 291), ByShape.mark76, ByShape.mark291, ByShape.template97, [
       (EN.Certificate.SharedKeys.v39059,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove488),
       (EN.Certificate.SharedKeys.v41982,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1154)]⟩,
     ⟨(blockIndex 76), (blockIndex 292), ByShape.mark76, ByShape.mark292, ByShape.template97, [
       (EN.Certificate.SharedKeys.v39080,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove488),
       (EN.Certificate.SharedKeys.v42024,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1154)]⟩,
     ⟨(blockIndex 76), (blockIndex 293), ByShape.mark76, ByShape.mark293, ByShape.template97, [
       (EN.Certificate.SharedKeys.v39085,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove488),
       (EN.Certificate.SharedKeys.v41994,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1154)]⟩,
     ⟨(blockIndex 76), (blockIndex 294), ByShape.mark76, ByShape.mark294, ByShape.template97, [
       (EN.Certificate.SharedKeys.v39086,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove488),
       (EN.Certificate.SharedKeys.v42004,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1154)]⟩,
     ⟨(blockIndex 76), (blockIndex 295), ByShape.mark76, ByShape.mark295, ByShape.template98, [
       (EN.Certificate.SharedKeys.v37368,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove508),
       (EN.Certificate.SharedKeys.v41968,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1183)]⟩,
     ⟨(blockIndex 76), (blockIndex 296), ByShape.mark76, ByShape.mark296, ByShape.template98, [
       (EN.Certificate.SharedKeys.v37334,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove508),
       (EN.Certificate.SharedKeys.v41958,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1182)]⟩,
     ⟨(blockIndex 76), (blockIndex 297), ByShape.mark76, ByShape.mark297, ByShape.template98, [
       (EN.Certificate.SharedKeys.v37381,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove508),
       (EN.Certificate.SharedKeys.v41974,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1182)]⟩,
     ⟨(blockIndex 76), (blockIndex 298), ByShape.mark76, ByShape.mark298, ByShape.template98, [
       (EN.Certificate.SharedKeys.v37380,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove508),
       (EN.Certificate.SharedKeys.v41972,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1182)]⟩,
     ⟨(blockIndex 76), (blockIndex 299), ByShape.mark76, ByShape.mark299, ByShape.template98, [
       (EN.Certificate.SharedKeys.v37323,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove508),
       (EN.Certificate.SharedKeys.v41956,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1183)]⟩,
     ⟨(blockIndex 76), (blockIndex 300), ByShape.mark76, ByShape.mark300, ByShape.template98, [
       (EN.Certificate.SharedKeys.v37374,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove508),
       (EN.Certificate.SharedKeys.v41970,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1183)]⟩,
     ⟨(blockIndex 76), (blockIndex 301), ByShape.mark76, ByShape.mark301, ByShape.template98, [
       (EN.Certificate.SharedKeys.v37353,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove508),
       (EN.Certificate.SharedKeys.v41963,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1183)]⟩,
     ⟨(blockIndex 76), (blockIndex 302), ByShape.mark76, ByShape.mark302, ByShape.template98, [
       (EN.Certificate.SharedKeys.v37344,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove508),
       (EN.Certificate.SharedKeys.v41931,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1183)]⟩,
     ⟨(blockIndex 76), (blockIndex 303), ByShape.mark76, ByShape.mark303, ByShape.template98, [
       (EN.Certificate.SharedKeys.v37383,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove508),
       (EN.Certificate.SharedKeys.v41947,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1183)]⟩,
     ⟨(blockIndex 76), (blockIndex 304), ByShape.mark76, ByShape.mark304, ByShape.template98, [
       (EN.Certificate.SharedKeys.v37382,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove508),
       (EN.Certificate.SharedKeys.v41938,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1183)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives12128
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives1216


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 7), (blockIndex 39), ByShape.mark7, ByShape.mark39, ByShape.template106, [
      (EN.Certificate.SharedKeys.v07884,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 7), (blockIndex 40), ByShape.mark7, ByShape.mark40, ByShape.template106, [
       (EN.Certificate.SharedKeys.v07891,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 7), (blockIndex 41), ByShape.mark7, ByShape.mark41, ByShape.template106, [
       (EN.Certificate.SharedKeys.v07891,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove6)]⟩,
     ⟨(blockIndex 7), (blockIndex 42), ByShape.mark7, ByShape.mark42, ByShape.template106, [
       (EN.Certificate.SharedKeys.v07897,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 7), (blockIndex 43), ByShape.mark7, ByShape.mark43, ByShape.template106, [
       (EN.Certificate.SharedKeys.v07904,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 7), (blockIndex 44), ByShape.mark7, ByShape.mark44, ByShape.template106, [
       (EN.Certificate.SharedKeys.v07904,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove6)]⟩,
     ⟨(blockIndex 7), (blockIndex 45), ByShape.mark7, ByShape.mark45, ByShape.template106, [
       (EN.Certificate.SharedKeys.v07910,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 7), (blockIndex 46), ByShape.mark7, ByShape.mark46, ByShape.template107, [
       (EN.Certificate.SharedKeys.v02803,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 7), (blockIndex 47), ByShape.mark7, ByShape.mark47, ByShape.template108, [
       (EN.Certificate.SharedKeys.v06590,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove7)]⟩,
     ⟨(blockIndex 7), (blockIndex 48), ByShape.mark7, ByShape.mark48, ByShape.template107, [
       (EN.Certificate.SharedKeys.v02817,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 7), (blockIndex 49), ByShape.mark7, ByShape.mark49, ByShape.template108, [
       (EN.Certificate.SharedKeys.v06436,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove7)]⟩,
     ⟨(blockIndex 7), (blockIndex 50), ByShape.mark7, ByShape.mark50, ByShape.template107, [
       (EN.Certificate.SharedKeys.v02837,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 7), (blockIndex 51), ByShape.mark7, ByShape.mark51, ByShape.template108, [
       (EN.Certificate.SharedKeys.v06604,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove7)]⟩,
     ⟨(blockIndex 7), (blockIndex 52), ByShape.mark7, ByShape.mark52, ByShape.template107, [
       (EN.Certificate.SharedKeys.v02858,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 7), (blockIndex 53), ByShape.mark7, ByShape.mark53, ByShape.template108, [
       (EN.Certificate.SharedKeys.v06597,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove7)]⟩,
     ⟨(blockIndex 7), (blockIndex 54), ByShape.mark7, ByShape.mark54, ByShape.template107, [
       (EN.Certificate.SharedKeys.v02879,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 7), (blockIndex 55), ByShape.mark7, ByShape.mark55, ByShape.template108, [
       (EN.Certificate.SharedKeys.v06485,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove7)]⟩,
     ⟨(blockIndex 7), (blockIndex 56), ByShape.mark7, ByShape.mark56, ByShape.template107, [
       (EN.Certificate.SharedKeys.v02900,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 7), (blockIndex 57), ByShape.mark7, ByShape.mark57, ByShape.template108, [
       (EN.Certificate.SharedKeys.v06611,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove7)]⟩,
     ⟨(blockIndex 7), (blockIndex 58), ByShape.mark7, ByShape.mark58, ByShape.template107, [
       (EN.Certificate.SharedKeys.v02921,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 7), (blockIndex 59), ByShape.mark7, ByShape.mark59, ByShape.template108, [
       (EN.Certificate.SharedKeys.v06527,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove7)]⟩,
     ⟨(blockIndex 7), (blockIndex 60), ByShape.mark7, ByShape.mark60, ByShape.template108, [
       (EN.Certificate.SharedKeys.v06562,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove7)]⟩,
     ⟨(blockIndex 7), (blockIndex 61), ByShape.mark7, ByShape.mark61, ByShape.template109, [
       (EN.Certificate.SharedKeys.v07916,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 7), (blockIndex 62), ByShape.mark7, ByShape.mark62, ByShape.template109, [
       (EN.Certificate.SharedKeys.v07878,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 7), (blockIndex 63), ByShape.mark7, ByShape.mark63, ByShape.template109, [
       (EN.Certificate.SharedKeys.v07929,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 7), (blockIndex 64), ByShape.mark7, ByShape.mark64, ByShape.template109, [
       (EN.Certificate.SharedKeys.v07922,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 7), (blockIndex 65), ByShape.mark7, ByShape.mark65, ByShape.template109, [
       (EN.Certificate.SharedKeys.v07929,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 7), (blockIndex 66), ByShape.mark7, ByShape.mark66, ByShape.template109, [
       (EN.Certificate.SharedKeys.v07935,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 7), (blockIndex 67), ByShape.mark7, ByShape.mark67, ByShape.template109, [
       (EN.Certificate.SharedKeys.v07948,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 7), (blockIndex 68), ByShape.mark7, ByShape.mark68, ByShape.template109, [
       (EN.Certificate.SharedKeys.v07942,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 7), (blockIndex 69), ByShape.mark7, ByShape.mark69, ByShape.template109, [
       (EN.Certificate.SharedKeys.v07942,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 7), (blockIndex 70), ByShape.mark7, ByShape.mark70, ByShape.template110, [
       (EN.Certificate.SharedKeys.v10220,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove12)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives1216
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives12160


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 76), (blockIndex 305), ByShape.mark76, ByShape.mark305, ByShape.template99, [
      (EN.Certificate.SharedKeys.v39089,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove510),
      (EN.Certificate.SharedKeys.v42018,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1185)]⟩,
     ⟨(blockIndex 76), (blockIndex 306), ByShape.mark76, ByShape.mark306, ByShape.template99, [
       (EN.Certificate.SharedKeys.v39051,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove510),
       (EN.Certificate.SharedKeys.v42011,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1185)]⟩,
     ⟨(blockIndex 76), (blockIndex 307), ByShape.mark76, ByShape.mark307, ByShape.template99, [
       (EN.Certificate.SharedKeys.v39105,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove510),
       (EN.Certificate.SharedKeys.v42028,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1185)]⟩,
     ⟨(blockIndex 76), (blockIndex 308), ByShape.mark76, ByShape.mark308, ByShape.template99, [
       (EN.Certificate.SharedKeys.v39104,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove510),
       (EN.Certificate.SharedKeys.v42024,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1185)]⟩,
     ⟨(blockIndex 76), (blockIndex 309), ByShape.mark76, ByShape.mark309, ByShape.template99, [
       (EN.Certificate.SharedKeys.v39103,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove510),
       (EN.Certificate.SharedKeys.v41987,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1185)]⟩,
     ⟨(blockIndex 76), (blockIndex 310), ByShape.mark76, ByShape.mark310, ByShape.template99, [
       (EN.Certificate.SharedKeys.v39039,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove510),
       (EN.Certificate.SharedKeys.v42019,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1186)]⟩,
     ⟨(blockIndex 76), (blockIndex 311), ByShape.mark76, ByShape.mark311, ByShape.template99, [
       (EN.Certificate.SharedKeys.v39096,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove510),
       (EN.Certificate.SharedKeys.v42031,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1185)]⟩,
     ⟨(blockIndex 76), (blockIndex 312), ByShape.mark76, ByShape.mark312, ByShape.template99, [
       (EN.Certificate.SharedKeys.v39072,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove510),
       (EN.Certificate.SharedKeys.v42029,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1186)]⟩,
     ⟨(blockIndex 76), (blockIndex 313), ByShape.mark76, ByShape.mark313, ByShape.template99, [
       (EN.Certificate.SharedKeys.v39062,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove510),
       (EN.Certificate.SharedKeys.v41988,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1186)]⟩,
     ⟨(blockIndex 76), (blockIndex 314), ByShape.mark76, ByShape.mark314, ByShape.template99, [
       (EN.Certificate.SharedKeys.v39107,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove510),
       (EN.Certificate.SharedKeys.v42006,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1185)]⟩,
     ⟨(blockIndex 76), (blockIndex 315), ByShape.mark76, ByShape.mark315, ByShape.template99, [
       (EN.Certificate.SharedKeys.v39106,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove510),
       (EN.Certificate.SharedKeys.v42000,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1186)]⟩,
     ⟨(blockIndex 76), (blockIndex 316), ByShape.mark76, ByShape.mark316, ByShape.template100, [
       (EN.Certificate.SharedKeys.v37579,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove513),
       (EN.Certificate.SharedKeys.v42014,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1188)]⟩,
     ⟨(blockIndex 76), (blockIndex 317), ByShape.mark76, ByShape.mark317, ByShape.template100, [
       (EN.Certificate.SharedKeys.v37583,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove514),
       (EN.Certificate.SharedKeys.v42017,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1189)]⟩,
     ⟨(blockIndex 76), (blockIndex 318), ByShape.mark76, ByShape.mark318, ByShape.template100, [
       (EN.Certificate.SharedKeys.v37596,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove513),
       (EN.Certificate.SharedKeys.v42028,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1188)]⟩,
     ⟨(blockIndex 76), (blockIndex 319), ByShape.mark76, ByShape.mark319, ByShape.template100, [
       (EN.Certificate.SharedKeys.v37597,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove513),
       (EN.Certificate.SharedKeys.v42029,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1188)]⟩,
     ⟨(blockIndex 76), (blockIndex 320), ByShape.mark76, ByShape.mark320, ByShape.template100, [
       (EN.Certificate.SharedKeys.v37574,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove513),
       (EN.Certificate.SharedKeys.v42010,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1188)]⟩,
     ⟨(blockIndex 76), (blockIndex 321), ByShape.mark76, ByShape.mark321, ByShape.template100, [
       (EN.Certificate.SharedKeys.v37589,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove513),
       (EN.Certificate.SharedKeys.v42021,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1188)]⟩,
     ⟨(blockIndex 76), (blockIndex 322), ByShape.mark76, ByShape.mark322, ByShape.template100, [
       (EN.Certificate.SharedKeys.v37579,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove515),
       (EN.Certificate.SharedKeys.v41983,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1188)]⟩,
     ⟨(blockIndex 76), (blockIndex 323), ByShape.mark76, ByShape.mark323, ByShape.template100, [
       (EN.Certificate.SharedKeys.v37591,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove514),
       (EN.Certificate.SharedKeys.v42023,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1189)]⟩,
     ⟨(blockIndex 76), (blockIndex 324), ByShape.mark76, ByShape.mark324, ByShape.template100, [
       (EN.Certificate.SharedKeys.v37583,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove516),
       (EN.Certificate.SharedKeys.v41986,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1189)]⟩,
     ⟨(blockIndex 76), (blockIndex 325), ByShape.mark76, ByShape.mark325, ByShape.template100, [
       (EN.Certificate.SharedKeys.v37596,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove515),
       (EN.Certificate.SharedKeys.v41995,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1188)]⟩,
     ⟨(blockIndex 76), (blockIndex 326), ByShape.mark76, ByShape.mark326, ByShape.template100, [
       (EN.Certificate.SharedKeys.v37597,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove515),
       (EN.Certificate.SharedKeys.v41998,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1189)]⟩,
     ⟨(blockIndex 76), (blockIndex 327), ByShape.mark76, ByShape.mark327, ByShape.template101, [
       (EN.Certificate.SharedKeys.v39864,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove519),
       (EN.Certificate.SharedKeys.v42050,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1196)]⟩,
     ⟨(blockIndex 76), (blockIndex 328), ByShape.mark76, ByShape.mark328, ByShape.template101, [
       (EN.Certificate.SharedKeys.v39868,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove520),
       (EN.Certificate.SharedKeys.v42052,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1195)]⟩,
     ⟨(blockIndex 76), (blockIndex 329), ByShape.mark76, ByShape.mark329, ByShape.template101, [
       (EN.Certificate.SharedKeys.v39884,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove519),
       (EN.Certificate.SharedKeys.v42055,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1194)]⟩,
     ⟨(blockIndex 76), (blockIndex 330), ByShape.mark76, ByShape.mark330, ByShape.template101, [
       (EN.Certificate.SharedKeys.v39885,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove519),
       (EN.Certificate.SharedKeys.v42056,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1196)]⟩,
     ⟨(blockIndex 76), (blockIndex 331), ByShape.mark76, ByShape.mark331, ByShape.template101, [
       (EN.Certificate.SharedKeys.v39883,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove519),
       (EN.Certificate.SharedKeys.v42039,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1194)]⟩,
     ⟨(blockIndex 76), (blockIndex 332), ByShape.mark76, ByShape.mark332, ByShape.template101, [
       (EN.Certificate.SharedKeys.v39858,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove519),
       (EN.Certificate.SharedKeys.v42051,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1198)]⟩,
     ⟨(blockIndex 76), (blockIndex 333), ByShape.mark76, ByShape.mark333, ByShape.template101, [
       (EN.Certificate.SharedKeys.v39875,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove519),
       (EN.Certificate.SharedKeys.v42054,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1196)]⟩,
     ⟨(blockIndex 76), (blockIndex 334), ByShape.mark76, ByShape.mark334, ByShape.template101, [
       (EN.Certificate.SharedKeys.v39864,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove521),
       (EN.Certificate.SharedKeys.v42037,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1196)]⟩,
     ⟨(blockIndex 76), (blockIndex 335), ByShape.mark76, ByShape.mark335, ByShape.template101, [
       (EN.Certificate.SharedKeys.v39877,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove520),
       (EN.Certificate.SharedKeys.v42056,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1199)]⟩,
     ⟨(blockIndex 76), (blockIndex 336), ByShape.mark76, ByShape.mark336, ByShape.template101, [
       (EN.Certificate.SharedKeys.v39868,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove522),
       (EN.Certificate.SharedKeys.v42040,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1199)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives12160
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives12192


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 76), (blockIndex 337), ByShape.mark76, ByShape.mark337, ByShape.template101, [
      (EN.Certificate.SharedKeys.v39884,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove521),
      (EN.Certificate.SharedKeys.v42044,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1196)]⟩,
     ⟨(blockIndex 76), (blockIndex 338), ByShape.mark76, ByShape.mark338, ByShape.template101, [
       (EN.Certificate.SharedKeys.v39885,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0004.maskMove521),
       (EN.Certificate.SharedKeys.v42047,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1199)]⟩,
     ⟨(blockIndex 79), (blockIndex 79), ByShape.mark79, ByShape.mark79, ByShape.template111, [
       (EN.Certificate.SharedKeys.v21351,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove133),
       (EN.Certificate.SharedKeys.v31990,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove775)]⟩,
     ⟨(blockIndex 79), (blockIndex 80), ByShape.mark79, ByShape.mark80, ByShape.template111, [
       (EN.Certificate.SharedKeys.v21352,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove133),
       (EN.Certificate.SharedKeys.v31991,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove775)]⟩,
     ⟨(blockIndex 79), (blockIndex 81), ByShape.mark79, ByShape.mark81, ByShape.template111, [
       (EN.Certificate.SharedKeys.v21354,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove133),
       (EN.Certificate.SharedKeys.v31993,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove775)]⟩,
     ⟨(blockIndex 79), (blockIndex 82), ByShape.mark79, ByShape.mark82, ByShape.template111, [
       (EN.Certificate.SharedKeys.v21355,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove133),
       (EN.Certificate.SharedKeys.v31994,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove775)]⟩,
     ⟨(blockIndex 79), (blockIndex 83), ByShape.mark79, ByShape.mark83, ByShape.template111, [
       (EN.Certificate.SharedKeys.v21353,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove134),
       (EN.Certificate.SharedKeys.v31992,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove776)]⟩,
     ⟨(blockIndex 79), (blockIndex 84), ByShape.mark79, ByShape.mark84, ByShape.template111, [
       (EN.Certificate.SharedKeys.v21356,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove133),
       (EN.Certificate.SharedKeys.v31995,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove775)]⟩,
     ⟨(blockIndex 79), (blockIndex 85), ByShape.mark79, ByShape.mark85, ByShape.template111, [
       (EN.Certificate.SharedKeys.v21358,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove133),
       (EN.Certificate.SharedKeys.v31997,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove775)]⟩,
     ⟨(blockIndex 79), (blockIndex 86), ByShape.mark79, ByShape.mark86, ByShape.template111, [
       (EN.Certificate.SharedKeys.v21357,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove134),
       (EN.Certificate.SharedKeys.v31996,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove776)]⟩,
     ⟨(blockIndex 79), (blockIndex 87), ByShape.mark79, ByShape.mark87, ByShape.template111, [
       (EN.Certificate.SharedKeys.v21360,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove133),
       (EN.Certificate.SharedKeys.v31999,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove775)]⟩,
     ⟨(blockIndex 79), (blockIndex 88), ByShape.mark79, ByShape.mark88, ByShape.template111, [
       (EN.Certificate.SharedKeys.v21359,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove134),
       (EN.Certificate.SharedKeys.v31998,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove776)]⟩,
     ⟨(blockIndex 79), (blockIndex 89), ByShape.mark79, ByShape.mark89, ByShape.template112, [
       (EN.Certificate.SharedKeys.v10728,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 79), (blockIndex 90), ByShape.mark79, ByShape.mark90, ByShape.template113, [
       (EN.Certificate.SharedKeys.v28190,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove159),
       (EN.Certificate.SharedKeys.v37127,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove796)]⟩,
     ⟨(blockIndex 79), (blockIndex 91), ByShape.mark79, ByShape.mark91, ByShape.template112, [
       (EN.Certificate.SharedKeys.v10734,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove17)]⟩,
     ⟨(blockIndex 79), (blockIndex 92), ByShape.mark79, ByShape.mark92, ByShape.template113, [
       (EN.Certificate.SharedKeys.v28192,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove159),
       (EN.Certificate.SharedKeys.v37130,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove796)]⟩,
     ⟨(blockIndex 79), (blockIndex 93), ByShape.mark79, ByShape.mark93, ByShape.template112, [
       (EN.Certificate.SharedKeys.v10747,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 79), (blockIndex 94), ByShape.mark79, ByShape.mark94, ByShape.template113, [
       (EN.Certificate.SharedKeys.v28191,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove159),
       (EN.Certificate.SharedKeys.v37129,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove796)]⟩,
     ⟨(blockIndex 79), (blockIndex 95), ByShape.mark79, ByShape.mark95, ByShape.template112, [
       (EN.Certificate.SharedKeys.v10754,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 79), (blockIndex 96), ByShape.mark79, ByShape.mark96, ByShape.template113, [
       (EN.Certificate.SharedKeys.v28194,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove159),
       (EN.Certificate.SharedKeys.v37131,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove796)]⟩,
     ⟨(blockIndex 79), (blockIndex 97), ByShape.mark79, ByShape.mark97, ByShape.template112, [
       (EN.Certificate.SharedKeys.v10761,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 79), (blockIndex 98), ByShape.mark79, ByShape.mark98, ByShape.template113, [
       (EN.Certificate.SharedKeys.v28195,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove159),
       (EN.Certificate.SharedKeys.v37133,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove796)]⟩,
     ⟨(blockIndex 79), (blockIndex 99), ByShape.mark79, ByShape.mark99, ByShape.template112, [
       (EN.Certificate.SharedKeys.v10775,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 79), (blockIndex 100), ByShape.mark79, ByShape.mark100, ByShape.template113, [
       (EN.Certificate.SharedKeys.v28197,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove159),
       (EN.Certificate.SharedKeys.v37134,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove796)]⟩,
     ⟨(blockIndex 79), (blockIndex 101), ByShape.mark79, ByShape.mark101, ByShape.template112, [
       (EN.Certificate.SharedKeys.v10789,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 79), (blockIndex 102), ByShape.mark79, ByShape.mark102, ByShape.template113, [
       (EN.Certificate.SharedKeys.v28198,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove159),
       (EN.Certificate.SharedKeys.v37137,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove796)]⟩,
     ⟨(blockIndex 79), (blockIndex 103), ByShape.mark79, ByShape.mark103, ByShape.template113, [
       (EN.Certificate.SharedKeys.v28199,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove159),
       (EN.Certificate.SharedKeys.v37138,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove796)]⟩,
     ⟨(blockIndex 79), (blockIndex 104), ByShape.mark79, ByShape.mark104, ByShape.template114, [
       (EN.Certificate.SharedKeys.v28841,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove161),
       (EN.Certificate.SharedKeys.v37440,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove798)]⟩,
     ⟨(blockIndex 79), (blockIndex 105), ByShape.mark79, ByShape.mark105, ByShape.template114, [
       (EN.Certificate.SharedKeys.v28843,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove161),
       (EN.Certificate.SharedKeys.v37441,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove798)]⟩,
     ⟨(blockIndex 79), (blockIndex 106), ByShape.mark79, ByShape.mark106, ByShape.template114, [
       (EN.Certificate.SharedKeys.v28842,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove161),
       (EN.Certificate.SharedKeys.v37442,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove799)]⟩,
     ⟨(blockIndex 79), (blockIndex 107), ByShape.mark79, ByShape.mark107, ByShape.template114, [
       (EN.Certificate.SharedKeys.v28846,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove161),
       (EN.Certificate.SharedKeys.v37443,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove798)]⟩,
     ⟨(blockIndex 79), (blockIndex 108), ByShape.mark79, ByShape.mark108, ByShape.template114, [
       (EN.Certificate.SharedKeys.v28845,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove161),
       (EN.Certificate.SharedKeys.v37442,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove798)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives12192
end
end
end
