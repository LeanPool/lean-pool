/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Replay.Batches.ProofsBlock344.B0009.FirstHalf

public import LeanPool.ErdosNesetril.Replay.FlagShapes.ShapePage338345
public import LeanPool.ErdosNesetril.Replay.FlagShapes.Block344
meta import LeanPool.ErdosNesetril.Replay.KernelRfl
public import LeanPool.ErdosNesetril.Certificate.ReplayRepresentativeBuilders
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions.Block344.Actions
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions.Block344.ActionData
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingMaskMoves
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock344MaskMovesPart.B0000
public import LeanPool.ErdosNesetril.Replay.Keys.P019
public import LeanPool.ErdosNesetril.Replay.Keys.P021
public import LeanPool.ErdosNesetril.Replay.Keys.P025
public import LeanPool.ErdosNesetril.Replay.Keys.P046
public import LeanPool.ErdosNesetril.Replay.Keys.P047
public import LeanPool.ErdosNesetril.Replay.Keys.P049
public import LeanPool.ErdosNesetril.Replay.Keys.P052
public import LeanPool.ErdosNesetril.Replay.Keys.P061
public import LeanPool.ErdosNesetril.Replay.Keys.P063
public import LeanPool.ErdosNesetril.Replay.Keys.P048
public import LeanPool.ErdosNesetril.Replay.Keys.P054
public import LeanPool.ErdosNesetril.Replay.Keys.P065
public import LeanPool.ErdosNesetril.Replay.Keys.P067
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock344MaskMovesPart.B0001
public import LeanPool.ErdosNesetril.Replay.Keys.P057
public import LeanPool.ErdosNesetril.Replay.Keys.P062
public import LeanPool.ErdosNesetril.Replay.Keys.P064
public import LeanPool.ErdosNesetril.Replay.Keys.P018
public import LeanPool.ErdosNesetril.Replay.Keys.P035
public import LeanPool.ErdosNesetril.Replay.Keys.P036
public import LeanPool.ErdosNesetril.Replay.Keys.P041
public import LeanPool.ErdosNesetril.Replay.Keys.P042
public import LeanPool.ErdosNesetril.Replay.Keys.P043
public import LeanPool.ErdosNesetril.Replay.Keys.P060
public import LeanPool.ErdosNesetril.Replay.Keys.P026
public import LeanPool.ErdosNesetril.Replay.Keys.P027
public import LeanPool.ErdosNesetril.Replay.Keys.P011
public import LeanPool.ErdosNesetril.Replay.Keys.P029
public import LeanPool.ErdosNesetril.Replay.Keys.P030
public import LeanPool.ErdosNesetril.Replay.Keys.P033
public import LeanPool.ErdosNesetril.Replay.Keys.P032
public import LeanPool.ErdosNesetril.Replay.Keys.P020
public import LeanPool.ErdosNesetril.Replay.Keys.P037
public import LeanPool.ErdosNesetril.Replay.Keys.P045
public import LeanPool.ErdosNesetril.Replay.Keys.P053
public import LeanPool.ErdosNesetril.Replay.Keys.P055
public import LeanPool.ErdosNesetril.Replay.Keys.P050
public import LeanPool.ErdosNesetril.Replay.Keys.P059
public import LeanPool.ErdosNesetril.Replay.Keys.P056
public import LeanPool.ErdosNesetril.Replay.Keys.P038
public import LeanPool.ErdosNesetril.Replay.Keys.P068
public import LeanPool.ErdosNesetril.Replay.Keys.P069

/-! Check a batch of rooted flag data and its contribution to the gluing sum. -/

@[expose] public section
section
section
section
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives12224


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 65), (blockIndex 237), ByShape.mark65, ByShape.mark237, ByShape.template117, [
      (EN.Certificate.SharedKeys.v38312,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove393),
      (EN.Certificate.SharedKeys.v41193,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1000)]⟩,
     ⟨(blockIndex 65), (blockIndex 238), ByShape.mark65, ByShape.mark238, ByShape.template117, [
       (EN.Certificate.SharedKeys.v38289,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove393),
       (EN.Certificate.SharedKeys.v41238,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1000)]⟩,
     ⟨(blockIndex 65), (blockIndex 239), ByShape.mark65, ByShape.mark239, ByShape.template117, [
       (EN.Certificate.SharedKeys.v38308,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove393),
       (EN.Certificate.SharedKeys.v41249,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1000)]⟩,
     ⟨(blockIndex 65), (blockIndex 240), ByShape.mark65, ByShape.mark240, ByShape.template117, [
       (EN.Certificate.SharedKeys.v38310,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove393),
       (EN.Certificate.SharedKeys.v41252,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1000)]⟩,
     ⟨(blockIndex 65), (blockIndex 241), ByShape.mark65, ByShape.mark241, ByShape.template117, [
       (EN.Certificate.SharedKeys.v38315,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove393),
       (EN.Certificate.SharedKeys.v41204,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1000)]⟩,
     ⟨(blockIndex 65), (blockIndex 242), ByShape.mark65, ByShape.mark242, ByShape.template117, [
       (EN.Certificate.SharedKeys.v38316,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove393),
       (EN.Certificate.SharedKeys.v41223,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1000)]⟩,
     ⟨(blockIndex 65), (blockIndex 243), ByShape.mark65, ByShape.mark243, ByShape.template118, [
       (EN.Certificate.SharedKeys.v35048,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove401),
       (EN.Certificate.SharedKeys.v41169,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1012)]⟩,
     ⟨(blockIndex 65), (blockIndex 244), ByShape.mark65, ByShape.mark244, ByShape.template118, [
       (EN.Certificate.SharedKeys.v35050,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove401),
       (EN.Certificate.SharedKeys.v41178,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1013)]⟩,
     ⟨(blockIndex 65), (blockIndex 245), ByShape.mark65, ByShape.mark245, ByShape.template118, [
       (EN.Certificate.SharedKeys.v35051,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove401),
       (EN.Certificate.SharedKeys.v41179,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1013)]⟩,
     ⟨(blockIndex 65), (blockIndex 246), ByShape.mark65, ByShape.mark246, ByShape.template118, [
       (EN.Certificate.SharedKeys.v35046,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove401),
       (EN.Certificate.SharedKeys.v41168,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1013)]⟩,
     ⟨(blockIndex 65), (blockIndex 247), ByShape.mark65, ByShape.mark247, ByShape.template118, [
       (EN.Certificate.SharedKeys.v35045,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove401),
       (EN.Certificate.SharedKeys.v41174,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1013)]⟩,
     ⟨(blockIndex 65), (blockIndex 248), ByShape.mark65, ByShape.mark248, ByShape.template118, [
       (EN.Certificate.SharedKeys.v35048,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove402),
       (EN.Certificate.SharedKeys.v41147,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1013)]⟩,
     ⟨(blockIndex 65), (blockIndex 249), ByShape.mark65, ByShape.mark249, ByShape.template118, [
       (EN.Certificate.SharedKeys.v35049,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove401),
       (EN.Certificate.SharedKeys.v41176,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1013)]⟩,
     ⟨(blockIndex 65), (blockIndex 250), ByShape.mark65, ByShape.mark250, ByShape.template118, [
       (EN.Certificate.SharedKeys.v35050,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove402),
       (EN.Certificate.SharedKeys.v41153,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1013)]⟩,
     ⟨(blockIndex 65), (blockIndex 251), ByShape.mark65, ByShape.mark251, ByShape.template118, [
       (EN.Certificate.SharedKeys.v35051,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove402),
       (EN.Certificate.SharedKeys.v41160,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1013)]⟩,
     ⟨(blockIndex 65), (blockIndex 252), ByShape.mark65, ByShape.mark252, ByShape.template119, [
       (EN.Certificate.SharedKeys.v38406,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove405),
       (EN.Certificate.SharedKeys.v41322,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1016)]⟩,
     ⟨(blockIndex 65), (blockIndex 253), ByShape.mark65, ByShape.mark253, ByShape.template119, [
       (EN.Certificate.SharedKeys.v38420,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove405),
       (EN.Certificate.SharedKeys.v41341,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1016)]⟩,
     ⟨(blockIndex 65), (blockIndex 254), ByShape.mark65, ByShape.mark254, ByShape.template119, [
       (EN.Certificate.SharedKeys.v38421,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove405),
       (EN.Certificate.SharedKeys.v41342,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1016)]⟩,
     ⟨(blockIndex 65), (blockIndex 255), ByShape.mark65, ByShape.mark255, ByShape.template119, [
       (EN.Certificate.SharedKeys.v38419,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove405),
       (EN.Certificate.SharedKeys.v41284,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1016)]⟩,
     ⟨(blockIndex 65), (blockIndex 256), ByShape.mark65, ByShape.mark256, ByShape.template119, [
       (EN.Certificate.SharedKeys.v38397,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove405),
       (EN.Certificate.SharedKeys.v41329,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1016)]⟩,
     ⟨(blockIndex 65), (blockIndex 257), ByShape.mark65, ByShape.mark257, ByShape.template119, [
       (EN.Certificate.SharedKeys.v38415,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove405),
       (EN.Certificate.SharedKeys.v41340,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1016)]⟩,
     ⟨(blockIndex 65), (blockIndex 258), ByShape.mark65, ByShape.mark258, ByShape.template119, [
       (EN.Certificate.SharedKeys.v38406,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove406),
       (EN.Certificate.SharedKeys.v41272,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1016)]⟩,
     ⟨(blockIndex 65), (blockIndex 259), ByShape.mark65, ByShape.mark259, ByShape.template119, [
       (EN.Certificate.SharedKeys.v38417,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove405),
       (EN.Certificate.SharedKeys.v41343,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1016)]⟩,
     ⟨(blockIndex 65), (blockIndex 260), ByShape.mark65, ByShape.mark260, ByShape.template119, [
       (EN.Certificate.SharedKeys.v38420,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove406),
       (EN.Certificate.SharedKeys.v41295,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1016)]⟩,
     ⟨(blockIndex 65), (blockIndex 261), ByShape.mark65, ByShape.mark261, ByShape.template119, [
       (EN.Certificate.SharedKeys.v38421,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove406),
       (EN.Certificate.SharedKeys.v41314,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1016)]⟩,
     ⟨(blockIndex 65), (blockIndex 262), ByShape.mark65, ByShape.mark262, ByShape.template120, [
       (EN.Certificate.SharedKeys.v37231,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove428),
       (EN.Certificate.SharedKeys.v41237,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1046)]⟩,
     ⟨(blockIndex 65), (blockIndex 263), ByShape.mark65, ByShape.mark263, ByShape.template120, [
       (EN.Certificate.SharedKeys.v37237,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove428),
       (EN.Certificate.SharedKeys.v41247,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1046)]⟩,
     ⟨(blockIndex 65), (blockIndex 264), ByShape.mark65, ByShape.mark264, ByShape.template120, [
       (EN.Certificate.SharedKeys.v37239,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove428),
       (EN.Certificate.SharedKeys.v41248,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1046)]⟩,
     ⟨(blockIndex 65), (blockIndex 265), ByShape.mark65, ByShape.mark265, ByShape.template120, [
       (EN.Certificate.SharedKeys.v37226,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove428),
       (EN.Certificate.SharedKeys.v41230,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1046)]⟩,
     ⟨(blockIndex 65), (blockIndex 266), ByShape.mark65, ByShape.mark266, ByShape.template120, [
       (EN.Certificate.SharedKeys.v37230,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove428),
       (EN.Certificate.SharedKeys.v41243,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1046)]⟩,
     ⟨(blockIndex 65), (blockIndex 267), ByShape.mark65, ByShape.mark267, ByShape.template120, [
       (EN.Certificate.SharedKeys.v37233,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove428),
       (EN.Certificate.SharedKeys.v41245,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1046)]⟩,
     ⟨(blockIndex 65), (blockIndex 268), ByShape.mark65, ByShape.mark268, ByShape.template120, [
       (EN.Certificate.SharedKeys.v37234,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove428),
       (EN.Certificate.SharedKeys.v41192,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1046)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives12224
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives12256


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 65), (blockIndex 269), ByShape.mark65, ByShape.mark269, ByShape.template120, [
      (EN.Certificate.SharedKeys.v37236,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove428),
      (EN.Certificate.SharedKeys.v41203,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1046)]⟩,
     ⟨(blockIndex 65), (blockIndex 270), ByShape.mark65, ByShape.mark270, ByShape.template120, [
       (EN.Certificate.SharedKeys.v37238,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove428),
       (EN.Certificate.SharedKeys.v41213,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1046)]⟩,
     ⟨(blockIndex 65), (blockIndex 271), ByShape.mark65, ByShape.mark271, ByShape.template121, [
       (EN.Certificate.SharedKeys.v38919,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove431),
       (EN.Certificate.SharedKeys.v41387,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1049)]⟩,
     ⟨(blockIndex 65), (blockIndex 272), ByShape.mark65, ByShape.mark272, ByShape.template121, [
       (EN.Certificate.SharedKeys.v38936,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove431),
       (EN.Certificate.SharedKeys.v41396,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1050)]⟩,
     ⟨(blockIndex 65), (blockIndex 273), ByShape.mark65, ByShape.mark273, ByShape.template121, [
       (EN.Certificate.SharedKeys.v38937,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove431),
       (EN.Certificate.SharedKeys.v41397,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1050)]⟩,
     ⟨(blockIndex 65), (blockIndex 274), ByShape.mark65, ByShape.mark274, ByShape.template121, [
       (EN.Certificate.SharedKeys.v38933,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove431),
       (EN.Certificate.SharedKeys.v41363,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1049)]⟩,
     ⟨(blockIndex 65), (blockIndex 275), ByShape.mark65, ByShape.mark275, ByShape.template121, [
       (EN.Certificate.SharedKeys.v38913,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove431),
       (EN.Certificate.SharedKeys.v41386,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1050)]⟩,
     ⟨(blockIndex 65), (blockIndex 276), ByShape.mark65, ByShape.mark276, ByShape.template121, [
       (EN.Certificate.SharedKeys.v38929,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove431),
       (EN.Certificate.SharedKeys.v41392,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1050)]⟩,
     ⟨(blockIndex 65), (blockIndex 277), ByShape.mark65, ByShape.mark277, ByShape.template121, [
       (EN.Certificate.SharedKeys.v38931,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove431),
       (EN.Certificate.SharedKeys.v41394,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1050)]⟩,
     ⟨(blockIndex 65), (blockIndex 278), ByShape.mark65, ByShape.mark278, ByShape.template121, [
       (EN.Certificate.SharedKeys.v38922,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove430),
       (EN.Certificate.SharedKeys.v41362,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1050)]⟩,
     ⟨(blockIndex 65), (blockIndex 279), ByShape.mark65, ByShape.mark279, ByShape.template121, [
       (EN.Certificate.SharedKeys.v38934,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove431),
       (EN.Certificate.SharedKeys.v41371,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1050)]⟩,
     ⟨(blockIndex 65), (blockIndex 280), ByShape.mark65, ByShape.mark280, ByShape.template121, [
       (EN.Certificate.SharedKeys.v38935,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove431),
       (EN.Certificate.SharedKeys.v41378,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1050)]⟩,
     ⟨(blockIndex 65), (blockIndex 281), ByShape.mark65, ByShape.mark281, ByShape.template122, [
       (EN.Certificate.SharedKeys.v37340,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove438),
       (EN.Certificate.SharedKeys.v41328,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1059)]⟩,
     ⟨(blockIndex 65), (blockIndex 282), ByShape.mark65, ByShape.mark282, ByShape.template122, [
       (EN.Certificate.SharedKeys.v37356,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove438),
       (EN.Certificate.SharedKeys.v41338,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1059)]⟩,
     ⟨(blockIndex 65), (blockIndex 283), ByShape.mark65, ByShape.mark283, ByShape.template122, [
       (EN.Certificate.SharedKeys.v37357,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove438),
       (EN.Certificate.SharedKeys.v41339,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1059)]⟩,
     ⟨(blockIndex 65), (blockIndex 284), ByShape.mark65, ByShape.mark284, ByShape.template122, [
       (EN.Certificate.SharedKeys.v37319,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove438),
       (EN.Certificate.SharedKeys.v41321,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1059)]⟩,
     ⟨(blockIndex 65), (blockIndex 285), ByShape.mark65, ByShape.mark285, ByShape.template122, [
       (EN.Certificate.SharedKeys.v37349,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove438),
       (EN.Certificate.SharedKeys.v41334,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1059)]⟩,
     ⟨(blockIndex 65), (blockIndex 286), ByShape.mark65, ByShape.mark286, ByShape.template122, [
       (EN.Certificate.SharedKeys.v37330,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove438),
       (EN.Certificate.SharedKeys.v41271,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1059)]⟩,
     ⟨(blockIndex 65), (blockIndex 287), ByShape.mark65, ByShape.mark287, ByShape.template122, [
       (EN.Certificate.SharedKeys.v37352,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove438),
       (EN.Certificate.SharedKeys.v41336,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1059)]⟩,
     ⟨(blockIndex 65), (blockIndex 288), ByShape.mark65, ByShape.mark288, ByShape.template122, [
       (EN.Certificate.SharedKeys.v37351,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove438),
       (EN.Certificate.SharedKeys.v41283,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1059)]⟩,
     ⟨(blockIndex 65), (blockIndex 289), ByShape.mark65, ByShape.mark289, ByShape.template122, [
       (EN.Certificate.SharedKeys.v37354,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove438),
       (EN.Certificate.SharedKeys.v41294,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1059)]⟩,
     ⟨(blockIndex 65), (blockIndex 290), ByShape.mark65, ByShape.mark290, ByShape.template122, [
       (EN.Certificate.SharedKeys.v37355,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove438),
       (EN.Certificate.SharedKeys.v41304,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1059)]⟩,
     ⟨(blockIndex 65), (blockIndex 291), ByShape.mark65, ByShape.mark291, ByShape.template123, [
       (EN.Certificate.SharedKeys.v39058,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove441),
       (EN.Certificate.SharedKeys.v41444,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1061)]⟩,
     ⟨(blockIndex 65), (blockIndex 292), ByShape.mark65, ByShape.mark292, ByShape.template123, [
       (EN.Certificate.SharedKeys.v39076,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove441),
       (EN.Certificate.SharedKeys.v41453,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1062)]⟩,
     ⟨(blockIndex 65), (blockIndex 293), ByShape.mark65, ByShape.mark293, ByShape.template123, [
       (EN.Certificate.SharedKeys.v39077,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove441),
       (EN.Certificate.SharedKeys.v41454,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1062)]⟩,
     ⟨(blockIndex 65), (blockIndex 294), ByShape.mark65, ByShape.mark294, ByShape.template123, [
       (EN.Certificate.SharedKeys.v39073,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove441),
       (EN.Certificate.SharedKeys.v41420,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1061)]⟩,
     ⟨(blockIndex 65), (blockIndex 295), ByShape.mark65, ByShape.mark295, ByShape.template123, [
       (EN.Certificate.SharedKeys.v39035,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove441),
       (EN.Certificate.SharedKeys.v41443,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1062)]⟩,
     ⟨(blockIndex 65), (blockIndex 296), ByShape.mark65, ByShape.mark296, ByShape.template123, [
       (EN.Certificate.SharedKeys.v39068,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove441),
       (EN.Certificate.SharedKeys.v41449,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1062)]⟩,
     ⟨(blockIndex 65), (blockIndex 297), ByShape.mark65, ByShape.mark297, ByShape.template123, [
       (EN.Certificate.SharedKeys.v39047,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove441),
       (EN.Certificate.SharedKeys.v41409,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1062)]⟩,
     ⟨(blockIndex 65), (blockIndex 298), ByShape.mark65, ByShape.mark298, ByShape.template123, [
       (EN.Certificate.SharedKeys.v39071,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove441),
       (EN.Certificate.SharedKeys.v41451,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1062)]⟩,
     ⟨(blockIndex 65), (blockIndex 299), ByShape.mark65, ByShape.mark299, ByShape.template123, [
       (EN.Certificate.SharedKeys.v39070,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove441),
       (EN.Certificate.SharedKeys.v41419,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1062)]⟩,
     ⟨(blockIndex 65), (blockIndex 300), ByShape.mark65, ByShape.mark300, ByShape.template123, [
       (EN.Certificate.SharedKeys.v39074,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove441),
       (EN.Certificate.SharedKeys.v41428,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1062)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives12256
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives12288


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 65), (blockIndex 301), ByShape.mark65, ByShape.mark301, ByShape.template123, [
      (EN.Certificate.SharedKeys.v39075,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove441),
      (EN.Certificate.SharedKeys.v41435,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1062)]⟩,
     ⟨(blockIndex 66), (blockIndex 66), ByShape.mark66, ByShape.mark66, ByShape.template92, [
       (EN.Certificate.SharedKeys.v20188,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove121),
       (EN.Certificate.SharedKeys.v31681,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove716)]⟩,
     ⟨(blockIndex 66), (blockIndex 67), ByShape.mark66, ByShape.mark67, ByShape.template92, [
       (EN.Certificate.SharedKeys.v20189,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove121),
       (EN.Certificate.SharedKeys.v31685,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove716)]⟩,
     ⟨(blockIndex 66), (blockIndex 68), ByShape.mark66, ByShape.mark68, ByShape.template92, [
       (EN.Certificate.SharedKeys.v20191,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove121),
       (EN.Certificate.SharedKeys.v31684,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove716)]⟩,
     ⟨(blockIndex 66), (blockIndex 69), ByShape.mark66, ByShape.mark69, ByShape.template93, [
       (EN.Certificate.SharedKeys.v21134,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove123),
       (EN.Certificate.SharedKeys.v31775,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove718)]⟩,
     ⟨(blockIndex 66), (blockIndex 70), ByShape.mark66, ByShape.mark70, ByShape.template93, [
       (EN.Certificate.SharedKeys.v21150,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove123),
       (EN.Certificate.SharedKeys.v31796,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove718)]⟩,
     ⟨(blockIndex 66), (blockIndex 71), ByShape.mark66, ByShape.mark71, ByShape.template93, [
       (EN.Certificate.SharedKeys.v21151,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove123),
       (EN.Certificate.SharedKeys.v31805,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove718)]⟩,
     ⟨(blockIndex 66), (blockIndex 72), ByShape.mark66, ByShape.mark72, ByShape.template93, [
       (EN.Certificate.SharedKeys.v21149,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove123),
       (EN.Certificate.SharedKeys.v31786,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove718)]⟩,
     ⟨(blockIndex 66), (blockIndex 73), ByShape.mark66, ByShape.mark73, ByShape.template93, [
       (EN.Certificate.SharedKeys.v21135,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove124),
       (EN.Certificate.SharedKeys.v31813,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove718)]⟩,
     ⟨(blockIndex 66), (blockIndex 74), ByShape.mark66, ByShape.mark74, ByShape.template93, [
       (EN.Certificate.SharedKeys.v21148,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove123),
       (EN.Certificate.SharedKeys.v31827,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove718)]⟩,
     ⟨(blockIndex 66), (blockIndex 75), ByShape.mark66, ByShape.mark75, ByShape.template93, [
       (EN.Certificate.SharedKeys.v21143,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove123),
       (EN.Certificate.SharedKeys.v31820,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove718)]⟩,
     ⟨(blockIndex 66), (blockIndex 76), ByShape.mark66, ByShape.mark76, ByShape.template93, [
       (EN.Certificate.SharedKeys.v21153,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove123),
       (EN.Certificate.SharedKeys.v31830,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove718)]⟩,
     ⟨(blockIndex 66), (blockIndex 77), ByShape.mark66, ByShape.mark77, ByShape.template93, [
       (EN.Certificate.SharedKeys.v21152,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove123),
       (EN.Certificate.SharedKeys.v31828,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove718)]⟩,
     ⟨(blockIndex 66), (blockIndex 78), ByShape.mark66, ByShape.mark78, ByShape.template94, [
       (EN.Certificate.SharedKeys.v09627,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove11)]⟩,
     ⟨(blockIndex 66), (blockIndex 79), ByShape.mark66, ByShape.mark79, ByShape.template95, [
       (EN.Certificate.SharedKeys.v24227,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove150),
       (EN.Certificate.SharedKeys.v32617,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove737)]⟩,
     ⟨(blockIndex 66), (blockIndex 80), ByShape.mark66, ByShape.mark80, ByShape.template94, [
       (EN.Certificate.SharedKeys.v09681,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove11)]⟩,
     ⟨(blockIndex 66), (blockIndex 81), ByShape.mark66, ByShape.mark81, ByShape.template95, [
       (EN.Certificate.SharedKeys.v24217,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove150),
       (EN.Certificate.SharedKeys.v32590,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove737)]⟩,
     ⟨(blockIndex 66), (blockIndex 82), ByShape.mark66, ByShape.mark82, ByShape.template94, [
       (EN.Certificate.SharedKeys.v09688,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove11)]⟩,
     ⟨(blockIndex 66), (blockIndex 83), ByShape.mark66, ByShape.mark83, ByShape.template95, [
       (EN.Certificate.SharedKeys.v24233,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove150),
       (EN.Certificate.SharedKeys.v32620,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove737)]⟩,
     ⟨(blockIndex 66), (blockIndex 84), ByShape.mark66, ByShape.mark84, ByShape.template94, [
       (EN.Certificate.SharedKeys.v09634,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove12)]⟩,
     ⟨(blockIndex 66), (blockIndex 85), ByShape.mark66, ByShape.mark85, ByShape.template95, [
       (EN.Certificate.SharedKeys.v24228,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove151),
       (EN.Certificate.SharedKeys.v32619,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove737)]⟩,
     ⟨(blockIndex 66), (blockIndex 86), ByShape.mark66, ByShape.mark86, ByShape.template94, [
       (EN.Certificate.SharedKeys.v09675,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove11)]⟩,
     ⟨(blockIndex 66), (blockIndex 87), ByShape.mark66, ByShape.mark87, ByShape.template95, [
       (EN.Certificate.SharedKeys.v24232,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove150),
       (EN.Certificate.SharedKeys.v32618,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove737)]⟩,
     ⟨(blockIndex 66), (blockIndex 88), ByShape.mark66, ByShape.mark88, ByShape.template94, [
       (EN.Certificate.SharedKeys.v09695,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove11)]⟩,
     ⟨(blockIndex 66), (blockIndex 89), ByShape.mark66, ByShape.mark89, ByShape.template95, [
       (EN.Certificate.SharedKeys.v24218,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove151),
       (EN.Certificate.SharedKeys.v32599,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove737)]⟩,
     ⟨(blockIndex 66), (blockIndex 90), ByShape.mark66, ByShape.mark90, ByShape.template95, [
       (EN.Certificate.SharedKeys.v24223,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove150),
       (EN.Certificate.SharedKeys.v32607,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove737)]⟩,
     ⟨(blockIndex 66), (blockIndex 91), ByShape.mark66, ByShape.mark91, ByShape.template96, [
       (EN.Certificate.SharedKeys.v28283,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove154),
       (EN.Certificate.SharedKeys.v37226,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove742)]⟩,
     ⟨(blockIndex 66), (blockIndex 92), ByShape.mark66, ByShape.mark92, ByShape.template96, [
       (EN.Certificate.SharedKeys.v28291,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove153),
       (EN.Certificate.SharedKeys.v37233,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove742)]⟩,
     ⟨(blockIndex 66), (blockIndex 93), ByShape.mark66, ByShape.mark93, ByShape.template96, [
       (EN.Certificate.SharedKeys.v28299,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove154),
       (EN.Certificate.SharedKeys.v37235,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove742)]⟩,
     ⟨(blockIndex 66), (blockIndex 94), ByShape.mark66, ByShape.mark94, ByShape.template96, [
       (EN.Certificate.SharedKeys.v28298,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove154),
       (EN.Certificate.SharedKeys.v37234,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove742)]⟩,
     ⟨(blockIndex 66), (blockIndex 95), ByShape.mark66, ByShape.mark95, ByShape.template96, [
       (EN.Certificate.SharedKeys.v28288,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove154),
       (EN.Certificate.SharedKeys.v37231,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove742)]⟩,
     ⟨(blockIndex 66), (blockIndex 96), ByShape.mark66, ByShape.mark96, ByShape.template96, [
       (EN.Certificate.SharedKeys.v28297,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove154),
       (EN.Certificate.SharedKeys.v37232,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove742)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives12288
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives12320


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 66), (blockIndex 97), ByShape.mark66, ByShape.mark97, ByShape.template96, [
      (EN.Certificate.SharedKeys.v28300,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove154),
      (EN.Certificate.SharedKeys.v37237,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove742)]⟩,
     ⟨(blockIndex 66), (blockIndex 98), ByShape.mark66, ByShape.mark98, ByShape.template96, [
       (EN.Certificate.SharedKeys.v28302,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove154),
       (EN.Certificate.SharedKeys.v37236,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove742)]⟩,
     ⟨(blockIndex 66), (blockIndex 99), ByShape.mark66, ByShape.mark99, ByShape.template97, [
       (EN.Certificate.SharedKeys.v24988,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove161),
       (EN.Certificate.SharedKeys.v35046,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove757)]⟩,
     ⟨(blockIndex 66), (blockIndex 100), ByShape.mark66, ByShape.mark100, ByShape.template97, [
       (EN.Certificate.SharedKeys.v24999,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove161),
       (EN.Certificate.SharedKeys.v35049,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove757)]⟩,
     ⟨(blockIndex 66), (blockIndex 101), ByShape.mark66, ByShape.mark101, ByShape.template97, [
       (EN.Certificate.SharedKeys.v25002,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove161),
       (EN.Certificate.SharedKeys.v35052,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove757)]⟩,
     ⟨(blockIndex 66), (blockIndex 102), ByShape.mark66, ByShape.mark102, ByShape.template97, [
       (EN.Certificate.SharedKeys.v24989,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove162),
       (EN.Certificate.SharedKeys.v35048,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove757)]⟩,
     ⟨(blockIndex 66), (blockIndex 103), ByShape.mark66, ByShape.mark103, ByShape.template97, [
       (EN.Certificate.SharedKeys.v24997,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove161),
       (EN.Certificate.SharedKeys.v35047,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove757)]⟩,
     ⟨(blockIndex 66), (blockIndex 104), ByShape.mark66, ByShape.mark104, ByShape.template97, [
       (EN.Certificate.SharedKeys.v24998,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove161),
       (EN.Certificate.SharedKeys.v35048,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove758)]⟩,
     ⟨(blockIndex 66), (blockIndex 105), ByShape.mark66, ByShape.mark105, ByShape.template97, [
       (EN.Certificate.SharedKeys.v25000,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove161),
       (EN.Certificate.SharedKeys.v35050,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove757)]⟩,
     ⟨(blockIndex 66), (blockIndex 106), ByShape.mark66, ByShape.mark106, ByShape.template97, [
       (EN.Certificate.SharedKeys.v25001,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove161),
       (EN.Certificate.SharedKeys.v35050,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove758)]⟩,
     ⟨(blockIndex 66), (blockIndex 107), ByShape.mark66, ByShape.mark107, ByShape.template98, [
       (EN.Certificate.SharedKeys.v28591,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v37319,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove761)]⟩,
     ⟨(blockIndex 66), (blockIndex 108), ByShape.mark66, ByShape.mark108, ByShape.template98, [
       (EN.Certificate.SharedKeys.v28620,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v37352,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove761)]⟩,
     ⟨(blockIndex 66), (blockIndex 109), ByShape.mark66, ByShape.mark109, ByShape.template98, [
       (EN.Certificate.SharedKeys.v28622,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v37353,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove761)]⟩,
     ⟨(blockIndex 66), (blockIndex 110), ByShape.mark66, ByShape.mark110, ByShape.template98, [
       (EN.Certificate.SharedKeys.v28621,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v37351,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove761)]⟩,
     ⟨(blockIndex 66), (blockIndex 111), ByShape.mark66, ByShape.mark111, ByShape.template98, [
       (EN.Certificate.SharedKeys.v28601,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v37340,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove761)]⟩,
     ⟨(blockIndex 66), (blockIndex 112), ByShape.mark66, ByShape.mark112, ByShape.template98, [
       (EN.Certificate.SharedKeys.v28619,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v37350,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove761)]⟩,
     ⟨(blockIndex 66), (blockIndex 113), ByShape.mark66, ByShape.mark113, ByShape.template98, [
       (EN.Certificate.SharedKeys.v28610,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v37330,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove761)]⟩,
     ⟨(blockIndex 66), (blockIndex 114), ByShape.mark66, ByShape.mark114, ByShape.template98, [
       (EN.Certificate.SharedKeys.v28623,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v37356,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove761)]⟩,
     ⟨(blockIndex 66), (blockIndex 115), ByShape.mark66, ByShape.mark115, ByShape.template98, [
       (EN.Certificate.SharedKeys.v28625,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v37354,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove761)]⟩,
     ⟨(blockIndex 66), (blockIndex 116), ByShape.mark66, ByShape.mark116, ByShape.template99, [
       (EN.Certificate.SharedKeys.v28289,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove196),
       (EN.Certificate.SharedKeys.v38289,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove780)]⟩,
     ⟨(blockIndex 66), (blockIndex 117), ByShape.mark66, ByShape.mark117, ByShape.template99, [
       (EN.Certificate.SharedKeys.v28305,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove196),
       (EN.Certificate.SharedKeys.v38310,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove780)]⟩,
     ⟨(blockIndex 66), (blockIndex 118), ByShape.mark66, ByShape.mark118, ByShape.template99, [
       (EN.Certificate.SharedKeys.v28306,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove196),
       (EN.Certificate.SharedKeys.v38311,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove780)]⟩,
     ⟨(blockIndex 66), (blockIndex 119), ByShape.mark66, ByShape.mark119, ByShape.template99, [
       (EN.Certificate.SharedKeys.v28284,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove196),
       (EN.Certificate.SharedKeys.v38299,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove780)]⟩,
     ⟨(blockIndex 66), (blockIndex 120), ByShape.mark66, ByShape.mark120, ByShape.template99, [
       (EN.Certificate.SharedKeys.v28297,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove196),
       (EN.Certificate.SharedKeys.v38309,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove780)]⟩,
     ⟨(blockIndex 66), (blockIndex 121), ByShape.mark66, ByShape.mark121, ByShape.template99, [
       (EN.Certificate.SharedKeys.v28292,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove197),
       (EN.Certificate.SharedKeys.v38313,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove780)]⟩,
     ⟨(blockIndex 66), (blockIndex 122), ByShape.mark66, ByShape.mark122, ByShape.template99, [
       (EN.Certificate.SharedKeys.v28299,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove197),
       (EN.Certificate.SharedKeys.v38312,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove780)]⟩,
     ⟨(blockIndex 66), (blockIndex 123), ByShape.mark66, ByShape.mark123, ByShape.template99, [
       (EN.Certificate.SharedKeys.v28307,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove196),
       (EN.Certificate.SharedKeys.v38315,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove780)]⟩,
     ⟨(blockIndex 66), (blockIndex 124), ByShape.mark66, ByShape.mark124, ByShape.template100, [
       (EN.Certificate.SharedKeys.v31351,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove199),
       (EN.Certificate.SharedKeys.v38913,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove783)]⟩,
     ⟨(blockIndex 66), (blockIndex 125), ByShape.mark66, ByShape.mark125, ByShape.template100, [
       (EN.Certificate.SharedKeys.v31360,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove199),
       (EN.Certificate.SharedKeys.v38931,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove783)]⟩,
     ⟨(blockIndex 66), (blockIndex 126), ByShape.mark66, ByShape.mark126, ByShape.template100, [
       (EN.Certificate.SharedKeys.v31361,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove199),
       (EN.Certificate.SharedKeys.v38932,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove783)]⟩,
     ⟨(blockIndex 66), (blockIndex 127), ByShape.mark66, ByShape.mark127, ByShape.template100, [
       (EN.Certificate.SharedKeys.v31360,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove200),
       (EN.Certificate.SharedKeys.v38922,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove782)]⟩,
     ⟨(blockIndex 66), (blockIndex 128), ByShape.mark66, ByShape.mark128, ByShape.template100, [
       (EN.Certificate.SharedKeys.v31352,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove201),
       (EN.Certificate.SharedKeys.v38919,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove783)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives12320
end
end

section
section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives12352


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 66), (blockIndex 129), ByShape.mark66, ByShape.mark129, ByShape.template100, [
      (EN.Certificate.SharedKeys.v31359,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove199),
      (EN.Certificate.SharedKeys.v38930,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove783)]⟩,
     ⟨(blockIndex 66), (blockIndex 130), ByShape.mark66, ByShape.mark130, ByShape.template100, [
       (EN.Certificate.SharedKeys.v31362,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove199),
       (EN.Certificate.SharedKeys.v38936,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove783)]⟩,
     ⟨(blockIndex 66), (blockIndex 131), ByShape.mark66, ByShape.mark131, ByShape.template100, [
       (EN.Certificate.SharedKeys.v31362,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove200),
       (EN.Certificate.SharedKeys.v38933,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove783)]⟩,
     ⟨(blockIndex 66), (blockIndex 132), ByShape.mark66, ByShape.mark132, ByShape.template100, [
       (EN.Certificate.SharedKeys.v31364,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove199),
       (EN.Certificate.SharedKeys.v38934,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove783)]⟩,
     ⟨(blockIndex 66), (blockIndex 133), ByShape.mark66, ByShape.mark133, ByShape.template101, [
       (EN.Certificate.SharedKeys.v28602,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove209),
       (EN.Certificate.SharedKeys.v38397,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove794)]⟩,
     ⟨(blockIndex 66), (blockIndex 134), ByShape.mark66, ByShape.mark134, ByShape.template101, [
       (EN.Certificate.SharedKeys.v28630,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove209),
       (EN.Certificate.SharedKeys.v38417,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove794)]⟩,
     ⟨(blockIndex 66), (blockIndex 135), ByShape.mark66, ByShape.mark135, ByShape.template101, [
       (EN.Certificate.SharedKeys.v28631,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove209),
       (EN.Certificate.SharedKeys.v38418,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove794)]⟩,
     ⟨(blockIndex 66), (blockIndex 136), ByShape.mark66, ByShape.mark136, ByShape.template101, [
       (EN.Certificate.SharedKeys.v28592,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove209),
       (EN.Certificate.SharedKeys.v38406,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove794)]⟩,
     ⟨(blockIndex 66), (blockIndex 137), ByShape.mark66, ByShape.mark137, ByShape.template101, [
       (EN.Certificate.SharedKeys.v28619,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove209),
       (EN.Certificate.SharedKeys.v38416,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove794)]⟩,
     ⟨(blockIndex 66), (blockIndex 138), ByShape.mark66, ByShape.mark138, ByShape.template101, [
       (EN.Certificate.SharedKeys.v28611,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove209),
       (EN.Certificate.SharedKeys.v38406,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove795)]⟩,
     ⟨(blockIndex 66), (blockIndex 139), ByShape.mark66, ByShape.mark139, ByShape.template101, [
       (EN.Certificate.SharedKeys.v28627,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove209),
       (EN.Certificate.SharedKeys.v38420,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove794)]⟩,
     ⟨(blockIndex 66), (blockIndex 140), ByShape.mark66, ByShape.mark140, ByShape.template101, [
       (EN.Certificate.SharedKeys.v28628,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove209),
       (EN.Certificate.SharedKeys.v38419,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove794)]⟩,
     ⟨(blockIndex 66), (blockIndex 141), ByShape.mark66, ByShape.mark141, ByShape.template101, [
       (EN.Certificate.SharedKeys.v28632,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove209),
       (EN.Certificate.SharedKeys.v38420,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove795)]⟩,
     ⟨(blockIndex 66), (blockIndex 142), ByShape.mark66, ByShape.mark142, ByShape.template102, [
       (EN.Certificate.SharedKeys.v31476,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove211),
       (EN.Certificate.SharedKeys.v39035,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove798)]⟩,
     ⟨(blockIndex 66), (blockIndex 143), ByShape.mark66, ByShape.mark143, ByShape.template102, [
       (EN.Certificate.SharedKeys.v31494,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove211),
       (EN.Certificate.SharedKeys.v39071,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove798)]⟩,
     ⟨(blockIndex 66), (blockIndex 144), ByShape.mark66, ByShape.mark144, ByShape.template102, [
       (EN.Certificate.SharedKeys.v31495,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove211),
       (EN.Certificate.SharedKeys.v39072,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove798)]⟩,
     ⟨(blockIndex 66), (blockIndex 145), ByShape.mark66, ByShape.mark145, ByShape.template102, [
       (EN.Certificate.SharedKeys.v31493,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove211),
       (EN.Certificate.SharedKeys.v39070,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove798)]⟩,
     ⟨(blockIndex 66), (blockIndex 146), ByShape.mark66, ByShape.mark146, ByShape.template102, [
       (EN.Certificate.SharedKeys.v31477,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove212),
       (EN.Certificate.SharedKeys.v39058,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove798)]⟩,
     ⟨(blockIndex 66), (blockIndex 147), ByShape.mark66, ByShape.mark147, ByShape.template102, [
       (EN.Certificate.SharedKeys.v31492,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove211),
       (EN.Certificate.SharedKeys.v39069,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove798)]⟩,
     ⟨(blockIndex 66), (blockIndex 148), ByShape.mark66, ByShape.mark148, ByShape.template102, [
       (EN.Certificate.SharedKeys.v31486,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove211),
       (EN.Certificate.SharedKeys.v39047,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove798)]⟩,
     ⟨(blockIndex 66), (blockIndex 149), ByShape.mark66, ByShape.mark149, ByShape.template102, [
       (EN.Certificate.SharedKeys.v31497,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove211),
       (EN.Certificate.SharedKeys.v39076,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove798)]⟩,
     ⟨(blockIndex 66), (blockIndex 150), ByShape.mark66, ByShape.mark150, ByShape.template102, [
       (EN.Certificate.SharedKeys.v31496,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove211),
       (EN.Certificate.SharedKeys.v39073,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove798)]⟩,
     ⟨(blockIndex 66), (blockIndex 151), ByShape.mark66, ByShape.mark151, ByShape.template102, [
       (EN.Certificate.SharedKeys.v31499,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove211),
       (EN.Certificate.SharedKeys.v39074,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove798)]⟩,
     ⟨(blockIndex 66), (blockIndex 152), ByShape.mark66, ByShape.mark152, ByShape.template103, [
       (EN.Certificate.SharedKeys.v09625,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove11)]⟩,
     ⟨(blockIndex 66), (blockIndex 153), ByShape.mark66, ByShape.mark153, ByShape.template104, [
       (EN.Certificate.SharedKeys.v25778,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove264),
       (EN.Certificate.SharedKeys.v37047,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove860)]⟩,
     ⟨(blockIndex 66), (blockIndex 154), ByShape.mark66, ByShape.mark154, ByShape.template103, [
       (EN.Certificate.SharedKeys.v09679,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove11)]⟩,
     ⟨(blockIndex 66), (blockIndex 155), ByShape.mark66, ByShape.mark155, ByShape.template104, [
       (EN.Certificate.SharedKeys.v25781,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove264),
       (EN.Certificate.SharedKeys.v37048,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove862)]⟩,
     ⟨(blockIndex 66), (blockIndex 156), ByShape.mark66, ByShape.mark156, ByShape.template103, [
       (EN.Certificate.SharedKeys.v09686,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove11)]⟩,
     ⟨(blockIndex 66), (blockIndex 157), ByShape.mark66, ByShape.mark157, ByShape.template104, [
       (EN.Certificate.SharedKeys.v25753,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove264),
       (EN.Certificate.SharedKeys.v37041,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove863)]⟩,
     ⟨(blockIndex 66), (blockIndex 158), ByShape.mark66, ByShape.mark158, ByShape.template103, [
       (EN.Certificate.SharedKeys.v09633,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove12)]⟩,
     ⟨(blockIndex 66), (blockIndex 159), ByShape.mark66, ByShape.mark159, ByShape.template104, [
       (EN.Certificate.SharedKeys.v25766,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove264),
       (EN.Certificate.SharedKeys.v37049,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove861)]⟩,
     ⟨(blockIndex 66), (blockIndex 160), ByShape.mark66, ByShape.mark160, ByShape.template103, [
       (EN.Certificate.SharedKeys.v09674,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove11)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives12352
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives12384


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 66), (blockIndex 161), ByShape.mark66, ByShape.mark161, ByShape.template104, [
      (EN.Certificate.SharedKeys.v25745,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove264),
      (EN.Certificate.SharedKeys.v37045,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove862)]⟩,
     ⟨(blockIndex 66), (blockIndex 162), ByShape.mark66, ByShape.mark162, ByShape.template103, [
       (EN.Certificate.SharedKeys.v09693,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove11)]⟩,
     ⟨(blockIndex 66), (blockIndex 163), ByShape.mark66, ByShape.mark163, ByShape.template104, [
       (EN.Certificate.SharedKeys.v25771,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove264),
       (EN.Certificate.SharedKeys.v37050,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove862)]⟩,
     ⟨(blockIndex 66), (blockIndex 164), ByShape.mark66, ByShape.mark164, ByShape.template104, [
       (EN.Certificate.SharedKeys.v25760,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove264),
       (EN.Certificate.SharedKeys.v37046,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove862)]⟩,
     ⟨(blockIndex 66), (blockIndex 165), ByShape.mark66, ByShape.mark165, ByShape.template105, [
       (EN.Certificate.SharedKeys.v28330,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove266),
       (EN.Certificate.SharedKeys.v37257,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove866)]⟩,
     ⟨(blockIndex 66), (blockIndex 166), ByShape.mark66, ByShape.mark166, ByShape.template105, [
       (EN.Certificate.SharedKeys.v28345,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove266),
       (EN.Certificate.SharedKeys.v37284,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove866)]⟩,
     ⟨(blockIndex 66), (blockIndex 167), ByShape.mark66, ByShape.mark167, ByShape.template105, [
       (EN.Certificate.SharedKeys.v28321,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove266),
       (EN.Certificate.SharedKeys.v37276,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove866)]⟩,
     ⟨(blockIndex 66), (blockIndex 168), ByShape.mark66, ByShape.mark168, ByShape.template105, [
       (EN.Certificate.SharedKeys.v28338,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove266),
       (EN.Certificate.SharedKeys.v37267,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove866)]⟩,
     ⟨(blockIndex 66), (blockIndex 169), ByShape.mark66, ByShape.mark169, ByShape.template105, [
       (EN.Certificate.SharedKeys.v28351,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove266),
       (EN.Certificate.SharedKeys.v37291,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove866)]⟩,
     ⟨(blockIndex 66), (blockIndex 170), ByShape.mark66, ByShape.mark170, ByShape.template105, [
       (EN.Certificate.SharedKeys.v28363,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove266),
       (EN.Certificate.SharedKeys.v37307,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove866)]⟩,
     ⟨(blockIndex 66), (blockIndex 171), ByShape.mark66, ByShape.mark171, ByShape.template105, [
       (EN.Certificate.SharedKeys.v28360,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove266),
       (EN.Certificate.SharedKeys.v37302,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove866)]⟩,
     ⟨(blockIndex 66), (blockIndex 172), ByShape.mark66, ByShape.mark172, ByShape.template105, [
       (EN.Certificate.SharedKeys.v28365,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove266),
       (EN.Certificate.SharedKeys.v37309,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove866)]⟩,
     ⟨(blockIndex 66), (blockIndex 173), ByShape.mark66, ByShape.mark173, ByShape.template110, [
       (EN.Certificate.SharedKeys.v27576,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v38803,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove875)]⟩,
     ⟨(blockIndex 66), (blockIndex 174), ByShape.mark66, ByShape.mark174, ByShape.template110, [
       (EN.Certificate.SharedKeys.v27594,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v38819,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove875)]⟩,
     ⟨(blockIndex 66), (blockIndex 175), ByShape.mark66, ByShape.mark175, ByShape.template110, [
       (EN.Certificate.SharedKeys.v27592,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v38812,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove875)]⟩,
     ⟨(blockIndex 66), (blockIndex 176), ByShape.mark66, ByShape.mark176, ByShape.template110, [
       (EN.Certificate.SharedKeys.v27559,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v38804,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove876)]⟩,
     ⟨(blockIndex 66), (blockIndex 177), ByShape.mark66, ByShape.mark177, ByShape.template110, [
       (EN.Certificate.SharedKeys.v27568,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v38827,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove875)]⟩,
     ⟨(blockIndex 66), (blockIndex 178), ByShape.mark66, ByShape.mark178, ByShape.template110, [
       (EN.Certificate.SharedKeys.v27583,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v38824,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove875)]⟩,
     ⟨(blockIndex 66), (blockIndex 179), ByShape.mark66, ByShape.mark179, ByShape.template110, [
       (EN.Certificate.SharedKeys.v27590,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v38820,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove876)]⟩,
     ⟨(blockIndex 66), (blockIndex 180), ByShape.mark66, ByShape.mark180, ByShape.template110, [
       (EN.Certificate.SharedKeys.v27593,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v38829,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove875)]⟩,
     ⟨(blockIndex 66), (blockIndex 181), ByShape.mark66, ByShape.mark181, ByShape.template111, [
       (EN.Certificate.SharedKeys.v31676,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove279),
       (EN.Certificate.SharedKeys.v38962,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove878)]⟩,
     ⟨(blockIndex 66), (blockIndex 182), ByShape.mark66, ByShape.mark182, ByShape.template111, [
       (EN.Certificate.SharedKeys.v31689,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove279),
       (EN.Certificate.SharedKeys.v38992,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove878)]⟩,
     ⟨(blockIndex 66), (blockIndex 183), ByShape.mark66, ByShape.mark183, ByShape.template111, [
       (EN.Certificate.SharedKeys.v31688,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove279),
       (EN.Certificate.SharedKeys.v38983,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove878)]⟩,
     ⟨(blockIndex 66), (blockIndex 184), ByShape.mark66, ByShape.mark184, ByShape.template111, [
       (EN.Certificate.SharedKeys.v31688,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove280),
       (EN.Certificate.SharedKeys.v38973,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove878)]⟩,
     ⟨(blockIndex 66), (blockIndex 185), ByShape.mark66, ByShape.mark185, ByShape.template111, [
       (EN.Certificate.SharedKeys.v31655,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove279),
       (EN.Certificate.SharedKeys.v39000,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove878)]⟩,
     ⟨(blockIndex 66), (blockIndex 186), ByShape.mark66, ByShape.mark186, ByShape.template111, [
       (EN.Certificate.SharedKeys.v31682,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove279),
       (EN.Certificate.SharedKeys.v39023,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove878)]⟩,
     ⟨(blockIndex 66), (blockIndex 187), ByShape.mark66, ByShape.mark187, ByShape.template111, [
       (EN.Certificate.SharedKeys.v31682,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove280),
       (EN.Certificate.SharedKeys.v39018,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove878)]⟩,
     ⟨(blockIndex 66), (blockIndex 188), ByShape.mark66, ByShape.mark188, ByShape.template111, [
       (EN.Certificate.SharedKeys.v31663,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove279),
       (EN.Certificate.SharedKeys.v39013,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove878)]⟩,
     ⟨(blockIndex 66), (blockIndex 189), ByShape.mark66, ByShape.mark189, ByShape.template111, [
       (EN.Certificate.SharedKeys.v31690,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove279),
       (EN.Certificate.SharedKeys.v39025,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove878)]⟩,
     ⟨(blockIndex 66), (blockIndex 190), ByShape.mark66, ByShape.mark190, ByShape.template112, [
       (EN.Certificate.SharedKeys.v27325,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove303),
       (EN.Certificate.SharedKeys.v37292,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove902)]⟩,
     ⟨(blockIndex 66), (blockIndex 191), ByShape.mark66, ByShape.mark191, ByShape.template112, [
       (EN.Certificate.SharedKeys.v27331,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove303),
       (EN.Certificate.SharedKeys.v37303,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove902)]⟩,
     ⟨(blockIndex 66), (blockIndex 192), ByShape.mark66, ByShape.mark192, ByShape.template112, [
       (EN.Certificate.SharedKeys.v27330,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove303),
       (EN.Certificate.SharedKeys.v37298,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove902)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives12384
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives12416


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 66), (blockIndex 193), ByShape.mark66, ByShape.mark193, ByShape.template112, [
      (EN.Certificate.SharedKeys.v27306,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove303),
      (EN.Certificate.SharedKeys.v37258,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove902)]⟩,
     ⟨(blockIndex 66), (blockIndex 194), ByShape.mark66, ByShape.mark194, ByShape.template112, [
       (EN.Certificate.SharedKeys.v27325,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove304),
       (EN.Certificate.SharedKeys.v37307,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove902)]⟩,
     ⟨(blockIndex 66), (blockIndex 195), ByShape.mark66, ByShape.mark195, ByShape.template112, [
       (EN.Certificate.SharedKeys.v27314,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove304),
       (EN.Certificate.SharedKeys.v37285,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove902)]⟩,
     ⟨(blockIndex 66), (blockIndex 196), ByShape.mark66, ByShape.mark196, ByShape.template112, [
       (EN.Certificate.SharedKeys.v27314,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove303),
       (EN.Certificate.SharedKeys.v37268,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove902)]⟩,
     ⟨(blockIndex 66), (blockIndex 197), ByShape.mark66, ByShape.mark197, ByShape.template112, [
       (EN.Certificate.SharedKeys.v27331,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove304),
       (EN.Certificate.SharedKeys.v37311,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove902)]⟩,
     ⟨(blockIndex 66), (blockIndex 198), ByShape.mark66, ByShape.mark198, ByShape.template113, [
       (EN.Certificate.SharedKeys.v29246,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v37553,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove905)]⟩,
     ⟨(blockIndex 66), (blockIndex 199), ByShape.mark66, ByShape.mark199, ByShape.template113, [
       (EN.Certificate.SharedKeys.v29261,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v37565,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove905)]⟩,
     ⟨(blockIndex 66), (blockIndex 200), ByShape.mark66, ByShape.mark200, ByShape.template113, [
       (EN.Certificate.SharedKeys.v29252,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v37561,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove905)]⟩,
     ⟨(blockIndex 66), (blockIndex 201), ByShape.mark66, ByShape.mark201, ByShape.template113, [
       (EN.Certificate.SharedKeys.v29257,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v37555,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove906)]⟩,
     ⟨(blockIndex 66), (blockIndex 202), ByShape.mark66, ByShape.mark202, ByShape.template113, [
       (EN.Certificate.SharedKeys.v29212,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v37554,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove907)]⟩,
     ⟨(blockIndex 66), (blockIndex 203), ByShape.mark66, ByShape.mark203, ByShape.template113, [
       (EN.Certificate.SharedKeys.v29264,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v37568,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove905)]⟩,
     ⟨(blockIndex 66), (blockIndex 204), ByShape.mark66, ByShape.mark204, ByShape.template113, [
       (EN.Certificate.SharedKeys.v29239,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v37566,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove907)]⟩,
     ⟨(blockIndex 66), (blockIndex 205), ByShape.mark66, ByShape.mark205, ByShape.template113, [
       (EN.Certificate.SharedKeys.v29222,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v37556,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove908)]⟩,
     ⟨(blockIndex 66), (blockIndex 206), ByShape.mark66, ByShape.mark206, ByShape.template113, [
       (EN.Certificate.SharedKeys.v29267,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v37570,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove905)]⟩,
     ⟨(blockIndex 66), (blockIndex 207), ByShape.mark66, ByShape.mark207, ByShape.template114, [
       (EN.Certificate.SharedKeys.v29178,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove319),
       (EN.Certificate.SharedKeys.v39001,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove915)]⟩,
     ⟨(blockIndex 66), (blockIndex 208), ByShape.mark66, ByShape.mark208, ByShape.template114, [
       (EN.Certificate.SharedKeys.v29195,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove319),
       (EN.Certificate.SharedKeys.v39014,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove915)]⟩,
     ⟨(blockIndex 66), (blockIndex 209), ByShape.mark66, ByShape.mark209, ByShape.template114, [
       (EN.Certificate.SharedKeys.v29194,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove319),
       (EN.Certificate.SharedKeys.v39008,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove915)]⟩,
     ⟨(blockIndex 66), (blockIndex 210), ByShape.mark66, ByShape.mark210, ByShape.template114, [
       (EN.Certificate.SharedKeys.v29144,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove319),
       (EN.Certificate.SharedKeys.v38963,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove915)]⟩,
     ⟨(blockIndex 66), (blockIndex 211), ByShape.mark66, ByShape.mark211, ByShape.template114, [
       (EN.Certificate.SharedKeys.v29184,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove319),
       (EN.Certificate.SharedKeys.v39023,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove915)]⟩,
     ⟨(blockIndex 66), (blockIndex 212), ByShape.mark66, ByShape.mark212, ByShape.template114, [
       (EN.Certificate.SharedKeys.v29189,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove319),
       (EN.Certificate.SharedKeys.v39019,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove915)]⟩,
     ⟨(blockIndex 66), (blockIndex 213), ByShape.mark66, ByShape.mark213, ByShape.template114, [
       (EN.Certificate.SharedKeys.v29163,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove319),
       (EN.Certificate.SharedKeys.v38993,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove915)]⟩,
     ⟨(blockIndex 66), (blockIndex 214), ByShape.mark66, ByShape.mark214, ByShape.template114, [
       (EN.Certificate.SharedKeys.v29154,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove319),
       (EN.Certificate.SharedKeys.v38974,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove915)]⟩,
     ⟨(blockIndex 66), (blockIndex 215), ByShape.mark66, ByShape.mark215, ByShape.template114, [
       (EN.Certificate.SharedKeys.v29196,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove319),
       (EN.Certificate.SharedKeys.v39027,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove915)]⟩,
     ⟨(blockIndex 66), (blockIndex 216), ByShape.mark66, ByShape.mark216, ByShape.template115, [
       (EN.Certificate.SharedKeys.v31814,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove322),
       (EN.Certificate.SharedKeys.v39833,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove917)]⟩,
     ⟨(blockIndex 66), (blockIndex 217), ByShape.mark66, ByShape.mark217, ByShape.template115, [
       (EN.Certificate.SharedKeys.v31835,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove322),
       (EN.Certificate.SharedKeys.v39847,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove917)]⟩,
     ⟨(blockIndex 66), (blockIndex 218), ByShape.mark66, ByShape.mark218, ByShape.template115, [
       (EN.Certificate.SharedKeys.v31834,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove322),
       (EN.Certificate.SharedKeys.v39842,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove917)]⟩,
     ⟨(blockIndex 66), (blockIndex 219), ByShape.mark66, ByShape.mark219, ByShape.template115, [
       (EN.Certificate.SharedKeys.v31833,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove322),
       (EN.Certificate.SharedKeys.v39835,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove918)]⟩,
     ⟨(blockIndex 66), (blockIndex 220), ByShape.mark66, ByShape.mark220, ByShape.template115, [
       (EN.Certificate.SharedKeys.v31776,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove322),
       (EN.Certificate.SharedKeys.v39834,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove919)]⟩,
     ⟨(blockIndex 66), (blockIndex 221), ByShape.mark66, ByShape.mark221, ByShape.template115, [
       (EN.Certificate.SharedKeys.v31827,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove322),
       (EN.Certificate.SharedKeys.v39852,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove917)]⟩,
     ⟨(blockIndex 66), (blockIndex 222), ByShape.mark66, ByShape.mark222, ByShape.template115, [
       (EN.Certificate.SharedKeys.v31821,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove322),
       (EN.Certificate.SharedKeys.v39850,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove917)]⟩,
     ⟨(blockIndex 66), (blockIndex 223), ByShape.mark66, ByShape.mark223, ByShape.template115, [
       (EN.Certificate.SharedKeys.v31797,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove322),
       (EN.Certificate.SharedKeys.v39848,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove919)]⟩,
     ⟨(blockIndex 66), (blockIndex 224), ByShape.mark66, ByShape.mark224, ByShape.template115, [
       (EN.Certificate.SharedKeys.v31787,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove322),
       (EN.Certificate.SharedKeys.v39836,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove920)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives12416
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives12448


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 66), (blockIndex 225), ByShape.mark66, ByShape.mark225, ByShape.template115, [
      (EN.Certificate.SharedKeys.v31836,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove322),
      (EN.Certificate.SharedKeys.v39854,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove917)]⟩,
     ⟨(blockIndex 66), (blockIndex 226), ByShape.mark66, ByShape.mark226, ByShape.template116, [
       (EN.Certificate.SharedKeys.v32637,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove391),
       (EN.Certificate.SharedKeys.v41137,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove994)]⟩,
     ⟨(blockIndex 66), (blockIndex 227), ByShape.mark66, ByShape.mark227, ByShape.template116, [
       (EN.Certificate.SharedKeys.v32603,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove391),
       (EN.Certificate.SharedKeys.v41127,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove996)]⟩,
     ⟨(blockIndex 66), (blockIndex 228), ByShape.mark66, ByShape.mark228, ByShape.template116, [
       (EN.Certificate.SharedKeys.v32624,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove391),
       (EN.Certificate.SharedKeys.v41140,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove996)]⟩,
     ⟨(blockIndex 66), (blockIndex 229), ByShape.mark66, ByShape.mark229, ByShape.template116, [
       (EN.Certificate.SharedKeys.v32633,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove391),
       (EN.Certificate.SharedKeys.v41138,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove995)]⟩,
     ⟨(blockIndex 66), (blockIndex 230), ByShape.mark66, ByShape.mark230, ByShape.template116, [
       (EN.Certificate.SharedKeys.v32618,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove391),
       (EN.Certificate.SharedKeys.v41136,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove996)]⟩,
     ⟨(blockIndex 66), (blockIndex 231), ByShape.mark66, ByShape.mark231, ByShape.template116, [
       (EN.Certificate.SharedKeys.v32594,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove391),
       (EN.Certificate.SharedKeys.v41128,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove997)]⟩,
     ⟨(blockIndex 66), (blockIndex 232), ByShape.mark66, ByShape.mark232, ByShape.template116, [
       (EN.Certificate.SharedKeys.v32611,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove391),
       (EN.Certificate.SharedKeys.v41123,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove996)]⟩,
     ⟨(blockIndex 66), (blockIndex 233), ByShape.mark66, ByShape.mark233, ByShape.template116, [
       (EN.Certificate.SharedKeys.v32629,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove391),
       (EN.Certificate.SharedKeys.v41130,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove995)]⟩,
     ⟨(blockIndex 66), (blockIndex 234), ByShape.mark66, ByShape.mark234, ByShape.template117, [
       (EN.Certificate.SharedKeys.v38300,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove393),
       (EN.Certificate.SharedKeys.v41230,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1000)]⟩,
     ⟨(blockIndex 66), (blockIndex 235), ByShape.mark66, ByShape.mark235, ByShape.template117, [
       (EN.Certificate.SharedKeys.v38321,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove393),
       (EN.Certificate.SharedKeys.v41245,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1000)]⟩,
     ⟨(blockIndex 66), (blockIndex 236), ByShape.mark66, ByShape.mark236, ByShape.template117, [
       (EN.Certificate.SharedKeys.v38322,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove393),
       (EN.Certificate.SharedKeys.v41246,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1000)]⟩,
     ⟨(blockIndex 66), (blockIndex 237), ByShape.mark66, ByShape.mark237, ByShape.template117, [
       (EN.Certificate.SharedKeys.v38320,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove393),
       (EN.Certificate.SharedKeys.v41192,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1000)]⟩,
     ⟨(blockIndex 66), (blockIndex 238), ByShape.mark66, ByShape.mark238, ByShape.template117, [
       (EN.Certificate.SharedKeys.v38290,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove393),
       (EN.Certificate.SharedKeys.v41237,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1000)]⟩,
     ⟨(blockIndex 66), (blockIndex 239), ByShape.mark66, ByShape.mark239, ByShape.template117, [
       (EN.Certificate.SharedKeys.v38309,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove393),
       (EN.Certificate.SharedKeys.v41244,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1000)]⟩,
     ⟨(blockIndex 66), (blockIndex 240), ByShape.mark66, ByShape.mark240, ByShape.template117, [
       (EN.Certificate.SharedKeys.v38318,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove393),
       (EN.Certificate.SharedKeys.v41247,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1000)]⟩,
     ⟨(blockIndex 66), (blockIndex 241), ByShape.mark66, ByShape.mark241, ByShape.template117, [
       (EN.Certificate.SharedKeys.v38323,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove393),
       (EN.Certificate.SharedKeys.v41203,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1000)]⟩,
     ⟨(blockIndex 66), (blockIndex 242), ByShape.mark66, ByShape.mark242, ByShape.template117, [
       (EN.Certificate.SharedKeys.v38324,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove393),
       (EN.Certificate.SharedKeys.v41222,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1000)]⟩,
     ⟨(blockIndex 66), (blockIndex 243), ByShape.mark66, ByShape.mark243, ByShape.template118, [
       (EN.Certificate.SharedKeys.v35061,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove401),
       (EN.Certificate.SharedKeys.v41168,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1012)]⟩,
     ⟨(blockIndex 66), (blockIndex 244), ByShape.mark66, ByShape.mark244, ByShape.template118, [
       (EN.Certificate.SharedKeys.v35063,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove401),
       (EN.Certificate.SharedKeys.v41176,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1012)]⟩,
     ⟨(blockIndex 66), (blockIndex 245), ByShape.mark66, ByShape.mark245, ByShape.template118, [
       (EN.Certificate.SharedKeys.v35064,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove401),
       (EN.Certificate.SharedKeys.v41177,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1012)]⟩,
     ⟨(blockIndex 66), (blockIndex 246), ByShape.mark66, ByShape.mark246, ByShape.template118, [
       (EN.Certificate.SharedKeys.v35054,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove401),
       (EN.Certificate.SharedKeys.v41169,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1013)]⟩,
     ⟨(blockIndex 66), (blockIndex 247), ByShape.mark66, ByShape.mark247, ByShape.template118, [
       (EN.Certificate.SharedKeys.v35047,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove401),
       (EN.Certificate.SharedKeys.v41175,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1012)]⟩,
     ⟨(blockIndex 66), (blockIndex 248), ByShape.mark66, ByShape.mark248, ByShape.template118, [
       (EN.Certificate.SharedKeys.v35061,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove402),
       (EN.Certificate.SharedKeys.v41147,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1012)]⟩,
     ⟨(blockIndex 66), (blockIndex 249), ByShape.mark66, ByShape.mark249, ByShape.template118, [
       (EN.Certificate.SharedKeys.v35062,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove401),
       (EN.Certificate.SharedKeys.v41178,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1012)]⟩,
     ⟨(blockIndex 66), (blockIndex 250), ByShape.mark66, ByShape.mark250, ByShape.template118, [
       (EN.Certificate.SharedKeys.v35063,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove402),
       (EN.Certificate.SharedKeys.v41153,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1012)]⟩,
     ⟨(blockIndex 66), (blockIndex 251), ByShape.mark66, ByShape.mark251, ByShape.template118, [
       (EN.Certificate.SharedKeys.v35064,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove402),
       (EN.Certificate.SharedKeys.v41161,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1013)]⟩,
     ⟨(blockIndex 66), (blockIndex 252), ByShape.mark66, ByShape.mark252, ByShape.template119, [
       (EN.Certificate.SharedKeys.v38407,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove405),
       (EN.Certificate.SharedKeys.v41321,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1016)]⟩,
     ⟨(blockIndex 66), (blockIndex 253), ByShape.mark66, ByShape.mark253, ByShape.template119, [
       (EN.Certificate.SharedKeys.v38426,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove405),
       (EN.Certificate.SharedKeys.v41336,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1016)]⟩,
     ⟨(blockIndex 66), (blockIndex 254), ByShape.mark66, ByShape.mark254, ByShape.template119, [
       (EN.Certificate.SharedKeys.v38427,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove405),
       (EN.Certificate.SharedKeys.v41337,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1016)]⟩,
     ⟨(blockIndex 66), (blockIndex 255), ByShape.mark66, ByShape.mark255, ByShape.template119, [
       (EN.Certificate.SharedKeys.v38425,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove405),
       (EN.Certificate.SharedKeys.v41283,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1016)]⟩,
     ⟨(blockIndex 66), (blockIndex 256), ByShape.mark66, ByShape.mark256, ByShape.template119, [
       (EN.Certificate.SharedKeys.v38398,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove405),
       (EN.Certificate.SharedKeys.v41328,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1016)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives12448
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives1248


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 7), (blockIndex 37), ByShape.mark7, ByShape.mark37, ByShape.template134, [
      (EN.Certificate.SharedKeys.v17140,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove76),
      (EN.Certificate.SharedKeys.v24938,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove687)]⟩,
     ⟨(blockIndex 7), (blockIndex 38), ByShape.mark7, ByShape.mark38, ByShape.template134, [
       (EN.Certificate.SharedKeys.v17140,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove77),
       (EN.Certificate.SharedKeys.v24936,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove687)]⟩,
     ⟨(blockIndex 7), (blockIndex 39), ByShape.mark7, ByShape.mark39, ByShape.template134, [
       (EN.Certificate.SharedKeys.v17141,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove76),
       (EN.Certificate.SharedKeys.v24940,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove687)]⟩,
     ⟨(blockIndex 7), (blockIndex 40), ByShape.mark7, ByShape.mark40, ByShape.template135, [
       (EN.Certificate.SharedKeys.v05494,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 7), (blockIndex 41), ByShape.mark7, ByShape.mark41, ByShape.template136, [
       (EN.Certificate.SharedKeys.v16933,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove88),
       (EN.Certificate.SharedKeys.v24886,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove694)]⟩,
     ⟨(blockIndex 7), (blockIndex 42), ByShape.mark7, ByShape.mark42, ByShape.template135, [
       (EN.Certificate.SharedKeys.v05501,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 7), (blockIndex 43), ByShape.mark7, ByShape.mark43, ByShape.template136, [
       (EN.Certificate.SharedKeys.v16935,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove88),
       (EN.Certificate.SharedKeys.v24889,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove694)]⟩,
     ⟨(blockIndex 7), (blockIndex 44), ByShape.mark7, ByShape.mark44, ByShape.template135, [
       (EN.Certificate.SharedKeys.v05508,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 7), (blockIndex 45), ByShape.mark7, ByShape.mark45, ByShape.template136, [
       (EN.Certificate.SharedKeys.v16934,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove88),
       (EN.Certificate.SharedKeys.v24888,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove694)]⟩,
     ⟨(blockIndex 7), (blockIndex 46), ByShape.mark7, ByShape.mark46, ByShape.template135, [
       (EN.Certificate.SharedKeys.v05522,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 7), (blockIndex 47), ByShape.mark7, ByShape.mark47, ByShape.template136, [
       (EN.Certificate.SharedKeys.v16937,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove88),
       (EN.Certificate.SharedKeys.v24890,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove694)]⟩,
     ⟨(blockIndex 7), (blockIndex 48), ByShape.mark7, ByShape.mark48, ByShape.template135, [
       (EN.Certificate.SharedKeys.v05529,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 7), (blockIndex 49), ByShape.mark7, ByShape.mark49, ByShape.template136, [
       (EN.Certificate.SharedKeys.v16940,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove88),
       (EN.Certificate.SharedKeys.v24893,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove694)]⟩,
     ⟨(blockIndex 7), (blockIndex 50), ByShape.mark7, ByShape.mark50, ByShape.template135, [
       (EN.Certificate.SharedKeys.v05536,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 7), (blockIndex 51), ByShape.mark7, ByShape.mark51, ByShape.template136, [
       (EN.Certificate.SharedKeys.v16938,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove88),
       (EN.Certificate.SharedKeys.v24892,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove694)]⟩,
     ⟨(blockIndex 7), (blockIndex 52), ByShape.mark7, ByShape.mark52, ByShape.template136, [
       (EN.Certificate.SharedKeys.v16939,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove88),
       (EN.Certificate.SharedKeys.v24891,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove694)]⟩,
     ⟨(blockIndex 7), (blockIndex 53), ByShape.mark7, ByShape.mark53, ByShape.template137, [
       (EN.Certificate.SharedKeys.v17166,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove89),
       (EN.Certificate.SharedKeys.v24986,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove695)]⟩,
     ⟨(blockIndex 7), (blockIndex 54), ByShape.mark7, ByShape.mark54, ByShape.template137, [
       (EN.Certificate.SharedKeys.v17168,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove89),
       (EN.Certificate.SharedKeys.v24990,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove695)]⟩,
     ⟨(blockIndex 7), (blockIndex 55), ByShape.mark7, ByShape.mark55, ByShape.template137, [
       (EN.Certificate.SharedKeys.v17167,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove89),
       (EN.Certificate.SharedKeys.v24989,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove695)]⟩,
     ⟨(blockIndex 7), (blockIndex 56), ByShape.mark7, ByShape.mark56, ByShape.template137, [
       (EN.Certificate.SharedKeys.v17168,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove90),
       (EN.Certificate.SharedKeys.v24987,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove695)]⟩,
     ⟨(blockIndex 7), (blockIndex 57), ByShape.mark7, ByShape.mark57, ByShape.template137, [
       (EN.Certificate.SharedKeys.v17170,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove89),
       (EN.Certificate.SharedKeys.v24991,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove695)]⟩,
     ⟨(blockIndex 7), (blockIndex 58), ByShape.mark7, ByShape.mark58, ByShape.template137, [
       (EN.Certificate.SharedKeys.v17172,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove89),
       (EN.Certificate.SharedKeys.v24994,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove695)]⟩,
     ⟨(blockIndex 7), (blockIndex 59), ByShape.mark7, ByShape.mark59, ByShape.template137, [
       (EN.Certificate.SharedKeys.v17171,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove89),
       (EN.Certificate.SharedKeys.v24993,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove695)]⟩,
     ⟨(blockIndex 7), (blockIndex 60), ByShape.mark7, ByShape.mark60, ByShape.template137, [
       (EN.Certificate.SharedKeys.v17171,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove90),
       (EN.Certificate.SharedKeys.v24992,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove695)]⟩,
     ⟨(blockIndex 7), (blockIndex 61), ByShape.mark7, ByShape.mark61, ByShape.template138, [
       (EN.Certificate.SharedKeys.v18633,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove97),
       (EN.Certificate.SharedKeys.v27302,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove699)]⟩,
     ⟨(blockIndex 7), (blockIndex 62), ByShape.mark7, ByShape.mark62, ByShape.template138, [
       (EN.Certificate.SharedKeys.v18634,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove97),
       (EN.Certificate.SharedKeys.v27303,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove700)]⟩,
     ⟨(blockIndex 7), (blockIndex 63), ByShape.mark7, ByShape.mark63, ByShape.template138, [
       (EN.Certificate.SharedKeys.v18635,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove97),
       (EN.Certificate.SharedKeys.v27304,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove699)]⟩,
     ⟨(blockIndex 7), (blockIndex 64), ByShape.mark7, ByShape.mark64, ByShape.template138, [
       (EN.Certificate.SharedKeys.v18637,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove97),
       (EN.Certificate.SharedKeys.v27305,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove699)]⟩,
     ⟨(blockIndex 7), (blockIndex 65), ByShape.mark7, ByShape.mark65, ByShape.template138, [
       (EN.Certificate.SharedKeys.v18639,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove97),
       (EN.Certificate.SharedKeys.v27306,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove699)]⟩,
     ⟨(blockIndex 7), (blockIndex 66), ByShape.mark7, ByShape.mark66, ByShape.template138, [
       (EN.Certificate.SharedKeys.v18638,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove97),
       (EN.Certificate.SharedKeys.v27305,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove700)]⟩,
     ⟨(blockIndex 7), (blockIndex 67), ByShape.mark7, ByShape.mark67, ByShape.template138, [
       (EN.Certificate.SharedKeys.v18641,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove97),
       (EN.Certificate.SharedKeys.v27308,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove699)]⟩,
     ⟨(blockIndex 7), (blockIndex 68), ByShape.mark7, ByShape.mark68, ByShape.template138, [
       (EN.Certificate.SharedKeys.v18640,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove97),
       (EN.Certificate.SharedKeys.v27307,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove699)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives1248
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives12480


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 66), (blockIndex 257), ByShape.mark66, ByShape.mark257, ByShape.template119, [
      (EN.Certificate.SharedKeys.v38416,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove405),
      (EN.Certificate.SharedKeys.v41335,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1016)]⟩,
     ⟨(blockIndex 66), (blockIndex 258), ByShape.mark66, ByShape.mark258, ByShape.template119, [
       (EN.Certificate.SharedKeys.v38407,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove406),
       (EN.Certificate.SharedKeys.v41271,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1016)]⟩,
     ⟨(blockIndex 66), (blockIndex 259), ByShape.mark66, ByShape.mark259, ByShape.template119, [
       (EN.Certificate.SharedKeys.v38423,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove405),
       (EN.Certificate.SharedKeys.v41338,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1016)]⟩,
     ⟨(blockIndex 66), (blockIndex 260), ByShape.mark66, ByShape.mark260, ByShape.template119, [
       (EN.Certificate.SharedKeys.v38426,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove406),
       (EN.Certificate.SharedKeys.v41294,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1016)]⟩,
     ⟨(blockIndex 66), (blockIndex 261), ByShape.mark66, ByShape.mark261, ByShape.template119, [
       (EN.Certificate.SharedKeys.v38427,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove406),
       (EN.Certificate.SharedKeys.v41313,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1016)]⟩,
     ⟨(blockIndex 66), (blockIndex 262), ByShape.mark66, ByShape.mark262, ByShape.template120, [
       (EN.Certificate.SharedKeys.v37232,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove426),
       (EN.Certificate.SharedKeys.v41238,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1046)]⟩,
     ⟨(blockIndex 66), (blockIndex 263), ByShape.mark66, ByShape.mark263, ByShape.template120, [
       (EN.Certificate.SharedKeys.v37243,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove428),
       (EN.Certificate.SharedKeys.v41252,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1046)]⟩,
     ⟨(blockIndex 66), (blockIndex 264), ByShape.mark66, ByShape.mark264, ByShape.template120, [
       (EN.Certificate.SharedKeys.v37244,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove428),
       (EN.Certificate.SharedKeys.v41253,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1046)]⟩,
     ⟨(blockIndex 66), (blockIndex 265), ByShape.mark66, ByShape.mark265, ByShape.template120, [
       (EN.Certificate.SharedKeys.v37227,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove428),
       (EN.Certificate.SharedKeys.v41231,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1046)]⟩,
     ⟨(blockIndex 66), (blockIndex 266), ByShape.mark66, ByShape.mark266, ByShape.template120, [
       (EN.Certificate.SharedKeys.v37232,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove428),
       (EN.Certificate.SharedKeys.v41244,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1046)]⟩,
     ⟨(blockIndex 66), (blockIndex 267), ByShape.mark66, ByShape.mark267, ByShape.template120, [
       (EN.Certificate.SharedKeys.v37235,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove427),
       (EN.Certificate.SharedKeys.v41250,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1046)]⟩,
     ⟨(blockIndex 66), (blockIndex 268), ByShape.mark66, ByShape.mark268, ByShape.template120, [
       (EN.Certificate.SharedKeys.v37235,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove425),
       (EN.Certificate.SharedKeys.v41193,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1046)]⟩,
     ⟨(blockIndex 66), (blockIndex 269), ByShape.mark66, ByShape.mark269, ByShape.template120, [
       (EN.Certificate.SharedKeys.v37242,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove428),
       (EN.Certificate.SharedKeys.v41204,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1046)]⟩,
     ⟨(blockIndex 66), (blockIndex 270), ByShape.mark66, ByShape.mark270, ByShape.template120, [
       (EN.Certificate.SharedKeys.v37243,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove426),
       (EN.Certificate.SharedKeys.v41214,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1046)]⟩,
     ⟨(blockIndex 66), (blockIndex 271), ByShape.mark66, ByShape.mark271, ByShape.template121, [
       (EN.Certificate.SharedKeys.v38920,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove431),
       (EN.Certificate.SharedKeys.v41386,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1049)]⟩,
     ⟨(blockIndex 66), (blockIndex 272), ByShape.mark66, ByShape.mark272, ByShape.template121, [
       (EN.Certificate.SharedKeys.v38943,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove431),
       (EN.Certificate.SharedKeys.v41394,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1049)]⟩,
     ⟨(blockIndex 66), (blockIndex 273), ByShape.mark66, ByShape.mark273, ByShape.template121, [
       (EN.Certificate.SharedKeys.v38944,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove431),
       (EN.Certificate.SharedKeys.v41395,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1049)]⟩,
     ⟨(blockIndex 66), (blockIndex 274), ByShape.mark66, ByShape.mark274, ByShape.template121, [
       (EN.Certificate.SharedKeys.v38940,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove431),
       (EN.Certificate.SharedKeys.v41362,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1049)]⟩,
     ⟨(blockIndex 66), (blockIndex 275), ByShape.mark66, ByShape.mark275, ByShape.template121, [
       (EN.Certificate.SharedKeys.v38914,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove431),
       (EN.Certificate.SharedKeys.v41387,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1050)]⟩,
     ⟨(blockIndex 66), (blockIndex 276), ByShape.mark66, ByShape.mark276, ByShape.template121, [
       (EN.Certificate.SharedKeys.v38930,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove431),
       (EN.Certificate.SharedKeys.v41393,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1049)]⟩,
     ⟨(blockIndex 66), (blockIndex 277), ByShape.mark66, ByShape.mark277, ByShape.template121, [
       (EN.Certificate.SharedKeys.v38932,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove430),
       (EN.Certificate.SharedKeys.v41396,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1049)]⟩,
     ⟨(blockIndex 66), (blockIndex 278), ByShape.mark66, ByShape.mark278, ByShape.template121, [
       (EN.Certificate.SharedKeys.v38923,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove430),
       (EN.Certificate.SharedKeys.v41363,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1050)]⟩,
     ⟨(blockIndex 66), (blockIndex 279), ByShape.mark66, ByShape.mark279, ByShape.template121, [
       (EN.Certificate.SharedKeys.v38941,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove431),
       (EN.Certificate.SharedKeys.v41371,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1049)]⟩,
     ⟨(blockIndex 66), (blockIndex 280), ByShape.mark66, ByShape.mark280, ByShape.template121, [
       (EN.Certificate.SharedKeys.v38942,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove431),
       (EN.Certificate.SharedKeys.v41379,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1050)]⟩,
     ⟨(blockIndex 66), (blockIndex 281), ByShape.mark66, ByShape.mark281, ByShape.template122, [
       (EN.Certificate.SharedKeys.v37341,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove438),
       (EN.Certificate.SharedKeys.v41329,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1059)]⟩,
     ⟨(blockIndex 66), (blockIndex 282), ByShape.mark66, ByShape.mark282, ByShape.template122, [
       (EN.Certificate.SharedKeys.v37364,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove438),
       (EN.Certificate.SharedKeys.v41343,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1059)]⟩,
     ⟨(blockIndex 66), (blockIndex 283), ByShape.mark66, ByShape.mark283, ByShape.template122, [
       (EN.Certificate.SharedKeys.v37365,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove438),
       (EN.Certificate.SharedKeys.v41344,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1059)]⟩,
     ⟨(blockIndex 66), (blockIndex 284), ByShape.mark66, ByShape.mark284, ByShape.template122, [
       (EN.Certificate.SharedKeys.v37320,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove438),
       (EN.Certificate.SharedKeys.v41322,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1059)]⟩,
     ⟨(blockIndex 66), (blockIndex 285), ByShape.mark66, ByShape.mark285, ByShape.template122, [
       (EN.Certificate.SharedKeys.v37350,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove438),
       (EN.Certificate.SharedKeys.v41335,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1059)]⟩,
     ⟨(blockIndex 66), (blockIndex 286), ByShape.mark66, ByShape.mark286, ByShape.template122, [
       (EN.Certificate.SharedKeys.v37331,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove438),
       (EN.Certificate.SharedKeys.v41272,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1059)]⟩,
     ⟨(blockIndex 66), (blockIndex 287), ByShape.mark66, ByShape.mark287, ByShape.template122, [
       (EN.Certificate.SharedKeys.v37360,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove438),
       (EN.Certificate.SharedKeys.v41341,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1059)]⟩,
     ⟨(blockIndex 66), (blockIndex 288), ByShape.mark66, ByShape.mark288, ByShape.template122, [
       (EN.Certificate.SharedKeys.v37359,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove438),
       (EN.Certificate.SharedKeys.v41284,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1059)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives12480
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives12512


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 66), (blockIndex 289), ByShape.mark66, ByShape.mark289, ByShape.template122, [
      (EN.Certificate.SharedKeys.v37362,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove438),
      (EN.Certificate.SharedKeys.v41295,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1059)]⟩,
     ⟨(blockIndex 66), (blockIndex 290), ByShape.mark66, ByShape.mark290, ByShape.template122, [
       (EN.Certificate.SharedKeys.v37363,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove438),
       (EN.Certificate.SharedKeys.v41305,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1059)]⟩,
     ⟨(blockIndex 66), (blockIndex 291), ByShape.mark66, ByShape.mark291, ByShape.template123, [
       (EN.Certificate.SharedKeys.v39059,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove441),
       (EN.Certificate.SharedKeys.v41443,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1061)]⟩,
     ⟨(blockIndex 66), (blockIndex 292), ByShape.mark66, ByShape.mark292, ByShape.template123, [
       (EN.Certificate.SharedKeys.v39085,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove441),
       (EN.Certificate.SharedKeys.v41451,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1061)]⟩,
     ⟨(blockIndex 66), (blockIndex 293), ByShape.mark66, ByShape.mark293, ByShape.template123, [
       (EN.Certificate.SharedKeys.v39086,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove441),
       (EN.Certificate.SharedKeys.v41452,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1061)]⟩,
     ⟨(blockIndex 66), (blockIndex 294), ByShape.mark66, ByShape.mark294, ByShape.template123, [
       (EN.Certificate.SharedKeys.v39082,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove441),
       (EN.Certificate.SharedKeys.v41419,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1061)]⟩,
     ⟨(blockIndex 66), (blockIndex 295), ByShape.mark66, ByShape.mark295, ByShape.template123, [
       (EN.Certificate.SharedKeys.v39036,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove441),
       (EN.Certificate.SharedKeys.v41444,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1062)]⟩,
     ⟨(blockIndex 66), (blockIndex 296), ByShape.mark66, ByShape.mark296, ByShape.template123, [
       (EN.Certificate.SharedKeys.v39069,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove441),
       (EN.Certificate.SharedKeys.v41450,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1061)]⟩,
     ⟨(blockIndex 66), (blockIndex 297), ByShape.mark66, ByShape.mark297, ByShape.template123, [
       (EN.Certificate.SharedKeys.v39048,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove441),
       (EN.Certificate.SharedKeys.v41409,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1061)]⟩,
     ⟨(blockIndex 66), (blockIndex 298), ByShape.mark66, ByShape.mark298, ByShape.template123, [
       (EN.Certificate.SharedKeys.v39080,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove441),
       (EN.Certificate.SharedKeys.v41453,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1061)]⟩,
     ⟨(blockIndex 66), (blockIndex 299), ByShape.mark66, ByShape.mark299, ByShape.template123, [
       (EN.Certificate.SharedKeys.v39079,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove441),
       (EN.Certificate.SharedKeys.v41420,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1062)]⟩,
     ⟨(blockIndex 66), (blockIndex 300), ByShape.mark66, ByShape.mark300, ByShape.template123, [
       (EN.Certificate.SharedKeys.v39083,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove441),
       (EN.Certificate.SharedKeys.v41428,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1061)]⟩,
     ⟨(blockIndex 66), (blockIndex 301), ByShape.mark66, ByShape.mark301, ByShape.template123, [
       (EN.Certificate.SharedKeys.v39084,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove441),
       (EN.Certificate.SharedKeys.v41436,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1062)]⟩,
     ⟨(blockIndex 67), (blockIndex 67), ByShape.mark67, ByShape.mark67, ByShape.template92, [
       (EN.Certificate.SharedKeys.v20194,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove121),
       (EN.Certificate.SharedKeys.v31695,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove716)]⟩,
     ⟨(blockIndex 67), (blockIndex 68), ByShape.mark67, ByShape.mark68, ByShape.template92, [
       (EN.Certificate.SharedKeys.v20195,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove122),
       (EN.Certificate.SharedKeys.v31693,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove717)]⟩,
     ⟨(blockIndex 67), (blockIndex 69), ByShape.mark67, ByShape.mark69, ByShape.template93, [
       (EN.Certificate.SharedKeys.v21140,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove123),
       (EN.Certificate.SharedKeys.v31779,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove718)]⟩,
     ⟨(blockIndex 67), (blockIndex 70), ByShape.mark67, ByShape.mark70, ByShape.template93, [
       (EN.Certificate.SharedKeys.v21163,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove123),
       (EN.Certificate.SharedKeys.v31800,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove718)]⟩,
     ⟨(blockIndex 67), (blockIndex 71), ByShape.mark67, ByShape.mark71, ByShape.template93, [
       (EN.Certificate.SharedKeys.v21164,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove124),
       (EN.Certificate.SharedKeys.v31809,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove718)]⟩,
     ⟨(blockIndex 67), (blockIndex 72), ByShape.mark67, ByShape.mark72, ByShape.template93, [
       (EN.Certificate.SharedKeys.v21159,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove123),
       (EN.Certificate.SharedKeys.v31790,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove718)]⟩,
     ⟨(blockIndex 67), (blockIndex 73), ByShape.mark67, ByShape.mark73, ByShape.template93, [
       (EN.Certificate.SharedKeys.v21137,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove124),
       (EN.Certificate.SharedKeys.v31817,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove718)]⟩,
     ⟨(blockIndex 67), (blockIndex 74), ByShape.mark67, ByShape.mark74, ByShape.template93, [
       (EN.Certificate.SharedKeys.v21150,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove124),
       (EN.Certificate.SharedKeys.v31835,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove718)]⟩,
     ⟨(blockIndex 67), (blockIndex 75), ByShape.mark67, ByShape.mark75, ByShape.template93, [
       (EN.Certificate.SharedKeys.v21145,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove124),
       (EN.Certificate.SharedKeys.v31824,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove718)]⟩,
     ⟨(blockIndex 67), (blockIndex 76), ByShape.mark67, ByShape.mark76, ByShape.template93, [
       (EN.Certificate.SharedKeys.v21161,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove124),
       (EN.Certificate.SharedKeys.v31844,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove718)]⟩,
     ⟨(blockIndex 67), (blockIndex 77), ByShape.mark67, ByShape.mark77, ByShape.template93, [
       (EN.Certificate.SharedKeys.v21156,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove124),
       (EN.Certificate.SharedKeys.v31839,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove718)]⟩,
     ⟨(blockIndex 67), (blockIndex 78), ByShape.mark67, ByShape.mark78, ByShape.template94, [
       (EN.Certificate.SharedKeys.v09655,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove11)]⟩,
     ⟨(blockIndex 67), (blockIndex 79), ByShape.mark67, ByShape.mark79, ByShape.template95, [
       (EN.Certificate.SharedKeys.v24216,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove151),
       (EN.Certificate.SharedKeys.v32602,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove737)]⟩,
     ⟨(blockIndex 67), (blockIndex 80), ByShape.mark67, ByShape.mark80, ByShape.template94, [
       (EN.Certificate.SharedKeys.v09722,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove11)]⟩,
     ⟨(blockIndex 67), (blockIndex 81), ByShape.mark67, ByShape.mark81, ByShape.template95, [
       (EN.Certificate.SharedKeys.v24213,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove150),
       (EN.Certificate.SharedKeys.v32588,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove737)]⟩,
     ⟨(blockIndex 67), (blockIndex 82), ByShape.mark67, ByShape.mark82, ByShape.template94, [
       (EN.Certificate.SharedKeys.v09728,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove12)]⟩,
     ⟨(blockIndex 67), (blockIndex 83), ByShape.mark67, ByShape.mark83, ByShape.template95, [
       (EN.Certificate.SharedKeys.v24220,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove151),
       (EN.Certificate.SharedKeys.v32605,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove737)]⟩,
     ⟨(blockIndex 67), (blockIndex 84), ByShape.mark67, ByShape.mark84, ByShape.template94, [
       (EN.Certificate.SharedKeys.v09641,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove12)]⟩,
     ⟨(blockIndex 67), (blockIndex 85), ByShape.mark67, ByShape.mark85, ByShape.template95, [
       (EN.Certificate.SharedKeys.v24215,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove151),
       (EN.Certificate.SharedKeys.v32604,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove737)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives12512
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives12544


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 67), (blockIndex 86), ByShape.mark67, ByShape.mark86, ByShape.template94, [
      (EN.Certificate.SharedKeys.v09681,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove12)]⟩,
     ⟨(blockIndex 67), (blockIndex 87), ByShape.mark67, ByShape.mark87, ByShape.template95, [
       (EN.Certificate.SharedKeys.v24217,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove151),
       (EN.Certificate.SharedKeys.v32603,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove737)]⟩,
     ⟨(blockIndex 67), (blockIndex 88), ByShape.mark67, ByShape.mark88, ByShape.template94, [
       (EN.Certificate.SharedKeys.v09709,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove12)]⟩,
     ⟨(blockIndex 67), (blockIndex 89), ByShape.mark67, ByShape.mark89, ByShape.template95, [
       (EN.Certificate.SharedKeys.v24212,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove151),
       (EN.Certificate.SharedKeys.v32597,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove737)]⟩,
     ⟨(blockIndex 67), (blockIndex 90), ByShape.mark67, ByShape.mark90, ByShape.template95, [
       (EN.Certificate.SharedKeys.v24214,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove151),
       (EN.Certificate.SharedKeys.v32598,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove737)]⟩,
     ⟨(blockIndex 67), (blockIndex 91), ByShape.mark67, ByShape.mark91, ByShape.template96, [
       (EN.Certificate.SharedKeys.v28285,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove154),
       (EN.Certificate.SharedKeys.v37229,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove742)]⟩,
     ⟨(blockIndex 67), (blockIndex 92), ByShape.mark67, ByShape.mark92, ByShape.template96, [
       (EN.Certificate.SharedKeys.v28293,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove153),
       (EN.Certificate.SharedKeys.v37238,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove740)]⟩,
     ⟨(blockIndex 67), (blockIndex 93), ByShape.mark67, ByShape.mark93, ByShape.template96, [
       (EN.Certificate.SharedKeys.v28305,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove153),
       (EN.Certificate.SharedKeys.v37243,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove739)]⟩,
     ⟨(blockIndex 67), (blockIndex 94), ByShape.mark67, ByShape.mark94, ByShape.template96, [
       (EN.Certificate.SharedKeys.v28300,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove153),
       (EN.Certificate.SharedKeys.v37237,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove739)]⟩,
     ⟨(blockIndex 67), (blockIndex 95), ByShape.mark67, ByShape.mark95, ByShape.template96, [
       (EN.Certificate.SharedKeys.v28293,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove154),
       (EN.Certificate.SharedKeys.v37238,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove741)]⟩,
     ⟨(blockIndex 67), (blockIndex 96), ByShape.mark67, ByShape.mark96, ByShape.template96, [
       (EN.Certificate.SharedKeys.v28305,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove154),
       (EN.Certificate.SharedKeys.v37243,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove742)]⟩,
     ⟨(blockIndex 67), (blockIndex 97), ByShape.mark67, ByShape.mark97, ByShape.template96, [
       (EN.Certificate.SharedKeys.v28308,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove154),
       (EN.Certificate.SharedKeys.v37248,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove742)]⟩,
     ⟨(blockIndex 67), (blockIndex 98), ByShape.mark67, ByShape.mark98, ByShape.template96, [
       (EN.Certificate.SharedKeys.v28309,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove153),
       (EN.Certificate.SharedKeys.v37246,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove742)]⟩,
     ⟨(blockIndex 67), (blockIndex 99), ByShape.mark67, ByShape.mark99, ByShape.template97, [
       (EN.Certificate.SharedKeys.v24992,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove161),
       (EN.Certificate.SharedKeys.v35057,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove757)]⟩,
     ⟨(blockIndex 67), (blockIndex 100), ByShape.mark67, ByShape.mark100, ByShape.template97, [
       (EN.Certificate.SharedKeys.v25009,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove161),
       (EN.Certificate.SharedKeys.v35075,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove757)]⟩,
     ⟨(blockIndex 67), (blockIndex 101), ByShape.mark67, ByShape.mark101, ByShape.template97, [
       (EN.Certificate.SharedKeys.v25012,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove162),
       (EN.Certificate.SharedKeys.v35082,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove757)]⟩,
     ⟨(blockIndex 67), (blockIndex 102), ByShape.mark67, ByShape.mark102, ByShape.template97, [
       (EN.Certificate.SharedKeys.v24991,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove162),
       (EN.Certificate.SharedKeys.v35069,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove757)]⟩,
     ⟨(blockIndex 67), (blockIndex 103), ByShape.mark67, ByShape.mark103, ByShape.template97, [
       (EN.Certificate.SharedKeys.v24999,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove162),
       (EN.Certificate.SharedKeys.v35063,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove757)]⟩,
     ⟨(blockIndex 67), (blockIndex 104), ByShape.mark67, ByShape.mark104, ByShape.template97, [
       (EN.Certificate.SharedKeys.v25005,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove162),
       (EN.Certificate.SharedKeys.v35070,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove758)]⟩,
     ⟨(blockIndex 67), (blockIndex 105), ByShape.mark67, ByShape.mark105, ByShape.template97, [
       (EN.Certificate.SharedKeys.v25008,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove162),
       (EN.Certificate.SharedKeys.v35078,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove757)]⟩,
     ⟨(blockIndex 67), (blockIndex 106), ByShape.mark67, ByShape.mark106, ByShape.template97, [
       (EN.Certificate.SharedKeys.v25010,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove162),
       (EN.Certificate.SharedKeys.v35079,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove757)]⟩,
     ⟨(blockIndex 67), (blockIndex 107), ByShape.mark67, ByShape.mark107, ByShape.template98, [
       (EN.Certificate.SharedKeys.v28596,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v37326,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove761)]⟩,
     ⟨(blockIndex 67), (blockIndex 108), ByShape.mark67, ByShape.mark108, ByShape.template98, [
       (EN.Certificate.SharedKeys.v28636,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v37377,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove761)]⟩,
     ⟨(blockIndex 67), (blockIndex 109), ByShape.mark67, ByShape.mark109, ByShape.template98, [
       (EN.Certificate.SharedKeys.v28645,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v37382,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove761)]⟩,
     ⟨(blockIndex 67), (blockIndex 110), ByShape.mark67, ByShape.mark110, ByShape.template98, [
       (EN.Certificate.SharedKeys.v28641,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v37371,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove761)]⟩,
     ⟨(blockIndex 67), (blockIndex 111), ByShape.mark67, ByShape.mark111, ByShape.template98, [
       (EN.Certificate.SharedKeys.v28606,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v37347,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove761)]⟩,
     ⟨(blockIndex 67), (blockIndex 112), ByShape.mark67, ByShape.mark112, ByShape.template98, [
       (EN.Certificate.SharedKeys.v28630,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v37364,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove761)]⟩,
     ⟨(blockIndex 67), (blockIndex 113), ByShape.mark67, ByShape.mark113, ByShape.template98, [
       (EN.Certificate.SharedKeys.v28615,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v37337,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove761)]⟩,
     ⟨(blockIndex 67), (blockIndex 114), ByShape.mark67, ByShape.mark114, ByShape.template98, [
       (EN.Certificate.SharedKeys.v28648,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v37391,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove761)]⟩,
     ⟨(blockIndex 67), (blockIndex 115), ByShape.mark67, ByShape.mark115, ByShape.template98, [
       (EN.Certificate.SharedKeys.v28650,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v37386,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove761)]⟩,
     ⟨(blockIndex 67), (blockIndex 116), ByShape.mark67, ByShape.mark116, ByShape.template99, [
       (EN.Certificate.SharedKeys.v28290,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove196),
       (EN.Certificate.SharedKeys.v38294,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove780)]⟩,
     ⟨(blockIndex 67), (blockIndex 117), ByShape.mark67, ByShape.mark117, ByShape.template99, [
       (EN.Certificate.SharedKeys.v28293,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove197),
       (EN.Certificate.SharedKeys.v38328,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove780)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives12544
end
end
end

/- ENReplay.Batches.ProofsBlock344.B0015 -/
section
section
section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives12576


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 67), (blockIndex 118), ByShape.mark67, ByShape.mark118, ByShape.template99, [
      (EN.Certificate.SharedKeys.v28295,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove197),
      (EN.Certificate.SharedKeys.v38334,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove780)]⟩,
     ⟨(blockIndex 67), (blockIndex 119), ByShape.mark67, ByShape.mark119, ByShape.template99, [
       (EN.Certificate.SharedKeys.v28282,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove197),
       (EN.Certificate.SharedKeys.v38304,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove780)]⟩,
     ⟨(blockIndex 67), (blockIndex 120), ByShape.mark67, ByShape.mark120, ByShape.template99, [
       (EN.Certificate.SharedKeys.v28291,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove197),
       (EN.Certificate.SharedKeys.v38321,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove780)]⟩,
     ⟨(blockIndex 67), (blockIndex 121), ByShape.mark67, ByShape.mark121, ByShape.template99, [
       (EN.Certificate.SharedKeys.v28287,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove197),
       (EN.Certificate.SharedKeys.v38343,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove780)]⟩,
     ⟨(blockIndex 67), (blockIndex 122), ByShape.mark67, ByShape.mark122, ByShape.template99, [
       (EN.Certificate.SharedKeys.v28288,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove197),
       (EN.Certificate.SharedKeys.v38339,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove780)]⟩,
     ⟨(blockIndex 67), (blockIndex 123), ByShape.mark67, ByShape.mark123, ByShape.template99, [
       (EN.Certificate.SharedKeys.v28294,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove197),
       (EN.Certificate.SharedKeys.v38345,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove780)]⟩,
     ⟨(blockIndex 67), (blockIndex 124), ByShape.mark67, ByShape.mark124, ByShape.template100, [
       (EN.Certificate.SharedKeys.v31355,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove199),
       (EN.Certificate.SharedKeys.v38917,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove782)]⟩,
     ⟨(blockIndex 67), (blockIndex 125), ByShape.mark67, ByShape.mark125, ByShape.template100, [
       (EN.Certificate.SharedKeys.v31368,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove199),
       (EN.Certificate.SharedKeys.v38935,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove782)]⟩,
     ⟨(blockIndex 67), (blockIndex 126), ByShape.mark67, ByShape.mark126, ByShape.template100, [
       (EN.Certificate.SharedKeys.v31370,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove201),
       (EN.Certificate.SharedKeys.v38942,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove782)]⟩,
     ⟨(blockIndex 67), (blockIndex 127), ByShape.mark67, ByShape.mark127, ByShape.template100, [
       (EN.Certificate.SharedKeys.v31369,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove200),
       (EN.Certificate.SharedKeys.v38926,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove782)]⟩,
     ⟨(blockIndex 67), (blockIndex 128), ByShape.mark67, ByShape.mark128, ByShape.template100, [
       (EN.Certificate.SharedKeys.v31353,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove201),
       (EN.Certificate.SharedKeys.v38927,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove783)]⟩,
     ⟨(blockIndex 67), (blockIndex 129), ByShape.mark67, ByShape.mark129, ByShape.template100, [
       (EN.Certificate.SharedKeys.v31360,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove201),
       (EN.Certificate.SharedKeys.v38943,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove783)]⟩,
     ⟨(blockIndex 67), (blockIndex 130), ByShape.mark67, ByShape.mark130, ByShape.template100, [
       (EN.Certificate.SharedKeys.v31365,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove201),
       (EN.Certificate.SharedKeys.v38952,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove782)]⟩,
     ⟨(blockIndex 67), (blockIndex 131), ByShape.mark67, ByShape.mark131, ByShape.template100, [
       (EN.Certificate.SharedKeys.v31366,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove201),
       (EN.Certificate.SharedKeys.v38947,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove782)]⟩,
     ⟨(blockIndex 67), (blockIndex 132), ByShape.mark67, ByShape.mark132, ByShape.template100, [
       (EN.Certificate.SharedKeys.v31371,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove201),
       (EN.Certificate.SharedKeys.v38950,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove783)]⟩,
     ⟨(blockIndex 67), (blockIndex 133), ByShape.mark67, ByShape.mark133, ByShape.template101, [
       (EN.Certificate.SharedKeys.v28603,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove209),
       (EN.Certificate.SharedKeys.v38402,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove794)]⟩,
     ⟨(blockIndex 67), (blockIndex 134), ByShape.mark67, ByShape.mark134, ByShape.template101, [
       (EN.Certificate.SharedKeys.v28636,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove209),
       (EN.Certificate.SharedKeys.v38431,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove794)]⟩,
     ⟨(blockIndex 67), (blockIndex 135), ByShape.mark67, ByShape.mark135, ByShape.template101, [
       (EN.Certificate.SharedKeys.v28637,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove209),
       (EN.Certificate.SharedKeys.v38435,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove794)]⟩,
     ⟨(blockIndex 67), (blockIndex 136), ByShape.mark67, ByShape.mark136, ByShape.template101, [
       (EN.Certificate.SharedKeys.v28593,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove209),
       (EN.Certificate.SharedKeys.v38411,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove794)]⟩,
     ⟨(blockIndex 67), (blockIndex 137), ByShape.mark67, ByShape.mark137, ByShape.template101, [
       (EN.Certificate.SharedKeys.v28620,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove209),
       (EN.Certificate.SharedKeys.v38426,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove794)]⟩,
     ⟨(blockIndex 67), (blockIndex 138), ByShape.mark67, ByShape.mark138, ByShape.template101, [
       (EN.Certificate.SharedKeys.v28612,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove209),
       (EN.Certificate.SharedKeys.v38413,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove795)]⟩,
     ⟨(blockIndex 67), (blockIndex 139), ByShape.mark67, ByShape.mark139, ByShape.template101, [
       (EN.Certificate.SharedKeys.v28633,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove209),
       (EN.Certificate.SharedKeys.v38440,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove794)]⟩,
     ⟨(blockIndex 67), (blockIndex 140), ByShape.mark67, ByShape.mark140, ByShape.template101, [
       (EN.Certificate.SharedKeys.v28634,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove209),
       (EN.Certificate.SharedKeys.v38438,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove794)]⟩,
     ⟨(blockIndex 67), (blockIndex 141), ByShape.mark67, ByShape.mark141, ByShape.template101, [
       (EN.Certificate.SharedKeys.v28638,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove209),
       (EN.Certificate.SharedKeys.v38442,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove794)]⟩,
     ⟨(blockIndex 67), (blockIndex 142), ByShape.mark67, ByShape.mark142, ByShape.template102, [
       (EN.Certificate.SharedKeys.v31482,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove211),
       (EN.Certificate.SharedKeys.v39043,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove798)]⟩,
     ⟨(blockIndex 67), (blockIndex 143), ByShape.mark67, ByShape.mark143, ByShape.template102, [
       (EN.Certificate.SharedKeys.v31509,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove211),
       (EN.Certificate.SharedKeys.v39100,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove798)]⟩,
     ⟨(blockIndex 67), (blockIndex 144), ByShape.mark67, ByShape.mark144, ByShape.template102, [
       (EN.Certificate.SharedKeys.v31510,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove212),
       (EN.Certificate.SharedKeys.v39106,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove798)]⟩,
     ⟨(blockIndex 67), (blockIndex 145), ByShape.mark67, ByShape.mark145, ByShape.template102, [
       (EN.Certificate.SharedKeys.v31504,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove211),
       (EN.Certificate.SharedKeys.v39093,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove798)]⟩,
     ⟨(blockIndex 67), (blockIndex 146), ByShape.mark67, ByShape.mark146, ByShape.template102, [
       (EN.Certificate.SharedKeys.v31479,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove212),
       (EN.Certificate.SharedKeys.v39066,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove798)]⟩,
     ⟨(blockIndex 67), (blockIndex 147), ByShape.mark67, ByShape.mark147, ByShape.template102, [
       (EN.Certificate.SharedKeys.v31494,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove212),
       (EN.Certificate.SharedKeys.v39085,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove798)]⟩,
     ⟨(blockIndex 67), (blockIndex 148), ByShape.mark67, ByShape.mark148, ByShape.template102, [
       (EN.Certificate.SharedKeys.v31488,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove212),
       (EN.Certificate.SharedKeys.v39055,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove798)]⟩,
     ⟨(blockIndex 67), (blockIndex 149), ByShape.mark67, ByShape.mark149, ByShape.template102, [
       (EN.Certificate.SharedKeys.v31507,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove212),
       (EN.Certificate.SharedKeys.v39120,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove798)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives12576
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives12608


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 67), (blockIndex 150), ByShape.mark67, ByShape.mark150, ByShape.template102, [
      (EN.Certificate.SharedKeys.v31501,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove212),
      (EN.Certificate.SharedKeys.v39111,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove798)]⟩,
     ⟨(blockIndex 67), (blockIndex 151), ByShape.mark67, ByShape.mark151, ByShape.template102, [
       (EN.Certificate.SharedKeys.v31511,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove212),
       (EN.Certificate.SharedKeys.v39115,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove798)]⟩,
     ⟨(blockIndex 67), (blockIndex 152), ByShape.mark67, ByShape.mark152, ByShape.template103, [
       (EN.Certificate.SharedKeys.v09653,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove11)]⟩,
     ⟨(blockIndex 67), (blockIndex 153), ByShape.mark67, ByShape.mark153, ByShape.template104, [
       (EN.Certificate.SharedKeys.v25770,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove264),
       (EN.Certificate.SharedKeys.v37046,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove860)]⟩,
     ⟨(blockIndex 67), (blockIndex 154), ByShape.mark67, ByShape.mark154, ByShape.template103, [
       (EN.Certificate.SharedKeys.v09721,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove11)]⟩,
     ⟨(blockIndex 67), (blockIndex 155), ByShape.mark67, ByShape.mark155, ByShape.template104, [
       (EN.Certificate.SharedKeys.v25772,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove264),
       (EN.Certificate.SharedKeys.v37052,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove860)]⟩,
     ⟨(blockIndex 67), (blockIndex 156), ByShape.mark67, ByShape.mark156, ByShape.template103, [
       (EN.Certificate.SharedKeys.v09727,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove12)]⟩,
     ⟨(blockIndex 67), (blockIndex 157), ByShape.mark67, ByShape.mark157, ByShape.template104, [
       (EN.Certificate.SharedKeys.v25750,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove264),
       (EN.Certificate.SharedKeys.v37042,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove860)]⟩,
     ⟨(blockIndex 67), (blockIndex 158), ByShape.mark67, ByShape.mark158, ByShape.template103, [
       (EN.Certificate.SharedKeys.v09640,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove12)]⟩,
     ⟨(blockIndex 67), (blockIndex 159), ByShape.mark67, ByShape.mark159, ByShape.template104, [
       (EN.Certificate.SharedKeys.v25763,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove264),
       (EN.Certificate.SharedKeys.v37044,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove861)]⟩,
     ⟨(blockIndex 67), (blockIndex 160), ByShape.mark67, ByShape.mark160, ByShape.template103, [
       (EN.Certificate.SharedKeys.v09680,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove12)]⟩,
     ⟨(blockIndex 67), (blockIndex 161), ByShape.mark67, ByShape.mark161, ByShape.template104, [
       (EN.Certificate.SharedKeys.v25742,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove264),
       (EN.Certificate.SharedKeys.v37048,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove863)]⟩,
     ⟨(blockIndex 67), (blockIndex 162), ByShape.mark67, ByShape.mark162, ByShape.template103, [
       (EN.Certificate.SharedKeys.v09708,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove12)]⟩,
     ⟨(blockIndex 67), (blockIndex 163), ByShape.mark67, ByShape.mark163, ByShape.template104, [
       (EN.Certificate.SharedKeys.v25768,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove264),
       (EN.Certificate.SharedKeys.v37051,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove861)]⟩,
     ⟨(blockIndex 67), (blockIndex 164), ByShape.mark67, ByShape.mark164, ByShape.template104, [
       (EN.Certificate.SharedKeys.v25757,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove264),
       (EN.Certificate.SharedKeys.v37053,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove861)]⟩,
     ⟨(blockIndex 67), (blockIndex 165), ByShape.mark67, ByShape.mark165, ByShape.template105, [
       (EN.Certificate.SharedKeys.v28327,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove266),
       (EN.Certificate.SharedKeys.v37256,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove866)]⟩,
     ⟨(blockIndex 67), (blockIndex 166), ByShape.mark67, ByShape.mark166, ByShape.template105, [
       (EN.Certificate.SharedKeys.v28342,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove266),
       (EN.Certificate.SharedKeys.v37283,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove866)]⟩,
     ⟨(blockIndex 67), (blockIndex 167), ByShape.mark67, ByShape.mark167, ByShape.template105, [
       (EN.Certificate.SharedKeys.v28318,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove266),
       (EN.Certificate.SharedKeys.v37275,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove866)]⟩,
     ⟨(blockIndex 67), (blockIndex 168), ByShape.mark67, ByShape.mark168, ByShape.template105, [
       (EN.Certificate.SharedKeys.v28335,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove266),
       (EN.Certificate.SharedKeys.v37266,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove866)]⟩,
     ⟨(blockIndex 67), (blockIndex 169), ByShape.mark67, ByShape.mark169, ByShape.template105, [
       (EN.Certificate.SharedKeys.v28348,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove266),
       (EN.Certificate.SharedKeys.v37290,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove866)]⟩,
     ⟨(blockIndex 67), (blockIndex 170), ByShape.mark67, ByShape.mark170, ByShape.template105, [
       (EN.Certificate.SharedKeys.v28358,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove266),
       (EN.Certificate.SharedKeys.v37303,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove866)]⟩,
     ⟨(blockIndex 67), (blockIndex 171), ByShape.mark67, ByShape.mark171, ByShape.template105, [
       (EN.Certificate.SharedKeys.v28357,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove266),
       (EN.Certificate.SharedKeys.v37301,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove866)]⟩,
     ⟨(blockIndex 67), (blockIndex 172), ByShape.mark67, ByShape.mark172, ByShape.template105, [
       (EN.Certificate.SharedKeys.v28359,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove266),
       (EN.Certificate.SharedKeys.v37305,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove866)]⟩,
     ⟨(blockIndex 67), (blockIndex 173), ByShape.mark67, ByShape.mark173, ByShape.template110, [
       (EN.Certificate.SharedKeys.v27577,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v38801,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove875)]⟩,
     ⟨(blockIndex 67), (blockIndex 174), ByShape.mark67, ByShape.mark174, ByShape.template110, [
       (EN.Certificate.SharedKeys.v27599,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v38817,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove875)]⟩,
     ⟨(blockIndex 67), (blockIndex 175), ByShape.mark67, ByShape.mark175, ByShape.template110, [
       (EN.Certificate.SharedKeys.v27597,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v38810,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove875)]⟩,
     ⟨(blockIndex 67), (blockIndex 176), ByShape.mark67, ByShape.mark176, ByShape.template110, [
       (EN.Certificate.SharedKeys.v27560,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v38798,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove876)]⟩,
     ⟨(blockIndex 67), (blockIndex 177), ByShape.mark67, ByShape.mark177, ByShape.template110, [
       (EN.Certificate.SharedKeys.v27569,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v38819,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove876)]⟩,
     ⟨(blockIndex 67), (blockIndex 178), ByShape.mark67, ByShape.mark178, ByShape.template110, [
       (EN.Certificate.SharedKeys.v27584,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v38818,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove876)]⟩,
     ⟨(blockIndex 67), (blockIndex 179), ByShape.mark67, ByShape.mark179, ByShape.template110, [
       (EN.Certificate.SharedKeys.v27595,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v38816,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove876)]⟩,
     ⟨(blockIndex 67), (blockIndex 180), ByShape.mark67, ByShape.mark180, ByShape.template110, [
       (EN.Certificate.SharedKeys.v27598,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v38821,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove876)]⟩,
     ⟨(blockIndex 67), (blockIndex 181), ByShape.mark67, ByShape.mark181, ByShape.template111, [
       (EN.Certificate.SharedKeys.v31661,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove279),
       (EN.Certificate.SharedKeys.v38960,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove878)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives12608
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives12640


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 67), (blockIndex 182), ByShape.mark67, ByShape.mark182, ByShape.template111, [
      (EN.Certificate.SharedKeys.v31665,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove279),
      (EN.Certificate.SharedKeys.v38990,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove878)]⟩,
     ⟨(blockIndex 67), (blockIndex 183), ByShape.mark67, ByShape.mark183, ByShape.template111, [
       (EN.Certificate.SharedKeys.v31664,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove279),
       (EN.Certificate.SharedKeys.v38981,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove878)]⟩,
     ⟨(blockIndex 67), (blockIndex 184), ByShape.mark67, ByShape.mark184, ByShape.template111, [
       (EN.Certificate.SharedKeys.v31664,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove280),
       (EN.Certificate.SharedKeys.v38971,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove878)]⟩,
     ⟨(blockIndex 67), (blockIndex 185), ByShape.mark67, ByShape.mark185, ByShape.template111, [
       (EN.Certificate.SharedKeys.v31651,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove279),
       (EN.Certificate.SharedKeys.v38998,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove878)]⟩,
     ⟨(blockIndex 67), (blockIndex 186), ByShape.mark67, ByShape.mark186, ByShape.template111, [
       (EN.Certificate.SharedKeys.v31662,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove279),
       (EN.Certificate.SharedKeys.v39014,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove878)]⟩,
     ⟨(blockIndex 67), (blockIndex 187), ByShape.mark67, ByShape.mark187, ByShape.template111, [
       (EN.Certificate.SharedKeys.v31662,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove280),
       (EN.Certificate.SharedKeys.v39012,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove878)]⟩,
     ⟨(blockIndex 67), (blockIndex 188), ByShape.mark67, ByShape.mark188, ByShape.template111, [
       (EN.Certificate.SharedKeys.v31659,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove279),
       (EN.Certificate.SharedKeys.v39011,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove878)]⟩,
     ⟨(blockIndex 67), (blockIndex 189), ByShape.mark67, ByShape.mark189, ByShape.template111, [
       (EN.Certificate.SharedKeys.v31666,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove279),
       (EN.Certificate.SharedKeys.v39016,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove878)]⟩,
     ⟨(blockIndex 67), (blockIndex 190), ByShape.mark67, ByShape.mark190, ByShape.template112, [
       (EN.Certificate.SharedKeys.v27313,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove304),
       (EN.Certificate.SharedKeys.v37281,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove902)]⟩,
     ⟨(blockIndex 67), (blockIndex 191), ByShape.mark67, ByShape.mark191, ByShape.template112, [
       (EN.Certificate.SharedKeys.v27317,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove304),
       (EN.Certificate.SharedKeys.v37283,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove902)]⟩,
     ⟨(blockIndex 67), (blockIndex 192), ByShape.mark67, ByShape.mark192, ByShape.template112, [
       (EN.Certificate.SharedKeys.v27315,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove304),
       (EN.Certificate.SharedKeys.v37282,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove902)]⟩,
     ⟨(blockIndex 67), (blockIndex 193), ByShape.mark67, ByShape.mark193, ByShape.template112, [
       (EN.Certificate.SharedKeys.v27303,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove304),
       (EN.Certificate.SharedKeys.v37253,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove902)]⟩,
     ⟨(blockIndex 67), (blockIndex 194), ByShape.mark67, ByShape.mark194, ByShape.template112, [
       (EN.Certificate.SharedKeys.v27312,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove304),
       (EN.Certificate.SharedKeys.v37284,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove902)]⟩,
     ⟨(blockIndex 67), (blockIndex 195), ByShape.mark67, ByShape.mark195, ByShape.template112, [
       (EN.Certificate.SharedKeys.v27309,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove304),
       (EN.Certificate.SharedKeys.v37280,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove902)]⟩,
     ⟨(blockIndex 67), (blockIndex 196), ByShape.mark67, ByShape.mark196, ByShape.template112, [
       (EN.Certificate.SharedKeys.v27310,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove303),
       (EN.Certificate.SharedKeys.v37263,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove902)]⟩,
     ⟨(blockIndex 67), (blockIndex 197), ByShape.mark67, ByShape.mark197, ByShape.template112, [
       (EN.Certificate.SharedKeys.v27316,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove304),
       (EN.Certificate.SharedKeys.v37286,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove902)]⟩,
     ⟨(blockIndex 67), (blockIndex 198), ByShape.mark67, ByShape.mark198, ByShape.template113, [
       (EN.Certificate.SharedKeys.v29234,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v37552,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove905)]⟩,
     ⟨(blockIndex 67), (blockIndex 199), ByShape.mark67, ByShape.mark199, ByShape.template113, [
       (EN.Certificate.SharedKeys.v29237,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v37564,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove905)]⟩,
     ⟨(blockIndex 67), (blockIndex 200), ByShape.mark67, ByShape.mark200, ByShape.template113, [
       (EN.Certificate.SharedKeys.v29235,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v37560,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove905)]⟩,
     ⟨(blockIndex 67), (blockIndex 201), ByShape.mark67, ByShape.mark201, ByShape.template113, [
       (EN.Certificate.SharedKeys.v29236,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v37552,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove906)]⟩,
     ⟨(blockIndex 67), (blockIndex 202), ByShape.mark67, ByShape.mark202, ByShape.template113, [
       (EN.Certificate.SharedKeys.v29206,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v37548,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove907)]⟩,
     ⟨(blockIndex 67), (blockIndex 203), ByShape.mark67, ByShape.mark203, ByShape.template113, [
       (EN.Certificate.SharedKeys.v29238,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v37565,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove907)]⟩,
     ⟨(blockIndex 67), (blockIndex 204), ByShape.mark67, ByShape.mark204, ByShape.template113, [
       (EN.Certificate.SharedKeys.v29233,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v37563,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove907)]⟩,
     ⟨(blockIndex 67), (blockIndex 205), ByShape.mark67, ByShape.mark205, ByShape.template113, [
       (EN.Certificate.SharedKeys.v29216,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v37548,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove908)]⟩,
     ⟨(blockIndex 67), (blockIndex 206), ByShape.mark67, ByShape.mark206, ByShape.template113, [
       (EN.Certificate.SharedKeys.v29240,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v37565,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove908)]⟩,
     ⟨(blockIndex 67), (blockIndex 207), ByShape.mark67, ByShape.mark207, ByShape.template114, [
       (EN.Certificate.SharedKeys.v29160,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove319),
       (EN.Certificate.SharedKeys.v38988,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove915)]⟩,
     ⟨(blockIndex 67), (blockIndex 208), ByShape.mark67, ByShape.mark208, ByShape.template114, [
       (EN.Certificate.SharedKeys.v29165,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove319),
       (EN.Certificate.SharedKeys.v38990,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove915)]⟩,
     ⟨(blockIndex 67), (blockIndex 209), ByShape.mark67, ByShape.mark209, ByShape.template114, [
       (EN.Certificate.SharedKeys.v29164,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove319),
       (EN.Certificate.SharedKeys.v38989,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove915)]⟩,
     ⟨(blockIndex 67), (blockIndex 210), ByShape.mark67, ByShape.mark210, ByShape.template114, [
       (EN.Certificate.SharedKeys.v29139,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove319),
       (EN.Certificate.SharedKeys.v38957,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove915)]⟩,
     ⟨(blockIndex 67), (blockIndex 211), ByShape.mark67, ByShape.mark211, ByShape.template114, [
       (EN.Certificate.SharedKeys.v29161,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove319),
       (EN.Certificate.SharedKeys.v38992,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove915)]⟩,
     ⟨(blockIndex 67), (blockIndex 212), ByShape.mark67, ByShape.mark212, ByShape.template114, [
       (EN.Certificate.SharedKeys.v29162,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove319),
       (EN.Certificate.SharedKeys.v38991,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove915)]⟩,
     ⟨(blockIndex 67), (blockIndex 213), ByShape.mark67, ByShape.mark213, ByShape.template114, [
       (EN.Certificate.SharedKeys.v29158,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove319),
       (EN.Certificate.SharedKeys.v38987,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove915)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives12640
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives12672


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 67), (blockIndex 214), ByShape.mark67, ByShape.mark214, ByShape.template114, [
      (EN.Certificate.SharedKeys.v29149,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove319),
      (EN.Certificate.SharedKeys.v38968,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove915)]⟩,
     ⟨(blockIndex 67), (blockIndex 215), ByShape.mark67, ByShape.mark215, ByShape.template114, [
       (EN.Certificate.SharedKeys.v29166,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove319),
       (EN.Certificate.SharedKeys.v38994,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove915)]⟩,
     ⟨(blockIndex 67), (blockIndex 216), ByShape.mark67, ByShape.mark216, ByShape.template115, [
       (EN.Certificate.SharedKeys.v31794,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove322),
       (EN.Certificate.SharedKeys.v39831,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove917)]⟩,
     ⟨(blockIndex 67), (blockIndex 217), ByShape.mark67, ByShape.mark217, ByShape.template115, [
       (EN.Certificate.SharedKeys.v31800,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove322),
       (EN.Certificate.SharedKeys.v39845,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove917)]⟩,
     ⟨(blockIndex 67), (blockIndex 218), ByShape.mark67, ByShape.mark218, ByShape.template115, [
       (EN.Certificate.SharedKeys.v31799,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove322),
       (EN.Certificate.SharedKeys.v39840,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove917)]⟩,
     ⟨(blockIndex 67), (blockIndex 219), ByShape.mark67, ByShape.mark219, ByShape.template115, [
       (EN.Certificate.SharedKeys.v31798,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove322),
       (EN.Certificate.SharedKeys.v39831,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove918)]⟩,
     ⟨(blockIndex 67), (blockIndex 220), ByShape.mark67, ByShape.mark220, ByShape.template115, [
       (EN.Certificate.SharedKeys.v31771,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove322),
       (EN.Certificate.SharedKeys.v39827,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove919)]⟩,
     ⟨(blockIndex 67), (blockIndex 221), ByShape.mark67, ByShape.mark221, ByShape.template115, [
       (EN.Certificate.SharedKeys.v31796,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove322),
       (EN.Certificate.SharedKeys.v39847,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove919)]⟩,
     ⟨(blockIndex 67), (blockIndex 222), ByShape.mark67, ByShape.mark222, ByShape.template115, [
       (EN.Certificate.SharedKeys.v31795,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove322),
       (EN.Certificate.SharedKeys.v39846,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove919)]⟩,
     ⟨(blockIndex 67), (blockIndex 223), ByShape.mark67, ByShape.mark223, ByShape.template115, [
       (EN.Certificate.SharedKeys.v31792,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove322),
       (EN.Certificate.SharedKeys.v39844,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove919)]⟩,
     ⟨(blockIndex 67), (blockIndex 224), ByShape.mark67, ByShape.mark224, ByShape.template115, [
       (EN.Certificate.SharedKeys.v31782,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove322),
       (EN.Certificate.SharedKeys.v39827,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove920)]⟩,
     ⟨(blockIndex 67), (blockIndex 225), ByShape.mark67, ByShape.mark225, ByShape.template115, [
       (EN.Certificate.SharedKeys.v31801,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove322),
       (EN.Certificate.SharedKeys.v39847,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove920)]⟩,
     ⟨(blockIndex 67), (blockIndex 226), ByShape.mark67, ByShape.mark226, ByShape.template116, [
       (EN.Certificate.SharedKeys.v32595,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove391),
       (EN.Certificate.SharedKeys.v41130,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove997)]⟩,
     ⟨(blockIndex 67), (blockIndex 227), ByShape.mark67, ByShape.mark227, ByShape.template116, [
       (EN.Certificate.SharedKeys.v32588,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove391),
       (EN.Certificate.SharedKeys.v41126,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove996)]⟩,
     ⟨(blockIndex 67), (blockIndex 228), ByShape.mark67, ByShape.mark228, ByShape.template116, [
       (EN.Certificate.SharedKeys.v32591,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove391),
       (EN.Certificate.SharedKeys.v41132,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove997)]⟩,
     ⟨(blockIndex 67), (blockIndex 229), ByShape.mark67, ByShape.mark229, ByShape.template116, [
       (EN.Certificate.SharedKeys.v32593,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove391),
       (EN.Certificate.SharedKeys.v41129,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove997)]⟩,
     ⟨(blockIndex 67), (blockIndex 230), ByShape.mark67, ByShape.mark230, ByShape.template116, [
       (EN.Certificate.SharedKeys.v32590,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove391),
       (EN.Certificate.SharedKeys.v41127,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove997)]⟩,
     ⟨(blockIndex 67), (blockIndex 231), ByShape.mark67, ByShape.mark231, ByShape.template116, [
       (EN.Certificate.SharedKeys.v32587,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove391),
       (EN.Certificate.SharedKeys.v41125,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove997)]⟩,
     ⟨(blockIndex 67), (blockIndex 232), ByShape.mark67, ByShape.mark232, ByShape.template116, [
       (EN.Certificate.SharedKeys.v32589,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove391),
       (EN.Certificate.SharedKeys.v41122,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove997)]⟩,
     ⟨(blockIndex 67), (blockIndex 233), ByShape.mark67, ByShape.mark233, ByShape.template116, [
       (EN.Certificate.SharedKeys.v32592,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove391),
       (EN.Certificate.SharedKeys.v41131,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove995)]⟩,
     ⟨(blockIndex 67), (blockIndex 234), ByShape.mark67, ByShape.mark234, ByShape.template117, [
       (EN.Certificate.SharedKeys.v38301,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove393),
       (EN.Certificate.SharedKeys.v41234,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1000)]⟩,
     ⟨(blockIndex 67), (blockIndex 235), ByShape.mark67, ByShape.mark235, ByShape.template117, [
       (EN.Certificate.SharedKeys.v38328,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove393),
       (EN.Certificate.SharedKeys.v41256,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1000)]⟩,
     ⟨(blockIndex 67), (blockIndex 236), ByShape.mark67, ByShape.mark236, ByShape.template117, [
       (EN.Certificate.SharedKeys.v38329,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove393),
       (EN.Certificate.SharedKeys.v41259,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1000)]⟩,
     ⟨(blockIndex 67), (blockIndex 237), ByShape.mark67, ByShape.mark237, ByShape.template117, [
       (EN.Certificate.SharedKeys.v38327,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove393),
       (EN.Certificate.SharedKeys.v41196,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1000)]⟩,
     ⟨(blockIndex 67), (blockIndex 238), ByShape.mark67, ByShape.mark238, ByShape.template117, [
       (EN.Certificate.SharedKeys.v38291,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove393),
       (EN.Certificate.SharedKeys.v41241,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1000)]⟩,
     ⟨(blockIndex 67), (blockIndex 239), ByShape.mark67, ByShape.mark239, ByShape.template117, [
       (EN.Certificate.SharedKeys.v38310,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove393),
       (EN.Certificate.SharedKeys.v41252,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1000)]⟩,
     ⟨(blockIndex 67), (blockIndex 240), ByShape.mark67, ByShape.mark240, ByShape.template117, [
       (EN.Certificate.SharedKeys.v38325,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove393),
       (EN.Certificate.SharedKeys.v41261,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1000)]⟩,
     ⟨(blockIndex 67), (blockIndex 241), ByShape.mark67, ByShape.mark241, ByShape.template117, [
       (EN.Certificate.SharedKeys.v38330,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove393),
       (EN.Certificate.SharedKeys.v41207,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1000)]⟩,
     ⟨(blockIndex 67), (blockIndex 242), ByShape.mark67, ByShape.mark242, ByShape.template117, [
       (EN.Certificate.SharedKeys.v38331,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove393),
       (EN.Certificate.SharedKeys.v41226,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1000)]⟩,
     ⟨(blockIndex 67), (blockIndex 243), ByShape.mark67, ByShape.mark243, ByShape.template118, [
       (EN.Certificate.SharedKeys.v35068,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove401),
       (EN.Certificate.SharedKeys.v41172,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1012)]⟩,
     ⟨(blockIndex 67), (blockIndex 244), ByShape.mark67, ByShape.mark244, ByShape.template118, [
       (EN.Certificate.SharedKeys.v35075,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove401),
       (EN.Certificate.SharedKeys.v41182,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1012)]⟩,
     ⟨(blockIndex 67), (blockIndex 245), ByShape.mark67, ByShape.mark245, ByShape.template118, [
       (EN.Certificate.SharedKeys.v35076,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove401),
       (EN.Certificate.SharedKeys.v41183,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1013)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives12672
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives12704


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 67), (blockIndex 246), ByShape.mark67, ByShape.mark246, ByShape.template118, [
      (EN.Certificate.SharedKeys.v35056,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove401),
      (EN.Certificate.SharedKeys.v41170,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1013)]⟩,
     ⟨(blockIndex 67), (blockIndex 247), ByShape.mark67, ByShape.mark247, ByShape.template118, [
       (EN.Certificate.SharedKeys.v35049,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove401),
       (EN.Certificate.SharedKeys.v41176,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1013)]⟩,
     ⟨(blockIndex 67), (blockIndex 248), ByShape.mark67, ByShape.mark248, ByShape.template118, [
       (EN.Certificate.SharedKeys.v35068,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove402),
       (EN.Certificate.SharedKeys.v41148,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1013)]⟩,
     ⟨(blockIndex 67), (blockIndex 249), ByShape.mark67, ByShape.mark249, ByShape.template118, [
       (EN.Certificate.SharedKeys.v35074,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove401),
       (EN.Certificate.SharedKeys.v41180,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1013)]⟩,
     ⟨(blockIndex 67), (blockIndex 250), ByShape.mark67, ByShape.mark250, ByShape.template118, [
       (EN.Certificate.SharedKeys.v35075,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove402),
       (EN.Certificate.SharedKeys.v41154,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1013)]⟩,
     ⟨(blockIndex 67), (blockIndex 251), ByShape.mark67, ByShape.mark251, ByShape.template118, [
       (EN.Certificate.SharedKeys.v35076,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove402),
       (EN.Certificate.SharedKeys.v41162,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1013)]⟩,
     ⟨(blockIndex 67), (blockIndex 252), ByShape.mark67, ByShape.mark252, ByShape.template119, [
       (EN.Certificate.SharedKeys.v38408,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove405),
       (EN.Certificate.SharedKeys.v41325,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1016)]⟩,
     ⟨(blockIndex 67), (blockIndex 253), ByShape.mark67, ByShape.mark253, ByShape.template119, [
       (EN.Certificate.SharedKeys.v38431,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove405),
       (EN.Certificate.SharedKeys.v41347,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1016)]⟩,
     ⟨(blockIndex 67), (blockIndex 254), ByShape.mark67, ByShape.mark254, ByShape.template119, [
       (EN.Certificate.SharedKeys.v38432,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove405),
       (EN.Certificate.SharedKeys.v41350,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1016)]⟩,
     ⟨(blockIndex 67), (blockIndex 255), ByShape.mark67, ByShape.mark255, ByShape.template119, [
       (EN.Certificate.SharedKeys.v38430,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove405),
       (EN.Certificate.SharedKeys.v41287,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1016)]⟩,
     ⟨(blockIndex 67), (blockIndex 256), ByShape.mark67, ByShape.mark256, ByShape.template119, [
       (EN.Certificate.SharedKeys.v38399,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove405),
       (EN.Certificate.SharedKeys.v41332,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1016)]⟩,
     ⟨(blockIndex 67), (blockIndex 257), ByShape.mark67, ByShape.mark257, ByShape.template119, [
       (EN.Certificate.SharedKeys.v38417,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove405),
       (EN.Certificate.SharedKeys.v41343,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1016)]⟩,
     ⟨(blockIndex 67), (blockIndex 258), ByShape.mark67, ByShape.mark258, ByShape.template119, [
       (EN.Certificate.SharedKeys.v38408,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove406),
       (EN.Certificate.SharedKeys.v41275,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1016)]⟩,
     ⟨(blockIndex 67), (blockIndex 259), ByShape.mark67, ByShape.mark259, ByShape.template119, [
       (EN.Certificate.SharedKeys.v38428,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove405),
       (EN.Certificate.SharedKeys.v41352,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1016)]⟩,
     ⟨(blockIndex 67), (blockIndex 260), ByShape.mark67, ByShape.mark260, ByShape.template119, [
       (EN.Certificate.SharedKeys.v38431,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove406),
       (EN.Certificate.SharedKeys.v41298,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1016)]⟩,
     ⟨(blockIndex 67), (blockIndex 261), ByShape.mark67, ByShape.mark261, ByShape.template119, [
       (EN.Certificate.SharedKeys.v38432,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove406),
       (EN.Certificate.SharedKeys.v41317,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1016)]⟩,
     ⟨(blockIndex 67), (blockIndex 262), ByShape.mark67, ByShape.mark262, ByShape.template120, [
       (EN.Certificate.SharedKeys.v37234,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove426),
       (EN.Certificate.SharedKeys.v41239,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1046)]⟩,
     ⟨(blockIndex 67), (blockIndex 263), ByShape.mark67, ByShape.mark263, ByShape.template120, [
       (EN.Certificate.SharedKeys.v37238,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove427),
       (EN.Certificate.SharedKeys.v41256,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1046)]⟩,
     ⟨(blockIndex 67), (blockIndex 264), ByShape.mark67, ByShape.mark264, ByShape.template120, [
       (EN.Certificate.SharedKeys.v37236,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove427),
       (EN.Certificate.SharedKeys.v41257,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1046)]⟩,
     ⟨(blockIndex 67), (blockIndex 265), ByShape.mark67, ByShape.mark265, ByShape.template120, [
       (EN.Certificate.SharedKeys.v37226,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove427),
       (EN.Certificate.SharedKeys.v41232,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1046)]⟩,
     ⟨(blockIndex 67), (blockIndex 266), ByShape.mark67, ByShape.mark266, ByShape.template120, [
       (EN.Certificate.SharedKeys.v37233,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove428),
       (EN.Certificate.SharedKeys.v41245,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1046)]⟩,
     ⟨(blockIndex 67), (blockIndex 267), ByShape.mark67, ByShape.mark267, ByShape.template120, [
       (EN.Certificate.SharedKeys.v37230,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove427),
       (EN.Certificate.SharedKeys.v41254,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1046)]⟩,
     ⟨(blockIndex 67), (blockIndex 268), ByShape.mark67, ByShape.mark268, ByShape.template120, [
       (EN.Certificate.SharedKeys.v37231,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove427),
       (EN.Certificate.SharedKeys.v41194,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1046)]⟩,
     ⟨(blockIndex 67), (blockIndex 269), ByShape.mark67, ByShape.mark269, ByShape.template120, [
       (EN.Certificate.SharedKeys.v37239,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove427),
       (EN.Certificate.SharedKeys.v41205,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1046)]⟩,
     ⟨(blockIndex 67), (blockIndex 270), ByShape.mark67, ByShape.mark270, ByShape.template120, [
       (EN.Certificate.SharedKeys.v37237,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove427),
       (EN.Certificate.SharedKeys.v41215,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1046)]⟩,
     ⟨(blockIndex 67), (blockIndex 271), ByShape.mark67, ByShape.mark271, ByShape.template121, [
       (EN.Certificate.SharedKeys.v38922,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove431),
       (EN.Certificate.SharedKeys.v41390,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1049)]⟩,
     ⟨(blockIndex 67), (blockIndex 272), ByShape.mark67, ByShape.mark272, ByShape.template121, [
       (EN.Certificate.SharedKeys.v38935,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove430),
       (EN.Certificate.SharedKeys.v41400,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1049)]⟩,
     ⟨(blockIndex 67), (blockIndex 273), ByShape.mark67, ByShape.mark273, ByShape.template121, [
       (EN.Certificate.SharedKeys.v38934,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove430),
       (EN.Certificate.SharedKeys.v41401,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1050)]⟩,
     ⟨(blockIndex 67), (blockIndex 274), ByShape.mark67, ByShape.mark274, ByShape.template121, [
       (EN.Certificate.SharedKeys.v38933,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove430),
       (EN.Certificate.SharedKeys.v41366,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1049)]⟩,
     ⟨(blockIndex 67), (blockIndex 275), ByShape.mark67, ByShape.mark275, ByShape.template121, [
       (EN.Certificate.SharedKeys.v38913,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove430),
       (EN.Certificate.SharedKeys.v41388,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1050)]⟩,
     ⟨(blockIndex 67), (blockIndex 276), ByShape.mark67, ByShape.mark276, ByShape.template121, [
       (EN.Certificate.SharedKeys.v38931,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove431),
       (EN.Certificate.SharedKeys.v41394,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1050)]⟩,
     ⟨(blockIndex 67), (blockIndex 277), ByShape.mark67, ByShape.mark277, ByShape.template121, [
       (EN.Certificate.SharedKeys.v38929,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove430),
       (EN.Certificate.SharedKeys.v41398,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1050)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives12704
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives12736


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 67), (blockIndex 278), ByShape.mark67, ByShape.mark278, ByShape.template121, [
      (EN.Certificate.SharedKeys.v38919,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove430),
      (EN.Certificate.SharedKeys.v41364,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1050)]⟩,
     ⟨(blockIndex 67), (blockIndex 279), ByShape.mark67, ByShape.mark279, ByShape.template121, [
       (EN.Certificate.SharedKeys.v38937,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove430),
       (EN.Certificate.SharedKeys.v41372,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1050)]⟩,
     ⟨(blockIndex 67), (blockIndex 280), ByShape.mark67, ByShape.mark280, ByShape.template121, [
       (EN.Certificate.SharedKeys.v38936,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove430),
       (EN.Certificate.SharedKeys.v41380,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1050)]⟩,
     ⟨(blockIndex 67), (blockIndex 281), ByShape.mark67, ByShape.mark281, ByShape.template122, [
       (EN.Certificate.SharedKeys.v37343,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove438),
       (EN.Certificate.SharedKeys.v41330,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1059)]⟩,
     ⟨(blockIndex 67), (blockIndex 282), ByShape.mark67, ByShape.mark282, ByShape.template122, [
       (EN.Certificate.SharedKeys.v37377,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove438),
       (EN.Certificate.SharedKeys.v41347,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1059)]⟩,
     ⟨(blockIndex 67), (blockIndex 283), ByShape.mark67, ByShape.mark283, ByShape.template122, [
       (EN.Certificate.SharedKeys.v37378,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove438),
       (EN.Certificate.SharedKeys.v41348,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1059)]⟩,
     ⟨(blockIndex 67), (blockIndex 284), ByShape.mark67, ByShape.mark284, ByShape.template122, [
       (EN.Certificate.SharedKeys.v37322,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove438),
       (EN.Certificate.SharedKeys.v41323,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1059)]⟩,
     ⟨(blockIndex 67), (blockIndex 285), ByShape.mark67, ByShape.mark285, ByShape.template122, [
       (EN.Certificate.SharedKeys.v37352,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove438),
       (EN.Certificate.SharedKeys.v41336,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1059)]⟩,
     ⟨(blockIndex 67), (blockIndex 286), ByShape.mark67, ByShape.mark286, ByShape.template122, [
       (EN.Certificate.SharedKeys.v37333,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove438),
       (EN.Certificate.SharedKeys.v41273,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1059)]⟩,
     ⟨(blockIndex 67), (blockIndex 287), ByShape.mark67, ByShape.mark287, ByShape.template122, [
       (EN.Certificate.SharedKeys.v37373,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove438),
       (EN.Certificate.SharedKeys.v41345,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1059)]⟩,
     ⟨(blockIndex 67), (blockIndex 288), ByShape.mark67, ByShape.mark288, ByShape.template122, [
       (EN.Certificate.SharedKeys.v37367,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove438),
       (EN.Certificate.SharedKeys.v41285,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1059)]⟩,
     ⟨(blockIndex 67), (blockIndex 289), ByShape.mark67, ByShape.mark289, ByShape.template122, [
       (EN.Certificate.SharedKeys.v37375,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove438),
       (EN.Certificate.SharedKeys.v41296,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1059)]⟩,
     ⟨(blockIndex 67), (blockIndex 290), ByShape.mark67, ByShape.mark290, ByShape.template122, [
       (EN.Certificate.SharedKeys.v37376,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove438),
       (EN.Certificate.SharedKeys.v41306,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1059)]⟩,
     ⟨(blockIndex 67), (blockIndex 291), ByShape.mark67, ByShape.mark291, ByShape.template123, [
       (EN.Certificate.SharedKeys.v39061,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove441),
       (EN.Certificate.SharedKeys.v41447,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1061)]⟩,
     ⟨(blockIndex 67), (blockIndex 292), ByShape.mark67, ByShape.mark292, ByShape.template123, [
       (EN.Certificate.SharedKeys.v39100,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove441),
       (EN.Certificate.SharedKeys.v41457,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1061)]⟩,
     ⟨(blockIndex 67), (blockIndex 293), ByShape.mark67, ByShape.mark293, ByShape.template123, [
       (EN.Certificate.SharedKeys.v39101,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove441),
       (EN.Certificate.SharedKeys.v41458,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1062)]⟩,
     ⟨(blockIndex 67), (blockIndex 294), ByShape.mark67, ByShape.mark294, ByShape.template123, [
       (EN.Certificate.SharedKeys.v39097,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove441),
       (EN.Certificate.SharedKeys.v41423,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1061)]⟩,
     ⟨(blockIndex 67), (blockIndex 295), ByShape.mark67, ByShape.mark295, ByShape.template123, [
       (EN.Certificate.SharedKeys.v39038,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove441),
       (EN.Certificate.SharedKeys.v41445,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1062)]⟩,
     ⟨(blockIndex 67), (blockIndex 296), ByShape.mark67, ByShape.mark296, ByShape.template123, [
       (EN.Certificate.SharedKeys.v39071,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove441),
       (EN.Certificate.SharedKeys.v41451,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1062)]⟩,
     ⟨(blockIndex 67), (blockIndex 297), ByShape.mark67, ByShape.mark297, ByShape.template123, [
       (EN.Certificate.SharedKeys.v39050,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove441),
       (EN.Certificate.SharedKeys.v41410,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1062)]⟩,
     ⟨(blockIndex 67), (blockIndex 298), ByShape.mark67, ByShape.mark298, ByShape.template123, [
       (EN.Certificate.SharedKeys.v39095,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove441),
       (EN.Certificate.SharedKeys.v41455,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1062)]⟩,
     ⟨(blockIndex 67), (blockIndex 299), ByShape.mark67, ByShape.mark299, ByShape.template123, [
       (EN.Certificate.SharedKeys.v39088,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove441),
       (EN.Certificate.SharedKeys.v41421,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1062)]⟩,
     ⟨(blockIndex 67), (blockIndex 300), ByShape.mark67, ByShape.mark300, ByShape.template123, [
       (EN.Certificate.SharedKeys.v39098,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove441),
       (EN.Certificate.SharedKeys.v41429,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1062)]⟩,
     ⟨(blockIndex 67), (blockIndex 301), ByShape.mark67, ByShape.mark301, ByShape.template123, [
       (EN.Certificate.SharedKeys.v39099,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove441),
       (EN.Certificate.SharedKeys.v41437,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1062)]⟩,
     ⟨(blockIndex 68), (blockIndex 68), ByShape.mark68, ByShape.mark68, ByShape.template92, [
       (EN.Certificate.SharedKeys.v20199,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove121),
       (EN.Certificate.SharedKeys.v31692,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove716)]⟩,
     ⟨(blockIndex 68), (blockIndex 69), ByShape.mark68, ByShape.mark69, ByShape.template93, [
       (EN.Certificate.SharedKeys.v21141,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove123),
       (EN.Certificate.SharedKeys.v31778,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove718)]⟩,
     ⟨(blockIndex 68), (blockIndex 70), ByShape.mark68, ByShape.mark70, ByShape.template93, [
       (EN.Certificate.SharedKeys.v21164,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove123),
       (EN.Certificate.SharedKeys.v31799,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove718)]⟩,
     ⟨(blockIndex 68), (blockIndex 71), ByShape.mark68, ByShape.mark71, ByShape.template93, [
       (EN.Certificate.SharedKeys.v21166,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove123),
       (EN.Certificate.SharedKeys.v31808,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove718)]⟩,
     ⟨(blockIndex 68), (blockIndex 72), ByShape.mark68, ByShape.mark72, ByShape.template93, [
       (EN.Certificate.SharedKeys.v21160,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove123),
       (EN.Certificate.SharedKeys.v31789,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove718)]⟩,
     ⟨(blockIndex 68), (blockIndex 73), ByShape.mark68, ByShape.mark73, ByShape.template93, [
       (EN.Certificate.SharedKeys.v21138,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove124),
       (EN.Certificate.SharedKeys.v31816,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove718)]⟩,
     ⟨(blockIndex 68), (blockIndex 74), ByShape.mark68, ByShape.mark74, ByShape.template93, [
       (EN.Certificate.SharedKeys.v21151,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove124),
       (EN.Certificate.SharedKeys.v31834,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove718)]⟩,
     ⟨(blockIndex 68), (blockIndex 75), ByShape.mark68, ByShape.mark75, ByShape.template93, [
       (EN.Certificate.SharedKeys.v21146,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove124),
       (EN.Certificate.SharedKeys.v31823,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove718)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives12736
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives12768


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 68), (blockIndex 76), ByShape.mark68, ByShape.mark76, ByShape.template93, [
      (EN.Certificate.SharedKeys.v21162,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove124),
      (EN.Certificate.SharedKeys.v31842,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove718)]⟩,
     ⟨(blockIndex 68), (blockIndex 77), ByShape.mark68, ByShape.mark77, ByShape.template93, [
       (EN.Certificate.SharedKeys.v21157,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove124),
       (EN.Certificate.SharedKeys.v31838,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove718)]⟩,
     ⟨(blockIndex 68), (blockIndex 78), ByShape.mark68, ByShape.mark78, ByShape.template94, [
       (EN.Certificate.SharedKeys.v09662,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove11)]⟩,
     ⟨(blockIndex 68), (blockIndex 79), ByShape.mark68, ByShape.mark79, ByShape.template95, [
       (EN.Certificate.SharedKeys.v24230,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove150),
       (EN.Certificate.SharedKeys.v32623,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove737)]⟩,
     ⟨(blockIndex 68), (blockIndex 80), ByShape.mark68, ByShape.mark80, ByShape.template94, [
       (EN.Certificate.SharedKeys.v09728,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove11)]⟩,
     ⟨(blockIndex 68), (blockIndex 81), ByShape.mark68, ByShape.mark81, ByShape.template95, [
       (EN.Certificate.SharedKeys.v24220,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove150),
       (EN.Certificate.SharedKeys.v32591,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove737)]⟩,
     ⟨(blockIndex 68), (blockIndex 82), ByShape.mark68, ByShape.mark82, ByShape.template94, [
       (EN.Certificate.SharedKeys.v09741,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove11)]⟩,
     ⟨(blockIndex 68), (blockIndex 83), ByShape.mark68, ByShape.mark83, ByShape.template95, [
       (EN.Certificate.SharedKeys.v24236,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove150),
       (EN.Certificate.SharedKeys.v32626,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove737)]⟩,
     ⟨(blockIndex 68), (blockIndex 84), ByShape.mark68, ByShape.mark84, ByShape.template94, [
       (EN.Certificate.SharedKeys.v09648,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove12)]⟩,
     ⟨(blockIndex 68), (blockIndex 85), ByShape.mark68, ByShape.mark85, ByShape.template95, [
       (EN.Certificate.SharedKeys.v24229,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove151),
       (EN.Certificate.SharedKeys.v32625,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove737)]⟩,
     ⟨(blockIndex 68), (blockIndex 86), ByShape.mark68, ByShape.mark86, ByShape.template94, [
       (EN.Certificate.SharedKeys.v09688,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove12)]⟩,
     ⟨(blockIndex 68), (blockIndex 87), ByShape.mark68, ByShape.mark87, ByShape.template95, [
       (EN.Certificate.SharedKeys.v24233,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove151),
       (EN.Certificate.SharedKeys.v32624,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove737)]⟩,
     ⟨(blockIndex 68), (blockIndex 88), ByShape.mark68, ByShape.mark88, ByShape.template94, [
       (EN.Certificate.SharedKeys.v09716,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove12)]⟩,
     ⟨(blockIndex 68), (blockIndex 89), ByShape.mark68, ByShape.mark89, ByShape.template95, [
       (EN.Certificate.SharedKeys.v24219,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove151),
       (EN.Certificate.SharedKeys.v32600,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove737)]⟩,
     ⟨(blockIndex 68), (blockIndex 90), ByShape.mark68, ByShape.mark90, ByShape.template95, [
       (EN.Certificate.SharedKeys.v24224,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove151),
       (EN.Certificate.SharedKeys.v32608,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove737)]⟩,
     ⟨(blockIndex 68), (blockIndex 91), ByShape.mark68, ByShape.mark91, ByShape.template96, [
       (EN.Certificate.SharedKeys.v28286,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove154),
       (EN.Certificate.SharedKeys.v37228,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove740)]⟩,
     ⟨(blockIndex 68), (blockIndex 92), ByShape.mark68, ByShape.mark92, ByShape.template96, [
       (EN.Certificate.SharedKeys.v28295,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove153),
       (EN.Certificate.SharedKeys.v37236,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove740)]⟩,
     ⟨(blockIndex 68), (blockIndex 93), ByShape.mark68, ByShape.mark93, ByShape.template96, [
       (EN.Certificate.SharedKeys.v28307,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove153),
       (EN.Certificate.SharedKeys.v37242,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove740)]⟩,
     ⟨(blockIndex 68), (blockIndex 94), ByShape.mark68, ByShape.mark94, ByShape.template96, [
       (EN.Certificate.SharedKeys.v28302,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove153),
       (EN.Certificate.SharedKeys.v37236,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove739)]⟩,
     ⟨(blockIndex 68), (blockIndex 95), ByShape.mark68, ByShape.mark95, ByShape.template96, [
       (EN.Certificate.SharedKeys.v28294,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove154),
       (EN.Certificate.SharedKeys.v37239,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove741)]⟩,
     ⟨(blockIndex 68), (blockIndex 96), ByShape.mark68, ByShape.mark96, ByShape.template96, [
       (EN.Certificate.SharedKeys.v28306,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove154),
       (EN.Certificate.SharedKeys.v37244,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove742)]⟩,
     ⟨(blockIndex 68), (blockIndex 97), ByShape.mark68, ByShape.mark97, ByShape.template96, [
       (EN.Certificate.SharedKeys.v28309,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove154),
       (EN.Certificate.SharedKeys.v37246,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove739)]⟩,
     ⟨(blockIndex 68), (blockIndex 98), ByShape.mark68, ByShape.mark98, ByShape.template96, [
       (EN.Certificate.SharedKeys.v28311,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove154),
       (EN.Certificate.SharedKeys.v37247,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove742)]⟩,
     ⟨(blockIndex 68), (blockIndex 99), ByShape.mark68, ByShape.mark99, ByShape.template97, [
       (EN.Certificate.SharedKeys.v24995,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove161),
       (EN.Certificate.SharedKeys.v35058,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove757)]⟩,
     ⟨(blockIndex 68), (blockIndex 100), ByShape.mark68, ByShape.mark100, ByShape.template97, [
       (EN.Certificate.SharedKeys.v25012,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove161),
       (EN.Certificate.SharedKeys.v35076,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove757)]⟩,
     ⟨(blockIndex 68), (blockIndex 101), ByShape.mark68, ByShape.mark101, ByShape.template97, [
       (EN.Certificate.SharedKeys.v25016,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove161),
       (EN.Certificate.SharedKeys.v35085,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove757)]⟩,
     ⟨(blockIndex 68), (blockIndex 102), ByShape.mark68, ByShape.mark102, ByShape.template97, [
       (EN.Certificate.SharedKeys.v24994,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove162),
       (EN.Certificate.SharedKeys.v35071,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove757)]⟩,
     ⟨(blockIndex 68), (blockIndex 103), ByShape.mark68, ByShape.mark103, ByShape.template97, [
       (EN.Certificate.SharedKeys.v25002,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove162),
       (EN.Certificate.SharedKeys.v35064,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove757)]⟩,
     ⟨(blockIndex 68), (blockIndex 104), ByShape.mark68, ByShape.mark104, ByShape.template97, [
       (EN.Certificate.SharedKeys.v25007,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove162),
       (EN.Certificate.SharedKeys.v35072,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove758)]⟩,
     ⟨(blockIndex 68), (blockIndex 105), ByShape.mark68, ByShape.mark105, ByShape.template97, [
       (EN.Certificate.SharedKeys.v25011,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove162),
       (EN.Certificate.SharedKeys.v35080,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove757)]⟩,
     ⟨(blockIndex 68), (blockIndex 106), ByShape.mark68, ByShape.mark106, ByShape.template97, [
       (EN.Certificate.SharedKeys.v25014,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove162),
       (EN.Certificate.SharedKeys.v35081,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove758)]⟩,
     ⟨(blockIndex 68), (blockIndex 107), ByShape.mark68, ByShape.mark107, ByShape.template98, [
       (EN.Certificate.SharedKeys.v28597,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v37327,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove761)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives12768
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives1280


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 7), (blockIndex 69), ByShape.mark7, ByShape.mark69, ByShape.template139, [
      (EN.Certificate.SharedKeys.v18736,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove98),
      (EN.Certificate.SharedKeys.v27336,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove701)]⟩,
     ⟨(blockIndex 7), (blockIndex 70), ByShape.mark7, ByShape.mark70, ByShape.template139, [
       (EN.Certificate.SharedKeys.v18738,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove98),
       (EN.Certificate.SharedKeys.v27338,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove701)]⟩,
     ⟨(blockIndex 7), (blockIndex 71), ByShape.mark7, ByShape.mark71, ByShape.template139, [
       (EN.Certificate.SharedKeys.v18739,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove98),
       (EN.Certificate.SharedKeys.v27340,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove701)]⟩,
     ⟨(blockIndex 7), (blockIndex 72), ByShape.mark7, ByShape.mark72, ByShape.template139, [
       (EN.Certificate.SharedKeys.v18737,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove98),
       (EN.Certificate.SharedKeys.v27337,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove701)]⟩,
     ⟨(blockIndex 7), (blockIndex 73), ByShape.mark7, ByShape.mark73, ByShape.template139, [
       (EN.Certificate.SharedKeys.v18741,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove98),
       (EN.Certificate.SharedKeys.v27342,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove701)]⟩,
     ⟨(blockIndex 7), (blockIndex 74), ByShape.mark7, ByShape.mark74, ByShape.template139, [
       (EN.Certificate.SharedKeys.v18743,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove98),
       (EN.Certificate.SharedKeys.v27343,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove701)]⟩,
     ⟨(blockIndex 7), (blockIndex 75), ByShape.mark7, ByShape.mark75, ByShape.template139, [
       (EN.Certificate.SharedKeys.v18742,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove98),
       (EN.Certificate.SharedKeys.v27341,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove701)]⟩,
     ⟨(blockIndex 7), (blockIndex 76), ByShape.mark7, ByShape.mark76, ByShape.template139, [
       (EN.Certificate.SharedKeys.v18745,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove98),
       (EN.Certificate.SharedKeys.v27346,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove701)]⟩,
     ⟨(blockIndex 7), (blockIndex 77), ByShape.mark7, ByShape.mark77, ByShape.template139, [
       (EN.Certificate.SharedKeys.v18744,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove98),
       (EN.Certificate.SharedKeys.v27344,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove701)]⟩,
     ⟨(blockIndex 7), (blockIndex 78), ByShape.mark7, ByShape.mark78, ByShape.template140, [
       (EN.Certificate.SharedKeys.v05493,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 7), (blockIndex 79), ByShape.mark7, ByShape.mark79, ByShape.template141, [
       (EN.Certificate.SharedKeys.v18027,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove127),
       (EN.Certificate.SharedKeys.v27465,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove721)]⟩,
     ⟨(blockIndex 7), (blockIndex 80), ByShape.mark7, ByShape.mark80, ByShape.template140, [
       (EN.Certificate.SharedKeys.v05500,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 7), (blockIndex 81), ByShape.mark7, ByShape.mark81, ByShape.template141, [
       (EN.Certificate.SharedKeys.v18020,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove127),
       (EN.Certificate.SharedKeys.v27466,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove721)]⟩,
     ⟨(blockIndex 7), (blockIndex 82), ByShape.mark7, ByShape.mark82, ByShape.template140, [
       (EN.Certificate.SharedKeys.v05507,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 7), (blockIndex 83), ByShape.mark7, ByShape.mark83, ByShape.template141, [
       (EN.Certificate.SharedKeys.v18028,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove127),
       (EN.Certificate.SharedKeys.v27468,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove721)]⟩,
     ⟨(blockIndex 7), (blockIndex 84), ByShape.mark7, ByShape.mark84, ByShape.template140, [
       (EN.Certificate.SharedKeys.v05521,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 7), (blockIndex 85), ByShape.mark7, ByShape.mark85, ByShape.template141, [
       (EN.Certificate.SharedKeys.v18032,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove127),
       (EN.Certificate.SharedKeys.v27469,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove721)]⟩,
     ⟨(blockIndex 7), (blockIndex 86), ByShape.mark7, ByShape.mark86, ByShape.template140, [
       (EN.Certificate.SharedKeys.v05528,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 7), (blockIndex 87), ByShape.mark7, ByShape.mark87, ByShape.template141, [
       (EN.Certificate.SharedKeys.v18033,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove127),
       (EN.Certificate.SharedKeys.v27470,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove721)]⟩,
     ⟨(blockIndex 7), (blockIndex 88), ByShape.mark7, ByShape.mark88, ByShape.template140, [
       (EN.Certificate.SharedKeys.v05535,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove2)]⟩,
     ⟨(blockIndex 7), (blockIndex 89), ByShape.mark7, ByShape.mark89, ByShape.template141, [
       (EN.Certificate.SharedKeys.v18030,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove127),
       (EN.Certificate.SharedKeys.v27473,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove721)]⟩,
     ⟨(blockIndex 7), (blockIndex 90), ByShape.mark7, ByShape.mark90, ByShape.template141, [
       (EN.Certificate.SharedKeys.v18031,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove127),
       (EN.Certificate.SharedKeys.v27471,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove721)]⟩,
     ⟨(blockIndex 7), (blockIndex 91), ByShape.mark7, ByShape.mark91, ByShape.template142, [
       (EN.Certificate.SharedKeys.v18252,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove128),
       (EN.Certificate.SharedKeys.v27555,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove722)]⟩,
     ⟨(blockIndex 7), (blockIndex 92), ByShape.mark7, ByShape.mark92, ByShape.template142, [
       (EN.Certificate.SharedKeys.v18253,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove128),
       (EN.Certificate.SharedKeys.v27557,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove722)]⟩,
     ⟨(blockIndex 7), (blockIndex 93), ByShape.mark7, ByShape.mark93, ByShape.template142, [
       (EN.Certificate.SharedKeys.v18255,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove128),
       (EN.Certificate.SharedKeys.v27559,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove722)]⟩,
     ⟨(blockIndex 7), (blockIndex 94), ByShape.mark7, ByShape.mark94, ByShape.template142, [
       (EN.Certificate.SharedKeys.v18254,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove128),
       (EN.Certificate.SharedKeys.v27556,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove722)]⟩,
     ⟨(blockIndex 7), (blockIndex 95), ByShape.mark7, ByShape.mark95, ByShape.template142, [
       (EN.Certificate.SharedKeys.v18257,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove128),
       (EN.Certificate.SharedKeys.v27560,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove722)]⟩,
     ⟨(blockIndex 7), (blockIndex 96), ByShape.mark7, ByShape.mark96, ByShape.template142, [
       (EN.Certificate.SharedKeys.v18258,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove128),
       (EN.Certificate.SharedKeys.v27561,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove722)]⟩,
     ⟨(blockIndex 7), (blockIndex 97), ByShape.mark7, ByShape.mark97, ByShape.template142, [
       (EN.Certificate.SharedKeys.v18259,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove128),
       (EN.Certificate.SharedKeys.v27564,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove722)]⟩,
     ⟨(blockIndex 7), (blockIndex 98), ByShape.mark7, ByShape.mark98, ByShape.template142, [
       (EN.Certificate.SharedKeys.v18260,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove128),
       (EN.Certificate.SharedKeys.v27562,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove722)]⟩,
     ⟨(blockIndex 7), (blockIndex 99), ByShape.mark7, ByShape.mark99, ByShape.template143, [
       (EN.Certificate.SharedKeys.v18986,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove134),
       (EN.Certificate.SharedKeys.v27782,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove725)]⟩,
     ⟨(blockIndex 7), (blockIndex 100), ByShape.mark7, ByShape.mark100, ByShape.template143, [
       (EN.Certificate.SharedKeys.v18987,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove134),
       (EN.Certificate.SharedKeys.v27783,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove725)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives1280
end
end

section
section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives12800


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 68), (blockIndex 108), ByShape.mark68, ByShape.mark108, ByShape.template98, [
      (EN.Certificate.SharedKeys.v28637,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove164),
      (EN.Certificate.SharedKeys.v37378,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove761)]⟩,
     ⟨(blockIndex 68), (blockIndex 109), ByShape.mark68, ByShape.mark109, ByShape.template98, [
       (EN.Certificate.SharedKeys.v28646,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v37383,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove761)]⟩,
     ⟨(blockIndex 68), (blockIndex 110), ByShape.mark68, ByShape.mark110, ByShape.template98, [
       (EN.Certificate.SharedKeys.v28642,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v37372,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove761)]⟩,
     ⟨(blockIndex 68), (blockIndex 111), ByShape.mark68, ByShape.mark111, ByShape.template98, [
       (EN.Certificate.SharedKeys.v28607,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v37348,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove761)]⟩,
     ⟨(blockIndex 68), (blockIndex 112), ByShape.mark68, ByShape.mark112, ByShape.template98, [
       (EN.Certificate.SharedKeys.v28631,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v37365,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove761)]⟩,
     ⟨(blockIndex 68), (blockIndex 113), ByShape.mark68, ByShape.mark113, ByShape.template98, [
       (EN.Certificate.SharedKeys.v28616,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v37338,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove761)]⟩,
     ⟨(blockIndex 68), (blockIndex 114), ByShape.mark68, ByShape.mark114, ByShape.template98, [
       (EN.Certificate.SharedKeys.v28649,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v37392,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove761)]⟩,
     ⟨(blockIndex 68), (blockIndex 115), ByShape.mark68, ByShape.mark115, ByShape.template98, [
       (EN.Certificate.SharedKeys.v28652,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove164),
       (EN.Certificate.SharedKeys.v37387,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove761)]⟩,
     ⟨(blockIndex 68), (blockIndex 116), ByShape.mark68, ByShape.mark116, ByShape.template99, [
       (EN.Certificate.SharedKeys.v28292,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove196),
       (EN.Certificate.SharedKeys.v38295,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove780)]⟩,
     ⟨(blockIndex 68), (blockIndex 117), ByShape.mark68, ByShape.mark117, ByShape.template99, [
       (EN.Certificate.SharedKeys.v28305,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove197),
       (EN.Certificate.SharedKeys.v38329,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove780)]⟩,
     ⟨(blockIndex 68), (blockIndex 118), ByShape.mark68, ByShape.mark118, ByShape.template99, [
       (EN.Certificate.SharedKeys.v28307,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove197),
       (EN.Certificate.SharedKeys.v38335,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove780)]⟩,
     ⟨(blockIndex 68), (blockIndex 119), ByShape.mark68, ByShape.mark119, ByShape.template99, [
       (EN.Certificate.SharedKeys.v28284,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove197),
       (EN.Certificate.SharedKeys.v38305,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove780)]⟩,
     ⟨(blockIndex 68), (blockIndex 120), ByShape.mark68, ByShape.mark120, ByShape.template99, [
       (EN.Certificate.SharedKeys.v28299,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove196),
       (EN.Certificate.SharedKeys.v38322,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove780)]⟩,
     ⟨(blockIndex 68), (blockIndex 121), ByShape.mark68, ByShape.mark121, ByShape.template99, [
       (EN.Certificate.SharedKeys.v28289,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove197),
       (EN.Certificate.SharedKeys.v38344,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove780)]⟩,
     ⟨(blockIndex 68), (blockIndex 122), ByShape.mark68, ByShape.mark122, ByShape.template99, [
       (EN.Certificate.SharedKeys.v28297,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove197),
       (EN.Certificate.SharedKeys.v38340,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove780)]⟩,
     ⟨(blockIndex 68), (blockIndex 123), ByShape.mark68, ByShape.mark123, ByShape.template99, [
       (EN.Certificate.SharedKeys.v28306,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove197),
       (EN.Certificate.SharedKeys.v38348,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove780)]⟩,
     ⟨(blockIndex 68), (blockIndex 124), ByShape.mark68, ByShape.mark124, ByShape.template100, [
       (EN.Certificate.SharedKeys.v31356,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove199),
       (EN.Certificate.SharedKeys.v38916,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove782)]⟩,
     ⟨(blockIndex 68), (blockIndex 125), ByShape.mark68, ByShape.mark125, ByShape.template100, [
       (EN.Certificate.SharedKeys.v31370,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove199),
       (EN.Certificate.SharedKeys.v38934,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove782)]⟩,
     ⟨(blockIndex 68), (blockIndex 126), ByShape.mark68, ByShape.mark126, ByShape.template100, [
       (EN.Certificate.SharedKeys.v31373,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove199),
       (EN.Certificate.SharedKeys.v38941,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove782)]⟩,
     ⟨(blockIndex 68), (blockIndex 127), ByShape.mark68, ByShape.mark127, ByShape.template100, [
       (EN.Certificate.SharedKeys.v31370,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove200),
       (EN.Certificate.SharedKeys.v38925,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove782)]⟩,
     ⟨(blockIndex 68), (blockIndex 128), ByShape.mark68, ByShape.mark128, ByShape.template100, [
       (EN.Certificate.SharedKeys.v31354,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove201),
       (EN.Certificate.SharedKeys.v38928,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove783)]⟩,
     ⟨(blockIndex 68), (blockIndex 129), ByShape.mark68, ByShape.mark129, ByShape.template100, [
       (EN.Certificate.SharedKeys.v31361,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove201),
       (EN.Certificate.SharedKeys.v38944,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove783)]⟩,
     ⟨(blockIndex 68), (blockIndex 130), ByShape.mark68, ByShape.mark130, ByShape.template100, [
       (EN.Certificate.SharedKeys.v31367,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove201),
       (EN.Certificate.SharedKeys.v38949,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove782)]⟩,
     ⟨(blockIndex 68), (blockIndex 131), ByShape.mark68, ByShape.mark131, ByShape.template100, [
       (EN.Certificate.SharedKeys.v31367,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove202),
       (EN.Certificate.SharedKeys.v38946,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove782)]⟩,
     ⟨(blockIndex 68), (blockIndex 132), ByShape.mark68, ByShape.mark132, ByShape.template100, [
       (EN.Certificate.SharedKeys.v31374,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove201),
       (EN.Certificate.SharedKeys.v38951,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove783)]⟩,
     ⟨(blockIndex 68), (blockIndex 133), ByShape.mark68, ByShape.mark133, ByShape.template101, [
       (EN.Certificate.SharedKeys.v28605,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove209),
       (EN.Certificate.SharedKeys.v38403,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove794)]⟩,
     ⟨(blockIndex 68), (blockIndex 134), ByShape.mark68, ByShape.mark134, ByShape.template101, [
       (EN.Certificate.SharedKeys.v28645,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove209),
       (EN.Certificate.SharedKeys.v38432,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove794)]⟩,
     ⟨(blockIndex 68), (blockIndex 135), ByShape.mark68, ByShape.mark135, ByShape.template101, [
       (EN.Certificate.SharedKeys.v28646,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove209),
       (EN.Certificate.SharedKeys.v38436,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove794)]⟩,
     ⟨(blockIndex 68), (blockIndex 136), ByShape.mark68, ByShape.mark136, ByShape.template101, [
       (EN.Certificate.SharedKeys.v28595,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove209),
       (EN.Certificate.SharedKeys.v38412,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove794)]⟩,
     ⟨(blockIndex 68), (blockIndex 137), ByShape.mark68, ByShape.mark137, ByShape.template101, [
       (EN.Certificate.SharedKeys.v28622,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove209),
       (EN.Certificate.SharedKeys.v38427,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove794)]⟩,
     ⟨(blockIndex 68), (blockIndex 138), ByShape.mark68, ByShape.mark138, ByShape.template101, [
       (EN.Certificate.SharedKeys.v28614,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove209),
       (EN.Certificate.SharedKeys.v38414,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove795)]⟩,
     ⟨(blockIndex 68), (blockIndex 139), ByShape.mark68, ByShape.mark139, ByShape.template101, [
       (EN.Certificate.SharedKeys.v28635,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove209),
       (EN.Certificate.SharedKeys.v38441,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove794)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives12800
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives12832


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 68), (blockIndex 140), ByShape.mark68, ByShape.mark140, ByShape.template101, [
      (EN.Certificate.SharedKeys.v28640,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove209),
      (EN.Certificate.SharedKeys.v38439,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove794)]⟩,
     ⟨(blockIndex 68), (blockIndex 141), ByShape.mark68, ByShape.mark141, ByShape.template101, [
       (EN.Certificate.SharedKeys.v28647,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove209),
       (EN.Certificate.SharedKeys.v38443,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove795)]⟩,
     ⟨(blockIndex 68), (blockIndex 142), ByShape.mark68, ByShape.mark142, ByShape.template102, [
       (EN.Certificate.SharedKeys.v31483,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove211),
       (EN.Certificate.SharedKeys.v39044,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove798)]⟩,
     ⟨(blockIndex 68), (blockIndex 143), ByShape.mark68, ByShape.mark143, ByShape.template102, [
       (EN.Certificate.SharedKeys.v31510,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove211),
       (EN.Certificate.SharedKeys.v39101,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove798)]⟩,
     ⟨(blockIndex 68), (blockIndex 144), ByShape.mark68, ByShape.mark144, ByShape.template102, [
       (EN.Certificate.SharedKeys.v31513,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove211),
       (EN.Certificate.SharedKeys.v39107,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove798)]⟩,
     ⟨(blockIndex 68), (blockIndex 145), ByShape.mark68, ByShape.mark145, ByShape.template102, [
       (EN.Certificate.SharedKeys.v31505,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove211),
       (EN.Certificate.SharedKeys.v39094,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove798)]⟩,
     ⟨(blockIndex 68), (blockIndex 146), ByShape.mark68, ByShape.mark146, ByShape.template102, [
       (EN.Certificate.SharedKeys.v31480,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove212),
       (EN.Certificate.SharedKeys.v39067,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove798)]⟩,
     ⟨(blockIndex 68), (blockIndex 147), ByShape.mark68, ByShape.mark147, ByShape.template102, [
       (EN.Certificate.SharedKeys.v31495,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove212),
       (EN.Certificate.SharedKeys.v39086,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove798)]⟩,
     ⟨(blockIndex 68), (blockIndex 148), ByShape.mark68, ByShape.mark148, ByShape.template102, [
       (EN.Certificate.SharedKeys.v31489,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove212),
       (EN.Certificate.SharedKeys.v39056,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove798)]⟩,
     ⟨(blockIndex 68), (blockIndex 149), ByShape.mark68, ByShape.mark149, ByShape.template102, [
       (EN.Certificate.SharedKeys.v31508,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove212),
       (EN.Certificate.SharedKeys.v39121,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove798)]⟩,
     ⟨(blockIndex 68), (blockIndex 150), ByShape.mark68, ByShape.mark150, ByShape.template102, [
       (EN.Certificate.SharedKeys.v31502,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove212),
       (EN.Certificate.SharedKeys.v39112,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove798)]⟩,
     ⟨(blockIndex 68), (blockIndex 151), ByShape.mark68, ByShape.mark151, ByShape.template102, [
       (EN.Certificate.SharedKeys.v31514,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove212),
       (EN.Certificate.SharedKeys.v39116,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove798)]⟩,
     ⟨(blockIndex 68), (blockIndex 152), ByShape.mark68, ByShape.mark152, ByShape.template103, [
       (EN.Certificate.SharedKeys.v09660,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove11)]⟩,
     ⟨(blockIndex 68), (blockIndex 153), ByShape.mark68, ByShape.mark153, ByShape.template104, [
       (EN.Certificate.SharedKeys.v25774,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove264),
       (EN.Certificate.SharedKeys.v37041,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove861)]⟩,
     ⟨(blockIndex 68), (blockIndex 154), ByShape.mark68, ByShape.mark154, ByShape.template103, [
       (EN.Certificate.SharedKeys.v09726,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove11)]⟩,
     ⟨(blockIndex 68), (blockIndex 155), ByShape.mark68, ByShape.mark155, ByShape.template104, [
       (EN.Certificate.SharedKeys.v25776,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove264),
       (EN.Certificate.SharedKeys.v37042,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove861)]⟩,
     ⟨(blockIndex 68), (blockIndex 156), ByShape.mark68, ByShape.mark156, ByShape.template103, [
       (EN.Certificate.SharedKeys.v09740,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove11)]⟩,
     ⟨(blockIndex 68), (blockIndex 157), ByShape.mark68, ByShape.mark157, ByShape.template104, [
       (EN.Certificate.SharedKeys.v25751,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove264),
       (EN.Certificate.SharedKeys.v37040,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove860)]⟩,
     ⟨(blockIndex 68), (blockIndex 158), ByShape.mark68, ByShape.mark158, ByShape.template103, [
       (EN.Certificate.SharedKeys.v09647,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove12)]⟩,
     ⟨(blockIndex 68), (blockIndex 159), ByShape.mark68, ByShape.mark159, ByShape.template104, [
       (EN.Certificate.SharedKeys.v25764,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove264),
       (EN.Certificate.SharedKeys.v37038,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove861)]⟩,
     ⟨(blockIndex 68), (blockIndex 160), ByShape.mark68, ByShape.mark160, ByShape.template103, [
       (EN.Certificate.SharedKeys.v09687,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove12)]⟩,
     ⟨(blockIndex 68), (blockIndex 161), ByShape.mark68, ByShape.mark161, ByShape.template104, [
       (EN.Certificate.SharedKeys.v25743,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove264),
       (EN.Certificate.SharedKeys.v37041,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove862)]⟩,
     ⟨(blockIndex 68), (blockIndex 162), ByShape.mark68, ByShape.mark162, ByShape.template103, [
       (EN.Certificate.SharedKeys.v09715,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove12)]⟩,
     ⟨(blockIndex 68), (blockIndex 163), ByShape.mark68, ByShape.mark163, ByShape.template104, [
       (EN.Certificate.SharedKeys.v25769,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove264),
       (EN.Certificate.SharedKeys.v37039,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove861)]⟩,
     ⟨(blockIndex 68), (blockIndex 164), ByShape.mark68, ByShape.mark164, ByShape.template104, [
       (EN.Certificate.SharedKeys.v25758,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove264),
       (EN.Certificate.SharedKeys.v37042,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove862)]⟩,
     ⟨(blockIndex 68), (blockIndex 165), ByShape.mark68, ByShape.mark165, ByShape.template105, [
       (EN.Certificate.SharedKeys.v28326,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove266),
       (EN.Certificate.SharedKeys.v37255,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove866)]⟩,
     ⟨(blockIndex 68), (blockIndex 166), ByShape.mark68, ByShape.mark166, ByShape.template105, [
       (EN.Certificate.SharedKeys.v28341,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove266),
       (EN.Certificate.SharedKeys.v37282,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove866)]⟩,
     ⟨(blockIndex 68), (blockIndex 167), ByShape.mark68, ByShape.mark167, ByShape.template105, [
       (EN.Certificate.SharedKeys.v28317,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove266),
       (EN.Certificate.SharedKeys.v37274,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove866)]⟩,
     ⟨(blockIndex 68), (blockIndex 168), ByShape.mark68, ByShape.mark168, ByShape.template105, [
       (EN.Certificate.SharedKeys.v28334,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove266),
       (EN.Certificate.SharedKeys.v37265,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove866)]⟩,
     ⟨(blockIndex 68), (blockIndex 169), ByShape.mark68, ByShape.mark169, ByShape.template105, [
       (EN.Certificate.SharedKeys.v28347,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove266),
       (EN.Certificate.SharedKeys.v37289,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove866)]⟩,
     ⟨(blockIndex 68), (blockIndex 170), ByShape.mark68, ByShape.mark170, ByShape.template105, [
       (EN.Certificate.SharedKeys.v28354,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove266),
       (EN.Certificate.SharedKeys.v37298,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove866)]⟩,
     ⟨(blockIndex 68), (blockIndex 171), ByShape.mark68, ByShape.mark171, ByShape.template105, [
       (EN.Certificate.SharedKeys.v28353,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove266),
       (EN.Certificate.SharedKeys.v37296,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove866)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives12832
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives12864


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 68), (blockIndex 172), ByShape.mark68, ByShape.mark172, ByShape.template105, [
      (EN.Certificate.SharedKeys.v28355,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove266),
      (EN.Certificate.SharedKeys.v37300,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove866)]⟩,
     ⟨(blockIndex 68), (blockIndex 173), ByShape.mark68, ByShape.mark173, ByShape.template110, [
       (EN.Certificate.SharedKeys.v27578,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v38800,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove875)]⟩,
     ⟨(blockIndex 68), (blockIndex 174), ByShape.mark68, ByShape.mark174, ByShape.template110, [
       (EN.Certificate.SharedKeys.v27603,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v38810,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove876)]⟩,
     ⟨(blockIndex 68), (blockIndex 175), ByShape.mark68, ByShape.mark175, ByShape.template110, [
       (EN.Certificate.SharedKeys.v27601,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v38809,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove875)]⟩,
     ⟨(blockIndex 68), (blockIndex 176), ByShape.mark68, ByShape.mark176, ByShape.template110, [
       (EN.Certificate.SharedKeys.v27561,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v38797,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove876)]⟩,
     ⟨(blockIndex 68), (blockIndex 177), ByShape.mark68, ByShape.mark177, ByShape.template110, [
       (EN.Certificate.SharedKeys.v27570,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v38812,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove876)]⟩,
     ⟨(blockIndex 68), (blockIndex 178), ByShape.mark68, ByShape.mark178, ByShape.template110, [
       (EN.Certificate.SharedKeys.v27585,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v38811,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove876)]⟩,
     ⟨(blockIndex 68), (blockIndex 179), ByShape.mark68, ByShape.mark179, ByShape.template110, [
       (EN.Certificate.SharedKeys.v27596,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v38808,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove876)]⟩,
     ⟨(blockIndex 68), (blockIndex 180), ByShape.mark68, ByShape.mark180, ByShape.template110, [
       (EN.Certificate.SharedKeys.v27602,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove277),
       (EN.Certificate.SharedKeys.v38814,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove876)]⟩,
     ⟨(blockIndex 68), (blockIndex 181), ByShape.mark68, ByShape.mark181, ByShape.template111, [
       (EN.Certificate.SharedKeys.v31668,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove279),
       (EN.Certificate.SharedKeys.v38959,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove878)]⟩,
     ⟨(blockIndex 68), (blockIndex 182), ByShape.mark68, ByShape.mark182, ByShape.template111, [
       (EN.Certificate.SharedKeys.v31672,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove279),
       (EN.Certificate.SharedKeys.v38989,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove878)]⟩,
     ⟨(blockIndex 68), (blockIndex 183), ByShape.mark68, ByShape.mark183, ByShape.template111, [
       (EN.Certificate.SharedKeys.v31671,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove279),
       (EN.Certificate.SharedKeys.v38980,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove878)]⟩,
     ⟨(blockIndex 68), (blockIndex 184), ByShape.mark68, ByShape.mark184, ByShape.template111, [
       (EN.Certificate.SharedKeys.v31671,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove280),
       (EN.Certificate.SharedKeys.v38970,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove878)]⟩,
     ⟨(blockIndex 68), (blockIndex 185), ByShape.mark68, ByShape.mark185, ByShape.template111, [
       (EN.Certificate.SharedKeys.v31652,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove279),
       (EN.Certificate.SharedKeys.v38997,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove878)]⟩,
     ⟨(blockIndex 68), (blockIndex 186), ByShape.mark68, ByShape.mark186, ByShape.template111, [
       (EN.Certificate.SharedKeys.v31669,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove279),
       (EN.Certificate.SharedKeys.v39008,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove878)]⟩,
     ⟨(blockIndex 68), (blockIndex 187), ByShape.mark68, ByShape.mark187, ByShape.template111, [
       (EN.Certificate.SharedKeys.v31669,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove280),
       (EN.Certificate.SharedKeys.v39006,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove878)]⟩,
     ⟨(blockIndex 68), (blockIndex 188), ByShape.mark68, ByShape.mark188, ByShape.template111, [
       (EN.Certificate.SharedKeys.v31660,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove279),
       (EN.Certificate.SharedKeys.v39005,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove878)]⟩,
     ⟨(blockIndex 68), (blockIndex 189), ByShape.mark68, ByShape.mark189, ByShape.template111, [
       (EN.Certificate.SharedKeys.v31673,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove279),
       (EN.Certificate.SharedKeys.v39010,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove878)]⟩,
     ⟨(blockIndex 68), (blockIndex 190), ByShape.mark68, ByShape.mark190, ByShape.template112, [
       (EN.Certificate.SharedKeys.v27319,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove303),
       (EN.Certificate.SharedKeys.v37273,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove902)]⟩,
     ⟨(blockIndex 68), (blockIndex 191), ByShape.mark68, ByShape.mark191, ByShape.template112, [
       (EN.Certificate.SharedKeys.v27322,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove303),
       (EN.Certificate.SharedKeys.v37275,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove902)]⟩,
     ⟨(blockIndex 68), (blockIndex 192), ByShape.mark68, ByShape.mark192, ByShape.template112, [
       (EN.Certificate.SharedKeys.v27321,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove303),
       (EN.Certificate.SharedKeys.v37274,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove902)]⟩,
     ⟨(blockIndex 68), (blockIndex 193), ByShape.mark68, ByShape.mark193, ByShape.template112, [
       (EN.Certificate.SharedKeys.v27304,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove303),
       (EN.Certificate.SharedKeys.v37252,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove902)]⟩,
     ⟨(blockIndex 68), (blockIndex 194), ByShape.mark68, ByShape.mark194, ByShape.template112, [
       (EN.Certificate.SharedKeys.v27319,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove304),
       (EN.Certificate.SharedKeys.v37276,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove902)]⟩,
     ⟨(blockIndex 68), (blockIndex 195), ByShape.mark68, ByShape.mark195, ByShape.template112, [
       (EN.Certificate.SharedKeys.v27311,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove304),
       (EN.Certificate.SharedKeys.v37272,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove902)]⟩,
     ⟨(blockIndex 68), (blockIndex 196), ByShape.mark68, ByShape.mark196, ByShape.template112, [
       (EN.Certificate.SharedKeys.v27311,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove303),
       (EN.Certificate.SharedKeys.v37262,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove902)]⟩,
     ⟨(blockIndex 68), (blockIndex 197), ByShape.mark68, ByShape.mark197, ByShape.template112, [
       (EN.Certificate.SharedKeys.v27322,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove304),
       (EN.Certificate.SharedKeys.v37278,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove902)]⟩,
     ⟨(blockIndex 68), (blockIndex 198), ByShape.mark68, ByShape.mark198, ByShape.template113, [
       (EN.Certificate.SharedKeys.v29226,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v37551,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove905)]⟩,
     ⟨(blockIndex 68), (blockIndex 199), ByShape.mark68, ByShape.mark199, ByShape.template113, [
       (EN.Certificate.SharedKeys.v29229,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v37560,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove907)]⟩,
     ⟨(blockIndex 68), (blockIndex 200), ByShape.mark68, ByShape.mark200, ByShape.template113, [
       (EN.Certificate.SharedKeys.v29227,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v37559,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove905)]⟩,
     ⟨(blockIndex 68), (blockIndex 201), ByShape.mark68, ByShape.mark201, ByShape.template113, [
       (EN.Certificate.SharedKeys.v29228,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v37551,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove906)]⟩,
     ⟨(blockIndex 68), (blockIndex 202), ByShape.mark68, ByShape.mark202, ByShape.template113, [
       (EN.Certificate.SharedKeys.v29205,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v37547,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove907)]⟩,
     ⟨(blockIndex 68), (blockIndex 203), ByShape.mark68, ByShape.mark203, ByShape.template113, [
       (EN.Certificate.SharedKeys.v29230,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v37561,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove907)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives12864
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives12896


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 68), (blockIndex 204), ByShape.mark68, ByShape.mark204, ByShape.template113, [
      (EN.Certificate.SharedKeys.v29225,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove306),
      (EN.Certificate.SharedKeys.v37558,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove907)]⟩,
     ⟨(blockIndex 68), (blockIndex 205), ByShape.mark68, ByShape.mark205, ByShape.template113, [
       (EN.Certificate.SharedKeys.v29215,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v37547,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove908)]⟩,
     ⟨(blockIndex 68), (blockIndex 206), ByShape.mark68, ByShape.mark206, ByShape.template113, [
       (EN.Certificate.SharedKeys.v29232,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove306),
       (EN.Certificate.SharedKeys.v37561,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove908)]⟩,
     ⟨(blockIndex 68), (blockIndex 207), ByShape.mark68, ByShape.mark207, ByShape.template114, [
       (EN.Certificate.SharedKeys.v29168,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove319),
       (EN.Certificate.SharedKeys.v38979,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove915)]⟩,
     ⟨(blockIndex 68), (blockIndex 208), ByShape.mark68, ByShape.mark208, ByShape.template114, [
       (EN.Certificate.SharedKeys.v29173,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove319),
       (EN.Certificate.SharedKeys.v38981,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove915)]⟩,
     ⟨(blockIndex 68), (blockIndex 209), ByShape.mark68, ByShape.mark209, ByShape.template114, [
       (EN.Certificate.SharedKeys.v29172,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove319),
       (EN.Certificate.SharedKeys.v38980,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove915)]⟩,
     ⟨(blockIndex 68), (blockIndex 210), ByShape.mark68, ByShape.mark210, ByShape.template114, [
       (EN.Certificate.SharedKeys.v29140,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove319),
       (EN.Certificate.SharedKeys.v38956,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove915)]⟩,
     ⟨(blockIndex 68), (blockIndex 211), ByShape.mark68, ByShape.mark211, ByShape.template114, [
       (EN.Certificate.SharedKeys.v29169,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove319),
       (EN.Certificate.SharedKeys.v38983,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove915)]⟩,
     ⟨(blockIndex 68), (blockIndex 212), ByShape.mark68, ByShape.mark212, ByShape.template114, [
       (EN.Certificate.SharedKeys.v29170,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove319),
       (EN.Certificate.SharedKeys.v38982,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove915)]⟩,
     ⟨(blockIndex 68), (blockIndex 213), ByShape.mark68, ByShape.mark213, ByShape.template114, [
       (EN.Certificate.SharedKeys.v29159,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove319),
       (EN.Certificate.SharedKeys.v38978,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove915)]⟩,
     ⟨(blockIndex 68), (blockIndex 214), ByShape.mark68, ByShape.mark214, ByShape.template114, [
       (EN.Certificate.SharedKeys.v29150,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove319),
       (EN.Certificate.SharedKeys.v38967,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove915)]⟩,
     ⟨(blockIndex 68), (blockIndex 215), ByShape.mark68, ByShape.mark215, ByShape.template114, [
       (EN.Certificate.SharedKeys.v29174,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove319),
       (EN.Certificate.SharedKeys.v38985,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove915)]⟩,
     ⟨(blockIndex 68), (blockIndex 216), ByShape.mark68, ByShape.mark216, ByShape.template115, [
       (EN.Certificate.SharedKeys.v31803,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove322),
       (EN.Certificate.SharedKeys.v39830,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove917)]⟩,
     ⟨(blockIndex 68), (blockIndex 217), ByShape.mark68, ByShape.mark217, ByShape.template115, [
       (EN.Certificate.SharedKeys.v31809,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove322),
       (EN.Certificate.SharedKeys.v39840,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove919)]⟩,
     ⟨(blockIndex 68), (blockIndex 218), ByShape.mark68, ByShape.mark218, ByShape.template115, [
       (EN.Certificate.SharedKeys.v31808,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove322),
       (EN.Certificate.SharedKeys.v39839,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove917)]⟩,
     ⟨(blockIndex 68), (blockIndex 219), ByShape.mark68, ByShape.mark219, ByShape.template115, [
       (EN.Certificate.SharedKeys.v31807,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove322),
       (EN.Certificate.SharedKeys.v39830,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove918)]⟩,
     ⟨(blockIndex 68), (blockIndex 220), ByShape.mark68, ByShape.mark220, ByShape.template115, [
       (EN.Certificate.SharedKeys.v31772,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove322),
       (EN.Certificate.SharedKeys.v39826,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove919)]⟩,
     ⟨(blockIndex 68), (blockIndex 221), ByShape.mark68, ByShape.mark221, ByShape.template115, [
       (EN.Certificate.SharedKeys.v31805,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove322),
       (EN.Certificate.SharedKeys.v39842,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove919)]⟩,
     ⟨(blockIndex 68), (blockIndex 222), ByShape.mark68, ByShape.mark222, ByShape.template115, [
       (EN.Certificate.SharedKeys.v31804,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove322),
       (EN.Certificate.SharedKeys.v39841,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove919)]⟩,
     ⟨(blockIndex 68), (blockIndex 223), ByShape.mark68, ByShape.mark223, ByShape.template115, [
       (EN.Certificate.SharedKeys.v31793,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove322),
       (EN.Certificate.SharedKeys.v39838,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove919)]⟩,
     ⟨(blockIndex 68), (blockIndex 224), ByShape.mark68, ByShape.mark224, ByShape.template115, [
       (EN.Certificate.SharedKeys.v31783,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove322),
       (EN.Certificate.SharedKeys.v39826,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove920)]⟩,
     ⟨(blockIndex 68), (blockIndex 225), ByShape.mark68, ByShape.mark225, ByShape.template115, [
       (EN.Certificate.SharedKeys.v31810,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove322),
       (EN.Certificate.SharedKeys.v39842,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove920)]⟩,
     ⟨(blockIndex 68), (blockIndex 226), ByShape.mark68, ByShape.mark226, ByShape.template116, [
       (EN.Certificate.SharedKeys.v32640,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove391),
       (EN.Certificate.SharedKeys.v41140,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove994)]⟩,
     ⟨(blockIndex 68), (blockIndex 227), ByShape.mark68, ByShape.mark227, ByShape.template116, [
       (EN.Certificate.SharedKeys.v32605,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove391),
       (EN.Certificate.SharedKeys.v41132,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove996)]⟩,
     ⟨(blockIndex 68), (blockIndex 228), ByShape.mark68, ByShape.mark228, ByShape.template116, [
       (EN.Certificate.SharedKeys.v32626,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove391),
       (EN.Certificate.SharedKeys.v41142,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove994)]⟩,
     ⟨(blockIndex 68), (blockIndex 229), ByShape.mark68, ByShape.mark229, ByShape.template116, [
       (EN.Certificate.SharedKeys.v32635,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove391),
       (EN.Certificate.SharedKeys.v41139,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove995)]⟩,
     ⟨(blockIndex 68), (blockIndex 230), ByShape.mark68, ByShape.mark230, ByShape.template116, [
       (EN.Certificate.SharedKeys.v32620,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove391),
       (EN.Certificate.SharedKeys.v41140,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove997)]⟩,
     ⟨(blockIndex 68), (blockIndex 231), ByShape.mark68, ByShape.mark231, ByShape.template116, [
       (EN.Certificate.SharedKeys.v32596,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove391),
       (EN.Certificate.SharedKeys.v41134,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove997)]⟩,
     ⟨(blockIndex 68), (blockIndex 232), ByShape.mark68, ByShape.mark232, ByShape.template116, [
       (EN.Certificate.SharedKeys.v32613,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove391),
       (EN.Certificate.SharedKeys.v41124,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove995)]⟩,
     ⟨(blockIndex 68), (blockIndex 233), ByShape.mark68, ByShape.mark233, ByShape.template116, [
       (EN.Certificate.SharedKeys.v32631,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove391),
       (EN.Certificate.SharedKeys.v41132,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove995)]⟩,
     ⟨(blockIndex 68), (blockIndex 234), ByShape.mark68, ByShape.mark234, ByShape.template117, [
       (EN.Certificate.SharedKeys.v38302,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove393),
       (EN.Certificate.SharedKeys.v41235,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1000)]⟩,
     ⟨(blockIndex 68), (blockIndex 235), ByShape.mark68, ByShape.mark235, ByShape.template117, [
       (EN.Certificate.SharedKeys.v38334,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove393),
       (EN.Certificate.SharedKeys.v41257,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1000)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives12896
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives12928


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 68), (blockIndex 236), ByShape.mark68, ByShape.mark236, ByShape.template117, [
      (EN.Certificate.SharedKeys.v38335,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove393),
      (EN.Certificate.SharedKeys.v41260,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1000)]⟩,
     ⟨(blockIndex 68), (blockIndex 237), ByShape.mark68, ByShape.mark237, ByShape.template117, [
       (EN.Certificate.SharedKeys.v38333,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove393),
       (EN.Certificate.SharedKeys.v41197,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1000)]⟩,
     ⟨(blockIndex 68), (blockIndex 238), ByShape.mark68, ByShape.mark238, ByShape.template117, [
       (EN.Certificate.SharedKeys.v38292,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove393),
       (EN.Certificate.SharedKeys.v41242,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1000)]⟩,
     ⟨(blockIndex 68), (blockIndex 239), ByShape.mark68, ByShape.mark239, ByShape.template117, [
       (EN.Certificate.SharedKeys.v38311,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove393),
       (EN.Certificate.SharedKeys.v41253,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1000)]⟩,
     ⟨(blockIndex 68), (blockIndex 240), ByShape.mark68, ByShape.mark240, ByShape.template117, [
       (EN.Certificate.SharedKeys.v38326,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove393),
       (EN.Certificate.SharedKeys.v41262,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1000)]⟩,
     ⟨(blockIndex 68), (blockIndex 241), ByShape.mark68, ByShape.mark241, ByShape.template117, [
       (EN.Certificate.SharedKeys.v38336,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove393),
       (EN.Certificate.SharedKeys.v41208,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1000)]⟩,
     ⟨(blockIndex 68), (blockIndex 242), ByShape.mark68, ByShape.mark242, ByShape.template117, [
       (EN.Certificate.SharedKeys.v38337,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove393),
       (EN.Certificate.SharedKeys.v41227,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1000)]⟩,
     ⟨(blockIndex 68), (blockIndex 243), ByShape.mark68, ByShape.mark243, ByShape.template118, [
       (EN.Certificate.SharedKeys.v35073,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove401),
       (EN.Certificate.SharedKeys.v41173,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1012)]⟩,
     ⟨(blockIndex 68), (blockIndex 244), ByShape.mark68, ByShape.mark244, ByShape.template118, [
       (EN.Certificate.SharedKeys.v35082,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove401),
       (EN.Certificate.SharedKeys.v41183,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1012)]⟩,
     ⟨(blockIndex 68), (blockIndex 245), ByShape.mark68, ByShape.mark245, ByShape.template118, [
       (EN.Certificate.SharedKeys.v35085,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove401),
       (EN.Certificate.SharedKeys.v41185,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1012)]⟩,
     ⟨(blockIndex 68), (blockIndex 246), ByShape.mark68, ByShape.mark246, ByShape.template118, [
       (EN.Certificate.SharedKeys.v35059,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove401),
       (EN.Certificate.SharedKeys.v41171,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1013)]⟩,
     ⟨(blockIndex 68), (blockIndex 247), ByShape.mark68, ByShape.mark247, ByShape.template118, [
       (EN.Certificate.SharedKeys.v35052,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove401),
       (EN.Certificate.SharedKeys.v41177,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1013)]⟩,
     ⟨(blockIndex 68), (blockIndex 248), ByShape.mark68, ByShape.mark248, ByShape.template118, [
       (EN.Certificate.SharedKeys.v35073,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove402),
       (EN.Certificate.SharedKeys.v41149,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1013)]⟩,
     ⟨(blockIndex 68), (blockIndex 249), ByShape.mark68, ByShape.mark249, ByShape.template118, [
       (EN.Certificate.SharedKeys.v35077,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove401),
       (EN.Certificate.SharedKeys.v41181,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1013)]⟩,
     ⟨(blockIndex 68), (blockIndex 250), ByShape.mark68, ByShape.mark250, ByShape.template118, [
       (EN.Certificate.SharedKeys.v35082,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove402),
       (EN.Certificate.SharedKeys.v41155,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1013)]⟩,
     ⟨(blockIndex 68), (blockIndex 251), ByShape.mark68, ByShape.mark251, ByShape.template118, [
       (EN.Certificate.SharedKeys.v35085,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove402),
       (EN.Certificate.SharedKeys.v41163,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1013)]⟩,
     ⟨(blockIndex 68), (blockIndex 252), ByShape.mark68, ByShape.mark252, ByShape.template119, [
       (EN.Certificate.SharedKeys.v38409,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove405),
       (EN.Certificate.SharedKeys.v41326,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1016)]⟩,
     ⟨(blockIndex 68), (blockIndex 253), ByShape.mark68, ByShape.mark253, ByShape.template119, [
       (EN.Certificate.SharedKeys.v38435,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove405),
       (EN.Certificate.SharedKeys.v41348,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1016)]⟩,
     ⟨(blockIndex 68), (blockIndex 254), ByShape.mark68, ByShape.mark254, ByShape.template119, [
       (EN.Certificate.SharedKeys.v38436,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove405),
       (EN.Certificate.SharedKeys.v41351,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1016)]⟩,
     ⟨(blockIndex 68), (blockIndex 255), ByShape.mark68, ByShape.mark255, ByShape.template119, [
       (EN.Certificate.SharedKeys.v38434,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove405),
       (EN.Certificate.SharedKeys.v41288,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1016)]⟩,
     ⟨(blockIndex 68), (blockIndex 256), ByShape.mark68, ByShape.mark256, ByShape.template119, [
       (EN.Certificate.SharedKeys.v38400,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove405),
       (EN.Certificate.SharedKeys.v41333,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1016)]⟩,
     ⟨(blockIndex 68), (blockIndex 257), ByShape.mark68, ByShape.mark257, ByShape.template119, [
       (EN.Certificate.SharedKeys.v38418,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove405),
       (EN.Certificate.SharedKeys.v41344,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1016)]⟩,
     ⟨(blockIndex 68), (blockIndex 258), ByShape.mark68, ByShape.mark258, ByShape.template119, [
       (EN.Certificate.SharedKeys.v38409,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove406),
       (EN.Certificate.SharedKeys.v41276,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1016)]⟩,
     ⟨(blockIndex 68), (blockIndex 259), ByShape.mark68, ByShape.mark259, ByShape.template119, [
       (EN.Certificate.SharedKeys.v38429,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove405),
       (EN.Certificate.SharedKeys.v41353,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1016)]⟩,
     ⟨(blockIndex 68), (blockIndex 260), ByShape.mark68, ByShape.mark260, ByShape.template119, [
       (EN.Certificate.SharedKeys.v38435,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove406),
       (EN.Certificate.SharedKeys.v41299,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1016)]⟩,
     ⟨(blockIndex 68), (blockIndex 261), ByShape.mark68, ByShape.mark261, ByShape.template119, [
       (EN.Certificate.SharedKeys.v38436,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove406),
       (EN.Certificate.SharedKeys.v41318,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1016)]⟩,
     ⟨(blockIndex 68), (blockIndex 262), ByShape.mark68, ByShape.mark262, ByShape.template120, [
       (EN.Certificate.SharedKeys.v37235,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove426),
       (EN.Certificate.SharedKeys.v41240,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1046)]⟩,
     ⟨(blockIndex 68), (blockIndex 263), ByShape.mark68, ByShape.mark263, ByShape.template120, [
       (EN.Certificate.SharedKeys.v37243,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove425),
       (EN.Certificate.SharedKeys.v41259,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1046)]⟩,
     ⟨(blockIndex 68), (blockIndex 264), ByShape.mark68, ByShape.mark264, ByShape.template120, [
       (EN.Certificate.SharedKeys.v37242,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove427),
       (EN.Certificate.SharedKeys.v41260,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1046)]⟩,
     ⟨(blockIndex 68), (blockIndex 265), ByShape.mark68, ByShape.mark265, ByShape.template120, [
       (EN.Certificate.SharedKeys.v37227,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove427),
       (EN.Certificate.SharedKeys.v41233,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1046)]⟩,
     ⟨(blockIndex 68), (blockIndex 266), ByShape.mark68, ByShape.mark266, ByShape.template120, [
       (EN.Certificate.SharedKeys.v37235,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove428),
       (EN.Certificate.SharedKeys.v41246,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1046)]⟩,
     ⟨(blockIndex 68), (blockIndex 267), ByShape.mark68, ByShape.mark267, ByShape.template120, [
       (EN.Certificate.SharedKeys.v37232,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove427),
       (EN.Certificate.SharedKeys.v41255,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1046)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives12928
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives12960


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 68), (blockIndex 268), ByShape.mark68, ByShape.mark268, ByShape.template120, [
      (EN.Certificate.SharedKeys.v37232,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove425),
      (EN.Certificate.SharedKeys.v41195,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1046)]⟩,
     ⟨(blockIndex 68), (blockIndex 269), ByShape.mark68, ByShape.mark269, ByShape.template120, [
       (EN.Certificate.SharedKeys.v37244,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove427),
       (EN.Certificate.SharedKeys.v41206,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1046)]⟩,
     ⟨(blockIndex 68), (blockIndex 270), ByShape.mark68, ByShape.mark270, ByShape.template120, [
       (EN.Certificate.SharedKeys.v37243,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove427),
       (EN.Certificate.SharedKeys.v41216,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1046)]⟩,
     ⟨(blockIndex 68), (blockIndex 271), ByShape.mark68, ByShape.mark271, ByShape.template121, [
       (EN.Certificate.SharedKeys.v38923,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove431),
       (EN.Certificate.SharedKeys.v41391,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1049)]⟩,
     ⟨(blockIndex 68), (blockIndex 272), ByShape.mark68, ByShape.mark272, ByShape.template121, [
       (EN.Certificate.SharedKeys.v38942,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove430),
       (EN.Certificate.SharedKeys.v41401,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1049)]⟩,
     ⟨(blockIndex 68), (blockIndex 273), ByShape.mark68, ByShape.mark273, ByShape.template121, [
       (EN.Certificate.SharedKeys.v38941,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove430),
       (EN.Certificate.SharedKeys.v41403,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1049)]⟩,
     ⟨(blockIndex 68), (blockIndex 274), ByShape.mark68, ByShape.mark274, ByShape.template121, [
       (EN.Certificate.SharedKeys.v38940,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove430),
       (EN.Certificate.SharedKeys.v41367,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1049)]⟩,
     ⟨(blockIndex 68), (blockIndex 275), ByShape.mark68, ByShape.mark275, ByShape.template121, [
       (EN.Certificate.SharedKeys.v38914,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove430),
       (EN.Certificate.SharedKeys.v41389,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1050)]⟩,
     ⟨(blockIndex 68), (blockIndex 276), ByShape.mark68, ByShape.mark276, ByShape.template121, [
       (EN.Certificate.SharedKeys.v38932,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove431),
       (EN.Certificate.SharedKeys.v41395,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1050)]⟩,
     ⟨(blockIndex 68), (blockIndex 277), ByShape.mark68, ByShape.mark277, ByShape.template121, [
       (EN.Certificate.SharedKeys.v38930,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove430),
       (EN.Certificate.SharedKeys.v41399,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1050)]⟩,
     ⟨(blockIndex 68), (blockIndex 278), ByShape.mark68, ByShape.mark278, ByShape.template121, [
       (EN.Certificate.SharedKeys.v38920,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove430),
       (EN.Certificate.SharedKeys.v41365,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1050)]⟩,
     ⟨(blockIndex 68), (blockIndex 279), ByShape.mark68, ByShape.mark279, ByShape.template121, [
       (EN.Certificate.SharedKeys.v38944,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove430),
       (EN.Certificate.SharedKeys.v41373,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1050)]⟩,
     ⟨(blockIndex 68), (blockIndex 280), ByShape.mark68, ByShape.mark280, ByShape.template121, [
       (EN.Certificate.SharedKeys.v38943,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove430),
       (EN.Certificate.SharedKeys.v41381,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1050)]⟩,
     ⟨(blockIndex 68), (blockIndex 281), ByShape.mark68, ByShape.mark281, ByShape.template122, [
       (EN.Certificate.SharedKeys.v37344,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove438),
       (EN.Certificate.SharedKeys.v41331,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1059)]⟩,
     ⟨(blockIndex 68), (blockIndex 282), ByShape.mark68, ByShape.mark282, ByShape.template122, [
       (EN.Certificate.SharedKeys.v37382,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove438),
       (EN.Certificate.SharedKeys.v41350,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1059)]⟩,
     ⟨(blockIndex 68), (blockIndex 283), ByShape.mark68, ByShape.mark283, ByShape.template122, [
       (EN.Certificate.SharedKeys.v37383,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove438),
       (EN.Certificate.SharedKeys.v41351,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1059)]⟩,
     ⟨(blockIndex 68), (blockIndex 284), ByShape.mark68, ByShape.mark284, ByShape.template122, [
       (EN.Certificate.SharedKeys.v37323,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove438),
       (EN.Certificate.SharedKeys.v41324,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1059)]⟩,
     ⟨(blockIndex 68), (blockIndex 285), ByShape.mark68, ByShape.mark285, ByShape.template122, [
       (EN.Certificate.SharedKeys.v37353,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove438),
       (EN.Certificate.SharedKeys.v41337,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1059)]⟩,
     ⟨(blockIndex 68), (blockIndex 286), ByShape.mark68, ByShape.mark286, ByShape.template122, [
       (EN.Certificate.SharedKeys.v37334,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove438),
       (EN.Certificate.SharedKeys.v41274,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1059)]⟩,
     ⟨(blockIndex 68), (blockIndex 287), ByShape.mark68, ByShape.mark287, ByShape.template122, [
       (EN.Certificate.SharedKeys.v37374,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove438),
       (EN.Certificate.SharedKeys.v41346,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1059)]⟩,
     ⟨(blockIndex 68), (blockIndex 288), ByShape.mark68, ByShape.mark288, ByShape.template122, [
       (EN.Certificate.SharedKeys.v37368,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove438),
       (EN.Certificate.SharedKeys.v41286,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1059)]⟩,
     ⟨(blockIndex 68), (blockIndex 289), ByShape.mark68, ByShape.mark289, ByShape.template122, [
       (EN.Certificate.SharedKeys.v37380,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove438),
       (EN.Certificate.SharedKeys.v41297,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1059)]⟩,
     ⟨(blockIndex 68), (blockIndex 290), ByShape.mark68, ByShape.mark290, ByShape.template122, [
       (EN.Certificate.SharedKeys.v37381,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove438),
       (EN.Certificate.SharedKeys.v41307,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1059)]⟩,
     ⟨(blockIndex 68), (blockIndex 291), ByShape.mark68, ByShape.mark291, ByShape.template123, [
       (EN.Certificate.SharedKeys.v39062,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove441),
       (EN.Certificate.SharedKeys.v41448,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1061)]⟩,
     ⟨(blockIndex 68), (blockIndex 292), ByShape.mark68, ByShape.mark292, ByShape.template123, [
       (EN.Certificate.SharedKeys.v39106,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove441),
       (EN.Certificate.SharedKeys.v41458,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1061)]⟩,
     ⟨(blockIndex 68), (blockIndex 293), ByShape.mark68, ByShape.mark293, ByShape.template123, [
       (EN.Certificate.SharedKeys.v39107,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove441),
       (EN.Certificate.SharedKeys.v41460,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1061)]⟩,
     ⟨(blockIndex 68), (blockIndex 294), ByShape.mark68, ByShape.mark294, ByShape.template123, [
       (EN.Certificate.SharedKeys.v39103,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove441),
       (EN.Certificate.SharedKeys.v41424,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1061)]⟩,
     ⟨(blockIndex 68), (blockIndex 295), ByShape.mark68, ByShape.mark295, ByShape.template123, [
       (EN.Certificate.SharedKeys.v39039,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove441),
       (EN.Certificate.SharedKeys.v41446,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1062)]⟩,
     ⟨(blockIndex 68), (blockIndex 296), ByShape.mark68, ByShape.mark296, ByShape.template123, [
       (EN.Certificate.SharedKeys.v39072,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove441),
       (EN.Certificate.SharedKeys.v41452,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1062)]⟩,
     ⟨(blockIndex 68), (blockIndex 297), ByShape.mark68, ByShape.mark297, ByShape.template123, [
       (EN.Certificate.SharedKeys.v39051,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove441),
       (EN.Certificate.SharedKeys.v41411,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1062)]⟩,
     ⟨(blockIndex 68), (blockIndex 298), ByShape.mark68, ByShape.mark298, ByShape.template123, [
       (EN.Certificate.SharedKeys.v39096,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove441),
       (EN.Certificate.SharedKeys.v41456,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1062)]⟩,
     ⟨(blockIndex 68), (blockIndex 299), ByShape.mark68, ByShape.mark299, ByShape.template123, [
       (EN.Certificate.SharedKeys.v39089,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove441),
       (EN.Certificate.SharedKeys.v41422,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1062)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives12960
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives12992


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 68), (blockIndex 300), ByShape.mark68, ByShape.mark300, ByShape.template123, [
      (EN.Certificate.SharedKeys.v39104,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove441),
      (EN.Certificate.SharedKeys.v41430,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1062)]⟩,
     ⟨(blockIndex 68), (blockIndex 301), ByShape.mark68, ByShape.mark301, ByShape.template123, [
       (EN.Certificate.SharedKeys.v39105,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove441),
       (EN.Certificate.SharedKeys.v41438,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1062)]⟩,
     ⟨(blockIndex 69), (blockIndex 69), ByShape.mark69, ByShape.mark69, ByShape.template144, [
       (EN.Certificate.SharedKeys.v21300,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove125),
       (EN.Certificate.SharedKeys.v31929,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove719)]⟩,
     ⟨(blockIndex 69), (blockIndex 70), ByShape.mark69, ByShape.mark70, ByShape.template144, [
       (EN.Certificate.SharedKeys.v21302,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove125),
       (EN.Certificate.SharedKeys.v31931,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove719)]⟩,
     ⟨(blockIndex 69), (blockIndex 71), ByShape.mark69, ByShape.mark71, ByShape.template144, [
       (EN.Certificate.SharedKeys.v21303,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove125),
       (EN.Certificate.SharedKeys.v31932,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove719)]⟩,
     ⟨(blockIndex 69), (blockIndex 72), ByShape.mark69, ByShape.mark72, ByShape.template144, [
       (EN.Certificate.SharedKeys.v21301,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove126),
       (EN.Certificate.SharedKeys.v31930,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove720)]⟩,
     ⟨(blockIndex 69), (blockIndex 73), ByShape.mark69, ByShape.mark73, ByShape.template144, [
       (EN.Certificate.SharedKeys.v21304,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove125),
       (EN.Certificate.SharedKeys.v31933,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove719)]⟩,
     ⟨(blockIndex 69), (blockIndex 74), ByShape.mark69, ByShape.mark74, ByShape.template144, [
       (EN.Certificate.SharedKeys.v21306,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove125),
       (EN.Certificate.SharedKeys.v31935,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove719)]⟩,
     ⟨(blockIndex 69), (blockIndex 75), ByShape.mark69, ByShape.mark75, ByShape.template144, [
       (EN.Certificate.SharedKeys.v21305,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove126),
       (EN.Certificate.SharedKeys.v31934,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove720)]⟩,
     ⟨(blockIndex 69), (blockIndex 76), ByShape.mark69, ByShape.mark76, ByShape.template144, [
       (EN.Certificate.SharedKeys.v21308,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove125),
       (EN.Certificate.SharedKeys.v31937,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove719)]⟩,
     ⟨(blockIndex 69), (blockIndex 77), ByShape.mark69, ByShape.mark77, ByShape.template144, [
       (EN.Certificate.SharedKeys.v21307,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove126),
       (EN.Certificate.SharedKeys.v31936,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove720)]⟩,
     ⟨(blockIndex 69), (blockIndex 78), ByShape.mark69, ByShape.mark78, ByShape.template145, [
       (EN.Certificate.SharedKeys.v10413,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 69), (blockIndex 79), ByShape.mark69, ByShape.mark79, ByShape.template146, [
       (EN.Certificate.SharedKeys.v26624,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove152),
       (EN.Certificate.SharedKeys.v33217,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove738)]⟩,
     ⟨(blockIndex 69), (blockIndex 80), ByShape.mark69, ByShape.mark80, ByShape.template145, [
       (EN.Certificate.SharedKeys.v10427,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 69), (blockIndex 81), ByShape.mark69, ByShape.mark81, ByShape.template146, [
       (EN.Certificate.SharedKeys.v26600,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove152),
       (EN.Certificate.SharedKeys.v33202,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove738)]⟩,
     ⟨(blockIndex 69), (blockIndex 82), ByShape.mark69, ByShape.mark82, ByShape.template145, [
       (EN.Certificate.SharedKeys.v10434,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 69), (blockIndex 83), ByShape.mark69, ByShape.mark83, ByShape.template146, [
       (EN.Certificate.SharedKeys.v26629,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove152),
       (EN.Certificate.SharedKeys.v33220,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove738)]⟩,
     ⟨(blockIndex 69), (blockIndex 84), ByShape.mark69, ByShape.mark84, ByShape.template145, [
       (EN.Certificate.SharedKeys.v10441,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 69), (blockIndex 85), ByShape.mark69, ByShape.mark85, ByShape.template146, [
       (EN.Certificate.SharedKeys.v26626,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove152),
       (EN.Certificate.SharedKeys.v33219,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove738)]⟩,
     ⟨(blockIndex 69), (blockIndex 86), ByShape.mark69, ByShape.mark86, ByShape.template145, [
       (EN.Certificate.SharedKeys.v10455,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 69), (blockIndex 87), ByShape.mark69, ByShape.mark87, ByShape.template146, [
       (EN.Certificate.SharedKeys.v26627,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove152),
       (EN.Certificate.SharedKeys.v33218,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove738)]⟩,
     ⟨(blockIndex 69), (blockIndex 88), ByShape.mark69, ByShape.mark88, ByShape.template145, [
       (EN.Certificate.SharedKeys.v10469,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 69), (blockIndex 89), ByShape.mark69, ByShape.mark89, ByShape.template146, [
       (EN.Certificate.SharedKeys.v26609,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove152),
       (EN.Certificate.SharedKeys.v33208,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove738)]⟩,
     ⟨(blockIndex 69), (blockIndex 90), ByShape.mark69, ByShape.mark90, ByShape.template146, [
       (EN.Certificate.SharedKeys.v26617,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove152),
       (EN.Certificate.SharedKeys.v33213,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove738)]⟩,
     ⟨(blockIndex 69), (blockIndex 91), ByShape.mark69, ByShape.mark91, ByShape.template147, [
       (EN.Certificate.SharedKeys.v28588,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove155),
       (EN.Certificate.SharedKeys.v37316,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove743)]⟩,
     ⟨(blockIndex 69), (blockIndex 92), ByShape.mark69, ByShape.mark92, ByShape.template147, [
       (EN.Certificate.SharedKeys.v28589,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove155),
       (EN.Certificate.SharedKeys.v37318,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove743)]⟩,
     ⟨(blockIndex 69), (blockIndex 93), ByShape.mark69, ByShape.mark93, ByShape.template147, [
       (EN.Certificate.SharedKeys.v28592,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove155),
       (EN.Certificate.SharedKeys.v37320,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove743)]⟩,
     ⟨(blockIndex 69), (blockIndex 94), ByShape.mark69, ByShape.mark94, ByShape.template147, [
       (EN.Certificate.SharedKeys.v28591,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove155),
       (EN.Certificate.SharedKeys.v37319,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove743)]⟩,
     ⟨(blockIndex 69), (blockIndex 95), ByShape.mark69, ByShape.mark95, ByShape.template147, [
       (EN.Certificate.SharedKeys.v28593,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove155),
       (EN.Certificate.SharedKeys.v37322,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove743)]⟩,
     ⟨(blockIndex 69), (blockIndex 96), ByShape.mark69, ByShape.mark96, ByShape.template147, [
       (EN.Certificate.SharedKeys.v28595,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove155),
       (EN.Certificate.SharedKeys.v37323,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove743)]⟩,
     ⟨(blockIndex 69), (blockIndex 97), ByShape.mark69, ByShape.mark97, ByShape.template147, [
       (EN.Certificate.SharedKeys.v28596,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove155),
       (EN.Certificate.SharedKeys.v37326,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove743)]⟩,
     ⟨(blockIndex 69), (blockIndex 98), ByShape.mark69, ByShape.mark98, ByShape.template147, [
       (EN.Certificate.SharedKeys.v28597,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove155),
       (EN.Certificate.SharedKeys.v37327,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove743)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives12992
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives13024


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 69), (blockIndex 99), ByShape.mark69, ByShape.mark99, ByShape.template148, [
      (EN.Certificate.SharedKeys.v27965,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove163),
      (EN.Certificate.SharedKeys.v35783,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove759)]⟩,
     ⟨(blockIndex 69), (blockIndex 100), ByShape.mark69, ByShape.mark100, ByShape.template148, [
       (EN.Certificate.SharedKeys.v27970,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove163),
       (EN.Certificate.SharedKeys.v35788,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove759)]⟩,
     ⟨(blockIndex 69), (blockIndex 101), ByShape.mark69, ByShape.mark101, ByShape.template148, [
       (EN.Certificate.SharedKeys.v27972,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove163),
       (EN.Certificate.SharedKeys.v35790,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove759)]⟩,
     ⟨(blockIndex 69), (blockIndex 102), ByShape.mark69, ByShape.mark102, ByShape.template148, [
       (EN.Certificate.SharedKeys.v27966,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove163),
       (EN.Certificate.SharedKeys.v35785,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove759)]⟩,
     ⟨(blockIndex 69), (blockIndex 103), ByShape.mark69, ByShape.mark103, ByShape.template148, [
       (EN.Certificate.SharedKeys.v27969,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove163),
       (EN.Certificate.SharedKeys.v35784,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove759)]⟩,
     ⟨(blockIndex 69), (blockIndex 104), ByShape.mark69, ByShape.mark104, ByShape.template148, [
       (EN.Certificate.SharedKeys.v27968,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove163),
       (EN.Certificate.SharedKeys.v35785,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove760)]⟩,
     ⟨(blockIndex 69), (blockIndex 105), ByShape.mark69, ByShape.mark105, ByShape.template148, [
       (EN.Certificate.SharedKeys.v27973,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove163),
       (EN.Certificate.SharedKeys.v35789,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove759)]⟩,
     ⟨(blockIndex 69), (blockIndex 106), ByShape.mark69, ByShape.mark106, ByShape.template148, [
       (EN.Certificate.SharedKeys.v27974,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove163),
       (EN.Certificate.SharedKeys.v35789,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove760)]⟩,
     ⟨(blockIndex 69), (blockIndex 107), ByShape.mark69, ByShape.mark107, ByShape.template149, [
       (EN.Certificate.SharedKeys.v30024,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove165),
       (EN.Certificate.SharedKeys.v37645,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove762)]⟩,
     ⟨(blockIndex 69), (blockIndex 108), ByShape.mark69, ByShape.mark108, ByShape.template149, [
       (EN.Certificate.SharedKeys.v30025,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove165),
       (EN.Certificate.SharedKeys.v37648,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove762)]⟩,
     ⟨(blockIndex 69), (blockIndex 109), ByShape.mark69, ByShape.mark109, ByShape.template149, [
       (EN.Certificate.SharedKeys.v30028,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove165),
       (EN.Certificate.SharedKeys.v37649,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove762)]⟩,
     ⟨(blockIndex 69), (blockIndex 110), ByShape.mark69, ByShape.mark110, ByShape.template149, [
       (EN.Certificate.SharedKeys.v30026,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove165),
       (EN.Certificate.SharedKeys.v37646,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove762)]⟩,
     ⟨(blockIndex 69), (blockIndex 111), ByShape.mark69, ByShape.mark111, ByShape.template149, [
       (EN.Certificate.SharedKeys.v30025,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove166),
       (EN.Certificate.SharedKeys.v37648,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove763)]⟩,
     ⟨(blockIndex 69), (blockIndex 112), ByShape.mark69, ByShape.mark112, ByShape.template149, [
       (EN.Certificate.SharedKeys.v30028,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove166),
       (EN.Certificate.SharedKeys.v37649,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove763)]⟩,
     ⟨(blockIndex 69), (blockIndex 113), ByShape.mark69, ByShape.mark113, ByShape.template149, [
       (EN.Certificate.SharedKeys.v30027,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove166),
       (EN.Certificate.SharedKeys.v37647,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove763)]⟩,
     ⟨(blockIndex 69), (blockIndex 114), ByShape.mark69, ByShape.mark114, ByShape.template149, [
       (EN.Certificate.SharedKeys.v30029,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove165),
       (EN.Certificate.SharedKeys.v37652,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove762)]⟩,
     ⟨(blockIndex 69), (blockIndex 115), ByShape.mark69, ByShape.mark115, ByShape.template149, [
       (EN.Certificate.SharedKeys.v30030,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove166),
       (EN.Certificate.SharedKeys.v37651,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove762)]⟩,
     ⟨(blockIndex 69), (blockIndex 116), ByShape.mark69, ByShape.mark116, ByShape.template150, [
       (EN.Certificate.SharedKeys.v32642,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove198),
       (EN.Certificate.SharedKeys.v39189,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove781)]⟩,
     ⟨(blockIndex 69), (blockIndex 117), ByShape.mark69, ByShape.mark117, ByShape.template150, [
       (EN.Certificate.SharedKeys.v32643,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove198),
       (EN.Certificate.SharedKeys.v39191,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove781)]⟩,
     ⟨(blockIndex 69), (blockIndex 118), ByShape.mark69, ByShape.mark118, ByShape.template150, [
       (EN.Certificate.SharedKeys.v32645,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove198),
       (EN.Certificate.SharedKeys.v39192,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove781)]⟩,
     ⟨(blockIndex 69), (blockIndex 119), ByShape.mark69, ByShape.mark119, ByShape.template150, [
       (EN.Certificate.SharedKeys.v32646,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove198),
       (EN.Certificate.SharedKeys.v39193,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove781)]⟩,
     ⟨(blockIndex 69), (blockIndex 120), ByShape.mark69, ByShape.mark120, ByShape.template150, [
       (EN.Certificate.SharedKeys.v32648,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove198),
       (EN.Certificate.SharedKeys.v39195,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove781)]⟩,
     ⟨(blockIndex 69), (blockIndex 121), ByShape.mark69, ByShape.mark121, ByShape.template150, [
       (EN.Certificate.SharedKeys.v32649,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove198),
       (EN.Certificate.SharedKeys.v39198,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove781)]⟩,
     ⟨(blockIndex 69), (blockIndex 122), ByShape.mark69, ByShape.mark122, ByShape.template150, [
       (EN.Certificate.SharedKeys.v32650,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove198),
       (EN.Certificate.SharedKeys.v39196,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove781)]⟩,
     ⟨(blockIndex 69), (blockIndex 123), ByShape.mark69, ByShape.mark123, ByShape.template150, [
       (EN.Certificate.SharedKeys.v32652,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove198),
       (EN.Certificate.SharedKeys.v39200,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove781)]⟩,
     ⟨(blockIndex 69), (blockIndex 124), ByShape.mark69, ByShape.mark124, ByShape.template151, [
       (EN.Certificate.SharedKeys.v32900,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove203),
       (EN.Certificate.SharedKeys.v39514,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove784)]⟩,
     ⟨(blockIndex 69), (blockIndex 125), ByShape.mark69, ByShape.mark125, ByShape.template151, [
       (EN.Certificate.SharedKeys.v32901,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove203),
       (EN.Certificate.SharedKeys.v39517,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove784)]⟩,
     ⟨(blockIndex 69), (blockIndex 126), ByShape.mark69, ByShape.mark126, ByShape.template151, [
       (EN.Certificate.SharedKeys.v32903,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove203),
       (EN.Certificate.SharedKeys.v39518,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove784)]⟩,
     ⟨(blockIndex 69), (blockIndex 127), ByShape.mark69, ByShape.mark127, ByShape.template151, [
       (EN.Certificate.SharedKeys.v32901,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove204),
       (EN.Certificate.SharedKeys.v39515,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove784)]⟩,
     ⟨(blockIndex 69), (blockIndex 128), ByShape.mark69, ByShape.mark128, ByShape.template151, [
       (EN.Certificate.SharedKeys.v32904,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove203),
       (EN.Certificate.SharedKeys.v39519,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove784)]⟩,
     ⟨(blockIndex 69), (blockIndex 129), ByShape.mark69, ByShape.mark129, ByShape.template151, [
       (EN.Certificate.SharedKeys.v32906,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove203),
       (EN.Certificate.SharedKeys.v39521,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove784)]⟩,
     ⟨(blockIndex 69), (blockIndex 130), ByShape.mark69, ByShape.mark130, ByShape.template151, [
       (EN.Certificate.SharedKeys.v32907,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove203),
       (EN.Certificate.SharedKeys.v39524,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove784)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives13024
end
end

section
section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives13056


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 69), (blockIndex 131), ByShape.mark69, ByShape.mark131, ByShape.template151, [
      (EN.Certificate.SharedKeys.v32907,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove204),
      (EN.Certificate.SharedKeys.v39522,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove784)]⟩,
     ⟨(blockIndex 69), (blockIndex 132), ByShape.mark69, ByShape.mark132, ByShape.template151, [
       (EN.Certificate.SharedKeys.v32909,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove203),
       (EN.Certificate.SharedKeys.v39526,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove784)]⟩,
     ⟨(blockIndex 69), (blockIndex 133), ByShape.mark69, ByShape.mark133, ByShape.template152, [
       (EN.Certificate.SharedKeys.v33440,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove210),
       (EN.Certificate.SharedKeys.v39943,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove796)]⟩,
     ⟨(blockIndex 69), (blockIndex 134), ByShape.mark69, ByShape.mark134, ByShape.template152, [
       (EN.Certificate.SharedKeys.v33445,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove210),
       (EN.Certificate.SharedKeys.v39945,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove796)]⟩,
     ⟨(blockIndex 69), (blockIndex 135), ByShape.mark69, ByShape.mark135, ByShape.template152, [
       (EN.Certificate.SharedKeys.v33447,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove210),
       (EN.Certificate.SharedKeys.v39946,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove796)]⟩,
     ⟨(blockIndex 69), (blockIndex 136), ByShape.mark69, ByShape.mark136, ByShape.template152, [
       (EN.Certificate.SharedKeys.v33441,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove210),
       (EN.Certificate.SharedKeys.v39947,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove796)]⟩,
     ⟨(blockIndex 69), (blockIndex 137), ByShape.mark69, ByShape.mark137, ByShape.template152, [
       (EN.Certificate.SharedKeys.v33444,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove210),
       (EN.Certificate.SharedKeys.v39949,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove796)]⟩,
     ⟨(blockIndex 69), (blockIndex 138), ByShape.mark69, ByShape.mark138, ByShape.template152, [
       (EN.Certificate.SharedKeys.v33442,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove210),
       (EN.Certificate.SharedKeys.v39947,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove797)]⟩,
     ⟨(blockIndex 69), (blockIndex 139), ByShape.mark69, ByShape.mark139, ByShape.template152, [
       (EN.Certificate.SharedKeys.v33448,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove210),
       (EN.Certificate.SharedKeys.v39952,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove796)]⟩,
     ⟨(blockIndex 69), (blockIndex 140), ByShape.mark69, ByShape.mark140, ByShape.template152, [
       (EN.Certificate.SharedKeys.v33449,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove210),
       (EN.Certificate.SharedKeys.v39950,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove796)]⟩,
     ⟨(blockIndex 69), (blockIndex 141), ByShape.mark69, ByShape.mark141, ByShape.template152, [
       (EN.Certificate.SharedKeys.v33451,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove210),
       (EN.Certificate.SharedKeys.v39952,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove797)]⟩,
     ⟨(blockIndex 69), (blockIndex 142), ByShape.mark69, ByShape.mark142, ByShape.template153, [
       (EN.Certificate.SharedKeys.v34104,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove213),
       (EN.Certificate.SharedKeys.v40095,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove799)]⟩,
     ⟨(blockIndex 69), (blockIndex 143), ByShape.mark69, ByShape.mark143, ByShape.template153, [
       (EN.Certificate.SharedKeys.v34106,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove213),
       (EN.Certificate.SharedKeys.v40098,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove799)]⟩,
     ⟨(blockIndex 69), (blockIndex 144), ByShape.mark69, ByShape.mark144, ByShape.template153, [
       (EN.Certificate.SharedKeys.v34108,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove213),
       (EN.Certificate.SharedKeys.v40099,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove799)]⟩,
     ⟨(blockIndex 69), (blockIndex 145), ByShape.mark69, ByShape.mark145, ByShape.template153, [
       (EN.Certificate.SharedKeys.v34105,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove213),
       (EN.Certificate.SharedKeys.v40096,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove799)]⟩,
     ⟨(blockIndex 69), (blockIndex 146), ByShape.mark69, ByShape.mark146, ByShape.template153, [
       (EN.Certificate.SharedKeys.v34109,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove213),
       (EN.Certificate.SharedKeys.v40101,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove799)]⟩,
     ⟨(blockIndex 69), (blockIndex 147), ByShape.mark69, ByShape.mark147, ByShape.template153, [
       (EN.Certificate.SharedKeys.v34112,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove213),
       (EN.Certificate.SharedKeys.v40103,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove799)]⟩,
     ⟨(blockIndex 69), (blockIndex 148), ByShape.mark69, ByShape.mark148, ByShape.template153, [
       (EN.Certificate.SharedKeys.v34110,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove213),
       (EN.Certificate.SharedKeys.v40100,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove799)]⟩,
     ⟨(blockIndex 69), (blockIndex 149), ByShape.mark69, ByShape.mark149, ByShape.template153, [
       (EN.Certificate.SharedKeys.v34114,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove213),
       (EN.Certificate.SharedKeys.v40108,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove799)]⟩,
     ⟨(blockIndex 69), (blockIndex 150), ByShape.mark69, ByShape.mark150, ByShape.template153, [
       (EN.Certificate.SharedKeys.v34113,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove213),
       (EN.Certificate.SharedKeys.v40104,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove799)]⟩,
     ⟨(blockIndex 69), (blockIndex 151), ByShape.mark69, ByShape.mark151, ByShape.template153, [
       (EN.Certificate.SharedKeys.v34116,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove213),
       (EN.Certificate.SharedKeys.v40106,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove799)]⟩,
     ⟨(blockIndex 69), (blockIndex 152), ByShape.mark69, ByShape.mark152, ByShape.template154, [
       (EN.Certificate.SharedKeys.v10412,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 69), (blockIndex 153), ByShape.mark69, ByShape.mark153, ByShape.template155, [
       (EN.Certificate.SharedKeys.v28145,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove265),
       (EN.Certificate.SharedKeys.v37107,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove864)]⟩,
     ⟨(blockIndex 69), (blockIndex 154), ByShape.mark69, ByShape.mark154, ByShape.template154, [
       (EN.Certificate.SharedKeys.v10426,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 69), (blockIndex 155), ByShape.mark69, ByShape.mark155, ByShape.template155, [
       (EN.Certificate.SharedKeys.v28147,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove265),
       (EN.Certificate.SharedKeys.v37108,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove864)]⟩,
     ⟨(blockIndex 69), (blockIndex 156), ByShape.mark69, ByShape.mark156, ByShape.template154, [
       (EN.Certificate.SharedKeys.v10433,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 69), (blockIndex 157), ByShape.mark69, ByShape.mark157, ByShape.template155, [
       (EN.Certificate.SharedKeys.v28136,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove265),
       (EN.Certificate.SharedKeys.v37098,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove864)]⟩,
     ⟨(blockIndex 69), (blockIndex 158), ByShape.mark69, ByShape.mark158, ByShape.template154, [
       (EN.Certificate.SharedKeys.v10440,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 69), (blockIndex 159), ByShape.mark69, ByShape.mark159, ByShape.template155, [
       (EN.Certificate.SharedKeys.v28148,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove265),
       (EN.Certificate.SharedKeys.v37109,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove864)]⟩,
     ⟨(blockIndex 69), (blockIndex 160), ByShape.mark69, ByShape.mark160, ByShape.template154, [
       (EN.Certificate.SharedKeys.v10454,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 69), (blockIndex 161), ByShape.mark69, ByShape.mark161, ByShape.template155, [
       (EN.Certificate.SharedKeys.v28151,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove265),
       (EN.Certificate.SharedKeys.v37113,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove864)]⟩,
     ⟨(blockIndex 69), (blockIndex 162), ByShape.mark69, ByShape.mark162, ByShape.template154, [
       (EN.Certificate.SharedKeys.v10468,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives13056
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives13088


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 69), (blockIndex 163), ByShape.mark69, ByShape.mark163, ByShape.template155, [
      (EN.Certificate.SharedKeys.v28150,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove265),
      (EN.Certificate.SharedKeys.v37110,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove864)]⟩,
     ⟨(blockIndex 69), (blockIndex 164), ByShape.mark69, ByShape.mark164, ByShape.template155, [
       (EN.Certificate.SharedKeys.v28152,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove265),
       (EN.Certificate.SharedKeys.v37114,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove864)]⟩,
     ⟨(blockIndex 69), (blockIndex 165), ByShape.mark69, ByShape.mark165, ByShape.template156, [
       (EN.Certificate.SharedKeys.v28786,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove267),
       (EN.Certificate.SharedKeys.v37394,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove867)]⟩,
     ⟨(blockIndex 69), (blockIndex 166), ByShape.mark69, ByShape.mark166, ByShape.template156, [
       (EN.Certificate.SharedKeys.v28789,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove267),
       (EN.Certificate.SharedKeys.v37398,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove867)]⟩,
     ⟨(blockIndex 69), (blockIndex 167), ByShape.mark69, ByShape.mark167, ByShape.template156, [
       (EN.Certificate.SharedKeys.v28776,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove267),
       (EN.Certificate.SharedKeys.v37397,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove867)]⟩,
     ⟨(blockIndex 69), (blockIndex 168), ByShape.mark69, ByShape.mark168, ByShape.template156, [
       (EN.Certificate.SharedKeys.v28788,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove267),
       (EN.Certificate.SharedKeys.v37395,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove867)]⟩,
     ⟨(blockIndex 69), (blockIndex 169), ByShape.mark69, ByShape.mark169, ByShape.template156, [
       (EN.Certificate.SharedKeys.v28790,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove267),
       (EN.Certificate.SharedKeys.v37399,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove867)]⟩,
     ⟨(blockIndex 69), (blockIndex 170), ByShape.mark69, ByShape.mark170, ByShape.template156, [
       (EN.Certificate.SharedKeys.v28793,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove267),
       (EN.Certificate.SharedKeys.v37403,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove867)]⟩,
     ⟨(blockIndex 69), (blockIndex 171), ByShape.mark69, ByShape.mark171, ByShape.template156, [
       (EN.Certificate.SharedKeys.v28792,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove267),
       (EN.Certificate.SharedKeys.v37401,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove867)]⟩,
     ⟨(blockIndex 69), (blockIndex 172), ByShape.mark69, ByShape.mark172, ByShape.template156, [
       (EN.Certificate.SharedKeys.v28794,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove267),
       (EN.Certificate.SharedKeys.v37405,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove867)]⟩,
     ⟨(blockIndex 69), (blockIndex 173), ByShape.mark69, ByShape.mark173, ByShape.template157, [
       (EN.Certificate.SharedKeys.v32708,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v39267,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove877)]⟩,
     ⟨(blockIndex 69), (blockIndex 174), ByShape.mark69, ByShape.mark174, ByShape.template157, [
       (EN.Certificate.SharedKeys.v32711,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v39270,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove877)]⟩,
     ⟨(blockIndex 69), (blockIndex 175), ByShape.mark69, ByShape.mark175, ByShape.template157, [
       (EN.Certificate.SharedKeys.v32709,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v39269,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove877)]⟩,
     ⟨(blockIndex 69), (blockIndex 176), ByShape.mark69, ByShape.mark176, ByShape.template157, [
       (EN.Certificate.SharedKeys.v32712,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v39271,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove877)]⟩,
     ⟨(blockIndex 69), (blockIndex 177), ByShape.mark69, ByShape.mark177, ByShape.template157, [
       (EN.Certificate.SharedKeys.v32715,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v39276,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove877)]⟩,
     ⟨(blockIndex 69), (blockIndex 178), ByShape.mark69, ByShape.mark178, ByShape.template157, [
       (EN.Certificate.SharedKeys.v32716,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v39274,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove877)]⟩,
     ⟨(blockIndex 69), (blockIndex 179), ByShape.mark69, ByShape.mark179, ByShape.template157, [
       (EN.Certificate.SharedKeys.v32714,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v39273,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove877)]⟩,
     ⟨(blockIndex 69), (blockIndex 180), ByShape.mark69, ByShape.mark180, ByShape.template157, [
       (EN.Certificate.SharedKeys.v32718,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove278),
       (EN.Certificate.SharedKeys.v39278,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove877)]⟩,
     ⟨(blockIndex 69), (blockIndex 181), ByShape.mark69, ByShape.mark181, ByShape.template158, [
       (EN.Certificate.SharedKeys.v32958,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove281),
       (EN.Certificate.SharedKeys.v39605,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove879)]⟩,
     ⟨(blockIndex 69), (blockIndex 182), ByShape.mark69, ByShape.mark182, ByShape.template158, [
       (EN.Certificate.SharedKeys.v32961,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove281),
       (EN.Certificate.SharedKeys.v39609,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove879)]⟩,
     ⟨(blockIndex 69), (blockIndex 183), ByShape.mark69, ByShape.mark183, ByShape.template158, [
       (EN.Certificate.SharedKeys.v32959,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove281),
       (EN.Certificate.SharedKeys.v39608,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove879)]⟩,
     ⟨(blockIndex 69), (blockIndex 184), ByShape.mark69, ByShape.mark184, ByShape.template158, [
       (EN.Certificate.SharedKeys.v32959,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove282),
       (EN.Certificate.SharedKeys.v39606,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove879)]⟩,
     ⟨(blockIndex 69), (blockIndex 185), ByShape.mark69, ByShape.mark185, ByShape.template158, [
       (EN.Certificate.SharedKeys.v32962,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove281),
       (EN.Certificate.SharedKeys.v39610,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove879)]⟩,
     ⟨(blockIndex 69), (blockIndex 186), ByShape.mark69, ByShape.mark186, ByShape.template158, [
       (EN.Certificate.SharedKeys.v32965,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove281),
       (EN.Certificate.SharedKeys.v39615,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove879)]⟩,
     ⟨(blockIndex 69), (blockIndex 187), ByShape.mark69, ByShape.mark187, ByShape.template158, [
       (EN.Certificate.SharedKeys.v32965,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove282),
       (EN.Certificate.SharedKeys.v39613,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove879)]⟩,
     ⟨(blockIndex 69), (blockIndex 188), ByShape.mark69, ByShape.mark188, ByShape.template158, [
       (EN.Certificate.SharedKeys.v32964,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove281),
       (EN.Certificate.SharedKeys.v39612,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove879)]⟩,
     ⟨(blockIndex 69), (blockIndex 189), ByShape.mark69, ByShape.mark189, ByShape.template158, [
       (EN.Certificate.SharedKeys.v32967,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove281),
       (EN.Certificate.SharedKeys.v39617,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove879)]⟩,
     ⟨(blockIndex 69), (blockIndex 190), ByShape.mark69, ByShape.mark190, ByShape.template159, [
       (EN.Certificate.SharedKeys.v29392,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v37602,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove903)]⟩,
     ⟨(blockIndex 69), (blockIndex 191), ByShape.mark69, ByShape.mark191, ByShape.template159, [
       (EN.Certificate.SharedKeys.v29394,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v37605,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove903)]⟩,
     ⟨(blockIndex 69), (blockIndex 192), ByShape.mark69, ByShape.mark192, ByShape.template159, [
       (EN.Certificate.SharedKeys.v29386,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v37604,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove903)]⟩,
     ⟨(blockIndex 69), (blockIndex 193), ByShape.mark69, ByShape.mark193, ByShape.template159, [
       (EN.Certificate.SharedKeys.v29352,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v37606,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove903)]⟩,
     ⟨(blockIndex 69), (blockIndex 194), ByShape.mark69, ByShape.mark194, ByShape.template159, [
       (EN.Certificate.SharedKeys.v29395,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v37611,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove903)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives13088
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives1312


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 7), (blockIndex 101), ByShape.mark7, ByShape.mark101, ByShape.template143, [
      (EN.Certificate.SharedKeys.v18988,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove134),
      (EN.Certificate.SharedKeys.v27785,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove725)]⟩,
     ⟨(blockIndex 7), (blockIndex 102), ByShape.mark7, ByShape.mark102, ByShape.template143, [
       (EN.Certificate.SharedKeys.v18990,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove134),
       (EN.Certificate.SharedKeys.v27784,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove726)]⟩,
     ⟨(blockIndex 7), (blockIndex 103), ByShape.mark7, ByShape.mark103, ByShape.template143, [
       (EN.Certificate.SharedKeys.v18991,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove134),
       (EN.Certificate.SharedKeys.v27785,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove726)]⟩,
     ⟨(blockIndex 7), (blockIndex 104), ByShape.mark7, ByShape.mark104, ByShape.template143, [
       (EN.Certificate.SharedKeys.v18990,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove135),
       (EN.Certificate.SharedKeys.v27783,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove726)]⟩,
     ⟨(blockIndex 7), (blockIndex 105), ByShape.mark7, ByShape.mark105, ByShape.template143, [
       (EN.Certificate.SharedKeys.v18992,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove134),
       (EN.Certificate.SharedKeys.v27787,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove726)]⟩,
     ⟨(blockIndex 7), (blockIndex 106), ByShape.mark7, ByShape.mark106, ByShape.template143, [
       (EN.Certificate.SharedKeys.v18992,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove135),
       (EN.Certificate.SharedKeys.v27786,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove725)]⟩,
     ⟨(blockIndex 7), (blockIndex 107), ByShape.mark7, ByShape.mark107, ByShape.template160, [
       (EN.Certificate.SharedKeys.v19143,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove136),
       (EN.Certificate.SharedKeys.v27868,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove727)]⟩,
     ⟨(blockIndex 7), (blockIndex 108), ByShape.mark7, ByShape.mark108, ByShape.template160, [
       (EN.Certificate.SharedKeys.v19144,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove136),
       (EN.Certificate.SharedKeys.v27870,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove727)]⟩,
     ⟨(blockIndex 7), (blockIndex 109), ByShape.mark7, ByShape.mark109, ByShape.template160, [
       (EN.Certificate.SharedKeys.v19146,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove136),
       (EN.Certificate.SharedKeys.v27872,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove727)]⟩,
     ⟨(blockIndex 7), (blockIndex 110), ByShape.mark7, ByShape.mark110, ByShape.template160, [
       (EN.Certificate.SharedKeys.v19145,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove136),
       (EN.Certificate.SharedKeys.v27869,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove727)]⟩,
     ⟨(blockIndex 7), (blockIndex 111), ByShape.mark7, ByShape.mark111, ByShape.template160, [
       (EN.Certificate.SharedKeys.v19149,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove136),
       (EN.Certificate.SharedKeys.v27874,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove727)]⟩,
     ⟨(blockIndex 7), (blockIndex 112), ByShape.mark7, ByShape.mark112, ByShape.template160, [
       (EN.Certificate.SharedKeys.v19150,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove136),
       (EN.Certificate.SharedKeys.v27875,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove727)]⟩,
     ⟨(blockIndex 7), (blockIndex 113), ByShape.mark7, ByShape.mark113, ByShape.template160, [
       (EN.Certificate.SharedKeys.v19148,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove136),
       (EN.Certificate.SharedKeys.v27873,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove727)]⟩,
     ⟨(blockIndex 7), (blockIndex 114), ByShape.mark7, ByShape.mark114, ByShape.template160, [
       (EN.Certificate.SharedKeys.v19152,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove136),
       (EN.Certificate.SharedKeys.v27878,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove727)]⟩,
     ⟨(blockIndex 7), (blockIndex 115), ByShape.mark7, ByShape.mark115, ByShape.template160, [
       (EN.Certificate.SharedKeys.v19151,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove136),
       (EN.Certificate.SharedKeys.v27876,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove727)]⟩,
     ⟨(blockIndex 7), (blockIndex 116), ByShape.mark7, ByShape.mark116, ByShape.template161, [
       (EN.Certificate.SharedKeys.v22181,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove167),
       (EN.Certificate.SharedKeys.v28533,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove764)]⟩,
     ⟨(blockIndex 7), (blockIndex 117), ByShape.mark7, ByShape.mark117, ByShape.template161, [
       (EN.Certificate.SharedKeys.v22182,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove167),
       (EN.Certificate.SharedKeys.v28534,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove764)]⟩,
     ⟨(blockIndex 7), (blockIndex 118), ByShape.mark7, ByShape.mark118, ByShape.template161, [
       (EN.Certificate.SharedKeys.v22183,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove167),
       (EN.Certificate.SharedKeys.v28535,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove764)]⟩,
     ⟨(blockIndex 7), (blockIndex 119), ByShape.mark7, ByShape.mark119, ByShape.template161, [
       (EN.Certificate.SharedKeys.v22185,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove167),
       (EN.Certificate.SharedKeys.v28540,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove764)]⟩,
     ⟨(blockIndex 7), (blockIndex 120), ByShape.mark7, ByShape.mark120, ByShape.template161, [
       (EN.Certificate.SharedKeys.v22186,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove167),
       (EN.Certificate.SharedKeys.v28541,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove764)]⟩,
     ⟨(blockIndex 7), (blockIndex 121), ByShape.mark7, ByShape.mark121, ByShape.template161, [
       (EN.Certificate.SharedKeys.v22187,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove167),
       (EN.Certificate.SharedKeys.v28542,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove764)]⟩,
     ⟨(blockIndex 7), (blockIndex 122), ByShape.mark7, ByShape.mark122, ByShape.template161, [
       (EN.Certificate.SharedKeys.v22188,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove167),
       (EN.Certificate.SharedKeys.v28537,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove764)]⟩,
     ⟨(blockIndex 7), (blockIndex 123), ByShape.mark7, ByShape.mark123, ByShape.template161, [
       (EN.Certificate.SharedKeys.v22189,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove167),
       (EN.Certificate.SharedKeys.v28538,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove764)]⟩,
     ⟨(blockIndex 7), (blockIndex 124), ByShape.mark7, ByShape.mark124, ByShape.template162, [
       (EN.Certificate.SharedKeys.v22357,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove168),
       (EN.Certificate.SharedKeys.v28599,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove765)]⟩,
     ⟨(blockIndex 7), (blockIndex 125), ByShape.mark7, ByShape.mark125, ByShape.template162, [
       (EN.Certificate.SharedKeys.v22358,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove168),
       (EN.Certificate.SharedKeys.v28600,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove765)]⟩,
     ⟨(blockIndex 7), (blockIndex 126), ByShape.mark7, ByShape.mark126, ByShape.template162, [
       (EN.Certificate.SharedKeys.v22359,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove168),
       (EN.Certificate.SharedKeys.v28601,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove765)]⟩,
     ⟨(blockIndex 7), (blockIndex 127), ByShape.mark7, ByShape.mark127, ByShape.template162, [
       (EN.Certificate.SharedKeys.v22358,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove169),
       (EN.Certificate.SharedKeys.v28589,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove765)]⟩,
     ⟨(blockIndex 7), (blockIndex 128), ByShape.mark7, ByShape.mark128, ByShape.template162, [
       (EN.Certificate.SharedKeys.v22361,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove168),
       (EN.Certificate.SharedKeys.v28606,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove765)]⟩,
     ⟨(blockIndex 7), (blockIndex 129), ByShape.mark7, ByShape.mark129, ByShape.template162, [
       (EN.Certificate.SharedKeys.v22362,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove168),
       (EN.Certificate.SharedKeys.v28607,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove765)]⟩,
     ⟨(blockIndex 7), (blockIndex 130), ByShape.mark7, ByShape.mark130, ByShape.template162, [
       (EN.Certificate.SharedKeys.v22363,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove168),
       (EN.Certificate.SharedKeys.v28608,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove765)]⟩,
     ⟨(blockIndex 7), (blockIndex 131), ByShape.mark7, ByShape.mark131, ByShape.template162, [
       (EN.Certificate.SharedKeys.v22363,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove169),
       (EN.Certificate.SharedKeys.v28603,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove765)]⟩,
     ⟨(blockIndex 7), (blockIndex 132), ByShape.mark7, ByShape.mark132, ByShape.template162, [
       (EN.Certificate.SharedKeys.v22364,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove168),
       (EN.Certificate.SharedKeys.v28604,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove765)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives1312
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives13120


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 69), (blockIndex 195), ByShape.mark69, ByShape.mark195, ByShape.template159, [
      (EN.Certificate.SharedKeys.v29379,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove305),
      (EN.Certificate.SharedKeys.v37609,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove903)]⟩,
     ⟨(blockIndex 69), (blockIndex 196), ByShape.mark69, ByShape.mark196, ByShape.template159, [
       (EN.Certificate.SharedKeys.v29371,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v37607,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove903)]⟩,
     ⟨(blockIndex 69), (blockIndex 197), ByShape.mark69, ByShape.mark197, ByShape.template159, [
       (EN.Certificate.SharedKeys.v29396,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v37613,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove903)]⟩,
     ⟨(blockIndex 69), (blockIndex 198), ByShape.mark69, ByShape.mark198, ByShape.template163, [
       (EN.Certificate.SharedKeys.v30067,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v37696,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove909)]⟩,
     ⟨(blockIndex 69), (blockIndex 199), ByShape.mark69, ByShape.mark199, ByShape.template163, [
       (EN.Certificate.SharedKeys.v30071,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v37700,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove909)]⟩,
     ⟨(blockIndex 69), (blockIndex 200), ByShape.mark69, ByShape.mark200, ByShape.template163, [
       (EN.Certificate.SharedKeys.v30068,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v37699,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove909)]⟩,
     ⟨(blockIndex 69), (blockIndex 201), ByShape.mark69, ByShape.mark201, ByShape.template163, [
       (EN.Certificate.SharedKeys.v30069,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v37697,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove909)]⟩,
     ⟨(blockIndex 69), (blockIndex 202), ByShape.mark69, ByShape.mark202, ByShape.template163, [
       (EN.Certificate.SharedKeys.v30072,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v37701,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove909)]⟩,
     ⟨(blockIndex 69), (blockIndex 203), ByShape.mark69, ByShape.mark203, ByShape.template163, [
       (EN.Certificate.SharedKeys.v30076,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v37706,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove909)]⟩,
     ⟨(blockIndex 69), (blockIndex 204), ByShape.mark69, ByShape.mark204, ByShape.template163, [
       (EN.Certificate.SharedKeys.v30075,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v37704,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove909)]⟩,
     ⟨(blockIndex 69), (blockIndex 205), ByShape.mark69, ByShape.mark205, ByShape.template163, [
       (EN.Certificate.SharedKeys.v30073,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v37702,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove909)]⟩,
     ⟨(blockIndex 69), (blockIndex 206), ByShape.mark69, ByShape.mark206, ByShape.template163, [
       (EN.Certificate.SharedKeys.v30078,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v37708,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove909)]⟩,
     ⟨(blockIndex 69), (blockIndex 207), ByShape.mark69, ByShape.mark207, ByShape.template164, [
       (EN.Certificate.SharedKeys.v33932,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove320),
       (EN.Certificate.SharedKeys.v40004,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove916)]⟩,
     ⟨(blockIndex 69), (blockIndex 208), ByShape.mark69, ByShape.mark208, ByShape.template164, [
       (EN.Certificate.SharedKeys.v33935,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove320),
       (EN.Certificate.SharedKeys.v40007,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove916)]⟩,
     ⟨(blockIndex 69), (blockIndex 209), ByShape.mark69, ByShape.mark209, ByShape.template164, [
       (EN.Certificate.SharedKeys.v33933,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove320),
       (EN.Certificate.SharedKeys.v40006,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove916)]⟩,
     ⟨(blockIndex 69), (blockIndex 210), ByShape.mark69, ByShape.mark210, ByShape.template164, [
       (EN.Certificate.SharedKeys.v33936,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove320),
       (EN.Certificate.SharedKeys.v40008,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove916)]⟩,
     ⟨(blockIndex 69), (blockIndex 211), ByShape.mark69, ByShape.mark211, ByShape.template164, [
       (EN.Certificate.SharedKeys.v33941,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove320),
       (EN.Certificate.SharedKeys.v40014,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove916)]⟩,
     ⟨(blockIndex 69), (blockIndex 212), ByShape.mark69, ByShape.mark212, ByShape.template164, [
       (EN.Certificate.SharedKeys.v33940,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove320),
       (EN.Certificate.SharedKeys.v40012,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove916)]⟩,
     ⟨(blockIndex 69), (blockIndex 213), ByShape.mark69, ByShape.mark213, ByShape.template164, [
       (EN.Certificate.SharedKeys.v33939,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove320),
       (EN.Certificate.SharedKeys.v40011,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove916)]⟩,
     ⟨(blockIndex 69), (blockIndex 214), ByShape.mark69, ByShape.mark214, ByShape.template164, [
       (EN.Certificate.SharedKeys.v33937,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove320),
       (EN.Certificate.SharedKeys.v40009,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove916)]⟩,
     ⟨(blockIndex 69), (blockIndex 215), ByShape.mark69, ByShape.mark215, ByShape.template164, [
       (EN.Certificate.SharedKeys.v33943,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove320),
       (EN.Certificate.SharedKeys.v40016,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove916)]⟩,
     ⟨(blockIndex 69), (blockIndex 216), ByShape.mark69, ByShape.mark216, ByShape.template165, [
       (EN.Certificate.SharedKeys.v34195,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v40200,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove921)]⟩,
     ⟨(blockIndex 69), (blockIndex 217), ByShape.mark69, ByShape.mark217, ByShape.template165, [
       (EN.Certificate.SharedKeys.v34199,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v40204,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove921)]⟩,
     ⟨(blockIndex 69), (blockIndex 218), ByShape.mark69, ByShape.mark218, ByShape.template165, [
       (EN.Certificate.SharedKeys.v34197,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v40203,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove921)]⟩,
     ⟨(blockIndex 69), (blockIndex 219), ByShape.mark69, ByShape.mark219, ByShape.template165, [
       (EN.Certificate.SharedKeys.v34196,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v40201,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove921)]⟩,
     ⟨(blockIndex 69), (blockIndex 220), ByShape.mark69, ByShape.mark220, ByShape.template165, [
       (EN.Certificate.SharedKeys.v34200,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v40205,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove921)]⟩,
     ⟨(blockIndex 69), (blockIndex 221), ByShape.mark69, ByShape.mark221, ByShape.template165, [
       (EN.Certificate.SharedKeys.v34205,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v40211,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove921)]⟩,
     ⟨(blockIndex 69), (blockIndex 222), ByShape.mark69, ByShape.mark222, ByShape.template165, [
       (EN.Certificate.SharedKeys.v34204,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v40209,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove921)]⟩,
     ⟨(blockIndex 69), (blockIndex 223), ByShape.mark69, ByShape.mark223, ByShape.template165, [
       (EN.Certificate.SharedKeys.v34203,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v40208,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove921)]⟩,
     ⟨(blockIndex 69), (blockIndex 224), ByShape.mark69, ByShape.mark224, ByShape.template165, [
       (EN.Certificate.SharedKeys.v34201,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v40206,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove921)]⟩,
     ⟨(blockIndex 69), (blockIndex 225), ByShape.mark69, ByShape.mark225, ByShape.template165, [
       (EN.Certificate.SharedKeys.v34207,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove323),
       (EN.Certificate.SharedKeys.v40213,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove921)]⟩,
     ⟨(blockIndex 69), (blockIndex 226), ByShape.mark69, ByShape.mark226, ByShape.template166, [
       (EN.Certificate.SharedKeys.v39179,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove392),
       (EN.Certificate.SharedKeys.v42089,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove998)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives13120
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives13152


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 69), (blockIndex 227), ByShape.mark69, ByShape.mark227, ByShape.template166, [
      (EN.Certificate.SharedKeys.v39130,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove392),
      (EN.Certificate.SharedKeys.v42091,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove998)]⟩,
     ⟨(blockIndex 69), (blockIndex 228), ByShape.mark69, ByShape.mark228, ByShape.template166, [
       (EN.Certificate.SharedKeys.v39164,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove392),
       (EN.Certificate.SharedKeys.v42092,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove998)]⟩,
     ⟨(blockIndex 69), (blockIndex 229), ByShape.mark69, ByShape.mark229, ByShape.template166, [
       (EN.Certificate.SharedKeys.v39180,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove392),
       (EN.Certificate.SharedKeys.v42096,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove998)]⟩,
     ⟨(blockIndex 69), (blockIndex 230), ByShape.mark69, ByShape.mark230, ByShape.template166, [
       (EN.Certificate.SharedKeys.v39157,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove392),
       (EN.Certificate.SharedKeys.v42098,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove998)]⟩,
     ⟨(blockIndex 69), (blockIndex 231), ByShape.mark69, ByShape.mark231, ByShape.template166, [
       (EN.Certificate.SharedKeys.v39140,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove392),
       (EN.Certificate.SharedKeys.v42100,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove998)]⟩,
     ⟨(blockIndex 69), (blockIndex 232), ByShape.mark69, ByShape.mark232, ByShape.template166, [
       (EN.Certificate.SharedKeys.v39149,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove392),
       (EN.Certificate.SharedKeys.v42094,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove998)]⟩,
     ⟨(blockIndex 69), (blockIndex 233), ByShape.mark69, ByShape.mark233, ByShape.template166, [
       (EN.Certificate.SharedKeys.v39170,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove392),
       (EN.Certificate.SharedKeys.v42095,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove998)]⟩,
     ⟨(blockIndex 69), (blockIndex 234), ByShape.mark69, ByShape.mark234, ByShape.template167, [
       (EN.Certificate.SharedKeys.v40992,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove394),
       (EN.Certificate.SharedKeys.v42145,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1001)]⟩,
     ⟨(blockIndex 69), (blockIndex 235), ByShape.mark69, ByShape.mark235, ByShape.template167, [
       (EN.Certificate.SharedKeys.v40994,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove394),
       (EN.Certificate.SharedKeys.v42147,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1001)]⟩,
     ⟨(blockIndex 69), (blockIndex 236), ByShape.mark69, ByShape.mark236, ByShape.template167, [
       (EN.Certificate.SharedKeys.v40995,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove394),
       (EN.Certificate.SharedKeys.v42148,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1001)]⟩,
     ⟨(blockIndex 69), (blockIndex 237), ByShape.mark69, ByShape.mark237, ByShape.template167, [
       (EN.Certificate.SharedKeys.v40993,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove394),
       (EN.Certificate.SharedKeys.v42133,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1001)]⟩,
     ⟨(blockIndex 69), (blockIndex 238), ByShape.mark69, ByShape.mark238, ByShape.template167, [
       (EN.Certificate.SharedKeys.v40997,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove394),
       (EN.Certificate.SharedKeys.v42152,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1001)]⟩,
     ⟨(blockIndex 69), (blockIndex 239), ByShape.mark69, ByShape.mark239, ByShape.template167, [
       (EN.Certificate.SharedKeys.v40998,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove394),
       (EN.Certificate.SharedKeys.v42154,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1001)]⟩,
     ⟨(blockIndex 69), (blockIndex 240), ByShape.mark69, ByShape.mark240, ByShape.template167, [
       (EN.Certificate.SharedKeys.v41000,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove394),
       (EN.Certificate.SharedKeys.v42156,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1001)]⟩,
     ⟨(blockIndex 69), (blockIndex 241), ByShape.mark69, ByShape.mark241, ByShape.template167, [
       (EN.Certificate.SharedKeys.v41002,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove394),
       (EN.Certificate.SharedKeys.v42150,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1001)]⟩,
     ⟨(blockIndex 69), (blockIndex 242), ByShape.mark69, ByShape.mark242, ByShape.template167, [
       (EN.Certificate.SharedKeys.v41003,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove394),
       (EN.Certificate.SharedKeys.v42151,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1001)]⟩,
     ⟨(blockIndex 69), (blockIndex 243), ByShape.mark69, ByShape.mark243, ByShape.template168, [
       (EN.Certificate.SharedKeys.v41143,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove403),
       (EN.Certificate.SharedKeys.v42334,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1014)]⟩,
     ⟨(blockIndex 69), (blockIndex 244), ByShape.mark69, ByShape.mark244, ByShape.template168, [
       (EN.Certificate.SharedKeys.v41144,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove403),
       (EN.Certificate.SharedKeys.v42336,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1014)]⟩,
     ⟨(blockIndex 69), (blockIndex 245), ByShape.mark69, ByShape.mark245, ByShape.template168, [
       (EN.Certificate.SharedKeys.v41145,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove403),
       (EN.Certificate.SharedKeys.v42337,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1014)]⟩,
     ⟨(blockIndex 69), (blockIndex 246), ByShape.mark69, ByShape.mark246, ByShape.template168, [
       (EN.Certificate.SharedKeys.v41146,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove403),
       (EN.Certificate.SharedKeys.v42342,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1014)]⟩,
     ⟨(blockIndex 69), (blockIndex 247), ByShape.mark69, ByShape.mark247, ByShape.template168, [
       (EN.Certificate.SharedKeys.v41147,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove403),
       (EN.Certificate.SharedKeys.v42344,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1014)]⟩,
     ⟨(blockIndex 69), (blockIndex 248), ByShape.mark69, ByShape.mark248, ByShape.template168, [
       (EN.Certificate.SharedKeys.v41146,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove404),
       (EN.Certificate.SharedKeys.v42338,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1014)]⟩,
     ⟨(blockIndex 69), (blockIndex 249), ByShape.mark69, ByShape.mark249, ByShape.template168, [
       (EN.Certificate.SharedKeys.v41148,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove403),
       (EN.Certificate.SharedKeys.v42346,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1014)]⟩,
     ⟨(blockIndex 69), (blockIndex 250), ByShape.mark69, ByShape.mark250, ByShape.template168, [
       (EN.Certificate.SharedKeys.v41148,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove404),
       (EN.Certificate.SharedKeys.v42340,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1014)]⟩,
     ⟨(blockIndex 69), (blockIndex 251), ByShape.mark69, ByShape.mark251, ByShape.template168, [
       (EN.Certificate.SharedKeys.v41149,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove404),
       (EN.Certificate.SharedKeys.v42341,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1014)]⟩,
     ⟨(blockIndex 69), (blockIndex 252), ByShape.mark69, ByShape.mark252, ByShape.template169, [
       (EN.Certificate.SharedKeys.v41264,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove407),
       (EN.Certificate.SharedKeys.v42399,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1017)]⟩,
     ⟨(blockIndex 69), (blockIndex 253), ByShape.mark69, ByShape.mark253, ByShape.template169, [
       (EN.Certificate.SharedKeys.v41266,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove407),
       (EN.Certificate.SharedKeys.v42401,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1017)]⟩,
     ⟨(blockIndex 69), (blockIndex 254), ByShape.mark69, ByShape.mark254, ByShape.template169, [
       (EN.Certificate.SharedKeys.v41268,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove407),
       (EN.Certificate.SharedKeys.v42402,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1017)]⟩,
     ⟨(blockIndex 69), (blockIndex 255), ByShape.mark69, ByShape.mark255, ByShape.template169, [
       (EN.Certificate.SharedKeys.v41265,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove407),
       (EN.Certificate.SharedKeys.v42390,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1017)]⟩,
     ⟨(blockIndex 69), (blockIndex 256), ByShape.mark69, ByShape.mark256, ByShape.template169, [
       (EN.Certificate.SharedKeys.v41270,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove407),
       (EN.Certificate.SharedKeys.v42407,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1017)]⟩,
     ⟨(blockIndex 69), (blockIndex 257), ByShape.mark69, ByShape.mark257, ByShape.template169, [
       (EN.Certificate.SharedKeys.v41272,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove407),
       (EN.Certificate.SharedKeys.v42409,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1017)]⟩,
     ⟨(blockIndex 69), (blockIndex 258), ByShape.mark69, ByShape.mark258, ByShape.template169, [
       (EN.Certificate.SharedKeys.v41269,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove407),
       (EN.Certificate.SharedKeys.v42403,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1017)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives13152
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives13184


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 69), (blockIndex 259), ByShape.mark69, ByShape.mark259, ByShape.template169, [
      (EN.Certificate.SharedKeys.v41275,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove407),
      (EN.Certificate.SharedKeys.v42411,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1017)]⟩,
     ⟨(blockIndex 69), (blockIndex 260), ByShape.mark69, ByShape.mark260, ByShape.template169, [
       (EN.Certificate.SharedKeys.v41273,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove407),
       (EN.Certificate.SharedKeys.v42405,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1017)]⟩,
     ⟨(blockIndex 69), (blockIndex 261), ByShape.mark69, ByShape.mark261, ByShape.template169, [
       (EN.Certificate.SharedKeys.v41274,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove407),
       (EN.Certificate.SharedKeys.v42406,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1017)]⟩,
     ⟨(blockIndex 69), (blockIndex 262), ByShape.mark69, ByShape.mark262, ByShape.template170, [
       (EN.Certificate.SharedKeys.v41186,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove429),
       (EN.Certificate.SharedKeys.v42454,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1047)]⟩,
     ⟨(blockIndex 69), (blockIndex 263), ByShape.mark69, ByShape.mark263, ByShape.template170, [
       (EN.Certificate.SharedKeys.v41188,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove429),
       (EN.Certificate.SharedKeys.v42457,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1047)]⟩,
     ⟨(blockIndex 69), (blockIndex 264), ByShape.mark69, ByShape.mark264, ByShape.template170, [
       (EN.Certificate.SharedKeys.v41187,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove429),
       (EN.Certificate.SharedKeys.v42456,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1047)]⟩,
     ⟨(blockIndex 69), (blockIndex 265), ByShape.mark69, ByShape.mark265, ByShape.template170, [
       (EN.Certificate.SharedKeys.v41190,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove429),
       (EN.Certificate.SharedKeys.v42462,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1047)]⟩,
     ⟨(blockIndex 69), (blockIndex 266), ByShape.mark69, ByShape.mark266, ByShape.template170, [
       (EN.Certificate.SharedKeys.v41194,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove429),
       (EN.Certificate.SharedKeys.v42466,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1047)]⟩,
     ⟨(blockIndex 69), (blockIndex 267), ByShape.mark69, ByShape.mark267, ByShape.template170, [
       (EN.Certificate.SharedKeys.v41192,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove429),
       (EN.Certificate.SharedKeys.v42464,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1047)]⟩,
     ⟨(blockIndex 69), (blockIndex 268), ByShape.mark69, ByShape.mark268, ByShape.template170, [
       (EN.Certificate.SharedKeys.v41191,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove429),
       (EN.Certificate.SharedKeys.v42458,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1047)]⟩,
     ⟨(blockIndex 69), (blockIndex 269), ByShape.mark69, ByShape.mark269, ByShape.template170, [
       (EN.Certificate.SharedKeys.v41197,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove429),
       (EN.Certificate.SharedKeys.v42461,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1047)]⟩,
     ⟨(blockIndex 69), (blockIndex 270), ByShape.mark69, ByShape.mark270, ByShape.template170, [
       (EN.Certificate.SharedKeys.v41196,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove429),
       (EN.Certificate.SharedKeys.v42460,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1047)]⟩,
     ⟨(blockIndex 69), (blockIndex 271), ByShape.mark69, ByShape.mark271, ByShape.template171, [
       (EN.Certificate.SharedKeys.v41355,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove432),
       (EN.Certificate.SharedKeys.v42511,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1051)]⟩,
     ⟨(blockIndex 69), (blockIndex 272), ByShape.mark69, ByShape.mark272, ByShape.template171, [
       (EN.Certificate.SharedKeys.v41358,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove432),
       (EN.Certificate.SharedKeys.v42514,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1051)]⟩,
     ⟨(blockIndex 69), (blockIndex 273), ByShape.mark69, ByShape.mark273, ByShape.template171, [
       (EN.Certificate.SharedKeys.v41357,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove432),
       (EN.Certificate.SharedKeys.v42513,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1051)]⟩,
     ⟨(blockIndex 69), (blockIndex 274), ByShape.mark69, ByShape.mark274, ByShape.template171, [
       (EN.Certificate.SharedKeys.v41356,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove432),
       (EN.Certificate.SharedKeys.v42504,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1051)]⟩,
     ⟨(blockIndex 69), (blockIndex 275), ByShape.mark69, ByShape.mark275, ByShape.template171, [
       (EN.Certificate.SharedKeys.v41360,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove432),
       (EN.Certificate.SharedKeys.v42519,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1051)]⟩,
     ⟨(blockIndex 69), (blockIndex 276), ByShape.mark69, ByShape.mark276, ByShape.template171, [
       (EN.Certificate.SharedKeys.v41364,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove432),
       (EN.Certificate.SharedKeys.v42523,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1051)]⟩,
     ⟨(blockIndex 69), (blockIndex 277), ByShape.mark69, ByShape.mark277, ByShape.template171, [
       (EN.Certificate.SharedKeys.v41362,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove432),
       (EN.Certificate.SharedKeys.v42521,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1051)]⟩,
     ⟨(blockIndex 69), (blockIndex 278), ByShape.mark69, ByShape.mark278, ByShape.template171, [
       (EN.Certificate.SharedKeys.v41361,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove432),
       (EN.Certificate.SharedKeys.v42515,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1051)]⟩,
     ⟨(blockIndex 69), (blockIndex 279), ByShape.mark69, ByShape.mark279, ByShape.template171, [
       (EN.Certificate.SharedKeys.v41367,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove432),
       (EN.Certificate.SharedKeys.v42518,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1051)]⟩,
     ⟨(blockIndex 69), (blockIndex 280), ByShape.mark69, ByShape.mark280, ByShape.template171, [
       (EN.Certificate.SharedKeys.v41366,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove432),
       (EN.Certificate.SharedKeys.v42517,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1051)]⟩,
     ⟨(blockIndex 69), (blockIndex 281), ByShape.mark69, ByShape.mark281, ByShape.template172, [
       (EN.Certificate.SharedKeys.v41924,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove439),
       (EN.Certificate.SharedKeys.v42620,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1060)]⟩,
     ⟨(blockIndex 69), (blockIndex 282), ByShape.mark69, ByShape.mark282, ByShape.template172, [
       (EN.Certificate.SharedKeys.v41925,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove439),
       (EN.Certificate.SharedKeys.v42622,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1060)]⟩,
     ⟨(blockIndex 69), (blockIndex 283), ByShape.mark69, ByShape.mark283, ByShape.template172, [
       (EN.Certificate.SharedKeys.v41926,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove439),
       (EN.Certificate.SharedKeys.v42623,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1060)]⟩,
     ⟨(blockIndex 69), (blockIndex 284), ByShape.mark69, ByShape.mark284, ByShape.template172, [
       (EN.Certificate.SharedKeys.v41927,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove439),
       (EN.Certificate.SharedKeys.v42624,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1060)]⟩,
     ⟨(blockIndex 69), (blockIndex 285), ByShape.mark69, ByShape.mark285, ByShape.template172, [
       (EN.Certificate.SharedKeys.v41928,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove439),
       (EN.Certificate.SharedKeys.v42626,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1060)]⟩,
     ⟨(blockIndex 69), (blockIndex 286), ByShape.mark69, ByShape.mark286, ByShape.template172, [
       (EN.Certificate.SharedKeys.v41927,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove440),
       (EN.Certificate.SharedKeys.v42565,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1060)]⟩,
     ⟨(blockIndex 69), (blockIndex 287), ByShape.mark69, ByShape.mark287, ByShape.template172, [
       (EN.Certificate.SharedKeys.v41930,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove439),
       (EN.Certificate.SharedKeys.v42628,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1060)]⟩,
     ⟨(blockIndex 69), (blockIndex 288), ByShape.mark69, ByShape.mark288, ByShape.template172, [
       (EN.Certificate.SharedKeys.v41929,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove439),
       (EN.Certificate.SharedKeys.v42578,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1060)]⟩,
     ⟨(blockIndex 69), (blockIndex 289), ByShape.mark69, ByShape.mark289, ByShape.template172, [
       (EN.Certificate.SharedKeys.v41930,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove440),
       (EN.Certificate.SharedKeys.v42601,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1060)]⟩,
     ⟨(blockIndex 69), (blockIndex 290), ByShape.mark69, ByShape.mark290, ByShape.template172, [
       (EN.Certificate.SharedKeys.v41931,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove440),
       (EN.Certificate.SharedKeys.v42611,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1060)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives13184
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives13216


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 69), (blockIndex 291), ByShape.mark69, ByShape.mark291, ByShape.template173, [
      (EN.Certificate.SharedKeys.v41975,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove442),
      (EN.Certificate.SharedKeys.v42740,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1063)]⟩,
     ⟨(blockIndex 69), (blockIndex 292), ByShape.mark69, ByShape.mark292, ByShape.template173, [
       (EN.Certificate.SharedKeys.v41977,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove442),
       (EN.Certificate.SharedKeys.v42742,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1063)]⟩,
     ⟨(blockIndex 69), (blockIndex 293), ByShape.mark69, ByShape.mark293, ByShape.template173, [
       (EN.Certificate.SharedKeys.v41979,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove442),
       (EN.Certificate.SharedKeys.v42743,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1063)]⟩,
     ⟨(blockIndex 69), (blockIndex 294), ByShape.mark69, ByShape.mark294, ByShape.template173, [
       (EN.Certificate.SharedKeys.v41976,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove442),
       (EN.Certificate.SharedKeys.v42671,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1063)]⟩,
     ⟨(blockIndex 69), (blockIndex 295), ByShape.mark69, ByShape.mark295, ByShape.template173, [
       (EN.Certificate.SharedKeys.v41981,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove442),
       (EN.Certificate.SharedKeys.v42744,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1063)]⟩,
     ⟨(blockIndex 69), (blockIndex 296), ByShape.mark69, ByShape.mark296, ByShape.template173, [
       (EN.Certificate.SharedKeys.v41983,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove442),
       (EN.Certificate.SharedKeys.v42746,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1063)]⟩,
     ⟨(blockIndex 69), (blockIndex 297), ByShape.mark69, ByShape.mark297, ByShape.template173, [
       (EN.Certificate.SharedKeys.v41980,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove442),
       (EN.Certificate.SharedKeys.v42685,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1063)]⟩,
     ⟨(blockIndex 69), (blockIndex 298), ByShape.mark69, ByShape.mark298, ByShape.template173, [
       (EN.Certificate.SharedKeys.v41987,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove442),
       (EN.Certificate.SharedKeys.v42748,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1063)]⟩,
     ⟨(blockIndex 69), (blockIndex 299), ByShape.mark69, ByShape.mark299, ByShape.template173, [
       (EN.Certificate.SharedKeys.v41984,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove442),
       (EN.Certificate.SharedKeys.v42698,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1063)]⟩,
     ⟨(blockIndex 69), (blockIndex 300), ByShape.mark69, ByShape.mark300, ByShape.template173, [
       (EN.Certificate.SharedKeys.v41985,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove442),
       (EN.Certificate.SharedKeys.v42721,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1063)]⟩,
     ⟨(blockIndex 69), (blockIndex 301), ByShape.mark69, ByShape.mark301, ByShape.template173, [
       (EN.Certificate.SharedKeys.v41986,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove442),
       (EN.Certificate.SharedKeys.v42731,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1063)]⟩,
     ⟨(blockIndex 70), (blockIndex 70), ByShape.mark70, ByShape.mark70, ByShape.template144, [
       (EN.Certificate.SharedKeys.v21320,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove125),
       (EN.Certificate.SharedKeys.v31951,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove719)]⟩,
     ⟨(blockIndex 70), (blockIndex 71), ByShape.mark70, ByShape.mark71, ByShape.template144, [
       (EN.Certificate.SharedKeys.v21321,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove125),
       (EN.Certificate.SharedKeys.v31952,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove719)]⟩,
     ⟨(blockIndex 70), (blockIndex 72), ByShape.mark70, ByShape.mark72, ByShape.template144, [
       (EN.Certificate.SharedKeys.v21311,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove126),
       (EN.Certificate.SharedKeys.v31941,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove720)]⟩,
     ⟨(blockIndex 70), (blockIndex 73), ByShape.mark70, ByShape.mark73, ByShape.template144, [
       (EN.Certificate.SharedKeys.v21322,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove125),
       (EN.Certificate.SharedKeys.v31953,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove719)]⟩,
     ⟨(blockIndex 70), (blockIndex 74), ByShape.mark70, ByShape.mark74, ByShape.template144, [
       (EN.Certificate.SharedKeys.v21324,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove125),
       (EN.Certificate.SharedKeys.v31955,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove719)]⟩,
     ⟨(blockIndex 70), (blockIndex 75), ByShape.mark70, ByShape.mark75, ByShape.template144, [
       (EN.Certificate.SharedKeys.v21323,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove126),
       (EN.Certificate.SharedKeys.v31954,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove720)]⟩,
     ⟨(blockIndex 70), (blockIndex 76), ByShape.mark70, ByShape.mark76, ByShape.template144, [
       (EN.Certificate.SharedKeys.v21326,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove125),
       (EN.Certificate.SharedKeys.v31957,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove719)]⟩,
     ⟨(blockIndex 70), (blockIndex 77), ByShape.mark70, ByShape.mark77, ByShape.template144, [
       (EN.Certificate.SharedKeys.v21325,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove126),
       (EN.Certificate.SharedKeys.v31956,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove720)]⟩,
     ⟨(blockIndex 70), (blockIndex 78), ByShape.mark70, ByShape.mark78, ByShape.template145, [
       (EN.Certificate.SharedKeys.v10427,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 70), (blockIndex 79), ByShape.mark70, ByShape.mark79, ByShape.template146, [
       (EN.Certificate.SharedKeys.v26600,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove152),
       (EN.Certificate.SharedKeys.v33202,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove738)]⟩,
     ⟨(blockIndex 70), (blockIndex 80), ByShape.mark70, ByShape.mark80, ByShape.template145, [
       (EN.Certificate.SharedKeys.v10532,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 70), (blockIndex 81), ByShape.mark70, ByShape.mark81, ByShape.template146, [
       (EN.Certificate.SharedKeys.v26597,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove152),
       (EN.Certificate.SharedKeys.v33199,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove738)]⟩,
     ⟨(blockIndex 70), (blockIndex 82), ByShape.mark70, ByShape.mark82, ByShape.template145, [
       (EN.Certificate.SharedKeys.v10539,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 70), (blockIndex 83), ByShape.mark70, ByShape.mark83, ByShape.template146, [
       (EN.Certificate.SharedKeys.v26605,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove152),
       (EN.Certificate.SharedKeys.v33205,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove738)]⟩,
     ⟨(blockIndex 70), (blockIndex 84), ByShape.mark70, ByShape.mark84, ByShape.template145, [
       (EN.Certificate.SharedKeys.v10546,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 70), (blockIndex 85), ByShape.mark70, ByShape.mark85, ByShape.template146, [
       (EN.Certificate.SharedKeys.v26602,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove152),
       (EN.Certificate.SharedKeys.v33204,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove738)]⟩,
     ⟨(blockIndex 70), (blockIndex 86), ByShape.mark70, ByShape.mark86, ByShape.template145, [
       (EN.Certificate.SharedKeys.v10560,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 70), (blockIndex 87), ByShape.mark70, ByShape.mark87, ByShape.template146, [
       (EN.Certificate.SharedKeys.v26603,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove152),
       (EN.Certificate.SharedKeys.v33203,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove738)]⟩,
     ⟨(blockIndex 70), (blockIndex 88), ByShape.mark70, ByShape.mark88, ByShape.template145, [
       (EN.Certificate.SharedKeys.v10574,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 70), (blockIndex 89), ByShape.mark70, ByShape.mark89, ByShape.template146, [
       (EN.Certificate.SharedKeys.v26598,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove152),
       (EN.Certificate.SharedKeys.v33200,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove738)]⟩,
     ⟨(blockIndex 70), (blockIndex 90), ByShape.mark70, ByShape.mark90, ByShape.template146, [
       (EN.Certificate.SharedKeys.v26599,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove152),
       (EN.Certificate.SharedKeys.v33201,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove738)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives13216
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives13248


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 70), (blockIndex 91), ByShape.mark70, ByShape.mark91, ByShape.template147, [
      (EN.Certificate.SharedKeys.v28589,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove155),
      (EN.Certificate.SharedKeys.v37318,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove743)]⟩,
     ⟨(blockIndex 70), (blockIndex 92), ByShape.mark70, ByShape.mark92, ByShape.template147, [
       (EN.Certificate.SharedKeys.v28599,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove155),
       (EN.Certificate.SharedKeys.v37339,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove743)]⟩,
     ⟨(blockIndex 70), (blockIndex 93), ByShape.mark70, ByShape.mark93, ByShape.template147, [
       (EN.Certificate.SharedKeys.v28602,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove155),
       (EN.Certificate.SharedKeys.v37341,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove743)]⟩,
     ⟨(blockIndex 70), (blockIndex 94), ByShape.mark70, ByShape.mark94, ByShape.template147, [
       (EN.Certificate.SharedKeys.v28601,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove155),
       (EN.Certificate.SharedKeys.v37340,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove743)]⟩,
     ⟨(blockIndex 70), (blockIndex 95), ByShape.mark70, ByShape.mark95, ByShape.template147, [
       (EN.Certificate.SharedKeys.v28603,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove155),
       (EN.Certificate.SharedKeys.v37343,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove743)]⟩,
     ⟨(blockIndex 70), (blockIndex 96), ByShape.mark70, ByShape.mark96, ByShape.template147, [
       (EN.Certificate.SharedKeys.v28605,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove155),
       (EN.Certificate.SharedKeys.v37344,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove743)]⟩,
     ⟨(blockIndex 70), (blockIndex 97), ByShape.mark70, ByShape.mark97, ByShape.template147, [
       (EN.Certificate.SharedKeys.v28606,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove155),
       (EN.Certificate.SharedKeys.v37347,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove743)]⟩,
     ⟨(blockIndex 70), (blockIndex 98), ByShape.mark70, ByShape.mark98, ByShape.template147, [
       (EN.Certificate.SharedKeys.v28607,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove155),
       (EN.Certificate.SharedKeys.v37348,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove743)]⟩,
     ⟨(blockIndex 70), (blockIndex 99), ByShape.mark70, ByShape.mark99, ByShape.template148, [
       (EN.Certificate.SharedKeys.v27970,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove163),
       (EN.Certificate.SharedKeys.v35788,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove759)]⟩,
     ⟨(blockIndex 70), (blockIndex 100), ByShape.mark70, ByShape.mark100, ByShape.template148, [
       (EN.Certificate.SharedKeys.v28010,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove163),
       (EN.Certificate.SharedKeys.v35818,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove759)]⟩,
     ⟨(blockIndex 70), (blockIndex 101), ByShape.mark70, ByShape.mark101, ByShape.template148, [
       (EN.Certificate.SharedKeys.v28012,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove163),
       (EN.Certificate.SharedKeys.v35820,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove759)]⟩,
     ⟨(blockIndex 70), (blockIndex 102), ByShape.mark70, ByShape.mark102, ByShape.template148, [
       (EN.Certificate.SharedKeys.v27980,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove163),
       (EN.Certificate.SharedKeys.v35803,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove759)]⟩,
     ⟨(blockIndex 70), (blockIndex 103), ByShape.mark70, ByShape.mark103, ByShape.template148, [
       (EN.Certificate.SharedKeys.v28004,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove163),
       (EN.Certificate.SharedKeys.v35795,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove759)]⟩,
     ⟨(blockIndex 70), (blockIndex 104), ByShape.mark70, ByShape.mark104, ByShape.template148, [
       (EN.Certificate.SharedKeys.v27997,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove163),
       (EN.Certificate.SharedKeys.v35803,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove760)]⟩,
     ⟨(blockIndex 70), (blockIndex 105), ByShape.mark70, ByShape.mark105, ByShape.template148, [
       (EN.Certificate.SharedKeys.v28013,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove163),
       (EN.Certificate.SharedKeys.v35819,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove759)]⟩,
     ⟨(blockIndex 70), (blockIndex 106), ByShape.mark70, ByShape.mark106, ByShape.template148, [
       (EN.Certificate.SharedKeys.v28014,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove163),
       (EN.Certificate.SharedKeys.v35819,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove760)]⟩,
     ⟨(blockIndex 70), (blockIndex 107), ByShape.mark70, ByShape.mark107, ByShape.template149, [
       (EN.Certificate.SharedKeys.v30025,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove165),
       (EN.Certificate.SharedKeys.v37648,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove762)]⟩,
     ⟨(blockIndex 70), (blockIndex 108), ByShape.mark70, ByShape.mark108, ByShape.template149, [
       (EN.Certificate.SharedKeys.v30031,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove165),
       (EN.Certificate.SharedKeys.v37675,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove762)]⟩,
     ⟨(blockIndex 70), (blockIndex 109), ByShape.mark70, ByShape.mark109, ByShape.template149, [
       (EN.Certificate.SharedKeys.v30034,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove165),
       (EN.Certificate.SharedKeys.v37676,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove762)]⟩,
     ⟨(blockIndex 70), (blockIndex 110), ByShape.mark70, ByShape.mark110, ByShape.template149, [
       (EN.Certificate.SharedKeys.v30032,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove165),
       (EN.Certificate.SharedKeys.v37655,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove762)]⟩,
     ⟨(blockIndex 70), (blockIndex 111), ByShape.mark70, ByShape.mark111, ByShape.template149, [
       (EN.Certificate.SharedKeys.v30035,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove165),
       (EN.Certificate.SharedKeys.v37677,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove762)]⟩,
     ⟨(blockIndex 70), (blockIndex 112), ByShape.mark70, ByShape.mark112, ByShape.template149, [
       (EN.Certificate.SharedKeys.v30038,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove165),
       (EN.Certificate.SharedKeys.v37678,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove762)]⟩,
     ⟨(blockIndex 70), (blockIndex 113), ByShape.mark70, ByShape.mark113, ByShape.template149, [
       (EN.Certificate.SharedKeys.v30036,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove165),
       (EN.Certificate.SharedKeys.v37669,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove763)]⟩,
     ⟨(blockIndex 70), (blockIndex 114), ByShape.mark70, ByShape.mark114, ByShape.template149, [
       (EN.Certificate.SharedKeys.v30039,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove165),
       (EN.Certificate.SharedKeys.v37682,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove762)]⟩,
     ⟨(blockIndex 70), (blockIndex 115), ByShape.mark70, ByShape.mark115, ByShape.template149, [
       (EN.Certificate.SharedKeys.v30041,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove165),
       (EN.Certificate.SharedKeys.v37680,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove762)]⟩,
     ⟨(blockIndex 70), (blockIndex 116), ByShape.mark70, ByShape.mark116, ByShape.template150, [
       (EN.Certificate.SharedKeys.v32643,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove198),
       (EN.Certificate.SharedKeys.v39191,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove781)]⟩,
     ⟨(blockIndex 70), (blockIndex 117), ByShape.mark70, ByShape.mark117, ByShape.template150, [
       (EN.Certificate.SharedKeys.v32653,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove198),
       (EN.Certificate.SharedKeys.v39212,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove781)]⟩,
     ⟨(blockIndex 70), (blockIndex 118), ByShape.mark70, ByShape.mark118, ByShape.template150, [
       (EN.Certificate.SharedKeys.v32655,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove198),
       (EN.Certificate.SharedKeys.v39213,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove781)]⟩,
     ⟨(blockIndex 70), (blockIndex 119), ByShape.mark70, ByShape.mark119, ByShape.template150, [
       (EN.Certificate.SharedKeys.v32656,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove198),
       (EN.Certificate.SharedKeys.v39214,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove781)]⟩,
     ⟨(blockIndex 70), (blockIndex 120), ByShape.mark70, ByShape.mark120, ByShape.template150, [
       (EN.Certificate.SharedKeys.v32658,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove198),
       (EN.Certificate.SharedKeys.v39216,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove781)]⟩,
     ⟨(blockIndex 70), (blockIndex 121), ByShape.mark70, ByShape.mark121, ByShape.template150, [
       (EN.Certificate.SharedKeys.v32659,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove198),
       (EN.Certificate.SharedKeys.v39219,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove781)]⟩,
     ⟨(blockIndex 70), (blockIndex 122), ByShape.mark70, ByShape.mark122, ByShape.template150, [
       (EN.Certificate.SharedKeys.v32660,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove198),
       (EN.Certificate.SharedKeys.v39217,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove781)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives13248
end
end
end
