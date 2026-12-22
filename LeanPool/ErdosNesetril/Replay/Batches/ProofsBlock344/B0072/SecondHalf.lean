/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Replay.Batches.ProofsBlock344.B0072.FirstHalf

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
section
section
section
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives4832


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 32), (blockIndex 224), ByShape.mark32, ByShape.mark224, ByShape.template400, [
      (EN.Certificate.SharedKeys.v29422,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove292),
      (EN.Certificate.SharedKeys.v35967,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove893)]⟩,
     ⟨(blockIndex 32), (blockIndex 225), ByShape.mark32, ByShape.mark225, ByShape.template400, [
       (EN.Certificate.SharedKeys.v29424,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove292),
       (EN.Certificate.SharedKeys.v35968,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove893)]⟩,
     ⟨(blockIndex 32), (blockIndex 262), ByShape.mark32, ByShape.mark262, ByShape.template401, [
       (EN.Certificate.SharedKeys.v33336,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove411),
       (EN.Certificate.SharedKeys.v36267,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1023)]⟩,
     ⟨(blockIndex 32), (blockIndex 263), ByShape.mark32, ByShape.mark263, ByShape.template401, [
       (EN.Certificate.SharedKeys.v33337,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove411),
       (EN.Certificate.SharedKeys.v36268,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1023)]⟩,
     ⟨(blockIndex 32), (blockIndex 264), ByShape.mark32, ByShape.mark264, ByShape.template401, [
       (EN.Certificate.SharedKeys.v33338,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove411),
       (EN.Certificate.SharedKeys.v36269,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1023)]⟩,
     ⟨(blockIndex 32), (blockIndex 267), ByShape.mark32, ByShape.mark267, ByShape.template401, [
       (EN.Certificate.SharedKeys.v33342,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove411),
       (EN.Certificate.SharedKeys.v36270,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1023)]⟩,
     ⟨(blockIndex 32), (blockIndex 268), ByShape.mark32, ByShape.mark268, ByShape.template401, [
       (EN.Certificate.SharedKeys.v33340,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove411),
       (EN.Certificate.SharedKeys.v36254,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1023)]⟩,
     ⟨(blockIndex 32), (blockIndex 270), ByShape.mark32, ByShape.mark270, ByShape.template401, [
       (EN.Certificate.SharedKeys.v33341,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove411),
       (EN.Certificate.SharedKeys.v36262,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1023)]⟩,
     ⟨(blockIndex 32), (blockIndex 271), ByShape.mark32, ByShape.mark271, ByShape.template402, [
       (EN.Certificate.SharedKeys.v33440,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove413),
       (EN.Certificate.SharedKeys.v36319,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1027)]⟩,
     ⟨(blockIndex 32), (blockIndex 272), ByShape.mark32, ByShape.mark272, ByShape.template402, [
       (EN.Certificate.SharedKeys.v33442,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove413),
       (EN.Certificate.SharedKeys.v36320,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1027)]⟩,
     ⟨(blockIndex 32), (blockIndex 273), ByShape.mark32, ByShape.mark273, ByShape.template402, [
       (EN.Certificate.SharedKeys.v33443,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove413),
       (EN.Certificate.SharedKeys.v36321,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1027)]⟩,
     ⟨(blockIndex 32), (blockIndex 274), ByShape.mark32, ByShape.mark274, ByShape.template402, [
       (EN.Certificate.SharedKeys.v33441,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove413),
       (EN.Certificate.SharedKeys.v36286,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1027)]⟩,
     ⟨(blockIndex 32), (blockIndex 275), ByShape.mark32, ByShape.mark275, ByShape.template402, [
       (EN.Certificate.SharedKeys.v33445,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove413),
       (EN.Certificate.SharedKeys.v36322,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1027)]⟩,
     ⟨(blockIndex 32), (blockIndex 276), ByShape.mark32, ByShape.mark276, ByShape.template402, [
       (EN.Certificate.SharedKeys.v33446,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove413),
       (EN.Certificate.SharedKeys.v36323,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1027)]⟩,
     ⟨(blockIndex 32), (blockIndex 277), ByShape.mark32, ByShape.mark277, ByShape.template402, [
       (EN.Certificate.SharedKeys.v33451,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove413),
       (EN.Certificate.SharedKeys.v36324,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1027)]⟩,
     ⟨(blockIndex 32), (blockIndex 278), ByShape.mark32, ByShape.mark278, ByShape.template402, [
       (EN.Certificate.SharedKeys.v33448,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove413),
       (EN.Certificate.SharedKeys.v36295,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1027)]⟩,
     ⟨(blockIndex 32), (blockIndex 279), ByShape.mark32, ByShape.mark279, ByShape.template402, [
       (EN.Certificate.SharedKeys.v33449,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove413),
       (EN.Certificate.SharedKeys.v36303,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1027)]⟩,
     ⟨(blockIndex 32), (blockIndex 280), ByShape.mark32, ByShape.mark280, ByShape.template402, [
       (EN.Certificate.SharedKeys.v33450,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove413),
       (EN.Certificate.SharedKeys.v36311,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1027)]⟩,
     ⟨(blockIndex 32), (blockIndex 291), ByShape.mark32, ByShape.mark291, ByShape.template403, [
       (EN.Certificate.SharedKeys.v33975,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove417),
       (EN.Certificate.SharedKeys.v36370,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1033)]⟩,
     ⟨(blockIndex 32), (blockIndex 292), ByShape.mark32, ByShape.mark292, ByShape.template403, [
       (EN.Certificate.SharedKeys.v33977,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove417),
       (EN.Certificate.SharedKeys.v36371,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1033)]⟩,
     ⟨(blockIndex 32), (blockIndex 293), ByShape.mark32, ByShape.mark293, ByShape.template403, [
       (EN.Certificate.SharedKeys.v33978,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove417),
       (EN.Certificate.SharedKeys.v36372,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1033)]⟩,
     ⟨(blockIndex 32), (blockIndex 294), ByShape.mark32, ByShape.mark294, ByShape.template403, [
       (EN.Certificate.SharedKeys.v33976,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove417),
       (EN.Certificate.SharedKeys.v36348,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1033)]⟩,
     ⟨(blockIndex 32), (blockIndex 298), ByShape.mark32, ByShape.mark298, ByShape.template403, [
       (EN.Certificate.SharedKeys.v33982,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove417),
       (EN.Certificate.SharedKeys.v36373,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1033)]⟩,
     ⟨(blockIndex 32), (blockIndex 299), ByShape.mark32, ByShape.mark299, ByShape.template403, [
       (EN.Certificate.SharedKeys.v33980,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove417),
       (EN.Certificate.SharedKeys.v36357,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1033)]⟩,
     ⟨(blockIndex 32), (blockIndex 301), ByShape.mark32, ByShape.mark301, ByShape.template403, [
       (EN.Certificate.SharedKeys.v33981,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove417),
       (EN.Certificate.SharedKeys.v36365,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1033)]⟩,
     ⟨(blockIndex 33), (blockIndex 33), ByShape.mark33, ByShape.mark33, ByShape.template384, [
       (EN.Certificate.SharedKeys.v17557,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove80),
       (EN.Certificate.SharedKeys.v25467,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove690)]⟩,
     ⟨(blockIndex 33), (blockIndex 34), ByShape.mark33, ByShape.mark34, ByShape.template384, [
       (EN.Certificate.SharedKeys.v17558,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove80),
       (EN.Certificate.SharedKeys.v25468,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove690)]⟩,
     ⟨(blockIndex 33), (blockIndex 35), ByShape.mark33, ByShape.mark35, ByShape.template384, [
       (EN.Certificate.SharedKeys.v17558,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove83),
       (EN.Certificate.SharedKeys.v25459,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove691)]⟩,
     ⟨(blockIndex 33), (blockIndex 36), ByShape.mark33, ByShape.mark36, ByShape.template384, [
       (EN.Certificate.SharedKeys.v17559,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove80),
       (EN.Certificate.SharedKeys.v25469,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove690)]⟩,
     ⟨(blockIndex 33), (blockIndex 37), ByShape.mark33, ByShape.mark37, ByShape.template384, [
       (EN.Certificate.SharedKeys.v17560,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove80),
       (EN.Certificate.SharedKeys.v25470,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove690)]⟩,
     ⟨(blockIndex 33), (blockIndex 38), ByShape.mark33, ByShape.mark38, ByShape.template384, [
       (EN.Certificate.SharedKeys.v17560,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove83),
       (EN.Certificate.SharedKeys.v25461,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove693)]⟩,
     ⟨(blockIndex 33), (blockIndex 39), ByShape.mark33, ByShape.mark39, ByShape.template384, [
       (EN.Certificate.SharedKeys.v17561,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove80),
       (EN.Certificate.SharedKeys.v25471,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove690)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives4832
end
end

section
section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives4864


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 33), (blockIndex 40), ByShape.mark33, ByShape.mark40, ByShape.template385, [
      (EN.Certificate.SharedKeys.v07634,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 33), (blockIndex 41), ByShape.mark33, ByShape.mark41, ByShape.template386, [
       (EN.Certificate.SharedKeys.v19455,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove91),
       (EN.Certificate.SharedKeys.v27816,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove697)]⟩,
     ⟨(blockIndex 33), (blockIndex 42), ByShape.mark33, ByShape.mark42, ByShape.template385, [
       (EN.Certificate.SharedKeys.v07651,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 33), (blockIndex 43), ByShape.mark33, ByShape.mark43, ByShape.template386, [
       (EN.Certificate.SharedKeys.v19462,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove91),
       (EN.Certificate.SharedKeys.v27840,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove697)]⟩,
     ⟨(blockIndex 33), (blockIndex 44), ByShape.mark33, ByShape.mark44, ByShape.template385, [
       (EN.Certificate.SharedKeys.v07658,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 33), (blockIndex 45), ByShape.mark33, ByShape.mark45, ByShape.template386, [
       (EN.Certificate.SharedKeys.v19459,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove91),
       (EN.Certificate.SharedKeys.v27833,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove697)]⟩,
     ⟨(blockIndex 33), (blockIndex 46), ByShape.mark33, ByShape.mark46, ByShape.template385, [
       (EN.Certificate.SharedKeys.v07663,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove6)]⟩,
     ⟨(blockIndex 33), (blockIndex 47), ByShape.mark33, ByShape.mark47, ByShape.template386, [
       (EN.Certificate.SharedKeys.v19440,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove91),
       (EN.Certificate.SharedKeys.v27841,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove697)]⟩,
     ⟨(blockIndex 33), (blockIndex 48), ByShape.mark33, ByShape.mark48, ByShape.template385, [
       (EN.Certificate.SharedKeys.v07669,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 33), (blockIndex 49), ByShape.mark33, ByShape.mark49, ByShape.template386, [
       (EN.Certificate.SharedKeys.v19463,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove91),
       (EN.Certificate.SharedKeys.v27845,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove697)]⟩,
     ⟨(blockIndex 33), (blockIndex 50), ByShape.mark33, ByShape.mark50, ByShape.template385, [
       (EN.Certificate.SharedKeys.v07675,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 33), (blockIndex 51), ByShape.mark33, ByShape.mark51, ByShape.template386, [
       (EN.Certificate.SharedKeys.v19446,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove91),
       (EN.Certificate.SharedKeys.v27843,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove697)]⟩,
     ⟨(blockIndex 33), (blockIndex 52), ByShape.mark33, ByShape.mark52, ByShape.template386, [
       (EN.Certificate.SharedKeys.v19451,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove91),
       (EN.Certificate.SharedKeys.v27842,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove697)]⟩,
     ⟨(blockIndex 33), (blockIndex 53), ByShape.mark33, ByShape.mark53, ByShape.template387, [
       (EN.Certificate.SharedKeys.v19953,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove93),
       (EN.Certificate.SharedKeys.v27968,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove698)]⟩,
     ⟨(blockIndex 33), (blockIndex 54), ByShape.mark33, ByShape.mark54, ByShape.template387, [
       (EN.Certificate.SharedKeys.v19958,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove93),
       (EN.Certificate.SharedKeys.v27995,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove698)]⟩,
     ⟨(blockIndex 33), (blockIndex 55), ByShape.mark33, ByShape.mark55, ByShape.template387, [
       (EN.Certificate.SharedKeys.v19960,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove93),
       (EN.Certificate.SharedKeys.v27996,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove698)]⟩,
     ⟨(blockIndex 33), (blockIndex 56), ByShape.mark33, ByShape.mark56, ByShape.template387, [
       (EN.Certificate.SharedKeys.v19959,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove93),
       (EN.Certificate.SharedKeys.v27978,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove698)]⟩,
     ⟨(blockIndex 33), (blockIndex 57), ByShape.mark33, ByShape.mark57, ByShape.template387, [
       (EN.Certificate.SharedKeys.v19961,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove93),
       (EN.Certificate.SharedKeys.v27997,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove698)]⟩,
     ⟨(blockIndex 33), (blockIndex 58), ByShape.mark33, ByShape.mark58, ByShape.template387, [
       (EN.Certificate.SharedKeys.v19962,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove93),
       (EN.Certificate.SharedKeys.v27999,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove698)]⟩,
     ⟨(blockIndex 33), (blockIndex 59), ByShape.mark33, ByShape.mark59, ByShape.template387, [
       (EN.Certificate.SharedKeys.v19963,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove93),
       (EN.Certificate.SharedKeys.v28001,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove698)]⟩,
     ⟨(blockIndex 33), (blockIndex 60), ByShape.mark33, ByShape.mark60, ByShape.template387, [
       (EN.Certificate.SharedKeys.v19964,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove93),
       (EN.Certificate.SharedKeys.v28000,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove698)]⟩,
     ⟨(blockIndex 33), (blockIndex 61), ByShape.mark33, ByShape.mark61, ByShape.template388, [
       (EN.Certificate.SharedKeys.v20170,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove99),
       (EN.Certificate.SharedKeys.v29139,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove703)]⟩,
     ⟨(blockIndex 33), (blockIndex 62), ByShape.mark33, ByShape.mark62, ByShape.template388, [
       (EN.Certificate.SharedKeys.v20194,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove99),
       (EN.Certificate.SharedKeys.v29158,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove703)]⟩,
     ⟨(blockIndex 33), (blockIndex 63), ByShape.mark33, ByShape.mark63, ByShape.template388, [
       (EN.Certificate.SharedKeys.v20195,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove99),
       (EN.Certificate.SharedKeys.v29159,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove703)]⟩,
     ⟨(blockIndex 33), (blockIndex 64), ByShape.mark33, ByShape.mark64, ByShape.template388, [
       (EN.Certificate.SharedKeys.v20177,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove99),
       (EN.Certificate.SharedKeys.v29160,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove703)]⟩,
     ⟨(blockIndex 33), (blockIndex 65), ByShape.mark33, ByShape.mark65, ByShape.template388, [
       (EN.Certificate.SharedKeys.v20189,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove99),
       (EN.Certificate.SharedKeys.v29163,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove703)]⟩,
     ⟨(blockIndex 33), (blockIndex 66), ByShape.mark33, ByShape.mark66, ByShape.template388, [
       (EN.Certificate.SharedKeys.v20183,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove99),
       (EN.Certificate.SharedKeys.v29161,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove703)]⟩,
     ⟨(blockIndex 33), (blockIndex 67), ByShape.mark33, ByShape.mark67, ByShape.template388, [
       (EN.Certificate.SharedKeys.v20196,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove99),
       (EN.Certificate.SharedKeys.v29165,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove703)]⟩,
     ⟨(blockIndex 33), (blockIndex 68), ByShape.mark33, ByShape.mark68, ByShape.template388, [
       (EN.Certificate.SharedKeys.v20197,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove99),
       (EN.Certificate.SharedKeys.v29164,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove703)]⟩,
     ⟨(blockIndex 33), (blockIndex 69), ByShape.mark33, ByShape.mark69, ByShape.template389, [
       (EN.Certificate.SharedKeys.v20504,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove101),
       (EN.Certificate.SharedKeys.v29416,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove704)]⟩,
     ⟨(blockIndex 33), (blockIndex 70), ByShape.mark33, ByShape.mark70, ByShape.template389, [
       (EN.Certificate.SharedKeys.v20519,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove101),
       (EN.Certificate.SharedKeys.v29446,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove704)]⟩,
     ⟨(blockIndex 33), (blockIndex 71), ByShape.mark33, ByShape.mark71, ByShape.template389, [
       (EN.Certificate.SharedKeys.v20520,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove101),
       (EN.Certificate.SharedKeys.v29447,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove704)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives4864
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives4896


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 33), (blockIndex 72), ByShape.mark33, ByShape.mark72, ByShape.template389, [
      (EN.Certificate.SharedKeys.v20512,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove101),
      (EN.Certificate.SharedKeys.v29427,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove704)]⟩,
     ⟨(blockIndex 33), (blockIndex 73), ByShape.mark33, ByShape.mark73, ByShape.template389, [
       (EN.Certificate.SharedKeys.v20521,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove101),
       (EN.Certificate.SharedKeys.v29448,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove704)]⟩,
     ⟨(blockIndex 33), (blockIndex 74), ByShape.mark33, ByShape.mark74, ByShape.template389, [
       (EN.Certificate.SharedKeys.v20523,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove101),
       (EN.Certificate.SharedKeys.v29451,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove704)]⟩,
     ⟨(blockIndex 33), (blockIndex 75), ByShape.mark33, ByShape.mark75, ByShape.template389, [
       (EN.Certificate.SharedKeys.v20522,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove101),
       (EN.Certificate.SharedKeys.v29449,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove704)]⟩,
     ⟨(blockIndex 33), (blockIndex 76), ByShape.mark33, ByShape.mark76, ByShape.template389, [
       (EN.Certificate.SharedKeys.v20525,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove101),
       (EN.Certificate.SharedKeys.v29453,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove704)]⟩,
     ⟨(blockIndex 33), (blockIndex 77), ByShape.mark33, ByShape.mark77, ByShape.template389, [
       (EN.Certificate.SharedKeys.v20524,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove101),
       (EN.Certificate.SharedKeys.v29452,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove704)]⟩,
     ⟨(blockIndex 33), (blockIndex 78), ByShape.mark33, ByShape.mark78, ByShape.template404, [
       (EN.Certificate.SharedKeys.v07633,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 33), (blockIndex 79), ByShape.mark33, ByShape.mark79, ByShape.template405, [
       (EN.Certificate.SharedKeys.v19438,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove130),
       (EN.Certificate.SharedKeys.v27817,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove723)]⟩,
     ⟨(blockIndex 33), (blockIndex 80), ByShape.mark33, ByShape.mark80, ByShape.template404, [
       (EN.Certificate.SharedKeys.v07650,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 33), (blockIndex 81), ByShape.mark33, ByShape.mark81, ByShape.template405, [
       (EN.Certificate.SharedKeys.v19435,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove130),
       (EN.Certificate.SharedKeys.v27847,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove723)]⟩,
     ⟨(blockIndex 33), (blockIndex 82), ByShape.mark33, ByShape.mark82, ByShape.template404, [
       (EN.Certificate.SharedKeys.v07657,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 33), (blockIndex 83), ByShape.mark33, ByShape.mark83, ByShape.template405, [
       (EN.Certificate.SharedKeys.v19441,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove130),
       (EN.Certificate.SharedKeys.v27851,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove723)]⟩,
     ⟨(blockIndex 33), (blockIndex 84), ByShape.mark33, ByShape.mark84, ByShape.template404, [
       (EN.Certificate.SharedKeys.v07663,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 33), (blockIndex 85), ByShape.mark33, ByShape.mark85, ByShape.template405, [
       (EN.Certificate.SharedKeys.v19440,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove130),
       (EN.Certificate.SharedKeys.v27841,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove723)]⟩,
     ⟨(blockIndex 33), (blockIndex 86), ByShape.mark33, ByShape.mark86, ByShape.template404, [
       (EN.Certificate.SharedKeys.v07668,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 33), (blockIndex 87), ByShape.mark33, ByShape.mark87, ByShape.template405, [
       (EN.Certificate.SharedKeys.v19439,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove130),
       (EN.Certificate.SharedKeys.v27834,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove723)]⟩,
     ⟨(blockIndex 33), (blockIndex 88), ByShape.mark33, ByShape.mark88, ByShape.template404, [
       (EN.Certificate.SharedKeys.v07674,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 33), (blockIndex 89), ByShape.mark33, ByShape.mark89, ByShape.template405, [
       (EN.Certificate.SharedKeys.v19436,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove130),
       (EN.Certificate.SharedKeys.v27849,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove723)]⟩,
     ⟨(blockIndex 33), (blockIndex 90), ByShape.mark33, ByShape.mark90, ByShape.template405, [
       (EN.Certificate.SharedKeys.v19437,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove130),
       (EN.Certificate.SharedKeys.v27848,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove723)]⟩,
     ⟨(blockIndex 33), (blockIndex 91), ByShape.mark33, ByShape.mark91, ByShape.template406, [
       (EN.Certificate.SharedKeys.v20167,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove132),
       (EN.Certificate.SharedKeys.v29141,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove724)]⟩,
     ⟨(blockIndex 33), (blockIndex 92), ByShape.mark33, ByShape.mark92, ByShape.template406, [
       (EN.Certificate.SharedKeys.v20174,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove132),
       (EN.Certificate.SharedKeys.v29175,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove724)]⟩,
     ⟨(blockIndex 33), (blockIndex 93), ByShape.mark33, ByShape.mark93, ByShape.template406, [
       (EN.Certificate.SharedKeys.v20176,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove132),
       (EN.Certificate.SharedKeys.v29178,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove724)]⟩,
     ⟨(blockIndex 33), (blockIndex 94), ByShape.mark33, ByShape.mark94, ByShape.template406, [
       (EN.Certificate.SharedKeys.v20175,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove132),
       (EN.Certificate.SharedKeys.v29176,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove724)]⟩,
     ⟨(blockIndex 33), (blockIndex 95), ByShape.mark33, ByShape.mark95, ByShape.template406, [
       (EN.Certificate.SharedKeys.v20177,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove132),
       (EN.Certificate.SharedKeys.v29160,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove724)]⟩,
     ⟨(blockIndex 33), (blockIndex 96), ByShape.mark33, ByShape.mark96, ByShape.template406, [
       (EN.Certificate.SharedKeys.v20178,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove132),
       (EN.Certificate.SharedKeys.v29168,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove724)]⟩,
     ⟨(blockIndex 33), (blockIndex 97), ByShape.mark33, ByShape.mark97, ByShape.template406, [
       (EN.Certificate.SharedKeys.v20179,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove132),
       (EN.Certificate.SharedKeys.v29180,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove724)]⟩,
     ⟨(blockIndex 33), (blockIndex 98), ByShape.mark33, ByShape.mark98, ByShape.template406, [
       (EN.Certificate.SharedKeys.v20180,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove132),
       (EN.Certificate.SharedKeys.v29179,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove724)]⟩,
     ⟨(blockIndex 33), (blockIndex 99), ByShape.mark33, ByShape.mark99, ByShape.template407, [
       (EN.Certificate.SharedKeys.v19955,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove137),
       (EN.Certificate.SharedKeys.v27970,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove728)]⟩,
     ⟨(blockIndex 33), (blockIndex 100), ByShape.mark33, ByShape.mark100, ByShape.template407, [
       (EN.Certificate.SharedKeys.v19971,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove137),
       (EN.Certificate.SharedKeys.v28010,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove728)]⟩,
     ⟨(blockIndex 33), (blockIndex 101), ByShape.mark33, ByShape.mark101, ByShape.template407, [
       (EN.Certificate.SharedKeys.v19972,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove137),
       (EN.Certificate.SharedKeys.v28012,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove728)]⟩,
     ⟨(blockIndex 33), (blockIndex 102), ByShape.mark33, ByShape.mark102, ByShape.template407, [
       (EN.Certificate.SharedKeys.v19961,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove137),
       (EN.Certificate.SharedKeys.v27997,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove728)]⟩,
     ⟨(blockIndex 33), (blockIndex 103), ByShape.mark33, ByShape.mark103, ByShape.template407, [
       (EN.Certificate.SharedKeys.v19967,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove137),
       (EN.Certificate.SharedKeys.v28004,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove728)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives4896
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives4928


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 33), (blockIndex 104), ByShape.mark33, ByShape.mark104, ByShape.template407, [
      (EN.Certificate.SharedKeys.v19961,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove139),
      (EN.Certificate.SharedKeys.v27980,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove728)]⟩,
     ⟨(blockIndex 33), (blockIndex 105), ByShape.mark33, ByShape.mark105, ByShape.template407, [
       (EN.Certificate.SharedKeys.v19973,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove137),
       (EN.Certificate.SharedKeys.v28014,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove728)]⟩,
     ⟨(blockIndex 33), (blockIndex 106), ByShape.mark33, ByShape.mark106, ByShape.template407, [
       (EN.Certificate.SharedKeys.v19973,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove139),
       (EN.Certificate.SharedKeys.v28013,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove728)]⟩,
     ⟨(blockIndex 33), (blockIndex 107), ByShape.mark33, ByShape.mark107, ByShape.template408, [
       (EN.Certificate.SharedKeys.v20506,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove141),
       (EN.Certificate.SharedKeys.v29418,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove729)]⟩,
     ⟨(blockIndex 33), (blockIndex 108), ByShape.mark33, ByShape.mark108, ByShape.template408, [
       (EN.Certificate.SharedKeys.v20534,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove141),
       (EN.Certificate.SharedKeys.v29463,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove729)]⟩,
     ⟨(blockIndex 33), (blockIndex 109), ByShape.mark33, ByShape.mark109, ByShape.template408, [
       (EN.Certificate.SharedKeys.v20536,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove141),
       (EN.Certificate.SharedKeys.v29466,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove729)]⟩,
     ⟨(blockIndex 33), (blockIndex 110), ByShape.mark33, ByShape.mark110, ByShape.template408, [
       (EN.Certificate.SharedKeys.v20535,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove141),
       (EN.Certificate.SharedKeys.v29464,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove729)]⟩,
     ⟨(blockIndex 33), (blockIndex 111), ByShape.mark33, ByShape.mark111, ByShape.template408, [
       (EN.Certificate.SharedKeys.v20521,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove141),
       (EN.Certificate.SharedKeys.v29448,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove729)]⟩,
     ⟨(blockIndex 33), (blockIndex 112), ByShape.mark33, ByShape.mark112, ByShape.template408, [
       (EN.Certificate.SharedKeys.v20528,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove141),
       (EN.Certificate.SharedKeys.v29456,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove729)]⟩,
     ⟨(blockIndex 33), (blockIndex 113), ByShape.mark33, ByShape.mark113, ByShape.template408, [
       (EN.Certificate.SharedKeys.v20514,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove141),
       (EN.Certificate.SharedKeys.v29429,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove729)]⟩,
     ⟨(blockIndex 33), (blockIndex 114), ByShape.mark33, ByShape.mark114, ByShape.template408, [
       (EN.Certificate.SharedKeys.v20538,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove141),
       (EN.Certificate.SharedKeys.v29468,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove729)]⟩,
     ⟨(blockIndex 33), (blockIndex 115), ByShape.mark33, ByShape.mark115, ByShape.template408, [
       (EN.Certificate.SharedKeys.v20537,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove141),
       (EN.Certificate.SharedKeys.v29467,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove729)]⟩,
     ⟨(blockIndex 33), (blockIndex 116), ByShape.mark33, ByShape.mark116, ByShape.template390, [
       (EN.Certificate.SharedKeys.v23667,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v33337,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove766)]⟩,
     ⟨(blockIndex 33), (blockIndex 117), ByShape.mark33, ByShape.mark117, ByShape.template390, [
       (EN.Certificate.SharedKeys.v23671,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v33343,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove766)]⟩,
     ⟨(blockIndex 33), (blockIndex 118), ByShape.mark33, ByShape.mark118, ByShape.template390, [
       (EN.Certificate.SharedKeys.v23672,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v33345,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove766)]⟩,
     ⟨(blockIndex 33), (blockIndex 119), ByShape.mark33, ByShape.mark119, ByShape.template390, [
       (EN.Certificate.SharedKeys.v23673,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v33346,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove766)]⟩,
     ⟨(blockIndex 33), (blockIndex 120), ByShape.mark33, ByShape.mark120, ByShape.template390, [
       (EN.Certificate.SharedKeys.v23674,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v33348,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove766)]⟩,
     ⟨(blockIndex 33), (blockIndex 121), ByShape.mark33, ByShape.mark121, ByShape.template390, [
       (EN.Certificate.SharedKeys.v23675,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v33352,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove766)]⟩,
     ⟨(blockIndex 33), (blockIndex 122), ByShape.mark33, ByShape.mark122, ByShape.template390, [
       (EN.Certificate.SharedKeys.v23676,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v33349,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove766)]⟩,
     ⟨(blockIndex 33), (blockIndex 123), ByShape.mark33, ByShape.mark123, ByShape.template390, [
       (EN.Certificate.SharedKeys.v23677,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v33350,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove766)]⟩,
     ⟨(blockIndex 33), (blockIndex 124), ByShape.mark33, ByShape.mark124, ByShape.template391, [
       (EN.Certificate.SharedKeys.v23804,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove174),
       (EN.Certificate.SharedKeys.v33442,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove768)]⟩,
     ⟨(blockIndex 33), (blockIndex 125), ByShape.mark33, ByShape.mark125, ByShape.template391, [
       (EN.Certificate.SharedKeys.v23810,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove174),
       (EN.Certificate.SharedKeys.v33463,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove768)]⟩,
     ⟨(blockIndex 33), (blockIndex 126), ByShape.mark33, ByShape.mark126, ByShape.template391, [
       (EN.Certificate.SharedKeys.v23812,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove174),
       (EN.Certificate.SharedKeys.v33465,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove768)]⟩,
     ⟨(blockIndex 33), (blockIndex 127), ByShape.mark33, ByShape.mark127, ByShape.template391, [
       (EN.Certificate.SharedKeys.v23811,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove174),
       (EN.Certificate.SharedKeys.v33453,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove768)]⟩,
     ⟨(blockIndex 33), (blockIndex 128), ByShape.mark33, ByShape.mark128, ByShape.template391, [
       (EN.Certificate.SharedKeys.v23813,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove174),
       (EN.Certificate.SharedKeys.v33466,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove768)]⟩,
     ⟨(blockIndex 33), (blockIndex 129), ByShape.mark33, ByShape.mark129, ByShape.template391, [
       (EN.Certificate.SharedKeys.v23814,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove174),
       (EN.Certificate.SharedKeys.v33468,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove768)]⟩,
     ⟨(blockIndex 33), (blockIndex 130), ByShape.mark33, ByShape.mark130, ByShape.template391, [
       (EN.Certificate.SharedKeys.v23815,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove174),
       (EN.Certificate.SharedKeys.v33472,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove768)]⟩,
     ⟨(blockIndex 33), (blockIndex 131), ByShape.mark33, ByShape.mark131, ByShape.template391, [
       (EN.Certificate.SharedKeys.v23816,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove174),
       (EN.Certificate.SharedKeys.v33469,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove768)]⟩,
     ⟨(blockIndex 33), (blockIndex 132), ByShape.mark33, ByShape.mark132, ByShape.template391, [
       (EN.Certificate.SharedKeys.v23817,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove174),
       (EN.Certificate.SharedKeys.v33470,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove768)]⟩,
     ⟨(blockIndex 33), (blockIndex 133), ByShape.mark33, ByShape.mark133, ByShape.template409, [
       (EN.Certificate.SharedKeys.v23806,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove181),
       (EN.Certificate.SharedKeys.v33445,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove771)]⟩,
     ⟨(blockIndex 33), (blockIndex 134), ByShape.mark33, ByShape.mark134, ByShape.template409, [
       (EN.Certificate.SharedKeys.v23825,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove181),
       (EN.Certificate.SharedKeys.v33490,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove771)]⟩,
     ⟨(blockIndex 33), (blockIndex 135), ByShape.mark33, ByShape.mark135, ByShape.template409, [
       (EN.Certificate.SharedKeys.v23826,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove181),
       (EN.Certificate.SharedKeys.v33492,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove771)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives4928
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives4960


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 33), (blockIndex 136), ByShape.mark33, ByShape.mark136, ByShape.template409, [
      (EN.Certificate.SharedKeys.v23813,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove181),
      (EN.Certificate.SharedKeys.v33466,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove771)]⟩,
     ⟨(blockIndex 33), (blockIndex 137), ByShape.mark33, ByShape.mark137, ByShape.template409, [
       (EN.Certificate.SharedKeys.v23820,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove181),
       (EN.Certificate.SharedKeys.v33483,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove771)]⟩,
     ⟨(blockIndex 33), (blockIndex 138), ByShape.mark33, ByShape.mark138, ByShape.template409, [
       (EN.Certificate.SharedKeys.v23813,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove183),
       (EN.Certificate.SharedKeys.v33456,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove771)]⟩,
     ⟨(blockIndex 33), (blockIndex 139), ByShape.mark33, ByShape.mark139, ByShape.template409, [
       (EN.Certificate.SharedKeys.v23827,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove181),
       (EN.Certificate.SharedKeys.v33496,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove771)]⟩,
     ⟨(blockIndex 33), (blockIndex 140), ByShape.mark33, ByShape.mark140, ByShape.template409, [
       (EN.Certificate.SharedKeys.v23828,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove181),
       (EN.Certificate.SharedKeys.v33494,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove771)]⟩,
     ⟨(blockIndex 33), (blockIndex 141), ByShape.mark33, ByShape.mark141, ByShape.template409, [
       (EN.Certificate.SharedKeys.v23827,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove183),
       (EN.Certificate.SharedKeys.v33493,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove771)]⟩,
     ⟨(blockIndex 33), (blockIndex 142), ByShape.mark33, ByShape.mark142, ByShape.template392, [
       (EN.Certificate.SharedKeys.v23985,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove185),
       (EN.Certificate.SharedKeys.v33977,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove772)]⟩,
     ⟨(blockIndex 33), (blockIndex 143), ByShape.mark33, ByShape.mark143, ByShape.template392, [
       (EN.Certificate.SharedKeys.v23998,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove185),
       (EN.Certificate.SharedKeys.v33995,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove772)]⟩,
     ⟨(blockIndex 33), (blockIndex 144), ByShape.mark33, ByShape.mark144, ByShape.template392, [
       (EN.Certificate.SharedKeys.v23999,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove185),
       (EN.Certificate.SharedKeys.v33997,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove772)]⟩,
     ⟨(blockIndex 33), (blockIndex 145), ByShape.mark33, ByShape.mark145, ByShape.template392, [
       (EN.Certificate.SharedKeys.v23990,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove185),
       (EN.Certificate.SharedKeys.v33984,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove772)]⟩,
     ⟨(blockIndex 33), (blockIndex 146), ByShape.mark33, ByShape.mark146, ByShape.template392, [
       (EN.Certificate.SharedKeys.v24000,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove185),
       (EN.Certificate.SharedKeys.v33998,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove772)]⟩,
     ⟨(blockIndex 33), (blockIndex 147), ByShape.mark33, ByShape.mark147, ByShape.template392, [
       (EN.Certificate.SharedKeys.v24001,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove185),
       (EN.Certificate.SharedKeys.v34000,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove772)]⟩,
     ⟨(blockIndex 33), (blockIndex 148), ByShape.mark33, ByShape.mark148, ByShape.template392, [
       (EN.Certificate.SharedKeys.v23993,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove187),
       (EN.Certificate.SharedKeys.v33988,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove773)]⟩,
     ⟨(blockIndex 33), (blockIndex 149), ByShape.mark33, ByShape.mark149, ByShape.template392, [
       (EN.Certificate.SharedKeys.v24004,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove185),
       (EN.Certificate.SharedKeys.v34004,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove772)]⟩,
     ⟨(blockIndex 33), (blockIndex 150), ByShape.mark33, ByShape.mark150, ByShape.template392, [
       (EN.Certificate.SharedKeys.v24002,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove185),
       (EN.Certificate.SharedKeys.v34001,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove772)]⟩,
     ⟨(blockIndex 33), (blockIndex 151), ByShape.mark33, ByShape.mark151, ByShape.template392, [
       (EN.Certificate.SharedKeys.v24003,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove185),
       (EN.Certificate.SharedKeys.v34002,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove772)]⟩,
     ⟨(blockIndex 33), (blockIndex 152), ByShape.mark33, ByShape.mark152, ByShape.template393, [
       (EN.Certificate.SharedKeys.v07632,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 33), (blockIndex 153), ByShape.mark33, ByShape.mark153, ByShape.template394, [
       (EN.Certificate.SharedKeys.v24650,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove247),
       (EN.Certificate.SharedKeys.v34906,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove841)]⟩,
     ⟨(blockIndex 33), (blockIndex 154), ByShape.mark33, ByShape.mark154, ByShape.template393, [
       (EN.Certificate.SharedKeys.v07649,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 33), (blockIndex 155), ByShape.mark33, ByShape.mark155, ByShape.template394, [
       (EN.Certificate.SharedKeys.v24662,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove247),
       (EN.Certificate.SharedKeys.v34910,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove841)]⟩,
     ⟨(blockIndex 33), (blockIndex 156), ByShape.mark33, ByShape.mark156, ByShape.template393, [
       (EN.Certificate.SharedKeys.v07656,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 33), (blockIndex 157), ByShape.mark33, ByShape.mark157, ByShape.template394, [
       (EN.Certificate.SharedKeys.v24655,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove247),
       (EN.Certificate.SharedKeys.v34911,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove841)]⟩,
     ⟨(blockIndex 33), (blockIndex 158), ByShape.mark33, ByShape.mark158, ByShape.template393, [
       (EN.Certificate.SharedKeys.v07662,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 33), (blockIndex 159), ByShape.mark33, ByShape.mark159, ByShape.template394, [
       (EN.Certificate.SharedKeys.v24664,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove247),
       (EN.Certificate.SharedKeys.v34912,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove841)]⟩,
     ⟨(blockIndex 33), (blockIndex 160), ByShape.mark33, ByShape.mark160, ByShape.template393, [
       (EN.Certificate.SharedKeys.v07667,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 33), (blockIndex 161), ByShape.mark33, ByShape.mark161, ByShape.template394, [
       (EN.Certificate.SharedKeys.v24658,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove248),
       (EN.Certificate.SharedKeys.v34913,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove841)]⟩,
     ⟨(blockIndex 33), (blockIndex 162), ByShape.mark33, ByShape.mark162, ByShape.template393, [
       (EN.Certificate.SharedKeys.v07673,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 33), (blockIndex 163), ByShape.mark33, ByShape.mark163, ByShape.template394, [
       (EN.Certificate.SharedKeys.v24667,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove247),
       (EN.Certificate.SharedKeys.v34915,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove841)]⟩,
     ⟨(blockIndex 33), (blockIndex 164), ByShape.mark33, ByShape.mark164, ByShape.template394, [
       (EN.Certificate.SharedKeys.v24666,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove247),
       (EN.Certificate.SharedKeys.v34914,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove841)]⟩,
     ⟨(blockIndex 33), (blockIndex 165), ByShape.mark33, ByShape.mark165, ByShape.template395, [
       (EN.Certificate.SharedKeys.v24933,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove249),
       (EN.Certificate.SharedKeys.v34963,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove845)]⟩,
     ⟨(blockIndex 33), (blockIndex 166), ByShape.mark33, ByShape.mark166, ByShape.template395, [
       (EN.Certificate.SharedKeys.v24950,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove249),
       (EN.Certificate.SharedKeys.v34976,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove845)]⟩,
     ⟨(blockIndex 33), (blockIndex 167), ByShape.mark33, ByShape.mark167, ByShape.template395, [
       (EN.Certificate.SharedKeys.v24942,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove249),
       (EN.Certificate.SharedKeys.v34977,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove845)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives4960
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives4992


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 33), (blockIndex 168), ByShape.mark33, ByShape.mark168, ByShape.template395, [
      (EN.Certificate.SharedKeys.v24951,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove249),
      (EN.Certificate.SharedKeys.v34970,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove845)]⟩,
     ⟨(blockIndex 33), (blockIndex 169), ByShape.mark33, ByShape.mark169, ByShape.template395, [
       (EN.Certificate.SharedKeys.v24954,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove249),
       (EN.Certificate.SharedKeys.v34978,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove845)]⟩,
     ⟨(blockIndex 33), (blockIndex 170), ByShape.mark33, ByShape.mark170, ByShape.template395, [
       (EN.Certificate.SharedKeys.v24953,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove249),
       (EN.Certificate.SharedKeys.v34979,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove845)]⟩,
     ⟨(blockIndex 33), (blockIndex 171), ByShape.mark33, ByShape.mark171, ByShape.template395, [
       (EN.Certificate.SharedKeys.v24957,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove249),
       (EN.Certificate.SharedKeys.v34981,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove845)]⟩,
     ⟨(blockIndex 33), (blockIndex 172), ByShape.mark33, ByShape.mark172, ByShape.template395, [
       (EN.Certificate.SharedKeys.v24956,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove249),
       (EN.Certificate.SharedKeys.v34980,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove845)]⟩,
     ⟨(blockIndex 33), (blockIndex 173), ByShape.mark33, ByShape.mark173, ByShape.template410, [
       (EN.Certificate.SharedKeys.v24937,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove253),
       (EN.Certificate.SharedKeys.v34965,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove849)]⟩,
     ⟨(blockIndex 33), (blockIndex 174), ByShape.mark33, ByShape.mark174, ByShape.template410, [
       (EN.Certificate.SharedKeys.v24976,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove253),
       (EN.Certificate.SharedKeys.v34990,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove849)]⟩,
     ⟨(blockIndex 33), (blockIndex 175), ByShape.mark33, ByShape.mark175, ByShape.template410, [
       (EN.Certificate.SharedKeys.v24972,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove253),
       (EN.Certificate.SharedKeys.v34991,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove849)]⟩,
     ⟨(blockIndex 33), (blockIndex 176), ByShape.mark33, ByShape.mark176, ByShape.template410, [
       (EN.Certificate.SharedKeys.v24954,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove253),
       (EN.Certificate.SharedKeys.v34978,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove849)]⟩,
     ⟨(blockIndex 33), (blockIndex 177), ByShape.mark33, ByShape.mark177, ByShape.template410, [
       (EN.Certificate.SharedKeys.v24946,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove253),
       (EN.Certificate.SharedKeys.v34984,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove849)]⟩,
     ⟨(blockIndex 33), (blockIndex 178), ByShape.mark33, ByShape.mark178, ByShape.template410, [
       (EN.Certificate.SharedKeys.v24961,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove253),
       (EN.Certificate.SharedKeys.v34972,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove849)]⟩,
     ⟨(blockIndex 33), (blockIndex 179), ByShape.mark33, ByShape.mark179, ByShape.template410, [
       (EN.Certificate.SharedKeys.v24979,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove253),
       (EN.Certificate.SharedKeys.v34993,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove849)]⟩,
     ⟨(blockIndex 33), (blockIndex 180), ByShape.mark33, ByShape.mark180, ByShape.template410, [
       (EN.Certificate.SharedKeys.v24978,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove253),
       (EN.Certificate.SharedKeys.v34992,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove849)]⟩,
     ⟨(blockIndex 33), (blockIndex 181), ByShape.mark33, ByShape.mark181, ByShape.template396, [
       (EN.Certificate.SharedKeys.v25453,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove254),
       (EN.Certificate.SharedKeys.v35221,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove851)]⟩,
     ⟨(blockIndex 33), (blockIndex 182), ByShape.mark33, ByShape.mark182, ByShape.template396, [
       (EN.Certificate.SharedKeys.v25467,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove254),
       (EN.Certificate.SharedKeys.v35233,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove851)]⟩,
     ⟨(blockIndex 33), (blockIndex 183), ByShape.mark33, ByShape.mark183, ByShape.template396, [
       (EN.Certificate.SharedKeys.v25459,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove254),
       (EN.Certificate.SharedKeys.v35234,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove851)]⟩,
     ⟨(blockIndex 33), (blockIndex 184), ByShape.mark33, ByShape.mark184, ByShape.template396, [
       (EN.Certificate.SharedKeys.v25459,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove255),
       (EN.Certificate.SharedKeys.v35226,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove851)]⟩,
     ⟨(blockIndex 33), (blockIndex 185), ByShape.mark33, ByShape.mark185, ByShape.template396, [
       (EN.Certificate.SharedKeys.v25469,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove254),
       (EN.Certificate.SharedKeys.v35235,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove851)]⟩,
     ⟨(blockIndex 33), (blockIndex 186), ByShape.mark33, ByShape.mark186, ByShape.template396, [
       (EN.Certificate.SharedKeys.v25461,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove256),
       (EN.Certificate.SharedKeys.v35236,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove851)]⟩,
     ⟨(blockIndex 33), (blockIndex 187), ByShape.mark33, ByShape.mark187, ByShape.template396, [
       (EN.Certificate.SharedKeys.v25461,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove257),
       (EN.Certificate.SharedKeys.v35229,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove853)]⟩,
     ⟨(blockIndex 33), (blockIndex 188), ByShape.mark33, ByShape.mark188, ByShape.template396, [
       (EN.Certificate.SharedKeys.v25471,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove254),
       (EN.Certificate.SharedKeys.v35238,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove851)]⟩,
     ⟨(blockIndex 33), (blockIndex 189), ByShape.mark33, ByShape.mark189, ByShape.template396, [
       (EN.Certificate.SharedKeys.v25472,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove254),
       (EN.Certificate.SharedKeys.v35237,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove851)]⟩,
     ⟨(blockIndex 33), (blockIndex 190), ByShape.mark33, ByShape.mark190, ByShape.template397, [
       (EN.Certificate.SharedKeys.v27816,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove286),
       (EN.Certificate.SharedKeys.v35685,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove883)]⟩,
     ⟨(blockIndex 33), (blockIndex 191), ByShape.mark33, ByShape.mark191, ByShape.template397, [
       (EN.Certificate.SharedKeys.v27840,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove286),
       (EN.Certificate.SharedKeys.v35692,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove883)]⟩,
     ⟨(blockIndex 33), (blockIndex 192), ByShape.mark33, ByShape.mark192, ByShape.template397, [
       (EN.Certificate.SharedKeys.v27825,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove286),
       (EN.Certificate.SharedKeys.v35693,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove883)]⟩,
     ⟨(blockIndex 33), (blockIndex 193), ByShape.mark33, ByShape.mark193, ByShape.template397, [
       (EN.Certificate.SharedKeys.v27841,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove286),
       (EN.Certificate.SharedKeys.v35694,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove883)]⟩,
     ⟨(blockIndex 33), (blockIndex 194), ByShape.mark33, ByShape.mark194, ByShape.template397, [
       (EN.Certificate.SharedKeys.v27844,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove286),
       (EN.Certificate.SharedKeys.v35695,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove883)]⟩,
     ⟨(blockIndex 33), (blockIndex 195), ByShape.mark33, ByShape.mark195, ByShape.template397, [
       (EN.Certificate.SharedKeys.v27843,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove286),
       (EN.Certificate.SharedKeys.v35698,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove883)]⟩,
     ⟨(blockIndex 33), (blockIndex 196), ByShape.mark33, ByShape.mark196, ByShape.template397, [
       (EN.Certificate.SharedKeys.v27842,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove286),
       (EN.Certificate.SharedKeys.v35696,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove883)]⟩,
     ⟨(blockIndex 33), (blockIndex 197), ByShape.mark33, ByShape.mark197, ByShape.template397, [
       (EN.Certificate.SharedKeys.v27846,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove286),
       (EN.Certificate.SharedKeys.v35697,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove883)]⟩,
     ⟨(blockIndex 33), (blockIndex 198), ByShape.mark33, ByShape.mark198, ByShape.template398, [
       (EN.Certificate.SharedKeys.v27968,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove287),
       (EN.Certificate.SharedKeys.v35728,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove885)]⟩,
     ⟨(blockIndex 33), (blockIndex 199), ByShape.mark33, ByShape.mark199, ByShape.template398, [
       (EN.Certificate.SharedKeys.v27995,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove287),
       (EN.Certificate.SharedKeys.v35735,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove885)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives4992
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives5024


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 33), (blockIndex 200), ByShape.mark33, ByShape.mark200, ByShape.template398, [
      (EN.Certificate.SharedKeys.v27987,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove287),
      (EN.Certificate.SharedKeys.v35736,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove885)]⟩,
     ⟨(blockIndex 33), (blockIndex 201), ByShape.mark33, ByShape.mark201, ByShape.template398, [
       (EN.Certificate.SharedKeys.v27978,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove287),
       (EN.Certificate.SharedKeys.v35728,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove887)]⟩,
     ⟨(blockIndex 33), (blockIndex 202), ByShape.mark33, ByShape.mark202, ByShape.template398, [
       (EN.Certificate.SharedKeys.v27997,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove287),
       (EN.Certificate.SharedKeys.v35737,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove885)]⟩,
     ⟨(blockIndex 33), (blockIndex 203), ByShape.mark33, ByShape.mark203, ByShape.template398, [
       (EN.Certificate.SharedKeys.v27998,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove287),
       (EN.Certificate.SharedKeys.v35738,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove885)]⟩,
     ⟨(blockIndex 33), (blockIndex 204), ByShape.mark33, ByShape.mark204, ByShape.template398, [
       (EN.Certificate.SharedKeys.v28001,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove287),
       (EN.Certificate.SharedKeys.v35739,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove885)]⟩,
     ⟨(blockIndex 33), (blockIndex 205), ByShape.mark33, ByShape.mark205, ByShape.template398, [
       (EN.Certificate.SharedKeys.v28000,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove287),
       (EN.Certificate.SharedKeys.v35737,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove887)]⟩,
     ⟨(blockIndex 33), (blockIndex 206), ByShape.mark33, ByShape.mark206, ByShape.template398, [
       (EN.Certificate.SharedKeys.v28002,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove287),
       (EN.Certificate.SharedKeys.v35738,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove887)]⟩,
     ⟨(blockIndex 33), (blockIndex 207), ByShape.mark33, ByShape.mark207, ByShape.template399, [
       (EN.Certificate.SharedKeys.v29139,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove291),
       (EN.Certificate.SharedKeys.v35910,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove891)]⟩,
     ⟨(blockIndex 33), (blockIndex 208), ByShape.mark33, ByShape.mark208, ByShape.template399, [
       (EN.Certificate.SharedKeys.v29158,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove291),
       (EN.Certificate.SharedKeys.v35918,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove891)]⟩,
     ⟨(blockIndex 33), (blockIndex 209), ByShape.mark33, ByShape.mark209, ByShape.template399, [
       (EN.Certificate.SharedKeys.v29149,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove291),
       (EN.Certificate.SharedKeys.v35919,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove891)]⟩,
     ⟨(blockIndex 33), (blockIndex 210), ByShape.mark33, ByShape.mark210, ByShape.template399, [
       (EN.Certificate.SharedKeys.v29160,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove291),
       (EN.Certificate.SharedKeys.v35921,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove891)]⟩,
     ⟨(blockIndex 33), (blockIndex 211), ByShape.mark33, ByShape.mark211, ByShape.template399, [
       (EN.Certificate.SharedKeys.v29162,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove291),
       (EN.Certificate.SharedKeys.v35922,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove891)]⟩,
     ⟨(blockIndex 33), (blockIndex 212), ByShape.mark33, ByShape.mark212, ByShape.template399, [
       (EN.Certificate.SharedKeys.v29161,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove291),
       (EN.Certificate.SharedKeys.v35920,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove891)]⟩,
     ⟨(blockIndex 33), (blockIndex 213), ByShape.mark33, ByShape.mark213, ByShape.template399, [
       (EN.Certificate.SharedKeys.v29165,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove291),
       (EN.Certificate.SharedKeys.v35925,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove891)]⟩,
     ⟨(blockIndex 33), (blockIndex 214), ByShape.mark33, ByShape.mark214, ByShape.template399, [
       (EN.Certificate.SharedKeys.v29164,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove291),
       (EN.Certificate.SharedKeys.v35923,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove891)]⟩,
     ⟨(blockIndex 33), (blockIndex 215), ByShape.mark33, ByShape.mark215, ByShape.template399, [
       (EN.Certificate.SharedKeys.v29166,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove291),
       (EN.Certificate.SharedKeys.v35924,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove891)]⟩,
     ⟨(blockIndex 33), (blockIndex 216), ByShape.mark33, ByShape.mark216, ByShape.template400, [
       (EN.Certificate.SharedKeys.v29416,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove292),
       (EN.Certificate.SharedKeys.v35962,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove893)]⟩,
     ⟨(blockIndex 33), (blockIndex 217), ByShape.mark33, ByShape.mark217, ByShape.template400, [
       (EN.Certificate.SharedKeys.v29446,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove292),
       (EN.Certificate.SharedKeys.v35970,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove893)]⟩,
     ⟨(blockIndex 33), (blockIndex 218), ByShape.mark33, ByShape.mark218, ByShape.template400, [
       (EN.Certificate.SharedKeys.v29437,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove292),
       (EN.Certificate.SharedKeys.v35971,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove893)]⟩,
     ⟨(blockIndex 33), (blockIndex 219), ByShape.mark33, ByShape.mark219, ByShape.template400, [
       (EN.Certificate.SharedKeys.v29427,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove292),
       (EN.Certificate.SharedKeys.v35962,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove895)]⟩,
     ⟨(blockIndex 33), (blockIndex 220), ByShape.mark33, ByShape.mark220, ByShape.template400, [
       (EN.Certificate.SharedKeys.v29448,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove292),
       (EN.Certificate.SharedKeys.v35973,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove893)]⟩,
     ⟨(blockIndex 33), (blockIndex 221), ByShape.mark33, ByShape.mark221, ByShape.template400, [
       (EN.Certificate.SharedKeys.v29450,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove292),
       (EN.Certificate.SharedKeys.v35974,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove893)]⟩,
     ⟨(blockIndex 33), (blockIndex 222), ByShape.mark33, ByShape.mark222, ByShape.template400, [
       (EN.Certificate.SharedKeys.v29449,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove292),
       (EN.Certificate.SharedKeys.v35972,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove893)]⟩,
     ⟨(blockIndex 33), (blockIndex 223), ByShape.mark33, ByShape.mark223, ByShape.template400, [
       (EN.Certificate.SharedKeys.v29453,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove292),
       (EN.Certificate.SharedKeys.v35975,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove893)]⟩,
     ⟨(blockIndex 33), (blockIndex 224), ByShape.mark33, ByShape.mark224, ByShape.template400, [
       (EN.Certificate.SharedKeys.v29452,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove292),
       (EN.Certificate.SharedKeys.v35973,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove895)]⟩,
     ⟨(blockIndex 33), (blockIndex 225), ByShape.mark33, ByShape.mark225, ByShape.template400, [
       (EN.Certificate.SharedKeys.v29454,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove292),
       (EN.Certificate.SharedKeys.v35974,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove895)]⟩,
     ⟨(blockIndex 33), (blockIndex 226), ByShape.mark33, ByShape.mark226, ByShape.template411, [
       (EN.Certificate.SharedKeys.v27817,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove379),
       (EN.Certificate.SharedKeys.v35687,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove969)]⟩,
     ⟨(blockIndex 33), (blockIndex 227), ByShape.mark33, ByShape.mark227, ByShape.template411, [
       (EN.Certificate.SharedKeys.v27847,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove379),
       (EN.Certificate.SharedKeys.v35708,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove969)]⟩,
     ⟨(blockIndex 33), (blockIndex 228), ByShape.mark33, ByShape.mark228, ByShape.template411, [
       (EN.Certificate.SharedKeys.v27850,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove379),
       (EN.Certificate.SharedKeys.v35709,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove969)]⟩,
     ⟨(blockIndex 33), (blockIndex 229), ByShape.mark33, ByShape.mark229, ByShape.template411, [
       (EN.Certificate.SharedKeys.v27841,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove379),
       (EN.Certificate.SharedKeys.v35694,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove969)]⟩,
     ⟨(blockIndex 33), (blockIndex 230), ByShape.mark33, ByShape.mark230, ByShape.template411, [
       (EN.Certificate.SharedKeys.v27826,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove379),
       (EN.Certificate.SharedKeys.v35701,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove969)]⟩,
     ⟨(blockIndex 33), (blockIndex 231), ByShape.mark33, ByShape.mark231, ByShape.template411, [
       (EN.Certificate.SharedKeys.v27849,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove379),
       (EN.Certificate.SharedKeys.v35712,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove969)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives5024
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives5056


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 33), (blockIndex 232), ByShape.mark33, ByShape.mark232, ByShape.template411, [
      (EN.Certificate.SharedKeys.v27848,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove379),
      (EN.Certificate.SharedKeys.v35710,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove969)]⟩,
     ⟨(blockIndex 33), (blockIndex 233), ByShape.mark33, ByShape.mark233, ByShape.template411, [
       (EN.Certificate.SharedKeys.v27852,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove379),
       (EN.Certificate.SharedKeys.v35711,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove969)]⟩,
     ⟨(blockIndex 33), (blockIndex 234), ByShape.mark33, ByShape.mark234, ByShape.template412, [
       (EN.Certificate.SharedKeys.v29141,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove380),
       (EN.Certificate.SharedKeys.v35913,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove971)]⟩,
     ⟨(blockIndex 33), (blockIndex 235), ByShape.mark33, ByShape.mark235, ByShape.template412, [
       (EN.Certificate.SharedKeys.v29175,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove380),
       (EN.Certificate.SharedKeys.v35942,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove971)]⟩,
     ⟨(blockIndex 33), (blockIndex 236), ByShape.mark33, ByShape.mark236, ByShape.template412, [
       (EN.Certificate.SharedKeys.v29177,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove380),
       (EN.Certificate.SharedKeys.v35943,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove971)]⟩,
     ⟨(blockIndex 33), (blockIndex 237), ByShape.mark33, ByShape.mark237, ByShape.template412, [
       (EN.Certificate.SharedKeys.v29176,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove380),
       (EN.Certificate.SharedKeys.v35937,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove971)]⟩,
     ⟨(blockIndex 33), (blockIndex 238), ByShape.mark33, ByShape.mark238, ByShape.template412, [
       (EN.Certificate.SharedKeys.v29160,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove380),
       (EN.Certificate.SharedKeys.v35921,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove971)]⟩,
     ⟨(blockIndex 33), (blockIndex 239), ByShape.mark33, ByShape.mark239, ByShape.template412, [
       (EN.Certificate.SharedKeys.v29151,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove380),
       (EN.Certificate.SharedKeys.v35929,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove971)]⟩,
     ⟨(blockIndex 33), (blockIndex 240), ByShape.mark33, ByShape.mark240, ByShape.template412, [
       (EN.Certificate.SharedKeys.v29180,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove380),
       (EN.Certificate.SharedKeys.v35946,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove971)]⟩,
     ⟨(blockIndex 33), (blockIndex 241), ByShape.mark33, ByShape.mark241, ByShape.template412, [
       (EN.Certificate.SharedKeys.v29179,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove380),
       (EN.Certificate.SharedKeys.v35944,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove971)]⟩,
     ⟨(blockIndex 33), (blockIndex 242), ByShape.mark33, ByShape.mark242, ByShape.template412, [
       (EN.Certificate.SharedKeys.v29181,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove380),
       (EN.Certificate.SharedKeys.v35945,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove971)]⟩,
     ⟨(blockIndex 33), (blockIndex 243), ByShape.mark33, ByShape.mark243, ByShape.template413, [
       (EN.Certificate.SharedKeys.v27970,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove383),
       (EN.Certificate.SharedKeys.v35730,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove977)]⟩,
     ⟨(blockIndex 33), (blockIndex 244), ByShape.mark33, ByShape.mark244, ByShape.template413, [
       (EN.Certificate.SharedKeys.v28010,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove383),
       (EN.Certificate.SharedKeys.v35746,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove977)]⟩,
     ⟨(blockIndex 33), (blockIndex 245), ByShape.mark33, ByShape.mark245, ByShape.template413, [
       (EN.Certificate.SharedKeys.v28011,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove383),
       (EN.Certificate.SharedKeys.v35747,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove977)]⟩,
     ⟨(blockIndex 33), (blockIndex 246), ByShape.mark33, ByShape.mark246, ByShape.template413, [
       (EN.Certificate.SharedKeys.v27997,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove383),
       (EN.Certificate.SharedKeys.v35737,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove977)]⟩,
     ⟨(blockIndex 33), (blockIndex 247), ByShape.mark33, ByShape.mark247, ByShape.template413, [
       (EN.Certificate.SharedKeys.v27989,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove383),
       (EN.Certificate.SharedKeys.v35742,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove977)]⟩,
     ⟨(blockIndex 33), (blockIndex 248), ByShape.mark33, ByShape.mark248, ByShape.template413, [
       (EN.Certificate.SharedKeys.v27980,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove383),
       (EN.Certificate.SharedKeys.v35732,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove979)]⟩,
     ⟨(blockIndex 33), (blockIndex 249), ByShape.mark33, ByShape.mark249, ByShape.template413, [
       (EN.Certificate.SharedKeys.v28014,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove383),
       (EN.Certificate.SharedKeys.v35750,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove977)]⟩,
     ⟨(blockIndex 33), (blockIndex 250), ByShape.mark33, ByShape.mark250, ByShape.template413, [
       (EN.Certificate.SharedKeys.v28013,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove383),
       (EN.Certificate.SharedKeys.v35748,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove977)]⟩,
     ⟨(blockIndex 33), (blockIndex 251), ByShape.mark33, ByShape.mark251, ByShape.template413, [
       (EN.Certificate.SharedKeys.v28015,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove383),
       (EN.Certificate.SharedKeys.v35749,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove977)]⟩,
     ⟨(blockIndex 33), (blockIndex 252), ByShape.mark33, ByShape.mark252, ByShape.template414, [
       (EN.Certificate.SharedKeys.v29418,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove384),
       (EN.Certificate.SharedKeys.v35965,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove981)]⟩,
     ⟨(blockIndex 33), (blockIndex 253), ByShape.mark33, ByShape.mark253, ByShape.template414, [
       (EN.Certificate.SharedKeys.v29463,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove384),
       (EN.Certificate.SharedKeys.v35987,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove981)]⟩,
     ⟨(blockIndex 33), (blockIndex 254), ByShape.mark33, ByShape.mark254, ByShape.template414, [
       (EN.Certificate.SharedKeys.v29465,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove384),
       (EN.Certificate.SharedKeys.v35988,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove981)]⟩,
     ⟨(blockIndex 33), (blockIndex 255), ByShape.mark33, ByShape.mark255, ByShape.template414, [
       (EN.Certificate.SharedKeys.v29464,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove384),
       (EN.Certificate.SharedKeys.v35984,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove981)]⟩,
     ⟨(blockIndex 33), (blockIndex 256), ByShape.mark33, ByShape.mark256, ByShape.template414, [
       (EN.Certificate.SharedKeys.v29448,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove384),
       (EN.Certificate.SharedKeys.v35973,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove981)]⟩,
     ⟨(blockIndex 33), (blockIndex 257), ByShape.mark33, ByShape.mark257, ByShape.template414, [
       (EN.Certificate.SharedKeys.v29439,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove384),
       (EN.Certificate.SharedKeys.v35979,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove981)]⟩,
     ⟨(blockIndex 33), (blockIndex 258), ByShape.mark33, ByShape.mark258, ByShape.template414, [
       (EN.Certificate.SharedKeys.v29429,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove384),
       (EN.Certificate.SharedKeys.v35967,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove983)]⟩,
     ⟨(blockIndex 33), (blockIndex 259), ByShape.mark33, ByShape.mark259, ByShape.template414, [
       (EN.Certificate.SharedKeys.v29468,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove384),
       (EN.Certificate.SharedKeys.v35991,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove981)]⟩,
     ⟨(blockIndex 33), (blockIndex 260), ByShape.mark33, ByShape.mark260, ByShape.template414, [
       (EN.Certificate.SharedKeys.v29467,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove384),
       (EN.Certificate.SharedKeys.v35989,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove981)]⟩,
     ⟨(blockIndex 33), (blockIndex 261), ByShape.mark33, ByShape.mark261, ByShape.template414, [
       (EN.Certificate.SharedKeys.v29469,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove384),
       (EN.Certificate.SharedKeys.v35990,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove981)]⟩,
     ⟨(blockIndex 33), (blockIndex 262), ByShape.mark33, ByShape.mark262, ByShape.template401, [
       (EN.Certificate.SharedKeys.v33337,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove411),
       (EN.Certificate.SharedKeys.v36268,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1023)]⟩,
     ⟨(blockIndex 33), (blockIndex 263), ByShape.mark33, ByShape.mark263, ByShape.template401, [
       (EN.Certificate.SharedKeys.v33343,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove411),
       (EN.Certificate.SharedKeys.v36271,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1023)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives5056
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives5088


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 33), (blockIndex 264), ByShape.mark33, ByShape.mark264, ByShape.template401, [
      (EN.Certificate.SharedKeys.v33344,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove411),
      (EN.Certificate.SharedKeys.v36272,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1023)]⟩,
     ⟨(blockIndex 33), (blockIndex 265), ByShape.mark33, ByShape.mark265, ByShape.template401, [
       (EN.Certificate.SharedKeys.v33346,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove411),
       (EN.Certificate.SharedKeys.v36273,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1023)]⟩,
     ⟨(blockIndex 33), (blockIndex 266), ByShape.mark33, ByShape.mark266, ByShape.template401, [
       (EN.Certificate.SharedKeys.v33347,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove411),
       (EN.Certificate.SharedKeys.v36274,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1023)]⟩,
     ⟨(blockIndex 33), (blockIndex 267), ByShape.mark33, ByShape.mark267, ByShape.template401, [
       (EN.Certificate.SharedKeys.v33352,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove411),
       (EN.Certificate.SharedKeys.v36275,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1023)]⟩,
     ⟨(blockIndex 33), (blockIndex 268), ByShape.mark33, ByShape.mark268, ByShape.template401, [
       (EN.Certificate.SharedKeys.v33349,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove411),
       (EN.Certificate.SharedKeys.v36255,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1023)]⟩,
     ⟨(blockIndex 33), (blockIndex 269), ByShape.mark33, ByShape.mark269, ByShape.template401, [
       (EN.Certificate.SharedKeys.v33350,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove411),
       (EN.Certificate.SharedKeys.v36257,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1025)]⟩,
     ⟨(blockIndex 33), (blockIndex 270), ByShape.mark33, ByShape.mark270, ByShape.template401, [
       (EN.Certificate.SharedKeys.v33351,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove411),
       (EN.Certificate.SharedKeys.v36263,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1023)]⟩,
     ⟨(blockIndex 33), (blockIndex 271), ByShape.mark33, ByShape.mark271, ByShape.template402, [
       (EN.Certificate.SharedKeys.v33442,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove413),
       (EN.Certificate.SharedKeys.v36320,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1027)]⟩,
     ⟨(blockIndex 33), (blockIndex 272), ByShape.mark33, ByShape.mark272, ByShape.template402, [
       (EN.Certificate.SharedKeys.v33463,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove413),
       (EN.Certificate.SharedKeys.v36325,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1027)]⟩,
     ⟨(blockIndex 33), (blockIndex 273), ByShape.mark33, ByShape.mark273, ByShape.template402, [
       (EN.Certificate.SharedKeys.v33464,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove413),
       (EN.Certificate.SharedKeys.v36326,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1027)]⟩,
     ⟨(blockIndex 33), (blockIndex 274), ByShape.mark33, ByShape.mark274, ByShape.template402, [
       (EN.Certificate.SharedKeys.v33453,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove413),
       (EN.Certificate.SharedKeys.v36287,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1027)]⟩,
     ⟨(blockIndex 33), (blockIndex 275), ByShape.mark33, ByShape.mark275, ByShape.template402, [
       (EN.Certificate.SharedKeys.v33466,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove413),
       (EN.Certificate.SharedKeys.v36327,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1027)]⟩,
     ⟨(blockIndex 33), (blockIndex 276), ByShape.mark33, ByShape.mark276, ByShape.template402, [
       (EN.Certificate.SharedKeys.v33467,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove413),
       (EN.Certificate.SharedKeys.v36328,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1027)]⟩,
     ⟨(blockIndex 33), (blockIndex 277), ByShape.mark33, ByShape.mark277, ByShape.template402, [
       (EN.Certificate.SharedKeys.v33472,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove413),
       (EN.Certificate.SharedKeys.v36329,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1027)]⟩,
     ⟨(blockIndex 33), (blockIndex 278), ByShape.mark33, ByShape.mark278, ByShape.template402, [
       (EN.Certificate.SharedKeys.v33469,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove413),
       (EN.Certificate.SharedKeys.v36296,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1027)]⟩,
     ⟨(blockIndex 33), (blockIndex 279), ByShape.mark33, ByShape.mark279, ByShape.template402, [
       (EN.Certificate.SharedKeys.v33470,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove413),
       (EN.Certificate.SharedKeys.v36304,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1027)]⟩,
     ⟨(blockIndex 33), (blockIndex 280), ByShape.mark33, ByShape.mark280, ByShape.template402, [
       (EN.Certificate.SharedKeys.v33471,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove413),
       (EN.Certificate.SharedKeys.v36312,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1027)]⟩,
     ⟨(blockIndex 33), (blockIndex 281), ByShape.mark33, ByShape.mark281, ByShape.template415, [
       (EN.Certificate.SharedKeys.v33445,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove416),
       (EN.Certificate.SharedKeys.v36322,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1031)]⟩,
     ⟨(blockIndex 33), (blockIndex 282), ByShape.mark33, ByShape.mark282, ByShape.template415, [
       (EN.Certificate.SharedKeys.v33490,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove416),
       (EN.Certificate.SharedKeys.v36336,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1031)]⟩,
     ⟨(blockIndex 33), (blockIndex 283), ByShape.mark33, ByShape.mark283, ByShape.template415, [
       (EN.Certificate.SharedKeys.v33491,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove416),
       (EN.Certificate.SharedKeys.v36337,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1031)]⟩,
     ⟨(blockIndex 33), (blockIndex 284), ByShape.mark33, ByShape.mark284, ByShape.template415, [
       (EN.Certificate.SharedKeys.v33466,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove416),
       (EN.Certificate.SharedKeys.v36327,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1031)]⟩,
     ⟨(blockIndex 33), (blockIndex 285), ByShape.mark33, ByShape.mark285, ByShape.template415, [
       (EN.Certificate.SharedKeys.v33475,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove416),
       (EN.Certificate.SharedKeys.v36332,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1031)]⟩,
     ⟨(blockIndex 33), (blockIndex 286), ByShape.mark33, ByShape.mark286, ByShape.template415, [
       (EN.Certificate.SharedKeys.v33456,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove416),
       (EN.Certificate.SharedKeys.v36289,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1031)]⟩,
     ⟨(blockIndex 33), (blockIndex 287), ByShape.mark33, ByShape.mark287, ByShape.template415, [
       (EN.Certificate.SharedKeys.v33496,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove416),
       (EN.Certificate.SharedKeys.v36338,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1031)]⟩,
     ⟨(blockIndex 33), (blockIndex 288), ByShape.mark33, ByShape.mark288, ByShape.template415, [
       (EN.Certificate.SharedKeys.v33494,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove416),
       (EN.Certificate.SharedKeys.v36306,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1031)]⟩,
     ⟨(blockIndex 33), (blockIndex 289), ByShape.mark33, ByShape.mark289, ByShape.template415, [
       (EN.Certificate.SharedKeys.v33493,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove416),
       (EN.Certificate.SharedKeys.v36298,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1031)]⟩,
     ⟨(blockIndex 33), (blockIndex 290), ByShape.mark33, ByShape.mark290, ByShape.template415, [
       (EN.Certificate.SharedKeys.v33495,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove416),
       (EN.Certificate.SharedKeys.v36315,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1031)]⟩,
     ⟨(blockIndex 33), (blockIndex 291), ByShape.mark33, ByShape.mark291, ByShape.template403, [
       (EN.Certificate.SharedKeys.v33977,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove417),
       (EN.Certificate.SharedKeys.v36371,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1033)]⟩,
     ⟨(blockIndex 33), (blockIndex 292), ByShape.mark33, ByShape.mark292, ByShape.template403, [
       (EN.Certificate.SharedKeys.v33995,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove417),
       (EN.Certificate.SharedKeys.v36374,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1033)]⟩,
     ⟨(blockIndex 33), (blockIndex 293), ByShape.mark33, ByShape.mark293, ByShape.template403, [
       (EN.Certificate.SharedKeys.v33996,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove417),
       (EN.Certificate.SharedKeys.v36375,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1033)]⟩,
     ⟨(blockIndex 33), (blockIndex 294), ByShape.mark33, ByShape.mark294, ByShape.template403, [
       (EN.Certificate.SharedKeys.v33984,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove417),
       (EN.Certificate.SharedKeys.v36349,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1033)]⟩,
     ⟨(blockIndex 33), (blockIndex 295), ByShape.mark33, ByShape.mark295, ByShape.template403, [
       (EN.Certificate.SharedKeys.v33998,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove417),
       (EN.Certificate.SharedKeys.v36376,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1033)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives5088
end
end
end

/- ENReplay.Batches.ProofsBlock344.B0078 -/
section
section
section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives5120


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 33), (blockIndex 296), ByShape.mark33, ByShape.mark296, ByShape.template403, [
      (EN.Certificate.SharedKeys.v33999,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove417),
      (EN.Certificate.SharedKeys.v36377,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1033)]⟩,
     ⟨(blockIndex 33), (blockIndex 297), ByShape.mark33, ByShape.mark297, ByShape.template403, [
       (EN.Certificate.SharedKeys.v33988,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove418),
       (EN.Certificate.SharedKeys.v36351,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1035)]⟩,
     ⟨(blockIndex 33), (blockIndex 298), ByShape.mark33, ByShape.mark298, ByShape.template403, [
       (EN.Certificate.SharedKeys.v34004,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove417),
       (EN.Certificate.SharedKeys.v36378,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1033)]⟩,
     ⟨(blockIndex 33), (blockIndex 299), ByShape.mark33, ByShape.mark299, ByShape.template403, [
       (EN.Certificate.SharedKeys.v34001,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove417),
       (EN.Certificate.SharedKeys.v36358,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1033)]⟩,
     ⟨(blockIndex 33), (blockIndex 300), ByShape.mark33, ByShape.mark300, ByShape.template403, [
       (EN.Certificate.SharedKeys.v34002,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove417),
       (EN.Certificate.SharedKeys.v36360,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1035)]⟩,
     ⟨(blockIndex 33), (blockIndex 301), ByShape.mark33, ByShape.mark301, ByShape.template403, [
       (EN.Certificate.SharedKeys.v34003,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove417),
       (EN.Certificate.SharedKeys.v36366,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1033)]⟩,
     ⟨(blockIndex 34), (blockIndex 34), ByShape.mark34, ByShape.mark34, ByShape.template384, [
       (EN.Certificate.SharedKeys.v17562,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove80),
       (EN.Certificate.SharedKeys.v25473,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove690)]⟩,
     ⟨(blockIndex 34), (blockIndex 35), ByShape.mark34, ByShape.mark35, ByShape.template384, [
       (EN.Certificate.SharedKeys.v17563,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove81),
       (EN.Certificate.SharedKeys.v25460,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove691)]⟩,
     ⟨(blockIndex 34), (blockIndex 36), ByShape.mark34, ByShape.mark36, ByShape.template384, [
       (EN.Certificate.SharedKeys.v17560,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove86),
       (EN.Certificate.SharedKeys.v25470,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove692)]⟩,
     ⟨(blockIndex 34), (blockIndex 37), ByShape.mark34, ByShape.mark37, ByShape.template384, [
       (EN.Certificate.SharedKeys.v17564,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove80),
       (EN.Certificate.SharedKeys.v25474,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove690)]⟩,
     ⟨(blockIndex 34), (blockIndex 38), ByShape.mark34, ByShape.mark38, ByShape.template384, [
       (EN.Certificate.SharedKeys.v17565,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove81),
       (EN.Certificate.SharedKeys.v25464,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove693)]⟩,
     ⟨(blockIndex 34), (blockIndex 39), ByShape.mark34, ByShape.mark39, ByShape.template384, [
       (EN.Certificate.SharedKeys.v17566,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove80),
       (EN.Certificate.SharedKeys.v25475,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove690)]⟩,
     ⟨(blockIndex 34), (blockIndex 40), ByShape.mark34, ByShape.mark40, ByShape.template385, [
       (EN.Certificate.SharedKeys.v07641,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 34), (blockIndex 41), ByShape.mark34, ByShape.mark41, ByShape.template386, [
       (EN.Certificate.SharedKeys.v19454,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove91),
       (EN.Certificate.SharedKeys.v27815,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove697)]⟩,
     ⟨(blockIndex 34), (blockIndex 42), ByShape.mark34, ByShape.mark42, ByShape.template385, [
       (EN.Certificate.SharedKeys.v07658,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 34), (blockIndex 43), ByShape.mark34, ByShape.mark43, ByShape.template386, [
       (EN.Certificate.SharedKeys.v19459,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove91),
       (EN.Certificate.SharedKeys.v27833,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove697)]⟩,
     ⟨(blockIndex 34), (blockIndex 44), ByShape.mark34, ByShape.mark44, ByShape.template385, [
       (EN.Certificate.SharedKeys.v07682,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 34), (blockIndex 45), ByShape.mark34, ByShape.mark45, ByShape.template386, [
       (EN.Certificate.SharedKeys.v19457,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove91),
       (EN.Certificate.SharedKeys.v27832,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove697)]⟩,
     ⟨(blockIndex 34), (blockIndex 46), ByShape.mark34, ByShape.mark46, ByShape.template385, [
       (EN.Certificate.SharedKeys.v07668,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove6)]⟩,
     ⟨(blockIndex 34), (blockIndex 47), ByShape.mark34, ByShape.mark47, ByShape.template386, [
       (EN.Certificate.SharedKeys.v19439,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove91),
       (EN.Certificate.SharedKeys.v27834,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove697)]⟩,
     ⟨(blockIndex 34), (blockIndex 48), ByShape.mark34, ByShape.mark48, ByShape.template385, [
       (EN.Certificate.SharedKeys.v07694,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove6)]⟩,
     ⟨(blockIndex 34), (blockIndex 49), ByShape.mark34, ByShape.mark49, ByShape.template386, [
       (EN.Certificate.SharedKeys.v19460,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove91),
       (EN.Certificate.SharedKeys.v27838,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove697)]⟩,
     ⟨(blockIndex 34), (blockIndex 50), ByShape.mark34, ByShape.mark50, ByShape.template385, [
       (EN.Certificate.SharedKeys.v07704,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 34), (blockIndex 51), ByShape.mark34, ByShape.mark51, ByShape.template386, [
       (EN.Certificate.SharedKeys.v19445,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove91),
       (EN.Certificate.SharedKeys.v27836,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove697)]⟩,
     ⟨(blockIndex 34), (blockIndex 52), ByShape.mark34, ByShape.mark52, ByShape.template386, [
       (EN.Certificate.SharedKeys.v19450,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove91),
       (EN.Certificate.SharedKeys.v27835,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove697)]⟩,
     ⟨(blockIndex 34), (blockIndex 53), ByShape.mark34, ByShape.mark53, ByShape.template387, [
       (EN.Certificate.SharedKeys.v19954,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove93),
       (EN.Certificate.SharedKeys.v27969,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove698)]⟩,
     ⟨(blockIndex 34), (blockIndex 54), ByShape.mark34, ByShape.mark54, ByShape.template387, [
       (EN.Certificate.SharedKeys.v19960,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove93),
       (EN.Certificate.SharedKeys.v27996,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove698)]⟩,
     ⟨(blockIndex 34), (blockIndex 55), ByShape.mark34, ByShape.mark55, ByShape.template387, [
       (EN.Certificate.SharedKeys.v19965,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove93),
       (EN.Certificate.SharedKeys.v28003,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove698)]⟩,
     ⟨(blockIndex 34), (blockIndex 56), ByShape.mark34, ByShape.mark56, ByShape.template387, [
       (EN.Certificate.SharedKeys.v19960,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove95),
       (EN.Certificate.SharedKeys.v27979,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove698)]⟩,
     ⟨(blockIndex 34), (blockIndex 57), ByShape.mark34, ByShape.mark57, ByShape.template387, [
       (EN.Certificate.SharedKeys.v19967,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove93),
       (EN.Certificate.SharedKeys.v28004,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove698)]⟩,
     ⟨(blockIndex 34), (blockIndex 58), ByShape.mark34, ByShape.mark58, ByShape.template387, [
       (EN.Certificate.SharedKeys.v19968,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove93),
       (EN.Certificate.SharedKeys.v28006,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove698)]⟩,
     ⟨(blockIndex 34), (blockIndex 59), ByShape.mark34, ByShape.mark59, ByShape.template387, [
       (EN.Certificate.SharedKeys.v19970,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove93),
       (EN.Certificate.SharedKeys.v28008,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove698)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives5120
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives5152


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 34), (blockIndex 60), ByShape.mark34, ByShape.mark60, ByShape.template387, [
      (EN.Certificate.SharedKeys.v19970,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove95),
      (EN.Certificate.SharedKeys.v28007,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove698)]⟩,
     ⟨(blockIndex 34), (blockIndex 61), ByShape.mark34, ByShape.mark61, ByShape.template388, [
       (EN.Certificate.SharedKeys.v20171,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove99),
       (EN.Certificate.SharedKeys.v29140,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove703)]⟩,
     ⟨(blockIndex 34), (blockIndex 62), ByShape.mark34, ByShape.mark62, ByShape.template388, [
       (EN.Certificate.SharedKeys.v20195,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove99),
       (EN.Certificate.SharedKeys.v29159,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove703)]⟩,
     ⟨(blockIndex 34), (blockIndex 63), ByShape.mark34, ByShape.mark63, ByShape.template388, [
       (EN.Certificate.SharedKeys.v20198,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove99),
       (EN.Certificate.SharedKeys.v29167,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove703)]⟩,
     ⟨(blockIndex 34), (blockIndex 64), ByShape.mark34, ByShape.mark64, ByShape.template388, [
       (EN.Certificate.SharedKeys.v20178,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove99),
       (EN.Certificate.SharedKeys.v29168,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove703)]⟩,
     ⟨(blockIndex 34), (blockIndex 65), ByShape.mark34, ByShape.mark65, ByShape.template388, [
       (EN.Certificate.SharedKeys.v20190,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove99),
       (EN.Certificate.SharedKeys.v29171,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove703)]⟩,
     ⟨(blockIndex 34), (blockIndex 66), ByShape.mark34, ByShape.mark66, ByShape.template388, [
       (EN.Certificate.SharedKeys.v20184,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove99),
       (EN.Certificate.SharedKeys.v29169,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove703)]⟩,
     ⟨(blockIndex 34), (blockIndex 67), ByShape.mark34, ByShape.mark67, ByShape.template388, [
       (EN.Certificate.SharedKeys.v20200,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove99),
       (EN.Certificate.SharedKeys.v29173,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove703)]⟩,
     ⟨(blockIndex 34), (blockIndex 68), ByShape.mark34, ByShape.mark68, ByShape.template388, [
       (EN.Certificate.SharedKeys.v20201,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove99),
       (EN.Certificate.SharedKeys.v29172,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove703)]⟩,
     ⟨(blockIndex 34), (blockIndex 69), ByShape.mark34, ByShape.mark69, ByShape.template389, [
       (EN.Certificate.SharedKeys.v20505,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove101),
       (EN.Certificate.SharedKeys.v29417,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove704)]⟩,
     ⟨(blockIndex 34), (blockIndex 70), ByShape.mark34, ByShape.mark70, ByShape.template389, [
       (EN.Certificate.SharedKeys.v20520,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove101),
       (EN.Certificate.SharedKeys.v29447,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove704)]⟩,
     ⟨(blockIndex 34), (blockIndex 71), ByShape.mark34, ByShape.mark71, ByShape.template389, [
       (EN.Certificate.SharedKeys.v20526,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove101),
       (EN.Certificate.SharedKeys.v29455,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove704)]⟩,
     ⟨(blockIndex 34), (blockIndex 72), ByShape.mark34, ByShape.mark72, ByShape.template389, [
       (EN.Certificate.SharedKeys.v20513,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove101),
       (EN.Certificate.SharedKeys.v29428,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove704)]⟩,
     ⟨(blockIndex 34), (blockIndex 73), ByShape.mark34, ByShape.mark73, ByShape.template389, [
       (EN.Certificate.SharedKeys.v20528,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove101),
       (EN.Certificate.SharedKeys.v29456,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove704)]⟩,
     ⟨(blockIndex 34), (blockIndex 74), ByShape.mark34, ByShape.mark74, ByShape.template389, [
       (EN.Certificate.SharedKeys.v20530,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove101),
       (EN.Certificate.SharedKeys.v29459,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove704)]⟩,
     ⟨(blockIndex 34), (blockIndex 75), ByShape.mark34, ByShape.mark75, ByShape.template389, [
       (EN.Certificate.SharedKeys.v20529,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove101),
       (EN.Certificate.SharedKeys.v29457,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove704)]⟩,
     ⟨(blockIndex 34), (blockIndex 76), ByShape.mark34, ByShape.mark76, ByShape.template389, [
       (EN.Certificate.SharedKeys.v20533,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove101),
       (EN.Certificate.SharedKeys.v29461,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove704)]⟩,
     ⟨(blockIndex 34), (blockIndex 77), ByShape.mark34, ByShape.mark77, ByShape.template389, [
       (EN.Certificate.SharedKeys.v20532,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove101),
       (EN.Certificate.SharedKeys.v29460,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove704)]⟩,
     ⟨(blockIndex 34), (blockIndex 78), ByShape.mark34, ByShape.mark78, ByShape.template404, [
       (EN.Certificate.SharedKeys.v07640,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 34), (blockIndex 79), ByShape.mark34, ByShape.mark79, ByShape.template405, [
       (EN.Certificate.SharedKeys.v19456,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove130),
       (EN.Certificate.SharedKeys.v27821,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove723)]⟩,
     ⟨(blockIndex 34), (blockIndex 80), ByShape.mark34, ByShape.mark80, ByShape.template404, [
       (EN.Certificate.SharedKeys.v07657,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 34), (blockIndex 81), ByShape.mark34, ByShape.mark81, ByShape.template405, [
       (EN.Certificate.SharedKeys.v19441,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove130),
       (EN.Certificate.SharedKeys.v27851,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove723)]⟩,
     ⟨(blockIndex 34), (blockIndex 82), ByShape.mark34, ByShape.mark82, ByShape.template404, [
       (EN.Certificate.SharedKeys.v07681,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 34), (blockIndex 83), ByShape.mark34, ByShape.mark83, ByShape.template405, [
       (EN.Certificate.SharedKeys.v19464,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove130),
       (EN.Certificate.SharedKeys.v27865,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove723)]⟩,
     ⟨(blockIndex 34), (blockIndex 84), ByShape.mark34, ByShape.mark84, ByShape.template404, [
       (EN.Certificate.SharedKeys.v07669,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove6)]⟩,
     ⟨(blockIndex 34), (blockIndex 85), ByShape.mark34, ByShape.mark85, ByShape.template405, [
       (EN.Certificate.SharedKeys.v19463,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove130),
       (EN.Certificate.SharedKeys.v27845,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove723)]⟩,
     ⟨(blockIndex 34), (blockIndex 86), ByShape.mark34, ByShape.mark86, ByShape.template404, [
       (EN.Certificate.SharedKeys.v07694,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 34), (blockIndex 87), ByShape.mark34, ByShape.mark87, ByShape.template405, [
       (EN.Certificate.SharedKeys.v19460,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove130),
       (EN.Certificate.SharedKeys.v27838,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove723)]⟩,
     ⟨(blockIndex 34), (blockIndex 88), ByShape.mark34, ByShape.mark88, ByShape.template404, [
       (EN.Certificate.SharedKeys.v07703,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 34), (blockIndex 89), ByShape.mark34, ByShape.mark89, ByShape.template405, [
       (EN.Certificate.SharedKeys.v19447,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove130),
       (EN.Certificate.SharedKeys.v27860,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove723)]⟩,
     ⟨(blockIndex 34), (blockIndex 90), ByShape.mark34, ByShape.mark90, ByShape.template405, [
       (EN.Certificate.SharedKeys.v19452,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove130),
       (EN.Certificate.SharedKeys.v27856,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove723)]⟩,
     ⟨(blockIndex 34), (blockIndex 91), ByShape.mark34, ByShape.mark91, ByShape.template406, [
       (EN.Certificate.SharedKeys.v20169,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove132),
       (EN.Certificate.SharedKeys.v29144,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove724)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives5152
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives5184


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 34), (blockIndex 92), ByShape.mark34, ByShape.mark92, ByShape.template406, [
      (EN.Certificate.SharedKeys.v20176,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove132),
      (EN.Certificate.SharedKeys.v29178,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove724)]⟩,
     ⟨(blockIndex 34), (blockIndex 93), ByShape.mark34, ByShape.mark93, ByShape.template406, [
       (EN.Certificate.SharedKeys.v20187,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove132),
       (EN.Certificate.SharedKeys.v29193,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove724)]⟩,
     ⟨(blockIndex 34), (blockIndex 94), ByShape.mark34, ByShape.mark94, ByShape.template406, [
       (EN.Certificate.SharedKeys.v20182,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove132),
       (EN.Certificate.SharedKeys.v29184,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove724)]⟩,
     ⟨(blockIndex 34), (blockIndex 95), ByShape.mark34, ByShape.mark95, ByShape.template406, [
       (EN.Certificate.SharedKeys.v20189,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove132),
       (EN.Certificate.SharedKeys.v29163,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove724)]⟩,
     ⟨(blockIndex 34), (blockIndex 96), ByShape.mark34, ByShape.mark96, ByShape.template406, [
       (EN.Certificate.SharedKeys.v20190,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove132),
       (EN.Certificate.SharedKeys.v29171,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove724)]⟩,
     ⟨(blockIndex 34), (blockIndex 97), ByShape.mark34, ByShape.mark97, ByShape.template406, [
       (EN.Certificate.SharedKeys.v20192,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove132),
       (EN.Certificate.SharedKeys.v29195,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove724)]⟩,
     ⟨(blockIndex 34), (blockIndex 98), ByShape.mark34, ByShape.mark98, ByShape.template406, [
       (EN.Certificate.SharedKeys.v20193,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove132),
       (EN.Certificate.SharedKeys.v29194,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove724)]⟩,
     ⟨(blockIndex 34), (blockIndex 99), ByShape.mark34, ByShape.mark99, ByShape.template407, [
       (EN.Certificate.SharedKeys.v19956,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove137),
       (EN.Certificate.SharedKeys.v27972,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove728)]⟩,
     ⟨(blockIndex 34), (blockIndex 100), ByShape.mark34, ByShape.mark100, ByShape.template407, [
       (EN.Certificate.SharedKeys.v19972,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove137),
       (EN.Certificate.SharedKeys.v28012,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove728)]⟩,
     ⟨(blockIndex 34), (blockIndex 101), ByShape.mark34, ByShape.mark101, ByShape.template407, [
       (EN.Certificate.SharedKeys.v19974,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove137),
       (EN.Certificate.SharedKeys.v28021,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove728)]⟩,
     ⟨(blockIndex 34), (blockIndex 102), ByShape.mark34, ByShape.mark102, ByShape.template407, [
       (EN.Certificate.SharedKeys.v19962,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove137),
       (EN.Certificate.SharedKeys.v27999,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove728)]⟩,
     ⟨(blockIndex 34), (blockIndex 103), ByShape.mark34, ByShape.mark103, ByShape.template407, [
       (EN.Certificate.SharedKeys.v19968,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove137),
       (EN.Certificate.SharedKeys.v28006,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove728)]⟩,
     ⟨(blockIndex 34), (blockIndex 104), ByShape.mark34, ByShape.mark104, ByShape.template407, [
       (EN.Certificate.SharedKeys.v19962,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove139),
       (EN.Certificate.SharedKeys.v27982,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove728)]⟩,
     ⟨(blockIndex 34), (blockIndex 105), ByShape.mark34, ByShape.mark105, ByShape.template407, [
       (EN.Certificate.SharedKeys.v19976,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove137),
       (EN.Certificate.SharedKeys.v28023,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove728)]⟩,
     ⟨(blockIndex 34), (blockIndex 106), ByShape.mark34, ByShape.mark106, ByShape.template407, [
       (EN.Certificate.SharedKeys.v19976,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove139),
       (EN.Certificate.SharedKeys.v28022,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove728)]⟩,
     ⟨(blockIndex 34), (blockIndex 107), ByShape.mark34, ByShape.mark107, ByShape.template408, [
       (EN.Certificate.SharedKeys.v20508,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove141),
       (EN.Certificate.SharedKeys.v29421,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove729)]⟩,
     ⟨(blockIndex 34), (blockIndex 108), ByShape.mark34, ByShape.mark108, ByShape.template408, [
       (EN.Certificate.SharedKeys.v20536,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove141),
       (EN.Certificate.SharedKeys.v29466,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove729)]⟩,
     ⟨(blockIndex 34), (blockIndex 109), ByShape.mark34, ByShape.mark109, ByShape.template408, [
       (EN.Certificate.SharedKeys.v20543,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove141),
       (EN.Certificate.SharedKeys.v29481,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove729)]⟩,
     ⟨(blockIndex 34), (blockIndex 110), ByShape.mark34, ByShape.mark110, ByShape.template408, [
       (EN.Certificate.SharedKeys.v20540,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove141),
       (EN.Certificate.SharedKeys.v29472,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove729)]⟩,
     ⟨(blockIndex 34), (blockIndex 111), ByShape.mark34, ByShape.mark111, ByShape.template408, [
       (EN.Certificate.SharedKeys.v20523,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove141),
       (EN.Certificate.SharedKeys.v29451,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove729)]⟩,
     ⟨(blockIndex 34), (blockIndex 112), ByShape.mark34, ByShape.mark112, ByShape.template408, [
       (EN.Certificate.SharedKeys.v20530,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove141),
       (EN.Certificate.SharedKeys.v29459,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove729)]⟩,
     ⟨(blockIndex 34), (blockIndex 113), ByShape.mark34, ByShape.mark113, ByShape.template408, [
       (EN.Certificate.SharedKeys.v20516,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove141),
       (EN.Certificate.SharedKeys.v29432,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove729)]⟩,
     ⟨(blockIndex 34), (blockIndex 114), ByShape.mark34, ByShape.mark114, ByShape.template408, [
       (EN.Certificate.SharedKeys.v20546,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove141),
       (EN.Certificate.SharedKeys.v29483,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove729)]⟩,
     ⟨(blockIndex 34), (blockIndex 115), ByShape.mark34, ByShape.mark115, ByShape.template408, [
       (EN.Certificate.SharedKeys.v20545,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove141),
       (EN.Certificate.SharedKeys.v29482,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove729)]⟩,
     ⟨(blockIndex 34), (blockIndex 116), ByShape.mark34, ByShape.mark116, ByShape.template390, [
       (EN.Certificate.SharedKeys.v23668,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v33339,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove766)]⟩,
     ⟨(blockIndex 34), (blockIndex 117), ByShape.mark34, ByShape.mark117, ByShape.template390, [
       (EN.Certificate.SharedKeys.v23672,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v33345,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove766)]⟩,
     ⟨(blockIndex 34), (blockIndex 118), ByShape.mark34, ByShape.mark118, ByShape.template390, [
       (EN.Certificate.SharedKeys.v23678,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v33361,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove766)]⟩,
     ⟨(blockIndex 34), (blockIndex 119), ByShape.mark34, ByShape.mark119, ByShape.template390, [
       (EN.Certificate.SharedKeys.v23674,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove172),
       (EN.Certificate.SharedKeys.v33348,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove767)]⟩,
     ⟨(blockIndex 34), (blockIndex 120), ByShape.mark34, ByShape.mark120, ByShape.template390, [
       (EN.Certificate.SharedKeys.v23680,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v33362,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove766)]⟩,
     ⟨(blockIndex 34), (blockIndex 121), ByShape.mark34, ByShape.mark121, ByShape.template390, [
       (EN.Certificate.SharedKeys.v23682,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v33366,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove766)]⟩,
     ⟨(blockIndex 34), (blockIndex 122), ByShape.mark34, ByShape.mark122, ByShape.template390, [
       (EN.Certificate.SharedKeys.v23683,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v33363,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove766)]⟩,
     ⟨(blockIndex 34), (blockIndex 123), ByShape.mark34, ByShape.mark123, ByShape.template390, [
       (EN.Certificate.SharedKeys.v23684,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v33364,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove766)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives5184
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives5216


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 34), (blockIndex 124), ByShape.mark34, ByShape.mark124, ByShape.template391, [
      (EN.Certificate.SharedKeys.v23805,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove174),
      (EN.Certificate.SharedKeys.v33444,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove768)]⟩,
     ⟨(blockIndex 34), (blockIndex 125), ByShape.mark34, ByShape.mark125, ByShape.template391, [
       (EN.Certificate.SharedKeys.v23812,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove174),
       (EN.Certificate.SharedKeys.v33465,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove768)]⟩,
     ⟨(blockIndex 34), (blockIndex 126), ByShape.mark34, ByShape.mark126, ByShape.template391, [
       (EN.Certificate.SharedKeys.v23818,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove174),
       (EN.Certificate.SharedKeys.v33482,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove768)]⟩,
     ⟨(blockIndex 34), (blockIndex 127), ByShape.mark34, ByShape.mark127, ByShape.template391, [
       (EN.Certificate.SharedKeys.v23812,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove176),
       (EN.Certificate.SharedKeys.v33455,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove768)]⟩,
     ⟨(blockIndex 34), (blockIndex 128), ByShape.mark34, ByShape.mark128, ByShape.template391, [
       (EN.Certificate.SharedKeys.v23820,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove174),
       (EN.Certificate.SharedKeys.v33483,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove768)]⟩,
     ⟨(blockIndex 34), (blockIndex 129), ByShape.mark34, ByShape.mark129, ByShape.template391, [
       (EN.Certificate.SharedKeys.v23821,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove174),
       (EN.Certificate.SharedKeys.v33485,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove768)]⟩,
     ⟨(blockIndex 34), (blockIndex 130), ByShape.mark34, ByShape.mark130, ByShape.template391, [
       (EN.Certificate.SharedKeys.v23823,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove174),
       (EN.Certificate.SharedKeys.v33489,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove768)]⟩,
     ⟨(blockIndex 34), (blockIndex 131), ByShape.mark34, ByShape.mark131, ByShape.template391, [
       (EN.Certificate.SharedKeys.v23823,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove176),
       (EN.Certificate.SharedKeys.v33486,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove768)]⟩,
     ⟨(blockIndex 34), (blockIndex 132), ByShape.mark34, ByShape.mark132, ByShape.template391, [
       (EN.Certificate.SharedKeys.v23824,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove174),
       (EN.Certificate.SharedKeys.v33487,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove768)]⟩,
     ⟨(blockIndex 34), (blockIndex 133), ByShape.mark34, ByShape.mark133, ByShape.template409, [
       (EN.Certificate.SharedKeys.v23807,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove181),
       (EN.Certificate.SharedKeys.v33447,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove771)]⟩,
     ⟨(blockIndex 34), (blockIndex 134), ByShape.mark34, ByShape.mark134, ByShape.template409, [
       (EN.Certificate.SharedKeys.v23826,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove181),
       (EN.Certificate.SharedKeys.v33492,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove771)]⟩,
     ⟨(blockIndex 34), (blockIndex 135), ByShape.mark34, ByShape.mark135, ByShape.template409, [
       (EN.Certificate.SharedKeys.v23829,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove181),
       (EN.Certificate.SharedKeys.v33503,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove771)]⟩,
     ⟨(blockIndex 34), (blockIndex 136), ByShape.mark34, ByShape.mark136, ByShape.template409, [
       (EN.Certificate.SharedKeys.v23814,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove181),
       (EN.Certificate.SharedKeys.v33468,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove771)]⟩,
     ⟨(blockIndex 34), (blockIndex 137), ByShape.mark34, ByShape.mark137, ByShape.template409, [
       (EN.Certificate.SharedKeys.v23821,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove181),
       (EN.Certificate.SharedKeys.v33485,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove771)]⟩,
     ⟨(blockIndex 34), (blockIndex 138), ByShape.mark34, ByShape.mark138, ByShape.template409, [
       (EN.Certificate.SharedKeys.v23814,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove183),
       (EN.Certificate.SharedKeys.v33458,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove771)]⟩,
     ⟨(blockIndex 34), (blockIndex 139), ByShape.mark34, ByShape.mark139, ByShape.template409, [
       (EN.Certificate.SharedKeys.v23831,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove181),
       (EN.Certificate.SharedKeys.v33507,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove771)]⟩,
     ⟨(blockIndex 34), (blockIndex 140), ByShape.mark34, ByShape.mark140, ByShape.template409, [
       (EN.Certificate.SharedKeys.v23832,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove181),
       (EN.Certificate.SharedKeys.v33505,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove771)]⟩,
     ⟨(blockIndex 34), (blockIndex 141), ByShape.mark34, ByShape.mark141, ByShape.template409, [
       (EN.Certificate.SharedKeys.v23831,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove183),
       (EN.Certificate.SharedKeys.v33504,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove771)]⟩,
     ⟨(blockIndex 34), (blockIndex 142), ByShape.mark34, ByShape.mark142, ByShape.template392, [
       (EN.Certificate.SharedKeys.v23986,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove185),
       (EN.Certificate.SharedKeys.v33979,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove772)]⟩,
     ⟨(blockIndex 34), (blockIndex 143), ByShape.mark34, ByShape.mark143, ByShape.template392, [
       (EN.Certificate.SharedKeys.v23999,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove185),
       (EN.Certificate.SharedKeys.v33997,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove772)]⟩,
     ⟨(blockIndex 34), (blockIndex 144), ByShape.mark34, ByShape.mark144, ByShape.template392, [
       (EN.Certificate.SharedKeys.v24005,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove185),
       (EN.Certificate.SharedKeys.v34013,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove772)]⟩,
     ⟨(blockIndex 34), (blockIndex 145), ByShape.mark34, ByShape.mark145, ByShape.template392, [
       (EN.Certificate.SharedKeys.v23991,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove185),
       (EN.Certificate.SharedKeys.v33986,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove772)]⟩,
     ⟨(blockIndex 34), (blockIndex 146), ByShape.mark34, ByShape.mark146, ByShape.template392, [
       (EN.Certificate.SharedKeys.v24001,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove187),
       (EN.Certificate.SharedKeys.v34000,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove773)]⟩,
     ⟨(blockIndex 34), (blockIndex 147), ByShape.mark34, ByShape.mark147, ByShape.template392, [
       (EN.Certificate.SharedKeys.v24007,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove185),
       (EN.Certificate.SharedKeys.v34014,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove772)]⟩,
     ⟨(blockIndex 34), (blockIndex 148), ByShape.mark34, ByShape.mark148, ByShape.template392, [
       (EN.Certificate.SharedKeys.v23994,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove187),
       (EN.Certificate.SharedKeys.v33990,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove773)]⟩,
     ⟨(blockIndex 34), (blockIndex 149), ByShape.mark34, ByShape.mark149, ByShape.template392, [
       (EN.Certificate.SharedKeys.v24011,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove185),
       (EN.Certificate.SharedKeys.v34018,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove772)]⟩,
     ⟨(blockIndex 34), (blockIndex 150), ByShape.mark34, ByShape.mark150, ByShape.template392, [
       (EN.Certificate.SharedKeys.v24009,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove185),
       (EN.Certificate.SharedKeys.v34015,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove772)]⟩,
     ⟨(blockIndex 34), (blockIndex 151), ByShape.mark34, ByShape.mark151, ByShape.template392, [
       (EN.Certificate.SharedKeys.v24010,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove185),
       (EN.Certificate.SharedKeys.v34016,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove772)]⟩,
     ⟨(blockIndex 34), (blockIndex 152), ByShape.mark34, ByShape.mark152, ByShape.template393, [
       (EN.Certificate.SharedKeys.v07639,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 34), (blockIndex 153), ByShape.mark34, ByShape.mark153, ByShape.template394, [
       (EN.Certificate.SharedKeys.v24649,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove247),
       (EN.Certificate.SharedKeys.v34907,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove841)]⟩,
     ⟨(blockIndex 34), (blockIndex 154), ByShape.mark34, ByShape.mark154, ByShape.template393, [
       (EN.Certificate.SharedKeys.v07656,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 34), (blockIndex 155), ByShape.mark34, ByShape.mark155, ByShape.template394, [
       (EN.Certificate.SharedKeys.v24655,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove247),
       (EN.Certificate.SharedKeys.v34911,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove841)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives5216
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives5248


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 34), (blockIndex 156), ByShape.mark34, ByShape.mark156, ByShape.template393, [
      (EN.Certificate.SharedKeys.v07680,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 34), (blockIndex 157), ByShape.mark34, ByShape.mark157, ByShape.template394, [
       (EN.Certificate.SharedKeys.v24654,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove247),
       (EN.Certificate.SharedKeys.v34916,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove841)]⟩,
     ⟨(blockIndex 34), (blockIndex 158), ByShape.mark34, ByShape.mark158, ByShape.template393, [
       (EN.Certificate.SharedKeys.v07667,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove6)]⟩,
     ⟨(blockIndex 34), (blockIndex 159), ByShape.mark34, ByShape.mark159, ByShape.template394, [
       (EN.Certificate.SharedKeys.v24658,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove247),
       (EN.Certificate.SharedKeys.v34913,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove843)]⟩,
     ⟨(blockIndex 34), (blockIndex 160), ByShape.mark34, ByShape.mark160, ByShape.template393, [
       (EN.Certificate.SharedKeys.v07693,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 34), (blockIndex 161), ByShape.mark34, ByShape.mark161, ByShape.template394, [
       (EN.Certificate.SharedKeys.v24657,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove247),
       (EN.Certificate.SharedKeys.v34918,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove841)]⟩,
     ⟨(blockIndex 34), (blockIndex 162), ByShape.mark34, ByShape.mark162, ByShape.template393, [
       (EN.Certificate.SharedKeys.v07702,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 34), (blockIndex 163), ByShape.mark34, ByShape.mark163, ByShape.template394, [
       (EN.Certificate.SharedKeys.v24661,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove247),
       (EN.Certificate.SharedKeys.v34922,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove841)]⟩,
     ⟨(blockIndex 34), (blockIndex 164), ByShape.mark34, ByShape.mark164, ByShape.template394, [
       (EN.Certificate.SharedKeys.v24660,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove247),
       (EN.Certificate.SharedKeys.v34920,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove841)]⟩,
     ⟨(blockIndex 34), (blockIndex 165), ByShape.mark34, ByShape.mark165, ByShape.template395, [
       (EN.Certificate.SharedKeys.v24932,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove249),
       (EN.Certificate.SharedKeys.v34964,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove845)]⟩,
     ⟨(blockIndex 34), (blockIndex 166), ByShape.mark34, ByShape.mark166, ByShape.template395, [
       (EN.Certificate.SharedKeys.v24942,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove249),
       (EN.Certificate.SharedKeys.v34977,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove845)]⟩,
     ⟨(blockIndex 34), (blockIndex 167), ByShape.mark34, ByShape.mark167, ByShape.template395, [
       (EN.Certificate.SharedKeys.v24941,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove249),
       (EN.Certificate.SharedKeys.v34982,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove845)]⟩,
     ⟨(blockIndex 34), (blockIndex 168), ByShape.mark34, ByShape.mark168, ByShape.template395, [
       (EN.Certificate.SharedKeys.v24943,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove249),
       (EN.Certificate.SharedKeys.v34971,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove845)]⟩,
     ⟨(blockIndex 34), (blockIndex 169), ByShape.mark34, ByShape.mark169, ByShape.template395, [
       (EN.Certificate.SharedKeys.v24946,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove249),
       (EN.Certificate.SharedKeys.v34984,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove845)]⟩,
     ⟨(blockIndex 34), (blockIndex 170), ByShape.mark34, ByShape.mark170, ByShape.template395, [
       (EN.Certificate.SharedKeys.v24945,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove249),
       (EN.Certificate.SharedKeys.v34985,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove845)]⟩,
     ⟨(blockIndex 34), (blockIndex 171), ByShape.mark34, ByShape.mark171, ByShape.template395, [
       (EN.Certificate.SharedKeys.v24949,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove249),
       (EN.Certificate.SharedKeys.v34989,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove845)]⟩,
     ⟨(blockIndex 34), (blockIndex 172), ByShape.mark34, ByShape.mark172, ByShape.template395, [
       (EN.Certificate.SharedKeys.v24948,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove249),
       (EN.Certificate.SharedKeys.v34987,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove845)]⟩,
     ⟨(blockIndex 34), (blockIndex 173), ByShape.mark34, ByShape.mark173, ByShape.template410, [
       (EN.Certificate.SharedKeys.v24936,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove253),
       (EN.Certificate.SharedKeys.v34966,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove849)]⟩,
     ⟨(blockIndex 34), (blockIndex 174), ByShape.mark34, ByShape.mark174, ByShape.template410, [
       (EN.Certificate.SharedKeys.v24972,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove253),
       (EN.Certificate.SharedKeys.v34991,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove849)]⟩,
     ⟨(blockIndex 34), (blockIndex 175), ByShape.mark34, ByShape.mark175, ByShape.template410, [
       (EN.Certificate.SharedKeys.v24971,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove253),
       (EN.Certificate.SharedKeys.v34994,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove849)]⟩,
     ⟨(blockIndex 34), (blockIndex 176), ByShape.mark34, ByShape.mark176, ByShape.template410, [
       (EN.Certificate.SharedKeys.v24953,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove253),
       (EN.Certificate.SharedKeys.v34979,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove849)]⟩,
     ⟨(blockIndex 34), (blockIndex 177), ByShape.mark34, ByShape.mark177, ByShape.template410, [
       (EN.Certificate.SharedKeys.v24945,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove253),
       (EN.Certificate.SharedKeys.v34985,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove849)]⟩,
     ⟨(blockIndex 34), (blockIndex 178), ByShape.mark34, ByShape.mark178, ByShape.template410, [
       (EN.Certificate.SharedKeys.v24960,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove253),
       (EN.Certificate.SharedKeys.v34973,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove849)]⟩,
     ⟨(blockIndex 34), (blockIndex 179), ByShape.mark34, ByShape.mark179, ByShape.template410, [
       (EN.Certificate.SharedKeys.v24975,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove253),
       (EN.Certificate.SharedKeys.v34998,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove849)]⟩,
     ⟨(blockIndex 34), (blockIndex 180), ByShape.mark34, ByShape.mark180, ByShape.template410, [
       (EN.Certificate.SharedKeys.v24974,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove253),
       (EN.Certificate.SharedKeys.v34996,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove849)]⟩,
     ⟨(blockIndex 34), (blockIndex 181), ByShape.mark34, ByShape.mark181, ByShape.template396, [
       (EN.Certificate.SharedKeys.v25452,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove254),
       (EN.Certificate.SharedKeys.v35222,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove851)]⟩,
     ⟨(blockIndex 34), (blockIndex 182), ByShape.mark34, ByShape.mark182, ByShape.template396, [
       (EN.Certificate.SharedKeys.v25459,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove254),
       (EN.Certificate.SharedKeys.v35234,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove851)]⟩,
     ⟨(blockIndex 34), (blockIndex 183), ByShape.mark34, ByShape.mark183, ByShape.template396, [
       (EN.Certificate.SharedKeys.v25457,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove254),
       (EN.Certificate.SharedKeys.v35239,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove851)]⟩,
     ⟨(blockIndex 34), (blockIndex 184), ByShape.mark34, ByShape.mark184, ByShape.template396, [
       (EN.Certificate.SharedKeys.v25458,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove254),
       (EN.Certificate.SharedKeys.v35227,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove851)]⟩,
     ⟨(blockIndex 34), (blockIndex 185), ByShape.mark34, ByShape.mark185, ByShape.template396, [
       (EN.Certificate.SharedKeys.v25461,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove254),
       (EN.Certificate.SharedKeys.v35236,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove853)]⟩,
     ⟨(blockIndex 34), (blockIndex 186), ByShape.mark34, ByShape.mark186, ByShape.template396, [
       (EN.Certificate.SharedKeys.v25462,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove254),
       (EN.Certificate.SharedKeys.v35241,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove851)]⟩,
     ⟨(blockIndex 34), (blockIndex 187), ByShape.mark34, ByShape.mark187, ByShape.template396, [
       (EN.Certificate.SharedKeys.v25463,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove254),
       (EN.Certificate.SharedKeys.v35230,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove853)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives5248
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives5280


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 34), (blockIndex 188), ByShape.mark34, ByShape.mark188, ByShape.template396, [
      (EN.Certificate.SharedKeys.v25465,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove254),
      (EN.Certificate.SharedKeys.v35245,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove851)]⟩,
     ⟨(blockIndex 34), (blockIndex 189), ByShape.mark34, ByShape.mark189, ByShape.template396, [
       (EN.Certificate.SharedKeys.v25466,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove254),
       (EN.Certificate.SharedKeys.v35243,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove851)]⟩,
     ⟨(blockIndex 34), (blockIndex 190), ByShape.mark34, ByShape.mark190, ByShape.template397, [
       (EN.Certificate.SharedKeys.v27814,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove286),
       (EN.Certificate.SharedKeys.v35686,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove883)]⟩,
     ⟨(blockIndex 34), (blockIndex 191), ByShape.mark34, ByShape.mark191, ByShape.template397, [
       (EN.Certificate.SharedKeys.v27825,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove286),
       (EN.Certificate.SharedKeys.v35693,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove883)]⟩,
     ⟨(blockIndex 34), (blockIndex 192), ByShape.mark34, ByShape.mark192, ByShape.template397, [
       (EN.Certificate.SharedKeys.v27823,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove286),
       (EN.Certificate.SharedKeys.v35699,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove883)]⟩,
     ⟨(blockIndex 34), (blockIndex 193), ByShape.mark34, ByShape.mark193, ByShape.template397, [
       (EN.Certificate.SharedKeys.v27826,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove286),
       (EN.Certificate.SharedKeys.v35701,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove883)]⟩,
     ⟨(blockIndex 34), (blockIndex 194), ByShape.mark34, ByShape.mark194, ByShape.template397, [
       (EN.Certificate.SharedKeys.v27829,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove286),
       (EN.Certificate.SharedKeys.v35702,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove883)]⟩,
     ⟨(blockIndex 34), (blockIndex 195), ByShape.mark34, ByShape.mark195, ByShape.template397, [
       (EN.Certificate.SharedKeys.v27828,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove286),
       (EN.Certificate.SharedKeys.v35707,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove883)]⟩,
     ⟨(blockIndex 34), (blockIndex 196), ByShape.mark34, ByShape.mark196, ByShape.template397, [
       (EN.Certificate.SharedKeys.v27827,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove286),
       (EN.Certificate.SharedKeys.v35704,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove883)]⟩,
     ⟨(blockIndex 34), (blockIndex 197), ByShape.mark34, ByShape.mark197, ByShape.template397, [
       (EN.Certificate.SharedKeys.v27831,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove286),
       (EN.Certificate.SharedKeys.v35705,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove883)]⟩,
     ⟨(blockIndex 34), (blockIndex 198), ByShape.mark34, ByShape.mark198, ByShape.template398, [
       (EN.Certificate.SharedKeys.v27967,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove287),
       (EN.Certificate.SharedKeys.v35729,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove885)]⟩,
     ⟨(blockIndex 34), (blockIndex 199), ByShape.mark34, ByShape.mark199, ByShape.template398, [
       (EN.Certificate.SharedKeys.v27987,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove287),
       (EN.Certificate.SharedKeys.v35736,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove885)]⟩,
     ⟨(blockIndex 34), (blockIndex 200), ByShape.mark34, ByShape.mark200, ByShape.template398, [
       (EN.Certificate.SharedKeys.v27986,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove287),
       (EN.Certificate.SharedKeys.v35740,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove885)]⟩,
     ⟨(blockIndex 34), (blockIndex 201), ByShape.mark34, ByShape.mark201, ByShape.template398, [
       (EN.Certificate.SharedKeys.v27977,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove287),
       (EN.Certificate.SharedKeys.v35729,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove887)]⟩,
     ⟨(blockIndex 34), (blockIndex 202), ByShape.mark34, ByShape.mark202, ByShape.template398, [
       (EN.Certificate.SharedKeys.v27989,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove287),
       (EN.Certificate.SharedKeys.v35742,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove885)]⟩,
     ⟨(blockIndex 34), (blockIndex 203), ByShape.mark34, ByShape.mark203, ByShape.template398, [
       (EN.Certificate.SharedKeys.v27990,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove287),
       (EN.Certificate.SharedKeys.v35743,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove885)]⟩,
     ⟨(blockIndex 34), (blockIndex 204), ByShape.mark34, ByShape.mark204, ByShape.template398, [
       (EN.Certificate.SharedKeys.v27993,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove287),
       (EN.Certificate.SharedKeys.v35745,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove885)]⟩,
     ⟨(blockIndex 34), (blockIndex 205), ByShape.mark34, ByShape.mark205, ByShape.template398, [
       (EN.Certificate.SharedKeys.v27992,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove287),
       (EN.Certificate.SharedKeys.v35742,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove887)]⟩,
     ⟨(blockIndex 34), (blockIndex 206), ByShape.mark34, ByShape.mark206, ByShape.template398, [
       (EN.Certificate.SharedKeys.v27994,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove287),
       (EN.Certificate.SharedKeys.v35743,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove887)]⟩,
     ⟨(blockIndex 34), (blockIndex 207), ByShape.mark34, ByShape.mark207, ByShape.template399, [
       (EN.Certificate.SharedKeys.v29138,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove291),
       (EN.Certificate.SharedKeys.v35911,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove891)]⟩,
     ⟨(blockIndex 34), (blockIndex 208), ByShape.mark34, ByShape.mark208, ByShape.template399, [
       (EN.Certificate.SharedKeys.v29149,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove291),
       (EN.Certificate.SharedKeys.v35919,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove891)]⟩,
     ⟨(blockIndex 34), (blockIndex 209), ByShape.mark34, ByShape.mark209, ByShape.template399, [
       (EN.Certificate.SharedKeys.v29148,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove291),
       (EN.Certificate.SharedKeys.v35926,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove891)]⟩,
     ⟨(blockIndex 34), (blockIndex 210), ByShape.mark34, ByShape.mark210, ByShape.template399, [
       (EN.Certificate.SharedKeys.v29151,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove291),
       (EN.Certificate.SharedKeys.v35929,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove891)]⟩,
     ⟨(blockIndex 34), (blockIndex 211), ByShape.mark34, ByShape.mark211, ByShape.template399, [
       (EN.Certificate.SharedKeys.v29153,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove291),
       (EN.Certificate.SharedKeys.v35930,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove891)]⟩,
     ⟨(blockIndex 34), (blockIndex 212), ByShape.mark34, ByShape.mark212, ByShape.template399, [
       (EN.Certificate.SharedKeys.v29152,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove291),
       (EN.Certificate.SharedKeys.v35928,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove891)]⟩,
     ⟨(blockIndex 34), (blockIndex 213), ByShape.mark34, ByShape.mark213, ByShape.template399, [
       (EN.Certificate.SharedKeys.v29156,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove291),
       (EN.Certificate.SharedKeys.v35935,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove891)]⟩,
     ⟨(blockIndex 34), (blockIndex 214), ByShape.mark34, ByShape.mark214, ByShape.template399, [
       (EN.Certificate.SharedKeys.v29155,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove291),
       (EN.Certificate.SharedKeys.v35932,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove891)]⟩,
     ⟨(blockIndex 34), (blockIndex 215), ByShape.mark34, ByShape.mark215, ByShape.template399, [
       (EN.Certificate.SharedKeys.v29157,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove291),
       (EN.Certificate.SharedKeys.v35933,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove891)]⟩,
     ⟨(blockIndex 34), (blockIndex 216), ByShape.mark34, ByShape.mark216, ByShape.template400, [
       (EN.Certificate.SharedKeys.v29415,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove292),
       (EN.Certificate.SharedKeys.v35963,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove893)]⟩,
     ⟨(blockIndex 34), (blockIndex 217), ByShape.mark34, ByShape.mark217, ByShape.template400, [
       (EN.Certificate.SharedKeys.v29437,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove292),
       (EN.Certificate.SharedKeys.v35971,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove893)]⟩,
     ⟨(blockIndex 34), (blockIndex 218), ByShape.mark34, ByShape.mark218, ByShape.template400, [
       (EN.Certificate.SharedKeys.v29436,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove292),
       (EN.Certificate.SharedKeys.v35976,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove893)]⟩,
     ⟨(blockIndex 34), (blockIndex 219), ByShape.mark34, ByShape.mark219, ByShape.template400, [
       (EN.Certificate.SharedKeys.v29426,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove292),
       (EN.Certificate.SharedKeys.v35963,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove895)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives5280
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives5312


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 34), (blockIndex 220), ByShape.mark34, ByShape.mark220, ByShape.template400, [
      (EN.Certificate.SharedKeys.v29439,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove292),
      (EN.Certificate.SharedKeys.v35979,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove893)]⟩,
     ⟨(blockIndex 34), (blockIndex 221), ByShape.mark34, ByShape.mark221, ByShape.template400, [
       (EN.Certificate.SharedKeys.v29441,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove292),
       (EN.Certificate.SharedKeys.v35980,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove893)]⟩,
     ⟨(blockIndex 34), (blockIndex 222), ByShape.mark34, ByShape.mark222, ByShape.template400, [
       (EN.Certificate.SharedKeys.v29440,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove292),
       (EN.Certificate.SharedKeys.v35978,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove893)]⟩,
     ⟨(blockIndex 34), (blockIndex 223), ByShape.mark34, ByShape.mark223, ByShape.template400, [
       (EN.Certificate.SharedKeys.v29444,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove292),
       (EN.Certificate.SharedKeys.v35982,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove893)]⟩,
     ⟨(blockIndex 34), (blockIndex 224), ByShape.mark34, ByShape.mark224, ByShape.template400, [
       (EN.Certificate.SharedKeys.v29443,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove292),
       (EN.Certificate.SharedKeys.v35979,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove895)]⟩,
     ⟨(blockIndex 34), (blockIndex 225), ByShape.mark34, ByShape.mark225, ByShape.template400, [
       (EN.Certificate.SharedKeys.v29445,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove292),
       (EN.Certificate.SharedKeys.v35980,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove895)]⟩,
     ⟨(blockIndex 34), (blockIndex 226), ByShape.mark34, ByShape.mark226, ByShape.template411, [
       (EN.Certificate.SharedKeys.v27820,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove379),
       (EN.Certificate.SharedKeys.v35688,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove969)]⟩,
     ⟨(blockIndex 34), (blockIndex 227), ByShape.mark34, ByShape.mark227, ByShape.template411, [
       (EN.Certificate.SharedKeys.v27850,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove379),
       (EN.Certificate.SharedKeys.v35709,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove969)]⟩,
     ⟨(blockIndex 34), (blockIndex 228), ByShape.mark34, ByShape.mark228, ByShape.template411, [
       (EN.Certificate.SharedKeys.v27862,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove379),
       (EN.Certificate.SharedKeys.v35713,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove969)]⟩,
     ⟨(blockIndex 34), (blockIndex 229), ByShape.mark34, ByShape.mark229, ByShape.template411, [
       (EN.Certificate.SharedKeys.v27844,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove379),
       (EN.Certificate.SharedKeys.v35695,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove969)]⟩,
     ⟨(blockIndex 34), (blockIndex 230), ByShape.mark34, ByShape.mark230, ByShape.template411, [
       (EN.Certificate.SharedKeys.v27829,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove379),
       (EN.Certificate.SharedKeys.v35702,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove969)]⟩,
     ⟨(blockIndex 34), (blockIndex 231), ByShape.mark34, ByShape.mark231, ByShape.template411, [
       (EN.Certificate.SharedKeys.v27859,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove379),
       (EN.Certificate.SharedKeys.v35718,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove969)]⟩,
     ⟨(blockIndex 34), (blockIndex 232), ByShape.mark34, ByShape.mark232, ByShape.template411, [
       (EN.Certificate.SharedKeys.v27855,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove379),
       (EN.Certificate.SharedKeys.v35715,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove969)]⟩,
     ⟨(blockIndex 34), (blockIndex 233), ByShape.mark34, ByShape.mark233, ByShape.template411, [
       (EN.Certificate.SharedKeys.v27864,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove379),
       (EN.Certificate.SharedKeys.v35716,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove969)]⟩,
     ⟨(blockIndex 34), (blockIndex 234), ByShape.mark34, ByShape.mark234, ByShape.template412, [
       (EN.Certificate.SharedKeys.v29143,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove380),
       (EN.Certificate.SharedKeys.v35914,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove971)]⟩,
     ⟨(blockIndex 34), (blockIndex 235), ByShape.mark34, ByShape.mark235, ByShape.template412, [
       (EN.Certificate.SharedKeys.v29177,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove380),
       (EN.Certificate.SharedKeys.v35943,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove971)]⟩,
     ⟨(blockIndex 34), (blockIndex 236), ByShape.mark34, ByShape.mark236, ByShape.template412, [
       (EN.Certificate.SharedKeys.v29188,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove380),
       (EN.Certificate.SharedKeys.v35947,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove971)]⟩,
     ⟨(blockIndex 34), (blockIndex 237), ByShape.mark34, ByShape.mark237, ByShape.template412, [
       (EN.Certificate.SharedKeys.v29183,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove380),
       (EN.Certificate.SharedKeys.v35938,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove971)]⟩,
     ⟨(blockIndex 34), (blockIndex 238), ByShape.mark34, ByShape.mark238, ByShape.template412, [
       (EN.Certificate.SharedKeys.v29162,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove380),
       (EN.Certificate.SharedKeys.v35922,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove971)]⟩,
     ⟨(blockIndex 34), (blockIndex 239), ByShape.mark34, ByShape.mark239, ByShape.template412, [
       (EN.Certificate.SharedKeys.v29153,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove380),
       (EN.Certificate.SharedKeys.v35930,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove971)]⟩,
     ⟨(blockIndex 34), (blockIndex 240), ByShape.mark34, ByShape.mark240, ByShape.template412, [
       (EN.Certificate.SharedKeys.v29191,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove380),
       (EN.Certificate.SharedKeys.v35952,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove971)]⟩,
     ⟨(blockIndex 34), (blockIndex 241), ByShape.mark34, ByShape.mark241, ByShape.template412, [
       (EN.Certificate.SharedKeys.v29190,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove380),
       (EN.Certificate.SharedKeys.v35949,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove971)]⟩,
     ⟨(blockIndex 34), (blockIndex 242), ByShape.mark34, ByShape.mark242, ByShape.template412, [
       (EN.Certificate.SharedKeys.v29192,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove380),
       (EN.Certificate.SharedKeys.v35950,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove971)]⟩,
     ⟨(blockIndex 34), (blockIndex 243), ByShape.mark34, ByShape.mark243, ByShape.template413, [
       (EN.Certificate.SharedKeys.v27971,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove383),
       (EN.Certificate.SharedKeys.v35731,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove977)]⟩,
     ⟨(blockIndex 34), (blockIndex 244), ByShape.mark34, ByShape.mark244, ByShape.template413, [
       (EN.Certificate.SharedKeys.v28011,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove383),
       (EN.Certificate.SharedKeys.v35747,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove977)]⟩,
     ⟨(blockIndex 34), (blockIndex 245), ByShape.mark34, ByShape.mark245, ByShape.template413, [
       (EN.Certificate.SharedKeys.v28016,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove383),
       (EN.Certificate.SharedKeys.v35751,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove977)]⟩,
     ⟨(blockIndex 34), (blockIndex 246), ByShape.mark34, ByShape.mark246, ByShape.template413, [
       (EN.Certificate.SharedKeys.v27998,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove383),
       (EN.Certificate.SharedKeys.v35738,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove977)]⟩,
     ⟨(blockIndex 34), (blockIndex 247), ByShape.mark34, ByShape.mark247, ByShape.template413, [
       (EN.Certificate.SharedKeys.v27990,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove383),
       (EN.Certificate.SharedKeys.v35743,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove977)]⟩,
     ⟨(blockIndex 34), (blockIndex 248), ByShape.mark34, ByShape.mark248, ByShape.template413, [
       (EN.Certificate.SharedKeys.v27981,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove383),
       (EN.Certificate.SharedKeys.v35733,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove979)]⟩,
     ⟨(blockIndex 34), (blockIndex 249), ByShape.mark34, ByShape.mark249, ByShape.template413, [
       (EN.Certificate.SharedKeys.v28019,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove383),
       (EN.Certificate.SharedKeys.v35755,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove977)]⟩,
     ⟨(blockIndex 34), (blockIndex 250), ByShape.mark34, ByShape.mark250, ByShape.template413, [
       (EN.Certificate.SharedKeys.v28018,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove383),
       (EN.Certificate.SharedKeys.v35749,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove979)]⟩,
     ⟨(blockIndex 34), (blockIndex 251), ByShape.mark34, ByShape.mark251, ByShape.template413, [
       (EN.Certificate.SharedKeys.v28020,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove383),
       (EN.Certificate.SharedKeys.v35753,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove977)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives5312
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives5344


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 34), (blockIndex 252), ByShape.mark34, ByShape.mark252, ByShape.template414, [
      (EN.Certificate.SharedKeys.v29420,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove384),
      (EN.Certificate.SharedKeys.v35966,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove981)]⟩,
     ⟨(blockIndex 34), (blockIndex 253), ByShape.mark34, ByShape.mark253, ByShape.template414, [
       (EN.Certificate.SharedKeys.v29465,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove384),
       (EN.Certificate.SharedKeys.v35988,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove981)]⟩,
     ⟨(blockIndex 34), (blockIndex 254), ByShape.mark34, ByShape.mark254, ByShape.template414, [
       (EN.Certificate.SharedKeys.v29476,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove384),
       (EN.Certificate.SharedKeys.v35992,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove981)]⟩,
     ⟨(blockIndex 34), (blockIndex 255), ByShape.mark34, ByShape.mark255, ByShape.template414, [
       (EN.Certificate.SharedKeys.v29471,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove384),
       (EN.Certificate.SharedKeys.v35985,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove981)]⟩,
     ⟨(blockIndex 34), (blockIndex 256), ByShape.mark34, ByShape.mark256, ByShape.template414, [
       (EN.Certificate.SharedKeys.v29450,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove384),
       (EN.Certificate.SharedKeys.v35974,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove981)]⟩,
     ⟨(blockIndex 34), (blockIndex 257), ByShape.mark34, ByShape.mark257, ByShape.template414, [
       (EN.Certificate.SharedKeys.v29441,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove384),
       (EN.Certificate.SharedKeys.v35980,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove981)]⟩,
     ⟨(blockIndex 34), (blockIndex 258), ByShape.mark34, ByShape.mark258, ByShape.template414, [
       (EN.Certificate.SharedKeys.v29431,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove384),
       (EN.Certificate.SharedKeys.v35968,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove983)]⟩,
     ⟨(blockIndex 34), (blockIndex 259), ByShape.mark34, ByShape.mark259, ByShape.template414, [
       (EN.Certificate.SharedKeys.v29479,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove384),
       (EN.Certificate.SharedKeys.v35996,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove981)]⟩,
     ⟨(blockIndex 34), (blockIndex 260), ByShape.mark34, ByShape.mark260, ByShape.template414, [
       (EN.Certificate.SharedKeys.v29478,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove384),
       (EN.Certificate.SharedKeys.v35990,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove983)]⟩,
     ⟨(blockIndex 34), (blockIndex 261), ByShape.mark34, ByShape.mark261, ByShape.template414, [
       (EN.Certificate.SharedKeys.v29480,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove384),
       (EN.Certificate.SharedKeys.v35994,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove981)]⟩,
     ⟨(blockIndex 34), (blockIndex 262), ByShape.mark34, ByShape.mark262, ByShape.template401, [
       (EN.Certificate.SharedKeys.v33338,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove411),
       (EN.Certificate.SharedKeys.v36269,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1023)]⟩,
     ⟨(blockIndex 34), (blockIndex 263), ByShape.mark34, ByShape.mark263, ByShape.template401, [
       (EN.Certificate.SharedKeys.v33344,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove411),
       (EN.Certificate.SharedKeys.v36272,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1023)]⟩,
     ⟨(blockIndex 34), (blockIndex 264), ByShape.mark34, ByShape.mark264, ByShape.template401, [
       (EN.Certificate.SharedKeys.v33353,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove411),
       (EN.Certificate.SharedKeys.v36276,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1023)]⟩,
     ⟨(blockIndex 34), (blockIndex 265), ByShape.mark34, ByShape.mark265, ByShape.template401, [
       (EN.Certificate.SharedKeys.v33347,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove412),
       (EN.Certificate.SharedKeys.v36274,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1025)]⟩,
     ⟨(blockIndex 34), (blockIndex 266), ByShape.mark34, ByShape.mark266, ByShape.template401, [
       (EN.Certificate.SharedKeys.v33355,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove411),
       (EN.Certificate.SharedKeys.v36278,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1023)]⟩,
     ⟨(blockIndex 34), (blockIndex 267), ByShape.mark34, ByShape.mark267, ByShape.template401, [
       (EN.Certificate.SharedKeys.v33360,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove411),
       (EN.Certificate.SharedKeys.v36280,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1023)]⟩,
     ⟨(blockIndex 34), (blockIndex 268), ByShape.mark34, ByShape.mark268, ByShape.template401, [
       (EN.Certificate.SharedKeys.v33357,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove411),
       (EN.Certificate.SharedKeys.v36256,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1023)]⟩,
     ⟨(blockIndex 34), (blockIndex 269), ByShape.mark34, ByShape.mark269, ByShape.template401, [
       (EN.Certificate.SharedKeys.v33358,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove411),
       (EN.Certificate.SharedKeys.v36258,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1025)]⟩,
     ⟨(blockIndex 34), (blockIndex 270), ByShape.mark34, ByShape.mark270, ByShape.template401, [
       (EN.Certificate.SharedKeys.v33359,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove411),
       (EN.Certificate.SharedKeys.v36264,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1023)]⟩,
     ⟨(blockIndex 34), (blockIndex 271), ByShape.mark34, ByShape.mark271, ByShape.template402, [
       (EN.Certificate.SharedKeys.v33443,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove413),
       (EN.Certificate.SharedKeys.v36321,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1027)]⟩,
     ⟨(blockIndex 34), (blockIndex 272), ByShape.mark34, ByShape.mark272, ByShape.template402, [
       (EN.Certificate.SharedKeys.v33464,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove413),
       (EN.Certificate.SharedKeys.v36326,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1027)]⟩,
     ⟨(blockIndex 34), (blockIndex 273), ByShape.mark34, ByShape.mark273, ByShape.template402, [
       (EN.Certificate.SharedKeys.v33473,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove413),
       (EN.Certificate.SharedKeys.v36330,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1027)]⟩,
     ⟨(blockIndex 34), (blockIndex 274), ByShape.mark34, ByShape.mark274, ByShape.template402, [
       (EN.Certificate.SharedKeys.v33454,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove413),
       (EN.Certificate.SharedKeys.v36288,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1027)]⟩,
     ⟨(blockIndex 34), (blockIndex 275), ByShape.mark34, ByShape.mark275, ByShape.template402, [
       (EN.Certificate.SharedKeys.v33475,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove413),
       (EN.Certificate.SharedKeys.v36332,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1027)]⟩,
     ⟨(blockIndex 34), (blockIndex 276), ByShape.mark34, ByShape.mark276, ByShape.template402, [
       (EN.Certificate.SharedKeys.v33476,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove413),
       (EN.Certificate.SharedKeys.v36333,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1027)]⟩,
     ⟨(blockIndex 34), (blockIndex 277), ByShape.mark34, ByShape.mark277, ByShape.template402, [
       (EN.Certificate.SharedKeys.v33481,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove413),
       (EN.Certificate.SharedKeys.v36335,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1027)]⟩,
     ⟨(blockIndex 34), (blockIndex 278), ByShape.mark34, ByShape.mark278, ByShape.template402, [
       (EN.Certificate.SharedKeys.v33478,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove413),
       (EN.Certificate.SharedKeys.v36297,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1027)]⟩,
     ⟨(blockIndex 34), (blockIndex 279), ByShape.mark34, ByShape.mark279, ByShape.template402, [
       (EN.Certificate.SharedKeys.v33479,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove413),
       (EN.Certificate.SharedKeys.v36305,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1027)]⟩,
     ⟨(blockIndex 34), (blockIndex 280), ByShape.mark34, ByShape.mark280, ByShape.template402, [
       (EN.Certificate.SharedKeys.v33480,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove413),
       (EN.Certificate.SharedKeys.v36313,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1027)]⟩,
     ⟨(blockIndex 34), (blockIndex 281), ByShape.mark34, ByShape.mark281, ByShape.template415, [
       (EN.Certificate.SharedKeys.v33446,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove416),
       (EN.Certificate.SharedKeys.v36323,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1031)]⟩,
     ⟨(blockIndex 34), (blockIndex 282), ByShape.mark34, ByShape.mark282, ByShape.template415, [
       (EN.Certificate.SharedKeys.v33491,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove416),
       (EN.Certificate.SharedKeys.v36337,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1031)]⟩,
     ⟨(blockIndex 34), (blockIndex 283), ByShape.mark34, ByShape.mark283, ByShape.template415, [
       (EN.Certificate.SharedKeys.v33497,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove416),
       (EN.Certificate.SharedKeys.v36339,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1031)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives5344
end
end

section
section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives5376


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 34), (blockIndex 284), ByShape.mark34, ByShape.mark284, ByShape.template415, [
      (EN.Certificate.SharedKeys.v33467,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove416),
      (EN.Certificate.SharedKeys.v36328,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1031)]⟩,
     ⟨(blockIndex 34), (blockIndex 285), ByShape.mark34, ByShape.mark285, ByShape.template415, [
       (EN.Certificate.SharedKeys.v33476,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove416),
       (EN.Certificate.SharedKeys.v36333,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1031)]⟩,
     ⟨(blockIndex 34), (blockIndex 286), ByShape.mark34, ByShape.mark286, ByShape.template415, [
       (EN.Certificate.SharedKeys.v33457,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove416),
       (EN.Certificate.SharedKeys.v36290,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1031)]⟩,
     ⟨(blockIndex 34), (blockIndex 287), ByShape.mark34, ByShape.mark287, ByShape.template415, [
       (EN.Certificate.SharedKeys.v33502,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove416),
       (EN.Certificate.SharedKeys.v36341,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1031)]⟩,
     ⟨(blockIndex 34), (blockIndex 288), ByShape.mark34, ByShape.mark288, ByShape.template415, [
       (EN.Certificate.SharedKeys.v33500,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove416),
       (EN.Certificate.SharedKeys.v36307,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1031)]⟩,
     ⟨(blockIndex 34), (blockIndex 289), ByShape.mark34, ByShape.mark289, ByShape.template415, [
       (EN.Certificate.SharedKeys.v33499,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove416),
       (EN.Certificate.SharedKeys.v36299,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1031)]⟩,
     ⟨(blockIndex 34), (blockIndex 290), ByShape.mark34, ByShape.mark290, ByShape.template415, [
       (EN.Certificate.SharedKeys.v33501,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove416),
       (EN.Certificate.SharedKeys.v36316,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1031)]⟩,
     ⟨(blockIndex 34), (blockIndex 291), ByShape.mark34, ByShape.mark291, ByShape.template403, [
       (EN.Certificate.SharedKeys.v33978,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove417),
       (EN.Certificate.SharedKeys.v36372,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1033)]⟩,
     ⟨(blockIndex 34), (blockIndex 292), ByShape.mark34, ByShape.mark292, ByShape.template403, [
       (EN.Certificate.SharedKeys.v33996,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove417),
       (EN.Certificate.SharedKeys.v36375,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1033)]⟩,
     ⟨(blockIndex 34), (blockIndex 293), ByShape.mark34, ByShape.mark293, ByShape.template403, [
       (EN.Certificate.SharedKeys.v34005,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove417),
       (EN.Certificate.SharedKeys.v36379,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1033)]⟩,
     ⟨(blockIndex 34), (blockIndex 294), ByShape.mark34, ByShape.mark294, ByShape.template403, [
       (EN.Certificate.SharedKeys.v33985,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove417),
       (EN.Certificate.SharedKeys.v36350,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1033)]⟩,
     ⟨(blockIndex 34), (blockIndex 295), ByShape.mark34, ByShape.mark295, ByShape.template403, [
       (EN.Certificate.SharedKeys.v33999,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove418),
       (EN.Certificate.SharedKeys.v36377,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1035)]⟩,
     ⟨(blockIndex 34), (blockIndex 296), ByShape.mark34, ByShape.mark296, ByShape.template403, [
       (EN.Certificate.SharedKeys.v34007,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove417),
       (EN.Certificate.SharedKeys.v36381,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1033)]⟩,
     ⟨(blockIndex 34), (blockIndex 297), ByShape.mark34, ByShape.mark297, ByShape.template403, [
       (EN.Certificate.SharedKeys.v33989,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove418),
       (EN.Certificate.SharedKeys.v36352,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1035)]⟩,
     ⟨(blockIndex 34), (blockIndex 298), ByShape.mark34, ByShape.mark298, ByShape.template403, [
       (EN.Certificate.SharedKeys.v34012,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove417),
       (EN.Certificate.SharedKeys.v36383,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1033)]⟩,
     ⟨(blockIndex 34), (blockIndex 299), ByShape.mark34, ByShape.mark299, ByShape.template403, [
       (EN.Certificate.SharedKeys.v34009,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove417),
       (EN.Certificate.SharedKeys.v36359,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1033)]⟩,
     ⟨(blockIndex 34), (blockIndex 300), ByShape.mark34, ByShape.mark300, ByShape.template403, [
       (EN.Certificate.SharedKeys.v34010,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove417),
       (EN.Certificate.SharedKeys.v36361,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1035)]⟩,
     ⟨(blockIndex 34), (blockIndex 301), ByShape.mark34, ByShape.mark301, ByShape.template403, [
       (EN.Certificate.SharedKeys.v34011,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove417),
       (EN.Certificate.SharedKeys.v36367,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1033)]⟩,
     ⟨(blockIndex 35), (blockIndex 35), ByShape.mark35, ByShape.mark35, ByShape.template384, [
       (EN.Certificate.SharedKeys.v17563,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove85),
       (EN.Certificate.SharedKeys.v25458,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove690)]⟩,
     ⟨(blockIndex 35), (blockIndex 36), ByShape.mark35, ByShape.mark36, ByShape.template384, [
       (EN.Certificate.SharedKeys.v17560,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove87),
       (EN.Certificate.SharedKeys.v25461,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove690)]⟩,
     ⟨(blockIndex 35), (blockIndex 37), ByShape.mark35, ByShape.mark37, ByShape.template384, [
       (EN.Certificate.SharedKeys.v17565,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove82),
       (EN.Certificate.SharedKeys.v25464,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove690)]⟩,
     ⟨(blockIndex 35), (blockIndex 38), ByShape.mark35, ByShape.mark38, ByShape.template384, [
       (EN.Certificate.SharedKeys.v17565,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove84),
       (EN.Certificate.SharedKeys.v25463,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove690)]⟩,
     ⟨(blockIndex 35), (blockIndex 39), ByShape.mark35, ByShape.mark39, ByShape.template384, [
       (EN.Certificate.SharedKeys.v17566,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove82),
       (EN.Certificate.SharedKeys.v25465,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove690)]⟩,
     ⟨(blockIndex 35), (blockIndex 40), ByShape.mark35, ByShape.mark40, ByShape.template385, [
       (EN.Certificate.SharedKeys.v07641,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 35), (blockIndex 41), ByShape.mark35, ByShape.mark41, ByShape.template386, [
       (EN.Certificate.SharedKeys.v19454,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove92),
       (EN.Certificate.SharedKeys.v27814,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove697)]⟩,
     ⟨(blockIndex 35), (blockIndex 42), ByShape.mark35, ByShape.mark42, ByShape.template385, [
       (EN.Certificate.SharedKeys.v07658,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 35), (blockIndex 43), ByShape.mark35, ByShape.mark43, ByShape.template386, [
       (EN.Certificate.SharedKeys.v19459,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove92),
       (EN.Certificate.SharedKeys.v27825,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove697)]⟩,
     ⟨(blockIndex 35), (blockIndex 44), ByShape.mark35, ByShape.mark44, ByShape.template385, [
       (EN.Certificate.SharedKeys.v07688,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 35), (blockIndex 45), ByShape.mark35, ByShape.mark45, ByShape.template386, [
       (EN.Certificate.SharedKeys.v19458,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove91),
       (EN.Certificate.SharedKeys.v27824,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove697)]⟩,
     ⟨(blockIndex 35), (blockIndex 46), ByShape.mark35, ByShape.mark46, ByShape.template385, [
       (EN.Certificate.SharedKeys.v07668,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove7)]⟩,
     ⟨(blockIndex 35), (blockIndex 47), ByShape.mark35, ByShape.mark47, ByShape.template386, [
       (EN.Certificate.SharedKeys.v19439,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove92),
       (EN.Certificate.SharedKeys.v27826,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove697)]⟩,
     ⟨(blockIndex 35), (blockIndex 48), ByShape.mark35, ByShape.mark48, ByShape.template385, [
       (EN.Certificate.SharedKeys.v07698,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove6)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives5376
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives5408


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 35), (blockIndex 49), ByShape.mark35, ByShape.mark49, ByShape.template386, [
      (EN.Certificate.SharedKeys.v19461,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove92),
      (EN.Certificate.SharedKeys.v27830,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove697)]⟩,
     ⟨(blockIndex 35), (blockIndex 50), ByShape.mark35, ByShape.mark50, ByShape.template385, [
       (EN.Certificate.SharedKeys.v07704,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 35), (blockIndex 51), ByShape.mark35, ByShape.mark51, ByShape.template386, [
       (EN.Certificate.SharedKeys.v19445,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove92),
       (EN.Certificate.SharedKeys.v27828,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove697)]⟩,
     ⟨(blockIndex 35), (blockIndex 52), ByShape.mark35, ByShape.mark52, ByShape.template386, [
       (EN.Certificate.SharedKeys.v19450,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove92),
       (EN.Certificate.SharedKeys.v27827,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove697)]⟩,
     ⟨(blockIndex 35), (blockIndex 53), ByShape.mark35, ByShape.mark53, ByShape.template387, [
       (EN.Certificate.SharedKeys.v19954,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove94),
       (EN.Certificate.SharedKeys.v27967,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove698)]⟩,
     ⟨(blockIndex 35), (blockIndex 54), ByShape.mark35, ByShape.mark54, ByShape.template387, [
       (EN.Certificate.SharedKeys.v19960,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove94),
       (EN.Certificate.SharedKeys.v27987,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove698)]⟩,
     ⟨(blockIndex 35), (blockIndex 55), ByShape.mark35, ByShape.mark55, ByShape.template387, [
       (EN.Certificate.SharedKeys.v19966,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove93),
       (EN.Certificate.SharedKeys.v27988,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove698)]⟩,
     ⟨(blockIndex 35), (blockIndex 56), ByShape.mark35, ByShape.mark56, ByShape.template387, [
       (EN.Certificate.SharedKeys.v19960,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove96),
       (EN.Certificate.SharedKeys.v27977,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove698)]⟩,
     ⟨(blockIndex 35), (blockIndex 57), ByShape.mark35, ByShape.mark57, ByShape.template387, [
       (EN.Certificate.SharedKeys.v19967,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove94),
       (EN.Certificate.SharedKeys.v27989,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove698)]⟩,
     ⟨(blockIndex 35), (blockIndex 58), ByShape.mark35, ByShape.mark58, ByShape.template387, [
       (EN.Certificate.SharedKeys.v19969,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove94),
       (EN.Certificate.SharedKeys.v27991,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove698)]⟩,
     ⟨(blockIndex 35), (blockIndex 59), ByShape.mark35, ByShape.mark59, ByShape.template387, [
       (EN.Certificate.SharedKeys.v19970,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove94),
       (EN.Certificate.SharedKeys.v27993,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove698)]⟩,
     ⟨(blockIndex 35), (blockIndex 60), ByShape.mark35, ByShape.mark60, ByShape.template387, [
       (EN.Certificate.SharedKeys.v19970,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove96),
       (EN.Certificate.SharedKeys.v27992,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove698)]⟩,
     ⟨(blockIndex 35), (blockIndex 61), ByShape.mark35, ByShape.mark61, ByShape.template388, [
       (EN.Certificate.SharedKeys.v20171,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove100),
       (EN.Certificate.SharedKeys.v29138,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove703)]⟩,
     ⟨(blockIndex 35), (blockIndex 62), ByShape.mark35, ByShape.mark62, ByShape.template388, [
       (EN.Certificate.SharedKeys.v20195,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove100),
       (EN.Certificate.SharedKeys.v29149,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove703)]⟩,
     ⟨(blockIndex 35), (blockIndex 63), ByShape.mark35, ByShape.mark63, ByShape.template388, [
       (EN.Certificate.SharedKeys.v20199,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove99),
       (EN.Certificate.SharedKeys.v29150,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove703)]⟩,
     ⟨(blockIndex 35), (blockIndex 64), ByShape.mark35, ByShape.mark64, ByShape.template388, [
       (EN.Certificate.SharedKeys.v20178,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove100),
       (EN.Certificate.SharedKeys.v29151,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove703)]⟩,
     ⟨(blockIndex 35), (blockIndex 65), ByShape.mark35, ByShape.mark65, ByShape.template388, [
       (EN.Certificate.SharedKeys.v20191,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove99),
       (EN.Certificate.SharedKeys.v29154,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove703)]⟩,
     ⟨(blockIndex 35), (blockIndex 66), ByShape.mark35, ByShape.mark66, ByShape.template388, [
       (EN.Certificate.SharedKeys.v20184,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove100),
       (EN.Certificate.SharedKeys.v29152,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove703)]⟩,
     ⟨(blockIndex 35), (blockIndex 67), ByShape.mark35, ByShape.mark67, ByShape.template388, [
       (EN.Certificate.SharedKeys.v20200,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove100),
       (EN.Certificate.SharedKeys.v29156,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove703)]⟩,
     ⟨(blockIndex 35), (blockIndex 68), ByShape.mark35, ByShape.mark68, ByShape.template388, [
       (EN.Certificate.SharedKeys.v20201,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove100),
       (EN.Certificate.SharedKeys.v29155,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove703)]⟩,
     ⟨(blockIndex 35), (blockIndex 69), ByShape.mark35, ByShape.mark69, ByShape.template389, [
       (EN.Certificate.SharedKeys.v20505,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove102),
       (EN.Certificate.SharedKeys.v29415,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove704)]⟩,
     ⟨(blockIndex 35), (blockIndex 70), ByShape.mark35, ByShape.mark70, ByShape.template389, [
       (EN.Certificate.SharedKeys.v20520,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove102),
       (EN.Certificate.SharedKeys.v29437,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove704)]⟩,
     ⟨(blockIndex 35), (blockIndex 71), ByShape.mark35, ByShape.mark71, ByShape.template389, [
       (EN.Certificate.SharedKeys.v20527,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove101),
       (EN.Certificate.SharedKeys.v29438,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove704)]⟩,
     ⟨(blockIndex 35), (blockIndex 72), ByShape.mark35, ByShape.mark72, ByShape.template389, [
       (EN.Certificate.SharedKeys.v20513,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove102),
       (EN.Certificate.SharedKeys.v29426,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove704)]⟩,
     ⟨(blockIndex 35), (blockIndex 73), ByShape.mark35, ByShape.mark73, ByShape.template389, [
       (EN.Certificate.SharedKeys.v20528,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove102),
       (EN.Certificate.SharedKeys.v29439,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove704)]⟩,
     ⟨(blockIndex 35), (blockIndex 74), ByShape.mark35, ByShape.mark74, ByShape.template389, [
       (EN.Certificate.SharedKeys.v20531,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove102),
       (EN.Certificate.SharedKeys.v29442,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove704)]⟩,
     ⟨(blockIndex 35), (blockIndex 75), ByShape.mark35, ByShape.mark75, ByShape.template389, [
       (EN.Certificate.SharedKeys.v20529,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove102),
       (EN.Certificate.SharedKeys.v29440,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove704)]⟩,
     ⟨(blockIndex 35), (blockIndex 76), ByShape.mark35, ByShape.mark76, ByShape.template389, [
       (EN.Certificate.SharedKeys.v20533,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove102),
       (EN.Certificate.SharedKeys.v29444,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove704)]⟩,
     ⟨(blockIndex 35), (blockIndex 77), ByShape.mark35, ByShape.mark77, ByShape.template389, [
       (EN.Certificate.SharedKeys.v20532,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove102),
       (EN.Certificate.SharedKeys.v29443,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove704)]⟩,
     ⟨(blockIndex 35), (blockIndex 78), ByShape.mark35, ByShape.mark78, ByShape.template404, [
       (EN.Certificate.SharedKeys.v07640,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 35), (blockIndex 79), ByShape.mark35, ByShape.mark79, ByShape.template405, [
       (EN.Certificate.SharedKeys.v19456,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove131),
       (EN.Certificate.SharedKeys.v27820,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove723)]⟩,
     ⟨(blockIndex 35), (blockIndex 80), ByShape.mark35, ByShape.mark80, ByShape.template404, [
       (EN.Certificate.SharedKeys.v07657,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove5)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives5408
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives5440


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 35), (blockIndex 81), ByShape.mark35, ByShape.mark81, ByShape.template405, [
      (EN.Certificate.SharedKeys.v19441,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove131),
      (EN.Certificate.SharedKeys.v27850,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove723)]⟩,
     ⟨(blockIndex 35), (blockIndex 82), ByShape.mark35, ByShape.mark82, ByShape.template404, [
       (EN.Certificate.SharedKeys.v07687,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 35), (blockIndex 83), ByShape.mark35, ByShape.mark83, ByShape.template405, [
       (EN.Certificate.SharedKeys.v19465,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove130),
       (EN.Certificate.SharedKeys.v27863,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove723)]⟩,
     ⟨(blockIndex 35), (blockIndex 84), ByShape.mark35, ByShape.mark84, ByShape.template404, [
       (EN.Certificate.SharedKeys.v07669,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove7)]⟩,
     ⟨(blockIndex 35), (blockIndex 85), ByShape.mark35, ByShape.mark85, ByShape.template405, [
       (EN.Certificate.SharedKeys.v19463,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove131),
       (EN.Certificate.SharedKeys.v27844,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove723)]⟩,
     ⟨(blockIndex 35), (blockIndex 86), ByShape.mark35, ByShape.mark86, ByShape.template404, [
       (EN.Certificate.SharedKeys.v07698,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 35), (blockIndex 87), ByShape.mark35, ByShape.mark87, ByShape.template405, [
       (EN.Certificate.SharedKeys.v19461,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove130),
       (EN.Certificate.SharedKeys.v27837,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove723)]⟩,
     ⟨(blockIndex 35), (blockIndex 88), ByShape.mark35, ByShape.mark88, ByShape.template404, [
       (EN.Certificate.SharedKeys.v07703,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 35), (blockIndex 89), ByShape.mark35, ByShape.mark89, ByShape.template405, [
       (EN.Certificate.SharedKeys.v19447,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove131),
       (EN.Certificate.SharedKeys.v27859,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove723)]⟩,
     ⟨(blockIndex 35), (blockIndex 90), ByShape.mark35, ByShape.mark90, ByShape.template405, [
       (EN.Certificate.SharedKeys.v19452,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove131),
       (EN.Certificate.SharedKeys.v27855,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove723)]⟩,
     ⟨(blockIndex 35), (blockIndex 91), ByShape.mark35, ByShape.mark91, ByShape.template406, [
       (EN.Certificate.SharedKeys.v20169,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove133),
       (EN.Certificate.SharedKeys.v29143,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove724)]⟩,
     ⟨(blockIndex 35), (blockIndex 92), ByShape.mark35, ByShape.mark92, ByShape.template406, [
       (EN.Certificate.SharedKeys.v20176,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove133),
       (EN.Certificate.SharedKeys.v29177,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove724)]⟩,
     ⟨(blockIndex 35), (blockIndex 93), ByShape.mark35, ByShape.mark93, ByShape.template406, [
       (EN.Certificate.SharedKeys.v20188,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove132),
       (EN.Certificate.SharedKeys.v29189,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove724)]⟩,
     ⟨(blockIndex 35), (blockIndex 94), ByShape.mark35, ByShape.mark94, ByShape.template406, [
       (EN.Certificate.SharedKeys.v20182,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove133),
       (EN.Certificate.SharedKeys.v29183,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove724)]⟩,
     ⟨(blockIndex 35), (blockIndex 95), ByShape.mark35, ByShape.mark95, ByShape.template406, [
       (EN.Certificate.SharedKeys.v20189,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove133),
       (EN.Certificate.SharedKeys.v29162,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove724)]⟩,
     ⟨(blockIndex 35), (blockIndex 96), ByShape.mark35, ByShape.mark96, ByShape.template406, [
       (EN.Certificate.SharedKeys.v20191,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove133),
       (EN.Certificate.SharedKeys.v29170,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove724)]⟩,
     ⟨(blockIndex 35), (blockIndex 97), ByShape.mark35, ByShape.mark97, ByShape.template406, [
       (EN.Certificate.SharedKeys.v20192,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove133),
       (EN.Certificate.SharedKeys.v29191,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove724)]⟩,
     ⟨(blockIndex 35), (blockIndex 98), ByShape.mark35, ByShape.mark98, ByShape.template406, [
       (EN.Certificate.SharedKeys.v20193,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove133),
       (EN.Certificate.SharedKeys.v29190,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove724)]⟩,
     ⟨(blockIndex 35), (blockIndex 99), ByShape.mark35, ByShape.mark99, ByShape.template407, [
       (EN.Certificate.SharedKeys.v19956,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove138),
       (EN.Certificate.SharedKeys.v27971,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove728)]⟩,
     ⟨(blockIndex 35), (blockIndex 100), ByShape.mark35, ByShape.mark100, ByShape.template407, [
       (EN.Certificate.SharedKeys.v19972,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove138),
       (EN.Certificate.SharedKeys.v28011,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove728)]⟩,
     ⟨(blockIndex 35), (blockIndex 101), ByShape.mark35, ByShape.mark101, ByShape.template407, [
       (EN.Certificate.SharedKeys.v19975,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove137),
       (EN.Certificate.SharedKeys.v28017,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove728)]⟩,
     ⟨(blockIndex 35), (blockIndex 102), ByShape.mark35, ByShape.mark102, ByShape.template407, [
       (EN.Certificate.SharedKeys.v19962,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove138),
       (EN.Certificate.SharedKeys.v27998,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove728)]⟩,
     ⟨(blockIndex 35), (blockIndex 103), ByShape.mark35, ByShape.mark103, ByShape.template407, [
       (EN.Certificate.SharedKeys.v19969,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove137),
       (EN.Certificate.SharedKeys.v28005,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove728)]⟩,
     ⟨(blockIndex 35), (blockIndex 104), ByShape.mark35, ByShape.mark104, ByShape.template407, [
       (EN.Certificate.SharedKeys.v19962,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove140),
       (EN.Certificate.SharedKeys.v27981,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove728)]⟩,
     ⟨(blockIndex 35), (blockIndex 105), ByShape.mark35, ByShape.mark105, ByShape.template407, [
       (EN.Certificate.SharedKeys.v19976,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove138),
       (EN.Certificate.SharedKeys.v28019,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove728)]⟩,
     ⟨(blockIndex 35), (blockIndex 106), ByShape.mark35, ByShape.mark106, ByShape.template407, [
       (EN.Certificate.SharedKeys.v19976,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove140),
       (EN.Certificate.SharedKeys.v28018,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove728)]⟩,
     ⟨(blockIndex 35), (blockIndex 107), ByShape.mark35, ByShape.mark107, ByShape.template408, [
       (EN.Certificate.SharedKeys.v20508,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove142),
       (EN.Certificate.SharedKeys.v29420,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove729)]⟩,
     ⟨(blockIndex 35), (blockIndex 108), ByShape.mark35, ByShape.mark108, ByShape.template408, [
       (EN.Certificate.SharedKeys.v20536,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove142),
       (EN.Certificate.SharedKeys.v29465,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove729)]⟩,
     ⟨(blockIndex 35), (blockIndex 109), ByShape.mark35, ByShape.mark109, ByShape.template408, [
       (EN.Certificate.SharedKeys.v20544,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove141),
       (EN.Certificate.SharedKeys.v29477,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove729)]⟩,
     ⟨(blockIndex 35), (blockIndex 110), ByShape.mark35, ByShape.mark110, ByShape.template408, [
       (EN.Certificate.SharedKeys.v20540,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove142),
       (EN.Certificate.SharedKeys.v29471,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove729)]⟩,
     ⟨(blockIndex 35), (blockIndex 111), ByShape.mark35, ByShape.mark111, ByShape.template408, [
       (EN.Certificate.SharedKeys.v20523,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove142),
       (EN.Certificate.SharedKeys.v29450,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove729)]⟩,
     ⟨(blockIndex 35), (blockIndex 112), ByShape.mark35, ByShape.mark112, ByShape.template408, [
       (EN.Certificate.SharedKeys.v20531,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove141),
       (EN.Certificate.SharedKeys.v29458,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove729)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives5440
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives5472


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 35), (blockIndex 113), ByShape.mark35, ByShape.mark113, ByShape.template408, [
      (EN.Certificate.SharedKeys.v20516,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove142),
      (EN.Certificate.SharedKeys.v29431,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove729)]⟩,
     ⟨(blockIndex 35), (blockIndex 114), ByShape.mark35, ByShape.mark114, ByShape.template408, [
       (EN.Certificate.SharedKeys.v20546,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove142),
       (EN.Certificate.SharedKeys.v29479,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove729)]⟩,
     ⟨(blockIndex 35), (blockIndex 115), ByShape.mark35, ByShape.mark115, ByShape.template408, [
       (EN.Certificate.SharedKeys.v20545,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove142),
       (EN.Certificate.SharedKeys.v29478,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove729)]⟩,
     ⟨(blockIndex 35), (blockIndex 116), ByShape.mark35, ByShape.mark116, ByShape.template390, [
       (EN.Certificate.SharedKeys.v23668,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove171),
       (EN.Certificate.SharedKeys.v33338,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove766)]⟩,
     ⟨(blockIndex 35), (blockIndex 117), ByShape.mark35, ByShape.mark117, ByShape.template390, [
       (EN.Certificate.SharedKeys.v23672,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove171),
       (EN.Certificate.SharedKeys.v33344,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove766)]⟩,
     ⟨(blockIndex 35), (blockIndex 118), ByShape.mark35, ByShape.mark118, ByShape.template390, [
       (EN.Certificate.SharedKeys.v23679,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v33354,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove766)]⟩,
     ⟨(blockIndex 35), (blockIndex 119), ByShape.mark35, ByShape.mark119, ByShape.template390, [
       (EN.Certificate.SharedKeys.v23674,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove173),
       (EN.Certificate.SharedKeys.v33347,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove767)]⟩,
     ⟨(blockIndex 35), (blockIndex 120), ByShape.mark35, ByShape.mark120, ByShape.template390, [
       (EN.Certificate.SharedKeys.v23681,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove171),
       (EN.Certificate.SharedKeys.v33356,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove766)]⟩,
     ⟨(blockIndex 35), (blockIndex 121), ByShape.mark35, ByShape.mark121, ByShape.template390, [
       (EN.Certificate.SharedKeys.v23682,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove171),
       (EN.Certificate.SharedKeys.v33360,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove766)]⟩,
     ⟨(blockIndex 35), (blockIndex 122), ByShape.mark35, ByShape.mark122, ByShape.template390, [
       (EN.Certificate.SharedKeys.v23683,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove171),
       (EN.Certificate.SharedKeys.v33357,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove766)]⟩,
     ⟨(blockIndex 35), (blockIndex 123), ByShape.mark35, ByShape.mark123, ByShape.template390, [
       (EN.Certificate.SharedKeys.v23684,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove171),
       (EN.Certificate.SharedKeys.v33358,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove766)]⟩,
     ⟨(blockIndex 35), (blockIndex 124), ByShape.mark35, ByShape.mark124, ByShape.template391, [
       (EN.Certificate.SharedKeys.v23805,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove175),
       (EN.Certificate.SharedKeys.v33443,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove768)]⟩,
     ⟨(blockIndex 35), (blockIndex 125), ByShape.mark35, ByShape.mark125, ByShape.template391, [
       (EN.Certificate.SharedKeys.v23812,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove175),
       (EN.Certificate.SharedKeys.v33464,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove768)]⟩,
     ⟨(blockIndex 35), (blockIndex 126), ByShape.mark35, ByShape.mark126, ByShape.template391, [
       (EN.Certificate.SharedKeys.v23819,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove174),
       (EN.Certificate.SharedKeys.v33474,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove768)]⟩,
     ⟨(blockIndex 35), (blockIndex 127), ByShape.mark35, ByShape.mark127, ByShape.template391, [
       (EN.Certificate.SharedKeys.v23812,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove177),
       (EN.Certificate.SharedKeys.v33454,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove768)]⟩,
     ⟨(blockIndex 35), (blockIndex 128), ByShape.mark35, ByShape.mark128, ByShape.template391, [
       (EN.Certificate.SharedKeys.v23820,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove175),
       (EN.Certificate.SharedKeys.v33475,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove768)]⟩,
     ⟨(blockIndex 35), (blockIndex 129), ByShape.mark35, ByShape.mark129, ByShape.template391, [
       (EN.Certificate.SharedKeys.v23822,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove175),
       (EN.Certificate.SharedKeys.v33477,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove768)]⟩,
     ⟨(blockIndex 35), (blockIndex 130), ByShape.mark35, ByShape.mark130, ByShape.template391, [
       (EN.Certificate.SharedKeys.v23823,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove175),
       (EN.Certificate.SharedKeys.v33481,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove768)]⟩,
     ⟨(blockIndex 35), (blockIndex 131), ByShape.mark35, ByShape.mark131, ByShape.template391, [
       (EN.Certificate.SharedKeys.v23823,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove177),
       (EN.Certificate.SharedKeys.v33478,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove768)]⟩,
     ⟨(blockIndex 35), (blockIndex 132), ByShape.mark35, ByShape.mark132, ByShape.template391, [
       (EN.Certificate.SharedKeys.v23824,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove175),
       (EN.Certificate.SharedKeys.v33479,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove768)]⟩,
     ⟨(blockIndex 35), (blockIndex 133), ByShape.mark35, ByShape.mark133, ByShape.template409, [
       (EN.Certificate.SharedKeys.v23807,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove182),
       (EN.Certificate.SharedKeys.v33446,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove771)]⟩,
     ⟨(blockIndex 35), (blockIndex 134), ByShape.mark35, ByShape.mark134, ByShape.template409, [
       (EN.Certificate.SharedKeys.v23826,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove182),
       (EN.Certificate.SharedKeys.v33491,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove771)]⟩,
     ⟨(blockIndex 35), (blockIndex 135), ByShape.mark35, ByShape.mark135, ByShape.template409, [
       (EN.Certificate.SharedKeys.v23830,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove181),
       (EN.Certificate.SharedKeys.v33498,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove771)]⟩,
     ⟨(blockIndex 35), (blockIndex 136), ByShape.mark35, ByShape.mark136, ByShape.template409, [
       (EN.Certificate.SharedKeys.v23814,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove182),
       (EN.Certificate.SharedKeys.v33467,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove771)]⟩,
     ⟨(blockIndex 35), (blockIndex 137), ByShape.mark35, ByShape.mark137, ByShape.template409, [
       (EN.Certificate.SharedKeys.v23822,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove181),
       (EN.Certificate.SharedKeys.v33484,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove771)]⟩,
     ⟨(blockIndex 35), (blockIndex 138), ByShape.mark35, ByShape.mark138, ByShape.template409, [
       (EN.Certificate.SharedKeys.v23814,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove184),
       (EN.Certificate.SharedKeys.v33457,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove771)]⟩,
     ⟨(blockIndex 35), (blockIndex 139), ByShape.mark35, ByShape.mark139, ByShape.template409, [
       (EN.Certificate.SharedKeys.v23831,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove182),
       (EN.Certificate.SharedKeys.v33502,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove771)]⟩,
     ⟨(blockIndex 35), (blockIndex 140), ByShape.mark35, ByShape.mark140, ByShape.template409, [
       (EN.Certificate.SharedKeys.v23832,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove182),
       (EN.Certificate.SharedKeys.v33500,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove771)]⟩,
     ⟨(blockIndex 35), (blockIndex 141), ByShape.mark35, ByShape.mark141, ByShape.template409, [
       (EN.Certificate.SharedKeys.v23831,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove184),
       (EN.Certificate.SharedKeys.v33499,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove771)]⟩,
     ⟨(blockIndex 35), (blockIndex 142), ByShape.mark35, ByShape.mark142, ByShape.template392, [
       (EN.Certificate.SharedKeys.v23986,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove186),
       (EN.Certificate.SharedKeys.v33978,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove772)]⟩,
     ⟨(blockIndex 35), (blockIndex 143), ByShape.mark35, ByShape.mark143, ByShape.template392, [
       (EN.Certificate.SharedKeys.v23999,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove186),
       (EN.Certificate.SharedKeys.v33996,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove772)]⟩,
     ⟨(blockIndex 35), (blockIndex 144), ByShape.mark35, ByShape.mark144, ByShape.template392, [
       (EN.Certificate.SharedKeys.v24006,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove185),
       (EN.Certificate.SharedKeys.v34006,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove772)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives5472
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives5504


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 35), (blockIndex 145), ByShape.mark35, ByShape.mark145, ByShape.template392, [
      (EN.Certificate.SharedKeys.v23991,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove186),
      (EN.Certificate.SharedKeys.v33985,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove772)]⟩,
     ⟨(blockIndex 35), (blockIndex 146), ByShape.mark35, ByShape.mark146, ByShape.template392, [
       (EN.Certificate.SharedKeys.v24001,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove188),
       (EN.Certificate.SharedKeys.v33999,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove773)]⟩,
     ⟨(blockIndex 35), (blockIndex 147), ByShape.mark35, ByShape.mark147, ByShape.template392, [
       (EN.Certificate.SharedKeys.v24008,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove186),
       (EN.Certificate.SharedKeys.v34008,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove772)]⟩,
     ⟨(blockIndex 35), (blockIndex 148), ByShape.mark35, ByShape.mark148, ByShape.template392, [
       (EN.Certificate.SharedKeys.v23994,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove188),
       (EN.Certificate.SharedKeys.v33989,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove773)]⟩,
     ⟨(blockIndex 35), (blockIndex 149), ByShape.mark35, ByShape.mark149, ByShape.template392, [
       (EN.Certificate.SharedKeys.v24011,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove186),
       (EN.Certificate.SharedKeys.v34012,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove772)]⟩,
     ⟨(blockIndex 35), (blockIndex 150), ByShape.mark35, ByShape.mark150, ByShape.template392, [
       (EN.Certificate.SharedKeys.v24009,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove186),
       (EN.Certificate.SharedKeys.v34009,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove772)]⟩,
     ⟨(blockIndex 35), (blockIndex 151), ByShape.mark35, ByShape.mark151, ByShape.template392, [
       (EN.Certificate.SharedKeys.v24010,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove186),
       (EN.Certificate.SharedKeys.v34010,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove772)]⟩,
     ⟨(blockIndex 35), (blockIndex 152), ByShape.mark35, ByShape.mark152, ByShape.template393, [
       (EN.Certificate.SharedKeys.v07638,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 35), (blockIndex 153), ByShape.mark35, ByShape.mark153, ByShape.template394, [
       (EN.Certificate.SharedKeys.v24651,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove247),
       (EN.Certificate.SharedKeys.v34907,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove842)]⟩,
     ⟨(blockIndex 35), (blockIndex 154), ByShape.mark35, ByShape.mark154, ByShape.template393, [
       (EN.Certificate.SharedKeys.v07655,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 35), (blockIndex 155), ByShape.mark35, ByShape.mark155, ByShape.template394, [
       (EN.Certificate.SharedKeys.v24663,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove247),
       (EN.Certificate.SharedKeys.v34911,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove842)]⟩,
     ⟨(blockIndex 35), (blockIndex 156), ByShape.mark35, ByShape.mark156, ByShape.template393, [
       (EN.Certificate.SharedKeys.v07686,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 35), (blockIndex 157), ByShape.mark35, ByShape.mark157, ByShape.template394, [
       (EN.Certificate.SharedKeys.v24656,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove247),
       (EN.Certificate.SharedKeys.v34917,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove841)]⟩,
     ⟨(blockIndex 35), (blockIndex 158), ByShape.mark35, ByShape.mark158, ByShape.template393, [
       (EN.Certificate.SharedKeys.v07666,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove7)]⟩,
     ⟨(blockIndex 35), (blockIndex 159), ByShape.mark35, ByShape.mark159, ByShape.template394, [
       (EN.Certificate.SharedKeys.v24665,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove248),
       (EN.Certificate.SharedKeys.v34913,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove844)]⟩,
     ⟨(blockIndex 35), (blockIndex 160), ByShape.mark35, ByShape.mark160, ByShape.template393, [
       (EN.Certificate.SharedKeys.v07697,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 35), (blockIndex 161), ByShape.mark35, ByShape.mark161, ByShape.template394, [
       (EN.Certificate.SharedKeys.v24659,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove248),
       (EN.Certificate.SharedKeys.v34919,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove842)]⟩,
     ⟨(blockIndex 35), (blockIndex 162), ByShape.mark35, ByShape.mark162, ByShape.template393, [
       (EN.Certificate.SharedKeys.v07701,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 35), (blockIndex 163), ByShape.mark35, ByShape.mark163, ByShape.template394, [
       (EN.Certificate.SharedKeys.v24671,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove247),
       (EN.Certificate.SharedKeys.v34922,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove842)]⟩,
     ⟨(blockIndex 35), (blockIndex 164), ByShape.mark35, ByShape.mark164, ByShape.template394, [
       (EN.Certificate.SharedKeys.v24670,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove247),
       (EN.Certificate.SharedKeys.v34921,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove842)]⟩,
     ⟨(blockIndex 35), (blockIndex 165), ByShape.mark35, ByShape.mark165, ByShape.template395, [
       (EN.Certificate.SharedKeys.v24935,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove249),
       (EN.Certificate.SharedKeys.v34964,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove846)]⟩,
     ⟨(blockIndex 35), (blockIndex 166), ByShape.mark35, ByShape.mark166, ByShape.template395, [
       (EN.Certificate.SharedKeys.v24952,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove249),
       (EN.Certificate.SharedKeys.v34977,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove846)]⟩,
     ⟨(blockIndex 35), (blockIndex 167), ByShape.mark35, ByShape.mark167, ByShape.template395, [
       (EN.Certificate.SharedKeys.v24944,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove249),
       (EN.Certificate.SharedKeys.v34983,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove845)]⟩,
     ⟨(blockIndex 35), (blockIndex 168), ByShape.mark35, ByShape.mark168, ByShape.template395, [
       (EN.Certificate.SharedKeys.v24959,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove249),
       (EN.Certificate.SharedKeys.v34971,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove846)]⟩,
     ⟨(blockIndex 35), (blockIndex 169), ByShape.mark35, ByShape.mark169, ByShape.template395, [
       (EN.Certificate.SharedKeys.v24967,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove249),
       (EN.Certificate.SharedKeys.v34984,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove846)]⟩,
     ⟨(blockIndex 35), (blockIndex 170), ByShape.mark35, ByShape.mark170, ByShape.template395, [
       (EN.Certificate.SharedKeys.v24966,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove249),
       (EN.Certificate.SharedKeys.v34986,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove846)]⟩,
     ⟨(blockIndex 35), (blockIndex 171), ByShape.mark35, ByShape.mark171, ByShape.template395, [
       (EN.Certificate.SharedKeys.v24970,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove249),
       (EN.Certificate.SharedKeys.v34989,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove846)]⟩,
     ⟨(blockIndex 35), (blockIndex 172), ByShape.mark35, ByShape.mark172, ByShape.template395, [
       (EN.Certificate.SharedKeys.v24969,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove249),
       (EN.Certificate.SharedKeys.v34988,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove846)]⟩,
     ⟨(blockIndex 35), (blockIndex 173), ByShape.mark35, ByShape.mark173, ByShape.template410, [
       (EN.Certificate.SharedKeys.v24938,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove253),
       (EN.Certificate.SharedKeys.v34966,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove850)]⟩,
     ⟨(blockIndex 35), (blockIndex 174), ByShape.mark35, ByShape.mark174, ByShape.template410, [
       (EN.Certificate.SharedKeys.v24977,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove253),
       (EN.Certificate.SharedKeys.v34991,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove850)]⟩,
     ⟨(blockIndex 35), (blockIndex 175), ByShape.mark35, ByShape.mark175, ByShape.template410, [
       (EN.Certificate.SharedKeys.v24973,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove253),
       (EN.Certificate.SharedKeys.v34995,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove849)]⟩,
     ⟨(blockIndex 35), (blockIndex 176), ByShape.mark35, ByShape.mark176, ByShape.template410, [
       (EN.Certificate.SharedKeys.v24955,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove253),
       (EN.Certificate.SharedKeys.v34979,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove850)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives5504
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives5536


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 35), (blockIndex 177), ByShape.mark35, ByShape.mark177, ByShape.template410, [
      (EN.Certificate.SharedKeys.v24947,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove253),
      (EN.Certificate.SharedKeys.v34986,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove849)]⟩,
     ⟨(blockIndex 35), (blockIndex 178), ByShape.mark35, ByShape.mark178, ByShape.template410, [
       (EN.Certificate.SharedKeys.v24962,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove253),
       (EN.Certificate.SharedKeys.v34973,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove850)]⟩,
     ⟨(blockIndex 35), (blockIndex 179), ByShape.mark35, ByShape.mark179, ByShape.template410, [
       (EN.Certificate.SharedKeys.v24982,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove253),
       (EN.Certificate.SharedKeys.v34998,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove850)]⟩,
     ⟨(blockIndex 35), (blockIndex 180), ByShape.mark35, ByShape.mark180, ByShape.template410, [
       (EN.Certificate.SharedKeys.v24981,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove253),
       (EN.Certificate.SharedKeys.v34997,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove850)]⟩,
     ⟨(blockIndex 35), (blockIndex 181), ByShape.mark35, ByShape.mark181, ByShape.template396, [
       (EN.Certificate.SharedKeys.v25454,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove254),
       (EN.Certificate.SharedKeys.v35222,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove852)]⟩,
     ⟨(blockIndex 35), (blockIndex 182), ByShape.mark35, ByShape.mark182, ByShape.template396, [
       (EN.Certificate.SharedKeys.v25468,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove254),
       (EN.Certificate.SharedKeys.v35234,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove852)]⟩,
     ⟨(blockIndex 35), (blockIndex 183), ByShape.mark35, ByShape.mark183, ByShape.template396, [
       (EN.Certificate.SharedKeys.v25460,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove254),
       (EN.Certificate.SharedKeys.v35240,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove851)]⟩,
     ⟨(blockIndex 35), (blockIndex 184), ByShape.mark35, ByShape.mark184, ByShape.template396, [
       (EN.Certificate.SharedKeys.v25460,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove255),
       (EN.Certificate.SharedKeys.v35227,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove852)]⟩,
     ⟨(blockIndex 35), (blockIndex 185), ByShape.mark35, ByShape.mark185, ByShape.template396, [
       (EN.Certificate.SharedKeys.v25470,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove256),
       (EN.Certificate.SharedKeys.v35236,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove854)]⟩,
     ⟨(blockIndex 35), (blockIndex 186), ByShape.mark35, ByShape.mark186, ByShape.template396, [
       (EN.Certificate.SharedKeys.v25464,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove256),
       (EN.Certificate.SharedKeys.v35242,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove852)]⟩,
     ⟨(blockIndex 35), (blockIndex 187), ByShape.mark35, ByShape.mark187, ByShape.template396, [
       (EN.Certificate.SharedKeys.v25464,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove257),
       (EN.Certificate.SharedKeys.v35230,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove854)]⟩,
     ⟨(blockIndex 35), (blockIndex 188), ByShape.mark35, ByShape.mark188, ByShape.template396, [
       (EN.Certificate.SharedKeys.v25475,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove254),
       (EN.Certificate.SharedKeys.v35245,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove852)]⟩,
     ⟨(blockIndex 35), (blockIndex 189), ByShape.mark35, ByShape.mark189, ByShape.template396, [
       (EN.Certificate.SharedKeys.v25476,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove254),
       (EN.Certificate.SharedKeys.v35244,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove852)]⟩,
     ⟨(blockIndex 35), (blockIndex 190), ByShape.mark35, ByShape.mark190, ByShape.template397, [
       (EN.Certificate.SharedKeys.v27815,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove286),
       (EN.Certificate.SharedKeys.v35686,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove884)]⟩,
     ⟨(blockIndex 35), (blockIndex 191), ByShape.mark35, ByShape.mark191, ByShape.template397, [
       (EN.Certificate.SharedKeys.v27833,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove286),
       (EN.Certificate.SharedKeys.v35693,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove884)]⟩,
     ⟨(blockIndex 35), (blockIndex 192), ByShape.mark35, ByShape.mark192, ByShape.template397, [
       (EN.Certificate.SharedKeys.v27824,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove286),
       (EN.Certificate.SharedKeys.v35700,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove883)]⟩,
     ⟨(blockIndex 35), (blockIndex 193), ByShape.mark35, ByShape.mark193, ByShape.template397, [
       (EN.Certificate.SharedKeys.v27834,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove286),
       (EN.Certificate.SharedKeys.v35701,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove884)]⟩,
     ⟨(blockIndex 35), (blockIndex 194), ByShape.mark35, ByShape.mark194, ByShape.template397, [
       (EN.Certificate.SharedKeys.v27837,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove286),
       (EN.Certificate.SharedKeys.v35703,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove884)]⟩,
     ⟨(blockIndex 35), (blockIndex 195), ByShape.mark35, ByShape.mark195, ByShape.template397, [
       (EN.Certificate.SharedKeys.v27836,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove286),
       (EN.Certificate.SharedKeys.v35707,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove884)]⟩,
     ⟨(blockIndex 35), (blockIndex 196), ByShape.mark35, ByShape.mark196, ByShape.template397, [
       (EN.Certificate.SharedKeys.v27835,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove286),
       (EN.Certificate.SharedKeys.v35704,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove884)]⟩,
     ⟨(blockIndex 35), (blockIndex 197), ByShape.mark35, ByShape.mark197, ByShape.template397, [
       (EN.Certificate.SharedKeys.v27839,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove286),
       (EN.Certificate.SharedKeys.v35706,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove884)]⟩,
     ⟨(blockIndex 35), (blockIndex 198), ByShape.mark35, ByShape.mark198, ByShape.template398, [
       (EN.Certificate.SharedKeys.v27969,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove287),
       (EN.Certificate.SharedKeys.v35729,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove886)]⟩,
     ⟨(blockIndex 35), (blockIndex 199), ByShape.mark35, ByShape.mark199, ByShape.template398, [
       (EN.Certificate.SharedKeys.v27996,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove287),
       (EN.Certificate.SharedKeys.v35736,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove886)]⟩,
     ⟨(blockIndex 35), (blockIndex 200), ByShape.mark35, ByShape.mark200, ByShape.template398, [
       (EN.Certificate.SharedKeys.v27988,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove287),
       (EN.Certificate.SharedKeys.v35741,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove885)]⟩,
     ⟨(blockIndex 35), (blockIndex 201), ByShape.mark35, ByShape.mark201, ByShape.template398, [
       (EN.Certificate.SharedKeys.v27979,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove287),
       (EN.Certificate.SharedKeys.v35729,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove888)]⟩,
     ⟨(blockIndex 35), (blockIndex 202), ByShape.mark35, ByShape.mark202, ByShape.template398, [
       (EN.Certificate.SharedKeys.v28004,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove287),
       (EN.Certificate.SharedKeys.v35742,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove886)]⟩,
     ⟨(blockIndex 35), (blockIndex 203), ByShape.mark35, ByShape.mark203, ByShape.template398, [
       (EN.Certificate.SharedKeys.v28005,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove287),
       (EN.Certificate.SharedKeys.v35744,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove886)]⟩,
     ⟨(blockIndex 35), (blockIndex 204), ByShape.mark35, ByShape.mark204, ByShape.template398, [
       (EN.Certificate.SharedKeys.v28008,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove287),
       (EN.Certificate.SharedKeys.v35745,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove886)]⟩,
     ⟨(blockIndex 35), (blockIndex 205), ByShape.mark35, ByShape.mark205, ByShape.template398, [
       (EN.Certificate.SharedKeys.v28007,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove287),
       (EN.Certificate.SharedKeys.v35742,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove888)]⟩,
     ⟨(blockIndex 35), (blockIndex 206), ByShape.mark35, ByShape.mark206, ByShape.template398, [
       (EN.Certificate.SharedKeys.v28009,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove287),
       (EN.Certificate.SharedKeys.v35744,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove888)]⟩,
     ⟨(blockIndex 35), (blockIndex 207), ByShape.mark35, ByShape.mark207, ByShape.template399, [
       (EN.Certificate.SharedKeys.v29140,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove291),
       (EN.Certificate.SharedKeys.v35911,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove892)]⟩,
     ⟨(blockIndex 35), (blockIndex 208), ByShape.mark35, ByShape.mark208, ByShape.template399, [
       (EN.Certificate.SharedKeys.v29159,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove291),
       (EN.Certificate.SharedKeys.v35919,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove892)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives5536
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives5568


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 35), (blockIndex 209), ByShape.mark35, ByShape.mark209, ByShape.template399, [
      (EN.Certificate.SharedKeys.v29150,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove291),
      (EN.Certificate.SharedKeys.v35927,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove891)]⟩,
     ⟨(blockIndex 35), (blockIndex 210), ByShape.mark35, ByShape.mark210, ByShape.template399, [
       (EN.Certificate.SharedKeys.v29168,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove291),
       (EN.Certificate.SharedKeys.v35929,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove892)]⟩,
     ⟨(blockIndex 35), (blockIndex 211), ByShape.mark35, ByShape.mark211, ByShape.template399, [
       (EN.Certificate.SharedKeys.v29170,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove291),
       (EN.Certificate.SharedKeys.v35931,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove892)]⟩,
     ⟨(blockIndex 35), (blockIndex 212), ByShape.mark35, ByShape.mark212, ByShape.template399, [
       (EN.Certificate.SharedKeys.v29169,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove291),
       (EN.Certificate.SharedKeys.v35928,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove892)]⟩,
     ⟨(blockIndex 35), (blockIndex 213), ByShape.mark35, ByShape.mark213, ByShape.template399, [
       (EN.Certificate.SharedKeys.v29173,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove291),
       (EN.Certificate.SharedKeys.v35935,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove892)]⟩,
     ⟨(blockIndex 35), (blockIndex 214), ByShape.mark35, ByShape.mark214, ByShape.template399, [
       (EN.Certificate.SharedKeys.v29172,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove291),
       (EN.Certificate.SharedKeys.v35932,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove892)]⟩,
     ⟨(blockIndex 35), (blockIndex 215), ByShape.mark35, ByShape.mark215, ByShape.template399, [
       (EN.Certificate.SharedKeys.v29174,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove291),
       (EN.Certificate.SharedKeys.v35934,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove892)]⟩,
     ⟨(blockIndex 35), (blockIndex 216), ByShape.mark35, ByShape.mark216, ByShape.template400, [
       (EN.Certificate.SharedKeys.v29417,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove292),
       (EN.Certificate.SharedKeys.v35963,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove894)]⟩,
     ⟨(blockIndex 35), (blockIndex 217), ByShape.mark35, ByShape.mark217, ByShape.template400, [
       (EN.Certificate.SharedKeys.v29447,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove292),
       (EN.Certificate.SharedKeys.v35971,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove894)]⟩,
     ⟨(blockIndex 35), (blockIndex 218), ByShape.mark35, ByShape.mark218, ByShape.template400, [
       (EN.Certificate.SharedKeys.v29438,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove292),
       (EN.Certificate.SharedKeys.v35977,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove893)]⟩,
     ⟨(blockIndex 35), (blockIndex 219), ByShape.mark35, ByShape.mark219, ByShape.template400, [
       (EN.Certificate.SharedKeys.v29428,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove292),
       (EN.Certificate.SharedKeys.v35963,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove896)]⟩,
     ⟨(blockIndex 35), (blockIndex 220), ByShape.mark35, ByShape.mark220, ByShape.template400, [
       (EN.Certificate.SharedKeys.v29456,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove292),
       (EN.Certificate.SharedKeys.v35979,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove894)]⟩,
     ⟨(blockIndex 35), (blockIndex 221), ByShape.mark35, ByShape.mark221, ByShape.template400, [
       (EN.Certificate.SharedKeys.v29458,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove292),
       (EN.Certificate.SharedKeys.v35981,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove894)]⟩,
     ⟨(blockIndex 35), (blockIndex 222), ByShape.mark35, ByShape.mark222, ByShape.template400, [
       (EN.Certificate.SharedKeys.v29457,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove292),
       (EN.Certificate.SharedKeys.v35978,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove894)]⟩,
     ⟨(blockIndex 35), (blockIndex 223), ByShape.mark35, ByShape.mark223, ByShape.template400, [
       (EN.Certificate.SharedKeys.v29461,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove292),
       (EN.Certificate.SharedKeys.v35982,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove894)]⟩,
     ⟨(blockIndex 35), (blockIndex 224), ByShape.mark35, ByShape.mark224, ByShape.template400, [
       (EN.Certificate.SharedKeys.v29460,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove292),
       (EN.Certificate.SharedKeys.v35979,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove896)]⟩,
     ⟨(blockIndex 35), (blockIndex 225), ByShape.mark35, ByShape.mark225, ByShape.template400, [
       (EN.Certificate.SharedKeys.v29462,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove292),
       (EN.Certificate.SharedKeys.v35981,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove896)]⟩,
     ⟨(blockIndex 35), (blockIndex 226), ByShape.mark35, ByShape.mark226, ByShape.template411, [
       (EN.Certificate.SharedKeys.v27821,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove379),
       (EN.Certificate.SharedKeys.v35688,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove970)]⟩,
     ⟨(blockIndex 35), (blockIndex 227), ByShape.mark35, ByShape.mark227, ByShape.template411, [
       (EN.Certificate.SharedKeys.v27851,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove379),
       (EN.Certificate.SharedKeys.v35709,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove970)]⟩,
     ⟨(blockIndex 35), (blockIndex 228), ByShape.mark35, ByShape.mark228, ByShape.template411, [
       (EN.Certificate.SharedKeys.v27863,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove379),
       (EN.Certificate.SharedKeys.v35714,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove969)]⟩,
     ⟨(blockIndex 35), (blockIndex 229), ByShape.mark35, ByShape.mark229, ByShape.template411, [
       (EN.Certificate.SharedKeys.v27845,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove379),
       (EN.Certificate.SharedKeys.v35695,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove970)]⟩,
     ⟨(blockIndex 35), (blockIndex 230), ByShape.mark35, ByShape.mark230, ByShape.template411, [
       (EN.Certificate.SharedKeys.v27830,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove379),
       (EN.Certificate.SharedKeys.v35703,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove969)]⟩,
     ⟨(blockIndex 35), (blockIndex 231), ByShape.mark35, ByShape.mark231, ByShape.template411, [
       (EN.Certificate.SharedKeys.v27860,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove379),
       (EN.Certificate.SharedKeys.v35718,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove970)]⟩,
     ⟨(blockIndex 35), (blockIndex 232), ByShape.mark35, ByShape.mark232, ByShape.template411, [
       (EN.Certificate.SharedKeys.v27856,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove379),
       (EN.Certificate.SharedKeys.v35715,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove970)]⟩,
     ⟨(blockIndex 35), (blockIndex 233), ByShape.mark35, ByShape.mark233, ByShape.template411, [
       (EN.Certificate.SharedKeys.v27866,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove379),
       (EN.Certificate.SharedKeys.v35717,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove970)]⟩,
     ⟨(blockIndex 35), (blockIndex 234), ByShape.mark35, ByShape.mark234, ByShape.template412, [
       (EN.Certificate.SharedKeys.v29144,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove380),
       (EN.Certificate.SharedKeys.v35914,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove972)]⟩,
     ⟨(blockIndex 35), (blockIndex 235), ByShape.mark35, ByShape.mark235, ByShape.template412, [
       (EN.Certificate.SharedKeys.v29178,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove380),
       (EN.Certificate.SharedKeys.v35943,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove972)]⟩,
     ⟨(blockIndex 35), (blockIndex 236), ByShape.mark35, ByShape.mark236, ByShape.template412, [
       (EN.Certificate.SharedKeys.v29189,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove380),
       (EN.Certificate.SharedKeys.v35948,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove971)]⟩,
     ⟨(blockIndex 35), (blockIndex 237), ByShape.mark35, ByShape.mark237, ByShape.template412, [
       (EN.Certificate.SharedKeys.v29184,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove380),
       (EN.Certificate.SharedKeys.v35938,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove972)]⟩,
     ⟨(blockIndex 35), (blockIndex 238), ByShape.mark35, ByShape.mark238, ByShape.template412, [
       (EN.Certificate.SharedKeys.v29163,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove380),
       (EN.Certificate.SharedKeys.v35922,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove972)]⟩,
     ⟨(blockIndex 35), (blockIndex 239), ByShape.mark35, ByShape.mark239, ByShape.template412, [
       (EN.Certificate.SharedKeys.v29154,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove380),
       (EN.Certificate.SharedKeys.v35931,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove971)]⟩,
     ⟨(blockIndex 35), (blockIndex 240), ByShape.mark35, ByShape.mark240, ByShape.template412, [
       (EN.Certificate.SharedKeys.v29195,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove380),
       (EN.Certificate.SharedKeys.v35952,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove972)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives5568
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives5600


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 35), (blockIndex 241), ByShape.mark35, ByShape.mark241, ByShape.template412, [
      (EN.Certificate.SharedKeys.v29194,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove380),
      (EN.Certificate.SharedKeys.v35949,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove972)]⟩,
     ⟨(blockIndex 35), (blockIndex 242), ByShape.mark35, ByShape.mark242, ByShape.template412, [
       (EN.Certificate.SharedKeys.v29196,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove380),
       (EN.Certificate.SharedKeys.v35951,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove972)]⟩,
     ⟨(blockIndex 35), (blockIndex 243), ByShape.mark35, ByShape.mark243, ByShape.template413, [
       (EN.Certificate.SharedKeys.v27972,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove383),
       (EN.Certificate.SharedKeys.v35731,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove978)]⟩,
     ⟨(blockIndex 35), (blockIndex 244), ByShape.mark35, ByShape.mark244, ByShape.template413, [
       (EN.Certificate.SharedKeys.v28012,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove383),
       (EN.Certificate.SharedKeys.v35747,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove978)]⟩,
     ⟨(blockIndex 35), (blockIndex 245), ByShape.mark35, ByShape.mark245, ByShape.template413, [
       (EN.Certificate.SharedKeys.v28017,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove383),
       (EN.Certificate.SharedKeys.v35752,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove977)]⟩,
     ⟨(blockIndex 35), (blockIndex 246), ByShape.mark35, ByShape.mark246, ByShape.template413, [
       (EN.Certificate.SharedKeys.v27999,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove383),
       (EN.Certificate.SharedKeys.v35738,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove978)]⟩,
     ⟨(blockIndex 35), (blockIndex 247), ByShape.mark35, ByShape.mark247, ByShape.template413, [
       (EN.Certificate.SharedKeys.v27991,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove383),
       (EN.Certificate.SharedKeys.v35744,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove977)]⟩,
     ⟨(blockIndex 35), (blockIndex 248), ByShape.mark35, ByShape.mark248, ByShape.template413, [
       (EN.Certificate.SharedKeys.v27982,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove383),
       (EN.Certificate.SharedKeys.v35733,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove980)]⟩,
     ⟨(blockIndex 35), (blockIndex 249), ByShape.mark35, ByShape.mark249, ByShape.template413, [
       (EN.Certificate.SharedKeys.v28023,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove383),
       (EN.Certificate.SharedKeys.v35755,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove978)]⟩,
     ⟨(blockIndex 35), (blockIndex 250), ByShape.mark35, ByShape.mark250, ByShape.template413, [
       (EN.Certificate.SharedKeys.v28022,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove383),
       (EN.Certificate.SharedKeys.v35749,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove980)]⟩,
     ⟨(blockIndex 35), (blockIndex 251), ByShape.mark35, ByShape.mark251, ByShape.template413, [
       (EN.Certificate.SharedKeys.v28024,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove383),
       (EN.Certificate.SharedKeys.v35754,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove978)]⟩,
     ⟨(blockIndex 35), (blockIndex 252), ByShape.mark35, ByShape.mark252, ByShape.template414, [
       (EN.Certificate.SharedKeys.v29421,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove384),
       (EN.Certificate.SharedKeys.v35966,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove982)]⟩,
     ⟨(blockIndex 35), (blockIndex 253), ByShape.mark35, ByShape.mark253, ByShape.template414, [
       (EN.Certificate.SharedKeys.v29466,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove384),
       (EN.Certificate.SharedKeys.v35988,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove982)]⟩,
     ⟨(blockIndex 35), (blockIndex 254), ByShape.mark35, ByShape.mark254, ByShape.template414, [
       (EN.Certificate.SharedKeys.v29477,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove384),
       (EN.Certificate.SharedKeys.v35993,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove981)]⟩,
     ⟨(blockIndex 35), (blockIndex 255), ByShape.mark35, ByShape.mark255, ByShape.template414, [
       (EN.Certificate.SharedKeys.v29472,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove384),
       (EN.Certificate.SharedKeys.v35985,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove982)]⟩,
     ⟨(blockIndex 35), (blockIndex 256), ByShape.mark35, ByShape.mark256, ByShape.template414, [
       (EN.Certificate.SharedKeys.v29451,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove384),
       (EN.Certificate.SharedKeys.v35974,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove982)]⟩,
     ⟨(blockIndex 35), (blockIndex 257), ByShape.mark35, ByShape.mark257, ByShape.template414, [
       (EN.Certificate.SharedKeys.v29442,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove384),
       (EN.Certificate.SharedKeys.v35981,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove981)]⟩,
     ⟨(blockIndex 35), (blockIndex 258), ByShape.mark35, ByShape.mark258, ByShape.template414, [
       (EN.Certificate.SharedKeys.v29432,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove384),
       (EN.Certificate.SharedKeys.v35968,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove984)]⟩,
     ⟨(blockIndex 35), (blockIndex 259), ByShape.mark35, ByShape.mark259, ByShape.template414, [
       (EN.Certificate.SharedKeys.v29483,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove384),
       (EN.Certificate.SharedKeys.v35996,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove982)]⟩,
     ⟨(blockIndex 35), (blockIndex 260), ByShape.mark35, ByShape.mark260, ByShape.template414, [
       (EN.Certificate.SharedKeys.v29482,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove384),
       (EN.Certificate.SharedKeys.v35990,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove984)]⟩,
     ⟨(blockIndex 35), (blockIndex 261), ByShape.mark35, ByShape.mark261, ByShape.template414, [
       (EN.Certificate.SharedKeys.v29484,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove384),
       (EN.Certificate.SharedKeys.v35995,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove982)]⟩,
     ⟨(blockIndex 35), (blockIndex 262), ByShape.mark35, ByShape.mark262, ByShape.template401, [
       (EN.Certificate.SharedKeys.v33339,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove411),
       (EN.Certificate.SharedKeys.v36269,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1024)]⟩,
     ⟨(blockIndex 35), (blockIndex 263), ByShape.mark35, ByShape.mark263, ByShape.template401, [
       (EN.Certificate.SharedKeys.v33345,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove411),
       (EN.Certificate.SharedKeys.v36272,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1024)]⟩,
     ⟨(blockIndex 35), (blockIndex 264), ByShape.mark35, ByShape.mark264, ByShape.template401, [
       (EN.Certificate.SharedKeys.v33354,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove411),
       (EN.Certificate.SharedKeys.v36277,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1023)]⟩,
     ⟨(blockIndex 35), (blockIndex 265), ByShape.mark35, ByShape.mark265, ByShape.template401, [
       (EN.Certificate.SharedKeys.v33348,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove412),
       (EN.Certificate.SharedKeys.v36274,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1026)]⟩,
     ⟨(blockIndex 35), (blockIndex 266), ByShape.mark35, ByShape.mark266, ByShape.template401, [
       (EN.Certificate.SharedKeys.v33356,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove412),
       (EN.Certificate.SharedKeys.v36279,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1024)]⟩,
     ⟨(blockIndex 35), (blockIndex 267), ByShape.mark35, ByShape.mark267, ByShape.template401, [
       (EN.Certificate.SharedKeys.v33366,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove411),
       (EN.Certificate.SharedKeys.v36280,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1024)]⟩,
     ⟨(blockIndex 35), (blockIndex 268), ByShape.mark35, ByShape.mark268, ByShape.template401, [
       (EN.Certificate.SharedKeys.v33363,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove411),
       (EN.Certificate.SharedKeys.v36256,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1024)]⟩,
     ⟨(blockIndex 35), (blockIndex 269), ByShape.mark35, ByShape.mark269, ByShape.template401, [
       (EN.Certificate.SharedKeys.v33364,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove411),
       (EN.Certificate.SharedKeys.v36258,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1026)]⟩,
     ⟨(blockIndex 35), (blockIndex 270), ByShape.mark35, ByShape.mark270, ByShape.template401, [
       (EN.Certificate.SharedKeys.v33365,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove411),
       (EN.Certificate.SharedKeys.v36265,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1023)]⟩,
     ⟨(blockIndex 35), (blockIndex 271), ByShape.mark35, ByShape.mark271, ByShape.template402, [
       (EN.Certificate.SharedKeys.v33444,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove413),
       (EN.Certificate.SharedKeys.v36321,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1028)]⟩,
     ⟨(blockIndex 35), (blockIndex 272), ByShape.mark35, ByShape.mark272, ByShape.template402, [
       (EN.Certificate.SharedKeys.v33465,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove413),
       (EN.Certificate.SharedKeys.v36326,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1028)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives5600
end
end

section
section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives5632


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 35), (blockIndex 273), ByShape.mark35, ByShape.mark273, ByShape.template402, [
      (EN.Certificate.SharedKeys.v33474,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove413),
      (EN.Certificate.SharedKeys.v36331,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1027)]⟩,
     ⟨(blockIndex 35), (blockIndex 274), ByShape.mark35, ByShape.mark274, ByShape.template402, [
       (EN.Certificate.SharedKeys.v33455,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove413),
       (EN.Certificate.SharedKeys.v36288,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1028)]⟩,
     ⟨(blockIndex 35), (blockIndex 275), ByShape.mark35, ByShape.mark275, ByShape.template402, [
       (EN.Certificate.SharedKeys.v33483,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove413),
       (EN.Certificate.SharedKeys.v36332,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1028)]⟩,
     ⟨(blockIndex 35), (blockIndex 276), ByShape.mark35, ByShape.mark276, ByShape.template402, [
       (EN.Certificate.SharedKeys.v33484,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove413),
       (EN.Certificate.SharedKeys.v36334,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1028)]⟩,
     ⟨(blockIndex 35), (blockIndex 277), ByShape.mark35, ByShape.mark277, ByShape.template402, [
       (EN.Certificate.SharedKeys.v33489,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove413),
       (EN.Certificate.SharedKeys.v36335,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1028)]⟩,
     ⟨(blockIndex 35), (blockIndex 278), ByShape.mark35, ByShape.mark278, ByShape.template402, [
       (EN.Certificate.SharedKeys.v33486,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove413),
       (EN.Certificate.SharedKeys.v36297,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1028)]⟩,
     ⟨(blockIndex 35), (blockIndex 279), ByShape.mark35, ByShape.mark279, ByShape.template402, [
       (EN.Certificate.SharedKeys.v33487,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove413),
       (EN.Certificate.SharedKeys.v36305,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1028)]⟩,
     ⟨(blockIndex 35), (blockIndex 280), ByShape.mark35, ByShape.mark280, ByShape.template402, [
       (EN.Certificate.SharedKeys.v33488,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove413),
       (EN.Certificate.SharedKeys.v36314,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1027)]⟩,
     ⟨(blockIndex 35), (blockIndex 281), ByShape.mark35, ByShape.mark281, ByShape.template415, [
       (EN.Certificate.SharedKeys.v33447,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove416),
       (EN.Certificate.SharedKeys.v36323,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1032)]⟩,
     ⟨(blockIndex 35), (blockIndex 282), ByShape.mark35, ByShape.mark282, ByShape.template415, [
       (EN.Certificate.SharedKeys.v33492,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove416),
       (EN.Certificate.SharedKeys.v36337,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1032)]⟩,
     ⟨(blockIndex 35), (blockIndex 283), ByShape.mark35, ByShape.mark283, ByShape.template415, [
       (EN.Certificate.SharedKeys.v33498,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove416),
       (EN.Certificate.SharedKeys.v36340,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1031)]⟩,
     ⟨(blockIndex 35), (blockIndex 284), ByShape.mark35, ByShape.mark284, ByShape.template415, [
       (EN.Certificate.SharedKeys.v33468,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove416),
       (EN.Certificate.SharedKeys.v36328,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1032)]⟩,
     ⟨(blockIndex 35), (blockIndex 285), ByShape.mark35, ByShape.mark285, ByShape.template415, [
       (EN.Certificate.SharedKeys.v33477,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove416),
       (EN.Certificate.SharedKeys.v36334,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1031)]⟩,
     ⟨(blockIndex 35), (blockIndex 286), ByShape.mark35, ByShape.mark286, ByShape.template415, [
       (EN.Certificate.SharedKeys.v33458,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove416),
       (EN.Certificate.SharedKeys.v36290,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1032)]⟩,
     ⟨(blockIndex 35), (blockIndex 287), ByShape.mark35, ByShape.mark287, ByShape.template415, [
       (EN.Certificate.SharedKeys.v33507,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove416),
       (EN.Certificate.SharedKeys.v36341,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1032)]⟩,
     ⟨(blockIndex 35), (blockIndex 288), ByShape.mark35, ByShape.mark288, ByShape.template415, [
       (EN.Certificate.SharedKeys.v33505,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove416),
       (EN.Certificate.SharedKeys.v36307,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1032)]⟩,
     ⟨(blockIndex 35), (blockIndex 289), ByShape.mark35, ByShape.mark289, ByShape.template415, [
       (EN.Certificate.SharedKeys.v33504,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove416),
       (EN.Certificate.SharedKeys.v36299,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1032)]⟩,
     ⟨(blockIndex 35), (blockIndex 290), ByShape.mark35, ByShape.mark290, ByShape.template415, [
       (EN.Certificate.SharedKeys.v33506,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove416),
       (EN.Certificate.SharedKeys.v36317,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1031)]⟩,
     ⟨(blockIndex 35), (blockIndex 291), ByShape.mark35, ByShape.mark291, ByShape.template403, [
       (EN.Certificate.SharedKeys.v33979,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove417),
       (EN.Certificate.SharedKeys.v36372,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1034)]⟩,
     ⟨(blockIndex 35), (blockIndex 292), ByShape.mark35, ByShape.mark292, ByShape.template403, [
       (EN.Certificate.SharedKeys.v33997,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove417),
       (EN.Certificate.SharedKeys.v36375,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1034)]⟩,
     ⟨(blockIndex 35), (blockIndex 293), ByShape.mark35, ByShape.mark293, ByShape.template403, [
       (EN.Certificate.SharedKeys.v34006,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove417),
       (EN.Certificate.SharedKeys.v36380,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1033)]⟩,
     ⟨(blockIndex 35), (blockIndex 294), ByShape.mark35, ByShape.mark294, ByShape.template403, [
       (EN.Certificate.SharedKeys.v33986,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove417),
       (EN.Certificate.SharedKeys.v36350,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1034)]⟩,
     ⟨(blockIndex 35), (blockIndex 295), ByShape.mark35, ByShape.mark295, ByShape.template403, [
       (EN.Certificate.SharedKeys.v34000,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove418),
       (EN.Certificate.SharedKeys.v36377,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1036)]⟩,
     ⟨(blockIndex 35), (blockIndex 296), ByShape.mark35, ByShape.mark296, ByShape.template403, [
       (EN.Certificate.SharedKeys.v34008,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove418),
       (EN.Certificate.SharedKeys.v36382,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1034)]⟩,
     ⟨(blockIndex 35), (blockIndex 297), ByShape.mark35, ByShape.mark297, ByShape.template403, [
       (EN.Certificate.SharedKeys.v33990,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove418),
       (EN.Certificate.SharedKeys.v36352,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1036)]⟩,
     ⟨(blockIndex 35), (blockIndex 298), ByShape.mark35, ByShape.mark298, ByShape.template403, [
       (EN.Certificate.SharedKeys.v34018,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove417),
       (EN.Certificate.SharedKeys.v36383,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1034)]⟩,
     ⟨(blockIndex 35), (blockIndex 299), ByShape.mark35, ByShape.mark299, ByShape.template403, [
       (EN.Certificate.SharedKeys.v34015,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove417),
       (EN.Certificate.SharedKeys.v36359,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1034)]⟩,
     ⟨(blockIndex 35), (blockIndex 300), ByShape.mark35, ByShape.mark300, ByShape.template403, [
       (EN.Certificate.SharedKeys.v34016,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove417),
       (EN.Certificate.SharedKeys.v36361,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1036)]⟩,
     ⟨(blockIndex 35), (blockIndex 301), ByShape.mark35, ByShape.mark301, ByShape.template403, [
       (EN.Certificate.SharedKeys.v34017,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove417),
       (EN.Certificate.SharedKeys.v36368,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1033)]⟩,
     ⟨(blockIndex 39), (blockIndex 39), ByShape.mark39, ByShape.mark39, ByShape.template384, [
       (EN.Certificate.SharedKeys.v17567,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove80),
       (EN.Certificate.SharedKeys.v25477,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove690)]⟩,
     ⟨(blockIndex 39), (blockIndex 40), ByShape.mark39, ByShape.mark40, ByShape.template385, [
       (EN.Certificate.SharedKeys.v07646,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove6)]⟩,
     ⟨(blockIndex 39), (blockIndex 41), ByShape.mark39, ByShape.mark41, ByShape.template386, [
       (EN.Certificate.SharedKeys.v19444,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove91),
       (EN.Certificate.SharedKeys.v27819,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove697)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives5632
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives5664


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 39), (blockIndex 42), ByShape.mark39, ByShape.mark42, ByShape.template385, [
      (EN.Certificate.SharedKeys.v07675,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 39), (blockIndex 43), ByShape.mark39, ByShape.mark43, ByShape.template386, [
       (EN.Certificate.SharedKeys.v19446,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove91),
       (EN.Certificate.SharedKeys.v27843,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove697)]⟩,
     ⟨(blockIndex 39), (blockIndex 44), ByShape.mark39, ByShape.mark44, ByShape.template385, [
       (EN.Certificate.SharedKeys.v07704,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 39), (blockIndex 45), ByShape.mark39, ByShape.mark45, ByShape.template386, [
       (EN.Certificate.SharedKeys.v19445,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove91),
       (EN.Certificate.SharedKeys.v27836,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove697)]⟩,
     ⟨(blockIndex 39), (blockIndex 46), ByShape.mark39, ByShape.mark46, ByShape.template385, [
       (EN.Certificate.SharedKeys.v07674,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove6)]⟩,
     ⟨(blockIndex 39), (blockIndex 47), ByShape.mark39, ByShape.mark47, ByShape.template386, [
       (EN.Certificate.SharedKeys.v19436,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove91),
       (EN.Certificate.SharedKeys.v27849,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove697)]⟩,
     ⟨(blockIndex 39), (blockIndex 48), ByShape.mark39, ByShape.mark48, ByShape.template385, [
       (EN.Certificate.SharedKeys.v07703,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove6)]⟩,
     ⟨(blockIndex 39), (blockIndex 49), ByShape.mark39, ByShape.mark49, ByShape.template386, [
       (EN.Certificate.SharedKeys.v19447,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove91),
       (EN.Certificate.SharedKeys.v27860,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove697)]⟩,
     ⟨(blockIndex 39), (blockIndex 50), ByShape.mark39, ByShape.mark50, ByShape.template385, [
       (EN.Certificate.SharedKeys.v07709,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove6)]⟩,
     ⟨(blockIndex 39), (blockIndex 51), ByShape.mark39, ByShape.mark51, ByShape.template386, [
       (EN.Certificate.SharedKeys.v19442,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove91),
       (EN.Certificate.SharedKeys.v27858,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove697)]⟩,
     ⟨(blockIndex 39), (blockIndex 52), ByShape.mark39, ByShape.mark52, ByShape.template386, [
       (EN.Certificate.SharedKeys.v19443,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove91),
       (EN.Certificate.SharedKeys.v27854,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove697)]⟩,
     ⟨(blockIndex 39), (blockIndex 53), ByShape.mark39, ByShape.mark53, ByShape.template387, [
       (EN.Certificate.SharedKeys.v19957,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove93),
       (EN.Certificate.SharedKeys.v27974,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove698)]⟩,
     ⟨(blockIndex 39), (blockIndex 54), ByShape.mark39, ByShape.mark54, ByShape.template387, [
       (EN.Certificate.SharedKeys.v19963,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove93),
       (EN.Certificate.SharedKeys.v28001,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove698)]⟩,
     ⟨(blockIndex 39), (blockIndex 55), ByShape.mark39, ByShape.mark55, ByShape.template387, [
       (EN.Certificate.SharedKeys.v19970,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove93),
       (EN.Certificate.SharedKeys.v28008,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove698)]⟩,
     ⟨(blockIndex 39), (blockIndex 56), ByShape.mark39, ByShape.mark56, ByShape.template387, [
       (EN.Certificate.SharedKeys.v19964,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove95),
       (EN.Certificate.SharedKeys.v27984,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove698)]⟩,
     ⟨(blockIndex 39), (blockIndex 57), ByShape.mark39, ByShape.mark57, ByShape.template387, [
       (EN.Certificate.SharedKeys.v19973,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove93),
       (EN.Certificate.SharedKeys.v28014,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove698)]⟩,
     ⟨(blockIndex 39), (blockIndex 58), ByShape.mark39, ByShape.mark58, ByShape.template387, [
       (EN.Certificate.SharedKeys.v19976,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove93),
       (EN.Certificate.SharedKeys.v28023,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove698)]⟩,
     ⟨(blockIndex 39), (blockIndex 59), ByShape.mark39, ByShape.mark59, ByShape.template387, [
       (EN.Certificate.SharedKeys.v19977,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove93),
       (EN.Certificate.SharedKeys.v28028,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove698)]⟩,
     ⟨(blockIndex 39), (blockIndex 60), ByShape.mark39, ByShape.mark60, ByShape.template387, [
       (EN.Certificate.SharedKeys.v19978,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove93),
       (EN.Certificate.SharedKeys.v28026,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove698)]⟩,
     ⟨(blockIndex 39), (blockIndex 61), ByShape.mark39, ByShape.mark61, ByShape.template388, [
       (EN.Certificate.SharedKeys.v20172,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove99),
       (EN.Certificate.SharedKeys.v29146,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove703)]⟩,
     ⟨(blockIndex 39), (blockIndex 62), ByShape.mark39, ByShape.mark62, ByShape.template388, [
       (EN.Certificate.SharedKeys.v20196,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove99),
       (EN.Certificate.SharedKeys.v29165,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove703)]⟩,
     ⟨(blockIndex 39), (blockIndex 63), ByShape.mark39, ByShape.mark63, ByShape.template388, [
       (EN.Certificate.SharedKeys.v20200,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove99),
       (EN.Certificate.SharedKeys.v29173,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove703)]⟩,
     ⟨(blockIndex 39), (blockIndex 64), ByShape.mark39, ByShape.mark64, ByShape.template388, [
       (EN.Certificate.SharedKeys.v20179,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove99),
       (EN.Certificate.SharedKeys.v29180,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove703)]⟩,
     ⟨(blockIndex 39), (blockIndex 65), ByShape.mark39, ByShape.mark65, ByShape.template388, [
       (EN.Certificate.SharedKeys.v20192,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove99),
       (EN.Certificate.SharedKeys.v29195,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove703)]⟩,
     ⟨(blockIndex 39), (blockIndex 66), ByShape.mark39, ByShape.mark66, ByShape.template388, [
       (EN.Certificate.SharedKeys.v20185,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove99),
       (EN.Certificate.SharedKeys.v29186,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove703)]⟩,
     ⟨(blockIndex 39), (blockIndex 67), ByShape.mark39, ByShape.mark67, ByShape.template388, [
       (EN.Certificate.SharedKeys.v20202,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove99),
       (EN.Certificate.SharedKeys.v29200,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove703)]⟩,
     ⟨(blockIndex 39), (blockIndex 68), ByShape.mark39, ByShape.mark68, ByShape.template388, [
       (EN.Certificate.SharedKeys.v20203,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove99),
       (EN.Certificate.SharedKeys.v29198,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove703)]⟩,
     ⟨(blockIndex 39), (blockIndex 69), ByShape.mark39, ByShape.mark69, ByShape.template389, [
       (EN.Certificate.SharedKeys.v20510,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove101),
       (EN.Certificate.SharedKeys.v29423,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove704)]⟩,
     ⟨(blockIndex 39), (blockIndex 70), ByShape.mark39, ByShape.mark70, ByShape.template389, [
       (EN.Certificate.SharedKeys.v20525,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove101),
       (EN.Certificate.SharedKeys.v29453,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove704)]⟩,
     ⟨(blockIndex 39), (blockIndex 71), ByShape.mark39, ByShape.mark71, ByShape.template389, [
       (EN.Certificate.SharedKeys.v20533,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove101),
       (EN.Certificate.SharedKeys.v29461,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove704)]⟩,
     ⟨(blockIndex 39), (blockIndex 72), ByShape.mark39, ByShape.mark72, ByShape.template389, [
       (EN.Certificate.SharedKeys.v20518,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove101),
       (EN.Certificate.SharedKeys.v29434,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove704)]⟩,
     ⟨(blockIndex 39), (blockIndex 73), ByShape.mark39, ByShape.mark73, ByShape.template389, [
       (EN.Certificate.SharedKeys.v20538,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove101),
       (EN.Certificate.SharedKeys.v29468,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove704)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives5664
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives5696


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 39), (blockIndex 74), ByShape.mark39, ByShape.mark74, ByShape.template389, [
      (EN.Certificate.SharedKeys.v20546,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove101),
      (EN.Certificate.SharedKeys.v29483,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove704)]⟩,
     ⟨(blockIndex 39), (blockIndex 75), ByShape.mark39, ByShape.mark75, ByShape.template389, [
       (EN.Certificate.SharedKeys.v20542,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove101),
       (EN.Certificate.SharedKeys.v29474,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove704)]⟩,
     ⟨(blockIndex 39), (blockIndex 76), ByShape.mark39, ByShape.mark76, ByShape.template389, [
       (EN.Certificate.SharedKeys.v20549,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove101),
       (EN.Certificate.SharedKeys.v29488,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove704)]⟩,
     ⟨(blockIndex 39), (blockIndex 77), ByShape.mark39, ByShape.mark77, ByShape.template389, [
       (EN.Certificate.SharedKeys.v20548,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove101),
       (EN.Certificate.SharedKeys.v29486,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove704)]⟩,
     ⟨(blockIndex 39), (blockIndex 116), ByShape.mark39, ByShape.mark116, ByShape.template390, [
       (EN.Certificate.SharedKeys.v23669,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v33342,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove766)]⟩,
     ⟨(blockIndex 39), (blockIndex 117), ByShape.mark39, ByShape.mark117, ByShape.template390, [
       (EN.Certificate.SharedKeys.v23675,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v33352,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove766)]⟩,
     ⟨(blockIndex 39), (blockIndex 118), ByShape.mark39, ByShape.mark118, ByShape.template390, [
       (EN.Certificate.SharedKeys.v23682,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v33366,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove766)]⟩,
     ⟨(blockIndex 39), (blockIndex 121), ByShape.mark39, ByShape.mark121, ByShape.template390, [
       (EN.Certificate.SharedKeys.v23685,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v33373,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove766)]⟩,
     ⟨(blockIndex 39), (blockIndex 122), ByShape.mark39, ByShape.mark122, ByShape.template390, [
       (EN.Certificate.SharedKeys.v23686,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v33370,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0005.maskMove766)]⟩,
     ⟨(blockIndex 39), (blockIndex 124), ByShape.mark39, ByShape.mark124, ByShape.template391, [
       (EN.Certificate.SharedKeys.v23808,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove174),
       (EN.Certificate.SharedKeys.v33451,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove768)]⟩,
     ⟨(blockIndex 39), (blockIndex 125), ByShape.mark39, ByShape.mark125, ByShape.template391, [
       (EN.Certificate.SharedKeys.v23815,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove174),
       (EN.Certificate.SharedKeys.v33472,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove768)]⟩,
     ⟨(blockIndex 39), (blockIndex 126), ByShape.mark39, ByShape.mark126, ByShape.template391, [
       (EN.Certificate.SharedKeys.v23823,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove174),
       (EN.Certificate.SharedKeys.v33489,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove768)]⟩,
     ⟨(blockIndex 39), (blockIndex 127), ByShape.mark39, ByShape.mark127, ByShape.template391, [
       (EN.Certificate.SharedKeys.v23816,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove176),
       (EN.Certificate.SharedKeys.v33462,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove768)]⟩,
     ⟨(blockIndex 39), (blockIndex 128), ByShape.mark39, ByShape.mark128, ByShape.template391, [
       (EN.Certificate.SharedKeys.v23827,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove174),
       (EN.Certificate.SharedKeys.v33496,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove768)]⟩,
     ⟨(blockIndex 39), (blockIndex 129), ByShape.mark39, ByShape.mark129, ByShape.template391, [
       (EN.Certificate.SharedKeys.v23831,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove174),
       (EN.Certificate.SharedKeys.v33507,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove768)]⟩,
     ⟨(blockIndex 39), (blockIndex 130), ByShape.mark39, ByShape.mark130, ByShape.template391, [
       (EN.Certificate.SharedKeys.v23833,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove174),
       (EN.Certificate.SharedKeys.v33517,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove768)]⟩,
     ⟨(blockIndex 39), (blockIndex 131), ByShape.mark39, ByShape.mark131, ByShape.template391, [
       (EN.Certificate.SharedKeys.v23834,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove174),
       (EN.Certificate.SharedKeys.v33511,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove768)]⟩,
     ⟨(blockIndex 39), (blockIndex 132), ByShape.mark39, ByShape.mark132, ByShape.template391, [
       (EN.Certificate.SharedKeys.v23835,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove174),
       (EN.Certificate.SharedKeys.v33514,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove768)]⟩,
     ⟨(blockIndex 39), (blockIndex 142), ByShape.mark39, ByShape.mark142, ByShape.template392, [
       (EN.Certificate.SharedKeys.v23988,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove185),
       (EN.Certificate.SharedKeys.v33982,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove772)]⟩,
     ⟨(blockIndex 39), (blockIndex 143), ByShape.mark39, ByShape.mark143, ByShape.template392, [
       (EN.Certificate.SharedKeys.v24004,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove185),
       (EN.Certificate.SharedKeys.v34004,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove772)]⟩,
     ⟨(blockIndex 39), (blockIndex 144), ByShape.mark39, ByShape.mark144, ByShape.template392, [
       (EN.Certificate.SharedKeys.v24011,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove185),
       (EN.Certificate.SharedKeys.v34018,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove772)]⟩,
     ⟨(blockIndex 39), (blockIndex 145), ByShape.mark39, ByShape.mark145, ByShape.template392, [
       (EN.Certificate.SharedKeys.v23997,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove185),
       (EN.Certificate.SharedKeys.v33994,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove772)]⟩,
     ⟨(blockIndex 39), (blockIndex 149), ByShape.mark39, ByShape.mark149, ByShape.template392, [
       (EN.Certificate.SharedKeys.v24015,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove185),
       (EN.Certificate.SharedKeys.v34025,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove772)]⟩,
     ⟨(blockIndex 39), (blockIndex 150), ByShape.mark39, ByShape.mark150, ByShape.template392, [
       (EN.Certificate.SharedKeys.v24014,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove185),
       (EN.Certificate.SharedKeys.v34022,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove772)]⟩,
     ⟨(blockIndex 39), (blockIndex 152), ByShape.mark39, ByShape.mark152, ByShape.template393, [
       (EN.Certificate.SharedKeys.v07645,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 39), (blockIndex 153), ByShape.mark39, ByShape.mark153, ByShape.template394, [
       (EN.Certificate.SharedKeys.v24653,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove247),
       (EN.Certificate.SharedKeys.v34909,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove841)]⟩,
     ⟨(blockIndex 39), (blockIndex 154), ByShape.mark39, ByShape.mark154, ByShape.template393, [
       (EN.Certificate.SharedKeys.v07673,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 39), (blockIndex 155), ByShape.mark39, ByShape.mark155, ByShape.template394, [
       (EN.Certificate.SharedKeys.v24667,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove247),
       (EN.Certificate.SharedKeys.v34915,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove841)]⟩,
     ⟨(blockIndex 39), (blockIndex 156), ByShape.mark39, ByShape.mark156, ByShape.template393, [
       (EN.Certificate.SharedKeys.v07702,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 39), (blockIndex 157), ByShape.mark39, ByShape.mark157, ByShape.template394, [
       (EN.Certificate.SharedKeys.v24661,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove247),
       (EN.Certificate.SharedKeys.v34922,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove841)]⟩,
     ⟨(blockIndex 39), (blockIndex 162), ByShape.mark39, ByShape.mark162, ByShape.template393, [
       (EN.Certificate.SharedKeys.v07708,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 39), (blockIndex 163), ByShape.mark39, ByShape.mark163, ByShape.template394, [
       (EN.Certificate.SharedKeys.v24674,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove247),
       (EN.Certificate.SharedKeys.v34926,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove841)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives5696
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives5728


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 39), (blockIndex 164), ByShape.mark39, ByShape.mark164, ByShape.template394, [
      (EN.Certificate.SharedKeys.v24673,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove247),
      (EN.Certificate.SharedKeys.v34925,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove841)]⟩,
     ⟨(blockIndex 39), (blockIndex 165), ByShape.mark39, ByShape.mark165, ByShape.template395, [
       (EN.Certificate.SharedKeys.v24940,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove249),
       (EN.Certificate.SharedKeys.v34968,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove845)]⟩,
     ⟨(blockIndex 39), (blockIndex 166), ByShape.mark39, ByShape.mark166, ByShape.template395, [
       (EN.Certificate.SharedKeys.v24957,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove249),
       (EN.Certificate.SharedKeys.v34981,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove845)]⟩,
     ⟨(blockIndex 39), (blockIndex 167), ByShape.mark39, ByShape.mark167, ByShape.template395, [
       (EN.Certificate.SharedKeys.v24949,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove249),
       (EN.Certificate.SharedKeys.v34989,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove845)]⟩,
     ⟨(blockIndex 39), (blockIndex 168), ByShape.mark39, ByShape.mark168, ByShape.template395, [
       (EN.Certificate.SharedKeys.v24964,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove249),
       (EN.Certificate.SharedKeys.v34975,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove845)]⟩,
     ⟨(blockIndex 39), (blockIndex 169), ByShape.mark39, ByShape.mark169, ByShape.template395, [
       (EN.Certificate.SharedKeys.v24979,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove249),
       (EN.Certificate.SharedKeys.v34993,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove845)]⟩,
     ⟨(blockIndex 39), (blockIndex 170), ByShape.mark39, ByShape.mark170, ByShape.template395, [
       (EN.Certificate.SharedKeys.v24975,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove249),
       (EN.Certificate.SharedKeys.v34998,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove845)]⟩,
     ⟨(blockIndex 39), (blockIndex 171), ByShape.mark39, ByShape.mark171, ByShape.template395, [
       (EN.Certificate.SharedKeys.v24985,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove249),
       (EN.Certificate.SharedKeys.v35002,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove845)]⟩,
     ⟨(blockIndex 39), (blockIndex 172), ByShape.mark39, ByShape.mark172, ByShape.template395, [
       (EN.Certificate.SharedKeys.v24984,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove249),
       (EN.Certificate.SharedKeys.v35001,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove845)]⟩,
     ⟨(blockIndex 39), (blockIndex 181), ByShape.mark39, ByShape.mark181, ByShape.template396, [
       (EN.Certificate.SharedKeys.v25455,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove254),
       (EN.Certificate.SharedKeys.v35224,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove851)]⟩,
     ⟨(blockIndex 39), (blockIndex 182), ByShape.mark39, ByShape.mark182, ByShape.template396, [
       (EN.Certificate.SharedKeys.v25471,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove254),
       (EN.Certificate.SharedKeys.v35238,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove851)]⟩,
     ⟨(blockIndex 39), (blockIndex 183), ByShape.mark39, ByShape.mark183, ByShape.template396, [
       (EN.Certificate.SharedKeys.v25465,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove254),
       (EN.Certificate.SharedKeys.v35245,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove851)]⟩,
     ⟨(blockIndex 39), (blockIndex 184), ByShape.mark39, ByShape.mark184, ByShape.template396, [
       (EN.Certificate.SharedKeys.v25465,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove255),
       (EN.Certificate.SharedKeys.v35232,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove851)]⟩,
     ⟨(blockIndex 39), (blockIndex 188), ByShape.mark39, ByShape.mark188, ByShape.template396, [
       (EN.Certificate.SharedKeys.v25477,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove254),
       (EN.Certificate.SharedKeys.v35249,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove851)]⟩,
     ⟨(blockIndex 39), (blockIndex 189), ByShape.mark39, ByShape.mark189, ByShape.template396, [
       (EN.Certificate.SharedKeys.v25478,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0001.maskMove254),
       (EN.Certificate.SharedKeys.v35248,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove851)]⟩,
     ⟨(blockIndex 39), (blockIndex 190), ByShape.mark39, ByShape.mark190, ByShape.template397, [
       (EN.Certificate.SharedKeys.v27819,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove286),
       (EN.Certificate.SharedKeys.v35691,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove883)]⟩,
     ⟨(blockIndex 39), (blockIndex 191), ByShape.mark39, ByShape.mark191, ByShape.template397, [
       (EN.Certificate.SharedKeys.v27843,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove286),
       (EN.Certificate.SharedKeys.v35698,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove883)]⟩,
     ⟨(blockIndex 39), (blockIndex 192), ByShape.mark39, ByShape.mark192, ByShape.template397, [
       (EN.Certificate.SharedKeys.v27828,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove286),
       (EN.Certificate.SharedKeys.v35707,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove883)]⟩,
     ⟨(blockIndex 39), (blockIndex 193), ByShape.mark39, ByShape.mark193, ByShape.template397, [
       (EN.Certificate.SharedKeys.v27849,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove286),
       (EN.Certificate.SharedKeys.v35712,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove883)]⟩,
     ⟨(blockIndex 39), (blockIndex 194), ByShape.mark39, ByShape.mark194, ByShape.template397, [
       (EN.Certificate.SharedKeys.v27859,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove286),
       (EN.Certificate.SharedKeys.v35718,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove883)]⟩,
     ⟨(blockIndex 39), (blockIndex 195), ByShape.mark39, ByShape.mark195, ByShape.template397, [
       (EN.Certificate.SharedKeys.v27858,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove286),
       (EN.Certificate.SharedKeys.v35725,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove883)]⟩,
     ⟨(blockIndex 39), (blockIndex 196), ByShape.mark39, ByShape.mark196, ByShape.template397, [
       (EN.Certificate.SharedKeys.v27854,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove286),
       (EN.Certificate.SharedKeys.v35721,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove883)]⟩,
     ⟨(blockIndex 39), (blockIndex 197), ByShape.mark39, ByShape.mark197, ByShape.template397, [
       (EN.Certificate.SharedKeys.v27861,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove286),
       (EN.Certificate.SharedKeys.v35724,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove883)]⟩,
     ⟨(blockIndex 39), (blockIndex 198), ByShape.mark39, ByShape.mark198, ByShape.template398, [
       (EN.Certificate.SharedKeys.v27974,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove287),
       (EN.Certificate.SharedKeys.v35734,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove885)]⟩,
     ⟨(blockIndex 39), (blockIndex 199), ByShape.mark39, ByShape.mark199, ByShape.template398, [
       (EN.Certificate.SharedKeys.v28001,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove287),
       (EN.Certificate.SharedKeys.v35739,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove885)]⟩,
     ⟨(blockIndex 39), (blockIndex 200), ByShape.mark39, ByShape.mark200, ByShape.template398, [
       (EN.Certificate.SharedKeys.v27993,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove287),
       (EN.Certificate.SharedKeys.v35745,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove885)]⟩,
     ⟨(blockIndex 39), (blockIndex 201), ByShape.mark39, ByShape.mark201, ByShape.template398, [
       (EN.Certificate.SharedKeys.v27984,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove287),
       (EN.Certificate.SharedKeys.v35734,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove887)]⟩,
     ⟨(blockIndex 39), (blockIndex 202), ByShape.mark39, ByShape.mark202, ByShape.template398, [
       (EN.Certificate.SharedKeys.v28014,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove287),
       (EN.Certificate.SharedKeys.v35750,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove885)]⟩,
     ⟨(blockIndex 39), (blockIndex 203), ByShape.mark39, ByShape.mark203, ByShape.template398, [
       (EN.Certificate.SharedKeys.v28019,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove287),
       (EN.Certificate.SharedKeys.v35755,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove885)]⟩,
     ⟨(blockIndex 39), (blockIndex 204), ByShape.mark39, ByShape.mark204, ByShape.template398, [
       (EN.Certificate.SharedKeys.v28028,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove287),
       (EN.Certificate.SharedKeys.v35756,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove885)]⟩,
     ⟨(blockIndex 39), (blockIndex 205), ByShape.mark39, ByShape.mark205, ByShape.template398, [
       (EN.Certificate.SharedKeys.v28026,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove287),
       (EN.Certificate.SharedKeys.v35750,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove887)]⟩,
     ⟨(blockIndex 39), (blockIndex 206), ByShape.mark39, ByShape.mark206, ByShape.template398, [
       (EN.Certificate.SharedKeys.v28029,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove287),
       (EN.Certificate.SharedKeys.v35755,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove887)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives5728
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives5760


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 39), (blockIndex 207), ByShape.mark39, ByShape.mark207, ByShape.template399, [
      (EN.Certificate.SharedKeys.v29146,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove291),
      (EN.Certificate.SharedKeys.v35917,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove891)]⟩,
     ⟨(blockIndex 39), (blockIndex 208), ByShape.mark39, ByShape.mark208, ByShape.template399, [
       (EN.Certificate.SharedKeys.v29165,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove291),
       (EN.Certificate.SharedKeys.v35925,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove891)]⟩,
     ⟨(blockIndex 39), (blockIndex 209), ByShape.mark39, ByShape.mark209, ByShape.template399, [
       (EN.Certificate.SharedKeys.v29156,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove291),
       (EN.Certificate.SharedKeys.v35935,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove891)]⟩,
     ⟨(blockIndex 39), (blockIndex 210), ByShape.mark39, ByShape.mark210, ByShape.template399, [
       (EN.Certificate.SharedKeys.v29180,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove291),
       (EN.Certificate.SharedKeys.v35946,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove891)]⟩,
     ⟨(blockIndex 39), (blockIndex 211), ByShape.mark39, ByShape.mark211, ByShape.template399, [
       (EN.Certificate.SharedKeys.v29191,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove291),
       (EN.Certificate.SharedKeys.v35952,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove891)]⟩,
     ⟨(blockIndex 39), (blockIndex 212), ByShape.mark39, ByShape.mark212, ByShape.template399, [
       (EN.Certificate.SharedKeys.v29186,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove291),
       (EN.Certificate.SharedKeys.v35941,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove891)]⟩,
     ⟨(blockIndex 39), (blockIndex 213), ByShape.mark39, ByShape.mark213, ByShape.template399, [
       (EN.Certificate.SharedKeys.v29200,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove291),
       (EN.Certificate.SharedKeys.v35959,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove891)]⟩,
     ⟨(blockIndex 39), (blockIndex 214), ByShape.mark39, ByShape.mark214, ByShape.template399, [
       (EN.Certificate.SharedKeys.v29198,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove291),
       (EN.Certificate.SharedKeys.v35955,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove891)]⟩,
     ⟨(blockIndex 39), (blockIndex 215), ByShape.mark39, ByShape.mark215, ByShape.template399, [
       (EN.Certificate.SharedKeys.v29201,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove291),
       (EN.Certificate.SharedKeys.v35958,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove891)]⟩,
     ⟨(blockIndex 39), (blockIndex 216), ByShape.mark39, ByShape.mark216, ByShape.template400, [
       (EN.Certificate.SharedKeys.v29423,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove292),
       (EN.Certificate.SharedKeys.v35969,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove893)]⟩,
     ⟨(blockIndex 39), (blockIndex 217), ByShape.mark39, ByShape.mark217, ByShape.template400, [
       (EN.Certificate.SharedKeys.v29453,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove292),
       (EN.Certificate.SharedKeys.v35975,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove893)]⟩,
     ⟨(blockIndex 39), (blockIndex 218), ByShape.mark39, ByShape.mark218, ByShape.template400, [
       (EN.Certificate.SharedKeys.v29444,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove292),
       (EN.Certificate.SharedKeys.v35982,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove893)]⟩,
     ⟨(blockIndex 39), (blockIndex 219), ByShape.mark39, ByShape.mark219, ByShape.template400, [
       (EN.Certificate.SharedKeys.v29434,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove292),
       (EN.Certificate.SharedKeys.v35969,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove895)]⟩,
     ⟨(blockIndex 39), (blockIndex 220), ByShape.mark39, ByShape.mark220, ByShape.template400, [
       (EN.Certificate.SharedKeys.v29468,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove292),
       (EN.Certificate.SharedKeys.v35991,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove893)]⟩,
     ⟨(blockIndex 39), (blockIndex 221), ByShape.mark39, ByShape.mark221, ByShape.template400, [
       (EN.Certificate.SharedKeys.v29479,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove292),
       (EN.Certificate.SharedKeys.v35996,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove893)]⟩,
     ⟨(blockIndex 39), (blockIndex 222), ByShape.mark39, ByShape.mark222, ByShape.template400, [
       (EN.Certificate.SharedKeys.v29474,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove292),
       (EN.Certificate.SharedKeys.v35986,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove893)]⟩,
     ⟨(blockIndex 39), (blockIndex 223), ByShape.mark39, ByShape.mark223, ByShape.template400, [
       (EN.Certificate.SharedKeys.v29488,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove292),
       (EN.Certificate.SharedKeys.v35997,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove893)]⟩,
     ⟨(blockIndex 39), (blockIndex 224), ByShape.mark39, ByShape.mark224, ByShape.template400, [
       (EN.Certificate.SharedKeys.v29486,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove292),
       (EN.Certificate.SharedKeys.v35991,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove895)]⟩,
     ⟨(blockIndex 39), (blockIndex 225), ByShape.mark39, ByShape.mark225, ByShape.template400, [
       (EN.Certificate.SharedKeys.v29489,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0002.maskMove292),
       (EN.Certificate.SharedKeys.v35996,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0006.maskMove895)]⟩,
     ⟨(blockIndex 39), (blockIndex 262), ByShape.mark39, ByShape.mark262, ByShape.template401, [
       (EN.Certificate.SharedKeys.v33342,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove411),
       (EN.Certificate.SharedKeys.v36270,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1023)]⟩,
     ⟨(blockIndex 39), (blockIndex 263), ByShape.mark39, ByShape.mark263, ByShape.template401, [
       (EN.Certificate.SharedKeys.v33352,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove411),
       (EN.Certificate.SharedKeys.v36275,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1023)]⟩,
     ⟨(blockIndex 39), (blockIndex 264), ByShape.mark39, ByShape.mark264, ByShape.template401, [
       (EN.Certificate.SharedKeys.v33360,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove411),
       (EN.Certificate.SharedKeys.v36280,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1023)]⟩,
     ⟨(blockIndex 39), (blockIndex 267), ByShape.mark39, ByShape.mark267, ByShape.template401, [
       (EN.Certificate.SharedKeys.v33373,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove411),
       (EN.Certificate.SharedKeys.v36281,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1023)]⟩,
     ⟨(blockIndex 39), (blockIndex 268), ByShape.mark39, ByShape.mark268, ByShape.template401, [
       (EN.Certificate.SharedKeys.v33370,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove411),
       (EN.Certificate.SharedKeys.v36259,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1023)]⟩,
     ⟨(blockIndex 39), (blockIndex 270), ByShape.mark39, ByShape.mark270, ByShape.template401, [
       (EN.Certificate.SharedKeys.v33372,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove411),
       (EN.Certificate.SharedKeys.v36266,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0007.maskMove1023)]⟩,
     ⟨(blockIndex 39), (blockIndex 271), ByShape.mark39, ByShape.mark271, ByShape.template402, [
       (EN.Certificate.SharedKeys.v33451,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove413),
       (EN.Certificate.SharedKeys.v36324,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1027)]⟩,
     ⟨(blockIndex 39), (blockIndex 272), ByShape.mark39, ByShape.mark272, ByShape.template402, [
       (EN.Certificate.SharedKeys.v33472,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove413),
       (EN.Certificate.SharedKeys.v36329,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1027)]⟩,
     ⟨(blockIndex 39), (blockIndex 273), ByShape.mark39, ByShape.mark273, ByShape.template402, [
       (EN.Certificate.SharedKeys.v33481,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove413),
       (EN.Certificate.SharedKeys.v36335,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1027)]⟩,
     ⟨(blockIndex 39), (blockIndex 274), ByShape.mark39, ByShape.mark274, ByShape.template402, [
       (EN.Certificate.SharedKeys.v33462,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove413),
       (EN.Certificate.SharedKeys.v36291,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1027)]⟩,
     ⟨(blockIndex 39), (blockIndex 275), ByShape.mark39, ByShape.mark275, ByShape.template402, [
       (EN.Certificate.SharedKeys.v33496,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove413),
       (EN.Certificate.SharedKeys.v36338,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1027)]⟩,
     ⟨(blockIndex 39), (blockIndex 276), ByShape.mark39, ByShape.mark276, ByShape.template402, [
       (EN.Certificate.SharedKeys.v33502,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove413),
       (EN.Certificate.SharedKeys.v36341,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1027)]⟩,
     ⟨(blockIndex 39), (blockIndex 277), ByShape.mark39, ByShape.mark277, ByShape.template402, [
       (EN.Certificate.SharedKeys.v33517,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove413),
       (EN.Certificate.SharedKeys.v36342,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1027)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives5760
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives5792


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 39), (blockIndex 278), ByShape.mark39, ByShape.mark278, ByShape.template402, [
      (EN.Certificate.SharedKeys.v33511,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove413),
      (EN.Certificate.SharedKeys.v36300,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1027)]⟩,
     ⟨(blockIndex 39), (blockIndex 279), ByShape.mark39, ByShape.mark279, ByShape.template402, [
       (EN.Certificate.SharedKeys.v33514,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove413),
       (EN.Certificate.SharedKeys.v36308,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1027)]⟩,
     ⟨(blockIndex 39), (blockIndex 280), ByShape.mark39, ByShape.mark280, ByShape.template402, [
       (EN.Certificate.SharedKeys.v33516,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove413),
       (EN.Certificate.SharedKeys.v36318,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1027)]⟩,
     ⟨(blockIndex 39), (blockIndex 291), ByShape.mark39, ByShape.mark291, ByShape.template403, [
       (EN.Certificate.SharedKeys.v33982,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove417),
       (EN.Certificate.SharedKeys.v36373,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1033)]⟩,
     ⟨(blockIndex 39), (blockIndex 292), ByShape.mark39, ByShape.mark292, ByShape.template403, [
       (EN.Certificate.SharedKeys.v34004,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove417),
       (EN.Certificate.SharedKeys.v36378,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1033)]⟩,
     ⟨(blockIndex 39), (blockIndex 293), ByShape.mark39, ByShape.mark293, ByShape.template403, [
       (EN.Certificate.SharedKeys.v34012,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove417),
       (EN.Certificate.SharedKeys.v36383,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1033)]⟩,
     ⟨(blockIndex 39), (blockIndex 294), ByShape.mark39, ByShape.mark294, ByShape.template403, [
       (EN.Certificate.SharedKeys.v33994,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove417),
       (EN.Certificate.SharedKeys.v36353,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1033)]⟩,
     ⟨(blockIndex 39), (blockIndex 298), ByShape.mark39, ByShape.mark298, ByShape.template403, [
       (EN.Certificate.SharedKeys.v34025,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove417),
       (EN.Certificate.SharedKeys.v36384,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1033)]⟩,
     ⟨(blockIndex 39), (blockIndex 299), ByShape.mark39, ByShape.mark299, ByShape.template403, [
       (EN.Certificate.SharedKeys.v34022,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove417),
       (EN.Certificate.SharedKeys.v36362,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1033)]⟩,
     ⟨(blockIndex 39), (blockIndex 301), ByShape.mark39, ByShape.mark301, ByShape.template403, [
       (EN.Certificate.SharedKeys.v34024,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0003.maskMove417),
       (EN.Certificate.SharedKeys.v36369,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0008.maskMove1033)]⟩,
     ⟨(blockIndex 40), (blockIndex 40), ByShape.mark40, ByShape.mark40, ByShape.template416, [
       (EN.Certificate.SharedKeys.v02557,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 40), (blockIndex 41), ByShape.mark40, ByShape.mark41, ByShape.template417, [
       (EN.Certificate.SharedKeys.v06339,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 40), (blockIndex 42), ByShape.mark40, ByShape.mark42, ByShape.template416, [
       (EN.Certificate.SharedKeys.v02574,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 40), (blockIndex 43), ByShape.mark40, ByShape.mark43, ByShape.template417, [
       (EN.Certificate.SharedKeys.v06353,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 40), (blockIndex 44), ByShape.mark40, ByShape.mark44, ByShape.template416, [
       (EN.Certificate.SharedKeys.v02595,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 40), (blockIndex 45), ByShape.mark40, ByShape.mark45, ByShape.template417, [
       (EN.Certificate.SharedKeys.v06346,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 40), (blockIndex 46), ByShape.mark40, ByShape.mark46, ByShape.template416, [
       (EN.Certificate.SharedKeys.v02570,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 40), (blockIndex 47), ByShape.mark40, ByShape.mark47, ByShape.template417, [
       (EN.Certificate.SharedKeys.v06234,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 40), (blockIndex 48), ByShape.mark40, ByShape.mark48, ByShape.template416, [
       (EN.Certificate.SharedKeys.v02591,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 40), (blockIndex 49), ByShape.mark40, ByShape.mark49, ByShape.template417, [
       (EN.Certificate.SharedKeys.v06360,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 40), (blockIndex 50), ByShape.mark40, ByShape.mark50, ByShape.template416, [
       (EN.Certificate.SharedKeys.v02612,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 40), (blockIndex 51), ByShape.mark40, ByShape.mark51, ByShape.template417, [
       (EN.Certificate.SharedKeys.v06276,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 40), (blockIndex 52), ByShape.mark40, ByShape.mark52, ByShape.template417, [
       (EN.Certificate.SharedKeys.v06311,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 40), (blockIndex 53), ByShape.mark40, ByShape.mark53, ByShape.template418, [
       (EN.Certificate.SharedKeys.v07715,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 40), (blockIndex 54), ByShape.mark40, ByShape.mark54, ByShape.template418, [
       (EN.Certificate.SharedKeys.v07728,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 40), (blockIndex 55), ByShape.mark40, ByShape.mark55, ByShape.template418, [
       (EN.Certificate.SharedKeys.v07721,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 40), (blockIndex 56), ByShape.mark40, ByShape.mark56, ByShape.template418, [
       (EN.Certificate.SharedKeys.v07728,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove10)]⟩,
     ⟨(blockIndex 40), (blockIndex 57), ByShape.mark40, ByShape.mark57, ByShape.template418, [
       (EN.Certificate.SharedKeys.v07734,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 40), (blockIndex 58), ByShape.mark40, ByShape.mark58, ByShape.template418, [
       (EN.Certificate.SharedKeys.v07747,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 40), (blockIndex 59), ByShape.mark40, ByShape.mark59, ByShape.template418, [
       (EN.Certificate.SharedKeys.v07741,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 40), (blockIndex 60), ByShape.mark40, ByShape.mark60, ByShape.template418, [
       (EN.Certificate.SharedKeys.v07741,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove10)]⟩,
     ⟨(blockIndex 40), (blockIndex 61), ByShape.mark40, ByShape.mark61, ByShape.template419, [
       (EN.Certificate.SharedKeys.v09616,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove11)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives5792
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives5824


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 40), (blockIndex 62), ByShape.mark40, ByShape.mark62, ByShape.template419, [
      (EN.Certificate.SharedKeys.v09642,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove11)]⟩,
     ⟨(blockIndex 40), (blockIndex 63), ByShape.mark40, ByShape.mark63, ByShape.template419, [
       (EN.Certificate.SharedKeys.v09649,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove11)]⟩,
     ⟨(blockIndex 40), (blockIndex 64), ByShape.mark40, ByShape.mark64, ByShape.template419, [
       (EN.Certificate.SharedKeys.v09622,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove11)]⟩,
     ⟨(blockIndex 40), (blockIndex 65), ByShape.mark40, ByShape.mark65, ByShape.template419, [
       (EN.Certificate.SharedKeys.v09635,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove11)]⟩,
     ⟨(blockIndex 40), (blockIndex 66), ByShape.mark40, ByShape.mark66, ByShape.template419, [
       (EN.Certificate.SharedKeys.v09628,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove11)]⟩,
     ⟨(blockIndex 40), (blockIndex 67), ByShape.mark40, ByShape.mark67, ByShape.template419, [
       (EN.Certificate.SharedKeys.v09656,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove11)]⟩,
     ⟨(blockIndex 40), (blockIndex 68), ByShape.mark40, ByShape.mark68, ByShape.template419, [
       (EN.Certificate.SharedKeys.v09663,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove11)]⟩,
     ⟨(blockIndex 40), (blockIndex 69), ByShape.mark40, ByShape.mark69, ByShape.template420, [
       (EN.Certificate.SharedKeys.v10415,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 40), (blockIndex 70), ByShape.mark40, ByShape.mark70, ByShape.template420, [
       (EN.Certificate.SharedKeys.v10429,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 40), (blockIndex 71), ByShape.mark40, ByShape.mark71, ByShape.template420, [
       (EN.Certificate.SharedKeys.v10436,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 40), (blockIndex 72), ByShape.mark40, ByShape.mark72, ByShape.template420, [
       (EN.Certificate.SharedKeys.v10422,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 40), (blockIndex 73), ByShape.mark40, ByShape.mark73, ByShape.template420, [
       (EN.Certificate.SharedKeys.v10443,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 40), (blockIndex 74), ByShape.mark40, ByShape.mark74, ByShape.template420, [
       (EN.Certificate.SharedKeys.v10457,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 40), (blockIndex 75), ByShape.mark40, ByShape.mark75, ByShape.template420, [
       (EN.Certificate.SharedKeys.v10450,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 40), (blockIndex 76), ByShape.mark40, ByShape.mark76, ByShape.template420, [
       (EN.Certificate.SharedKeys.v10471,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 40), (blockIndex 77), ByShape.mark40, ByShape.mark77, ByShape.template420, [
       (EN.Certificate.SharedKeys.v10464,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 40), (blockIndex 78), ByShape.mark40, ByShape.mark78, ByShape.template421, [
       (EN.Certificate.SharedKeys.v02558,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 40), (blockIndex 79), ByShape.mark40, ByShape.mark79, ByShape.template422, [
       (EN.Certificate.SharedKeys.v06335,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 40), (blockIndex 80), ByShape.mark40, ByShape.mark80, ByShape.template421, [
       (EN.Certificate.SharedKeys.v02573,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 40), (blockIndex 81), ByShape.mark40, ByShape.mark81, ByShape.template422, [
       (EN.Certificate.SharedKeys.v06230,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 40), (blockIndex 82), ByShape.mark40, ByShape.mark82, ByShape.template421, [
       (EN.Certificate.SharedKeys.v02594,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 40), (blockIndex 83), ByShape.mark40, ByShape.mark83, ByShape.template422, [
       (EN.Certificate.SharedKeys.v06356,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 40), (blockIndex 84), ByShape.mark40, ByShape.mark84, ByShape.template421, [
       (EN.Certificate.SharedKeys.v02573,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 40), (blockIndex 85), ByShape.mark40, ByShape.mark85, ByShape.template422, [
       (EN.Certificate.SharedKeys.v06349,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 40), (blockIndex 86), ByShape.mark40, ByShape.mark86, ByShape.template421, [
       (EN.Certificate.SharedKeys.v02594,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 40), (blockIndex 87), ByShape.mark40, ByShape.mark87, ByShape.template422, [
       (EN.Certificate.SharedKeys.v06342,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 40), (blockIndex 88), ByShape.mark40, ByShape.mark88, ByShape.template421, [
       (EN.Certificate.SharedKeys.v02613,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 40), (blockIndex 89), ByShape.mark40, ByShape.mark89, ByShape.template422, [
       (EN.Certificate.SharedKeys.v06272,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 40), (blockIndex 90), ByShape.mark40, ByShape.mark90, ByShape.template422, [
       (EN.Certificate.SharedKeys.v06307,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 40), (blockIndex 91), ByShape.mark40, ByShape.mark91, ByShape.template423, [
       (EN.Certificate.SharedKeys.v09615,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove15)]⟩,
     ⟨(blockIndex 40), (blockIndex 92), ByShape.mark40, ByShape.mark92, ByShape.template423, [
       (EN.Certificate.SharedKeys.v09621,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove15)]⟩,
     ⟨(blockIndex 40), (blockIndex 93), ByShape.mark40, ByShape.mark93, ByShape.template423, [
       (EN.Certificate.SharedKeys.v09634,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove15)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives5824
end

section
namespace EN.Certificate.ReplayFlagActions.Block344.Representatives5856


open EN.Certificate.ReplayGluingRows.Block344

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 40), (blockIndex 94), ByShape.mark40, ByShape.mark94, ByShape.template423, [
      (EN.Certificate.SharedKeys.v09627,
      EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove15)]⟩,
     ⟨(blockIndex 40), (blockIndex 95), ByShape.mark40, ByShape.mark95, ByShape.template423, [
       (EN.Certificate.SharedKeys.v09641,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove15)]⟩,
     ⟨(blockIndex 40), (blockIndex 96), ByShape.mark40, ByShape.mark96, ByShape.template423, [
       (EN.Certificate.SharedKeys.v09648,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove15)]⟩,
     ⟨(blockIndex 40), (blockIndex 97), ByShape.mark40, ByShape.mark97, ByShape.template423, [
       (EN.Certificate.SharedKeys.v09655,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove15)]⟩,
     ⟨(blockIndex 40), (blockIndex 98), ByShape.mark40, ByShape.mark98, ByShape.template423, [
       (EN.Certificate.SharedKeys.v09662,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove15)]⟩,
     ⟨(blockIndex 40), (blockIndex 99), ByShape.mark40, ByShape.mark99, ByShape.template424, [
       (EN.Certificate.SharedKeys.v07712,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 40), (blockIndex 100), ByShape.mark40, ByShape.mark100, ByShape.template424, [
       (EN.Certificate.SharedKeys.v07731,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 40), (blockIndex 101), ByShape.mark40, ByShape.mark101, ByShape.template424, [
       (EN.Certificate.SharedKeys.v07744,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 40), (blockIndex 102), ByShape.mark40, ByShape.mark102, ByShape.template424, [
       (EN.Certificate.SharedKeys.v07725,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove17)]⟩,
     ⟨(blockIndex 40), (blockIndex 103), ByShape.mark40, ByShape.mark103, ByShape.template424, [
       (EN.Certificate.SharedKeys.v07718,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 40), (blockIndex 104), ByShape.mark40, ByShape.mark104, ByShape.template424, [
       (EN.Certificate.SharedKeys.v07724,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 40), (blockIndex 105), ByShape.mark40, ByShape.mark105, ByShape.template424, [
       (EN.Certificate.SharedKeys.v07738,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove17)]⟩,
     ⟨(blockIndex 40), (blockIndex 106), ByShape.mark40, ByShape.mark106, ByShape.template424, [
       (EN.Certificate.SharedKeys.v07737,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 40), (blockIndex 107), ByShape.mark40, ByShape.mark107, ByShape.template425, [
       (EN.Certificate.SharedKeys.v10413,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 40), (blockIndex 108), ByShape.mark40, ByShape.mark108, ByShape.template425, [
       (EN.Certificate.SharedKeys.v10441,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 40), (blockIndex 109), ByShape.mark40, ByShape.mark109, ByShape.template425, [
       (EN.Certificate.SharedKeys.v10455,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 40), (blockIndex 110), ByShape.mark40, ByShape.mark110, ByShape.template425, [
       (EN.Certificate.SharedKeys.v10448,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 40), (blockIndex 111), ByShape.mark40, ByShape.mark111, ByShape.template425, [
       (EN.Certificate.SharedKeys.v10427,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 40), (blockIndex 112), ByShape.mark40, ByShape.mark112, ByShape.template425, [
       (EN.Certificate.SharedKeys.v10434,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 40), (blockIndex 113), ByShape.mark40, ByShape.mark113, ByShape.template425, [
       (EN.Certificate.SharedKeys.v10420,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 40), (blockIndex 114), ByShape.mark40, ByShape.mark114, ByShape.template425, [
       (EN.Certificate.SharedKeys.v10469,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 40), (blockIndex 115), ByShape.mark40, ByShape.mark115, ByShape.template425, [
       (EN.Certificate.SharedKeys.v10462,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 40), (blockIndex 116), ByShape.mark40, ByShape.mark116, ByShape.template426, [
       (EN.Certificate.SharedKeys.v12519,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 40), (blockIndex 117), ByShape.mark40, ByShape.mark117, ByShape.template426, [
       (EN.Certificate.SharedKeys.v12525,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 40), (blockIndex 118), ByShape.mark40, ByShape.mark118, ByShape.template426, [
       (EN.Certificate.SharedKeys.v12532,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 40), (blockIndex 119), ByShape.mark40, ByShape.mark119, ByShape.template426, [
       (EN.Certificate.SharedKeys.v12524,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 40), (blockIndex 120), ByShape.mark40, ByShape.mark120, ByShape.template426, [
       (EN.Certificate.SharedKeys.v12531,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 40), (blockIndex 121), ByShape.mark40, ByShape.mark121, ByShape.template426, [
       (EN.Certificate.SharedKeys.v12537,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 40), (blockIndex 122), ByShape.mark40, ByShape.mark122, ByShape.template426, [
       (EN.Certificate.SharedKeys.v12542,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 40), (blockIndex 123), ByShape.mark40, ByShape.mark123, ByShape.template426, [
       (EN.Certificate.SharedKeys.v12541,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 40), (blockIndex 124), ByShape.mark40, ByShape.mark124, ByShape.template427, [
       (EN.Certificate.SharedKeys.v12833,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 40), (blockIndex 125), ByShape.mark40, ByShape.mark125, ByShape.template427, [
       (EN.Certificate.SharedKeys.v12840,
       EN.Certificate.ReplayFlagActions.Block344.MaskMoves.Part0000.maskMove24)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block344.Representatives5856
end
end
end
