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
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock345MaskMovesPart.B0001
public import LeanPool.ErdosNesetril.Replay.Keys.P044
public import LeanPool.ErdosNesetril.Replay.Keys.P045
public import LeanPool.ErdosNesetril.Replay.Keys.P055
public import LeanPool.ErdosNesetril.Replay.Keys.P056
public import LeanPool.ErdosNesetril.Replay.Keys.P051
public import LeanPool.ErdosNesetril.Replay.Keys.P006
public import LeanPool.ErdosNesetril.Replay.Keys.P013
public import LeanPool.ErdosNesetril.Replay.Keys.P015
public import LeanPool.ErdosNesetril.Replay.Keys.P019
public import LeanPool.ErdosNesetril.Replay.Keys.P017
public import LeanPool.ErdosNesetril.Replay.Keys.P020
public import LeanPool.ErdosNesetril.Replay.Keys.P021
public import LeanPool.ErdosNesetril.Replay.Keys.P023
public import LeanPool.ErdosNesetril.Replay.Keys.P024
public import LeanPool.ErdosNesetril.Replay.Keys.P025
public import LeanPool.ErdosNesetril.Replay.Keys.P026
public import LeanPool.ErdosNesetril.Replay.Keys.P027
public import LeanPool.ErdosNesetril.Replay.Keys.P028
public import LeanPool.ErdosNesetril.Replay.Keys.P029
public import LeanPool.ErdosNesetril.Replay.Keys.P031
public import LeanPool.ErdosNesetril.Replay.Keys.P032
public import LeanPool.ErdosNesetril.Replay.Keys.P042
public import LeanPool.ErdosNesetril.Replay.Keys.P043
public import LeanPool.ErdosNesetril.Replay.Keys.P046
public import LeanPool.ErdosNesetril.Replay.Keys.P033
public import LeanPool.ErdosNesetril.Replay.Keys.P034
public import LeanPool.ErdosNesetril.Replay.Keys.P047
public import LeanPool.ErdosNesetril.Replay.Keys.P048
public import LeanPool.ErdosNesetril.Replay.Keys.P049
public import LeanPool.ErdosNesetril.Replay.Keys.P039
public import LeanPool.ErdosNesetril.Replay.Keys.P040
public import LeanPool.ErdosNesetril.Replay.Keys.P052
public import LeanPool.ErdosNesetril.Replay.Keys.P037
public import LeanPool.ErdosNesetril.Replay.Keys.P041
public import LeanPool.ErdosNesetril.Replay.Keys.P053
public import LeanPool.ErdosNesetril.Replay.Keys.P054
public import LeanPool.ErdosNesetril.Replay.Keys.P038
public import LeanPool.ErdosNesetril.Replay.Keys.P035
public import LeanPool.ErdosNesetril.Replay.Keys.P036
public import LeanPool.ErdosNesetril.Replay.Keys.P050
public import LeanPool.ErdosNesetril.Replay.Keys.P057
public import LeanPool.ErdosNesetril.Replay.Keys.P058
public import LeanPool.ErdosNesetril.Replay.Keys.P059
public import LeanPool.ErdosNesetril.Replay.Keys.P060

/-! Check a batch of rooted flag data and its contribution to the gluing sum. -/

@[expose] public section

/- ENReplay.Batches.ProofsBlock345.B0117 -/
section
section
section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives6688


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 31), (blockIndex 258), ByShape.mark31, ByShape.mark258, ByShape.template506, [
      (EN.Certificate.SharedKeys.v26185,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove464),
      (EN.Certificate.SharedKeys.v33393,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1118)]⟩,
     ⟨(blockIndex 31), (blockIndex 259), ByShape.mark31, ByShape.mark259, ByShape.template506, [
       (EN.Certificate.SharedKeys.v26180,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove464),
       (EN.Certificate.SharedKeys.v33385,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1118)]⟩,
     ⟨(blockIndex 31), (blockIndex 260), ByShape.mark31, ByShape.mark260, ByShape.template506, [
       (EN.Certificate.SharedKeys.v26172,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove464),
       (EN.Certificate.SharedKeys.v33386,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1118)]⟩,
     ⟨(blockIndex 31), (blockIndex 261), ByShape.mark31, ByShape.mark261, ByShape.template506, [
       (EN.Certificate.SharedKeys.v26184,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove464),
       (EN.Certificate.SharedKeys.v33394,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1118)]⟩,
     ⟨(blockIndex 31), (blockIndex 262), ByShape.mark31, ByShape.mark262, ByShape.template506, [
       (EN.Certificate.SharedKeys.v26183,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove464),
       (EN.Certificate.SharedKeys.v33388,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1118)]⟩,
     ⟨(blockIndex 31), (blockIndex 263), ByShape.mark31, ByShape.mark263, ByShape.template506, [
       (EN.Certificate.SharedKeys.v26187,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove464),
       (EN.Certificate.SharedKeys.v33389,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1118)]⟩,
     ⟨(blockIndex 31), (blockIndex 264), ByShape.mark31, ByShape.mark264, ByShape.template507, [
       (EN.Certificate.SharedKeys.v27015,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove466),
       (EN.Certificate.SharedKeys.v33933,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1121)]⟩,
     ⟨(blockIndex 31), (blockIndex 265), ByShape.mark31, ByShape.mark265, ByShape.template507, [
       (EN.Certificate.SharedKeys.v27026,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove466),
       (EN.Certificate.SharedKeys.v33951,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1121)]⟩,
     ⟨(blockIndex 31), (blockIndex 266), ByShape.mark31, ByShape.mark266, ByShape.template507, [
       (EN.Certificate.SharedKeys.v27025,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove466),
       (EN.Certificate.SharedKeys.v33950,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1121)]⟩,
     ⟨(blockIndex 31), (blockIndex 267), ByShape.mark31, ByShape.mark267, ByShape.template507, [
       (EN.Certificate.SharedKeys.v27027,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove466),
       (EN.Certificate.SharedKeys.v33952,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1121)]⟩,
     ⟨(blockIndex 31), (blockIndex 268), ByShape.mark31, ByShape.mark268, ByShape.template507, [
       (EN.Certificate.SharedKeys.v27024,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove466),
       (EN.Certificate.SharedKeys.v33937,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1122)]⟩,
     ⟨(blockIndex 31), (blockIndex 269), ByShape.mark31, ByShape.mark269, ByShape.template507, [
       (EN.Certificate.SharedKeys.v27021,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove466),
       (EN.Certificate.SharedKeys.v33944,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1121)]⟩,
     ⟨(blockIndex 31), (blockIndex 270), ByShape.mark31, ByShape.mark270, ByShape.template507, [
       (EN.Certificate.SharedKeys.v27022,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove467),
       (EN.Certificate.SharedKeys.v33945,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1121)]⟩,
     ⟨(blockIndex 31), (blockIndex 271), ByShape.mark31, ByShape.mark271, ByShape.template507, [
       (EN.Certificate.SharedKeys.v27030,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove466),
       (EN.Certificate.SharedKeys.v33953,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1121)]⟩,
     ⟨(blockIndex 31), (blockIndex 272), ByShape.mark31, ByShape.mark272, ByShape.template507, [
       (EN.Certificate.SharedKeys.v27028,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove466),
       (EN.Certificate.SharedKeys.v33947,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1121)]⟩,
     ⟨(blockIndex 31), (blockIndex 273), ByShape.mark31, ByShape.mark273, ByShape.template507, [
       (EN.Certificate.SharedKeys.v27029,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove466),
       (EN.Certificate.SharedKeys.v33948,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1121)]⟩,
     ⟨(blockIndex 31), (blockIndex 274), ByShape.mark31, ByShape.mark274, ByShape.template508, [
       (EN.Certificate.SharedKeys.v26319,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove473),
       (EN.Certificate.SharedKeys.v33453,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1129)]⟩,
     ⟨(blockIndex 31), (blockIndex 275), ByShape.mark31, ByShape.mark275, ByShape.template508, [
       (EN.Certificate.SharedKeys.v26350,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove473),
       (EN.Certificate.SharedKeys.v33470,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1129)]⟩,
     ⟨(blockIndex 31), (blockIndex 276), ByShape.mark31, ByShape.mark276, ByShape.template508, [
       (EN.Certificate.SharedKeys.v26348,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove473),
       (EN.Certificate.SharedKeys.v33469,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1129)]⟩,
     ⟨(blockIndex 31), (blockIndex 277), ByShape.mark31, ByShape.mark277, ByShape.template508, [
       (EN.Certificate.SharedKeys.v26349,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove473),
       (EN.Certificate.SharedKeys.v33471,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1129)]⟩,
     ⟨(blockIndex 31), (blockIndex 278), ByShape.mark31, ByShape.mark278, ByShape.template508, [
       (EN.Certificate.SharedKeys.v26346,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove473),
       (EN.Certificate.SharedKeys.v33463,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1129)]⟩,
     ⟨(blockIndex 31), (blockIndex 279), ByShape.mark31, ByShape.mark279, ByShape.template508, [
       (EN.Certificate.SharedKeys.v26338,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove473),
       (EN.Certificate.SharedKeys.v33464,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1129)]⟩,
     ⟨(blockIndex 31), (blockIndex 280), ByShape.mark31, ByShape.mark280, ByShape.template508, [
       (EN.Certificate.SharedKeys.v26329,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove473),
       (EN.Certificate.SharedKeys.v33442,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1129)]⟩,
     ⟨(blockIndex 31), (blockIndex 281), ByShape.mark31, ByShape.mark281, ByShape.template508, [
       (EN.Certificate.SharedKeys.v26352,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove473),
       (EN.Certificate.SharedKeys.v33472,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1129)]⟩,
     ⟨(blockIndex 31), (blockIndex 282), ByShape.mark31, ByShape.mark282, ByShape.template508, [
       (EN.Certificate.SharedKeys.v26351,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove473),
       (EN.Certificate.SharedKeys.v33466,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1129)]⟩,
     ⟨(blockIndex 31), (blockIndex 283), ByShape.mark31, ByShape.mark283, ByShape.template508, [
       (EN.Certificate.SharedKeys.v26353,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove473),
       (EN.Certificate.SharedKeys.v33467,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1129)]⟩,
     ⟨(blockIndex 31), (blockIndex 284), ByShape.mark31, ByShape.mark284, ByShape.template509, [
       (EN.Certificate.SharedKeys.v27120,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove476),
       (EN.Certificate.SharedKeys.v33984,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1132)]⟩,
     ⟨(blockIndex 31), (blockIndex 285), ByShape.mark31, ByShape.mark285, ByShape.template509, [
       (EN.Certificate.SharedKeys.v27146,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove476),
       (EN.Certificate.SharedKeys.v34002,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1132)]⟩,
     ⟨(blockIndex 31), (blockIndex 286), ByShape.mark31, ByShape.mark286, ByShape.template509, [
       (EN.Certificate.SharedKeys.v27145,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove476),
       (EN.Certificate.SharedKeys.v34001,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1132)]⟩,
     ⟨(blockIndex 31), (blockIndex 287), ByShape.mark31, ByShape.mark287, ByShape.template509, [
       (EN.Certificate.SharedKeys.v27147,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove476),
       (EN.Certificate.SharedKeys.v34003,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1132)]⟩,
     ⟨(blockIndex 31), (blockIndex 288), ByShape.mark31, ByShape.mark288, ByShape.template509, [
       (EN.Certificate.SharedKeys.v27144,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove476),
       (EN.Certificate.SharedKeys.v33988,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1133)]⟩,
     ⟨(blockIndex 31), (blockIndex 289), ByShape.mark31, ByShape.mark289, ByShape.template509, [
       (EN.Certificate.SharedKeys.v27141,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove476),
       (EN.Certificate.SharedKeys.v33995,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1132)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives6688
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives6720


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 31), (blockIndex 290), ByShape.mark31, ByShape.mark290, ByShape.template509, [
      (EN.Certificate.SharedKeys.v27142,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove476),
      (EN.Certificate.SharedKeys.v33996,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1132)]⟩,
     ⟨(blockIndex 31), (blockIndex 291), ByShape.mark31, ByShape.mark291, ByShape.template509, [
       (EN.Certificate.SharedKeys.v27131,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove476),
       (EN.Certificate.SharedKeys.v33977,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1132)]⟩,
     ⟨(blockIndex 31), (blockIndex 292), ByShape.mark31, ByShape.mark292, ByShape.template509, [
       (EN.Certificate.SharedKeys.v27150,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove476),
       (EN.Certificate.SharedKeys.v34004,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1132)]⟩,
     ⟨(blockIndex 31), (blockIndex 293), ByShape.mark31, ByShape.mark293, ByShape.template509, [
       (EN.Certificate.SharedKeys.v27148,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove476),
       (EN.Certificate.SharedKeys.v33998,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1132)]⟩,
     ⟨(blockIndex 31), (blockIndex 294), ByShape.mark31, ByShape.mark294, ByShape.template509, [
       (EN.Certificate.SharedKeys.v27149,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove476),
       (EN.Certificate.SharedKeys.v33999,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1132)]⟩,
     ⟨(blockIndex 31), (blockIndex 295), ByShape.mark31, ByShape.mark295, ByShape.template510, [
       (EN.Certificate.SharedKeys.v30520,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove494),
       (EN.Certificate.SharedKeys.v34069,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1158)]⟩,
     ⟨(blockIndex 31), (blockIndex 296), ByShape.mark31, ByShape.mark296, ByShape.template510, [
       (EN.Certificate.SharedKeys.v30533,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove494),
       (EN.Certificate.SharedKeys.v34079,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1158)]⟩,
     ⟨(blockIndex 31), (blockIndex 297), ByShape.mark31, ByShape.mark297, ByShape.template510, [
       (EN.Certificate.SharedKeys.v30534,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove494),
       (EN.Certificate.SharedKeys.v34080,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1158)]⟩,
     ⟨(blockIndex 31), (blockIndex 298), ByShape.mark31, ByShape.mark298, ByShape.template510, [
       (EN.Certificate.SharedKeys.v30535,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove494),
       (EN.Certificate.SharedKeys.v34081,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1158)]⟩,
     ⟨(blockIndex 31), (blockIndex 299), ByShape.mark31, ByShape.mark299, ByShape.template510, [
       (EN.Certificate.SharedKeys.v30530,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove494),
       (EN.Certificate.SharedKeys.v34076,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1158)]⟩,
     ⟨(blockIndex 31), (blockIndex 300), ByShape.mark31, ByShape.mark300, ByShape.template510, [
       (EN.Certificate.SharedKeys.v30531,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove494),
       (EN.Certificate.SharedKeys.v34077,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1158)]⟩,
     ⟨(blockIndex 31), (blockIndex 301), ByShape.mark31, ByShape.mark301, ByShape.template510, [
       (EN.Certificate.SharedKeys.v30539,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove494),
       (EN.Certificate.SharedKeys.v34082,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1158)]⟩,
     ⟨(blockIndex 31), (blockIndex 302), ByShape.mark31, ByShape.mark302, ByShape.template510, [
       (EN.Certificate.SharedKeys.v30536,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove494),
       (EN.Certificate.SharedKeys.v34031,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1158)]⟩,
     ⟨(blockIndex 31), (blockIndex 303), ByShape.mark31, ByShape.mark303, ByShape.template510, [
       (EN.Certificate.SharedKeys.v30537,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove494),
       (EN.Certificate.SharedKeys.v34042,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1158)]⟩,
     ⟨(blockIndex 31), (blockIndex 304), ByShape.mark31, ByShape.mark304, ByShape.template510, [
       (EN.Certificate.SharedKeys.v30538,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove494),
       (EN.Certificate.SharedKeys.v34052,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1158)]⟩,
     ⟨(blockIndex 31), (blockIndex 305), ByShape.mark31, ByShape.mark305, ByShape.template511, [
       (EN.Certificate.SharedKeys.v31018,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove496),
       (EN.Certificate.SharedKeys.v34251,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1161)]⟩,
     ⟨(blockIndex 31), (blockIndex 306), ByShape.mark31, ByShape.mark306, ByShape.template511, [
       (EN.Certificate.SharedKeys.v31033,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove496),
       (EN.Certificate.SharedKeys.v34261,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1161)]⟩,
     ⟨(blockIndex 31), (blockIndex 307), ByShape.mark31, ByShape.mark307, ByShape.template511, [
       (EN.Certificate.SharedKeys.v31034,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove496),
       (EN.Certificate.SharedKeys.v34262,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1161)]⟩,
     ⟨(blockIndex 31), (blockIndex 308), ByShape.mark31, ByShape.mark308, ByShape.template511, [
       (EN.Certificate.SharedKeys.v31035,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove496),
       (EN.Certificate.SharedKeys.v34263,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1161)]⟩,
     ⟨(blockIndex 31), (blockIndex 309), ByShape.mark31, ByShape.mark309, ByShape.template511, [
       (EN.Certificate.SharedKeys.v31032,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove496),
       (EN.Certificate.SharedKeys.v34201,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1161)]⟩,
     ⟨(blockIndex 31), (blockIndex 310), ByShape.mark31, ByShape.mark310, ByShape.template511, [
       (EN.Certificate.SharedKeys.v31029,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove496),
       (EN.Certificate.SharedKeys.v34258,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1161)]⟩,
     ⟨(blockIndex 31), (blockIndex 311), ByShape.mark31, ByShape.mark311, ByShape.template511, [
       (EN.Certificate.SharedKeys.v31030,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove496),
       (EN.Certificate.SharedKeys.v34259,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1161)]⟩,
     ⟨(blockIndex 31), (blockIndex 312), ByShape.mark31, ByShape.mark312, ByShape.template511, [
       (EN.Certificate.SharedKeys.v31039,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove496),
       (EN.Certificate.SharedKeys.v34264,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1161)]⟩,
     ⟨(blockIndex 31), (blockIndex 313), ByShape.mark31, ByShape.mark313, ByShape.template511, [
       (EN.Certificate.SharedKeys.v31036,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove496),
       (EN.Certificate.SharedKeys.v34213,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1161)]⟩,
     ⟨(blockIndex 31), (blockIndex 314), ByShape.mark31, ByShape.mark314, ByShape.template511, [
       (EN.Certificate.SharedKeys.v31037,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove496),
       (EN.Certificate.SharedKeys.v34224,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1161)]⟩,
     ⟨(blockIndex 31), (blockIndex 315), ByShape.mark31, ByShape.mark315, ByShape.template511, [
       (EN.Certificate.SharedKeys.v31038,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove496),
       (EN.Certificate.SharedKeys.v34234,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1161)]⟩,
     ⟨(blockIndex 31), (blockIndex 316), ByShape.mark31, ByShape.mark316, ByShape.template512, [
       (EN.Certificate.SharedKeys.v30587,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove502),
       (EN.Certificate.SharedKeys.v34160,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1172)]⟩,
     ⟨(blockIndex 31), (blockIndex 317), ByShape.mark31, ByShape.mark317, ByShape.template512, [
       (EN.Certificate.SharedKeys.v30600,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove502),
       (EN.Certificate.SharedKeys.v34170,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1172)]⟩,
     ⟨(blockIndex 31), (blockIndex 318), ByShape.mark31, ByShape.mark318, ByShape.template512, [
       (EN.Certificate.SharedKeys.v30601,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove502),
       (EN.Certificate.SharedKeys.v34171,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1172)]⟩,
     ⟨(blockIndex 31), (blockIndex 319), ByShape.mark31, ByShape.mark319, ByShape.template512, [
       (EN.Certificate.SharedKeys.v30602,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove502),
       (EN.Certificate.SharedKeys.v34172,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1172)]⟩,
     ⟨(blockIndex 31), (blockIndex 320), ByShape.mark31, ByShape.mark320, ByShape.template512, [
       (EN.Certificate.SharedKeys.v30597,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove502),
       (EN.Certificate.SharedKeys.v34167,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1172)]⟩,
     ⟨(blockIndex 31), (blockIndex 321), ByShape.mark31, ByShape.mark321, ByShape.template512, [
       (EN.Certificate.SharedKeys.v30598,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove502),
       (EN.Certificate.SharedKeys.v34168,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1172)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives6720
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives6752


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 31), (blockIndex 322), ByShape.mark31, ByShape.mark322, ByShape.template512, [
      (EN.Certificate.SharedKeys.v30587,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove503),
      (EN.Certificate.SharedKeys.v34110,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1172)]⟩,
     ⟨(blockIndex 31), (blockIndex 323), ByShape.mark31, ByShape.mark323, ByShape.template512, [
       (EN.Certificate.SharedKeys.v30603,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove502),
       (EN.Certificate.SharedKeys.v34173,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1172)]⟩,
     ⟨(blockIndex 31), (blockIndex 324), ByShape.mark31, ByShape.mark324, ByShape.template512, [
       (EN.Certificate.SharedKeys.v30600,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove503),
       (EN.Certificate.SharedKeys.v34122,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1172)]⟩,
     ⟨(blockIndex 31), (blockIndex 325), ByShape.mark31, ByShape.mark325, ByShape.template512, [
       (EN.Certificate.SharedKeys.v30601,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove503),
       (EN.Certificate.SharedKeys.v34133,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1172)]⟩,
     ⟨(blockIndex 31), (blockIndex 326), ByShape.mark31, ByShape.mark326, ByShape.template512, [
       (EN.Certificate.SharedKeys.v30602,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove503),
       (EN.Certificate.SharedKeys.v34143,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1172)]⟩,
     ⟨(blockIndex 31), (blockIndex 327), ByShape.mark31, ByShape.mark327, ByShape.template513, [
       (EN.Certificate.SharedKeys.v31097,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove505),
       (EN.Certificate.SharedKeys.v34356,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1177)]⟩,
     ⟨(blockIndex 31), (blockIndex 328), ByShape.mark31, ByShape.mark328, ByShape.template513, [
       (EN.Certificate.SharedKeys.v31112,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove505),
       (EN.Certificate.SharedKeys.v34366,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1177)]⟩,
     ⟨(blockIndex 31), (blockIndex 329), ByShape.mark31, ByShape.mark329, ByShape.template513, [
       (EN.Certificate.SharedKeys.v31113,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove505),
       (EN.Certificate.SharedKeys.v34367,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1177)]⟩,
     ⟨(blockIndex 31), (blockIndex 330), ByShape.mark31, ByShape.mark330, ByShape.template513, [
       (EN.Certificate.SharedKeys.v31114,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove505),
       (EN.Certificate.SharedKeys.v34368,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1177)]⟩,
     ⟨(blockIndex 31), (blockIndex 331), ByShape.mark31, ByShape.mark331, ByShape.template513, [
       (EN.Certificate.SharedKeys.v31111,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove505),
       (EN.Certificate.SharedKeys.v34306,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1177)]⟩,
     ⟨(blockIndex 31), (blockIndex 332), ByShape.mark31, ByShape.mark332, ByShape.template513, [
       (EN.Certificate.SharedKeys.v31108,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove505),
       (EN.Certificate.SharedKeys.v34363,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1177)]⟩,
     ⟨(blockIndex 31), (blockIndex 333), ByShape.mark31, ByShape.mark333, ByShape.template513, [
       (EN.Certificate.SharedKeys.v31109,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove505),
       (EN.Certificate.SharedKeys.v34364,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1177)]⟩,
     ⟨(blockIndex 31), (blockIndex 334), ByShape.mark31, ByShape.mark334, ByShape.template513, [
       (EN.Certificate.SharedKeys.v31097,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove506),
       (EN.Certificate.SharedKeys.v34293,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1177)]⟩,
     ⟨(blockIndex 31), (blockIndex 335), ByShape.mark31, ByShape.mark335, ByShape.template513, [
       (EN.Certificate.SharedKeys.v31115,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove505),
       (EN.Certificate.SharedKeys.v34369,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1177)]⟩,
     ⟨(blockIndex 31), (blockIndex 336), ByShape.mark31, ByShape.mark336, ByShape.template513, [
       (EN.Certificate.SharedKeys.v31112,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove506),
       (EN.Certificate.SharedKeys.v34318,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1177)]⟩,
     ⟨(blockIndex 31), (blockIndex 337), ByShape.mark31, ByShape.mark337, ByShape.template513, [
       (EN.Certificate.SharedKeys.v31113,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove506),
       (EN.Certificate.SharedKeys.v34329,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1177)]⟩,
     ⟨(blockIndex 31), (blockIndex 338), ByShape.mark31, ByShape.mark338, ByShape.template513, [
       (EN.Certificate.SharedKeys.v31114,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove506),
       (EN.Certificate.SharedKeys.v34339,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1177)]⟩,
     ⟨(blockIndex 32), (blockIndex 32), ByShape.mark32, ByShape.mark32, ByShape.template446, [
       (EN.Certificate.SharedKeys.v03069,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 32), (blockIndex 33), ByShape.mark32, ByShape.mark33, ByShape.template447, [
       (EN.Certificate.SharedKeys.v06514,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 32), (blockIndex 34), ByShape.mark32, ByShape.mark34, ByShape.template447, [
       (EN.Certificate.SharedKeys.v06521,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 32), (blockIndex 35), ByShape.mark32, ByShape.mark35, ByShape.template446, [
       (EN.Certificate.SharedKeys.v03083,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 32), (blockIndex 36), ByShape.mark32, ByShape.mark36, ByShape.template447, [
       (EN.Certificate.SharedKeys.v06549,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 32), (blockIndex 37), ByShape.mark32, ByShape.mark37, ByShape.template448, [
       (EN.Certificate.SharedKeys.v07903,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 32), (blockIndex 38), ByShape.mark32, ByShape.mark38, ByShape.template448, [
       (EN.Certificate.SharedKeys.v07941,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 32), (blockIndex 39), ByShape.mark32, ByShape.mark39, ByShape.template448, [
       (EN.Certificate.SharedKeys.v07973,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 32), (blockIndex 40), ByShape.mark32, ByShape.mark40, ByShape.template448, [
       (EN.Certificate.SharedKeys.v08006,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 32), (blockIndex 41), ByShape.mark32, ByShape.mark41, ByShape.template448, [
       (EN.Certificate.SharedKeys.v08013,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove6)]⟩,
     ⟨(blockIndex 32), (blockIndex 42), ByShape.mark32, ByShape.mark42, ByShape.template448, [
       (EN.Certificate.SharedKeys.v08033,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 32), (blockIndex 43), ByShape.mark32, ByShape.mark43, ByShape.template448, [
       (EN.Certificate.SharedKeys.v08046,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 32), (blockIndex 44), ByShape.mark32, ByShape.mark44, ByShape.template448, [
       (EN.Certificate.SharedKeys.v08052,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 32), (blockIndex 45), ByShape.mark32, ByShape.mark45, ByShape.template448, [
       (EN.Certificate.SharedKeys.v08059,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 32), (blockIndex 46), ByShape.mark32, ByShape.mark46, ByShape.template449, [
       (EN.Certificate.SharedKeys.v02895,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives6752
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives6784


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 32), (blockIndex 47), ByShape.mark32, ByShape.mark47, ByShape.template450, [
      (EN.Certificate.SharedKeys.v06610,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove7)]⟩,
     ⟨(blockIndex 32), (blockIndex 48), ByShape.mark32, ByShape.mark48, ByShape.template449, [
       (EN.Certificate.SharedKeys.v02916,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 32), (blockIndex 49), ByShape.mark32, ByShape.mark49, ByShape.template450, [
       (EN.Certificate.SharedKeys.v06456,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove7)]⟩,
     ⟨(blockIndex 32), (blockIndex 50), ByShape.mark32, ByShape.mark50, ByShape.template449, [
       (EN.Certificate.SharedKeys.v02992,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 32), (blockIndex 51), ByShape.mark32, ByShape.mark51, ByShape.template450, [
       (EN.Certificate.SharedKeys.v06645,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove7)]⟩,
     ⟨(blockIndex 32), (blockIndex 52), ByShape.mark32, ByShape.mark52, ByShape.template449, [
       (EN.Certificate.SharedKeys.v03013,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 32), (blockIndex 53), ByShape.mark32, ByShape.mark53, ByShape.template450, [
       (EN.Certificate.SharedKeys.v06631,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove7)]⟩,
     ⟨(blockIndex 32), (blockIndex 54), ByShape.mark32, ByShape.mark54, ByShape.template449, [
       (EN.Certificate.SharedKeys.v03047,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 32), (blockIndex 55), ByShape.mark32, ByShape.mark55, ByShape.template450, [
       (EN.Certificate.SharedKeys.v06505,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove7)]⟩,
     ⟨(blockIndex 32), (blockIndex 56), ByShape.mark32, ByShape.mark56, ByShape.template449, [
       (EN.Certificate.SharedKeys.v03068,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 32), (blockIndex 57), ByShape.mark32, ByShape.mark57, ByShape.template450, [
       (EN.Certificate.SharedKeys.v06652,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove7)]⟩,
     ⟨(blockIndex 32), (blockIndex 58), ByShape.mark32, ByShape.mark58, ByShape.template449, [
       (EN.Certificate.SharedKeys.v03084,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 32), (blockIndex 59), ByShape.mark32, ByShape.mark59, ByShape.template450, [
       (EN.Certificate.SharedKeys.v06547,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove7)]⟩,
     ⟨(blockIndex 32), (blockIndex 60), ByShape.mark32, ByShape.mark60, ByShape.template450, [
       (EN.Certificate.SharedKeys.v06582,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove7)]⟩,
     ⟨(blockIndex 32), (blockIndex 61), ByShape.mark32, ByShape.mark61, ByShape.template451, [
       (EN.Certificate.SharedKeys.v07946,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 32), (blockIndex 62), ByShape.mark32, ByShape.mark62, ByShape.template451, [
       (EN.Certificate.SharedKeys.v07908,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 32), (blockIndex 63), ByShape.mark32, ByShape.mark63, ByShape.template451, [
       (EN.Certificate.SharedKeys.v08019,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 32), (blockIndex 64), ByShape.mark32, ByShape.mark64, ByShape.template451, [
       (EN.Certificate.SharedKeys.v07978,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 32), (blockIndex 65), ByShape.mark32, ByShape.mark65, ByShape.template451, [
       (EN.Certificate.SharedKeys.v08019,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 32), (blockIndex 66), ByShape.mark32, ByShape.mark66, ByShape.template451, [
       (EN.Certificate.SharedKeys.v08038,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 32), (blockIndex 67), ByShape.mark32, ByShape.mark67, ByShape.template451, [
       (EN.Certificate.SharedKeys.v08064,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 32), (blockIndex 68), ByShape.mark32, ByShape.mark68, ByShape.template451, [
       (EN.Certificate.SharedKeys.v08058,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 32), (blockIndex 69), ByShape.mark32, ByShape.mark69, ByShape.template451, [
       (EN.Certificate.SharedKeys.v08058,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 32), (blockIndex 70), ByShape.mark32, ByShape.mark70, ByShape.template452, [
       (EN.Certificate.SharedKeys.v10239,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove12)]⟩,
     ⟨(blockIndex 32), (blockIndex 71), ByShape.mark32, ByShape.mark71, ByShape.template452, [
       (EN.Certificate.SharedKeys.v10244,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 32), (blockIndex 72), ByShape.mark32, ByShape.mark72, ByShape.template452, [
       (EN.Certificate.SharedKeys.v10269,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove10)]⟩,
     ⟨(blockIndex 32), (blockIndex 73), ByShape.mark32, ByShape.mark73, ByShape.template452, [
       (EN.Certificate.SharedKeys.v10274,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove11)]⟩,
     ⟨(blockIndex 32), (blockIndex 74), ByShape.mark32, ByShape.mark74, ByShape.template452, [
       (EN.Certificate.SharedKeys.v10232,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 32), (blockIndex 75), ByShape.mark32, ByShape.mark75, ByShape.template452, [
       (EN.Certificate.SharedKeys.v10253,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove14)]⟩,
     ⟨(blockIndex 32), (blockIndex 76), ByShape.mark32, ByShape.mark76, ByShape.template452, [
       (EN.Certificate.SharedKeys.v10258,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove12)]⟩,
     ⟨(blockIndex 32), (blockIndex 77), ByShape.mark32, ByShape.mark77, ByShape.template452, [
       (EN.Certificate.SharedKeys.v10263,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove15)]⟩,
     ⟨(blockIndex 32), (blockIndex 78), ByShape.mark32, ByShape.mark78, ByShape.template452, [
       (EN.Certificate.SharedKeys.v10270,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove14)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives6784
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives6816


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 32), (blockIndex 79), ByShape.mark32, ByShape.mark79, ByShape.template453, [
      (EN.Certificate.SharedKeys.v10778,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 32), (blockIndex 80), ByShape.mark32, ByShape.mark80, ByShape.template453, [
       (EN.Certificate.SharedKeys.v10791,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove17)]⟩,
     ⟨(blockIndex 32), (blockIndex 81), ByShape.mark32, ByShape.mark81, ByShape.template453, [
       (EN.Certificate.SharedKeys.v10856,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 32), (blockIndex 82), ByShape.mark32, ByShape.mark82, ByShape.template453, [
       (EN.Certificate.SharedKeys.v10869,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove17)]⟩,
     ⟨(blockIndex 32), (blockIndex 83), ByShape.mark32, ByShape.mark83, ByShape.template453, [
       (EN.Certificate.SharedKeys.v10823,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 32), (blockIndex 84), ByShape.mark32, ByShape.mark84, ByShape.template453, [
       (EN.Certificate.SharedKeys.v10889,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 32), (blockIndex 85), ByShape.mark32, ByShape.mark85, ByShape.template453, [
       (EN.Certificate.SharedKeys.v10922,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 32), (blockIndex 86), ByShape.mark32, ByShape.mark86, ByShape.template453, [
       (EN.Certificate.SharedKeys.v10903,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 32), (blockIndex 87), ByShape.mark32, ByShape.mark87, ByShape.template453, [
       (EN.Certificate.SharedKeys.v10927,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove17)]⟩,
     ⟨(blockIndex 32), (blockIndex 88), ByShape.mark32, ByShape.mark88, ByShape.template453, [
       (EN.Certificate.SharedKeys.v10914,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove17)]⟩,
     ⟨(blockIndex 32), (blockIndex 89), ByShape.mark32, ByShape.mark89, ByShape.template454, [
       (EN.Certificate.SharedKeys.v02894,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 32), (blockIndex 90), ByShape.mark32, ByShape.mark90, ByShape.template455, [
       (EN.Certificate.SharedKeys.v08835,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 32), (blockIndex 91), ByShape.mark32, ByShape.mark91, ByShape.template454, [
       (EN.Certificate.SharedKeys.v02910,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 32), (blockIndex 92), ByShape.mark32, ByShape.mark92, ByShape.template455, [
       (EN.Certificate.SharedKeys.v08863,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 32), (blockIndex 93), ByShape.mark32, ByShape.mark93, ByShape.template454, [
       (EN.Certificate.SharedKeys.v02991,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 32), (blockIndex 94), ByShape.mark32, ByShape.mark94, ByShape.template455, [
       (EN.Certificate.SharedKeys.v08709,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 32), (blockIndex 95), ByShape.mark32, ByShape.mark95, ByShape.template454, [
       (EN.Certificate.SharedKeys.v03007,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 32), (blockIndex 96), ByShape.mark32, ByShape.mark96, ByShape.template455, [
       (EN.Certificate.SharedKeys.v08884,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 32), (blockIndex 97), ByShape.mark32, ByShape.mark97, ByShape.template454, [
       (EN.Certificate.SharedKeys.v03046,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 32), (blockIndex 98), ByShape.mark32, ByShape.mark98, ByShape.template455, [
       (EN.Certificate.SharedKeys.v08898,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 32), (blockIndex 99), ByShape.mark32, ByShape.mark99, ByShape.template454, [
       (EN.Certificate.SharedKeys.v03067,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 32), (blockIndex 100), ByShape.mark32, ByShape.mark100, ByShape.template455, [
       (EN.Certificate.SharedKeys.v08905,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 32), (blockIndex 101), ByShape.mark32, ByShape.mark101, ByShape.template454, [
       (EN.Certificate.SharedKeys.v03081,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 32), (blockIndex 102), ByShape.mark32, ByShape.mark102, ByShape.template455, [
       (EN.Certificate.SharedKeys.v08758,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 32), (blockIndex 103), ByShape.mark32, ByShape.mark103, ByShape.template455, [
       (EN.Certificate.SharedKeys.v08800,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 32), (blockIndex 104), ByShape.mark32, ByShape.mark104, ByShape.template456, [
       (EN.Certificate.SharedKeys.v10096,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 32), (blockIndex 105), ByShape.mark32, ByShape.mark105, ByShape.template456, [
       (EN.Certificate.SharedKeys.v10136,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 32), (blockIndex 106), ByShape.mark32, ByShape.mark106, ByShape.template456, [
       (EN.Certificate.SharedKeys.v10109,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 32), (blockIndex 107), ByShape.mark32, ByShape.mark107, ByShape.template456, [
       (EN.Certificate.SharedKeys.v10175,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 32), (blockIndex 108), ByShape.mark32, ByShape.mark108, ByShape.template456, [
       (EN.Certificate.SharedKeys.v10162,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 32), (blockIndex 109), ByShape.mark32, ByShape.mark109, ByShape.template456, [
       (EN.Certificate.SharedKeys.v10190,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 32), (blockIndex 110), ByShape.mark32, ByShape.mark110, ByShape.template456, [
       (EN.Certificate.SharedKeys.v10209,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove19)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives6816
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives6848


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 32), (blockIndex 111), ByShape.mark32, ByShape.mark111, ByShape.template456, [
      (EN.Certificate.SharedKeys.v10201,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 32), (blockIndex 112), ByShape.mark32, ByShape.mark112, ByShape.template456, [
       (EN.Certificate.SharedKeys.v10214,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 32), (blockIndex 113), ByShape.mark32, ByShape.mark113, ByShape.template457, [
       (EN.Certificate.SharedKeys.v10438,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 32), (blockIndex 114), ByShape.mark32, ByShape.mark114, ByShape.template457, [
       (EN.Certificate.SharedKeys.v10599,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 32), (blockIndex 115), ByShape.mark32, ByShape.mark115, ByShape.template457, [
       (EN.Certificate.SharedKeys.v10592,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 32), (blockIndex 116), ByShape.mark32, ByShape.mark116, ByShape.template457, [
       (EN.Certificate.SharedKeys.v10606,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 32), (blockIndex 117), ByShape.mark32, ByShape.mark117, ByShape.template457, [
       (EN.Certificate.SharedKeys.v10494,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 32), (blockIndex 118), ByShape.mark32, ByShape.mark118, ByShape.template457, [
       (EN.Certificate.SharedKeys.v10585,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 32), (blockIndex 119), ByShape.mark32, ByShape.mark119, ByShape.template457, [
       (EN.Certificate.SharedKeys.v10543,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 32), (blockIndex 120), ByShape.mark32, ByShape.mark120, ByShape.template457, [
       (EN.Certificate.SharedKeys.v10613,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 32), (blockIndex 121), ByShape.mark32, ByShape.mark121, ByShape.template457, [
       (EN.Certificate.SharedKeys.v10620,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 32), (blockIndex 122), ByShape.mark32, ByShape.mark122, ByShape.template458, [
       (EN.Certificate.SharedKeys.v11292,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 32), (blockIndex 123), ByShape.mark32, ByShape.mark123, ByShape.template458, [
       (EN.Certificate.SharedKeys.v11379,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 32), (blockIndex 124), ByShape.mark32, ByShape.mark124, ByShape.template458, [
       (EN.Certificate.SharedKeys.v11331,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 32), (blockIndex 125), ByShape.mark32, ByShape.mark125, ByShape.template458, [
       (EN.Certificate.SharedKeys.v11412,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 32), (blockIndex 126), ByShape.mark32, ByShape.mark126, ByShape.template458, [
       (EN.Certificate.SharedKeys.v11379,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove23)]⟩,
     ⟨(blockIndex 32), (blockIndex 127), ByShape.mark32, ByShape.mark127, ByShape.template458, [
       (EN.Certificate.SharedKeys.v11439,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 32), (blockIndex 128), ByShape.mark32, ByShape.mark128, ByShape.template458, [
       (EN.Certificate.SharedKeys.v11459,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 32), (blockIndex 129), ByShape.mark32, ByShape.mark129, ByShape.template458, [
       (EN.Certificate.SharedKeys.v11439,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove23)]⟩,
     ⟨(blockIndex 32), (blockIndex 130), ByShape.mark32, ByShape.mark130, ByShape.template458, [
       (EN.Certificate.SharedKeys.v11466,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 32), (blockIndex 131), ByShape.mark32, ByShape.mark131, ByShape.template458, [
       (EN.Certificate.SharedKeys.v11466,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove23)]⟩,
     ⟨(blockIndex 32), (blockIndex 132), ByShape.mark32, ByShape.mark132, ByShape.template459, [
       (EN.Certificate.SharedKeys.v12626,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 32), (blockIndex 133), ByShape.mark32, ByShape.mark133, ByShape.template459, [
       (EN.Certificate.SharedKeys.v12669,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 32), (blockIndex 134), ByShape.mark32, ByShape.mark134, ByShape.template459, [
       (EN.Certificate.SharedKeys.v12694,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 32), (blockIndex 135), ByShape.mark32, ByShape.mark135, ByShape.template459, [
       (EN.Certificate.SharedKeys.v12722,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 32), (blockIndex 136), ByShape.mark32, ByShape.mark136, ByShape.template459, [
       (EN.Certificate.SharedKeys.v12706,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove25)]⟩,
     ⟨(blockIndex 32), (blockIndex 137), ByShape.mark32, ByShape.mark137, ByShape.template459, [
       (EN.Certificate.SharedKeys.v12740,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove24)]⟩,
     ⟨(blockIndex 32), (blockIndex 138), ByShape.mark32, ByShape.mark138, ByShape.template459, [
       (EN.Certificate.SharedKeys.v12642,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove25)]⟩,
     ⟨(blockIndex 32), (blockIndex 139), ByShape.mark32, ByShape.mark139, ByShape.template459, [
       (EN.Certificate.SharedKeys.v12731,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove25)]⟩,
     ⟨(blockIndex 32), (blockIndex 140), ByShape.mark32, ByShape.mark140, ByShape.template459, [
       (EN.Certificate.SharedKeys.v12744,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove25)]⟩,
     ⟨(blockIndex 32), (blockIndex 141), ByShape.mark32, ByShape.mark141, ByShape.template460, [
       (EN.Certificate.SharedKeys.v13174,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 32), (blockIndex 142), ByShape.mark32, ByShape.mark142, ByShape.template460, [
       (EN.Certificate.SharedKeys.v13218,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove26)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives6848
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives6880


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 32), (blockIndex 143), ByShape.mark32, ByShape.mark143, ByShape.template460, [
      (EN.Certificate.SharedKeys.v13265,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 32), (blockIndex 144), ByShape.mark32, ByShape.mark144, ByShape.template460, [
       (EN.Certificate.SharedKeys.v13304,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 32), (blockIndex 145), ByShape.mark32, ByShape.mark145, ByShape.template460, [
       (EN.Certificate.SharedKeys.v13265,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove27)]⟩,
     ⟨(blockIndex 32), (blockIndex 146), ByShape.mark32, ByShape.mark146, ByShape.template460, [
       (EN.Certificate.SharedKeys.v13329,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 32), (blockIndex 147), ByShape.mark32, ByShape.mark147, ByShape.template460, [
       (EN.Certificate.SharedKeys.v13348,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 32), (blockIndex 148), ByShape.mark32, ByShape.mark148, ByShape.template460, [
       (EN.Certificate.SharedKeys.v13355,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 32), (blockIndex 149), ByShape.mark32, ByShape.mark149, ByShape.template460, [
       (EN.Certificate.SharedKeys.v13355,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove27)]⟩,
     ⟨(blockIndex 32), (blockIndex 150), ByShape.mark32, ByShape.mark150, ByShape.template460, [
       (EN.Certificate.SharedKeys.v13361,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 32), (blockIndex 151), ByShape.mark32, ByShape.mark151, ByShape.template461, [
       (EN.Certificate.SharedKeys.v13648,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove29)]⟩,
     ⟨(blockIndex 32), (blockIndex 152), ByShape.mark32, ByShape.mark152, ByShape.template461, [
       (EN.Certificate.SharedKeys.v13699,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 32), (blockIndex 153), ByShape.mark32, ByShape.mark153, ByShape.template461, [
       (EN.Certificate.SharedKeys.v13746,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 32), (blockIndex 154), ByShape.mark32, ByShape.mark154, ByShape.template461, [
       (EN.Certificate.SharedKeys.v13780,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 32), (blockIndex 155), ByShape.mark32, ByShape.mark155, ByShape.template461, [
       (EN.Certificate.SharedKeys.v13681,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove29)]⟩,
     ⟨(blockIndex 32), (blockIndex 156), ByShape.mark32, ByShape.mark156, ByShape.template461, [
       (EN.Certificate.SharedKeys.v13775,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove29)]⟩,
     ⟨(blockIndex 32), (blockIndex 157), ByShape.mark32, ByShape.mark157, ByShape.template461, [
       (EN.Certificate.SharedKeys.v13735,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove29)]⟩,
     ⟨(blockIndex 32), (blockIndex 158), ByShape.mark32, ByShape.mark158, ByShape.template461, [
       (EN.Certificate.SharedKeys.v13787,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove29)]⟩,
     ⟨(blockIndex 32), (blockIndex 159), ByShape.mark32, ByShape.mark159, ByShape.template461, [
       (EN.Certificate.SharedKeys.v13794,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove29)]⟩,
     ⟨(blockIndex 32), (blockIndex 160), ByShape.mark32, ByShape.mark160, ByShape.template461, [
       (EN.Certificate.SharedKeys.v13801,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove29)]⟩,
     ⟨(blockIndex 32), (blockIndex 161), ByShape.mark32, ByShape.mark161, ByShape.template462, [
       (EN.Certificate.SharedKeys.v14087,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 32), (blockIndex 162), ByShape.mark32, ByShape.mark162, ByShape.template462, [
       (EN.Certificate.SharedKeys.v14148,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 32), (blockIndex 163), ByShape.mark32, ByShape.mark163, ByShape.template462, [
       (EN.Certificate.SharedKeys.v14194,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 32), (blockIndex 164), ByShape.mark32, ByShape.mark164, ByShape.template462, [
       (EN.Certificate.SharedKeys.v14226,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 32), (blockIndex 165), ByShape.mark32, ByShape.mark165, ByShape.template462, [
       (EN.Certificate.SharedKeys.v14148,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove31)]⟩,
     ⟨(blockIndex 32), (blockIndex 166), ByShape.mark32, ByShape.mark166, ByShape.template462, [
       (EN.Certificate.SharedKeys.v14259,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 32), (blockIndex 167), ByShape.mark32, ByShape.mark167, ByShape.template462, [
       (EN.Certificate.SharedKeys.v14286,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 32), (blockIndex 168), ByShape.mark32, ByShape.mark168, ByShape.template462, [
       (EN.Certificate.SharedKeys.v14259,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove31)]⟩,
     ⟨(blockIndex 32), (blockIndex 169), ByShape.mark32, ByShape.mark169, ByShape.template462, [
       (EN.Certificate.SharedKeys.v14299,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 32), (blockIndex 170), ByShape.mark32, ByShape.mark170, ByShape.template462, [
       (EN.Certificate.SharedKeys.v14292,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 32), (blockIndex 171), ByShape.mark32, ByShape.mark171, ByShape.template462, [
       (EN.Certificate.SharedKeys.v14299,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove31)]⟩,
     ⟨(blockIndex 32), (blockIndex 172), ByShape.mark32, ByShape.mark172, ByShape.template463, [
       (EN.Certificate.SharedKeys.v02893,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 32), (blockIndex 173), ByShape.mark32, ByShape.mark173, ByShape.template464, [
       (EN.Certificate.SharedKeys.v08736,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 32), (blockIndex 174), ByShape.mark32, ByShape.mark174, ByShape.template463, [
       (EN.Certificate.SharedKeys.v02911,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives6880
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives6912


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 32), (blockIndex 175), ByShape.mark32, ByShape.mark175, ByShape.template464, [
      (EN.Certificate.SharedKeys.v08729,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 32), (blockIndex 176), ByShape.mark32, ByShape.mark176, ByShape.template463, [
       (EN.Certificate.SharedKeys.v02990,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 32), (blockIndex 177), ByShape.mark32, ByShape.mark177, ByShape.template464, [
       (EN.Certificate.SharedKeys.v08743,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 32), (blockIndex 178), ByShape.mark32, ByShape.mark178, ByShape.template463, [
       (EN.Certificate.SharedKeys.v03008,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 32), (blockIndex 179), ByShape.mark32, ByShape.mark179, ByShape.template464, [
       (EN.Certificate.SharedKeys.v08666,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 32), (blockIndex 180), ByShape.mark32, ByShape.mark180, ByShape.template463, [
       (EN.Certificate.SharedKeys.v03045,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 32), (blockIndex 181), ByShape.mark32, ByShape.mark181, ByShape.template464, [
       (EN.Certificate.SharedKeys.v08750,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 32), (blockIndex 182), ByShape.mark32, ByShape.mark182, ByShape.template463, [
       (EN.Certificate.SharedKeys.v03066,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 32), (blockIndex 183), ByShape.mark32, ByShape.mark183, ByShape.template464, [
       (EN.Certificate.SharedKeys.v08715,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 32), (blockIndex 184), ByShape.mark32, ByShape.mark184, ByShape.template463, [
       (EN.Certificate.SharedKeys.v03082,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 32), (blockIndex 185), ByShape.mark32, ByShape.mark185, ByShape.template464, [
       (EN.Certificate.SharedKeys.v08757,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 32), (blockIndex 186), ByShape.mark32, ByShape.mark186, ByShape.template464, [
       (EN.Certificate.SharedKeys.v08722,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 32), (blockIndex 187), ByShape.mark32, ByShape.mark187, ByShape.template465, [
       (EN.Certificate.SharedKeys.v10127,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove34)]⟩,
     ⟨(blockIndex 32), (blockIndex 188), ByShape.mark32, ByShape.mark188, ByShape.template465, [
       (EN.Certificate.SharedKeys.v10101,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove33)]⟩,
     ⟨(blockIndex 32), (blockIndex 189), ByShape.mark32, ByShape.mark189, ByShape.template465, [
       (EN.Certificate.SharedKeys.v10153,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove34)]⟩,
     ⟨(blockIndex 32), (blockIndex 190), ByShape.mark32, ByShape.mark190, ByShape.template465, [
       (EN.Certificate.SharedKeys.v10087,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove34)]⟩,
     ⟨(blockIndex 32), (blockIndex 191), ByShape.mark32, ByShape.mark191, ByShape.template465, [
       (EN.Certificate.SharedKeys.v10167,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove33)]⟩,
     ⟨(blockIndex 32), (blockIndex 192), ByShape.mark32, ByShape.mark192, ByShape.template465, [
       (EN.Certificate.SharedKeys.v10194,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove33)]⟩,
     ⟨(blockIndex 32), (blockIndex 193), ByShape.mark32, ByShape.mark193, ByShape.template465, [
       (EN.Certificate.SharedKeys.v10181,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove34)]⟩,
     ⟨(blockIndex 32), (blockIndex 194), ByShape.mark32, ByShape.mark194, ByShape.template465, [
       (EN.Certificate.SharedKeys.v10200,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove34)]⟩,
     ⟨(blockIndex 32), (blockIndex 195), ByShape.mark32, ByShape.mark195, ByShape.template465, [
       (EN.Certificate.SharedKeys.v10188,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove34)]⟩,
     ⟨(blockIndex 32), (blockIndex 196), ByShape.mark32, ByShape.mark196, ByShape.template466, [
       (EN.Certificate.SharedKeys.v12599,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 32), (blockIndex 197), ByShape.mark32, ByShape.mark197, ByShape.template466, [
       (EN.Certificate.SharedKeys.v12631,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove35)]⟩,
     ⟨(blockIndex 32), (blockIndex 198), ByShape.mark32, ByShape.mark198, ByShape.template466, [
       (EN.Certificate.SharedKeys.v12638,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 32), (blockIndex 199), ByShape.mark32, ByShape.mark199, ByShape.template466, [
       (EN.Certificate.SharedKeys.v12620,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 32), (blockIndex 200), ByShape.mark32, ByShape.mark200, ByShape.template466, [
       (EN.Certificate.SharedKeys.v12606,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 32), (blockIndex 201), ByShape.mark32, ByShape.mark201, ByShape.template466, [
       (EN.Certificate.SharedKeys.v12592,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 32), (blockIndex 202), ByShape.mark32, ByShape.mark202, ByShape.template466, [
       (EN.Certificate.SharedKeys.v12613,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 32), (blockIndex 203), ByShape.mark32, ByShape.mark203, ByShape.template466, [
       (EN.Certificate.SharedKeys.v12645,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 32), (blockIndex 204), ByShape.mark32, ByShape.mark204, ByShape.template466, [
       (EN.Certificate.SharedKeys.v12627,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 32), (blockIndex 205), ByShape.mark32, ByShape.mark205, ByShape.template467, [
       (EN.Certificate.SharedKeys.v13224,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 32), (blockIndex 206), ByShape.mark32, ByShape.mark206, ByShape.template467, [
       (EN.Certificate.SharedKeys.v13180,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove37)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives6912
end
end

section
section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives6944


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 32), (blockIndex 207), ByShape.mark32, ByShape.mark207, ByShape.template467, [
      (EN.Certificate.SharedKeys.v13310,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 32), (blockIndex 208), ByShape.mark32, ByShape.mark208, ByShape.template467, [
       (EN.Certificate.SharedKeys.v13271,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 32), (blockIndex 209), ByShape.mark32, ByShape.mark209, ByShape.template467, [
       (EN.Certificate.SharedKeys.v13278,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove38)]⟩,
     ⟨(blockIndex 32), (blockIndex 210), ByShape.mark32, ByShape.mark210, ByShape.template467, [
       (EN.Certificate.SharedKeys.v13335,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 32), (blockIndex 211), ByShape.mark32, ByShape.mark211, ByShape.template467, [
       (EN.Certificate.SharedKeys.v13367,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 32), (blockIndex 212), ByShape.mark32, ByShape.mark212, ByShape.template467, [
       (EN.Certificate.SharedKeys.v13373,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 32), (blockIndex 213), ByShape.mark32, ByShape.mark213, ByShape.template467, [
       (EN.Certificate.SharedKeys.v13354,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 32), (blockIndex 214), ByShape.mark32, ByShape.mark214, ByShape.template467, [
       (EN.Certificate.SharedKeys.v13380,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 32), (blockIndex 215), ByShape.mark32, ByShape.mark215, ByShape.template468, [
       (EN.Certificate.SharedKeys.v10673,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 32), (blockIndex 216), ByShape.mark32, ByShape.mark216, ByShape.template468, [
       (EN.Certificate.SharedKeys.v10463,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 32), (blockIndex 217), ByShape.mark32, ByShape.mark217, ByShape.template468, [
       (EN.Certificate.SharedKeys.v10694,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 32), (blockIndex 218), ByShape.mark32, ByShape.mark218, ByShape.template468, [
       (EN.Certificate.SharedKeys.v10645,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 32), (blockIndex 219), ByShape.mark32, ByShape.mark219, ByShape.template468, [
       (EN.Certificate.SharedKeys.v10519,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 32), (blockIndex 220), ByShape.mark32, ByShape.mark220, ByShape.template468, [
       (EN.Certificate.SharedKeys.v10708,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 32), (blockIndex 221), ByShape.mark32, ByShape.mark221, ByShape.template468, [
       (EN.Certificate.SharedKeys.v10610,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 32), (blockIndex 222), ByShape.mark32, ByShape.mark222, ByShape.template468, [
       (EN.Certificate.SharedKeys.v10568,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 32), (blockIndex 223), ByShape.mark32, ByShape.mark223, ByShape.template468, [
       (EN.Certificate.SharedKeys.v10715,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 32), (blockIndex 224), ByShape.mark32, ByShape.mark224, ByShape.template469, [
       (EN.Certificate.SharedKeys.v11384,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 32), (blockIndex 225), ByShape.mark32, ByShape.mark225, ByShape.template469, [
       (EN.Certificate.SharedKeys.v11297,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 32), (blockIndex 226), ByShape.mark32, ByShape.mark226, ByShape.template469, [
       (EN.Certificate.SharedKeys.v11417,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 32), (blockIndex 227), ByShape.mark32, ByShape.mark227, ByShape.template469, [
       (EN.Certificate.SharedKeys.v11336,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 32), (blockIndex 228), ByShape.mark32, ByShape.mark228, ByShape.template469, [
       (EN.Certificate.SharedKeys.v11390,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove41)]⟩,
     ⟨(blockIndex 32), (blockIndex 229), ByShape.mark32, ByShape.mark229, ByShape.template469, [
       (EN.Certificate.SharedKeys.v11444,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 32), (blockIndex 230), ByShape.mark32, ByShape.mark230, ByShape.template469, [
       (EN.Certificate.SharedKeys.v11471,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 32), (blockIndex 231), ByShape.mark32, ByShape.mark231, ByShape.template469, [
       (EN.Certificate.SharedKeys.v11464,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 32), (blockIndex 232), ByShape.mark32, ByShape.mark232, ByShape.template469, [
       (EN.Certificate.SharedKeys.v11450,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove41)]⟩,
     ⟨(blockIndex 32), (blockIndex 233), ByShape.mark32, ByShape.mark233, ByShape.template469, [
       (EN.Certificate.SharedKeys.v11477,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove41)]⟩,
     ⟨(blockIndex 32), (blockIndex 234), ByShape.mark32, ByShape.mark234, ByShape.template470, [
       (EN.Certificate.SharedKeys.v13712,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 32), (blockIndex 235), ByShape.mark32, ByShape.mark235, ByShape.template470, [
       (EN.Certificate.SharedKeys.v13653,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove43)]⟩,
     ⟨(blockIndex 32), (blockIndex 236), ByShape.mark32, ByShape.mark236, ByShape.template470, [
       (EN.Certificate.SharedKeys.v13792,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 32), (blockIndex 237), ByShape.mark32, ByShape.mark237, ByShape.template470, [
       (EN.Certificate.SharedKeys.v13759,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 32), (blockIndex 238), ByShape.mark32, ByShape.mark238, ByShape.template470, [
       (EN.Certificate.SharedKeys.v13705,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove43)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives6944
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives6976


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 32), (blockIndex 239), ByShape.mark32, ByShape.mark239, ByShape.template470, [
      (EN.Certificate.SharedKeys.v13806,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove43)]⟩,
     ⟨(blockIndex 32), (blockIndex 240), ByShape.mark32, ByShape.mark240, ByShape.template470, [
       (EN.Certificate.SharedKeys.v13812,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 32), (blockIndex 241), ByShape.mark32, ByShape.mark241, ByShape.template470, [
       (EN.Certificate.SharedKeys.v13785,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove43)]⟩,
     ⟨(blockIndex 32), (blockIndex 242), ByShape.mark32, ByShape.mark242, ByShape.template470, [
       (EN.Certificate.SharedKeys.v13752,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove43)]⟩,
     ⟨(blockIndex 32), (blockIndex 243), ByShape.mark32, ByShape.mark243, ByShape.template470, [
       (EN.Certificate.SharedKeys.v13818,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove43)]⟩,
     ⟨(blockIndex 32), (blockIndex 244), ByShape.mark32, ByShape.mark244, ByShape.template471, [
       (EN.Certificate.SharedKeys.v14161,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 32), (blockIndex 245), ByShape.mark32, ByShape.mark245, ByShape.template471, [
       (EN.Certificate.SharedKeys.v14099,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 32), (blockIndex 246), ByShape.mark32, ByShape.mark246, ByShape.template471, [
       (EN.Certificate.SharedKeys.v14238,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 32), (blockIndex 247), ByShape.mark32, ByShape.mark247, ByShape.template471, [
       (EN.Certificate.SharedKeys.v14206,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 32), (blockIndex 248), ByShape.mark32, ByShape.mark248, ByShape.template471, [
       (EN.Certificate.SharedKeys.v14167,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove45)]⟩,
     ⟨(blockIndex 32), (blockIndex 249), ByShape.mark32, ByShape.mark249, ByShape.template471, [
       (EN.Certificate.SharedKeys.v14272,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 32), (blockIndex 250), ByShape.mark32, ByShape.mark250, ByShape.template471, [
       (EN.Certificate.SharedKeys.v14318,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 32), (blockIndex 251), ByShape.mark32, ByShape.mark251, ByShape.template471, [
       (EN.Certificate.SharedKeys.v14311,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 32), (blockIndex 252), ByShape.mark32, ByShape.mark252, ByShape.template471, [
       (EN.Certificate.SharedKeys.v14298,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 32), (blockIndex 253), ByShape.mark32, ByShape.mark253, ByShape.template471, [
       (EN.Certificate.SharedKeys.v14278,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove45)]⟩,
     ⟨(blockIndex 32), (blockIndex 254), ByShape.mark32, ByShape.mark254, ByShape.template471, [
       (EN.Certificate.SharedKeys.v14324,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove45)]⟩,
     ⟨(blockIndex 32), (blockIndex 255), ByShape.mark32, ByShape.mark255, ByShape.template472, [
       (EN.Certificate.SharedKeys.v13554,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 32), (blockIndex 256), ByShape.mark32, ByShape.mark256, ByShape.template472, [
       (EN.Certificate.SharedKeys.v13547,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 32), (blockIndex 257), ByShape.mark32, ByShape.mark257, ByShape.template472, [
       (EN.Certificate.SharedKeys.v13487,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove46)]⟩,
     ⟨(blockIndex 32), (blockIndex 258), ByShape.mark32, ByShape.mark258, ByShape.template472, [
       (EN.Certificate.SharedKeys.v13467,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 32), (blockIndex 259), ByShape.mark32, ByShape.mark259, ByShape.template472, [
       (EN.Certificate.SharedKeys.v13561,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 32), (blockIndex 260), ByShape.mark32, ByShape.mark260, ByShape.template472, [
       (EN.Certificate.SharedKeys.v13521,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 32), (blockIndex 261), ByShape.mark32, ByShape.mark261, ByShape.template472, [
       (EN.Certificate.SharedKeys.v13535,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 32), (blockIndex 262), ByShape.mark32, ByShape.mark262, ByShape.template472, [
       (EN.Certificate.SharedKeys.v13540,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 32), (blockIndex 263), ByShape.mark32, ByShape.mark263, ByShape.template472, [
       (EN.Certificate.SharedKeys.v13528,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove47)]⟩,
     ⟨(blockIndex 32), (blockIndex 264), ByShape.mark32, ByShape.mark264, ByShape.template473, [
       (EN.Certificate.SharedKeys.v14620,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove49)]⟩,
     ⟨(blockIndex 32), (blockIndex 265), ByShape.mark32, ByShape.mark265, ByShape.template473, [
       (EN.Certificate.SharedKeys.v14628,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove56)]⟩,
     ⟨(blockIndex 32), (blockIndex 266), ByShape.mark32, ByShape.mark266, ByShape.template473, [
       (EN.Certificate.SharedKeys.v14624,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove53)]⟩,
     ⟨(blockIndex 32), (blockIndex 267), ByShape.mark32, ByShape.mark267, ByShape.template473, [
       (EN.Certificate.SharedKeys.v14617,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove55)]⟩,
     ⟨(blockIndex 32), (blockIndex 268), ByShape.mark32, ByShape.mark268, ByShape.template473, [
       (EN.Certificate.SharedKeys.v14631,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove50)]⟩,
     ⟨(blockIndex 32), (blockIndex 269), ByShape.mark32, ByShape.mark269, ByShape.template473, [
       (EN.Certificate.SharedKeys.v14642,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove49)]⟩,
     ⟨(blockIndex 32), (blockIndex 270), ByShape.mark32, ByShape.mark270, ByShape.template473, [
       (EN.Certificate.SharedKeys.v14636,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove55)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives6976
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives7008


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 32), (blockIndex 271), ByShape.mark32, ByShape.mark271, ByShape.template473, [
      (EN.Certificate.SharedKeys.v14646,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove55)]⟩,
     ⟨(blockIndex 32), (blockIndex 272), ByShape.mark32, ByShape.mark272, ByShape.template473, [
       (EN.Certificate.SharedKeys.v14647,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove51)]⟩,
     ⟨(blockIndex 32), (blockIndex 273), ByShape.mark32, ByShape.mark273, ByShape.template473, [
       (EN.Certificate.SharedKeys.v14640,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove57)]⟩,
     ⟨(blockIndex 32), (blockIndex 274), ByShape.mark32, ByShape.mark274, ByShape.template474, [
       (EN.Certificate.SharedKeys.v14701,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove59)]⟩,
     ⟨(blockIndex 32), (blockIndex 275), ByShape.mark32, ByShape.mark275, ByShape.template474, [
       (EN.Certificate.SharedKeys.v14804,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove58)]⟩,
     ⟨(blockIndex 32), (blockIndex 276), ByShape.mark32, ByShape.mark276, ByShape.template474, [
       (EN.Certificate.SharedKeys.v14757,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove58)]⟩,
     ⟨(blockIndex 32), (blockIndex 277), ByShape.mark32, ByShape.mark277, ByShape.template474, [
       (EN.Certificate.SharedKeys.v14800,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove59)]⟩,
     ⟨(blockIndex 32), (blockIndex 278), ByShape.mark32, ByShape.mark278, ByShape.template474, [
       (EN.Certificate.SharedKeys.v14793,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove59)]⟩,
     ⟨(blockIndex 32), (blockIndex 279), ByShape.mark32, ByShape.mark279, ByShape.template474, [
       (EN.Certificate.SharedKeys.v14786,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove59)]⟩,
     ⟨(blockIndex 32), (blockIndex 280), ByShape.mark32, ByShape.mark280, ByShape.template474, [
       (EN.Certificate.SharedKeys.v14733,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove59)]⟩,
     ⟨(blockIndex 32), (blockIndex 281), ByShape.mark32, ByShape.mark281, ByShape.template474, [
       (EN.Certificate.SharedKeys.v14818,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove59)]⟩,
     ⟨(blockIndex 32), (blockIndex 282), ByShape.mark32, ByShape.mark282, ByShape.template474, [
       (EN.Certificate.SharedKeys.v14811,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove59)]⟩,
     ⟨(blockIndex 32), (blockIndex 283), ByShape.mark32, ByShape.mark283, ByShape.template474, [
       (EN.Certificate.SharedKeys.v14825,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove59)]⟩,
     ⟨(blockIndex 32), (blockIndex 284), ByShape.mark32, ByShape.mark284, ByShape.template475, [
       (EN.Certificate.SharedKeys.v14932,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 32), (blockIndex 285), ByShape.mark32, ByShape.mark285, ByShape.template475, [
       (EN.Certificate.SharedKeys.v15006,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove61)]⟩,
     ⟨(blockIndex 32), (blockIndex 286), ByShape.mark32, ByShape.mark286, ByShape.template475, [
       (EN.Certificate.SharedKeys.v14993,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 32), (blockIndex 287), ByShape.mark32, ByShape.mark287, ByShape.template475, [
       (EN.Certificate.SharedKeys.v15038,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 32), (blockIndex 288), ByShape.mark32, ByShape.mark288, ByShape.template475, [
       (EN.Certificate.SharedKeys.v14945,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove61)]⟩,
     ⟨(blockIndex 32), (blockIndex 289), ByShape.mark32, ByShape.mark289, ByShape.template475, [
       (EN.Certificate.SharedKeys.v15081,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 32), (blockIndex 290), ByShape.mark32, ByShape.mark290, ByShape.template475, [
       (EN.Certificate.SharedKeys.v15107,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 32), (blockIndex 291), ByShape.mark32, ByShape.mark291, ByShape.template475, [
       (EN.Certificate.SharedKeys.v15062,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 32), (blockIndex 292), ByShape.mark32, ByShape.mark292, ByShape.template475, [
       (EN.Certificate.SharedKeys.v15119,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove60)]⟩,
     ⟨(blockIndex 32), (blockIndex 293), ByShape.mark32, ByShape.mark293, ByShape.template475, [
       (EN.Certificate.SharedKeys.v15092,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove61)]⟩,
     ⟨(blockIndex 32), (blockIndex 294), ByShape.mark32, ByShape.mark294, ByShape.template475, [
       (EN.Certificate.SharedKeys.v15112,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove61)]⟩,
     ⟨(blockIndex 32), (blockIndex 295), ByShape.mark32, ByShape.mark295, ByShape.template476, [
       (EN.Certificate.SharedKeys.v14821,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove62)]⟩,
     ⟨(blockIndex 32), (blockIndex 296), ByShape.mark32, ByShape.mark296, ByShape.template476, [
       (EN.Certificate.SharedKeys.v14714,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove63)]⟩,
     ⟨(blockIndex 32), (blockIndex 297), ByShape.mark32, ByShape.mark297, ByShape.template476, [
       (EN.Certificate.SharedKeys.v14853,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove62)]⟩,
     ⟨(blockIndex 32), (blockIndex 298), ByShape.mark32, ByShape.mark298, ByShape.template476, [
       (EN.Certificate.SharedKeys.v14775,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove62)]⟩,
     ⟨(blockIndex 32), (blockIndex 299), ByShape.mark32, ByShape.mark299, ByShape.template476, [
       (EN.Certificate.SharedKeys.v14845,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove63)]⟩,
     ⟨(blockIndex 32), (blockIndex 300), ByShape.mark32, ByShape.mark300, ByShape.template476, [
       (EN.Certificate.SharedKeys.v14870,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove63)]⟩,
     ⟨(blockIndex 32), (blockIndex 301), ByShape.mark32, ByShape.mark301, ByShape.template476, [
       (EN.Certificate.SharedKeys.v14813,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove63)]⟩,
     ⟨(blockIndex 32), (blockIndex 302), ByShape.mark32, ByShape.mark302, ByShape.template476, [
       (EN.Certificate.SharedKeys.v14767,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove63)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives7008
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives7040


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 32), (blockIndex 303), ByShape.mark32, ByShape.mark303, ByShape.template476, [
      (EN.Certificate.SharedKeys.v14877,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove63)]⟩,
     ⟨(blockIndex 32), (blockIndex 304), ByShape.mark32, ByShape.mark304, ByShape.template476, [
       (EN.Certificate.SharedKeys.v14863,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove63)]⟩,
     ⟨(blockIndex 32), (blockIndex 305), ByShape.mark32, ByShape.mark305, ByShape.template477, [
       (EN.Certificate.SharedKeys.v15012,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove64)]⟩,
     ⟨(blockIndex 32), (blockIndex 306), ByShape.mark32, ByShape.mark306, ByShape.template477, [
       (EN.Certificate.SharedKeys.v14950,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 32), (blockIndex 307), ByShape.mark32, ByShape.mark307, ByShape.template477, [
       (EN.Certificate.SharedKeys.v15042,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 32), (blockIndex 308), ByShape.mark32, ByShape.mark308, ByShape.template477, [
       (EN.Certificate.SharedKeys.v15011,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 32), (blockIndex 309), ByShape.mark32, ByShape.mark309, ByShape.template477, [
       (EN.Certificate.SharedKeys.v14951,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove64)]⟩,
     ⟨(blockIndex 32), (blockIndex 310), ByShape.mark32, ByShape.mark310, ByShape.template477, [
       (EN.Certificate.SharedKeys.v15097,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 32), (blockIndex 311), ByShape.mark32, ByShape.mark311, ByShape.template477, [
       (EN.Certificate.SharedKeys.v15123,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 32), (blockIndex 312), ByShape.mark32, ByShape.mark312, ByShape.template477, [
       (EN.Certificate.SharedKeys.v15116,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 32), (blockIndex 313), ByShape.mark32, ByShape.mark313, ByShape.template477, [
       (EN.Certificate.SharedKeys.v15066,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove65)]⟩,
     ⟨(blockIndex 32), (blockIndex 314), ByShape.mark32, ByShape.mark314, ByShape.template477, [
       (EN.Certificate.SharedKeys.v15117,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove64)]⟩,
     ⟨(blockIndex 32), (blockIndex 315), ByShape.mark32, ByShape.mark315, ByShape.template477, [
       (EN.Certificate.SharedKeys.v15098,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove64)]⟩,
     ⟨(blockIndex 32), (blockIndex 316), ByShape.mark32, ByShape.mark316, ByShape.template478, [
       (EN.Certificate.SharedKeys.v15187,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 32), (blockIndex 317), ByShape.mark32, ByShape.mark317, ByShape.template478, [
       (EN.Certificate.SharedKeys.v15193,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove67)]⟩,
     ⟨(blockIndex 32), (blockIndex 318), ByShape.mark32, ByShape.mark318, ByShape.template478, [
       (EN.Certificate.SharedKeys.v15230,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 32), (blockIndex 319), ByShape.mark32, ByShape.mark319, ByShape.template478, [
       (EN.Certificate.SharedKeys.v15236,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove67)]⟩,
     ⟨(blockIndex 32), (blockIndex 320), ByShape.mark32, ByShape.mark320, ByShape.template478, [
       (EN.Certificate.SharedKeys.v15248,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 32), (blockIndex 321), ByShape.mark32, ByShape.mark321, ByShape.template478, [
       (EN.Certificate.SharedKeys.v15254,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove66)]⟩,
     ⟨(blockIndex 32), (blockIndex 322), ByShape.mark32, ByShape.mark322, ByShape.template478, [
       (EN.Certificate.SharedKeys.v15187,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove68)]⟩,
     ⟨(blockIndex 32), (blockIndex 323), ByShape.mark32, ByShape.mark323, ByShape.template478, [
       (EN.Certificate.SharedKeys.v15258,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove67)]⟩,
     ⟨(blockIndex 32), (blockIndex 324), ByShape.mark32, ByShape.mark324, ByShape.template478, [
       (EN.Certificate.SharedKeys.v15193,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove69)]⟩,
     ⟨(blockIndex 32), (blockIndex 325), ByShape.mark32, ByShape.mark325, ByShape.template478, [
       (EN.Certificate.SharedKeys.v15230,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove68)]⟩,
     ⟨(blockIndex 32), (blockIndex 326), ByShape.mark32, ByShape.mark326, ByShape.template478, [
       (EN.Certificate.SharedKeys.v15236,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove69)]⟩,
     ⟨(blockIndex 32), (blockIndex 327), ByShape.mark32, ByShape.mark327, ByShape.template479, [
       (EN.Certificate.SharedKeys.v15349,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 32), (blockIndex 328), ByShape.mark32, ByShape.mark328, ByShape.template479, [
       (EN.Certificate.SharedKeys.v15355,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 32), (blockIndex 329), ByShape.mark32, ByShape.mark329, ByShape.template479, [
       (EN.Certificate.SharedKeys.v15392,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 32), (blockIndex 330), ByShape.mark32, ByShape.mark330, ByShape.template479, [
       (EN.Certificate.SharedKeys.v15398,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 32), (blockIndex 331), ByShape.mark32, ByShape.mark331, ByShape.template479, [
       (EN.Certificate.SharedKeys.v15286,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 32), (blockIndex 332), ByShape.mark32, ByShape.mark332, ByShape.template479, [
       (EN.Certificate.SharedKeys.v15410,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 32), (blockIndex 333), ByShape.mark32, ByShape.mark333, ByShape.template479, [
       (EN.Certificate.SharedKeys.v15416,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove70)]⟩,
     ⟨(blockIndex 32), (blockIndex 334), ByShape.mark32, ByShape.mark334, ByShape.template479, [
       (EN.Certificate.SharedKeys.v15349,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove72)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives7040
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives7072


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 32), (blockIndex 335), ByShape.mark32, ByShape.mark335, ByShape.template479, [
      (EN.Certificate.SharedKeys.v15420,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove71)]⟩,
     ⟨(blockIndex 32), (blockIndex 336), ByShape.mark32, ByShape.mark336, ByShape.template479, [
       (EN.Certificate.SharedKeys.v15355,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove73)]⟩,
     ⟨(blockIndex 32), (blockIndex 337), ByShape.mark32, ByShape.mark337, ByShape.template479, [
       (EN.Certificate.SharedKeys.v15392,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove72)]⟩,
     ⟨(blockIndex 32), (blockIndex 338), ByShape.mark32, ByShape.mark338, ByShape.template479, [
       (EN.Certificate.SharedKeys.v15398,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove73)]⟩,
     ⟨(blockIndex 33), (blockIndex 33), ByShape.mark33, ByShape.mark33, ByShape.template480, [
       (EN.Certificate.SharedKeys.v16594,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove79),
       (EN.Certificate.SharedKeys.v25217,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove739)]⟩,
     ⟨(blockIndex 33), (blockIndex 34), ByShape.mark33, ByShape.mark34, ByShape.template480, [
       (EN.Certificate.SharedKeys.v16595,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove80),
       (EN.Certificate.SharedKeys.v25204,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove740)]⟩,
     ⟨(blockIndex 33), (blockIndex 35), ByShape.mark33, ByShape.mark35, ByShape.template481, [
       (EN.Certificate.SharedKeys.v06549,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 33), (blockIndex 36), ByShape.mark33, ByShape.mark36, ByShape.template480, [
       (EN.Certificate.SharedKeys.v16599,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove79),
       (EN.Certificate.SharedKeys.v25222,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove739)]⟩,
     ⟨(blockIndex 33), (blockIndex 37), ByShape.mark33, ByShape.mark37, ByShape.template482, [
       (EN.Certificate.SharedKeys.v17354,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove81),
       (EN.Certificate.SharedKeys.v25396,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove742)]⟩,
     ⟨(blockIndex 33), (blockIndex 38), ByShape.mark33, ByShape.mark38, ByShape.template482, [
       (EN.Certificate.SharedKeys.v17370,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove81),
       (EN.Certificate.SharedKeys.v25405,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove741)]⟩,
     ⟨(blockIndex 33), (blockIndex 39), ByShape.mark33, ByShape.mark39, ByShape.template482, [
       (EN.Certificate.SharedKeys.v17371,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove81),
       (EN.Certificate.SharedKeys.v25419,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove741)]⟩,
     ⟨(blockIndex 33), (blockIndex 40), ByShape.mark33, ByShape.mark40, ByShape.template482, [
       (EN.Certificate.SharedKeys.v17372,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove81),
       (EN.Certificate.SharedKeys.v25423,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove742)]⟩,
     ⟨(blockIndex 33), (blockIndex 41), ByShape.mark33, ByShape.mark41, ByShape.template482, [
       (EN.Certificate.SharedKeys.v17373,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove81),
       (EN.Certificate.SharedKeys.v25413,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove741)]⟩,
     ⟨(blockIndex 33), (blockIndex 42), ByShape.mark33, ByShape.mark42, ByShape.template482, [
       (EN.Certificate.SharedKeys.v17361,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove81),
       (EN.Certificate.SharedKeys.v25410,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove742)]⟩,
     ⟨(blockIndex 33), (blockIndex 43), ByShape.mark33, ByShape.mark43, ByShape.template482, [
       (EN.Certificate.SharedKeys.v17367,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove81),
       (EN.Certificate.SharedKeys.v25422,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove742)]⟩,
     ⟨(blockIndex 33), (blockIndex 44), ByShape.mark33, ByShape.mark44, ByShape.template482, [
       (EN.Certificate.SharedKeys.v17368,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove81),
       (EN.Certificate.SharedKeys.v25401,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove742)]⟩,
     ⟨(blockIndex 33), (blockIndex 45), ByShape.mark33, ByShape.mark45, ByShape.template482, [
       (EN.Certificate.SharedKeys.v17374,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove81),
       (EN.Certificate.SharedKeys.v25425,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove742)]⟩,
     ⟨(blockIndex 33), (blockIndex 46), ByShape.mark33, ByShape.mark46, ByShape.template483, [
       (EN.Certificate.SharedKeys.v06421,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 33), (blockIndex 47), ByShape.mark33, ByShape.mark47, ByShape.template484, [
       (EN.Certificate.SharedKeys.v18412,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove92),
       (EN.Certificate.SharedKeys.v27732,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove748)]⟩,
     ⟨(blockIndex 33), (blockIndex 48), ByShape.mark33, ByShape.mark48, ByShape.template483, [
       (EN.Certificate.SharedKeys.v06526,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 33), (blockIndex 49), ByShape.mark33, ByShape.mark49, ByShape.template484, [
       (EN.Certificate.SharedKeys.v18415,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove93),
       (EN.Certificate.SharedKeys.v27734,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove749)]⟩,
     ⟨(blockIndex 33), (blockIndex 50), ByShape.mark33, ByShape.mark50, ByShape.template483, [
       (EN.Certificate.SharedKeys.v06533,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 33), (blockIndex 51), ByShape.mark33, ByShape.mark51, ByShape.template484, [
       (EN.Certificate.SharedKeys.v18423,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove92),
       (EN.Certificate.SharedKeys.v27740,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove748)]⟩,
     ⟨(blockIndex 33), (blockIndex 52), ByShape.mark33, ByShape.mark52, ByShape.template483, [
       (EN.Certificate.SharedKeys.v06540,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 33), (blockIndex 53), ByShape.mark33, ByShape.mark53, ByShape.template484, [
       (EN.Certificate.SharedKeys.v18424,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove92),
       (EN.Certificate.SharedKeys.v27742,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove749)]⟩,
     ⟨(blockIndex 33), (blockIndex 54), ByShape.mark33, ByShape.mark54, ByShape.template483, [
       (EN.Certificate.SharedKeys.v06470,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 33), (blockIndex 55), ByShape.mark33, ByShape.mark55, ByShape.template484, [
       (EN.Certificate.SharedKeys.v18408,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove92),
       (EN.Certificate.SharedKeys.v27746,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove748)]⟩,
     ⟨(blockIndex 33), (blockIndex 56), ByShape.mark33, ByShape.mark56, ByShape.template483, [
       (EN.Certificate.SharedKeys.v06512,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 33), (blockIndex 57), ByShape.mark33, ByShape.mark57, ByShape.template484, [
       (EN.Certificate.SharedKeys.v18419,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove92),
       (EN.Certificate.SharedKeys.v27753,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove748)]⟩,
     ⟨(blockIndex 33), (blockIndex 58), ByShape.mark33, ByShape.mark58, ByShape.template483, [
       (EN.Certificate.SharedKeys.v06547,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 33), (blockIndex 59), ByShape.mark33, ByShape.mark59, ByShape.template484, [
       (EN.Certificate.SharedKeys.v18421,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove92),
       (EN.Certificate.SharedKeys.v27754,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove748)]⟩,
     ⟨(blockIndex 33), (blockIndex 60), ByShape.mark33, ByShape.mark60, ByShape.template484, [
       (EN.Certificate.SharedKeys.v18422,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove92),
       (EN.Certificate.SharedKeys.v27751,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove749)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives7072
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives7104


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 33), (blockIndex 61), ByShape.mark33, ByShape.mark61, ByShape.template485, [
      (EN.Certificate.SharedKeys.v19468,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove96),
      (EN.Certificate.SharedKeys.v27875,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove751)]⟩,
     ⟨(blockIndex 33), (blockIndex 62), ByShape.mark33, ByShape.mark62, ByShape.template485, [
       (EN.Certificate.SharedKeys.v19483,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove96),
       (EN.Certificate.SharedKeys.v27885,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove751)]⟩,
     ⟨(blockIndex 33), (blockIndex 63), ByShape.mark33, ByShape.mark63, ByShape.template485, [
       (EN.Certificate.SharedKeys.v19484,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove96),
       (EN.Certificate.SharedKeys.v27902,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove751)]⟩,
     ⟨(blockIndex 33), (blockIndex 64), ByShape.mark33, ByShape.mark64, ByShape.template485, [
       (EN.Certificate.SharedKeys.v19485,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove96),
       (EN.Certificate.SharedKeys.v27909,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove751)]⟩,
     ⟨(blockIndex 33), (blockIndex 65), ByShape.mark33, ByShape.mark65, ByShape.template485, [
       (EN.Certificate.SharedKeys.v19484,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove97),
       (EN.Certificate.SharedKeys.v27894,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove751)]⟩,
     ⟨(blockIndex 33), (blockIndex 66), ByShape.mark33, ByShape.mark66, ByShape.template485, [
       (EN.Certificate.SharedKeys.v19475,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove96),
       (EN.Certificate.SharedKeys.v27915,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove751)]⟩,
     ⟨(blockIndex 33), (blockIndex 67), ByShape.mark33, ByShape.mark67, ByShape.template485, [
       (EN.Certificate.SharedKeys.v19481,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove96),
       (EN.Certificate.SharedKeys.v27924,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove751)]⟩,
     ⟨(blockIndex 33), (blockIndex 68), ByShape.mark33, ByShape.mark68, ByShape.template485, [
       (EN.Certificate.SharedKeys.v19486,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove96),
       (EN.Certificate.SharedKeys.v27926,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove751)]⟩,
     ⟨(blockIndex 33), (blockIndex 69), ByShape.mark33, ByShape.mark69, ByShape.template485, [
       (EN.Certificate.SharedKeys.v19486,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove97),
       (EN.Certificate.SharedKeys.v27925,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove751)]⟩,
     ⟨(blockIndex 33), (blockIndex 70), ByShape.mark33, ByShape.mark70, ByShape.template486, [
       (EN.Certificate.SharedKeys.v18681,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove110),
       (EN.Certificate.SharedKeys.v28371,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove761)]⟩,
     ⟨(blockIndex 33), (blockIndex 71), ByShape.mark33, ByShape.mark71, ByShape.template486, [
       (EN.Certificate.SharedKeys.v18691,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove111),
       (EN.Certificate.SharedKeys.v28406,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove761)]⟩,
     ⟨(blockIndex 33), (blockIndex 72), ByShape.mark33, ByShape.mark72, ByShape.template486, [
       (EN.Certificate.SharedKeys.v18694,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove111),
       (EN.Certificate.SharedKeys.v28407,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove761)]⟩,
     ⟨(blockIndex 33), (blockIndex 73), ByShape.mark33, ByShape.mark73, ByShape.template486, [
       (EN.Certificate.SharedKeys.v18695,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove111),
       (EN.Certificate.SharedKeys.v28408,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove761)]⟩,
     ⟨(blockIndex 33), (blockIndex 74), ByShape.mark33, ByShape.mark74, ByShape.template486, [
       (EN.Certificate.SharedKeys.v18680,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove111),
       (EN.Certificate.SharedKeys.v28390,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove761)]⟩,
     ⟨(blockIndex 33), (blockIndex 75), ByShape.mark33, ByShape.mark75, ByShape.template486, [
       (EN.Certificate.SharedKeys.v18688,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove111),
       (EN.Certificate.SharedKeys.v28405,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove761)]⟩,
     ⟨(blockIndex 33), (blockIndex 76), ByShape.mark33, ByShape.mark76, ByShape.template486, [
       (EN.Certificate.SharedKeys.v18689,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove110),
       (EN.Certificate.SharedKeys.v28381,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove761)]⟩,
     ⟨(blockIndex 33), (blockIndex 77), ByShape.mark33, ByShape.mark77, ByShape.template486, [
       (EN.Certificate.SharedKeys.v18692,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove111),
       (EN.Certificate.SharedKeys.v28411,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove761)]⟩,
     ⟨(blockIndex 33), (blockIndex 78), ByShape.mark33, ByShape.mark78, ByShape.template486, [
       (EN.Certificate.SharedKeys.v18693,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove111),
       (EN.Certificate.SharedKeys.v28409,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove761)]⟩,
     ⟨(blockIndex 33), (blockIndex 79), ByShape.mark33, ByShape.mark79, ByShape.template487, [
       (EN.Certificate.SharedKeys.v19663,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove116),
       (EN.Certificate.SharedKeys.v29043,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove764)]⟩,
     ⟨(blockIndex 33), (blockIndex 80), ByShape.mark33, ByShape.mark80, ByShape.template487, [
       (EN.Certificate.SharedKeys.v19692,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove116),
       (EN.Certificate.SharedKeys.v29053,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove763)]⟩,
     ⟨(blockIndex 33), (blockIndex 81), ByShape.mark33, ByShape.mark81, ByShape.template487, [
       (EN.Certificate.SharedKeys.v19694,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove116),
       (EN.Certificate.SharedKeys.v29069,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove763)]⟩,
     ⟨(blockIndex 33), (blockIndex 82), ByShape.mark33, ByShape.mark82, ByShape.template487, [
       (EN.Certificate.SharedKeys.v19695,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove116),
       (EN.Certificate.SharedKeys.v29074,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove764)]⟩,
     ⟨(blockIndex 33), (blockIndex 83), ByShape.mark33, ByShape.mark83, ByShape.template487, [
       (EN.Certificate.SharedKeys.v19693,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove116),
       (EN.Certificate.SharedKeys.v29062,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove763)]⟩,
     ⟨(blockIndex 33), (blockIndex 84), ByShape.mark33, ByShape.mark84, ByShape.template487, [
       (EN.Certificate.SharedKeys.v19673,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove116),
       (EN.Certificate.SharedKeys.v29059,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove764)]⟩,
     ⟨(blockIndex 33), (blockIndex 85), ByShape.mark33, ByShape.mark85, ByShape.template487, [
       (EN.Certificate.SharedKeys.v19690,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove116),
       (EN.Certificate.SharedKeys.v29073,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove764)]⟩,
     ⟨(blockIndex 33), (blockIndex 86), ByShape.mark33, ByShape.mark86, ByShape.template487, [
       (EN.Certificate.SharedKeys.v19682,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove116),
       (EN.Certificate.SharedKeys.v29049,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove764)]⟩,
     ⟨(blockIndex 33), (blockIndex 87), ByShape.mark33, ByShape.mark87, ByShape.template487, [
       (EN.Certificate.SharedKeys.v19697,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove116),
       (EN.Certificate.SharedKeys.v29077,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove764)]⟩,
     ⟨(blockIndex 33), (blockIndex 88), ByShape.mark33, ByShape.mark88, ByShape.template487, [
       (EN.Certificate.SharedKeys.v19696,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove116),
       (EN.Certificate.SharedKeys.v29075,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove764)]⟩,
     ⟨(blockIndex 33), (blockIndex 89), ByShape.mark33, ByShape.mark89, ByShape.template488, [
       (EN.Certificate.SharedKeys.v06420,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 33), (blockIndex 90), ByShape.mark33, ByShape.mark90, ByShape.template489, [
       (EN.Certificate.SharedKeys.v18514,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove139),
       (EN.Certificate.SharedKeys.v28481,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove781)]⟩,
     ⟨(blockIndex 33), (blockIndex 91), ByShape.mark33, ByShape.mark91, ByShape.template488, [
       (EN.Certificate.SharedKeys.v06525,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 33), (blockIndex 92), ByShape.mark33, ByShape.mark92, ByShape.template489, [
       (EN.Certificate.SharedKeys.v18534,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove139),
       (EN.Certificate.SharedKeys.v28507,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove781)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives7104
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives7136


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 33), (blockIndex 93), ByShape.mark33, ByShape.mark93, ByShape.template488, [
      (EN.Certificate.SharedKeys.v06532,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 33), (blockIndex 94), ByShape.mark33, ByShape.mark94, ByShape.template489, [
       (EN.Certificate.SharedKeys.v18531,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove139),
       (EN.Certificate.SharedKeys.v28506,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove781)]⟩,
     ⟨(blockIndex 33), (blockIndex 95), ByShape.mark33, ByShape.mark95, ByShape.template488, [
       (EN.Certificate.SharedKeys.v06539,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 33), (blockIndex 96), ByShape.mark33, ByShape.mark96, ByShape.template489, [
       (EN.Certificate.SharedKeys.v18535,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove139),
       (EN.Certificate.SharedKeys.v28508,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove781)]⟩,
     ⟨(blockIndex 33), (blockIndex 97), ByShape.mark33, ByShape.mark97, ByShape.template488, [
       (EN.Certificate.SharedKeys.v06469,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 33), (blockIndex 98), ByShape.mark33, ByShape.mark98, ByShape.template489, [
       (EN.Certificate.SharedKeys.v18522,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove139),
       (EN.Certificate.SharedKeys.v28490,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove781)]⟩,
     ⟨(blockIndex 33), (blockIndex 99), ByShape.mark33, ByShape.mark99, ByShape.template488, [
       (EN.Certificate.SharedKeys.v06511,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 33), (blockIndex 100), ByShape.mark33, ByShape.mark100, ByShape.template489, [
       (EN.Certificate.SharedKeys.v18529,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove139),
       (EN.Certificate.SharedKeys.v28505,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove781)]⟩,
     ⟨(blockIndex 33), (blockIndex 101), ByShape.mark33, ByShape.mark101, ByShape.template488, [
       (EN.Certificate.SharedKeys.v06546,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 33), (blockIndex 102), ByShape.mark33, ByShape.mark102, ByShape.template489, [
       (EN.Certificate.SharedKeys.v18532,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove139),
       (EN.Certificate.SharedKeys.v28511,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove781)]⟩,
     ⟨(blockIndex 33), (blockIndex 103), ByShape.mark33, ByShape.mark103, ByShape.template489, [
       (EN.Certificate.SharedKeys.v18533,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove139),
       (EN.Certificate.SharedKeys.v28509,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove781)]⟩,
     ⟨(blockIndex 33), (blockIndex 104), ByShape.mark33, ByShape.mark104, ByShape.template490, [
       (EN.Certificate.SharedKeys.v19552,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove142),
       (EN.Certificate.SharedKeys.v29140,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove783)]⟩,
     ⟨(blockIndex 33), (blockIndex 105), ByShape.mark33, ByShape.mark105, ByShape.template490, [
       (EN.Certificate.SharedKeys.v19572,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove142),
       (EN.Certificate.SharedKeys.v29170,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove783)]⟩,
     ⟨(blockIndex 33), (blockIndex 106), ByShape.mark33, ByShape.mark106, ByShape.template490, [
       (EN.Certificate.SharedKeys.v19571,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove142),
       (EN.Certificate.SharedKeys.v29169,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove783)]⟩,
     ⟨(blockIndex 33), (blockIndex 107), ByShape.mark33, ByShape.mark107, ByShape.template490, [
       (EN.Certificate.SharedKeys.v19574,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove142),
       (EN.Certificate.SharedKeys.v29171,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove783)]⟩,
     ⟨(blockIndex 33), (blockIndex 108), ByShape.mark33, ByShape.mark108, ByShape.template490, [
       (EN.Certificate.SharedKeys.v19573,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove142),
       (EN.Certificate.SharedKeys.v29168,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove783)]⟩,
     ⟨(blockIndex 33), (blockIndex 109), ByShape.mark33, ByShape.mark109, ByShape.template490, [
       (EN.Certificate.SharedKeys.v19561,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove142),
       (EN.Certificate.SharedKeys.v29150,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove783)]⟩,
     ⟨(blockIndex 33), (blockIndex 110), ByShape.mark33, ByShape.mark110, ByShape.template490, [
       (EN.Certificate.SharedKeys.v19569,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove142),
       (EN.Certificate.SharedKeys.v29167,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove783)]⟩,
     ⟨(blockIndex 33), (blockIndex 111), ByShape.mark33, ByShape.mark111, ByShape.template490, [
       (EN.Certificate.SharedKeys.v19575,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove142),
       (EN.Certificate.SharedKeys.v29174,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove783)]⟩,
     ⟨(blockIndex 33), (blockIndex 112), ByShape.mark33, ByShape.mark112, ByShape.template490, [
       (EN.Certificate.SharedKeys.v19576,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove142),
       (EN.Certificate.SharedKeys.v29172,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove783)]⟩,
     ⟨(blockIndex 33), (blockIndex 113), ByShape.mark33, ByShape.mark113, ByShape.template491, [
       (EN.Certificate.SharedKeys.v18739,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove148),
       (EN.Certificate.SharedKeys.v28592,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove789)]⟩,
     ⟨(blockIndex 33), (blockIndex 114), ByShape.mark33, ByShape.mark114, ByShape.template491, [
       (EN.Certificate.SharedKeys.v18766,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove148),
       (EN.Certificate.SharedKeys.v28628,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove789)]⟩,
     ⟨(blockIndex 33), (blockIndex 115), ByShape.mark33, ByShape.mark115, ByShape.template491, [
       (EN.Certificate.SharedKeys.v18765,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove148),
       (EN.Certificate.SharedKeys.v28627,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove789)]⟩,
     ⟨(blockIndex 33), (blockIndex 116), ByShape.mark33, ByShape.mark116, ByShape.template491, [
       (EN.Certificate.SharedKeys.v18767,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove148),
       (EN.Certificate.SharedKeys.v28629,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove789)]⟩,
     ⟨(blockIndex 33), (blockIndex 117), ByShape.mark33, ByShape.mark117, ByShape.template491, [
       (EN.Certificate.SharedKeys.v18748,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove148),
       (EN.Certificate.SharedKeys.v28611,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove789)]⟩,
     ⟨(blockIndex 33), (blockIndex 118), ByShape.mark33, ByShape.mark118, ByShape.template491, [
       (EN.Certificate.SharedKeys.v18763,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove148),
       (EN.Certificate.SharedKeys.v28626,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove789)]⟩,
     ⟨(blockIndex 33), (blockIndex 119), ByShape.mark33, ByShape.mark119, ByShape.template491, [
       (EN.Certificate.SharedKeys.v18756,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove148),
       (EN.Certificate.SharedKeys.v28602,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove789)]⟩,
     ⟨(blockIndex 33), (blockIndex 120), ByShape.mark33, ByShape.mark120, ByShape.template491, [
       (EN.Certificate.SharedKeys.v18768,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove148),
       (EN.Certificate.SharedKeys.v28632,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove789)]⟩,
     ⟨(blockIndex 33), (blockIndex 121), ByShape.mark33, ByShape.mark121, ByShape.template491, [
       (EN.Certificate.SharedKeys.v18769,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove148),
       (EN.Certificate.SharedKeys.v28630,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove789)]⟩,
     ⟨(blockIndex 33), (blockIndex 122), ByShape.mark33, ByShape.mark122, ByShape.template492, [
       (EN.Certificate.SharedKeys.v19762,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove151),
       (EN.Certificate.SharedKeys.v29273,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove792)]⟩,
     ⟨(blockIndex 33), (blockIndex 123), ByShape.mark33, ByShape.mark123, ByShape.template492, [
       (EN.Certificate.SharedKeys.v19781,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove151),
       (EN.Certificate.SharedKeys.v29314,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove792)]⟩,
     ⟨(blockIndex 33), (blockIndex 124), ByShape.mark33, ByShape.mark124, ByShape.template492, [
       (EN.Certificate.SharedKeys.v19780,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove151),
       (EN.Certificate.SharedKeys.v29313,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove792)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives7136
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives7168


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 33), (blockIndex 125), ByShape.mark33, ByShape.mark125, ByShape.template492, [
      (EN.Certificate.SharedKeys.v19782,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove151),
      (EN.Certificate.SharedKeys.v29315,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove792)]⟩,
     ⟨(blockIndex 33), (blockIndex 126), ByShape.mark33, ByShape.mark126, ByShape.template492, [
       (EN.Certificate.SharedKeys.v19781,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove152),
       (EN.Certificate.SharedKeys.v29312,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove792)]⟩,
     ⟨(blockIndex 33), (blockIndex 127), ByShape.mark33, ByShape.mark127, ByShape.template492, [
       (EN.Certificate.SharedKeys.v19770,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove151),
       (EN.Certificate.SharedKeys.v29294,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove792)]⟩,
     ⟨(blockIndex 33), (blockIndex 128), ByShape.mark33, ByShape.mark128, ByShape.template492, [
       (EN.Certificate.SharedKeys.v19778,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove151),
       (EN.Certificate.SharedKeys.v29311,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove792)]⟩,
     ⟨(blockIndex 33), (blockIndex 129), ByShape.mark33, ByShape.mark129, ByShape.template492, [
       (EN.Certificate.SharedKeys.v19770,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove152),
       (EN.Certificate.SharedKeys.v29284,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove792)]⟩,
     ⟨(blockIndex 33), (blockIndex 130), ByShape.mark33, ByShape.mark130, ByShape.template492, [
       (EN.Certificate.SharedKeys.v19783,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove151),
       (EN.Certificate.SharedKeys.v29318,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove792)]⟩,
     ⟨(blockIndex 33), (blockIndex 131), ByShape.mark33, ByShape.mark131, ByShape.template492, [
       (EN.Certificate.SharedKeys.v19783,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove152),
       (EN.Certificate.SharedKeys.v29316,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove792)]⟩,
     ⟨(blockIndex 33), (blockIndex 132), ByShape.mark33, ByShape.mark132, ByShape.template493, [
       (EN.Certificate.SharedKeys.v22756,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v31410,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove811)]⟩,
     ⟨(blockIndex 33), (blockIndex 133), ByShape.mark33, ByShape.mark133, ByShape.template493, [
       (EN.Certificate.SharedKeys.v22775,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v31438,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove811)]⟩,
     ⟨(blockIndex 33), (blockIndex 134), ByShape.mark33, ByShape.mark134, ByShape.template493, [
       (EN.Certificate.SharedKeys.v22776,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v31439,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove811)]⟩,
     ⟨(blockIndex 33), (blockIndex 135), ByShape.mark33, ByShape.mark135, ByShape.template493, [
       (EN.Certificate.SharedKeys.v22777,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v31440,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove811)]⟩,
     ⟨(blockIndex 33), (blockIndex 136), ByShape.mark33, ByShape.mark136, ByShape.template493, [
       (EN.Certificate.SharedKeys.v22765,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v31420,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove811)]⟩,
     ⟨(blockIndex 33), (blockIndex 137), ByShape.mark33, ByShape.mark137, ByShape.template493, [
       (EN.Certificate.SharedKeys.v22773,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v31437,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove811)]⟩,
     ⟨(blockIndex 33), (blockIndex 138), ByShape.mark33, ByShape.mark138, ByShape.template493, [
       (EN.Certificate.SharedKeys.v22778,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v31444,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove811)]⟩,
     ⟨(blockIndex 33), (blockIndex 139), ByShape.mark33, ByShape.mark139, ByShape.template493, [
       (EN.Certificate.SharedKeys.v22779,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v31441,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove811)]⟩,
     ⟨(blockIndex 33), (blockIndex 140), ByShape.mark33, ByShape.mark140, ByShape.template493, [
       (EN.Certificate.SharedKeys.v22780,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v31442,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove811)]⟩,
     ⟨(blockIndex 33), (blockIndex 141), ByShape.mark33, ByShape.mark141, ByShape.template494, [
       (EN.Certificate.SharedKeys.v23282,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove173),
       (EN.Certificate.SharedKeys.v31772,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove813)]⟩,
     ⟨(blockIndex 33), (blockIndex 142), ByShape.mark33, ByShape.mark142, ByShape.template494, [
       (EN.Certificate.SharedKeys.v23299,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove173),
       (EN.Certificate.SharedKeys.v31804,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove813)]⟩,
     ⟨(blockIndex 33), (blockIndex 143), ByShape.mark33, ByShape.mark143, ByShape.template494, [
       (EN.Certificate.SharedKeys.v23300,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove173),
       (EN.Certificate.SharedKeys.v31805,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove813)]⟩,
     ⟨(blockIndex 33), (blockIndex 144), ByShape.mark33, ByShape.mark144, ByShape.template494, [
       (EN.Certificate.SharedKeys.v23301,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove173),
       (EN.Certificate.SharedKeys.v31806,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove813)]⟩,
     ⟨(blockIndex 33), (blockIndex 145), ByShape.mark33, ByShape.mark145, ByShape.template494, [
       (EN.Certificate.SharedKeys.v23300,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove174),
       (EN.Certificate.SharedKeys.v31803,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove813)]⟩,
     ⟨(blockIndex 33), (blockIndex 146), ByShape.mark33, ByShape.mark146, ByShape.template494, [
       (EN.Certificate.SharedKeys.v23290,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove173),
       (EN.Certificate.SharedKeys.v31783,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove813)]⟩,
     ⟨(blockIndex 33), (blockIndex 147), ByShape.mark33, ByShape.mark147, ByShape.template494, [
       (EN.Certificate.SharedKeys.v23297,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove173),
       (EN.Certificate.SharedKeys.v31802,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove813)]⟩,
     ⟨(blockIndex 33), (blockIndex 148), ByShape.mark33, ByShape.mark148, ByShape.template494, [
       (EN.Certificate.SharedKeys.v23302,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove173),
       (EN.Certificate.SharedKeys.v31810,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove813)]⟩,
     ⟨(blockIndex 33), (blockIndex 149), ByShape.mark33, ByShape.mark149, ByShape.template494, [
       (EN.Certificate.SharedKeys.v23302,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove174),
       (EN.Certificate.SharedKeys.v31807,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove813)]⟩,
     ⟨(blockIndex 33), (blockIndex 150), ByShape.mark33, ByShape.mark150, ByShape.template494, [
       (EN.Certificate.SharedKeys.v23303,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove173),
       (EN.Certificate.SharedKeys.v31808,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove813)]⟩,
     ⟨(blockIndex 33), (blockIndex 151), ByShape.mark33, ByShape.mark151, ByShape.template495, [
       (EN.Certificate.SharedKeys.v23013,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove182),
       (EN.Certificate.SharedKeys.v31477,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove817)]⟩,
     ⟨(blockIndex 33), (blockIndex 152), ByShape.mark33, ByShape.mark152, ByShape.template495, [
       (EN.Certificate.SharedKeys.v23042,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove182),
       (EN.Certificate.SharedKeys.v31496,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove818)]⟩,
     ⟨(blockIndex 33), (blockIndex 153), ByShape.mark33, ByShape.mark153, ByShape.template495, [
       (EN.Certificate.SharedKeys.v23043,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove182),
       (EN.Certificate.SharedKeys.v31497,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove818)]⟩,
     ⟨(blockIndex 33), (blockIndex 154), ByShape.mark33, ByShape.mark154, ByShape.template495, [
       (EN.Certificate.SharedKeys.v23044,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove182),
       (EN.Certificate.SharedKeys.v31498,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove818)]⟩,
     ⟨(blockIndex 33), (blockIndex 155), ByShape.mark33, ByShape.mark155, ByShape.template495, [
       (EN.Certificate.SharedKeys.v23023,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove182),
       (EN.Certificate.SharedKeys.v31486,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove818)]⟩,
     ⟨(blockIndex 33), (blockIndex 156), ByShape.mark33, ByShape.mark156, ByShape.template495, [
       (EN.Certificate.SharedKeys.v23040,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove182),
       (EN.Certificate.SharedKeys.v31491,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove818)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives7168
end
end

section
section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives7200


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 33), (blockIndex 157), ByShape.mark33, ByShape.mark157, ByShape.template495, [
      (EN.Certificate.SharedKeys.v23032,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove182),
      (EN.Certificate.SharedKeys.v31476,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove818)]⟩,
     ⟨(blockIndex 33), (blockIndex 158), ByShape.mark33, ByShape.mark158, ByShape.template495, [
       (EN.Certificate.SharedKeys.v23045,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove182),
       (EN.Certificate.SharedKeys.v31499,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove818)]⟩,
     ⟨(blockIndex 33), (blockIndex 159), ByShape.mark33, ByShape.mark159, ByShape.template495, [
       (EN.Certificate.SharedKeys.v23046,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove182),
       (EN.Certificate.SharedKeys.v31493,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove818)]⟩,
     ⟨(blockIndex 33), (blockIndex 160), ByShape.mark33, ByShape.mark160, ByShape.template495, [
       (EN.Certificate.SharedKeys.v23047,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove182),
       (EN.Certificate.SharedKeys.v31494,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove818)]⟩,
     ⟨(blockIndex 33), (blockIndex 161), ByShape.mark33, ByShape.mark161, ByShape.template496, [
       (EN.Certificate.SharedKeys.v23372,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove187),
       (EN.Certificate.SharedKeys.v31851,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove820)]⟩,
     ⟨(blockIndex 33), (blockIndex 162), ByShape.mark33, ByShape.mark162, ByShape.template496, [
       (EN.Certificate.SharedKeys.v23392,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove187),
       (EN.Certificate.SharedKeys.v31873,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove821)]⟩,
     ⟨(blockIndex 33), (blockIndex 163), ByShape.mark33, ByShape.mark163, ByShape.template496, [
       (EN.Certificate.SharedKeys.v23393,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove187),
       (EN.Certificate.SharedKeys.v31874,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove821)]⟩,
     ⟨(blockIndex 33), (blockIndex 164), ByShape.mark33, ByShape.mark164, ByShape.template496, [
       (EN.Certificate.SharedKeys.v23394,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove187),
       (EN.Certificate.SharedKeys.v31875,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove821)]⟩,
     ⟨(blockIndex 33), (blockIndex 165), ByShape.mark33, ByShape.mark165, ByShape.template496, [
       (EN.Certificate.SharedKeys.v23392,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove188),
       (EN.Certificate.SharedKeys.v31869,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove821)]⟩,
     ⟨(blockIndex 33), (blockIndex 166), ByShape.mark33, ByShape.mark166, ByShape.template496, [
       (EN.Certificate.SharedKeys.v23381,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove187),
       (EN.Certificate.SharedKeys.v31861,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove821)]⟩,
     ⟨(blockIndex 33), (blockIndex 167), ByShape.mark33, ByShape.mark167, ByShape.template496, [
       (EN.Certificate.SharedKeys.v23390,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove187),
       (EN.Certificate.SharedKeys.v31867,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove821)]⟩,
     ⟨(blockIndex 33), (blockIndex 168), ByShape.mark33, ByShape.mark168, ByShape.template496, [
       (EN.Certificate.SharedKeys.v23381,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove188),
       (EN.Certificate.SharedKeys.v31850,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove821)]⟩,
     ⟨(blockIndex 33), (blockIndex 169), ByShape.mark33, ByShape.mark169, ByShape.template496, [
       (EN.Certificate.SharedKeys.v23396,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove187),
       (EN.Certificate.SharedKeys.v31876,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove821)]⟩,
     ⟨(blockIndex 33), (blockIndex 170), ByShape.mark33, ByShape.mark170, ByShape.template496, [
       (EN.Certificate.SharedKeys.v23395,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove187),
       (EN.Certificate.SharedKeys.v31870,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove821)]⟩,
     ⟨(blockIndex 33), (blockIndex 171), ByShape.mark33, ByShape.mark171, ByShape.template496, [
       (EN.Certificate.SharedKeys.v23396,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove188),
       (EN.Certificate.SharedKeys.v31871,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove821)]⟩,
     ⟨(blockIndex 33), (blockIndex 172), ByShape.mark33, ByShape.mark172, ByShape.template497, [
       (EN.Certificate.SharedKeys.v06419,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 33), (blockIndex 173), ByShape.mark33, ByShape.mark173, ByShape.template498, [
       (EN.Certificate.SharedKeys.v21859,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove273),
       (EN.Certificate.SharedKeys.v32212,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove917)]⟩,
     ⟨(blockIndex 33), (blockIndex 174), ByShape.mark33, ByShape.mark174, ByShape.template497, [
       (EN.Certificate.SharedKeys.v06524,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 33), (blockIndex 175), ByShape.mark33, ByShape.mark175, ByShape.template498, [
       (EN.Certificate.SharedKeys.v21864,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove273),
       (EN.Certificate.SharedKeys.v32233,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove917)]⟩,
     ⟨(blockIndex 33), (blockIndex 176), ByShape.mark33, ByShape.mark176, ByShape.template497, [
       (EN.Certificate.SharedKeys.v06531,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 33), (blockIndex 177), ByShape.mark33, ByShape.mark177, ByShape.template498, [
       (EN.Certificate.SharedKeys.v21865,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove273),
       (EN.Certificate.SharedKeys.v32234,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove917)]⟩,
     ⟨(blockIndex 33), (blockIndex 178), ByShape.mark33, ByShape.mark178, ByShape.template497, [
       (EN.Certificate.SharedKeys.v06538,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 33), (blockIndex 179), ByShape.mark33, ByShape.mark179, ByShape.template498, [
       (EN.Certificate.SharedKeys.v21862,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove273),
       (EN.Certificate.SharedKeys.v32235,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove917)]⟩,
     ⟨(blockIndex 33), (blockIndex 180), ByShape.mark33, ByShape.mark180, ByShape.template497, [
       (EN.Certificate.SharedKeys.v06468,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 33), (blockIndex 181), ByShape.mark33, ByShape.mark181, ByShape.template498, [
       (EN.Certificate.SharedKeys.v21860,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove273),
       (EN.Certificate.SharedKeys.v32221,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove917)]⟩,
     ⟨(blockIndex 33), (blockIndex 182), ByShape.mark33, ByShape.mark182, ByShape.template497, [
       (EN.Certificate.SharedKeys.v06510,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 33), (blockIndex 183), ByShape.mark33, ByShape.mark183, ByShape.template498, [
       (EN.Certificate.SharedKeys.v21858,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove273),
       (EN.Certificate.SharedKeys.v32229,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove917)]⟩,
     ⟨(blockIndex 33), (blockIndex 184), ByShape.mark33, ByShape.mark184, ByShape.template497, [
       (EN.Certificate.SharedKeys.v06545,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 33), (blockIndex 185), ByShape.mark33, ByShape.mark185, ByShape.template498, [
       (EN.Certificate.SharedKeys.v21866,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove273),
       (EN.Certificate.SharedKeys.v32236,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove917)]⟩,
     ⟨(blockIndex 33), (blockIndex 186), ByShape.mark33, ByShape.mark186, ByShape.template498, [
       (EN.Certificate.SharedKeys.v21863,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove273),
       (EN.Certificate.SharedKeys.v32231,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove917)]⟩,
     ⟨(blockIndex 33), (blockIndex 187), ByShape.mark33, ByShape.mark187, ByShape.template499, [
       (EN.Certificate.SharedKeys.v24238,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove276),
       (EN.Certificate.SharedKeys.v32710,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove920)]⟩,
     ⟨(blockIndex 33), (blockIndex 188), ByShape.mark33, ByShape.mark188, ByShape.template499, [
       (EN.Certificate.SharedKeys.v24247,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove276),
       (EN.Certificate.SharedKeys.v32734,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove920)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives7200
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives7232


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 33), (blockIndex 189), ByShape.mark33, ByShape.mark189, ByShape.template499, [
      (EN.Certificate.SharedKeys.v24248,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove276),
      (EN.Certificate.SharedKeys.v32735,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove920)]⟩,
     ⟨(blockIndex 33), (blockIndex 190), ByShape.mark33, ByShape.mark190, ByShape.template499, [
       (EN.Certificate.SharedKeys.v24246,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove276),
       (EN.Certificate.SharedKeys.v32736,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove920)]⟩,
     ⟨(blockIndex 33), (blockIndex 191), ByShape.mark33, ByShape.mark191, ByShape.template499, [
       (EN.Certificate.SharedKeys.v24249,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove276),
       (EN.Certificate.SharedKeys.v32731,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove920)]⟩,
     ⟨(blockIndex 33), (blockIndex 192), ByShape.mark33, ByShape.mark192, ByShape.template499, [
       (EN.Certificate.SharedKeys.v24244,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove275),
       (EN.Certificate.SharedKeys.v32720,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove920)]⟩,
     ⟨(blockIndex 33), (blockIndex 193), ByShape.mark33, ByShape.mark193, ByShape.template499, [
       (EN.Certificate.SharedKeys.v24243,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove276),
       (EN.Certificate.SharedKeys.v32729,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove920)]⟩,
     ⟨(blockIndex 33), (blockIndex 194), ByShape.mark33, ByShape.mark194, ByShape.template499, [
       (EN.Certificate.SharedKeys.v24251,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove276),
       (EN.Certificate.SharedKeys.v32737,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove920)]⟩,
     ⟨(blockIndex 33), (blockIndex 195), ByShape.mark33, ByShape.mark195, ByShape.template499, [
       (EN.Certificate.SharedKeys.v24250,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove276),
       (EN.Certificate.SharedKeys.v32732,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove920)]⟩,
     ⟨(blockIndex 33), (blockIndex 196), ByShape.mark33, ByShape.mark196, ByShape.template500, [
       (EN.Certificate.SharedKeys.v22272,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove282),
       (EN.Certificate.SharedKeys.v32278,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove925)]⟩,
     ⟨(blockIndex 33), (blockIndex 197), ByShape.mark33, ByShape.mark197, ByShape.template500, [
       (EN.Certificate.SharedKeys.v22278,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove282),
       (EN.Certificate.SharedKeys.v32299,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove925)]⟩,
     ⟨(blockIndex 33), (blockIndex 198), ByShape.mark33, ByShape.mark198, ByShape.template500, [
       (EN.Certificate.SharedKeys.v22279,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove282),
       (EN.Certificate.SharedKeys.v32300,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove925)]⟩,
     ⟨(blockIndex 33), (blockIndex 199), ByShape.mark33, ByShape.mark199, ByShape.template500, [
       (EN.Certificate.SharedKeys.v22276,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove282),
       (EN.Certificate.SharedKeys.v32301,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove925)]⟩,
     ⟨(blockIndex 33), (blockIndex 200), ByShape.mark33, ByShape.mark200, ByShape.template500, [
       (EN.Certificate.SharedKeys.v22273,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove282),
       (EN.Certificate.SharedKeys.v32287,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove925)]⟩,
     ⟨(blockIndex 33), (blockIndex 201), ByShape.mark33, ByShape.mark201, ByShape.template500, [
       (EN.Certificate.SharedKeys.v22271,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove282),
       (EN.Certificate.SharedKeys.v32295,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove925)]⟩,
     ⟨(blockIndex 33), (blockIndex 202), ByShape.mark33, ByShape.mark202, ByShape.template500, [
       (EN.Certificate.SharedKeys.v22274,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove282),
       (EN.Certificate.SharedKeys.v32268,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove925)]⟩,
     ⟨(blockIndex 33), (blockIndex 203), ByShape.mark33, ByShape.mark203, ByShape.template500, [
       (EN.Certificate.SharedKeys.v22280,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove282),
       (EN.Certificate.SharedKeys.v32302,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove925)]⟩,
     ⟨(blockIndex 33), (blockIndex 204), ByShape.mark33, ByShape.mark204, ByShape.template500, [
       (EN.Certificate.SharedKeys.v22277,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove282),
       (EN.Certificate.SharedKeys.v32297,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove925)]⟩,
     ⟨(blockIndex 33), (blockIndex 205), ByShape.mark33, ByShape.mark205, ByShape.template501, [
       (EN.Certificate.SharedKeys.v24366,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove285),
       (EN.Certificate.SharedKeys.v32788,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove928)]⟩,
     ⟨(blockIndex 33), (blockIndex 206), ByShape.mark33, ByShape.mark206, ByShape.template501, [
       (EN.Certificate.SharedKeys.v24384,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove285),
       (EN.Certificate.SharedKeys.v32812,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove928)]⟩,
     ⟨(blockIndex 33), (blockIndex 207), ByShape.mark33, ByShape.mark207, ByShape.template501, [
       (EN.Certificate.SharedKeys.v24387,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove285),
       (EN.Certificate.SharedKeys.v32813,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove928)]⟩,
     ⟨(blockIndex 33), (blockIndex 208), ByShape.mark33, ByShape.mark208, ByShape.template501, [
       (EN.Certificate.SharedKeys.v24385,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove285),
       (EN.Certificate.SharedKeys.v32814,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove928)]⟩,
     ⟨(blockIndex 33), (blockIndex 209), ByShape.mark33, ByShape.mark209, ByShape.template501, [
       (EN.Certificate.SharedKeys.v24386,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove285),
       (EN.Certificate.SharedKeys.v32809,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove928)]⟩,
     ⟨(blockIndex 33), (blockIndex 210), ByShape.mark33, ByShape.mark210, ByShape.template501, [
       (EN.Certificate.SharedKeys.v24374,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove285),
       (EN.Certificate.SharedKeys.v32798,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove928)]⟩,
     ⟨(blockIndex 33), (blockIndex 211), ByShape.mark33, ByShape.mark211, ByShape.template501, [
       (EN.Certificate.SharedKeys.v24381,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove285),
       (EN.Certificate.SharedKeys.v32807,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove928)]⟩,
     ⟨(blockIndex 33), (blockIndex 212), ByShape.mark33, ByShape.mark212, ByShape.template501, [
       (EN.Certificate.SharedKeys.v24382,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove285),
       (EN.Certificate.SharedKeys.v32777,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove928)]⟩,
     ⟨(blockIndex 33), (blockIndex 213), ByShape.mark33, ByShape.mark213, ByShape.template501, [
       (EN.Certificate.SharedKeys.v24388,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove285),
       (EN.Certificate.SharedKeys.v32815,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove928)]⟩,
     ⟨(blockIndex 33), (blockIndex 214), ByShape.mark33, ByShape.mark214, ByShape.template501, [
       (EN.Certificate.SharedKeys.v24389,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove285),
       (EN.Certificate.SharedKeys.v32810,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove928)]⟩,
     ⟨(blockIndex 33), (blockIndex 215), ByShape.mark33, ByShape.mark215, ByShape.template502, [
       (EN.Certificate.SharedKeys.v25794,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v33163,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove945)]⟩,
     ⟨(blockIndex 33), (blockIndex 216), ByShape.mark33, ByShape.mark216, ByShape.template502, [
       (EN.Certificate.SharedKeys.v25804,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v33187,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove945)]⟩,
     ⟨(blockIndex 33), (blockIndex 217), ByShape.mark33, ByShape.mark217, ByShape.template502, [
       (EN.Certificate.SharedKeys.v25808,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v33188,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove945)]⟩,
     ⟨(blockIndex 33), (blockIndex 218), ByShape.mark33, ByShape.mark218, ByShape.template502, [
       (EN.Certificate.SharedKeys.v25807,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v33189,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove945)]⟩,
     ⟨(blockIndex 33), (blockIndex 219), ByShape.mark33, ByShape.mark219, ByShape.template502, [
       (EN.Certificate.SharedKeys.v25785,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v33173,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove945)]⟩,
     ⟨(blockIndex 33), (blockIndex 220), ByShape.mark33, ByShape.mark220, ByShape.template502, [
       (EN.Certificate.SharedKeys.v25802,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v33182,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove945)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives7232
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives7264


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 33), (blockIndex 221), ByShape.mark33, ByShape.mark221, ByShape.template502, [
      (EN.Certificate.SharedKeys.v25806,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove305),
      (EN.Certificate.SharedKeys.v33190,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove945)]⟩,
     ⟨(blockIndex 33), (blockIndex 222), ByShape.mark33, ByShape.mark222, ByShape.template502, [
       (EN.Certificate.SharedKeys.v25805,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v33184,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove945)]⟩,
     ⟨(blockIndex 33), (blockIndex 223), ByShape.mark33, ByShape.mark223, ByShape.template502, [
       (EN.Certificate.SharedKeys.v25809,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v33185,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove945)]⟩,
     ⟨(blockIndex 33), (blockIndex 224), ByShape.mark33, ByShape.mark224, ByShape.template503, [
       (EN.Certificate.SharedKeys.v26654,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v33833,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove948)]⟩,
     ⟨(blockIndex 33), (blockIndex 225), ByShape.mark33, ByShape.mark225, ByShape.template503, [
       (EN.Certificate.SharedKeys.v26675,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v33857,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove948)]⟩,
     ⟨(blockIndex 33), (blockIndex 226), ByShape.mark33, ByShape.mark226, ByShape.template503, [
       (EN.Certificate.SharedKeys.v26678,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v33858,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove948)]⟩,
     ⟨(blockIndex 33), (blockIndex 227), ByShape.mark33, ByShape.mark227, ByShape.template503, [
       (EN.Certificate.SharedKeys.v26677,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v33859,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove948)]⟩,
     ⟨(blockIndex 33), (blockIndex 228), ByShape.mark33, ByShape.mark228, ByShape.template503, [
       (EN.Certificate.SharedKeys.v26676,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v33837,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove949)]⟩,
     ⟨(blockIndex 33), (blockIndex 229), ByShape.mark33, ByShape.mark229, ByShape.template503, [
       (EN.Certificate.SharedKeys.v26664,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v33844,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove948)]⟩,
     ⟨(blockIndex 33), (blockIndex 230), ByShape.mark33, ByShape.mark230, ByShape.template503, [
       (EN.Certificate.SharedKeys.v26673,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v33853,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove948)]⟩,
     ⟨(blockIndex 33), (blockIndex 231), ByShape.mark33, ByShape.mark231, ByShape.template503, [
       (EN.Certificate.SharedKeys.v26680,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v33860,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove948)]⟩,
     ⟨(blockIndex 33), (blockIndex 232), ByShape.mark33, ByShape.mark232, ByShape.template503, [
       (EN.Certificate.SharedKeys.v26679,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v33847,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove949)]⟩,
     ⟨(blockIndex 33), (blockIndex 233), ByShape.mark33, ByShape.mark233, ByShape.template503, [
       (EN.Certificate.SharedKeys.v26681,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v33855,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove948)]⟩,
     ⟨(blockIndex 33), (blockIndex 234), ByShape.mark33, ByShape.mark234, ByShape.template504, [
       (EN.Certificate.SharedKeys.v25923,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove313),
       (EN.Certificate.SharedKeys.v33241,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove956)]⟩,
     ⟨(blockIndex 33), (blockIndex 235), ByShape.mark33, ByShape.mark235, ByShape.template504, [
       (EN.Certificate.SharedKeys.v25934,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove314),
       (EN.Certificate.SharedKeys.v33265,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove956)]⟩,
     ⟨(blockIndex 33), (blockIndex 236), ByShape.mark33, ByShape.mark236, ByShape.template504, [
       (EN.Certificate.SharedKeys.v25938,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove314),
       (EN.Certificate.SharedKeys.v33266,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove956)]⟩,
     ⟨(blockIndex 33), (blockIndex 237), ByShape.mark33, ByShape.mark237, ByShape.template504, [
       (EN.Certificate.SharedKeys.v25937,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove314),
       (EN.Certificate.SharedKeys.v33267,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove956)]⟩,
     ⟨(blockIndex 33), (blockIndex 238), ByShape.mark33, ByShape.mark238, ByShape.template504, [
       (EN.Certificate.SharedKeys.v25922,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove314),
       (EN.Certificate.SharedKeys.v33251,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove956)]⟩,
     ⟨(blockIndex 33), (blockIndex 239), ByShape.mark33, ByShape.mark239, ByShape.template504, [
       (EN.Certificate.SharedKeys.v25931,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove314),
       (EN.Certificate.SharedKeys.v33260,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove956)]⟩,
     ⟨(blockIndex 33), (blockIndex 240), ByShape.mark33, ByShape.mark240, ByShape.template504, [
       (EN.Certificate.SharedKeys.v25932,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove313),
       (EN.Certificate.SharedKeys.v33230,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove956)]⟩,
     ⟨(blockIndex 33), (blockIndex 241), ByShape.mark33, ByShape.mark241, ByShape.template504, [
       (EN.Certificate.SharedKeys.v25936,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove314),
       (EN.Certificate.SharedKeys.v33268,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove956)]⟩,
     ⟨(blockIndex 33), (blockIndex 242), ByShape.mark33, ByShape.mark242, ByShape.template504, [
       (EN.Certificate.SharedKeys.v25935,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove314),
       (EN.Certificate.SharedKeys.v33262,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove956)]⟩,
     ⟨(blockIndex 33), (blockIndex 243), ByShape.mark33, ByShape.mark243, ByShape.template504, [
       (EN.Certificate.SharedKeys.v25939,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove314),
       (EN.Certificate.SharedKeys.v33263,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove956)]⟩,
     ⟨(blockIndex 33), (blockIndex 244), ByShape.mark33, ByShape.mark244, ByShape.template505, [
       (EN.Certificate.SharedKeys.v26908,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v33888,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove959)]⟩,
     ⟨(blockIndex 33), (blockIndex 245), ByShape.mark33, ByShape.mark245, ByShape.template505, [
       (EN.Certificate.SharedKeys.v26940,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v33912,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove959)]⟩,
     ⟨(blockIndex 33), (blockIndex 246), ByShape.mark33, ByShape.mark246, ByShape.template505, [
       (EN.Certificate.SharedKeys.v26943,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v33913,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove959)]⟩,
     ⟨(blockIndex 33), (blockIndex 247), ByShape.mark33, ByShape.mark247, ByShape.template505, [
       (EN.Certificate.SharedKeys.v26942,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v33914,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove959)]⟩,
     ⟨(blockIndex 33), (blockIndex 248), ByShape.mark33, ByShape.mark248, ByShape.template505, [
       (EN.Certificate.SharedKeys.v26941,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v33892,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove960)]⟩,
     ⟨(blockIndex 33), (blockIndex 249), ByShape.mark33, ByShape.mark249, ByShape.template505, [
       (EN.Certificate.SharedKeys.v26919,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v33899,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove959)]⟩,
     ⟨(blockIndex 33), (blockIndex 250), ByShape.mark33, ByShape.mark250, ByShape.template505, [
       (EN.Certificate.SharedKeys.v26938,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v33908,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove959)]⟩,
     ⟨(blockIndex 33), (blockIndex 251), ByShape.mark33, ByShape.mark251, ByShape.template505, [
       (EN.Certificate.SharedKeys.v26929,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v33880,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove959)]⟩,
     ⟨(blockIndex 33), (blockIndex 252), ByShape.mark33, ByShape.mark252, ByShape.template505, [
       (EN.Certificate.SharedKeys.v26945,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v33915,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove959)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives7264
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives7296


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 33), (blockIndex 253), ByShape.mark33, ByShape.mark253, ByShape.template505, [
      (EN.Certificate.SharedKeys.v26944,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove316),
      (EN.Certificate.SharedKeys.v33902,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove960)]⟩,
     ⟨(blockIndex 33), (blockIndex 254), ByShape.mark33, ByShape.mark254, ByShape.template505, [
       (EN.Certificate.SharedKeys.v26946,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v33910,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove959)]⟩,
     ⟨(blockIndex 33), (blockIndex 255), ByShape.mark33, ByShape.mark255, ByShape.template506, [
       (EN.Certificate.SharedKeys.v26162,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove464),
       (EN.Certificate.SharedKeys.v33376,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1118)]⟩,
     ⟨(blockIndex 33), (blockIndex 256), ByShape.mark33, ByShape.mark256, ByShape.template506, [
       (EN.Certificate.SharedKeys.v26178,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove464),
       (EN.Certificate.SharedKeys.v33401,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1118)]⟩,
     ⟨(blockIndex 33), (blockIndex 257), ByShape.mark33, ByShape.mark257, ByShape.template506, [
       (EN.Certificate.SharedKeys.v26174,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove464),
       (EN.Certificate.SharedKeys.v33400,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1118)]⟩,
     ⟨(blockIndex 33), (blockIndex 258), ByShape.mark33, ByShape.mark258, ByShape.template506, [
       (EN.Certificate.SharedKeys.v26177,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove464),
       (EN.Certificate.SharedKeys.v33402,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1118)]⟩,
     ⟨(blockIndex 33), (blockIndex 259), ByShape.mark33, ByShape.mark259, ByShape.template506, [
       (EN.Certificate.SharedKeys.v26172,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove464),
       (EN.Certificate.SharedKeys.v33386,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1118)]⟩,
     ⟨(blockIndex 33), (blockIndex 260), ByShape.mark33, ByShape.mark260, ByShape.template506, [
       (EN.Certificate.SharedKeys.v26171,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove464),
       (EN.Certificate.SharedKeys.v33395,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1118)]⟩,
     ⟨(blockIndex 33), (blockIndex 261), ByShape.mark33, ByShape.mark261, ByShape.template506, [
       (EN.Certificate.SharedKeys.v26176,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove464),
       (EN.Certificate.SharedKeys.v33403,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1118)]⟩,
     ⟨(blockIndex 33), (blockIndex 262), ByShape.mark33, ByShape.mark262, ByShape.template506, [
       (EN.Certificate.SharedKeys.v26175,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove464),
       (EN.Certificate.SharedKeys.v33397,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1118)]⟩,
     ⟨(blockIndex 33), (blockIndex 263), ByShape.mark33, ByShape.mark263, ByShape.template506, [
       (EN.Certificate.SharedKeys.v26179,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove464),
       (EN.Certificate.SharedKeys.v33398,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1118)]⟩,
     ⟨(blockIndex 33), (blockIndex 264), ByShape.mark33, ByShape.mark264, ByShape.template507, [
       (EN.Certificate.SharedKeys.v27015,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove467),
       (EN.Certificate.SharedKeys.v33934,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1121)]⟩,
     ⟨(blockIndex 33), (blockIndex 265), ByShape.mark33, ByShape.mark265, ByShape.template507, [
       (EN.Certificate.SharedKeys.v27027,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove467),
       (EN.Certificate.SharedKeys.v33959,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1121)]⟩,
     ⟨(blockIndex 33), (blockIndex 266), ByShape.mark33, ByShape.mark266, ByShape.template507, [
       (EN.Certificate.SharedKeys.v27024,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove467),
       (EN.Certificate.SharedKeys.v33958,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1121)]⟩,
     ⟨(blockIndex 33), (blockIndex 267), ByShape.mark33, ByShape.mark267, ByShape.template507, [
       (EN.Certificate.SharedKeys.v27026,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove467),
       (EN.Certificate.SharedKeys.v33960,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1121)]⟩,
     ⟨(blockIndex 33), (blockIndex 268), ByShape.mark33, ByShape.mark268, ByShape.template507, [
       (EN.Certificate.SharedKeys.v27025,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove467),
       (EN.Certificate.SharedKeys.v33938,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1122)]⟩,
     ⟨(blockIndex 33), (blockIndex 269), ByShape.mark33, ByShape.mark269, ByShape.template507, [
       (EN.Certificate.SharedKeys.v27022,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove467),
       (EN.Certificate.SharedKeys.v33945,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1121)]⟩,
     ⟨(blockIndex 33), (blockIndex 270), ByShape.mark33, ByShape.mark270, ByShape.template507, [
       (EN.Certificate.SharedKeys.v27021,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove467),
       (EN.Certificate.SharedKeys.v33954,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1121)]⟩,
     ⟨(blockIndex 33), (blockIndex 271), ByShape.mark33, ByShape.mark271, ByShape.template507, [
       (EN.Certificate.SharedKeys.v27029,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove467),
       (EN.Certificate.SharedKeys.v33961,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1121)]⟩,
     ⟨(blockIndex 33), (blockIndex 272), ByShape.mark33, ByShape.mark272, ByShape.template507, [
       (EN.Certificate.SharedKeys.v27028,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove467),
       (EN.Certificate.SharedKeys.v33948,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1122)]⟩,
     ⟨(blockIndex 33), (blockIndex 273), ByShape.mark33, ByShape.mark273, ByShape.template507, [
       (EN.Certificate.SharedKeys.v27030,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove467),
       (EN.Certificate.SharedKeys.v33956,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1121)]⟩,
     ⟨(blockIndex 33), (blockIndex 274), ByShape.mark33, ByShape.mark274, ByShape.template508, [
       (EN.Certificate.SharedKeys.v26318,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove473),
       (EN.Certificate.SharedKeys.v33454,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1129)]⟩,
     ⟨(blockIndex 33), (blockIndex 275), ByShape.mark33, ByShape.mark275, ByShape.template508, [
       (EN.Certificate.SharedKeys.v26342,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove473),
       (EN.Certificate.SharedKeys.v33479,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1129)]⟩,
     ⟨(blockIndex 33), (blockIndex 276), ByShape.mark33, ByShape.mark276, ByShape.template508, [
       (EN.Certificate.SharedKeys.v26340,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove473),
       (EN.Certificate.SharedKeys.v33478,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1129)]⟩,
     ⟨(blockIndex 33), (blockIndex 277), ByShape.mark33, ByShape.mark277, ByShape.template508, [
       (EN.Certificate.SharedKeys.v26341,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove473),
       (EN.Certificate.SharedKeys.v33480,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1129)]⟩,
     ⟨(blockIndex 33), (blockIndex 278), ByShape.mark33, ByShape.mark278, ByShape.template508, [
       (EN.Certificate.SharedKeys.v26338,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove473),
       (EN.Certificate.SharedKeys.v33464,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1129)]⟩,
     ⟨(blockIndex 33), (blockIndex 279), ByShape.mark33, ByShape.mark279, ByShape.template508, [
       (EN.Certificate.SharedKeys.v26337,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove473),
       (EN.Certificate.SharedKeys.v33473,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1129)]⟩,
     ⟨(blockIndex 33), (blockIndex 280), ByShape.mark33, ByShape.mark280, ByShape.template508, [
       (EN.Certificate.SharedKeys.v26328,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove473),
       (EN.Certificate.SharedKeys.v33443,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1129)]⟩,
     ⟨(blockIndex 33), (blockIndex 281), ByShape.mark33, ByShape.mark281, ByShape.template508, [
       (EN.Certificate.SharedKeys.v26344,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove473),
       (EN.Certificate.SharedKeys.v33481,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1129)]⟩,
     ⟨(blockIndex 33), (blockIndex 282), ByShape.mark33, ByShape.mark282, ByShape.template508, [
       (EN.Certificate.SharedKeys.v26343,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove473),
       (EN.Certificate.SharedKeys.v33475,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1129)]⟩,
     ⟨(blockIndex 33), (blockIndex 283), ByShape.mark33, ByShape.mark283, ByShape.template508, [
       (EN.Certificate.SharedKeys.v26345,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove473),
       (EN.Certificate.SharedKeys.v33476,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1129)]⟩,
     ⟨(blockIndex 33), (blockIndex 284), ByShape.mark33, ByShape.mark284, ByShape.template509, [
       (EN.Certificate.SharedKeys.v27121,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove476),
       (EN.Certificate.SharedKeys.v33985,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1132)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives7296
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives7328


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 33), (blockIndex 285), ByShape.mark33, ByShape.mark285, ByShape.template509, [
      (EN.Certificate.SharedKeys.v27155,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove476),
      (EN.Certificate.SharedKeys.v34010,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1132)]⟩,
     ⟨(blockIndex 33), (blockIndex 286), ByShape.mark33, ByShape.mark286, ByShape.template509, [
       (EN.Certificate.SharedKeys.v27154,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove476),
       (EN.Certificate.SharedKeys.v34009,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1132)]⟩,
     ⟨(blockIndex 33), (blockIndex 287), ByShape.mark33, ByShape.mark287, ByShape.template509, [
       (EN.Certificate.SharedKeys.v27156,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove476),
       (EN.Certificate.SharedKeys.v34011,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1132)]⟩,
     ⟨(blockIndex 33), (blockIndex 288), ByShape.mark33, ByShape.mark288, ByShape.template509, [
       (EN.Certificate.SharedKeys.v27153,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove476),
       (EN.Certificate.SharedKeys.v33989,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1133)]⟩,
     ⟨(blockIndex 33), (blockIndex 289), ByShape.mark33, ByShape.mark289, ByShape.template509, [
       (EN.Certificate.SharedKeys.v27142,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove476),
       (EN.Certificate.SharedKeys.v33996,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1132)]⟩,
     ⟨(blockIndex 33), (blockIndex 290), ByShape.mark33, ByShape.mark290, ByShape.template509, [
       (EN.Certificate.SharedKeys.v27151,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove476),
       (EN.Certificate.SharedKeys.v34005,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1132)]⟩,
     ⟨(blockIndex 33), (blockIndex 291), ByShape.mark33, ByShape.mark291, ByShape.template509, [
       (EN.Certificate.SharedKeys.v27132,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove476),
       (EN.Certificate.SharedKeys.v33978,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1132)]⟩,
     ⟨(blockIndex 33), (blockIndex 292), ByShape.mark33, ByShape.mark292, ByShape.template509, [
       (EN.Certificate.SharedKeys.v27159,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove476),
       (EN.Certificate.SharedKeys.v34012,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1132)]⟩,
     ⟨(blockIndex 33), (blockIndex 293), ByShape.mark33, ByShape.mark293, ByShape.template509, [
       (EN.Certificate.SharedKeys.v27157,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove476),
       (EN.Certificate.SharedKeys.v33999,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1133)]⟩,
     ⟨(blockIndex 33), (blockIndex 294), ByShape.mark33, ByShape.mark294, ByShape.template509, [
       (EN.Certificate.SharedKeys.v27158,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove476),
       (EN.Certificate.SharedKeys.v34007,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1132)]⟩,
     ⟨(blockIndex 33), (blockIndex 295), ByShape.mark33, ByShape.mark295, ByShape.template510, [
       (EN.Certificate.SharedKeys.v30521,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove494),
       (EN.Certificate.SharedKeys.v34070,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1158)]⟩,
     ⟨(blockIndex 33), (blockIndex 296), ByShape.mark33, ByShape.mark296, ByShape.template510, [
       (EN.Certificate.SharedKeys.v30542,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove494),
       (EN.Certificate.SharedKeys.v34085,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1158)]⟩,
     ⟨(blockIndex 33), (blockIndex 297), ByShape.mark33, ByShape.mark297, ByShape.template510, [
       (EN.Certificate.SharedKeys.v30543,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove494),
       (EN.Certificate.SharedKeys.v34086,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1158)]⟩,
     ⟨(blockIndex 33), (blockIndex 298), ByShape.mark33, ByShape.mark298, ByShape.template510, [
       (EN.Certificate.SharedKeys.v30544,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove494),
       (EN.Certificate.SharedKeys.v34087,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1158)]⟩,
     ⟨(blockIndex 33), (blockIndex 299), ByShape.mark33, ByShape.mark299, ByShape.template510, [
       (EN.Certificate.SharedKeys.v30531,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove494),
       (EN.Certificate.SharedKeys.v34077,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1158)]⟩,
     ⟨(blockIndex 33), (blockIndex 300), ByShape.mark33, ByShape.mark300, ByShape.template510, [
       (EN.Certificate.SharedKeys.v30540,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove494),
       (EN.Certificate.SharedKeys.v34083,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1158)]⟩,
     ⟨(blockIndex 33), (blockIndex 301), ByShape.mark33, ByShape.mark301, ByShape.template510, [
       (EN.Certificate.SharedKeys.v30548,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove494),
       (EN.Certificate.SharedKeys.v34088,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1158)]⟩,
     ⟨(blockIndex 33), (blockIndex 302), ByShape.mark33, ByShape.mark302, ByShape.template510, [
       (EN.Certificate.SharedKeys.v30545,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove494),
       (EN.Certificate.SharedKeys.v34032,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1158)]⟩,
     ⟨(blockIndex 33), (blockIndex 303), ByShape.mark33, ByShape.mark303, ByShape.template510, [
       (EN.Certificate.SharedKeys.v30546,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove494),
       (EN.Certificate.SharedKeys.v34043,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1158)]⟩,
     ⟨(blockIndex 33), (blockIndex 304), ByShape.mark33, ByShape.mark304, ByShape.template510, [
       (EN.Certificate.SharedKeys.v30547,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove494),
       (EN.Certificate.SharedKeys.v34053,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1158)]⟩,
     ⟨(blockIndex 33), (blockIndex 305), ByShape.mark33, ByShape.mark305, ByShape.template511, [
       (EN.Certificate.SharedKeys.v31019,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove496),
       (EN.Certificate.SharedKeys.v34252,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1161)]⟩,
     ⟨(blockIndex 33), (blockIndex 306), ByShape.mark33, ByShape.mark306, ByShape.template511, [
       (EN.Certificate.SharedKeys.v31043,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove496),
       (EN.Certificate.SharedKeys.v34267,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1161)]⟩,
     ⟨(blockIndex 33), (blockIndex 307), ByShape.mark33, ByShape.mark307, ByShape.template511, [
       (EN.Certificate.SharedKeys.v31044,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove496),
       (EN.Certificate.SharedKeys.v34268,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1161)]⟩,
     ⟨(blockIndex 33), (blockIndex 308), ByShape.mark33, ByShape.mark308, ByShape.template511, [
       (EN.Certificate.SharedKeys.v31045,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove496),
       (EN.Certificate.SharedKeys.v34269,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1161)]⟩,
     ⟨(blockIndex 33), (blockIndex 309), ByShape.mark33, ByShape.mark309, ByShape.template511, [
       (EN.Certificate.SharedKeys.v31042,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove496),
       (EN.Certificate.SharedKeys.v34202,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1161)]⟩,
     ⟨(blockIndex 33), (blockIndex 310), ByShape.mark33, ByShape.mark310, ByShape.template511, [
       (EN.Certificate.SharedKeys.v31030,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove496),
       (EN.Certificate.SharedKeys.v34259,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1161)]⟩,
     ⟨(blockIndex 33), (blockIndex 311), ByShape.mark33, ByShape.mark311, ByShape.template511, [
       (EN.Certificate.SharedKeys.v31040,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove496),
       (EN.Certificate.SharedKeys.v34265,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1161)]⟩,
     ⟨(blockIndex 33), (blockIndex 312), ByShape.mark33, ByShape.mark312, ByShape.template511, [
       (EN.Certificate.SharedKeys.v31049,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove496),
       (EN.Certificate.SharedKeys.v34270,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1161)]⟩,
     ⟨(blockIndex 33), (blockIndex 313), ByShape.mark33, ByShape.mark313, ByShape.template511, [
       (EN.Certificate.SharedKeys.v31046,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove496),
       (EN.Certificate.SharedKeys.v34214,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1161)]⟩,
     ⟨(blockIndex 33), (blockIndex 314), ByShape.mark33, ByShape.mark314, ByShape.template511, [
       (EN.Certificate.SharedKeys.v31047,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove496),
       (EN.Certificate.SharedKeys.v34225,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1161)]⟩,
     ⟨(blockIndex 33), (blockIndex 315), ByShape.mark33, ByShape.mark315, ByShape.template511, [
       (EN.Certificate.SharedKeys.v31048,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove496),
       (EN.Certificate.SharedKeys.v34235,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1161)]⟩,
     ⟨(blockIndex 33), (blockIndex 316), ByShape.mark33, ByShape.mark316, ByShape.template512, [
       (EN.Certificate.SharedKeys.v30588,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove502),
       (EN.Certificate.SharedKeys.v34161,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1172)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives7328
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives7360


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 33), (blockIndex 317), ByShape.mark33, ByShape.mark317, ByShape.template512, [
      (EN.Certificate.SharedKeys.v30606,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove502),
      (EN.Certificate.SharedKeys.v34176,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1172)]⟩,
     ⟨(blockIndex 33), (blockIndex 318), ByShape.mark33, ByShape.mark318, ByShape.template512, [
       (EN.Certificate.SharedKeys.v30607,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove502),
       (EN.Certificate.SharedKeys.v34177,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1172)]⟩,
     ⟨(blockIndex 33), (blockIndex 319), ByShape.mark33, ByShape.mark319, ByShape.template512, [
       (EN.Certificate.SharedKeys.v30608,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove502),
       (EN.Certificate.SharedKeys.v34178,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1172)]⟩,
     ⟨(blockIndex 33), (blockIndex 320), ByShape.mark33, ByShape.mark320, ByShape.template512, [
       (EN.Certificate.SharedKeys.v30598,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove502),
       (EN.Certificate.SharedKeys.v34168,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1172)]⟩,
     ⟨(blockIndex 33), (blockIndex 321), ByShape.mark33, ByShape.mark321, ByShape.template512, [
       (EN.Certificate.SharedKeys.v30604,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove502),
       (EN.Certificate.SharedKeys.v34174,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1172)]⟩,
     ⟨(blockIndex 33), (blockIndex 322), ByShape.mark33, ByShape.mark322, ByShape.template512, [
       (EN.Certificate.SharedKeys.v30588,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove503),
       (EN.Certificate.SharedKeys.v34111,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1172)]⟩,
     ⟨(blockIndex 33), (blockIndex 323), ByShape.mark33, ByShape.mark323, ByShape.template512, [
       (EN.Certificate.SharedKeys.v30609,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove502),
       (EN.Certificate.SharedKeys.v34179,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1172)]⟩,
     ⟨(blockIndex 33), (blockIndex 324), ByShape.mark33, ByShape.mark324, ByShape.template512, [
       (EN.Certificate.SharedKeys.v30606,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove503),
       (EN.Certificate.SharedKeys.v34123,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1172)]⟩,
     ⟨(blockIndex 33), (blockIndex 325), ByShape.mark33, ByShape.mark325, ByShape.template512, [
       (EN.Certificate.SharedKeys.v30607,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove503),
       (EN.Certificate.SharedKeys.v34134,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1172)]⟩,
     ⟨(blockIndex 33), (blockIndex 326), ByShape.mark33, ByShape.mark326, ByShape.template512, [
       (EN.Certificate.SharedKeys.v30608,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove503),
       (EN.Certificate.SharedKeys.v34144,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1172)]⟩,
     ⟨(blockIndex 33), (blockIndex 327), ByShape.mark33, ByShape.mark327, ByShape.template513, [
       (EN.Certificate.SharedKeys.v31098,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove505),
       (EN.Certificate.SharedKeys.v34357,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1177)]⟩,
     ⟨(blockIndex 33), (blockIndex 328), ByShape.mark33, ByShape.mark328, ByShape.template513, [
       (EN.Certificate.SharedKeys.v31119,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove505),
       (EN.Certificate.SharedKeys.v34372,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1177)]⟩,
     ⟨(blockIndex 33), (blockIndex 329), ByShape.mark33, ByShape.mark329, ByShape.template513, [
       (EN.Certificate.SharedKeys.v31120,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove505),
       (EN.Certificate.SharedKeys.v34373,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1177)]⟩,
     ⟨(blockIndex 33), (blockIndex 330), ByShape.mark33, ByShape.mark330, ByShape.template513, [
       (EN.Certificate.SharedKeys.v31121,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove505),
       (EN.Certificate.SharedKeys.v34374,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1177)]⟩,
     ⟨(blockIndex 33), (blockIndex 331), ByShape.mark33, ByShape.mark331, ByShape.template513, [
       (EN.Certificate.SharedKeys.v31118,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove505),
       (EN.Certificate.SharedKeys.v34307,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1177)]⟩,
     ⟨(blockIndex 33), (blockIndex 332), ByShape.mark33, ByShape.mark332, ByShape.template513, [
       (EN.Certificate.SharedKeys.v31109,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove505),
       (EN.Certificate.SharedKeys.v34364,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1177)]⟩,
     ⟨(blockIndex 33), (blockIndex 333), ByShape.mark33, ByShape.mark333, ByShape.template513, [
       (EN.Certificate.SharedKeys.v31116,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove505),
       (EN.Certificate.SharedKeys.v34370,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1177)]⟩,
     ⟨(blockIndex 33), (blockIndex 334), ByShape.mark33, ByShape.mark334, ByShape.template513, [
       (EN.Certificate.SharedKeys.v31098,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove506),
       (EN.Certificate.SharedKeys.v34294,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1177)]⟩,
     ⟨(blockIndex 33), (blockIndex 335), ByShape.mark33, ByShape.mark335, ByShape.template513, [
       (EN.Certificate.SharedKeys.v31122,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove505),
       (EN.Certificate.SharedKeys.v34375,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1177)]⟩,
     ⟨(blockIndex 33), (blockIndex 336), ByShape.mark33, ByShape.mark336, ByShape.template513, [
       (EN.Certificate.SharedKeys.v31119,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove506),
       (EN.Certificate.SharedKeys.v34319,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1177)]⟩,
     ⟨(blockIndex 33), (blockIndex 337), ByShape.mark33, ByShape.mark337, ByShape.template513, [
       (EN.Certificate.SharedKeys.v31120,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove506),
       (EN.Certificate.SharedKeys.v34330,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1177)]⟩,
     ⟨(blockIndex 33), (blockIndex 338), ByShape.mark33, ByShape.mark338, ByShape.template513, [
       (EN.Certificate.SharedKeys.v31121,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove506),
       (EN.Certificate.SharedKeys.v34340,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1177)]⟩,
     ⟨(blockIndex 34), (blockIndex 34), ByShape.mark34, ByShape.mark34, ByShape.template480, [
       (EN.Certificate.SharedKeys.v16601,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove79),
       (EN.Certificate.SharedKeys.v25203,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove739)]⟩,
     ⟨(blockIndex 34), (blockIndex 35), ByShape.mark34, ByShape.mark35, ByShape.template481, [
       (EN.Certificate.SharedKeys.v06584,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 34), (blockIndex 36), ByShape.mark34, ByShape.mark36, ByShape.template480, [
       (EN.Certificate.SharedKeys.v16605,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove79),
       (EN.Certificate.SharedKeys.v25209,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove739)]⟩,
     ⟨(blockIndex 34), (blockIndex 37), ByShape.mark34, ByShape.mark37, ByShape.template482, [
       (EN.Certificate.SharedKeys.v17355,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove81),
       (EN.Certificate.SharedKeys.v25395,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove742)]⟩,
     ⟨(blockIndex 34), (blockIndex 38), ByShape.mark34, ByShape.mark38, ByShape.template482, [
       (EN.Certificate.SharedKeys.v17376,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove81),
       (EN.Certificate.SharedKeys.v25404,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove741)]⟩,
     ⟨(blockIndex 34), (blockIndex 39), ByShape.mark34, ByShape.mark39, ByShape.template482, [
       (EN.Certificate.SharedKeys.v17377,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove81),
       (EN.Certificate.SharedKeys.v25418,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove742)]⟩,
     ⟨(blockIndex 34), (blockIndex 40), ByShape.mark34, ByShape.mark40, ByShape.template482, [
       (EN.Certificate.SharedKeys.v17378,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove81),
       (EN.Certificate.SharedKeys.v25419,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove742)]⟩,
     ⟨(blockIndex 34), (blockIndex 41), ByShape.mark34, ByShape.mark41, ByShape.template482, [
       (EN.Certificate.SharedKeys.v17378,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove82),
       (EN.Certificate.SharedKeys.v25412,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove741)]⟩,
     ⟨(blockIndex 34), (blockIndex 42), ByShape.mark34, ByShape.mark42, ByShape.template482, [
       (EN.Certificate.SharedKeys.v17362,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove81),
       (EN.Certificate.SharedKeys.v25409,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove742)]⟩,
     ⟨(blockIndex 34), (blockIndex 43), ByShape.mark34, ByShape.mark43, ByShape.template482, [
       (EN.Certificate.SharedKeys.v17369,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove81),
       (EN.Certificate.SharedKeys.v25417,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove742)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives7360
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives7392


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 34), (blockIndex 44), ByShape.mark34, ByShape.mark44, ByShape.template482, [
      (EN.Certificate.SharedKeys.v17369,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove82),
      (EN.Certificate.SharedKeys.v25400,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove742)]⟩,
     ⟨(blockIndex 34), (blockIndex 45), ByShape.mark34, ByShape.mark45, ByShape.template482, [
       (EN.Certificate.SharedKeys.v17379,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove81),
       (EN.Certificate.SharedKeys.v25421,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove742)]⟩,
     ⟨(blockIndex 34), (blockIndex 46), ByShape.mark34, ByShape.mark46, ByShape.template483, [
       (EN.Certificate.SharedKeys.v06428,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 34), (blockIndex 47), ByShape.mark34, ByShape.mark47, ByShape.template484, [
       (EN.Certificate.SharedKeys.v18413,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove92),
       (EN.Certificate.SharedKeys.v27731,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove748)]⟩,
     ⟨(blockIndex 34), (blockIndex 48), ByShape.mark34, ByShape.mark48, ByShape.template483, [
       (EN.Certificate.SharedKeys.v06561,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 34), (blockIndex 49), ByShape.mark34, ByShape.mark49, ByShape.template484, [
       (EN.Certificate.SharedKeys.v18416,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove93),
       (EN.Certificate.SharedKeys.v27733,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove749)]⟩,
     ⟨(blockIndex 34), (blockIndex 50), ByShape.mark34, ByShape.mark50, ByShape.template483, [
       (EN.Certificate.SharedKeys.v06568,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 34), (blockIndex 51), ByShape.mark34, ByShape.mark51, ByShape.template484, [
       (EN.Certificate.SharedKeys.v18427,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove92),
       (EN.Certificate.SharedKeys.v27739,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove748)]⟩,
     ⟨(blockIndex 34), (blockIndex 52), ByShape.mark34, ByShape.mark52, ByShape.template483, [
       (EN.Certificate.SharedKeys.v06575,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 34), (blockIndex 53), ByShape.mark34, ByShape.mark53, ByShape.template484, [
       (EN.Certificate.SharedKeys.v18428,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove92),
       (EN.Certificate.SharedKeys.v27741,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove749)]⟩,
     ⟨(blockIndex 34), (blockIndex 54), ByShape.mark34, ByShape.mark54, ByShape.template483, [
       (EN.Certificate.SharedKeys.v06477,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 34), (blockIndex 55), ByShape.mark34, ByShape.mark55, ByShape.template484, [
       (EN.Certificate.SharedKeys.v18409,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove92),
       (EN.Certificate.SharedKeys.v27745,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove748)]⟩,
     ⟨(blockIndex 34), (blockIndex 56), ByShape.mark34, ByShape.mark56, ByShape.template483, [
       (EN.Certificate.SharedKeys.v06519,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 34), (blockIndex 57), ByShape.mark34, ByShape.mark57, ByShape.template484, [
       (EN.Certificate.SharedKeys.v18420,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove92),
       (EN.Certificate.SharedKeys.v27749,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove748)]⟩,
     ⟨(blockIndex 34), (blockIndex 58), ByShape.mark34, ByShape.mark58, ByShape.template483, [
       (EN.Certificate.SharedKeys.v06582,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 34), (blockIndex 59), ByShape.mark34, ByShape.mark59, ByShape.template484, [
       (EN.Certificate.SharedKeys.v18422,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove93),
       (EN.Certificate.SharedKeys.v27751,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove748)]⟩,
     ⟨(blockIndex 34), (blockIndex 60), ByShape.mark34, ByShape.mark60, ByShape.template484, [
       (EN.Certificate.SharedKeys.v18426,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove92),
       (EN.Certificate.SharedKeys.v27750,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove748)]⟩,
     ⟨(blockIndex 34), (blockIndex 61), ByShape.mark34, ByShape.mark61, ByShape.template485, [
       (EN.Certificate.SharedKeys.v19469,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove96),
       (EN.Certificate.SharedKeys.v27874,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove751)]⟩,
     ⟨(blockIndex 34), (blockIndex 62), ByShape.mark34, ByShape.mark62, ByShape.template485, [
       (EN.Certificate.SharedKeys.v19488,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove96),
       (EN.Certificate.SharedKeys.v27884,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove751)]⟩,
     ⟨(blockIndex 34), (blockIndex 63), ByShape.mark34, ByShape.mark63, ByShape.template485, [
       (EN.Certificate.SharedKeys.v19489,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove96),
       (EN.Certificate.SharedKeys.v27901,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove751)]⟩,
     ⟨(blockIndex 34), (blockIndex 64), ByShape.mark34, ByShape.mark64, ByShape.template485, [
       (EN.Certificate.SharedKeys.v19490,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove96),
       (EN.Certificate.SharedKeys.v27908,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove751)]⟩,
     ⟨(blockIndex 34), (blockIndex 65), ByShape.mark34, ByShape.mark65, ByShape.template485, [
       (EN.Certificate.SharedKeys.v19489,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove97),
       (EN.Certificate.SharedKeys.v27893,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove751)]⟩,
     ⟨(blockIndex 34), (blockIndex 66), ByShape.mark34, ByShape.mark66, ByShape.template485, [
       (EN.Certificate.SharedKeys.v19476,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove96),
       (EN.Certificate.SharedKeys.v27914,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove751)]⟩,
     ⟨(blockIndex 34), (blockIndex 67), ByShape.mark34, ByShape.mark67, ByShape.template485, [
       (EN.Certificate.SharedKeys.v19482,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove96),
       (EN.Certificate.SharedKeys.v27920,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove751)]⟩,
     ⟨(blockIndex 34), (blockIndex 68), ByShape.mark34, ByShape.mark68, ByShape.template485, [
       (EN.Certificate.SharedKeys.v19491,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove96),
       (EN.Certificate.SharedKeys.v27922,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove751)]⟩,
     ⟨(blockIndex 34), (blockIndex 69), ByShape.mark34, ByShape.mark69, ByShape.template485, [
       (EN.Certificate.SharedKeys.v19491,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove97),
       (EN.Certificate.SharedKeys.v27921,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove751)]⟩,
     ⟨(blockIndex 34), (blockIndex 70), ByShape.mark34, ByShape.mark70, ByShape.template486, [
       (EN.Certificate.SharedKeys.v18682,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove110),
       (EN.Certificate.SharedKeys.v28370,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove761)]⟩,
     ⟨(blockIndex 34), (blockIndex 71), ByShape.mark34, ByShape.mark71, ByShape.template486, [
       (EN.Certificate.SharedKeys.v18697,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove110),
       (EN.Certificate.SharedKeys.v28399,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove761)]⟩,
     ⟨(blockIndex 34), (blockIndex 72), ByShape.mark34, ByShape.mark72, ByShape.template486, [
       (EN.Certificate.SharedKeys.v18698,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove110),
       (EN.Certificate.SharedKeys.v28400,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove761)]⟩,
     ⟨(blockIndex 34), (blockIndex 73), ByShape.mark34, ByShape.mark73, ByShape.template486, [
       (EN.Certificate.SharedKeys.v18699,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove110),
       (EN.Certificate.SharedKeys.v28401,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove761)]⟩,
     ⟨(blockIndex 34), (blockIndex 74), ByShape.mark34, ByShape.mark74, ByShape.template486, [
       (EN.Certificate.SharedKeys.v18682,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove111),
       (EN.Certificate.SharedKeys.v28389,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove761)]⟩,
     ⟨(blockIndex 34), (blockIndex 75), ByShape.mark34, ByShape.mark75, ByShape.template486, [
       (EN.Certificate.SharedKeys.v18690,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove111),
       (EN.Certificate.SharedKeys.v28398,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove761)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives7392
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives7424


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 34), (blockIndex 76), ByShape.mark34, ByShape.mark76, ByShape.template486, [
      (EN.Certificate.SharedKeys.v18690,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove110),
      (EN.Certificate.SharedKeys.v28380,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove761)]⟩,
     ⟨(blockIndex 34), (blockIndex 77), ByShape.mark34, ByShape.mark77, ByShape.template486, [
       (EN.Certificate.SharedKeys.v18698,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove111),
       (EN.Certificate.SharedKeys.v28404,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove761)]⟩,
     ⟨(blockIndex 34), (blockIndex 78), ByShape.mark34, ByShape.mark78, ByShape.template486, [
       (EN.Certificate.SharedKeys.v18699,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove111),
       (EN.Certificate.SharedKeys.v28402,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove761)]⟩,
     ⟨(blockIndex 34), (blockIndex 79), ByShape.mark34, ByShape.mark79, ByShape.template487, [
       (EN.Certificate.SharedKeys.v19664,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove116),
       (EN.Certificate.SharedKeys.v29042,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove764)]⟩,
     ⟨(blockIndex 34), (blockIndex 80), ByShape.mark34, ByShape.mark80, ByShape.template487, [
       (EN.Certificate.SharedKeys.v19699,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove116),
       (EN.Certificate.SharedKeys.v29052,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove763)]⟩,
     ⟨(blockIndex 34), (blockIndex 81), ByShape.mark34, ByShape.mark81, ByShape.template487, [
       (EN.Certificate.SharedKeys.v19701,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove116),
       (EN.Certificate.SharedKeys.v29068,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove764)]⟩,
     ⟨(blockIndex 34), (blockIndex 82), ByShape.mark34, ByShape.mark82, ByShape.template487, [
       (EN.Certificate.SharedKeys.v19702,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove116),
       (EN.Certificate.SharedKeys.v29069,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove764)]⟩,
     ⟨(blockIndex 34), (blockIndex 83), ByShape.mark34, ByShape.mark83, ByShape.template487, [
       (EN.Certificate.SharedKeys.v19700,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove116),
       (EN.Certificate.SharedKeys.v29061,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove763)]⟩,
     ⟨(blockIndex 34), (blockIndex 84), ByShape.mark34, ByShape.mark84, ByShape.template487, [
       (EN.Certificate.SharedKeys.v19674,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove116),
       (EN.Certificate.SharedKeys.v29058,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove764)]⟩,
     ⟨(blockIndex 34), (blockIndex 85), ByShape.mark34, ByShape.mark85, ByShape.template487, [
       (EN.Certificate.SharedKeys.v19691,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove116),
       (EN.Certificate.SharedKeys.v29067,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove764)]⟩,
     ⟨(blockIndex 34), (blockIndex 86), ByShape.mark34, ByShape.mark86, ByShape.template487, [
       (EN.Certificate.SharedKeys.v19683,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove116),
       (EN.Certificate.SharedKeys.v29048,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove764)]⟩,
     ⟨(blockIndex 34), (blockIndex 87), ByShape.mark34, ByShape.mark87, ByShape.template487, [
       (EN.Certificate.SharedKeys.v19704,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove116),
       (EN.Certificate.SharedKeys.v29072,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove764)]⟩,
     ⟨(blockIndex 34), (blockIndex 88), ByShape.mark34, ByShape.mark88, ByShape.template487, [
       (EN.Certificate.SharedKeys.v19703,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove116),
       (EN.Certificate.SharedKeys.v29070,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0005.maskMove764)]⟩,
     ⟨(blockIndex 34), (blockIndex 89), ByShape.mark34, ByShape.mark89, ByShape.template488, [
       (EN.Certificate.SharedKeys.v06427,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 34), (blockIndex 90), ByShape.mark34, ByShape.mark90, ByShape.template489, [
       (EN.Certificate.SharedKeys.v18515,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove139),
       (EN.Certificate.SharedKeys.v28480,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove781)]⟩,
     ⟨(blockIndex 34), (blockIndex 91), ByShape.mark34, ByShape.mark91, ByShape.template488, [
       (EN.Certificate.SharedKeys.v06560,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 34), (blockIndex 92), ByShape.mark34, ByShape.mark92, ByShape.template489, [
       (EN.Certificate.SharedKeys.v18540,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove139),
       (EN.Certificate.SharedKeys.v28500,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove781)]⟩,
     ⟨(blockIndex 34), (blockIndex 93), ByShape.mark34, ByShape.mark93, ByShape.template488, [
       (EN.Certificate.SharedKeys.v06567,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 34), (blockIndex 94), ByShape.mark34, ByShape.mark94, ByShape.template489, [
       (EN.Certificate.SharedKeys.v18537,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove139),
       (EN.Certificate.SharedKeys.v28499,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove781)]⟩,
     ⟨(blockIndex 34), (blockIndex 95), ByShape.mark34, ByShape.mark95, ByShape.template488, [
       (EN.Certificate.SharedKeys.v06574,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 34), (blockIndex 96), ByShape.mark34, ByShape.mark96, ByShape.template489, [
       (EN.Certificate.SharedKeys.v18541,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove139),
       (EN.Certificate.SharedKeys.v28501,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove781)]⟩,
     ⟨(blockIndex 34), (blockIndex 97), ByShape.mark34, ByShape.mark97, ByShape.template488, [
       (EN.Certificate.SharedKeys.v06476,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 34), (blockIndex 98), ByShape.mark34, ByShape.mark98, ByShape.template489, [
       (EN.Certificate.SharedKeys.v18523,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove139),
       (EN.Certificate.SharedKeys.v28489,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove781)]⟩,
     ⟨(blockIndex 34), (blockIndex 99), ByShape.mark34, ByShape.mark99, ByShape.template488, [
       (EN.Certificate.SharedKeys.v06518,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 34), (blockIndex 100), ByShape.mark34, ByShape.mark100, ByShape.template489, [
       (EN.Certificate.SharedKeys.v18530,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove139),
       (EN.Certificate.SharedKeys.v28498,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove781)]⟩,
     ⟨(blockIndex 34), (blockIndex 101), ByShape.mark34, ByShape.mark101, ByShape.template488, [
       (EN.Certificate.SharedKeys.v06581,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 34), (blockIndex 102), ByShape.mark34, ByShape.mark102, ByShape.template489, [
       (EN.Certificate.SharedKeys.v18538,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove139),
       (EN.Certificate.SharedKeys.v28504,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove781)]⟩,
     ⟨(blockIndex 34), (blockIndex 103), ByShape.mark34, ByShape.mark103, ByShape.template489, [
       (EN.Certificate.SharedKeys.v18539,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove139),
       (EN.Certificate.SharedKeys.v28502,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove781)]⟩,
     ⟨(blockIndex 34), (blockIndex 104), ByShape.mark34, ByShape.mark104, ByShape.template490, [
       (EN.Certificate.SharedKeys.v19553,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove142),
       (EN.Certificate.SharedKeys.v29139,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove783)]⟩,
     ⟨(blockIndex 34), (blockIndex 105), ByShape.mark34, ByShape.mark105, ByShape.template490, [
       (EN.Certificate.SharedKeys.v19579,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove142),
       (EN.Certificate.SharedKeys.v29162,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove783)]⟩,
     ⟨(blockIndex 34), (blockIndex 106), ByShape.mark34, ByShape.mark106, ByShape.template490, [
       (EN.Certificate.SharedKeys.v19578,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove142),
       (EN.Certificate.SharedKeys.v29161,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove783)]⟩,
     ⟨(blockIndex 34), (blockIndex 107), ByShape.mark34, ByShape.mark107, ByShape.template490, [
       (EN.Certificate.SharedKeys.v19581,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove142),
       (EN.Certificate.SharedKeys.v29163,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove783)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives7424
end
end
end

/- ENReplay.Batches.ProofsBlock345.B0120 -/
section
section
section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives7456


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 34), (blockIndex 108), ByShape.mark34, ByShape.mark108, ByShape.template490, [
      (EN.Certificate.SharedKeys.v19580,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove142),
      (EN.Certificate.SharedKeys.v29160,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove783)]⟩,
     ⟨(blockIndex 34), (blockIndex 109), ByShape.mark34, ByShape.mark109, ByShape.template490, [
       (EN.Certificate.SharedKeys.v19562,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove142),
       (EN.Certificate.SharedKeys.v29149,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove783)]⟩,
     ⟨(blockIndex 34), (blockIndex 110), ByShape.mark34, ByShape.mark110, ByShape.template490, [
       (EN.Certificate.SharedKeys.v19570,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove142),
       (EN.Certificate.SharedKeys.v29159,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove783)]⟩,
     ⟨(blockIndex 34), (blockIndex 111), ByShape.mark34, ByShape.mark111, ByShape.template490, [
       (EN.Certificate.SharedKeys.v19582,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove142),
       (EN.Certificate.SharedKeys.v29166,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove783)]⟩,
     ⟨(blockIndex 34), (blockIndex 112), ByShape.mark34, ByShape.mark112, ByShape.template490, [
       (EN.Certificate.SharedKeys.v19583,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove142),
       (EN.Certificate.SharedKeys.v29164,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove783)]⟩,
     ⟨(blockIndex 34), (blockIndex 113), ByShape.mark34, ByShape.mark113, ByShape.template491, [
       (EN.Certificate.SharedKeys.v18740,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove148),
       (EN.Certificate.SharedKeys.v28591,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove789)]⟩,
     ⟨(blockIndex 34), (blockIndex 114), ByShape.mark34, ByShape.mark114, ByShape.template491, [
       (EN.Certificate.SharedKeys.v18772,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove148),
       (EN.Certificate.SharedKeys.v28621,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove789)]⟩,
     ⟨(blockIndex 34), (blockIndex 115), ByShape.mark34, ByShape.mark115, ByShape.template491, [
       (EN.Certificate.SharedKeys.v18771,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove148),
       (EN.Certificate.SharedKeys.v28620,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove789)]⟩,
     ⟨(blockIndex 34), (blockIndex 116), ByShape.mark34, ByShape.mark116, ByShape.template491, [
       (EN.Certificate.SharedKeys.v18773,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove148),
       (EN.Certificate.SharedKeys.v28622,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove789)]⟩,
     ⟨(blockIndex 34), (blockIndex 117), ByShape.mark34, ByShape.mark117, ByShape.template491, [
       (EN.Certificate.SharedKeys.v18749,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove148),
       (EN.Certificate.SharedKeys.v28610,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove789)]⟩,
     ⟨(blockIndex 34), (blockIndex 118), ByShape.mark34, ByShape.mark118, ByShape.template491, [
       (EN.Certificate.SharedKeys.v18764,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove148),
       (EN.Certificate.SharedKeys.v28619,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove789)]⟩,
     ⟨(blockIndex 34), (blockIndex 119), ByShape.mark34, ByShape.mark119, ByShape.template491, [
       (EN.Certificate.SharedKeys.v18757,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove148),
       (EN.Certificate.SharedKeys.v28601,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove789)]⟩,
     ⟨(blockIndex 34), (blockIndex 120), ByShape.mark34, ByShape.mark120, ByShape.template491, [
       (EN.Certificate.SharedKeys.v18774,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove148),
       (EN.Certificate.SharedKeys.v28625,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove789)]⟩,
     ⟨(blockIndex 34), (blockIndex 121), ByShape.mark34, ByShape.mark121, ByShape.template491, [
       (EN.Certificate.SharedKeys.v18775,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove148),
       (EN.Certificate.SharedKeys.v28623,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove789)]⟩,
     ⟨(blockIndex 34), (blockIndex 122), ByShape.mark34, ByShape.mark122, ByShape.template492, [
       (EN.Certificate.SharedKeys.v19763,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove151),
       (EN.Certificate.SharedKeys.v29272,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove792)]⟩,
     ⟨(blockIndex 34), (blockIndex 123), ByShape.mark34, ByShape.mark123, ByShape.template492, [
       (EN.Certificate.SharedKeys.v19786,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove151),
       (EN.Certificate.SharedKeys.v29306,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove792)]⟩,
     ⟨(blockIndex 34), (blockIndex 124), ByShape.mark34, ByShape.mark124, ByShape.template492, [
       (EN.Certificate.SharedKeys.v19785,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove151),
       (EN.Certificate.SharedKeys.v29305,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove792)]⟩,
     ⟨(blockIndex 34), (blockIndex 125), ByShape.mark34, ByShape.mark125, ByShape.template492, [
       (EN.Certificate.SharedKeys.v19787,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove151),
       (EN.Certificate.SharedKeys.v29307,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove792)]⟩,
     ⟨(blockIndex 34), (blockIndex 126), ByShape.mark34, ByShape.mark126, ByShape.template492, [
       (EN.Certificate.SharedKeys.v19786,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove152),
       (EN.Certificate.SharedKeys.v29304,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove792)]⟩,
     ⟨(blockIndex 34), (blockIndex 127), ByShape.mark34, ByShape.mark127, ByShape.template492, [
       (EN.Certificate.SharedKeys.v19771,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove151),
       (EN.Certificate.SharedKeys.v29293,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove792)]⟩,
     ⟨(blockIndex 34), (blockIndex 128), ByShape.mark34, ByShape.mark128, ByShape.template492, [
       (EN.Certificate.SharedKeys.v19779,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove151),
       (EN.Certificate.SharedKeys.v29303,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove792)]⟩,
     ⟨(blockIndex 34), (blockIndex 129), ByShape.mark34, ByShape.mark129, ByShape.template492, [
       (EN.Certificate.SharedKeys.v19771,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove152),
       (EN.Certificate.SharedKeys.v29283,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove792)]⟩,
     ⟨(blockIndex 34), (blockIndex 130), ByShape.mark34, ByShape.mark130, ByShape.template492, [
       (EN.Certificate.SharedKeys.v19788,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove151),
       (EN.Certificate.SharedKeys.v29310,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove792)]⟩,
     ⟨(blockIndex 34), (blockIndex 131), ByShape.mark34, ByShape.mark131, ByShape.template492, [
       (EN.Certificate.SharedKeys.v19788,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove152),
       (EN.Certificate.SharedKeys.v29308,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove792)]⟩,
     ⟨(blockIndex 34), (blockIndex 132), ByShape.mark34, ByShape.mark132, ByShape.template493, [
       (EN.Certificate.SharedKeys.v22757,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v31409,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove811)]⟩,
     ⟨(blockIndex 34), (blockIndex 133), ByShape.mark34, ByShape.mark133, ByShape.template493, [
       (EN.Certificate.SharedKeys.v22782,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v31430,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove811)]⟩,
     ⟨(blockIndex 34), (blockIndex 134), ByShape.mark34, ByShape.mark134, ByShape.template493, [
       (EN.Certificate.SharedKeys.v22783,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v31431,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove811)]⟩,
     ⟨(blockIndex 34), (blockIndex 135), ByShape.mark34, ByShape.mark135, ByShape.template493, [
       (EN.Certificate.SharedKeys.v22784,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v31432,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove811)]⟩,
     ⟨(blockIndex 34), (blockIndex 136), ByShape.mark34, ByShape.mark136, ByShape.template493, [
       (EN.Certificate.SharedKeys.v22766,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v31419,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove811)]⟩,
     ⟨(blockIndex 34), (blockIndex 137), ByShape.mark34, ByShape.mark137, ByShape.template493, [
       (EN.Certificate.SharedKeys.v22774,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v31429,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove811)]⟩,
     ⟨(blockIndex 34), (blockIndex 138), ByShape.mark34, ByShape.mark138, ByShape.template493, [
       (EN.Certificate.SharedKeys.v22785,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v31436,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove811)]⟩,
     ⟨(blockIndex 34), (blockIndex 139), ByShape.mark34, ByShape.mark139, ByShape.template493, [
       (EN.Certificate.SharedKeys.v22786,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove170),
       (EN.Certificate.SharedKeys.v31433,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove811)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives7456
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives7488


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 34), (blockIndex 140), ByShape.mark34, ByShape.mark140, ByShape.template493, [
      (EN.Certificate.SharedKeys.v22787,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove170),
      (EN.Certificate.SharedKeys.v31434,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove811)]⟩,
     ⟨(blockIndex 34), (blockIndex 141), ByShape.mark34, ByShape.mark141, ByShape.template494, [
       (EN.Certificate.SharedKeys.v23283,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove173),
       (EN.Certificate.SharedKeys.v31771,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove813)]⟩,
     ⟨(blockIndex 34), (blockIndex 142), ByShape.mark34, ByShape.mark142, ByShape.template494, [
       (EN.Certificate.SharedKeys.v23305,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove173),
       (EN.Certificate.SharedKeys.v31795,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove813)]⟩,
     ⟨(blockIndex 34), (blockIndex 143), ByShape.mark34, ByShape.mark143, ByShape.template494, [
       (EN.Certificate.SharedKeys.v23306,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove173),
       (EN.Certificate.SharedKeys.v31796,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove813)]⟩,
     ⟨(blockIndex 34), (blockIndex 144), ByShape.mark34, ByShape.mark144, ByShape.template494, [
       (EN.Certificate.SharedKeys.v23307,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove173),
       (EN.Certificate.SharedKeys.v31797,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove813)]⟩,
     ⟨(blockIndex 34), (blockIndex 145), ByShape.mark34, ByShape.mark145, ByShape.template494, [
       (EN.Certificate.SharedKeys.v23306,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove174),
       (EN.Certificate.SharedKeys.v31794,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove813)]⟩,
     ⟨(blockIndex 34), (blockIndex 146), ByShape.mark34, ByShape.mark146, ByShape.template494, [
       (EN.Certificate.SharedKeys.v23291,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove173),
       (EN.Certificate.SharedKeys.v31782,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove813)]⟩,
     ⟨(blockIndex 34), (blockIndex 147), ByShape.mark34, ByShape.mark147, ByShape.template494, [
       (EN.Certificate.SharedKeys.v23298,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove173),
       (EN.Certificate.SharedKeys.v31793,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove813)]⟩,
     ⟨(blockIndex 34), (blockIndex 148), ByShape.mark34, ByShape.mark148, ByShape.template494, [
       (EN.Certificate.SharedKeys.v23308,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove173),
       (EN.Certificate.SharedKeys.v31801,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove813)]⟩,
     ⟨(blockIndex 34), (blockIndex 149), ByShape.mark34, ByShape.mark149, ByShape.template494, [
       (EN.Certificate.SharedKeys.v23308,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove174),
       (EN.Certificate.SharedKeys.v31798,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove813)]⟩,
     ⟨(blockIndex 34), (blockIndex 150), ByShape.mark34, ByShape.mark150, ByShape.template494, [
       (EN.Certificate.SharedKeys.v23309,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove173),
       (EN.Certificate.SharedKeys.v31799,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove813)]⟩,
     ⟨(blockIndex 34), (blockIndex 151), ByShape.mark34, ByShape.mark151, ByShape.template495, [
       (EN.Certificate.SharedKeys.v23014,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove182),
       (EN.Certificate.SharedKeys.v31476,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove817)]⟩,
     ⟨(blockIndex 34), (blockIndex 152), ByShape.mark34, ByShape.mark152, ByShape.template495, [
       (EN.Certificate.SharedKeys.v23049,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove182),
       (EN.Certificate.SharedKeys.v31493,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove817)]⟩,
     ⟨(blockIndex 34), (blockIndex 153), ByShape.mark34, ByShape.mark153, ByShape.template495, [
       (EN.Certificate.SharedKeys.v23050,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove182),
       (EN.Certificate.SharedKeys.v31494,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove817)]⟩,
     ⟨(blockIndex 34), (blockIndex 154), ByShape.mark34, ByShape.mark154, ByShape.template495, [
       (EN.Certificate.SharedKeys.v23051,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove182),
       (EN.Certificate.SharedKeys.v31495,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove817)]⟩,
     ⟨(blockIndex 34), (blockIndex 155), ByShape.mark34, ByShape.mark155, ByShape.template495, [
       (EN.Certificate.SharedKeys.v23024,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove182),
       (EN.Certificate.SharedKeys.v31486,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove817)]⟩,
     ⟨(blockIndex 34), (blockIndex 156), ByShape.mark34, ByShape.mark156, ByShape.template495, [
       (EN.Certificate.SharedKeys.v23041,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove182),
       (EN.Certificate.SharedKeys.v31492,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove817)]⟩,
     ⟨(blockIndex 34), (blockIndex 157), ByShape.mark34, ByShape.mark157, ByShape.template495, [
       (EN.Certificate.SharedKeys.v23033,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove182),
       (EN.Certificate.SharedKeys.v31477,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove818)]⟩,
     ⟨(blockIndex 34), (blockIndex 158), ByShape.mark34, ByShape.mark158, ByShape.template495, [
       (EN.Certificate.SharedKeys.v23052,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove182),
       (EN.Certificate.SharedKeys.v31499,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove817)]⟩,
     ⟨(blockIndex 34), (blockIndex 159), ByShape.mark34, ByShape.mark159, ByShape.template495, [
       (EN.Certificate.SharedKeys.v23053,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove182),
       (EN.Certificate.SharedKeys.v31496,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove817)]⟩,
     ⟨(blockIndex 34), (blockIndex 160), ByShape.mark34, ByShape.mark160, ByShape.template495, [
       (EN.Certificate.SharedKeys.v23054,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove182),
       (EN.Certificate.SharedKeys.v31497,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove817)]⟩,
     ⟨(blockIndex 34), (blockIndex 161), ByShape.mark34, ByShape.mark161, ByShape.template496, [
       (EN.Certificate.SharedKeys.v23373,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove187),
       (EN.Certificate.SharedKeys.v31850,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove820)]⟩,
     ⟨(blockIndex 34), (blockIndex 162), ByShape.mark34, ByShape.mark162, ByShape.template496, [
       (EN.Certificate.SharedKeys.v23398,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove187),
       (EN.Certificate.SharedKeys.v31870,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove820)]⟩,
     ⟨(blockIndex 34), (blockIndex 163), ByShape.mark34, ByShape.mark163, ByShape.template496, [
       (EN.Certificate.SharedKeys.v23399,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove187),
       (EN.Certificate.SharedKeys.v31871,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove820)]⟩,
     ⟨(blockIndex 34), (blockIndex 164), ByShape.mark34, ByShape.mark164, ByShape.template496, [
       (EN.Certificate.SharedKeys.v23400,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove187),
       (EN.Certificate.SharedKeys.v31872,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove820)]⟩,
     ⟨(blockIndex 34), (blockIndex 165), ByShape.mark34, ByShape.mark165, ByShape.template496, [
       (EN.Certificate.SharedKeys.v23398,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove188),
       (EN.Certificate.SharedKeys.v31869,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove820)]⟩,
     ⟨(blockIndex 34), (blockIndex 166), ByShape.mark34, ByShape.mark166, ByShape.template496, [
       (EN.Certificate.SharedKeys.v23382,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove187),
       (EN.Certificate.SharedKeys.v31861,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove820)]⟩,
     ⟨(blockIndex 34), (blockIndex 167), ByShape.mark34, ByShape.mark167, ByShape.template496, [
       (EN.Certificate.SharedKeys.v23391,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove187),
       (EN.Certificate.SharedKeys.v31868,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove820)]⟩,
     ⟨(blockIndex 34), (blockIndex 168), ByShape.mark34, ByShape.mark168, ByShape.template496, [
       (EN.Certificate.SharedKeys.v23382,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove188),
       (EN.Certificate.SharedKeys.v31851,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove821)]⟩,
     ⟨(blockIndex 34), (blockIndex 169), ByShape.mark34, ByShape.mark169, ByShape.template496, [
       (EN.Certificate.SharedKeys.v23402,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove187),
       (EN.Certificate.SharedKeys.v31876,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove820)]⟩,
     ⟨(blockIndex 34), (blockIndex 170), ByShape.mark34, ByShape.mark170, ByShape.template496, [
       (EN.Certificate.SharedKeys.v23401,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove187),
       (EN.Certificate.SharedKeys.v31873,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove820)]⟩,
     ⟨(blockIndex 34), (blockIndex 171), ByShape.mark34, ByShape.mark171, ByShape.template496, [
       (EN.Certificate.SharedKeys.v23402,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0001.maskMove188),
       (EN.Certificate.SharedKeys.v31874,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0006.maskMove820)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives7488
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives7520


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 34), (blockIndex 172), ByShape.mark34, ByShape.mark172, ByShape.template497, [
      (EN.Certificate.SharedKeys.v06426,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 34), (blockIndex 173), ByShape.mark34, ByShape.mark173, ByShape.template498, [
       (EN.Certificate.SharedKeys.v21869,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove273),
       (EN.Certificate.SharedKeys.v32213,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove917)]⟩,
     ⟨(blockIndex 34), (blockIndex 174), ByShape.mark34, ByShape.mark174, ByShape.template497, [
       (EN.Certificate.SharedKeys.v06559,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 34), (blockIndex 175), ByShape.mark34, ByShape.mark175, ByShape.template498, [
       (EN.Certificate.SharedKeys.v21885,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove273),
       (EN.Certificate.SharedKeys.v32240,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove917)]⟩,
     ⟨(blockIndex 34), (blockIndex 176), ByShape.mark34, ByShape.mark176, ByShape.template497, [
       (EN.Certificate.SharedKeys.v06566,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 34), (blockIndex 177), ByShape.mark34, ByShape.mark177, ByShape.template498, [
       (EN.Certificate.SharedKeys.v21886,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove273),
       (EN.Certificate.SharedKeys.v32241,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove917)]⟩,
     ⟨(blockIndex 34), (blockIndex 178), ByShape.mark34, ByShape.mark178, ByShape.template497, [
       (EN.Certificate.SharedKeys.v06573,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 34), (blockIndex 179), ByShape.mark34, ByShape.mark179, ByShape.template498, [
       (EN.Certificate.SharedKeys.v21883,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove273),
       (EN.Certificate.SharedKeys.v32242,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove917)]⟩,
     ⟨(blockIndex 34), (blockIndex 180), ByShape.mark34, ByShape.mark180, ByShape.template497, [
       (EN.Certificate.SharedKeys.v06475,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 34), (blockIndex 181), ByShape.mark34, ByShape.mark181, ByShape.template498, [
       (EN.Certificate.SharedKeys.v21876,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove273),
       (EN.Certificate.SharedKeys.v32222,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove917)]⟩,
     ⟨(blockIndex 34), (blockIndex 182), ByShape.mark34, ByShape.mark182, ByShape.template497, [
       (EN.Certificate.SharedKeys.v06517,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 34), (blockIndex 183), ByShape.mark34, ByShape.mark183, ByShape.template498, [
       (EN.Certificate.SharedKeys.v21861,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove273),
       (EN.Certificate.SharedKeys.v32230,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove917)]⟩,
     ⟨(blockIndex 34), (blockIndex 184), ByShape.mark34, ByShape.mark184, ByShape.template497, [
       (EN.Certificate.SharedKeys.v06580,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 34), (blockIndex 185), ByShape.mark34, ByShape.mark185, ByShape.template498, [
       (EN.Certificate.SharedKeys.v21887,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove273),
       (EN.Certificate.SharedKeys.v32243,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove917)]⟩,
     ⟨(blockIndex 34), (blockIndex 186), ByShape.mark34, ByShape.mark186, ByShape.template498, [
       (EN.Certificate.SharedKeys.v21884,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove273),
       (EN.Certificate.SharedKeys.v32238,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove917)]⟩,
     ⟨(blockIndex 34), (blockIndex 187), ByShape.mark34, ByShape.mark187, ByShape.template499, [
       (EN.Certificate.SharedKeys.v24239,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove275),
       (EN.Certificate.SharedKeys.v32711,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove920)]⟩,
     ⟨(blockIndex 34), (blockIndex 188), ByShape.mark34, ByShape.mark188, ByShape.template499, [
       (EN.Certificate.SharedKeys.v24253,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove275),
       (EN.Certificate.SharedKeys.v32742,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove920)]⟩,
     ⟨(blockIndex 34), (blockIndex 189), ByShape.mark34, ByShape.mark189, ByShape.template499, [
       (EN.Certificate.SharedKeys.v24254,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove276),
       (EN.Certificate.SharedKeys.v32743,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove920)]⟩,
     ⟨(blockIndex 34), (blockIndex 190), ByShape.mark34, ByShape.mark190, ByShape.template499, [
       (EN.Certificate.SharedKeys.v24253,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove276),
       (EN.Certificate.SharedKeys.v32744,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove920)]⟩,
     ⟨(blockIndex 34), (blockIndex 191), ByShape.mark34, ByShape.mark191, ByShape.template499, [
       (EN.Certificate.SharedKeys.v24254,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove275),
       (EN.Certificate.SharedKeys.v32739,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove920)]⟩,
     ⟨(blockIndex 34), (blockIndex 192), ByShape.mark34, ByShape.mark192, ByShape.template499, [
       (EN.Certificate.SharedKeys.v24245,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove275),
       (EN.Certificate.SharedKeys.v32721,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove920)]⟩,
     ⟨(blockIndex 34), (blockIndex 193), ByShape.mark34, ByShape.mark193, ByShape.template499, [
       (EN.Certificate.SharedKeys.v24245,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove276),
       (EN.Certificate.SharedKeys.v32730,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove920)]⟩,
     ⟨(blockIndex 34), (blockIndex 194), ByShape.mark34, ByShape.mark194, ByShape.template499, [
       (EN.Certificate.SharedKeys.v24255,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove275),
       (EN.Certificate.SharedKeys.v32745,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove920)]⟩,
     ⟨(blockIndex 34), (blockIndex 195), ByShape.mark34, ByShape.mark195, ByShape.template499, [
       (EN.Certificate.SharedKeys.v24255,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove276),
       (EN.Certificate.SharedKeys.v32740,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove920)]⟩,
     ⟨(blockIndex 34), (blockIndex 196), ByShape.mark34, ByShape.mark196, ByShape.template500, [
       (EN.Certificate.SharedKeys.v22284,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove282),
       (EN.Certificate.SharedKeys.v32279,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove925)]⟩,
     ⟨(blockIndex 34), (blockIndex 197), ByShape.mark34, ByShape.mark197, ByShape.template500, [
       (EN.Certificate.SharedKeys.v22308,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove282),
       (EN.Certificate.SharedKeys.v32306,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove925)]⟩,
     ⟨(blockIndex 34), (blockIndex 198), ByShape.mark34, ByShape.mark198, ByShape.template500, [
       (EN.Certificate.SharedKeys.v22309,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove282),
       (EN.Certificate.SharedKeys.v32307,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove925)]⟩,
     ⟨(blockIndex 34), (blockIndex 199), ByShape.mark34, ByShape.mark199, ByShape.template500, [
       (EN.Certificate.SharedKeys.v22306,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove282),
       (EN.Certificate.SharedKeys.v32308,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove925)]⟩,
     ⟨(blockIndex 34), (blockIndex 200), ByShape.mark34, ByShape.mark200, ByShape.template500, [
       (EN.Certificate.SharedKeys.v22292,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove282),
       (EN.Certificate.SharedKeys.v32288,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove925)]⟩,
     ⟨(blockIndex 34), (blockIndex 201), ByShape.mark34, ByShape.mark201, ByShape.template500, [
       (EN.Certificate.SharedKeys.v22275,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove282),
       (EN.Certificate.SharedKeys.v32296,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove925)]⟩,
     ⟨(blockIndex 34), (blockIndex 202), ByShape.mark34, ByShape.mark202, ByShape.template500, [
       (EN.Certificate.SharedKeys.v22299,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove282),
       (EN.Certificate.SharedKeys.v32269,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove925)]⟩,
     ⟨(blockIndex 34), (blockIndex 203), ByShape.mark34, ByShape.mark203, ByShape.template500, [
       (EN.Certificate.SharedKeys.v22310,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove282),
       (EN.Certificate.SharedKeys.v32309,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove925)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives7520
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives7552


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 34), (blockIndex 204), ByShape.mark34, ByShape.mark204, ByShape.template500, [
      (EN.Certificate.SharedKeys.v22307,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove282),
      (EN.Certificate.SharedKeys.v32304,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove925)]⟩,
     ⟨(blockIndex 34), (blockIndex 205), ByShape.mark34, ByShape.mark205, ByShape.template501, [
       (EN.Certificate.SharedKeys.v24367,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove285),
       (EN.Certificate.SharedKeys.v32789,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove928)]⟩,
     ⟨(blockIndex 34), (blockIndex 206), ByShape.mark34, ByShape.mark206, ByShape.template501, [
       (EN.Certificate.SharedKeys.v24391,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove285),
       (EN.Certificate.SharedKeys.v32820,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove928)]⟩,
     ⟨(blockIndex 34), (blockIndex 207), ByShape.mark34, ByShape.mark207, ByShape.template501, [
       (EN.Certificate.SharedKeys.v24393,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove285),
       (EN.Certificate.SharedKeys.v32821,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove928)]⟩,
     ⟨(blockIndex 34), (blockIndex 208), ByShape.mark34, ByShape.mark208, ByShape.template501, [
       (EN.Certificate.SharedKeys.v24392,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove285),
       (EN.Certificate.SharedKeys.v32822,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove928)]⟩,
     ⟨(blockIndex 34), (blockIndex 209), ByShape.mark34, ByShape.mark209, ByShape.template501, [
       (EN.Certificate.SharedKeys.v24392,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove286),
       (EN.Certificate.SharedKeys.v32817,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove928)]⟩,
     ⟨(blockIndex 34), (blockIndex 210), ByShape.mark34, ByShape.mark210, ByShape.template501, [
       (EN.Certificate.SharedKeys.v24375,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove285),
       (EN.Certificate.SharedKeys.v32799,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove928)]⟩,
     ⟨(blockIndex 34), (blockIndex 211), ByShape.mark34, ByShape.mark211, ByShape.template501, [
       (EN.Certificate.SharedKeys.v24383,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove285),
       (EN.Certificate.SharedKeys.v32808,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove928)]⟩,
     ⟨(blockIndex 34), (blockIndex 212), ByShape.mark34, ByShape.mark212, ByShape.template501, [
       (EN.Certificate.SharedKeys.v24383,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove286),
       (EN.Certificate.SharedKeys.v32778,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove928)]⟩,
     ⟨(blockIndex 34), (blockIndex 213), ByShape.mark34, ByShape.mark213, ByShape.template501, [
       (EN.Certificate.SharedKeys.v24394,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove285),
       (EN.Certificate.SharedKeys.v32823,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove928)]⟩,
     ⟨(blockIndex 34), (blockIndex 214), ByShape.mark34, ByShape.mark214, ByShape.template501, [
       (EN.Certificate.SharedKeys.v24395,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove285),
       (EN.Certificate.SharedKeys.v32818,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove928)]⟩,
     ⟨(blockIndex 34), (blockIndex 215), ByShape.mark34, ByShape.mark215, ByShape.template502, [
       (EN.Certificate.SharedKeys.v25795,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v33164,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove945)]⟩,
     ⟨(blockIndex 34), (blockIndex 216), ByShape.mark34, ByShape.mark216, ByShape.template502, [
       (EN.Certificate.SharedKeys.v25811,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v33195,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove945)]⟩,
     ⟨(blockIndex 34), (blockIndex 217), ByShape.mark34, ByShape.mark217, ByShape.template502, [
       (EN.Certificate.SharedKeys.v25815,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v33196,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove945)]⟩,
     ⟨(blockIndex 34), (blockIndex 218), ByShape.mark34, ByShape.mark218, ByShape.template502, [
       (EN.Certificate.SharedKeys.v25814,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v33197,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove945)]⟩,
     ⟨(blockIndex 34), (blockIndex 219), ByShape.mark34, ByShape.mark219, ByShape.template502, [
       (EN.Certificate.SharedKeys.v25786,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v33174,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove945)]⟩,
     ⟨(blockIndex 34), (blockIndex 220), ByShape.mark34, ByShape.mark220, ByShape.template502, [
       (EN.Certificate.SharedKeys.v25803,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v33183,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove945)]⟩,
     ⟨(blockIndex 34), (blockIndex 221), ByShape.mark34, ByShape.mark221, ByShape.template502, [
       (EN.Certificate.SharedKeys.v25813,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v33198,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove945)]⟩,
     ⟨(blockIndex 34), (blockIndex 222), ByShape.mark34, ByShape.mark222, ByShape.template502, [
       (EN.Certificate.SharedKeys.v25812,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v33192,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove945)]⟩,
     ⟨(blockIndex 34), (blockIndex 223), ByShape.mark34, ByShape.mark223, ByShape.template502, [
       (EN.Certificate.SharedKeys.v25816,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove305),
       (EN.Certificate.SharedKeys.v33193,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove945)]⟩,
     ⟨(blockIndex 34), (blockIndex 224), ByShape.mark34, ByShape.mark224, ByShape.template503, [
       (EN.Certificate.SharedKeys.v26655,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v33834,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove948)]⟩,
     ⟨(blockIndex 34), (blockIndex 225), ByShape.mark34, ByShape.mark225, ByShape.template503, [
       (EN.Certificate.SharedKeys.v26683,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v33863,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove948)]⟩,
     ⟨(blockIndex 34), (blockIndex 226), ByShape.mark34, ByShape.mark226, ByShape.template503, [
       (EN.Certificate.SharedKeys.v26686,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v33864,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove948)]⟩,
     ⟨(blockIndex 34), (blockIndex 227), ByShape.mark34, ByShape.mark227, ByShape.template503, [
       (EN.Certificate.SharedKeys.v26685,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v33865,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove948)]⟩,
     ⟨(blockIndex 34), (blockIndex 228), ByShape.mark34, ByShape.mark228, ByShape.template503, [
       (EN.Certificate.SharedKeys.v26684,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v33838,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove949)]⟩,
     ⟨(blockIndex 34), (blockIndex 229), ByShape.mark34, ByShape.mark229, ByShape.template503, [
       (EN.Certificate.SharedKeys.v26665,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v33845,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove948)]⟩,
     ⟨(blockIndex 34), (blockIndex 230), ByShape.mark34, ByShape.mark230, ByShape.template503, [
       (EN.Certificate.SharedKeys.v26674,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v33854,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove948)]⟩,
     ⟨(blockIndex 34), (blockIndex 231), ByShape.mark34, ByShape.mark231, ByShape.template503, [
       (EN.Certificate.SharedKeys.v26688,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v33866,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove948)]⟩,
     ⟨(blockIndex 34), (blockIndex 232), ByShape.mark34, ByShape.mark232, ByShape.template503, [
       (EN.Certificate.SharedKeys.v26687,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v33848,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove949)]⟩,
     ⟨(blockIndex 34), (blockIndex 233), ByShape.mark34, ByShape.mark233, ByShape.template503, [
       (EN.Certificate.SharedKeys.v26689,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove307),
       (EN.Certificate.SharedKeys.v33856,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove949)]⟩,
     ⟨(blockIndex 34), (blockIndex 234), ByShape.mark34, ByShape.mark234, ByShape.template504, [
       (EN.Certificate.SharedKeys.v25924,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove313),
       (EN.Certificate.SharedKeys.v33242,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove956)]⟩,
     ⟨(blockIndex 34), (blockIndex 235), ByShape.mark34, ByShape.mark235, ByShape.template504, [
       (EN.Certificate.SharedKeys.v25941,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove313),
       (EN.Certificate.SharedKeys.v33273,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove956)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives7552
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives7584


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 34), (blockIndex 236), ByShape.mark34, ByShape.mark236, ByShape.template504, [
      (EN.Certificate.SharedKeys.v25943,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove313),
      (EN.Certificate.SharedKeys.v33274,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove956)]⟩,
     ⟨(blockIndex 34), (blockIndex 237), ByShape.mark34, ByShape.mark237, ByShape.template504, [
       (EN.Certificate.SharedKeys.v25942,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove313),
       (EN.Certificate.SharedKeys.v33275,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove956)]⟩,
     ⟨(blockIndex 34), (blockIndex 238), ByShape.mark34, ByShape.mark238, ByShape.template504, [
       (EN.Certificate.SharedKeys.v25924,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove314),
       (EN.Certificate.SharedKeys.v33252,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove956)]⟩,
     ⟨(blockIndex 34), (blockIndex 239), ByShape.mark34, ByShape.mark239, ByShape.template504, [
       (EN.Certificate.SharedKeys.v25933,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove314),
       (EN.Certificate.SharedKeys.v33261,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove956)]⟩,
     ⟨(blockIndex 34), (blockIndex 240), ByShape.mark34, ByShape.mark240, ByShape.template504, [
       (EN.Certificate.SharedKeys.v25933,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove313),
       (EN.Certificate.SharedKeys.v33231,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove956)]⟩,
     ⟨(blockIndex 34), (blockIndex 241), ByShape.mark34, ByShape.mark241, ByShape.template504, [
       (EN.Certificate.SharedKeys.v25943,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove314),
       (EN.Certificate.SharedKeys.v33276,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove956)]⟩,
     ⟨(blockIndex 34), (blockIndex 242), ByShape.mark34, ByShape.mark242, ByShape.template504, [
       (EN.Certificate.SharedKeys.v25942,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove314),
       (EN.Certificate.SharedKeys.v33270,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove956)]⟩,
     ⟨(blockIndex 34), (blockIndex 243), ByShape.mark34, ByShape.mark243, ByShape.template504, [
       (EN.Certificate.SharedKeys.v25944,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove313),
       (EN.Certificate.SharedKeys.v33271,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove956)]⟩,
     ⟨(blockIndex 34), (blockIndex 244), ByShape.mark34, ByShape.mark244, ByShape.template505, [
       (EN.Certificate.SharedKeys.v26909,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v33889,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove959)]⟩,
     ⟨(blockIndex 34), (blockIndex 245), ByShape.mark34, ByShape.mark245, ByShape.template505, [
       (EN.Certificate.SharedKeys.v26948,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v33918,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove959)]⟩,
     ⟨(blockIndex 34), (blockIndex 246), ByShape.mark34, ByShape.mark246, ByShape.template505, [
       (EN.Certificate.SharedKeys.v26951,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v33919,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove959)]⟩,
     ⟨(blockIndex 34), (blockIndex 247), ByShape.mark34, ByShape.mark247, ByShape.template505, [
       (EN.Certificate.SharedKeys.v26950,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v33920,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove959)]⟩,
     ⟨(blockIndex 34), (blockIndex 248), ByShape.mark34, ByShape.mark248, ByShape.template505, [
       (EN.Certificate.SharedKeys.v26949,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v33893,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove960)]⟩,
     ⟨(blockIndex 34), (blockIndex 249), ByShape.mark34, ByShape.mark249, ByShape.template505, [
       (EN.Certificate.SharedKeys.v26920,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v33900,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove959)]⟩,
     ⟨(blockIndex 34), (blockIndex 250), ByShape.mark34, ByShape.mark250, ByShape.template505, [
       (EN.Certificate.SharedKeys.v26939,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v33909,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove959)]⟩,
     ⟨(blockIndex 34), (blockIndex 251), ByShape.mark34, ByShape.mark251, ByShape.template505, [
       (EN.Certificate.SharedKeys.v26930,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v33881,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove959)]⟩,
     ⟨(blockIndex 34), (blockIndex 252), ByShape.mark34, ByShape.mark252, ByShape.template505, [
       (EN.Certificate.SharedKeys.v26953,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v33921,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove959)]⟩,
     ⟨(blockIndex 34), (blockIndex 253), ByShape.mark34, ByShape.mark253, ByShape.template505, [
       (EN.Certificate.SharedKeys.v26952,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v33903,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove960)]⟩,
     ⟨(blockIndex 34), (blockIndex 254), ByShape.mark34, ByShape.mark254, ByShape.template505, [
       (EN.Certificate.SharedKeys.v26954,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0002.maskMove316),
       (EN.Certificate.SharedKeys.v33911,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0007.maskMove960)]⟩,
     ⟨(blockIndex 34), (blockIndex 255), ByShape.mark34, ByShape.mark255, ByShape.template506, [
       (EN.Certificate.SharedKeys.v26164,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove464),
       (EN.Certificate.SharedKeys.v33377,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1118)]⟩,
     ⟨(blockIndex 34), (blockIndex 256), ByShape.mark34, ByShape.mark256, ByShape.template506, [
       (EN.Certificate.SharedKeys.v26193,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove464),
       (EN.Certificate.SharedKeys.v33409,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1118)]⟩,
     ⟨(blockIndex 34), (blockIndex 257), ByShape.mark34, ByShape.mark257, ByShape.template506, [
       (EN.Certificate.SharedKeys.v26189,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove464),
       (EN.Certificate.SharedKeys.v33408,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1118)]⟩,
     ⟨(blockIndex 34), (blockIndex 258), ByShape.mark34, ByShape.mark258, ByShape.template506, [
       (EN.Certificate.SharedKeys.v26192,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove464),
       (EN.Certificate.SharedKeys.v33410,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1118)]⟩,
     ⟨(blockIndex 34), (blockIndex 259), ByShape.mark34, ByShape.mark259, ByShape.template506, [
       (EN.Certificate.SharedKeys.v26181,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove464),
       (EN.Certificate.SharedKeys.v33387,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1118)]⟩,
     ⟨(blockIndex 34), (blockIndex 260), ByShape.mark34, ByShape.mark260, ByShape.template506, [
       (EN.Certificate.SharedKeys.v26173,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove464),
       (EN.Certificate.SharedKeys.v33396,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1118)]⟩,
     ⟨(blockIndex 34), (blockIndex 261), ByShape.mark34, ByShape.mark261, ByShape.template506, [
       (EN.Certificate.SharedKeys.v26191,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove464),
       (EN.Certificate.SharedKeys.v33411,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1118)]⟩,
     ⟨(blockIndex 34), (blockIndex 262), ByShape.mark34, ByShape.mark262, ByShape.template506, [
       (EN.Certificate.SharedKeys.v26190,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove464),
       (EN.Certificate.SharedKeys.v33405,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1118)]⟩,
     ⟨(blockIndex 34), (blockIndex 263), ByShape.mark34, ByShape.mark263, ByShape.template506, [
       (EN.Certificate.SharedKeys.v26194,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove464),
       (EN.Certificate.SharedKeys.v33406,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1118)]⟩,
     ⟨(blockIndex 34), (blockIndex 264), ByShape.mark34, ByShape.mark264, ByShape.template507, [
       (EN.Certificate.SharedKeys.v27016,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove467),
       (EN.Certificate.SharedKeys.v33935,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1121)]⟩,
     ⟨(blockIndex 34), (blockIndex 265), ByShape.mark34, ByShape.mark265, ByShape.template507, [
       (EN.Certificate.SharedKeys.v27033,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove466),
       (EN.Certificate.SharedKeys.v33965,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1121)]⟩,
     ⟨(blockIndex 34), (blockIndex 266), ByShape.mark34, ByShape.mark266, ByShape.template507, [
       (EN.Certificate.SharedKeys.v27032,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove467),
       (EN.Certificate.SharedKeys.v33964,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1121)]⟩,
     ⟨(blockIndex 34), (blockIndex 267), ByShape.mark34, ByShape.mark267, ByShape.template507, [
       (EN.Certificate.SharedKeys.v27033,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove467),
       (EN.Certificate.SharedKeys.v33966,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1121)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives7584
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives7616


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 34), (blockIndex 268), ByShape.mark34, ByShape.mark268, ByShape.template507, [
      (EN.Certificate.SharedKeys.v27032,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove466),
      (EN.Certificate.SharedKeys.v33939,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1122)]⟩,
     ⟨(blockIndex 34), (blockIndex 269), ByShape.mark34, ByShape.mark269, ByShape.template507, [
       (EN.Certificate.SharedKeys.v27023,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove466),
       (EN.Certificate.SharedKeys.v33946,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1121)]⟩,
     ⟨(blockIndex 34), (blockIndex 270), ByShape.mark34, ByShape.mark270, ByShape.template507, [
       (EN.Certificate.SharedKeys.v27023,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove467),
       (EN.Certificate.SharedKeys.v33955,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1121)]⟩,
     ⟨(blockIndex 34), (blockIndex 271), ByShape.mark34, ByShape.mark271, ByShape.template507, [
       (EN.Certificate.SharedKeys.v27035,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove467),
       (EN.Certificate.SharedKeys.v33967,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1121)]⟩,
     ⟨(blockIndex 34), (blockIndex 272), ByShape.mark34, ByShape.mark272, ByShape.template507, [
       (EN.Certificate.SharedKeys.v27034,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove467),
       (EN.Certificate.SharedKeys.v33949,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1122)]⟩,
     ⟨(blockIndex 34), (blockIndex 273), ByShape.mark34, ByShape.mark273, ByShape.template507, [
       (EN.Certificate.SharedKeys.v27035,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove466),
       (EN.Certificate.SharedKeys.v33957,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1122)]⟩,
     ⟨(blockIndex 34), (blockIndex 274), ByShape.mark34, ByShape.mark274, ByShape.template508, [
       (EN.Certificate.SharedKeys.v26320,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove473),
       (EN.Certificate.SharedKeys.v33455,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1129)]⟩,
     ⟨(blockIndex 34), (blockIndex 275), ByShape.mark34, ByShape.mark275, ByShape.template508, [
       (EN.Certificate.SharedKeys.v26357,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove473),
       (EN.Certificate.SharedKeys.v33487,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1129)]⟩,
     ⟨(blockIndex 34), (blockIndex 276), ByShape.mark34, ByShape.mark276, ByShape.template508, [
       (EN.Certificate.SharedKeys.v26355,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove473),
       (EN.Certificate.SharedKeys.v33486,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1129)]⟩,
     ⟨(blockIndex 34), (blockIndex 277), ByShape.mark34, ByShape.mark277, ByShape.template508, [
       (EN.Certificate.SharedKeys.v26356,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove473),
       (EN.Certificate.SharedKeys.v33488,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1129)]⟩,
     ⟨(blockIndex 34), (blockIndex 278), ByShape.mark34, ByShape.mark278, ByShape.template508, [
       (EN.Certificate.SharedKeys.v26347,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove473),
       (EN.Certificate.SharedKeys.v33465,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1129)]⟩,
     ⟨(blockIndex 34), (blockIndex 279), ByShape.mark34, ByShape.mark279, ByShape.template508, [
       (EN.Certificate.SharedKeys.v26339,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove473),
       (EN.Certificate.SharedKeys.v33474,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1129)]⟩,
     ⟨(blockIndex 34), (blockIndex 280), ByShape.mark34, ByShape.mark280, ByShape.template508, [
       (EN.Certificate.SharedKeys.v26330,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove473),
       (EN.Certificate.SharedKeys.v33444,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1129)]⟩,
     ⟨(blockIndex 34), (blockIndex 281), ByShape.mark34, ByShape.mark281, ByShape.template508, [
       (EN.Certificate.SharedKeys.v26359,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove473),
       (EN.Certificate.SharedKeys.v33489,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1129)]⟩,
     ⟨(blockIndex 34), (blockIndex 282), ByShape.mark34, ByShape.mark282, ByShape.template508, [
       (EN.Certificate.SharedKeys.v26358,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove473),
       (EN.Certificate.SharedKeys.v33483,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1129)]⟩,
     ⟨(blockIndex 34), (blockIndex 283), ByShape.mark34, ByShape.mark283, ByShape.template508, [
       (EN.Certificate.SharedKeys.v26360,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove473),
       (EN.Certificate.SharedKeys.v33484,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1129)]⟩,
     ⟨(blockIndex 34), (blockIndex 284), ByShape.mark34, ByShape.mark284, ByShape.template509, [
       (EN.Certificate.SharedKeys.v27122,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove476),
       (EN.Certificate.SharedKeys.v33986,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1132)]⟩,
     ⟨(blockIndex 34), (blockIndex 285), ByShape.mark34, ByShape.mark285, ByShape.template509, [
       (EN.Certificate.SharedKeys.v27163,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove476),
       (EN.Certificate.SharedKeys.v34016,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1132)]⟩,
     ⟨(blockIndex 34), (blockIndex 286), ByShape.mark34, ByShape.mark286, ByShape.template509, [
       (EN.Certificate.SharedKeys.v27162,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove476),
       (EN.Certificate.SharedKeys.v34015,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1132)]⟩,
     ⟨(blockIndex 34), (blockIndex 287), ByShape.mark34, ByShape.mark287, ByShape.template509, [
       (EN.Certificate.SharedKeys.v27164,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove476),
       (EN.Certificate.SharedKeys.v34017,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1132)]⟩,
     ⟨(blockIndex 34), (blockIndex 288), ByShape.mark34, ByShape.mark288, ByShape.template509, [
       (EN.Certificate.SharedKeys.v27161,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove476),
       (EN.Certificate.SharedKeys.v33990,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1133)]⟩,
     ⟨(blockIndex 34), (blockIndex 289), ByShape.mark34, ByShape.mark289, ByShape.template509, [
       (EN.Certificate.SharedKeys.v27143,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove476),
       (EN.Certificate.SharedKeys.v33997,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1132)]⟩,
     ⟨(blockIndex 34), (blockIndex 290), ByShape.mark34, ByShape.mark290, ByShape.template509, [
       (EN.Certificate.SharedKeys.v27152,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove476),
       (EN.Certificate.SharedKeys.v34006,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1132)]⟩,
     ⟨(blockIndex 34), (blockIndex 291), ByShape.mark34, ByShape.mark291, ByShape.template509, [
       (EN.Certificate.SharedKeys.v27133,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove476),
       (EN.Certificate.SharedKeys.v33979,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1132)]⟩,
     ⟨(blockIndex 34), (blockIndex 292), ByShape.mark34, ByShape.mark292, ByShape.template509, [
       (EN.Certificate.SharedKeys.v27167,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove476),
       (EN.Certificate.SharedKeys.v34018,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1132)]⟩,
     ⟨(blockIndex 34), (blockIndex 293), ByShape.mark34, ByShape.mark293, ByShape.template509, [
       (EN.Certificate.SharedKeys.v27165,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove476),
       (EN.Certificate.SharedKeys.v34000,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1133)]⟩,
     ⟨(blockIndex 34), (blockIndex 294), ByShape.mark34, ByShape.mark294, ByShape.template509, [
       (EN.Certificate.SharedKeys.v27166,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove476),
       (EN.Certificate.SharedKeys.v34008,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0008.maskMove1133)]⟩,
     ⟨(blockIndex 34), (blockIndex 295), ByShape.mark34, ByShape.mark295, ByShape.template510, [
       (EN.Certificate.SharedKeys.v30522,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove494),
       (EN.Certificate.SharedKeys.v34071,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1158)]⟩,
     ⟨(blockIndex 34), (blockIndex 296), ByShape.mark34, ByShape.mark296, ByShape.template510, [
       (EN.Certificate.SharedKeys.v30550,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove494),
       (EN.Certificate.SharedKeys.v34090,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1158)]⟩,
     ⟨(blockIndex 34), (blockIndex 297), ByShape.mark34, ByShape.mark297, ByShape.template510, [
       (EN.Certificate.SharedKeys.v30551,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove494),
       (EN.Certificate.SharedKeys.v34091,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1158)]⟩,
     ⟨(blockIndex 34), (blockIndex 298), ByShape.mark34, ByShape.mark298, ByShape.template510, [
       (EN.Certificate.SharedKeys.v30552,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove494),
       (EN.Certificate.SharedKeys.v34092,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1158)]⟩,
     ⟨(blockIndex 34), (blockIndex 299), ByShape.mark34, ByShape.mark299, ByShape.template510, [
       (EN.Certificate.SharedKeys.v30532,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove494),
       (EN.Certificate.SharedKeys.v34078,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1158)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives7616
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives7648


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 34), (blockIndex 300), ByShape.mark34, ByShape.mark300, ByShape.template510, [
      (EN.Certificate.SharedKeys.v30541,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove494),
      (EN.Certificate.SharedKeys.v34084,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1158)]⟩,
     ⟨(blockIndex 34), (blockIndex 301), ByShape.mark34, ByShape.mark301, ByShape.template510, [
       (EN.Certificate.SharedKeys.v30556,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove494),
       (EN.Certificate.SharedKeys.v34093,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1158)]⟩,
     ⟨(blockIndex 34), (blockIndex 302), ByShape.mark34, ByShape.mark302, ByShape.template510, [
       (EN.Certificate.SharedKeys.v30553,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove494),
       (EN.Certificate.SharedKeys.v34033,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1158)]⟩,
     ⟨(blockIndex 34), (blockIndex 303), ByShape.mark34, ByShape.mark303, ByShape.template510, [
       (EN.Certificate.SharedKeys.v30554,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove494),
       (EN.Certificate.SharedKeys.v34044,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1158)]⟩,
     ⟨(blockIndex 34), (blockIndex 304), ByShape.mark34, ByShape.mark304, ByShape.template510, [
       (EN.Certificate.SharedKeys.v30555,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove494),
       (EN.Certificate.SharedKeys.v34054,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1158)]⟩,
     ⟨(blockIndex 34), (blockIndex 305), ByShape.mark34, ByShape.mark305, ByShape.template511, [
       (EN.Certificate.SharedKeys.v31020,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove496),
       (EN.Certificate.SharedKeys.v34253,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1161)]⟩,
     ⟨(blockIndex 34), (blockIndex 306), ByShape.mark34, ByShape.mark306, ByShape.template511, [
       (EN.Certificate.SharedKeys.v31052,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove496),
       (EN.Certificate.SharedKeys.v34272,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1161)]⟩,
     ⟨(blockIndex 34), (blockIndex 307), ByShape.mark34, ByShape.mark307, ByShape.template511, [
       (EN.Certificate.SharedKeys.v31053,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove496),
       (EN.Certificate.SharedKeys.v34273,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1161)]⟩,
     ⟨(blockIndex 34), (blockIndex 308), ByShape.mark34, ByShape.mark308, ByShape.template511, [
       (EN.Certificate.SharedKeys.v31054,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove496),
       (EN.Certificate.SharedKeys.v34274,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1161)]⟩,
     ⟨(blockIndex 34), (blockIndex 309), ByShape.mark34, ByShape.mark309, ByShape.template511, [
       (EN.Certificate.SharedKeys.v31051,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove496),
       (EN.Certificate.SharedKeys.v34203,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1161)]⟩,
     ⟨(blockIndex 34), (blockIndex 310), ByShape.mark34, ByShape.mark310, ByShape.template511, [
       (EN.Certificate.SharedKeys.v31031,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove496),
       (EN.Certificate.SharedKeys.v34260,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1161)]⟩,
     ⟨(blockIndex 34), (blockIndex 311), ByShape.mark34, ByShape.mark311, ByShape.template511, [
       (EN.Certificate.SharedKeys.v31041,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove496),
       (EN.Certificate.SharedKeys.v34266,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1161)]⟩,
     ⟨(blockIndex 34), (blockIndex 312), ByShape.mark34, ByShape.mark312, ByShape.template511, [
       (EN.Certificate.SharedKeys.v31058,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove496),
       (EN.Certificate.SharedKeys.v34275,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1161)]⟩,
     ⟨(blockIndex 34), (blockIndex 313), ByShape.mark34, ByShape.mark313, ByShape.template511, [
       (EN.Certificate.SharedKeys.v31055,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove496),
       (EN.Certificate.SharedKeys.v34215,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1161)]⟩,
     ⟨(blockIndex 34), (blockIndex 314), ByShape.mark34, ByShape.mark314, ByShape.template511, [
       (EN.Certificate.SharedKeys.v31056,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove496),
       (EN.Certificate.SharedKeys.v34226,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1161)]⟩,
     ⟨(blockIndex 34), (blockIndex 315), ByShape.mark34, ByShape.mark315, ByShape.template511, [
       (EN.Certificate.SharedKeys.v31057,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove496),
       (EN.Certificate.SharedKeys.v34236,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1161)]⟩,
     ⟨(blockIndex 34), (blockIndex 316), ByShape.mark34, ByShape.mark316, ByShape.template512, [
       (EN.Certificate.SharedKeys.v30589,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove502),
       (EN.Certificate.SharedKeys.v34162,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1172)]⟩,
     ⟨(blockIndex 34), (blockIndex 317), ByShape.mark34, ByShape.mark317, ByShape.template512, [
       (EN.Certificate.SharedKeys.v30611,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove502),
       (EN.Certificate.SharedKeys.v34181,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1172)]⟩,
     ⟨(blockIndex 34), (blockIndex 318), ByShape.mark34, ByShape.mark318, ByShape.template512, [
       (EN.Certificate.SharedKeys.v30612,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove502),
       (EN.Certificate.SharedKeys.v34182,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1172)]⟩,
     ⟨(blockIndex 34), (blockIndex 319), ByShape.mark34, ByShape.mark319, ByShape.template512, [
       (EN.Certificate.SharedKeys.v30613,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove502),
       (EN.Certificate.SharedKeys.v34183,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1172)]⟩,
     ⟨(blockIndex 34), (blockIndex 320), ByShape.mark34, ByShape.mark320, ByShape.template512, [
       (EN.Certificate.SharedKeys.v30599,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove502),
       (EN.Certificate.SharedKeys.v34169,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1172)]⟩,
     ⟨(blockIndex 34), (blockIndex 321), ByShape.mark34, ByShape.mark321, ByShape.template512, [
       (EN.Certificate.SharedKeys.v30605,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove502),
       (EN.Certificate.SharedKeys.v34175,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1172)]⟩,
     ⟨(blockIndex 34), (blockIndex 322), ByShape.mark34, ByShape.mark322, ByShape.template512, [
       (EN.Certificate.SharedKeys.v30589,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove503),
       (EN.Certificate.SharedKeys.v34112,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1172)]⟩,
     ⟨(blockIndex 34), (blockIndex 323), ByShape.mark34, ByShape.mark323, ByShape.template512, [
       (EN.Certificate.SharedKeys.v30614,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove502),
       (EN.Certificate.SharedKeys.v34184,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1172)]⟩,
     ⟨(blockIndex 34), (blockIndex 324), ByShape.mark34, ByShape.mark324, ByShape.template512, [
       (EN.Certificate.SharedKeys.v30611,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove503),
       (EN.Certificate.SharedKeys.v34124,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1172)]⟩,
     ⟨(blockIndex 34), (blockIndex 325), ByShape.mark34, ByShape.mark325, ByShape.template512, [
       (EN.Certificate.SharedKeys.v30612,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove503),
       (EN.Certificate.SharedKeys.v34135,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1172)]⟩,
     ⟨(blockIndex 34), (blockIndex 326), ByShape.mark34, ByShape.mark326, ByShape.template512, [
       (EN.Certificate.SharedKeys.v30613,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove503),
       (EN.Certificate.SharedKeys.v34145,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1172)]⟩,
     ⟨(blockIndex 34), (blockIndex 327), ByShape.mark34, ByShape.mark327, ByShape.template513, [
       (EN.Certificate.SharedKeys.v31099,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove505),
       (EN.Certificate.SharedKeys.v34358,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1177)]⟩,
     ⟨(blockIndex 34), (blockIndex 328), ByShape.mark34, ByShape.mark328, ByShape.template513, [
       (EN.Certificate.SharedKeys.v31125,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove505),
       (EN.Certificate.SharedKeys.v34377,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1177)]⟩,
     ⟨(blockIndex 34), (blockIndex 329), ByShape.mark34, ByShape.mark329, ByShape.template513, [
       (EN.Certificate.SharedKeys.v31126,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove505),
       (EN.Certificate.SharedKeys.v34378,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1177)]⟩,
     ⟨(blockIndex 34), (blockIndex 330), ByShape.mark34, ByShape.mark330, ByShape.template513, [
       (EN.Certificate.SharedKeys.v31127,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove505),
       (EN.Certificate.SharedKeys.v34379,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1177)]⟩,
     ⟨(blockIndex 34), (blockIndex 331), ByShape.mark34, ByShape.mark331, ByShape.template513, [
       (EN.Certificate.SharedKeys.v31124,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove505),
       (EN.Certificate.SharedKeys.v34308,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1177)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives7648
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives7680


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 34), (blockIndex 332), ByShape.mark34, ByShape.mark332, ByShape.template513, [
      (EN.Certificate.SharedKeys.v31110,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove505),
      (EN.Certificate.SharedKeys.v34365,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1177)]⟩,
     ⟨(blockIndex 34), (blockIndex 333), ByShape.mark34, ByShape.mark333, ByShape.template513, [
       (EN.Certificate.SharedKeys.v31117,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove505),
       (EN.Certificate.SharedKeys.v34371,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1177)]⟩,
     ⟨(blockIndex 34), (blockIndex 334), ByShape.mark34, ByShape.mark334, ByShape.template513, [
       (EN.Certificate.SharedKeys.v31099,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove506),
       (EN.Certificate.SharedKeys.v34295,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1177)]⟩,
     ⟨(blockIndex 34), (blockIndex 335), ByShape.mark34, ByShape.mark335, ByShape.template513, [
       (EN.Certificate.SharedKeys.v31128,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove505),
       (EN.Certificate.SharedKeys.v34380,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1177)]⟩,
     ⟨(blockIndex 34), (blockIndex 336), ByShape.mark34, ByShape.mark336, ByShape.template513, [
       (EN.Certificate.SharedKeys.v31125,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove506),
       (EN.Certificate.SharedKeys.v34320,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1177)]⟩,
     ⟨(blockIndex 34), (blockIndex 337), ByShape.mark34, ByShape.mark337, ByShape.template513, [
       (EN.Certificate.SharedKeys.v31126,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove506),
       (EN.Certificate.SharedKeys.v34331,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1177)]⟩,
     ⟨(blockIndex 34), (blockIndex 338), ByShape.mark34, ByShape.mark338, ByShape.template513, [
       (EN.Certificate.SharedKeys.v31127,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0003.maskMove506),
       (EN.Certificate.SharedKeys.v34341,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0009.maskMove1177)]⟩,
     ⟨(blockIndex 35), (blockIndex 35), ByShape.mark35, ByShape.mark35, ByShape.template446, [
       (EN.Certificate.SharedKeys.v03064,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 35), (blockIndex 36), ByShape.mark35, ByShape.mark36, ByShape.template447, [
       (EN.Certificate.SharedKeys.v06654,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove4)]⟩,
     ⟨(blockIndex 35), (blockIndex 37), ByShape.mark35, ByShape.mark37, ByShape.template448, [
       (EN.Certificate.SharedKeys.v07909,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 35), (blockIndex 38), ByShape.mark35, ByShape.mark38, ByShape.template448, [
       (EN.Certificate.SharedKeys.v07947,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 35), (blockIndex 39), ByShape.mark35, ByShape.mark39, ByShape.template448, [
       (EN.Certificate.SharedKeys.v07979,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 35), (blockIndex 40), ByShape.mark35, ByShape.mark40, ByShape.template448, [
       (EN.Certificate.SharedKeys.v08020,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 35), (blockIndex 41), ByShape.mark35, ByShape.mark41, ByShape.template448, [
       (EN.Certificate.SharedKeys.v08020,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove6)]⟩,
     ⟨(blockIndex 35), (blockIndex 42), ByShape.mark35, ByShape.mark42, ByShape.template448, [
       (EN.Certificate.SharedKeys.v08039,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 35), (blockIndex 43), ByShape.mark35, ByShape.mark43, ByShape.template448, [
       (EN.Certificate.SharedKeys.v08059,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 35), (blockIndex 44), ByShape.mark35, ByShape.mark44, ByShape.template448, [
       (EN.Certificate.SharedKeys.v08059,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove6)]⟩,
     ⟨(blockIndex 35), (blockIndex 45), ByShape.mark35, ByShape.mark45, ByShape.template448, [
       (EN.Certificate.SharedKeys.v08065,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove5)]⟩,
     ⟨(blockIndex 35), (blockIndex 46), ByShape.mark35, ByShape.mark46, ByShape.template449, [
       (EN.Certificate.SharedKeys.v02916,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 35), (blockIndex 47), ByShape.mark35, ByShape.mark47, ByShape.template450, [
       (EN.Certificate.SharedKeys.v06526,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove7)]⟩,
     ⟨(blockIndex 35), (blockIndex 48), ByShape.mark35, ByShape.mark48, ByShape.template449, [
       (EN.Certificate.SharedKeys.v02895,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 35), (blockIndex 49), ByShape.mark35, ByShape.mark49, ByShape.template450, [
       (EN.Certificate.SharedKeys.v06421,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove7)]⟩,
     ⟨(blockIndex 35), (blockIndex 50), ByShape.mark35, ByShape.mark50, ByShape.template449, [
       (EN.Certificate.SharedKeys.v03013,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 35), (blockIndex 51), ByShape.mark35, ByShape.mark51, ByShape.template450, [
       (EN.Certificate.SharedKeys.v06540,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove7)]⟩,
     ⟨(blockIndex 35), (blockIndex 52), ByShape.mark35, ByShape.mark52, ByShape.template449, [
       (EN.Certificate.SharedKeys.v02992,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 35), (blockIndex 53), ByShape.mark35, ByShape.mark53, ByShape.template450, [
       (EN.Certificate.SharedKeys.v06533,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove7)]⟩,
     ⟨(blockIndex 35), (blockIndex 54), ByShape.mark35, ByShape.mark54, ByShape.template449, [
       (EN.Certificate.SharedKeys.v03047,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 35), (blockIndex 55), ByShape.mark35, ByShape.mark55, ByShape.template450, [
       (EN.Certificate.SharedKeys.v06470,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove7)]⟩,
     ⟨(blockIndex 35), (blockIndex 56), ByShape.mark35, ByShape.mark56, ByShape.template449, [
       (EN.Certificate.SharedKeys.v03084,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 35), (blockIndex 57), ByShape.mark35, ByShape.mark57, ByShape.template450, [
       (EN.Certificate.SharedKeys.v06547,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove7)]⟩,
     ⟨(blockIndex 35), (blockIndex 58), ByShape.mark35, ByShape.mark58, ByShape.template449, [
       (EN.Certificate.SharedKeys.v03068,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 35), (blockIndex 59), ByShape.mark35, ByShape.mark59, ByShape.template450, [
       (EN.Certificate.SharedKeys.v06512,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove7)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives7680
end
end

section
section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives7712


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 35), (blockIndex 60), ByShape.mark35, ByShape.mark60, ByShape.template450, [
      (EN.Certificate.SharedKeys.v06519,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove7)]⟩,
     ⟨(blockIndex 35), (blockIndex 61), ByShape.mark35, ByShape.mark61, ByShape.template451, [
       (EN.Certificate.SharedKeys.v07940,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 35), (blockIndex 62), ByShape.mark35, ByShape.mark62, ByShape.template451, [
       (EN.Certificate.SharedKeys.v07902,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 35), (blockIndex 63), ByShape.mark35, ByShape.mark63, ByShape.template451, [
       (EN.Certificate.SharedKeys.v08005,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 35), (blockIndex 64), ByShape.mark35, ByShape.mark64, ByShape.template451, [
       (EN.Certificate.SharedKeys.v07972,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 35), (blockIndex 65), ByShape.mark35, ByShape.mark65, ByShape.template451, [
       (EN.Certificate.SharedKeys.v08012,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove9)]⟩,
     ⟨(blockIndex 35), (blockIndex 66), ByShape.mark35, ByShape.mark66, ByShape.template451, [
       (EN.Certificate.SharedKeys.v08032,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 35), (blockIndex 67), ByShape.mark35, ByShape.mark67, ByShape.template451, [
       (EN.Certificate.SharedKeys.v08058,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 35), (blockIndex 68), ByShape.mark35, ByShape.mark68, ByShape.template451, [
       (EN.Certificate.SharedKeys.v08045,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 35), (blockIndex 69), ByShape.mark35, ByShape.mark69, ByShape.template451, [
       (EN.Certificate.SharedKeys.v08051,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove8)]⟩,
     ⟨(blockIndex 35), (blockIndex 70), ByShape.mark35, ByShape.mark70, ByShape.template452, [
       (EN.Certificate.SharedKeys.v10246,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove12)]⟩,
     ⟨(blockIndex 35), (blockIndex 71), ByShape.mark35, ByShape.mark71, ByShape.template452, [
       (EN.Certificate.SharedKeys.v10237,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 35), (blockIndex 72), ByShape.mark35, ByShape.mark72, ByShape.template452, [
       (EN.Certificate.SharedKeys.v10275,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove10)]⟩,
     ⟨(blockIndex 35), (blockIndex 73), ByShape.mark35, ByShape.mark73, ByShape.template452, [
       (EN.Certificate.SharedKeys.v10268,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove11)]⟩,
     ⟨(blockIndex 35), (blockIndex 74), ByShape.mark35, ByShape.mark74, ByShape.template452, [
       (EN.Certificate.SharedKeys.v10231,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove15)]⟩,
     ⟨(blockIndex 35), (blockIndex 75), ByShape.mark35, ByShape.mark75, ByShape.template452, [
       (EN.Certificate.SharedKeys.v10263,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove15)]⟩,
     ⟨(blockIndex 35), (blockIndex 76), ByShape.mark35, ByShape.mark76, ByShape.template452, [
       (EN.Certificate.SharedKeys.v10269,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove15)]⟩,
     ⟨(blockIndex 35), (blockIndex 77), ByShape.mark35, ByShape.mark77, ByShape.template452, [
       (EN.Certificate.SharedKeys.v10252,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove15)]⟩,
     ⟨(blockIndex 35), (blockIndex 78), ByShape.mark35, ByShape.mark78, ByShape.template452, [
       (EN.Certificate.SharedKeys.v10257,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove13)]⟩,
     ⟨(blockIndex 35), (blockIndex 79), ByShape.mark35, ByShape.mark79, ByShape.template453, [
       (EN.Certificate.SharedKeys.v10792,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 35), (blockIndex 80), ByShape.mark35, ByShape.mark80, ByShape.template453, [
       (EN.Certificate.SharedKeys.v10777,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove17)]⟩,
     ⟨(blockIndex 35), (blockIndex 81), ByShape.mark35, ByShape.mark81, ByShape.template453, [
       (EN.Certificate.SharedKeys.v10870,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 35), (blockIndex 82), ByShape.mark35, ByShape.mark82, ByShape.template453, [
       (EN.Certificate.SharedKeys.v10855,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove17)]⟩,
     ⟨(blockIndex 35), (blockIndex 83), ByShape.mark35, ByShape.mark83, ByShape.template453, [
       (EN.Certificate.SharedKeys.v10822,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove17)]⟩,
     ⟨(blockIndex 35), (blockIndex 84), ByShape.mark35, ByShape.mark84, ByShape.template453, [
       (EN.Certificate.SharedKeys.v10888,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove17)]⟩,
     ⟨(blockIndex 35), (blockIndex 85), ByShape.mark35, ByShape.mark85, ByShape.template453, [
       (EN.Certificate.SharedKeys.v10927,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove17)]⟩,
     ⟨(blockIndex 35), (blockIndex 86), ByShape.mark35, ByShape.mark86, ByShape.template453, [
       (EN.Certificate.SharedKeys.v10915,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove16)]⟩,
     ⟨(blockIndex 35), (blockIndex 87), ByShape.mark35, ByShape.mark87, ByShape.template453, [
       (EN.Certificate.SharedKeys.v10921,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove17)]⟩,
     ⟨(blockIndex 35), (blockIndex 88), ByShape.mark35, ByShape.mark88, ByShape.template453, [
       (EN.Certificate.SharedKeys.v10902,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove17)]⟩,
     ⟨(blockIndex 35), (blockIndex 89), ByShape.mark35, ByShape.mark89, ByShape.template454, [
       (EN.Certificate.SharedKeys.v02915,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 35), (blockIndex 90), ByShape.mark35, ByShape.mark90, ByShape.template455, [
       (EN.Certificate.SharedKeys.v08730,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 35), (blockIndex 91), ByShape.mark35, ByShape.mark91, ByShape.template454, [
       (EN.Certificate.SharedKeys.v02889,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives7712
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives7744


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 35), (blockIndex 92), ByShape.mark35, ByShape.mark92, ByShape.template455, [
      (EN.Certificate.SharedKeys.v08737,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 35), (blockIndex 93), ByShape.mark35, ByShape.mark93, ByShape.template454, [
       (EN.Certificate.SharedKeys.v03012,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 35), (blockIndex 94), ByShape.mark35, ByShape.mark94, ByShape.template455, [
       (EN.Certificate.SharedKeys.v08667,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 35), (blockIndex 95), ByShape.mark35, ByShape.mark95, ByShape.template454, [
       (EN.Certificate.SharedKeys.v02986,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 35), (blockIndex 96), ByShape.mark35, ByShape.mark96, ByShape.template455, [
       (EN.Certificate.SharedKeys.v08744,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 35), (blockIndex 97), ByShape.mark35, ByShape.mark97, ByShape.template454, [
       (EN.Certificate.SharedKeys.v03041,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 35), (blockIndex 98), ByShape.mark35, ByShape.mark98, ByShape.template455, [
       (EN.Certificate.SharedKeys.v08751,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 35), (blockIndex 99), ByShape.mark35, ByShape.mark99, ByShape.template454, [
       (EN.Certificate.SharedKeys.v03081,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 35), (blockIndex 100), ByShape.mark35, ByShape.mark100, ByShape.template455, [
       (EN.Certificate.SharedKeys.v08758,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 35), (blockIndex 101), ByShape.mark35, ByShape.mark101, ByShape.template454, [
       (EN.Certificate.SharedKeys.v03062,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 35), (blockIndex 102), ByShape.mark35, ByShape.mark102, ByShape.template455, [
       (EN.Certificate.SharedKeys.v08716,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 35), (blockIndex 103), ByShape.mark35, ByShape.mark103, ByShape.template455, [
       (EN.Certificate.SharedKeys.v08723,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove18)]⟩,
     ⟨(blockIndex 35), (blockIndex 104), ByShape.mark35, ByShape.mark104, ByShape.template456, [
       (EN.Certificate.SharedKeys.v10103,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 35), (blockIndex 105), ByShape.mark35, ByShape.mark105, ByShape.template456, [
       (EN.Certificate.SharedKeys.v10128,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 35), (blockIndex 106), ByShape.mark35, ByShape.mark106, ByShape.template456, [
       (EN.Certificate.SharedKeys.v10088,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 35), (blockIndex 107), ByShape.mark35, ByShape.mark107, ByShape.template456, [
       (EN.Certificate.SharedKeys.v10154,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 35), (blockIndex 108), ByShape.mark35, ByShape.mark108, ByShape.template456, [
       (EN.Certificate.SharedKeys.v10169,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove19)]⟩,
     ⟨(blockIndex 35), (blockIndex 109), ByShape.mark35, ByShape.mark109, ByShape.template456, [
       (EN.Certificate.SharedKeys.v10195,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 35), (blockIndex 110), ByShape.mark35, ByShape.mark110, ByShape.template456, [
       (EN.Certificate.SharedKeys.v10201,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 35), (blockIndex 111), ByShape.mark35, ByShape.mark111, ByShape.template456, [
       (EN.Certificate.SharedKeys.v10182,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 35), (blockIndex 112), ByShape.mark35, ByShape.mark112, ByShape.template456, [
       (EN.Certificate.SharedKeys.v10189,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove20)]⟩,
     ⟨(blockIndex 35), (blockIndex 113), ByShape.mark35, ByShape.mark113, ByShape.template457, [
       (EN.Certificate.SharedKeys.v10466,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 35), (blockIndex 114), ByShape.mark35, ByShape.mark114, ByShape.template457, [
       (EN.Certificate.SharedKeys.v10676,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 35), (blockIndex 115), ByShape.mark35, ByShape.mark115, ByShape.template457, [
       (EN.Certificate.SharedKeys.v10648,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 35), (blockIndex 116), ByShape.mark35, ByShape.mark116, ByShape.template457, [
       (EN.Certificate.SharedKeys.v10697,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 35), (blockIndex 117), ByShape.mark35, ByShape.mark117, ByShape.template457, [
       (EN.Certificate.SharedKeys.v10522,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 35), (blockIndex 118), ByShape.mark35, ByShape.mark118, ByShape.template457, [
       (EN.Certificate.SharedKeys.v10613,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 35), (blockIndex 119), ByShape.mark35, ByShape.mark119, ByShape.template457, [
       (EN.Certificate.SharedKeys.v10571,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 35), (blockIndex 120), ByShape.mark35, ByShape.mark120, ByShape.template457, [
       (EN.Certificate.SharedKeys.v10711,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 35), (blockIndex 121), ByShape.mark35, ByShape.mark121, ByShape.template457, [
       (EN.Certificate.SharedKeys.v10718,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove21)]⟩,
     ⟨(blockIndex 35), (blockIndex 122), ByShape.mark35, ByShape.mark122, ByShape.template458, [
       (EN.Certificate.SharedKeys.v11299,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 35), (blockIndex 123), ByShape.mark35, ByShape.mark123, ByShape.template458, [
       (EN.Certificate.SharedKeys.v11386,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove22)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives7744
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives7776


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 35), (blockIndex 124), ByShape.mark35, ByShape.mark124, ByShape.template458, [
      (EN.Certificate.SharedKeys.v11338,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 35), (blockIndex 125), ByShape.mark35, ByShape.mark125, ByShape.template458, [
       (EN.Certificate.SharedKeys.v11419,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 35), (blockIndex 126), ByShape.mark35, ByShape.mark126, ByShape.template458, [
       (EN.Certificate.SharedKeys.v11393,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove23)]⟩,
     ⟨(blockIndex 35), (blockIndex 127), ByShape.mark35, ByShape.mark127, ByShape.template458, [
       (EN.Certificate.SharedKeys.v11446,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 35), (blockIndex 128), ByShape.mark35, ByShape.mark128, ByShape.template458, [
       (EN.Certificate.SharedKeys.v11466,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 35), (blockIndex 129), ByShape.mark35, ByShape.mark129, ByShape.template458, [
       (EN.Certificate.SharedKeys.v11453,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove23)]⟩,
     ⟨(blockIndex 35), (blockIndex 130), ByShape.mark35, ByShape.mark130, ByShape.template458, [
       (EN.Certificate.SharedKeys.v11473,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 35), (blockIndex 131), ByShape.mark35, ByShape.mark131, ByShape.template458, [
       (EN.Certificate.SharedKeys.v11479,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove22)]⟩,
     ⟨(blockIndex 35), (blockIndex 132), ByShape.mark35, ByShape.mark132, ByShape.template459, [
       (EN.Certificate.SharedKeys.v12630,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove25)]⟩,
     ⟨(blockIndex 35), (blockIndex 133), ByShape.mark35, ByShape.mark133, ByShape.template459, [
       (EN.Certificate.SharedKeys.v12596,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove25)]⟩,
     ⟨(blockIndex 35), (blockIndex 134), ByShape.mark35, ByShape.mark134, ByShape.template459, [
       (EN.Certificate.SharedKeys.v12617,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove25)]⟩,
     ⟨(blockIndex 35), (blockIndex 135), ByShape.mark35, ByShape.mark135, ByShape.template459, [
       (EN.Certificate.SharedKeys.v12635,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove25)]⟩,
     ⟨(blockIndex 35), (blockIndex 136), ByShape.mark35, ByShape.mark136, ByShape.template459, [
       (EN.Certificate.SharedKeys.v12603,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove25)]⟩,
     ⟨(blockIndex 35), (blockIndex 137), ByShape.mark35, ByShape.mark137, ByShape.template459, [
       (EN.Certificate.SharedKeys.v12642,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove25)]⟩,
     ⟨(blockIndex 35), (blockIndex 138), ByShape.mark35, ByShape.mark138, ByShape.template459, [
       (EN.Certificate.SharedKeys.v12589,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove25)]⟩,
     ⟨(blockIndex 35), (blockIndex 139), ByShape.mark35, ByShape.mark139, ByShape.template459, [
       (EN.Certificate.SharedKeys.v12610,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove25)]⟩,
     ⟨(blockIndex 35), (blockIndex 140), ByShape.mark35, ByShape.mark140, ByShape.template459, [
       (EN.Certificate.SharedKeys.v12624,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove25)]⟩,
     ⟨(blockIndex 35), (blockIndex 141), ByShape.mark35, ByShape.mark141, ByShape.template460, [
       (EN.Certificate.SharedKeys.v13181,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 35), (blockIndex 142), ByShape.mark35, ByShape.mark142, ByShape.template460, [
       (EN.Certificate.SharedKeys.v13225,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 35), (blockIndex 143), ByShape.mark35, ByShape.mark143, ByShape.template460, [
       (EN.Certificate.SharedKeys.v13272,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 35), (blockIndex 144), ByShape.mark35, ByShape.mark144, ByShape.template460, [
       (EN.Certificate.SharedKeys.v13311,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 35), (blockIndex 145), ByShape.mark35, ByShape.mark145, ByShape.template460, [
       (EN.Certificate.SharedKeys.v13279,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove27)]⟩,
     ⟨(blockIndex 35), (blockIndex 146), ByShape.mark35, ByShape.mark146, ByShape.template460, [
       (EN.Certificate.SharedKeys.v13336,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 35), (blockIndex 147), ByShape.mark35, ByShape.mark147, ByShape.template460, [
       (EN.Certificate.SharedKeys.v13355,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 35), (blockIndex 148), ByShape.mark35, ByShape.mark148, ByShape.template460, [
       (EN.Certificate.SharedKeys.v13368,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 35), (blockIndex 149), ByShape.mark35, ByShape.mark149, ByShape.template460, [
       (EN.Certificate.SharedKeys.v13374,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 35), (blockIndex 150), ByShape.mark35, ByShape.mark150, ByShape.template460, [
       (EN.Certificate.SharedKeys.v13381,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove26)]⟩,
     ⟨(blockIndex 35), (blockIndex 151), ByShape.mark35, ByShape.mark151, ByShape.template461, [
       (EN.Certificate.SharedKeys.v13655,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove29)]⟩,
     ⟨(blockIndex 35), (blockIndex 152), ByShape.mark35, ByShape.mark152, ByShape.template461, [
       (EN.Certificate.SharedKeys.v13713,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 35), (blockIndex 153), ByShape.mark35, ByShape.mark153, ByShape.template461, [
       (EN.Certificate.SharedKeys.v13760,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 35), (blockIndex 154), ByShape.mark35, ByShape.mark154, ByShape.template461, [
       (EN.Certificate.SharedKeys.v13793,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 35), (blockIndex 155), ByShape.mark35, ByShape.mark155, ByShape.template461, [
       (EN.Certificate.SharedKeys.v13707,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove29)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives7776
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives7808


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 35), (blockIndex 156), ByShape.mark35, ByShape.mark156, ByShape.template461, [
      (EN.Certificate.SharedKeys.v13787,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove29)]⟩,
     ⟨(blockIndex 35), (blockIndex 157), ByShape.mark35, ByShape.mark157, ByShape.template461, [
       (EN.Certificate.SharedKeys.v13754,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove29)]⟩,
     ⟨(blockIndex 35), (blockIndex 158), ByShape.mark35, ByShape.mark158, ByShape.template461, [
       (EN.Certificate.SharedKeys.v13808,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove29)]⟩,
     ⟨(blockIndex 35), (blockIndex 159), ByShape.mark35, ByShape.mark159, ByShape.template461, [
       (EN.Certificate.SharedKeys.v13813,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove28)]⟩,
     ⟨(blockIndex 35), (blockIndex 160), ByShape.mark35, ByShape.mark160, ByShape.template461, [
       (EN.Certificate.SharedKeys.v13820,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove29)]⟩,
     ⟨(blockIndex 35), (blockIndex 161), ByShape.mark35, ByShape.mark161, ByShape.template462, [
       (EN.Certificate.SharedKeys.v14100,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 35), (blockIndex 162), ByShape.mark35, ByShape.mark162, ByShape.template462, [
       (EN.Certificate.SharedKeys.v14162,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 35), (blockIndex 163), ByShape.mark35, ByShape.mark163, ByShape.template462, [
       (EN.Certificate.SharedKeys.v14207,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 35), (blockIndex 164), ByShape.mark35, ByShape.mark164, ByShape.template462, [
       (EN.Certificate.SharedKeys.v14239,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 35), (blockIndex 165), ByShape.mark35, ByShape.mark165, ByShape.template462, [
       (EN.Certificate.SharedKeys.v14169,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove31)]⟩,
     ⟨(blockIndex 35), (blockIndex 166), ByShape.mark35, ByShape.mark166, ByShape.template462, [
       (EN.Certificate.SharedKeys.v14273,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 35), (blockIndex 167), ByShape.mark35, ByShape.mark167, ByShape.template462, [
       (EN.Certificate.SharedKeys.v14299,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 35), (blockIndex 168), ByShape.mark35, ByShape.mark168, ByShape.template462, [
       (EN.Certificate.SharedKeys.v14280,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove31)]⟩,
     ⟨(blockIndex 35), (blockIndex 169), ByShape.mark35, ByShape.mark169, ByShape.template462, [
       (EN.Certificate.SharedKeys.v14319,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 35), (blockIndex 170), ByShape.mark35, ByShape.mark170, ByShape.template462, [
       (EN.Certificate.SharedKeys.v14312,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 35), (blockIndex 171), ByShape.mark35, ByShape.mark171, ByShape.template462, [
       (EN.Certificate.SharedKeys.v14325,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove30)]⟩,
     ⟨(blockIndex 35), (blockIndex 172), ByShape.mark35, ByShape.mark172, ByShape.template463, [
       (EN.Certificate.SharedKeys.v02914,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 35), (blockIndex 173), ByShape.mark35, ByShape.mark173, ByShape.template464, [
       (EN.Certificate.SharedKeys.v08862,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 35), (blockIndex 174), ByShape.mark35, ByShape.mark174, ByShape.template463, [
       (EN.Certificate.SharedKeys.v02890,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 35), (blockIndex 175), ByShape.mark35, ByShape.mark175, ByShape.template464, [
       (EN.Certificate.SharedKeys.v08834,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 35), (blockIndex 176), ByShape.mark35, ByShape.mark176, ByShape.template463, [
       (EN.Certificate.SharedKeys.v03011,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove0)]⟩,
     ⟨(blockIndex 35), (blockIndex 177), ByShape.mark35, ByShape.mark177, ByShape.template464, [
       (EN.Certificate.SharedKeys.v08883,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 35), (blockIndex 178), ByShape.mark35, ByShape.mark178, ByShape.template463, [
       (EN.Certificate.SharedKeys.v02987,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 35), (blockIndex 179), ByShape.mark35, ByShape.mark179, ByShape.template464, [
       (EN.Certificate.SharedKeys.v08708,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 35), (blockIndex 180), ByShape.mark35, ByShape.mark180, ByShape.template463, [
       (EN.Certificate.SharedKeys.v03042,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 35), (blockIndex 181), ByShape.mark35, ByShape.mark181, ByShape.template464, [
       (EN.Certificate.SharedKeys.v08897,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 35), (blockIndex 182), ByShape.mark35, ByShape.mark182, ByShape.template463, [
       (EN.Certificate.SharedKeys.v03082,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 35), (blockIndex 183), ByShape.mark35, ByShape.mark183, ByShape.template464, [
       (EN.Certificate.SharedKeys.v08757,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 35), (blockIndex 184), ByShape.mark35, ByShape.mark184, ByShape.template463, [
       (EN.Certificate.SharedKeys.v03063,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove1)]⟩,
     ⟨(blockIndex 35), (blockIndex 185), ByShape.mark35, ByShape.mark185, ByShape.template464, [
       (EN.Certificate.SharedKeys.v08904,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 35), (blockIndex 186), ByShape.mark35, ByShape.mark186, ByShape.template464, [
       (EN.Certificate.SharedKeys.v08799,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove32)]⟩,
     ⟨(blockIndex 35), (blockIndex 187), ByShape.mark35, ByShape.mark187, ByShape.template465, [
       (EN.Certificate.SharedKeys.v10134,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove33)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives7808
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives7840


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 35), (blockIndex 188), ByShape.mark35, ByShape.mark188, ByShape.template465, [
      (EN.Certificate.SharedKeys.v10094,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove33)]⟩,
     ⟨(blockIndex 35), (blockIndex 189), ByShape.mark35, ByShape.mark189, ByShape.template465, [
       (EN.Certificate.SharedKeys.v10174,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove34)]⟩,
     ⟨(blockIndex 35), (blockIndex 190), ByShape.mark35, ByShape.mark190, ByShape.template465, [
       (EN.Certificate.SharedKeys.v10108,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove34)]⟩,
     ⟨(blockIndex 35), (blockIndex 191), ByShape.mark35, ByShape.mark191, ByShape.template465, [
       (EN.Certificate.SharedKeys.v10160,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove33)]⟩,
     ⟨(blockIndex 35), (blockIndex 192), ByShape.mark35, ByShape.mark192, ByShape.template465, [
       (EN.Certificate.SharedKeys.v10188,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove33)]⟩,
     ⟨(blockIndex 35), (blockIndex 193), ByShape.mark35, ByShape.mark193, ByShape.template465, [
       (EN.Certificate.SharedKeys.v10200,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove34)]⟩,
     ⟨(blockIndex 35), (blockIndex 194), ByShape.mark35, ByShape.mark194, ByShape.template465, [
       (EN.Certificate.SharedKeys.v10207,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove33)]⟩,
     ⟨(blockIndex 35), (blockIndex 195), ByShape.mark35, ByShape.mark195, ByShape.template465, [
       (EN.Certificate.SharedKeys.v10213,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove33)]⟩,
     ⟨(blockIndex 35), (blockIndex 196), ByShape.mark35, ByShape.mark196, ByShape.template466, [
       (EN.Certificate.SharedKeys.v12668,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove35)]⟩,
     ⟨(blockIndex 35), (blockIndex 197), ByShape.mark35, ByShape.mark197, ByShape.template466, [
       (EN.Certificate.SharedKeys.v12625,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove35)]⟩,
     ⟨(blockIndex 35), (blockIndex 198), ByShape.mark35, ByShape.mark198, ByShape.template466, [
       (EN.Certificate.SharedKeys.v12721,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove35)]⟩,
     ⟨(blockIndex 35), (blockIndex 199), ByShape.mark35, ByShape.mark199, ByShape.template466, [
       (EN.Certificate.SharedKeys.v12693,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove35)]⟩,
     ⟨(blockIndex 35), (blockIndex 200), ByShape.mark35, ByShape.mark200, ByShape.template466, [
       (EN.Certificate.SharedKeys.v12709,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 35), (blockIndex 201), ByShape.mark35, ByShape.mark201, ByShape.template466, [
       (EN.Certificate.SharedKeys.v12645,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 35), (blockIndex 202), ByShape.mark35, ByShape.mark202, ByShape.template466, [
       (EN.Certificate.SharedKeys.v12734,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove36)]⟩,
     ⟨(blockIndex 35), (blockIndex 203), ByShape.mark35, ByShape.mark203, ByShape.template466, [
       (EN.Certificate.SharedKeys.v12739,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove35)]⟩,
     ⟨(blockIndex 35), (blockIndex 204), ByShape.mark35, ByShape.mark204, ByShape.template466, [
       (EN.Certificate.SharedKeys.v12745,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove35)]⟩,
     ⟨(blockIndex 35), (blockIndex 205), ByShape.mark35, ByShape.mark205, ByShape.template467, [
       (EN.Certificate.SharedKeys.v13217,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 35), (blockIndex 206), ByShape.mark35, ByShape.mark206, ByShape.template467, [
       (EN.Certificate.SharedKeys.v13173,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 35), (blockIndex 207), ByShape.mark35, ByShape.mark207, ByShape.template467, [
       (EN.Certificate.SharedKeys.v13303,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 35), (blockIndex 208), ByShape.mark35, ByShape.mark208, ByShape.template467, [
       (EN.Certificate.SharedKeys.v13264,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 35), (blockIndex 209), ByShape.mark35, ByShape.mark209, ByShape.template467, [
       (EN.Certificate.SharedKeys.v13264,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove38)]⟩,
     ⟨(blockIndex 35), (blockIndex 210), ByShape.mark35, ByShape.mark210, ByShape.template467, [
       (EN.Certificate.SharedKeys.v13328,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 35), (blockIndex 211), ByShape.mark35, ByShape.mark211, ByShape.template467, [
       (EN.Certificate.SharedKeys.v13354,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 35), (blockIndex 212), ByShape.mark35, ByShape.mark212, ByShape.template467, [
       (EN.Certificate.SharedKeys.v13354,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove38)]⟩,
     ⟨(blockIndex 35), (blockIndex 213), ByShape.mark35, ByShape.mark213, ByShape.template467, [
       (EN.Certificate.SharedKeys.v13347,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 35), (blockIndex 214), ByShape.mark35, ByShape.mark214, ByShape.template467, [
       (EN.Certificate.SharedKeys.v13360,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove37)]⟩,
     ⟨(blockIndex 35), (blockIndex 215), ByShape.mark35, ByShape.mark215, ByShape.template468, [
       (EN.Certificate.SharedKeys.v10596,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 35), (blockIndex 216), ByShape.mark35, ByShape.mark216, ByShape.template468, [
       (EN.Certificate.SharedKeys.v10435,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 35), (blockIndex 217), ByShape.mark35, ByShape.mark217, ByShape.template468, [
       (EN.Certificate.SharedKeys.v10603,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 35), (blockIndex 218), ByShape.mark35, ByShape.mark218, ByShape.template468, [
       (EN.Certificate.SharedKeys.v10589,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 35), (blockIndex 219), ByShape.mark35, ByShape.mark219, ByShape.template468, [
       (EN.Certificate.SharedKeys.v10491,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove39)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives7840
end

section
namespace EN.Certificate.ReplayFlagActions.Block345.Representatives7872


open EN.Certificate.ReplayGluingRows.Block345

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 35), (blockIndex 220), ByShape.mark35, ByShape.mark220, ByShape.template468, [
      (EN.Certificate.SharedKeys.v10610,
      EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 35), (blockIndex 221), ByShape.mark35, ByShape.mark221, ByShape.template468, [
       (EN.Certificate.SharedKeys.v10582,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 35), (blockIndex 222), ByShape.mark35, ByShape.mark222, ByShape.template468, [
       (EN.Certificate.SharedKeys.v10540,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 35), (blockIndex 223), ByShape.mark35, ByShape.mark223, ByShape.template468, [
       (EN.Certificate.SharedKeys.v10617,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove39)]⟩,
     ⟨(blockIndex 35), (blockIndex 224), ByShape.mark35, ByShape.mark224, ByShape.template469, [
       (EN.Certificate.SharedKeys.v11377,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 35), (blockIndex 225), ByShape.mark35, ByShape.mark225, ByShape.template469, [
       (EN.Certificate.SharedKeys.v11290,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove41)]⟩,
     ⟨(blockIndex 35), (blockIndex 226), ByShape.mark35, ByShape.mark226, ByShape.template469, [
       (EN.Certificate.SharedKeys.v11410,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove41)]⟩,
     ⟨(blockIndex 35), (blockIndex 227), ByShape.mark35, ByShape.mark227, ByShape.template469, [
       (EN.Certificate.SharedKeys.v11329,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove41)]⟩,
     ⟨(blockIndex 35), (blockIndex 228), ByShape.mark35, ByShape.mark228, ByShape.template469, [
       (EN.Certificate.SharedKeys.v11376,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove41)]⟩,
     ⟨(blockIndex 35), (blockIndex 229), ByShape.mark35, ByShape.mark229, ByShape.template469, [
       (EN.Certificate.SharedKeys.v11437,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 35), (blockIndex 230), ByShape.mark35, ByShape.mark230, ByShape.template469, [
       (EN.Certificate.SharedKeys.v11464,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove40)]⟩,
     ⟨(blockIndex 35), (blockIndex 231), ByShape.mark35, ByShape.mark231, ByShape.template469, [
       (EN.Certificate.SharedKeys.v11457,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove41)]⟩,
     ⟨(blockIndex 35), (blockIndex 232), ByShape.mark35, ByShape.mark232, ByShape.template469, [
       (EN.Certificate.SharedKeys.v11436,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove41)]⟩,
     ⟨(blockIndex 35), (blockIndex 233), ByShape.mark35, ByShape.mark233, ByShape.template469, [
       (EN.Certificate.SharedKeys.v11463,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove41)]⟩,
     ⟨(blockIndex 35), (blockIndex 234), ByShape.mark35, ByShape.mark234, ByShape.template470, [
       (EN.Certificate.SharedKeys.v13698,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 35), (blockIndex 235), ByShape.mark35, ByShape.mark235, ByShape.template470, [
       (EN.Certificate.SharedKeys.v13646,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove43)]⟩,
     ⟨(blockIndex 35), (blockIndex 236), ByShape.mark35, ByShape.mark236, ByShape.template470, [
       (EN.Certificate.SharedKeys.v13779,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 35), (blockIndex 237), ByShape.mark35, ByShape.mark237, ByShape.template470, [
       (EN.Certificate.SharedKeys.v13745,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove42)]⟩,
     ⟨(blockIndex 35), (blockIndex 238), ByShape.mark35, ByShape.mark238, ByShape.template470, [
       (EN.Certificate.SharedKeys.v13679,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove43)]⟩,
     ⟨(blockIndex 35), (blockIndex 239), ByShape.mark35, ByShape.mark239, ByShape.template470, [
       (EN.Certificate.SharedKeys.v13785,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove43)]⟩,
     ⟨(blockIndex 35), (blockIndex 240), ByShape.mark35, ByShape.mark240, ByShape.template470, [
       (EN.Certificate.SharedKeys.v13792,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove43)]⟩,
     ⟨(blockIndex 35), (blockIndex 241), ByShape.mark35, ByShape.mark241, ByShape.template470, [
       (EN.Certificate.SharedKeys.v13773,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove43)]⟩,
     ⟨(blockIndex 35), (blockIndex 242), ByShape.mark35, ByShape.mark242, ByShape.template470, [
       (EN.Certificate.SharedKeys.v13733,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove43)]⟩,
     ⟨(blockIndex 35), (blockIndex 243), ByShape.mark35, ByShape.mark243, ByShape.template470, [
       (EN.Certificate.SharedKeys.v13799,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove43)]⟩,
     ⟨(blockIndex 35), (blockIndex 244), ByShape.mark35, ByShape.mark244, ByShape.template471, [
       (EN.Certificate.SharedKeys.v14147,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 35), (blockIndex 245), ByShape.mark35, ByShape.mark245, ByShape.template471, [
       (EN.Certificate.SharedKeys.v14086,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove45)]⟩,
     ⟨(blockIndex 35), (blockIndex 246), ByShape.mark35, ByShape.mark246, ByShape.template471, [
       (EN.Certificate.SharedKeys.v14225,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove45)]⟩,
     ⟨(blockIndex 35), (blockIndex 247), ByShape.mark35, ByShape.mark247, ByShape.template471, [
       (EN.Certificate.SharedKeys.v14193,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove45)]⟩,
     ⟨(blockIndex 35), (blockIndex 248), ByShape.mark35, ByShape.mark248, ByShape.template471, [
       (EN.Certificate.SharedKeys.v14146,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove45)]⟩,
     ⟨(blockIndex 35), (blockIndex 249), ByShape.mark35, ByShape.mark249, ByShape.template471, [
       (EN.Certificate.SharedKeys.v14258,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 35), (blockIndex 250), ByShape.mark35, ByShape.mark250, ByShape.template471, [
       (EN.Certificate.SharedKeys.v14298,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove44)]⟩,
     ⟨(blockIndex 35), (blockIndex 251), ByShape.mark35, ByShape.mark251, ByShape.template471, [
       (EN.Certificate.SharedKeys.v14291,
       EN.Certificate.ReplayFlagActions.Block345.MaskMoves.Part0000.maskMove45)]⟩] (by
       checked_rfl)

end EN.Certificate.ReplayFlagActions.Block345.Representatives7872
end
end
end
