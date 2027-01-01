/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Replay.FlagShapes.ShapePage338345
meta import LeanPool.ErdosNesetril.Replay.KernelRfl
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block339.Flags
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions
public import LeanPool.ErdosNesetril.Certificate.ReplayObjectiveWitness
public import LeanPool.ErdosNesetril.Certificate.ReplayDirectWitness
public import LeanPool.ErdosNesetril.Certificate.ReplayCompactTargets
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum7
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part046
public import LeanPool.ErdosNesetril.Certificate.ReplayPreparedTargets
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part053
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part060
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0040698
public import LeanPool.ErdosNesetril.Certificate.ReplayRepresentativeBuilders
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock339FlagMarksPart.B0000
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock339MaskMovesPart.B0000
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock339MaskMovesPart.B0001
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock339TemplatesPart.B0000
public import LeanPool.ErdosNesetril.Replay.Keys.P038
public import LeanPool.ErdosNesetril.Replay.Keys.P039
public import LeanPool.ErdosNesetril.Replay.Keys.P040
public import LeanPool.ErdosNesetril.Replay.Keys.P041
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0048828
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0058935
public import LeanPool.ErdosNesetril.Certificate.ReplayFastTargetImages
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0059132
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0061176
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0113657
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0114034
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0114040
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0114169
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0120383
public import LeanPool.ErdosNesetril.Replay.Keys.P057
public import LeanPool.ErdosNesetril.Replay.Keys.P058
public import LeanPool.ErdosNesetril.Replay.Keys.P063
public import LeanPool.ErdosNesetril.Replay.Keys.P064
public import LeanPool.ErdosNesetril.Replay.Keys.P066
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0065468
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part039
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0048115
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0048565
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions.Block339.FlagMarks.Part012
public import LeanPool.ErdosNesetril.Replay.Keys.P036
public import LeanPool.ErdosNesetril.Replay.Keys.P052
public import LeanPool.ErdosNesetril.Replay.Keys.P059
public import LeanPool.ErdosNesetril.Replay.Keys.P065
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum6
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part011
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part012
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part013
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part008
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part067
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0044287
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0045055
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0111991
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0111981
public import LeanPool.ErdosNesetril.Replay.Keys.P018
public import LeanPool.ErdosNesetril.Replay.Keys.P046
public import LeanPool.ErdosNesetril.Replay.Keys.P051
public import LeanPool.ErdosNesetril.Replay.Keys.P060
public import LeanPool.ErdosNesetril.Replay.Keys.P062
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum5
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part002
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part005
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part007
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part008
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part010
public import LeanPool.ErdosNesetril.Replay.Keys.P005
public import LeanPool.ErdosNesetril.Replay.Keys.P010
public import LeanPool.ErdosNesetril.Replay.Keys.P011
public import LeanPool.ErdosNesetril.Replay.Keys.P012
public import LeanPool.ErdosNesetril.Replay.Keys.P013
public import LeanPool.ErdosNesetril.Replay.Keys.P015
public import LeanPool.ErdosNesetril.Replay.Keys.P017
public import LeanPool.ErdosNesetril.Replay.Keys.P016
public import LeanPool.ErdosNesetril.Replay.Keys.P019
public import LeanPool.ErdosNesetril.Replay.Keys.P022
public import LeanPool.ErdosNesetril.Replay.Keys.P023
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0128831
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0259965
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0048627
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0048754
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0048694
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0375919
public import LeanPool.ErdosNesetril.Replay.Keys.P053
public import LeanPool.ErdosNesetril.Replay.Keys.P071
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0120570
public import LeanPool.ErdosNesetril.Replay.Keys.P067
public import LeanPool.ErdosNesetril.Replay.Keys.P072
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part019
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part010
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part018
public import LeanPool.ErdosNesetril.Replay.Keys.P020
public import LeanPool.ErdosNesetril.Replay.Keys.P024
public import LeanPool.ErdosNesetril.Replay.Keys.P025
public import LeanPool.ErdosNesetril.Replay.Keys.P026
public import LeanPool.ErdosNesetril.Replay.Keys.P029
public import LeanPool.ErdosNesetril.Replay.Keys.P037
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0120831
public import LeanPool.ErdosNesetril.Replay.Keys.P069
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0376319
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part025
public import LeanPool.ErdosNesetril.Replay.Keys.P030
public import LeanPool.ErdosNesetril.Replay.Keys.P031

/-! Check a batch of rooted flag data and its contribution to the gluing sum. -/

@[expose] public section

/- ENReplay.Batches.GroupedProofsBlock339.B0012 -/
section
section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives1472


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0003

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 7), (blockIndex 223), mark7, mark223, template100, [
      (EN.Certificate.SharedKeys.v22860, maskMove324), (EN.Certificate.SharedKeys.v23945,
      maskMove1080)]⟩,
     ⟨(blockIndex 7), (blockIndex 224), mark7, mark224, template100, [
       (EN.Certificate.SharedKeys.v22856, maskMove324), (EN.Certificate.SharedKeys.v23941,
       maskMove1080)]⟩,
     ⟨(blockIndex 7), (blockIndex 225), mark7, mark225, template100, [
       (EN.Certificate.SharedKeys.v22857, maskMove324), (EN.Certificate.SharedKeys.v23942,
       maskMove1080)]⟩,
     ⟨(blockIndex 7), (blockIndex 226), mark7, mark226, template101, [
       (EN.Certificate.SharedKeys.v22326, maskMove466), (EN.Certificate.SharedKeys.v23776,
       maskMove1217)]⟩,
     ⟨(blockIndex 7), (blockIndex 227), mark7, mark227, template101, [
       (EN.Certificate.SharedKeys.v22327, maskMove466), (EN.Certificate.SharedKeys.v23777,
       maskMove1217)]⟩,
     ⟨(blockIndex 7), (blockIndex 228), mark7, mark228, template101, [
       (EN.Certificate.SharedKeys.v22328, maskMove466), (EN.Certificate.SharedKeys.v23778,
       maskMove1217)]⟩,
     ⟨(blockIndex 7), (blockIndex 229), mark7, mark229, template101, [
       (EN.Certificate.SharedKeys.v22334, maskMove466), (EN.Certificate.SharedKeys.v23783,
       maskMove1217)]⟩,
     ⟨(blockIndex 7), (blockIndex 230), mark7, mark230, template101, [
       (EN.Certificate.SharedKeys.v22332, maskMove466), (EN.Certificate.SharedKeys.v23781,
       maskMove1217)]⟩,
     ⟨(blockIndex 7), (blockIndex 231), mark7, mark231, template101, [
       (EN.Certificate.SharedKeys.v22333, maskMove466), (EN.Certificate.SharedKeys.v23782,
       maskMove1217)]⟩,
     ⟨(blockIndex 7), (blockIndex 232), mark7, mark232, template101, [
       (EN.Certificate.SharedKeys.v22330, maskMove466), (EN.Certificate.SharedKeys.v23779,
       maskMove1217)]⟩,
     ⟨(blockIndex 7), (blockIndex 233), mark7, mark233, template101, [
       (EN.Certificate.SharedKeys.v22331, maskMove466), (EN.Certificate.SharedKeys.v23780,
       maskMove1217)]⟩,
     ⟨(blockIndex 7), (blockIndex 234), mark7, mark234, template102, [
       (EN.Certificate.SharedKeys.v22365, maskMove468), (EN.Certificate.SharedKeys.v23810,
       maskMove1220)]⟩,
     ⟨(blockIndex 7), (blockIndex 235), mark7, mark235, template102, [
       (EN.Certificate.SharedKeys.v22366, maskMove468), (EN.Certificate.SharedKeys.v23811,
       maskMove1220)]⟩,
     ⟨(blockIndex 7), (blockIndex 236), mark7, mark236, template102, [
       (EN.Certificate.SharedKeys.v22367, maskMove468), (EN.Certificate.SharedKeys.v23812,
       maskMove1220)]⟩,
     ⟨(blockIndex 7), (blockIndex 237), mark7, mark237, template102, [
       (EN.Certificate.SharedKeys.v22358, maskMove468), (EN.Certificate.SharedKeys.v23804,
       maskMove1220)]⟩,
     ⟨(blockIndex 7), (blockIndex 238), mark7, mark238, template102, [
       (EN.Certificate.SharedKeys.v22373, maskMove468), (EN.Certificate.SharedKeys.v23817,
       maskMove1220)]⟩,
     ⟨(blockIndex 7), (blockIndex 239), mark7, mark239, template102, [
       (EN.Certificate.SharedKeys.v22371, maskMove468), (EN.Certificate.SharedKeys.v23815,
       maskMove1220)]⟩,
     ⟨(blockIndex 7), (blockIndex 240), mark7, mark240, template102, [
       (EN.Certificate.SharedKeys.v22372, maskMove468), (EN.Certificate.SharedKeys.v23816,
       maskMove1220)]⟩,
     ⟨(blockIndex 7), (blockIndex 241), mark7, mark241, template102, [
       (EN.Certificate.SharedKeys.v22369, maskMove468), (EN.Certificate.SharedKeys.v23813,
       maskMove1220)]⟩,
     ⟨(blockIndex 7), (blockIndex 242), mark7, mark242, template102, [
       (EN.Certificate.SharedKeys.v22370, maskMove468), (EN.Certificate.SharedKeys.v23814,
       maskMove1220)]⟩,
     ⟨(blockIndex 7), (blockIndex 243), mark7, mark243, template103, [
       (EN.Certificate.SharedKeys.v22955, maskMove475), (EN.Certificate.SharedKeys.v23956,
       maskMove1227)]⟩,
     ⟨(blockIndex 7), (blockIndex 244), mark7, mark244, template103, [
       (EN.Certificate.SharedKeys.v22956, maskMove475), (EN.Certificate.SharedKeys.v23957,
       maskMove1227)]⟩,
     ⟨(blockIndex 7), (blockIndex 245), mark7, mark245, template103, [
       (EN.Certificate.SharedKeys.v22957, maskMove475), (EN.Certificate.SharedKeys.v23958,
       maskMove1227)]⟩,
     ⟨(blockIndex 7), (blockIndex 246), mark7, mark246, template103, [
       (EN.Certificate.SharedKeys.v22963, maskMove475), (EN.Certificate.SharedKeys.v23963,
       maskMove1227)]⟩,
     ⟨(blockIndex 7), (blockIndex 247), mark7, mark247, template103, [
       (EN.Certificate.SharedKeys.v22962, maskMove475), (EN.Certificate.SharedKeys.v23962,
       maskMove1227)]⟩,
     ⟨(blockIndex 7), (blockIndex 248), mark7, mark248, template103, [
       (EN.Certificate.SharedKeys.v22959, maskMove475), (EN.Certificate.SharedKeys.v23959,
       maskMove1227)]⟩,
     ⟨(blockIndex 7), (blockIndex 249), mark7, mark249, template103, [
       (EN.Certificate.SharedKeys.v22964, maskMove475), (EN.Certificate.SharedKeys.v23964,
       maskMove1227)]⟩,
     ⟨(blockIndex 7), (blockIndex 250), mark7, mark250, template103, [
       (EN.Certificate.SharedKeys.v22960, maskMove475), (EN.Certificate.SharedKeys.v23960,
       maskMove1227)]⟩,
     ⟨(blockIndex 7), (blockIndex 251), mark7, mark251, template103, [
       (EN.Certificate.SharedKeys.v22961, maskMove475), (EN.Certificate.SharedKeys.v23961,
       maskMove1227)]⟩,
     ⟨(blockIndex 7), (blockIndex 252), mark7, mark252, template104, [
       (EN.Certificate.SharedKeys.v23021, maskMove476), (EN.Certificate.SharedKeys.v23989,
       maskMove1231)]⟩,
     ⟨(blockIndex 7), (blockIndex 253), mark7, mark253, template104, [
       (EN.Certificate.SharedKeys.v23022, maskMove476), (EN.Certificate.SharedKeys.v23990,
       maskMove1231)]⟩,
     ⟨(blockIndex 7), (blockIndex 254), mark7, mark254, template104, [
       (EN.Certificate.SharedKeys.v23023, maskMove476), (EN.Certificate.SharedKeys.v23991,
       maskMove1231)]⟩] (by checked_rfl)

end Representatives1472

namespace Representatives1504


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0003

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 7), (blockIndex 255), mark7, mark255, template104, [
      (EN.Certificate.SharedKeys.v23011, maskMove476), (EN.Certificate.SharedKeys.v23984,
      maskMove1231)]⟩,
     ⟨(blockIndex 7), (blockIndex 256), mark7, mark256, template104, [
       (EN.Certificate.SharedKeys.v23029, maskMove476), (EN.Certificate.SharedKeys.v23996,
       maskMove1231)]⟩,
     ⟨(blockIndex 7), (blockIndex 257), mark7, mark257, template104, [
       (EN.Certificate.SharedKeys.v23028, maskMove476), (EN.Certificate.SharedKeys.v23995,
       maskMove1231)]⟩,
     ⟨(blockIndex 7), (blockIndex 258), mark7, mark258, template104, [
       (EN.Certificate.SharedKeys.v23025, maskMove476), (EN.Certificate.SharedKeys.v23992,
       maskMove1231)]⟩,
     ⟨(blockIndex 7), (blockIndex 259), mark7, mark259, template104, [
       (EN.Certificate.SharedKeys.v23030, maskMove476), (EN.Certificate.SharedKeys.v23997,
       maskMove1231)]⟩,
     ⟨(blockIndex 7), (blockIndex 260), mark7, mark260, template104, [
       (EN.Certificate.SharedKeys.v23026, maskMove476), (EN.Certificate.SharedKeys.v23993,
       maskMove1231)]⟩,
     ⟨(blockIndex 7), (blockIndex 261), mark7, mark261, template104, [
       (EN.Certificate.SharedKeys.v23027, maskMove476), (EN.Certificate.SharedKeys.v23994,
       maskMove1231)]⟩,
     ⟨(blockIndex 7), (blockIndex 262), mark7, mark262, template105, [
       (EN.Certificate.SharedKeys.v22965, maskMove497), (EN.Certificate.SharedKeys.v23965,
       maskMove1259)]⟩,
     ⟨(blockIndex 7), (blockIndex 263), mark7, mark263, template105, [
       (EN.Certificate.SharedKeys.v22956, maskMove497), (EN.Certificate.SharedKeys.v23957,
       maskMove1259)]⟩,
     ⟨(blockIndex 7), (blockIndex 264), mark7, mark264, template105, [
       (EN.Certificate.SharedKeys.v22966, maskMove497), (EN.Certificate.SharedKeys.v23966,
       maskMove1259)]⟩,
     ⟨(blockIndex 7), (blockIndex 265), mark7, mark265, template105, [
       (EN.Certificate.SharedKeys.v22972, maskMove497), (EN.Certificate.SharedKeys.v23970,
       maskMove1259)]⟩,
     ⟨(blockIndex 7), (blockIndex 266), mark7, mark266, template105, [
       (EN.Certificate.SharedKeys.v22973, maskMove497), (EN.Certificate.SharedKeys.v23971,
       maskMove1259)]⟩,
     ⟨(blockIndex 7), (blockIndex 267), mark7, mark267, template105, [
       (EN.Certificate.SharedKeys.v22971, maskMove497), (EN.Certificate.SharedKeys.v23969,
       maskMove1259)]⟩,
     ⟨(blockIndex 7), (blockIndex 268), mark7, mark268, template105, [
       (EN.Certificate.SharedKeys.v22968, maskMove497), (EN.Certificate.SharedKeys.v23960,
       maskMove1260)]⟩,
     ⟨(blockIndex 7), (blockIndex 269), mark7, mark269, template105, [
       (EN.Certificate.SharedKeys.v22969, maskMove497), (EN.Certificate.SharedKeys.v23967,
       maskMove1259)]⟩,
     ⟨(blockIndex 7), (blockIndex 270), mark7, mark270, template105, [
       (EN.Certificate.SharedKeys.v22970, maskMove497), (EN.Certificate.SharedKeys.v23968,
       maskMove1259)]⟩,
     ⟨(blockIndex 7), (blockIndex 271), mark7, mark271, template106, [
       (EN.Certificate.SharedKeys.v23031, maskMove498), (EN.Certificate.SharedKeys.v23998,
       maskMove1261)]⟩,
     ⟨(blockIndex 7), (blockIndex 272), mark7, mark272, template106, [
       (EN.Certificate.SharedKeys.v23022, maskMove498), (EN.Certificate.SharedKeys.v23990,
       maskMove1261)]⟩,
     ⟨(blockIndex 7), (blockIndex 273), mark7, mark273, template106, [
       (EN.Certificate.SharedKeys.v23032, maskMove498), (EN.Certificate.SharedKeys.v23999,
       maskMove1261)]⟩,
     ⟨(blockIndex 7), (blockIndex 274), mark7, mark274, template106, [
       (EN.Certificate.SharedKeys.v23012, maskMove498), (EN.Certificate.SharedKeys.v23985,
       maskMove1261)]⟩,
     ⟨(blockIndex 7), (blockIndex 275), mark7, mark275, template106, [
       (EN.Certificate.SharedKeys.v23038, maskMove498), (EN.Certificate.SharedKeys.v24003,
       maskMove1261)]⟩,
     ⟨(blockIndex 7), (blockIndex 276), mark7, mark276, template106, [
       (EN.Certificate.SharedKeys.v23039, maskMove498), (EN.Certificate.SharedKeys.v24004,
       maskMove1261)]⟩,
     ⟨(blockIndex 7), (blockIndex 277), mark7, mark277, template106, [
       (EN.Certificate.SharedKeys.v23037, maskMove498), (EN.Certificate.SharedKeys.v24002,
       maskMove1261)]⟩,
     ⟨(blockIndex 7), (blockIndex 278), mark7, mark278, template106, [
       (EN.Certificate.SharedKeys.v23034, maskMove498), (EN.Certificate.SharedKeys.v23993,
       maskMove1262)]⟩,
     ⟨(blockIndex 7), (blockIndex 279), mark7, mark279, template106, [
       (EN.Certificate.SharedKeys.v23035, maskMove498), (EN.Certificate.SharedKeys.v24000,
       maskMove1261)]⟩,
     ⟨(blockIndex 7), (blockIndex 280), mark7, mark280, template106, [
       (EN.Certificate.SharedKeys.v23036, maskMove498), (EN.Certificate.SharedKeys.v24001,
       maskMove1261)]⟩,
     ⟨(blockIndex 7), (blockIndex 281), mark7, mark281, template107, [
       (EN.Certificate.SharedKeys.v23328, maskMove504), (EN.Certificate.SharedKeys.v24039,
       maskMove1267)]⟩,
     ⟨(blockIndex 7), (blockIndex 282), mark7, mark282, template107, [
       (EN.Certificate.SharedKeys.v23329, maskMove504), (EN.Certificate.SharedKeys.v24040,
       maskMove1267)]⟩,
     ⟨(blockIndex 7), (blockIndex 283), mark7, mark283, template107, [
       (EN.Certificate.SharedKeys.v23330, maskMove504), (EN.Certificate.SharedKeys.v24041,
       maskMove1267)]⟩,
     ⟨(blockIndex 7), (blockIndex 284), mark7, mark284, template107, [
       (EN.Certificate.SharedKeys.v23336, maskMove504), (EN.Certificate.SharedKeys.v24042,
       maskMove1267)]⟩,
     ⟨(blockIndex 7), (blockIndex 285), mark7, mark285, template107, [
       (EN.Certificate.SharedKeys.v23337, maskMove504), (EN.Certificate.SharedKeys.v24043,
       maskMove1267)]⟩,
     ⟨(blockIndex 7), (blockIndex 286), mark7, mark286, template107, [
       (EN.Certificate.SharedKeys.v23332, maskMove504), (EN.Certificate.SharedKeys.v24020,
       maskMove1267)]⟩] (by checked_rfl)

end Representatives1504

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives14720


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 107), (blockIndex 178), mark107, mark178, template368, [
      (EN.Certificate.SharedKeys.v34963, maskMove383), (EN.Certificate.SharedKeys.v39271,
      maskMove1134)]⟩,
     ⟨(blockIndex 107), (blockIndex 179), mark107, mark179, template368, [
       (EN.Certificate.SharedKeys.v34967, maskMove383), (EN.Certificate.SharedKeys.v39278,
       maskMove1134)]⟩,
     ⟨(blockIndex 107), (blockIndex 180), mark107, mark180, template368, [
       (EN.Certificate.SharedKeys.v34968, maskMove383), (EN.Certificate.SharedKeys.v39273,
       maskMove1134)]⟩,
     ⟨(blockIndex 107), (blockIndex 181), mark107, mark181, template369, [
       (EN.Certificate.SharedKeys.v35292, maskMove386), (EN.Certificate.SharedKeys.v39358,
       maskMove1137)]⟩,
     ⟨(blockIndex 107), (blockIndex 182), mark107, mark182, template369, [
       (EN.Certificate.SharedKeys.v35295, maskMove386), (EN.Certificate.SharedKeys.v39360,
       maskMove1137)]⟩,
     ⟨(blockIndex 107), (blockIndex 183), mark107, mark183, template369, [
       (EN.Certificate.SharedKeys.v35294, maskMove386), (EN.Certificate.SharedKeys.v39361,
       maskMove1137)]⟩,
     ⟨(blockIndex 107), (blockIndex 184), mark107, mark184, template369, [
       (EN.Certificate.SharedKeys.v35293, maskMove386), (EN.Certificate.SharedKeys.v39346,
       maskMove1137)]⟩,
     ⟨(blockIndex 107), (blockIndex 185), mark107, mark185, template369, [
       (EN.Certificate.SharedKeys.v35298, maskMove386), (EN.Certificate.SharedKeys.v39367,
       maskMove1137)]⟩,
     ⟨(blockIndex 107), (blockIndex 186), mark107, mark186, template369, [
       (EN.Certificate.SharedKeys.v35296, maskMove386), (EN.Certificate.SharedKeys.v39365,
       maskMove1137)]⟩,
     ⟨(blockIndex 107), (blockIndex 187), mark107, mark187, template369, [
       (EN.Certificate.SharedKeys.v35297, maskMove386), (EN.Certificate.SharedKeys.v39362,
       maskMove1137)]⟩,
     ⟨(blockIndex 107), (blockIndex 188), mark107, mark188, template369, [
       (EN.Certificate.SharedKeys.v35299, maskMove386), (EN.Certificate.SharedKeys.v39369,
       maskMove1137)]⟩,
     ⟨(blockIndex 107), (blockIndex 189), mark107, mark189, template369, [
       (EN.Certificate.SharedKeys.v35300, maskMove386), (EN.Certificate.SharedKeys.v39364,
       maskMove1137)]⟩,
     ⟨(blockIndex 107), (blockIndex 190), mark107, mark190, template370, [
       (EN.Certificate.SharedKeys.v38494, maskMove421), (EN.Certificate.SharedKeys.v40365,
       maskMove1160)]⟩,
     ⟨(blockIndex 107), (blockIndex 191), mark107, mark191, template370, [
       (EN.Certificate.SharedKeys.v38495, maskMove421), (EN.Certificate.SharedKeys.v40366,
       maskMove1160)]⟩,
     ⟨(blockIndex 107), (blockIndex 192), mark107, mark192, template370, [
       (EN.Certificate.SharedKeys.v38497, maskMove421), (EN.Certificate.SharedKeys.v40367,
       maskMove1160)]⟩,
     ⟨(blockIndex 107), (blockIndex 193), mark107, mark193, template370, [
       (EN.Certificate.SharedKeys.v38501, maskMove422), (EN.Certificate.SharedKeys.v40371,
       maskMove1160)]⟩,
     ⟨(blockIndex 107), (blockIndex 194), mark107, mark194, template370, [
       (EN.Certificate.SharedKeys.v38500, maskMove421), (EN.Certificate.SharedKeys.v40370,
       maskMove1160)]⟩,
     ⟨(blockIndex 107), (blockIndex 195), mark107, mark195, template370, [
       (EN.Certificate.SharedKeys.v38503, maskMove421), (EN.Certificate.SharedKeys.v40372,
       maskMove1160)]⟩,
     ⟨(blockIndex 107), (blockIndex 196), mark107, mark196, template370, [
       (EN.Certificate.SharedKeys.v38498, maskMove421), (EN.Certificate.SharedKeys.v40368,
       maskMove1160)]⟩,
     ⟨(blockIndex 107), (blockIndex 197), mark107, mark197, template370, [
       (EN.Certificate.SharedKeys.v38499, maskMove421), (EN.Certificate.SharedKeys.v40369,
       maskMove1160)]⟩,
     ⟨(blockIndex 107), (blockIndex 198), mark107, mark198, template371, [
       (EN.Certificate.SharedKeys.v38544, maskMove425), (EN.Certificate.SharedKeys.v40420,
       maskMove1163)]⟩,
     ⟨(blockIndex 107), (blockIndex 199), mark107, mark199, template371, [
       (EN.Certificate.SharedKeys.v38545, maskMove425), (EN.Certificate.SharedKeys.v40421,
       maskMove1163)]⟩,
     ⟨(blockIndex 107), (blockIndex 200), mark107, mark200, template371, [
       (EN.Certificate.SharedKeys.v38547, maskMove425), (EN.Certificate.SharedKeys.v40422,
       maskMove1163)]⟩,
     ⟨(blockIndex 107), (blockIndex 201), mark107, mark201, template371, [
       (EN.Certificate.SharedKeys.v38533, maskMove425), (EN.Certificate.SharedKeys.v40412,
       maskMove1163)]⟩,
     ⟨(blockIndex 107), (blockIndex 202), mark107, mark202, template371, [
       (EN.Certificate.SharedKeys.v38551, maskMove425), (EN.Certificate.SharedKeys.v40426,
       maskMove1163)]⟩,
     ⟨(blockIndex 107), (blockIndex 203), mark107, mark203, template371, [
       (EN.Certificate.SharedKeys.v38550, maskMove425), (EN.Certificate.SharedKeys.v40425,
       maskMove1163)]⟩,
     ⟨(blockIndex 107), (blockIndex 204), mark107, mark204, template371, [
       (EN.Certificate.SharedKeys.v38553, maskMove425), (EN.Certificate.SharedKeys.v40427,
       maskMove1163)]⟩,
     ⟨(blockIndex 107), (blockIndex 205), mark107, mark205, template371, [
       (EN.Certificate.SharedKeys.v38548, maskMove425), (EN.Certificate.SharedKeys.v40423,
       maskMove1163)]⟩,
     ⟨(blockIndex 107), (blockIndex 206), mark107, mark206, template371, [
       (EN.Certificate.SharedKeys.v38549, maskMove425), (EN.Certificate.SharedKeys.v40424,
       maskMove1163)]⟩,
     ⟨(blockIndex 107), (blockIndex 207), mark107, mark207, template372, [
       (EN.Certificate.SharedKeys.v39267, maskMove439), (EN.Certificate.SharedKeys.v40550,
       maskMove1180)]⟩,
     ⟨(blockIndex 107), (blockIndex 208), mark107, mark208, template372, [
       (EN.Certificate.SharedKeys.v39268, maskMove439), (EN.Certificate.SharedKeys.v40551,
       maskMove1180)]⟩,
     ⟨(blockIndex 107), (blockIndex 209), mark107, mark209, template372, [
       (EN.Certificate.SharedKeys.v39270, maskMove439), (EN.Certificate.SharedKeys.v40552,
       maskMove1180)]⟩] (by checked_rfl)

end Representatives14720

namespace Representatives14752


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 107), (blockIndex 210), mark107, mark210, template372, [
      (EN.Certificate.SharedKeys.v39275, maskMove439), (EN.Certificate.SharedKeys.v40557,
      maskMove1180)]⟩,
     ⟨(blockIndex 107), (blockIndex 211), mark107, mark211, template372, [
       (EN.Certificate.SharedKeys.v39274, maskMove439), (EN.Certificate.SharedKeys.v40556,
       maskMove1180)]⟩,
     ⟨(blockIndex 107), (blockIndex 212), mark107, mark212, template372, [
       (EN.Certificate.SharedKeys.v39271, maskMove439), (EN.Certificate.SharedKeys.v40553,
       maskMove1180)]⟩,
     ⟨(blockIndex 107), (blockIndex 213), mark107, mark213, template372, [
       (EN.Certificate.SharedKeys.v39277, maskMove439), (EN.Certificate.SharedKeys.v40558,
       maskMove1180)]⟩,
     ⟨(blockIndex 107), (blockIndex 214), mark107, mark214, template372, [
       (EN.Certificate.SharedKeys.v39272, maskMove439), (EN.Certificate.SharedKeys.v40554,
       maskMove1180)]⟩,
     ⟨(blockIndex 107), (blockIndex 215), mark107, mark215, template372, [
       (EN.Certificate.SharedKeys.v39273, maskMove439), (EN.Certificate.SharedKeys.v40555,
       maskMove1180)]⟩,
     ⟨(blockIndex 107), (blockIndex 216), mark107, mark216, template373, [
       (EN.Certificate.SharedKeys.v39358, maskMove442), (EN.Certificate.SharedKeys.v40591,
       maskMove1185)]⟩,
     ⟨(blockIndex 107), (blockIndex 217), mark107, mark217, template373, [
       (EN.Certificate.SharedKeys.v39359, maskMove442), (EN.Certificate.SharedKeys.v40592,
       maskMove1185)]⟩,
     ⟨(blockIndex 107), (blockIndex 218), mark107, mark218, template373, [
       (EN.Certificate.SharedKeys.v39361, maskMove442), (EN.Certificate.SharedKeys.v40593,
       maskMove1185)]⟩,
     ⟨(blockIndex 107), (blockIndex 219), mark107, mark219, template373, [
       (EN.Certificate.SharedKeys.v39346, maskMove442), (EN.Certificate.SharedKeys.v40585,
       maskMove1185)]⟩,
     ⟨(blockIndex 107), (blockIndex 220), mark107, mark220, template373, [
       (EN.Certificate.SharedKeys.v39366, maskMove442), (EN.Certificate.SharedKeys.v40598,
       maskMove1185)]⟩,
     ⟨(blockIndex 107), (blockIndex 221), mark107, mark221, template373, [
       (EN.Certificate.SharedKeys.v39365, maskMove442), (EN.Certificate.SharedKeys.v40597,
       maskMove1185)]⟩,
     ⟨(blockIndex 107), (blockIndex 222), mark107, mark222, template373, [
       (EN.Certificate.SharedKeys.v39362, maskMove442), (EN.Certificate.SharedKeys.v40594,
       maskMove1185)]⟩,
     ⟨(blockIndex 107), (blockIndex 223), mark107, mark223, template373, [
       (EN.Certificate.SharedKeys.v39368, maskMove442), (EN.Certificate.SharedKeys.v40599,
       maskMove1185)]⟩,
     ⟨(blockIndex 107), (blockIndex 224), mark107, mark224, template373, [
       (EN.Certificate.SharedKeys.v39363, maskMove442), (EN.Certificate.SharedKeys.v40595,
       maskMove1185)]⟩,
     ⟨(blockIndex 107), (blockIndex 225), mark107, mark225, template373, [
       (EN.Certificate.SharedKeys.v39364, maskMove442), (EN.Certificate.SharedKeys.v40596,
       maskMove1185)]⟩,
     ⟨(blockIndex 107), (blockIndex 226), mark107, mark226, template374, [
       (EN.Certificate.SharedKeys.v35194, maskMove539), (EN.Certificate.SharedKeys.v39436,
       maskMove1306)]⟩,
     ⟨(blockIndex 107), (blockIndex 227), mark107, mark227, template374, [
       (EN.Certificate.SharedKeys.v35196, maskMove539), (EN.Certificate.SharedKeys.v39438,
       maskMove1306)]⟩,
     ⟨(blockIndex 107), (blockIndex 228), mark107, mark228, template374, [
       (EN.Certificate.SharedKeys.v35195, maskMove539), (EN.Certificate.SharedKeys.v39439,
       maskMove1306)]⟩,
     ⟨(blockIndex 107), (blockIndex 229), mark107, mark229, template374, [
       (EN.Certificate.SharedKeys.v35200, maskMove539), (EN.Certificate.SharedKeys.v39447,
       maskMove1306)]⟩,
     ⟨(blockIndex 107), (blockIndex 230), mark107, mark230, template374, [
       (EN.Certificate.SharedKeys.v35197, maskMove539), (EN.Certificate.SharedKeys.v39443,
       maskMove1306)]⟩,
     ⟨(blockIndex 107), (blockIndex 231), mark107, mark231, template374, [
       (EN.Certificate.SharedKeys.v35199, maskMove539), (EN.Certificate.SharedKeys.v39445,
       maskMove1306)]⟩,
     ⟨(blockIndex 107), (blockIndex 232), mark107, mark232, template374, [
       (EN.Certificate.SharedKeys.v35198, maskMove539), (EN.Certificate.SharedKeys.v39440,
       maskMove1306)]⟩,
     ⟨(blockIndex 107), (blockIndex 233), mark107, mark233, template374, [
       (EN.Certificate.SharedKeys.v35201, maskMove539), (EN.Certificate.SharedKeys.v39442,
       maskMove1306)]⟩,
     ⟨(blockIndex 107), (blockIndex 234), mark107, mark234, template375, [
       (EN.Certificate.SharedKeys.v35343, maskMove544), (EN.Certificate.SharedKeys.v39527,
       maskMove1309)]⟩,
     ⟨(blockIndex 107), (blockIndex 235), mark107, mark235, template375, [
       (EN.Certificate.SharedKeys.v35346, maskMove544), (EN.Certificate.SharedKeys.v39529,
       maskMove1309)]⟩,
     ⟨(blockIndex 107), (blockIndex 236), mark107, mark236, template375, [
       (EN.Certificate.SharedKeys.v35345, maskMove544), (EN.Certificate.SharedKeys.v39530,
       maskMove1309)]⟩,
     ⟨(blockIndex 107), (blockIndex 237), mark107, mark237, template375, [
       (EN.Certificate.SharedKeys.v35344, maskMove544), (EN.Certificate.SharedKeys.v39515,
       maskMove1309)]⟩,
     ⟨(blockIndex 107), (blockIndex 238), mark107, mark238, template375, [
       (EN.Certificate.SharedKeys.v35350, maskMove544), (EN.Certificate.SharedKeys.v39538,
       maskMove1309)]⟩,
     ⟨(blockIndex 107), (blockIndex 239), mark107, mark239, template375, [
       (EN.Certificate.SharedKeys.v35347, maskMove544), (EN.Certificate.SharedKeys.v39534,
       maskMove1309)]⟩,
     ⟨(blockIndex 107), (blockIndex 240), mark107, mark240, template375, [
       (EN.Certificate.SharedKeys.v35349, maskMove544), (EN.Certificate.SharedKeys.v39536,
       maskMove1309)]⟩,
     ⟨(blockIndex 107), (blockIndex 241), mark107, mark241, template375, [
       (EN.Certificate.SharedKeys.v35348, maskMove544), (EN.Certificate.SharedKeys.v39531,
       maskMove1309)]⟩] (by checked_rfl)

end Representatives14752

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives14784


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 107), (blockIndex 242), mark107, mark242, template375, [
      (EN.Certificate.SharedKeys.v35351, maskMove544), (EN.Certificate.SharedKeys.v39533,
      maskMove1309)]⟩,
     ⟨(blockIndex 107), (blockIndex 243), mark107, mark243, template376, [
       (EN.Certificate.SharedKeys.v35909, maskMove551), (EN.Certificate.SharedKeys.v40004,
       maskMove1316)]⟩,
     ⟨(blockIndex 107), (blockIndex 244), mark107, mark244, template376, [
       (EN.Certificate.SharedKeys.v35911, maskMove551), (EN.Certificate.SharedKeys.v40006,
       maskMove1316)]⟩,
     ⟨(blockIndex 107), (blockIndex 245), mark107, mark245, template376, [
       (EN.Certificate.SharedKeys.v35910, maskMove551), (EN.Certificate.SharedKeys.v40007,
       maskMove1316)]⟩,
     ⟨(blockIndex 107), (blockIndex 246), mark107, mark246, template376, [
       (EN.Certificate.SharedKeys.v35914, maskMove551), (EN.Certificate.SharedKeys.v40014,
       maskMove1316)]⟩,
     ⟨(blockIndex 107), (blockIndex 247), mark107, mark247, template376, [
       (EN.Certificate.SharedKeys.v35912, maskMove551), (EN.Certificate.SharedKeys.v40012,
       maskMove1316)]⟩,
     ⟨(blockIndex 107), (blockIndex 248), mark107, mark248, template376, [
       (EN.Certificate.SharedKeys.v35913, maskMove551), (EN.Certificate.SharedKeys.v40008,
       maskMove1316)]⟩,
     ⟨(blockIndex 107), (blockIndex 249), mark107, mark249, template376, [
       (EN.Certificate.SharedKeys.v35916, maskMove551), (EN.Certificate.SharedKeys.v40016,
       maskMove1316)]⟩,
     ⟨(blockIndex 107), (blockIndex 250), mark107, mark250, template376, [
       (EN.Certificate.SharedKeys.v35915, maskMove551), (EN.Certificate.SharedKeys.v40009,
       maskMove1316)]⟩,
     ⟨(blockIndex 107), (blockIndex 251), mark107, mark251, template376, [
       (EN.Certificate.SharedKeys.v35917, maskMove551), (EN.Certificate.SharedKeys.v40011,
       maskMove1316)]⟩,
     ⟨(blockIndex 107), (blockIndex 252), mark107, mark252, template377, [
       (EN.Certificate.SharedKeys.v36033, maskMove554), (EN.Certificate.SharedKeys.v40109,
       maskMove1318)]⟩,
     ⟨(blockIndex 107), (blockIndex 253), mark107, mark253, template377, [
       (EN.Certificate.SharedKeys.v36036, maskMove554), (EN.Certificate.SharedKeys.v40111,
       maskMove1318)]⟩,
     ⟨(blockIndex 107), (blockIndex 254), mark107, mark254, template377, [
       (EN.Certificate.SharedKeys.v36035, maskMove554), (EN.Certificate.SharedKeys.v40112,
       maskMove1318)]⟩,
     ⟨(blockIndex 107), (blockIndex 255), mark107, mark255, template377, [
       (EN.Certificate.SharedKeys.v36034, maskMove554), (EN.Certificate.SharedKeys.v40096,
       maskMove1318)]⟩,
     ⟨(blockIndex 107), (blockIndex 256), mark107, mark256, template377, [
       (EN.Certificate.SharedKeys.v36039, maskMove554), (EN.Certificate.SharedKeys.v40119,
       maskMove1318)]⟩,
     ⟨(blockIndex 107), (blockIndex 257), mark107, mark257, template377, [
       (EN.Certificate.SharedKeys.v36037, maskMove554), (EN.Certificate.SharedKeys.v40117,
       maskMove1318)]⟩,
     ⟨(blockIndex 107), (blockIndex 258), mark107, mark258, template377, [
       (EN.Certificate.SharedKeys.v36038, maskMove554), (EN.Certificate.SharedKeys.v40113,
       maskMove1318)]⟩,
     ⟨(blockIndex 107), (blockIndex 259), mark107, mark259, template377, [
       (EN.Certificate.SharedKeys.v36041, maskMove554), (EN.Certificate.SharedKeys.v40121,
       maskMove1318)]⟩,
     ⟨(blockIndex 107), (blockIndex 260), mark107, mark260, template377, [
       (EN.Certificate.SharedKeys.v36040, maskMove554), (EN.Certificate.SharedKeys.v40114,
       maskMove1318)]⟩,
     ⟨(blockIndex 107), (blockIndex 261), mark107, mark261, template377, [
       (EN.Certificate.SharedKeys.v36042, maskMove554), (EN.Certificate.SharedKeys.v40116,
       maskMove1318)]⟩,
     ⟨(blockIndex 107), (blockIndex 262), mark107, mark262, template378, [
       (EN.Certificate.SharedKeys.v39436, maskMove586), (EN.Certificate.SharedKeys.v40625,
       maskMove1353)]⟩,
     ⟨(blockIndex 107), (blockIndex 263), mark107, mark263, template378, [
       (EN.Certificate.SharedKeys.v39437, maskMove586), (EN.Certificate.SharedKeys.v40626,
       maskMove1353)]⟩,
     ⟨(blockIndex 107), (blockIndex 264), mark107, mark264, template378, [
       (EN.Certificate.SharedKeys.v39439, maskMove586), (EN.Certificate.SharedKeys.v40627,
       maskMove1353)]⟩,
     ⟨(blockIndex 107), (blockIndex 265), mark107, mark265, template378, [
       (EN.Certificate.SharedKeys.v39446, maskMove586), (EN.Certificate.SharedKeys.v40633,
       maskMove1353)]⟩,
     ⟨(blockIndex 107), (blockIndex 266), mark107, mark266, template378, [
       (EN.Certificate.SharedKeys.v39443, maskMove586), (EN.Certificate.SharedKeys.v40631,
       maskMove1353)]⟩,
     ⟨(blockIndex 107), (blockIndex 267), mark107, mark267, template378, [
       (EN.Certificate.SharedKeys.v39444, maskMove586), (EN.Certificate.SharedKeys.v40632,
       maskMove1353)]⟩,
     ⟨(blockIndex 107), (blockIndex 268), mark107, mark268, template378, [
       (EN.Certificate.SharedKeys.v39441, maskMove586), (EN.Certificate.SharedKeys.v40629,
       maskMove1353)]⟩,
     ⟨(blockIndex 107), (blockIndex 269), mark107, mark269, template378, [
       (EN.Certificate.SharedKeys.v39440, maskMove586), (EN.Certificate.SharedKeys.v40628,
       maskMove1353)]⟩,
     ⟨(blockIndex 107), (blockIndex 270), mark107, mark270, template378, [
       (EN.Certificate.SharedKeys.v39442, maskMove586), (EN.Certificate.SharedKeys.v40630,
       maskMove1353)]⟩,
     ⟨(blockIndex 107), (blockIndex 271), mark107, mark271, template379, [
       (EN.Certificate.SharedKeys.v39527, maskMove591), (EN.Certificate.SharedKeys.v40662,
       maskMove1358)]⟩,
     ⟨(blockIndex 107), (blockIndex 272), mark107, mark272, template379, [
       (EN.Certificate.SharedKeys.v39528, maskMove591), (EN.Certificate.SharedKeys.v40663,
       maskMove1358)]⟩,
     ⟨(blockIndex 107), (blockIndex 273), mark107, mark273, template379, [
       (EN.Certificate.SharedKeys.v39530, maskMove591), (EN.Certificate.SharedKeys.v40664,
       maskMove1358)]⟩] (by checked_rfl)

end Representatives14784

namespace Representatives14816


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 107), (blockIndex 274), mark107, mark274, template379, [
      (EN.Certificate.SharedKeys.v39515, maskMove591), (EN.Certificate.SharedKeys.v40657,
      maskMove1358)]⟩,
     ⟨(blockIndex 107), (blockIndex 275), mark107, mark275, template379, [
       (EN.Certificate.SharedKeys.v39537, maskMove591), (EN.Certificate.SharedKeys.v40670,
       maskMove1358)]⟩,
     ⟨(blockIndex 107), (blockIndex 276), mark107, mark276, template379, [
       (EN.Certificate.SharedKeys.v39534, maskMove591), (EN.Certificate.SharedKeys.v40668,
       maskMove1358)]⟩,
     ⟨(blockIndex 107), (blockIndex 277), mark107, mark277, template379, [
       (EN.Certificate.SharedKeys.v39535, maskMove591), (EN.Certificate.SharedKeys.v40669,
       maskMove1358)]⟩,
     ⟨(blockIndex 107), (blockIndex 278), mark107, mark278, template379, [
       (EN.Certificate.SharedKeys.v39532, maskMove591), (EN.Certificate.SharedKeys.v40666,
       maskMove1358)]⟩,
     ⟨(blockIndex 107), (blockIndex 279), mark107, mark279, template379, [
       (EN.Certificate.SharedKeys.v39531, maskMove591), (EN.Certificate.SharedKeys.v40665,
       maskMove1358)]⟩,
     ⟨(blockIndex 107), (blockIndex 280), mark107, mark280, template379, [
       (EN.Certificate.SharedKeys.v39533, maskMove591), (EN.Certificate.SharedKeys.v40667,
       maskMove1358)]⟩,
     ⟨(blockIndex 107), (blockIndex 281), mark107, mark281, template380, [
       (EN.Certificate.SharedKeys.v40004, maskMove602), (EN.Certificate.SharedKeys.v40731,
       maskMove1373)]⟩,
     ⟨(blockIndex 107), (blockIndex 282), mark107, mark282, template380, [
       (EN.Certificate.SharedKeys.v40005, maskMove602), (EN.Certificate.SharedKeys.v40732,
       maskMove1373)]⟩,
     ⟨(blockIndex 107), (blockIndex 283), mark107, mark283, template380, [
       (EN.Certificate.SharedKeys.v40007, maskMove602), (EN.Certificate.SharedKeys.v40733,
       maskMove1373)]⟩,
     ⟨(blockIndex 107), (blockIndex 284), mark107, mark284, template380, [
       (EN.Certificate.SharedKeys.v40013, maskMove602), (EN.Certificate.SharedKeys.v40735,
       maskMove1373)]⟩,
     ⟨(blockIndex 107), (blockIndex 285), mark107, mark285, template380, [
       (EN.Certificate.SharedKeys.v40012, maskMove602), (EN.Certificate.SharedKeys.v40734,
       maskMove1373)]⟩,
     ⟨(blockIndex 107), (blockIndex 286), mark107, mark286, template380, [
       (EN.Certificate.SharedKeys.v40008, maskMove602), (EN.Certificate.SharedKeys.v40697,
       maskMove1373)]⟩,
     ⟨(blockIndex 107), (blockIndex 287), mark107, mark287, template380, [
       (EN.Certificate.SharedKeys.v40015, maskMove602), (EN.Certificate.SharedKeys.v40736,
       maskMove1373)]⟩,
     ⟨(blockIndex 107), (blockIndex 288), mark107, mark288, template380, [
       (EN.Certificate.SharedKeys.v40010, maskMove602), (EN.Certificate.SharedKeys.v40715,
       maskMove1373)]⟩,
     ⟨(blockIndex 107), (blockIndex 289), mark107, mark289, template380, [
       (EN.Certificate.SharedKeys.v40009, maskMove602), (EN.Certificate.SharedKeys.v40706,
       maskMove1373)]⟩,
     ⟨(blockIndex 107), (blockIndex 290), mark107, mark290, template380, [
       (EN.Certificate.SharedKeys.v40011, maskMove602), (EN.Certificate.SharedKeys.v40725,
       maskMove1373)]⟩,
     ⟨(blockIndex 107), (blockIndex 291), mark107, mark291, template381, [
       (EN.Certificate.SharedKeys.v40109, maskMove605), (EN.Certificate.SharedKeys.v40807,
       maskMove1376)]⟩,
     ⟨(blockIndex 107), (blockIndex 292), mark107, mark292, template381, [
       (EN.Certificate.SharedKeys.v40110, maskMove605), (EN.Certificate.SharedKeys.v40808,
       maskMove1376)]⟩,
     ⟨(blockIndex 107), (blockIndex 293), mark107, mark293, template381, [
       (EN.Certificate.SharedKeys.v40112, maskMove605), (EN.Certificate.SharedKeys.v40809,
       maskMove1376)]⟩,
     ⟨(blockIndex 107), (blockIndex 294), mark107, mark294, template381, [
       (EN.Certificate.SharedKeys.v40096, maskMove605), (EN.Certificate.SharedKeys.v40763,
       maskMove1376)]⟩,
     ⟨(blockIndex 107), (blockIndex 295), mark107, mark295, template381, [
       (EN.Certificate.SharedKeys.v40118, maskMove605), (EN.Certificate.SharedKeys.v40811,
       maskMove1376)]⟩,
     ⟨(blockIndex 107), (blockIndex 296), mark107, mark296, template381, [
       (EN.Certificate.SharedKeys.v40117, maskMove605), (EN.Certificate.SharedKeys.v40810,
       maskMove1376)]⟩,
     ⟨(blockIndex 107), (blockIndex 297), mark107, mark297, template381, [
       (EN.Certificate.SharedKeys.v40113, maskMove605), (EN.Certificate.SharedKeys.v40773,
       maskMove1376)]⟩,
     ⟨(blockIndex 107), (blockIndex 298), mark107, mark298, template381, [
       (EN.Certificate.SharedKeys.v40120, maskMove605), (EN.Certificate.SharedKeys.v40812,
       maskMove1376)]⟩,
     ⟨(blockIndex 107), (blockIndex 299), mark107, mark299, template381, [
       (EN.Certificate.SharedKeys.v40115, maskMove605), (EN.Certificate.SharedKeys.v40791,
       maskMove1376)]⟩,
     ⟨(blockIndex 107), (blockIndex 300), mark107, mark300, template381, [
       (EN.Certificate.SharedKeys.v40114, maskMove605), (EN.Certificate.SharedKeys.v40782,
       maskMove1376)]⟩,
     ⟨(blockIndex 107), (blockIndex 301), mark107, mark301, template381, [
       (EN.Certificate.SharedKeys.v40116, maskMove605), (EN.Certificate.SharedKeys.v40801,
       maskMove1376)]⟩,
     ⟨(blockIndex 108), (blockIndex 108), mark108, mark108, template361, [
       (EN.Certificate.SharedKeys.v21047, maskMove230), (EN.Certificate.SharedKeys.v31207,
       maskMove966)]⟩,
     ⟨(blockIndex 108), (blockIndex 109), mark108, mark109, template361, [
       (EN.Certificate.SharedKeys.v21049, maskMove230), (EN.Certificate.SharedKeys.v31208,
       maskMove966)]⟩,
     ⟨(blockIndex 108), (blockIndex 110), mark108, mark110, template361, [
       (EN.Certificate.SharedKeys.v21048, maskMove231), (EN.Certificate.SharedKeys.v31197,
       maskMove967)]⟩,
     ⟨(blockIndex 108), (blockIndex 111), mark108, mark111, template361, [
       (EN.Certificate.SharedKeys.v21051, maskMove230), (EN.Certificate.SharedKeys.v31211,
       maskMove966)]⟩] (by checked_rfl)

end Representatives14816

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives14848


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 108), (blockIndex 112), mark108, mark112, template361, [
      (EN.Certificate.SharedKeys.v21050, maskMove230), (EN.Certificate.SharedKeys.v31209,
      maskMove966)]⟩,
     ⟨(blockIndex 108), (blockIndex 113), mark108, mark113, template361, [
       (EN.Certificate.SharedKeys.v21052, maskMove231), (EN.Certificate.SharedKeys.v31210,
       maskMove967)]⟩,
     ⟨(blockIndex 108), (blockIndex 114), mark108, mark114, template361, [
       (EN.Certificate.SharedKeys.v21053, maskMove230), (EN.Certificate.SharedKeys.v31213,
       maskMove966)]⟩,
     ⟨(blockIndex 108), (blockIndex 115), mark108, mark115, template361, [
       (EN.Certificate.SharedKeys.v21054, maskMove231), (EN.Certificate.SharedKeys.v31212,
       maskMove967)]⟩,
     ⟨(blockIndex 108), (blockIndex 124), mark108, mark124, template362, [
       (EN.Certificate.SharedKeys.v27197, maskMove246), (EN.Certificate.SharedKeys.v36966,
       maskMove981)]⟩,
     ⟨(blockIndex 108), (blockIndex 126), mark108, mark126, template362, [
       (EN.Certificate.SharedKeys.v27200, maskMove247), (EN.Certificate.SharedKeys.v36967,
       maskMove981)]⟩,
     ⟨(blockIndex 108), (blockIndex 127), mark108, mark127, template362, [
       (EN.Certificate.SharedKeys.v27199, maskMove247), (EN.Certificate.SharedKeys.v36966,
       maskMove983)]⟩,
     ⟨(blockIndex 108), (blockIndex 128), mark108, mark128, template362, [
       (EN.Certificate.SharedKeys.v27205, maskMove247), (EN.Certificate.SharedKeys.v36971,
       maskMove981)]⟩,
     ⟨(blockIndex 108), (blockIndex 129), mark108, mark129, template362, [
       (EN.Certificate.SharedKeys.v27202, maskMove247), (EN.Certificate.SharedKeys.v36970,
       maskMove981)]⟩,
     ⟨(blockIndex 108), (blockIndex 130), mark108, mark130, template362, [
       (EN.Certificate.SharedKeys.v27201, maskMove247), (EN.Certificate.SharedKeys.v36968,
       maskMove981)]⟩,
     ⟨(blockIndex 108), (blockIndex 131), mark108, mark131, template362, [
       (EN.Certificate.SharedKeys.v27206, maskMove247), (EN.Certificate.SharedKeys.v36971,
       maskMove983)]⟩,
     ⟨(blockIndex 108), (blockIndex 132), mark108, mark132, template362, [
       (EN.Certificate.SharedKeys.v27204, maskMove247), (EN.Certificate.SharedKeys.v36970,
       maskMove983)]⟩,
     ⟨(blockIndex 108), (blockIndex 133), mark108, mark133, template363, [
       (EN.Certificate.SharedKeys.v31018, maskMove264), (EN.Certificate.SharedKeys.v38028,
       maskMove997)]⟩,
     ⟨(blockIndex 108), (blockIndex 134), mark108, mark134, template363, [
       (EN.Certificate.SharedKeys.v31029, maskMove264), (EN.Certificate.SharedKeys.v38034,
       maskMove997)]⟩,
     ⟨(blockIndex 108), (blockIndex 135), mark108, mark135, template363, [
       (EN.Certificate.SharedKeys.v31031, maskMove264), (EN.Certificate.SharedKeys.v38036,
       maskMove997)]⟩,
     ⟨(blockIndex 108), (blockIndex 136), mark108, mark136, template363, [
       (EN.Certificate.SharedKeys.v31033, maskMove264), (EN.Certificate.SharedKeys.v38038,
       maskMove997)]⟩,
     ⟨(blockIndex 108), (blockIndex 137), mark108, mark137, template363, [
       (EN.Certificate.SharedKeys.v31032, maskMove264), (EN.Certificate.SharedKeys.v38037,
       maskMove997)]⟩,
     ⟨(blockIndex 108), (blockIndex 138), mark108, mark138, template363, [
       (EN.Certificate.SharedKeys.v31034, maskMove264), (EN.Certificate.SharedKeys.v38037,
       maskMove998)]⟩,
     ⟨(blockIndex 108), (blockIndex 139), mark108, mark139, template363, [
       (EN.Certificate.SharedKeys.v31036, maskMove264), (EN.Certificate.SharedKeys.v38041,
       maskMove997)]⟩,
     ⟨(blockIndex 108), (blockIndex 140), mark108, mark140, template363, [
       (EN.Certificate.SharedKeys.v31039, maskMove264), (EN.Certificate.SharedKeys.v38041,
       maskMove998)]⟩,
     ⟨(blockIndex 108), (blockIndex 141), mark108, mark141, template363, [
       (EN.Certificate.SharedKeys.v31037, maskMove264), (EN.Certificate.SharedKeys.v38040,
       maskMove997)]⟩,
     ⟨(blockIndex 108), (blockIndex 142), mark108, mark142, template364, [
       (EN.Certificate.SharedKeys.v31186, maskMove267), (EN.Certificate.SharedKeys.v38067,
       maskMove1003)]⟩,
     ⟨(blockIndex 108), (blockIndex 143), mark108, mark143, template364, [
       (EN.Certificate.SharedKeys.v31195, maskMove267), (EN.Certificate.SharedKeys.v38075,
       maskMove1003)]⟩,
     ⟨(blockIndex 108), (blockIndex 144), mark108, mark144, template364, [
       (EN.Certificate.SharedKeys.v31198, maskMove267), (EN.Certificate.SharedKeys.v38077,
       maskMove1003)]⟩,
     ⟨(blockIndex 108), (blockIndex 145), mark108, mark145, template364, [
       (EN.Certificate.SharedKeys.v31196, maskMove267), (EN.Certificate.SharedKeys.v38067,
       maskMove1005)]⟩,
     ⟨(blockIndex 108), (blockIndex 146), mark108, mark146, template364, [
       (EN.Certificate.SharedKeys.v31200, maskMove267), (EN.Certificate.SharedKeys.v38080,
       maskMove1003)]⟩,
     ⟨(blockIndex 108), (blockIndex 147), mark108, mark147, template364, [
       (EN.Certificate.SharedKeys.v31199, maskMove267), (EN.Certificate.SharedKeys.v38079,
       maskMove1003)]⟩,
     ⟨(blockIndex 108), (blockIndex 148), mark108, mark148, template364, [
       (EN.Certificate.SharedKeys.v31201, maskMove267), (EN.Certificate.SharedKeys.v38078,
       maskMove1003)]⟩,
     ⟨(blockIndex 108), (blockIndex 149), mark108, mark149, template364, [
       (EN.Certificate.SharedKeys.v31203, maskMove267), (EN.Certificate.SharedKeys.v38082,
       maskMove1003)]⟩,
     ⟨(blockIndex 108), (blockIndex 150), mark108, mark150, template364, [
       (EN.Certificate.SharedKeys.v31206, maskMove267), (EN.Certificate.SharedKeys.v38080,
       maskMove1005)]⟩,
     ⟨(blockIndex 108), (blockIndex 151), mark108, mark151, template364, [
       (EN.Certificate.SharedKeys.v31204, maskMove267), (EN.Certificate.SharedKeys.v38079,
       maskMove1005)]⟩,
     ⟨(blockIndex 108), (blockIndex 152), mark108, mark152, template365, [
       (EN.Certificate.SharedKeys.v09185, maskMove23)]⟩] (by checked_rfl)

end Representatives14848

namespace Representatives14880


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 108), (blockIndex 153), mark108, mark153, template366, [
      (EN.Certificate.SharedKeys.v34718, maskMove370), (EN.Certificate.SharedKeys.v38496,
      maskMove1123)]⟩,
     ⟨(blockIndex 108), (blockIndex 154), mark108, mark154, template365, [
       (EN.Certificate.SharedKeys.v09218, maskMove23)]⟩,
     ⟨(blockIndex 108), (blockIndex 155), mark108, mark155, template366, [
       (EN.Certificate.SharedKeys.v34729, maskMove370), (EN.Certificate.SharedKeys.v38511,
       maskMove1123)]⟩,
     ⟨(blockIndex 108), (blockIndex 156), mark108, mark156, template365, [
       (EN.Certificate.SharedKeys.v09231, maskMove23)]⟩,
     ⟨(blockIndex 108), (blockIndex 157), mark108, mark157, template366, [
       (EN.Certificate.SharedKeys.v34724, maskMove370), (EN.Certificate.SharedKeys.v38512,
       maskMove1123)]⟩,
     ⟨(blockIndex 108), (blockIndex 158), mark108, mark158, template365, [
       (EN.Certificate.SharedKeys.v09245, maskMove23)]⟩,
     ⟨(blockIndex 108), (blockIndex 159), mark108, mark159, template366, [
       (EN.Certificate.SharedKeys.v34732, maskMove370), (EN.Certificate.SharedKeys.v38516,
       maskMove1123)]⟩,
     ⟨(blockIndex 108), (blockIndex 160), mark108, mark160, template365, [
       (EN.Certificate.SharedKeys.v09238, maskMove23)]⟩,
     ⟨(blockIndex 108), (blockIndex 161), mark108, mark161, template366, [
       (EN.Certificate.SharedKeys.v34731, maskMove370), (EN.Certificate.SharedKeys.v38515,
       maskMove1123)]⟩,
     ⟨(blockIndex 108), (blockIndex 162), mark108, mark162, template365, [
       (EN.Certificate.SharedKeys.v09259, maskMove23)]⟩,
     ⟨(blockIndex 108), (blockIndex 163), mark108, mark163, template366, [
       (EN.Certificate.SharedKeys.v34734, maskMove370), (EN.Certificate.SharedKeys.v38518,
       maskMove1123)]⟩,
     ⟨(blockIndex 108), (blockIndex 164), mark108, mark164, template366, [
       (EN.Certificate.SharedKeys.v34736, maskMove370), (EN.Certificate.SharedKeys.v38514,
       maskMove1123)]⟩,
     ⟨(blockIndex 108), (blockIndex 165), mark108, mark165, template367, [
       (EN.Certificate.SharedKeys.v34801, maskMove374), (EN.Certificate.SharedKeys.v38546,
       maskMove1126)]⟩,
     ⟨(blockIndex 108), (blockIndex 166), mark108, mark166, template367, [
       (EN.Certificate.SharedKeys.v34813, maskMove374), (EN.Certificate.SharedKeys.v38565,
       maskMove1126)]⟩,
     ⟨(blockIndex 108), (blockIndex 167), mark108, mark167, template367, [
       (EN.Certificate.SharedKeys.v34808, maskMove374), (EN.Certificate.SharedKeys.v38566,
       maskMove1126)]⟩,
     ⟨(blockIndex 108), (blockIndex 168), mark108, mark168, template367, [
       (EN.Certificate.SharedKeys.v34808, maskMove375), (EN.Certificate.SharedKeys.v38535,
       maskMove1126)]⟩,
     ⟨(blockIndex 108), (blockIndex 169), mark108, mark169, template367, [
       (EN.Certificate.SharedKeys.v34816, maskMove374), (EN.Certificate.SharedKeys.v38571,
       maskMove1126)]⟩,
     ⟨(blockIndex 108), (blockIndex 170), mark108, mark170, template367, [
       (EN.Certificate.SharedKeys.v34815, maskMove374), (EN.Certificate.SharedKeys.v38569,
       maskMove1126)]⟩,
     ⟨(blockIndex 108), (blockIndex 171), mark108, mark171, template367, [
       (EN.Certificate.SharedKeys.v34818, maskMove374), (EN.Certificate.SharedKeys.v38573,
       maskMove1126)]⟩,
     ⟨(blockIndex 108), (blockIndex 172), mark108, mark172, template367, [
       (EN.Certificate.SharedKeys.v34820, maskMove374), (EN.Certificate.SharedKeys.v38568,
       maskMove1126)]⟩,
     ⟨(blockIndex 108), (blockIndex 173), mark108, mark173, template368, [
       (EN.Certificate.SharedKeys.v34966, maskMove383), (EN.Certificate.SharedKeys.v39269,
       maskMove1134)]⟩,
     ⟨(blockIndex 108), (blockIndex 174), mark108, mark174, template368, [
       (EN.Certificate.SharedKeys.v34994, maskMove383), (EN.Certificate.SharedKeys.v39290,
       maskMove1134)]⟩,
     ⟨(blockIndex 108), (blockIndex 175), mark108, mark175, template368, [
       (EN.Certificate.SharedKeys.v34991, maskMove383), (EN.Certificate.SharedKeys.v39291,
       maskMove1134)]⟩,
     ⟨(blockIndex 108), (blockIndex 176), mark108, mark176, template368, [
       (EN.Certificate.SharedKeys.v34985, maskMove383), (EN.Certificate.SharedKeys.v39297,
       maskMove1134)]⟩,
     ⟨(blockIndex 108), (blockIndex 177), mark108, mark177, template368, [
       (EN.Certificate.SharedKeys.v34973, maskMove383), (EN.Certificate.SharedKeys.v39295,
       maskMove1134)]⟩,
     ⟨(blockIndex 108), (blockIndex 178), mark108, mark178, template368, [
       (EN.Certificate.SharedKeys.v34979, maskMove383), (EN.Certificate.SharedKeys.v39292,
       maskMove1134)]⟩,
     ⟨(blockIndex 108), (blockIndex 179), mark108, mark179, template368, [
       (EN.Certificate.SharedKeys.v34996, maskMove383), (EN.Certificate.SharedKeys.v39299,
       maskMove1134)]⟩,
     ⟨(blockIndex 108), (blockIndex 180), mark108, mark180, template368, [
       (EN.Certificate.SharedKeys.v34998, maskMove383), (EN.Certificate.SharedKeys.v39294,
       maskMove1134)]⟩,
     ⟨(blockIndex 108), (blockIndex 181), mark108, mark181, template369, [
       (EN.Certificate.SharedKeys.v35295, maskMove386), (EN.Certificate.SharedKeys.v39360,
       maskMove1137)]⟩,
     ⟨(blockIndex 108), (blockIndex 182), mark108, mark182, template369, [
       (EN.Certificate.SharedKeys.v35316, maskMove386), (EN.Certificate.SharedKeys.v39381,
       maskMove1137)]⟩,
     ⟨(blockIndex 108), (blockIndex 183), mark108, mark183, template369, [
       (EN.Certificate.SharedKeys.v35310, maskMove386), (EN.Certificate.SharedKeys.v39382,
       maskMove1137)]⟩,
     ⟨(blockIndex 108), (blockIndex 184), mark108, mark184, template369, [
       (EN.Certificate.SharedKeys.v35303, maskMove386), (EN.Certificate.SharedKeys.v39348,
       maskMove1137)]⟩] (by checked_rfl)

end Representatives14880

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives14912


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 108), (blockIndex 185), mark108, mark185, template369, [
      (EN.Certificate.SharedKeys.v35320, maskMove386), (EN.Certificate.SharedKeys.v39388,
      maskMove1137)]⟩,
     ⟨(blockIndex 108), (blockIndex 186), mark108, mark186, template369, [
       (EN.Certificate.SharedKeys.v35318, maskMove386), (EN.Certificate.SharedKeys.v39386,
       maskMove1137)]⟩,
     ⟨(blockIndex 108), (blockIndex 187), mark108, mark187, template369, [
       (EN.Certificate.SharedKeys.v35319, maskMove386), (EN.Certificate.SharedKeys.v39383,
       maskMove1137)]⟩,
     ⟨(blockIndex 108), (blockIndex 188), mark108, mark188, template369, [
       (EN.Certificate.SharedKeys.v35322, maskMove386), (EN.Certificate.SharedKeys.v39390,
       maskMove1137)]⟩,
     ⟨(blockIndex 108), (blockIndex 189), mark108, mark189, template369, [
       (EN.Certificate.SharedKeys.v35324, maskMove386), (EN.Certificate.SharedKeys.v39385,
       maskMove1137)]⟩,
     ⟨(blockIndex 108), (blockIndex 190), mark108, mark190, template370, [
       (EN.Certificate.SharedKeys.v38495, maskMove421), (EN.Certificate.SharedKeys.v40366,
       maskMove1160)]⟩,
     ⟨(blockIndex 108), (blockIndex 191), mark108, mark191, template370, [
       (EN.Certificate.SharedKeys.v38505, maskMove422), (EN.Certificate.SharedKeys.v40373,
       maskMove1160)]⟩,
     ⟨(blockIndex 108), (blockIndex 192), mark108, mark192, template370, [
       (EN.Certificate.SharedKeys.v38507, maskMove421), (EN.Certificate.SharedKeys.v40375,
       maskMove1160)]⟩,
     ⟨(blockIndex 108), (blockIndex 193), mark108, mark193, template370, [
       (EN.Certificate.SharedKeys.v38495, maskMove422), (EN.Certificate.SharedKeys.v40380,
       maskMove1160)]⟩,
     ⟨(blockIndex 108), (blockIndex 194), mark108, mark194, template370, [
       (EN.Certificate.SharedKeys.v38509, maskMove421), (EN.Certificate.SharedKeys.v40379,
       maskMove1160)]⟩,
     ⟨(blockIndex 108), (blockIndex 195), mark108, mark195, template370, [
       (EN.Certificate.SharedKeys.v38506, maskMove422), (EN.Certificate.SharedKeys.v40382,
       maskMove1160)]⟩,
     ⟨(blockIndex 108), (blockIndex 196), mark108, mark196, template370, [
       (EN.Certificate.SharedKeys.v38507, maskMove422), (EN.Certificate.SharedKeys.v40376,
       maskMove1160)]⟩,
     ⟨(blockIndex 108), (blockIndex 197), mark108, mark197, template370, [
       (EN.Certificate.SharedKeys.v38508, maskMove422), (EN.Certificate.SharedKeys.v40378,
       maskMove1160)]⟩,
     ⟨(blockIndex 108), (blockIndex 198), mark108, mark198, template371, [
       (EN.Certificate.SharedKeys.v38545, maskMove425), (EN.Certificate.SharedKeys.v40421,
       maskMove1163)]⟩,
     ⟨(blockIndex 108), (blockIndex 199), mark108, mark199, template371, [
       (EN.Certificate.SharedKeys.v38555, maskMove425), (EN.Certificate.SharedKeys.v40428,
       maskMove1163)]⟩,
     ⟨(blockIndex 108), (blockIndex 200), mark108, mark200, template371, [
       (EN.Certificate.SharedKeys.v38557, maskMove425), (EN.Certificate.SharedKeys.v40430,
       maskMove1163)]⟩,
     ⟨(blockIndex 108), (blockIndex 201), mark108, mark201, template371, [
       (EN.Certificate.SharedKeys.v38534, maskMove425), (EN.Certificate.SharedKeys.v40413,
       maskMove1163)]⟩,
     ⟨(blockIndex 108), (blockIndex 202), mark108, mark202, template371, [
       (EN.Certificate.SharedKeys.v38561, maskMove425), (EN.Certificate.SharedKeys.v40435,
       maskMove1163)]⟩,
     ⟨(blockIndex 108), (blockIndex 203), mark108, mark203, template371, [
       (EN.Certificate.SharedKeys.v38560, maskMove425), (EN.Certificate.SharedKeys.v40434,
       maskMove1163)]⟩,
     ⟨(blockIndex 108), (blockIndex 204), mark108, mark204, template371, [
       (EN.Certificate.SharedKeys.v38563, maskMove425), (EN.Certificate.SharedKeys.v40437,
       maskMove1163)]⟩,
     ⟨(blockIndex 108), (blockIndex 205), mark108, mark205, template371, [
       (EN.Certificate.SharedKeys.v38558, maskMove425), (EN.Certificate.SharedKeys.v40431,
       maskMove1163)]⟩,
     ⟨(blockIndex 108), (blockIndex 206), mark108, mark206, template371, [
       (EN.Certificate.SharedKeys.v38559, maskMove425), (EN.Certificate.SharedKeys.v40433,
       maskMove1163)]⟩,
     ⟨(blockIndex 108), (blockIndex 207), mark108, mark207, template372, [
       (EN.Certificate.SharedKeys.v39268, maskMove439), (EN.Certificate.SharedKeys.v40551,
       maskMove1180)]⟩,
     ⟨(blockIndex 108), (blockIndex 208), mark108, mark208, template372, [
       (EN.Certificate.SharedKeys.v39279, maskMove439), (EN.Certificate.SharedKeys.v40559,
       maskMove1180)]⟩,
     ⟨(blockIndex 108), (blockIndex 209), mark108, mark209, template372, [
       (EN.Certificate.SharedKeys.v39281, maskMove439), (EN.Certificate.SharedKeys.v40561,
       maskMove1180)]⟩,
     ⟨(blockIndex 108), (blockIndex 210), mark108, mark210, template372, [
       (EN.Certificate.SharedKeys.v39286, maskMove439), (EN.Certificate.SharedKeys.v40566,
       maskMove1180)]⟩,
     ⟨(blockIndex 108), (blockIndex 211), mark108, mark211, template372, [
       (EN.Certificate.SharedKeys.v39285, maskMove439), (EN.Certificate.SharedKeys.v40565,
       maskMove1180)]⟩,
     ⟨(blockIndex 108), (blockIndex 212), mark108, mark212, template372, [
       (EN.Certificate.SharedKeys.v39282, maskMove439), (EN.Certificate.SharedKeys.v40554,
       maskMove1182)]⟩,
     ⟨(blockIndex 108), (blockIndex 213), mark108, mark213, template372, [
       (EN.Certificate.SharedKeys.v39288, maskMove439), (EN.Certificate.SharedKeys.v40568,
       maskMove1180)]⟩,
     ⟨(blockIndex 108), (blockIndex 214), mark108, mark214, template372, [
       (EN.Certificate.SharedKeys.v39283, maskMove439), (EN.Certificate.SharedKeys.v40562,
       maskMove1180)]⟩,
     ⟨(blockIndex 108), (blockIndex 215), mark108, mark215, template372, [
       (EN.Certificate.SharedKeys.v39284, maskMove439), (EN.Certificate.SharedKeys.v40564,
       maskMove1180)]⟩,
     ⟨(blockIndex 108), (blockIndex 216), mark108, mark216, template373, [
       (EN.Certificate.SharedKeys.v39359, maskMove442), (EN.Certificate.SharedKeys.v40592,
       maskMove1185)]⟩] (by checked_rfl)

end Representatives14912

namespace Representatives14944


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 108), (blockIndex 217), mark108, mark217, template373, [
      (EN.Certificate.SharedKeys.v39370, maskMove442), (EN.Certificate.SharedKeys.v40600,
      maskMove1185)]⟩,
     ⟨(blockIndex 108), (blockIndex 218), mark108, mark218, template373, [
       (EN.Certificate.SharedKeys.v39372, maskMove442), (EN.Certificate.SharedKeys.v40602,
       maskMove1185)]⟩,
     ⟨(blockIndex 108), (blockIndex 219), mark108, mark219, template373, [
       (EN.Certificate.SharedKeys.v39347, maskMove442), (EN.Certificate.SharedKeys.v40586,
       maskMove1185)]⟩,
     ⟨(blockIndex 108), (blockIndex 220), mark108, mark220, template373, [
       (EN.Certificate.SharedKeys.v39377, maskMove442), (EN.Certificate.SharedKeys.v40607,
       maskMove1185)]⟩,
     ⟨(blockIndex 108), (blockIndex 221), mark108, mark221, template373, [
       (EN.Certificate.SharedKeys.v39376, maskMove442), (EN.Certificate.SharedKeys.v40606,
       maskMove1185)]⟩,
     ⟨(blockIndex 108), (blockIndex 222), mark108, mark222, template373, [
       (EN.Certificate.SharedKeys.v39373, maskMove442), (EN.Certificate.SharedKeys.v40595,
       maskMove1187)]⟩,
     ⟨(blockIndex 108), (blockIndex 223), mark108, mark223, template373, [
       (EN.Certificate.SharedKeys.v39379, maskMove442), (EN.Certificate.SharedKeys.v40609,
       maskMove1185)]⟩,
     ⟨(blockIndex 108), (blockIndex 224), mark108, mark224, template373, [
       (EN.Certificate.SharedKeys.v39374, maskMove442), (EN.Certificate.SharedKeys.v40603,
       maskMove1185)]⟩,
     ⟨(blockIndex 108), (blockIndex 225), mark108, mark225, template373, [
       (EN.Certificate.SharedKeys.v39375, maskMove442), (EN.Certificate.SharedKeys.v40605,
       maskMove1185)]⟩,
     ⟨(blockIndex 108), (blockIndex 226), mark108, mark226, template374, [
       (EN.Certificate.SharedKeys.v35196, maskMove539), (EN.Certificate.SharedKeys.v39438,
       maskMove1306)]⟩,
     ⟨(blockIndex 108), (blockIndex 227), mark108, mark227, template374, [
       (EN.Certificate.SharedKeys.v35208, maskMove539), (EN.Certificate.SharedKeys.v39459,
       maskMove1306)]⟩,
     ⟨(blockIndex 108), (blockIndex 228), mark108, mark228, template374, [
       (EN.Certificate.SharedKeys.v35203, maskMove539), (EN.Certificate.SharedKeys.v39460,
       maskMove1306)]⟩,
     ⟨(blockIndex 108), (blockIndex 229), mark108, mark229, template374, [
       (EN.Certificate.SharedKeys.v35212, maskMove539), (EN.Certificate.SharedKeys.v39468,
       maskMove1306)]⟩,
     ⟨(blockIndex 108), (blockIndex 230), mark108, mark230, template374, [
       (EN.Certificate.SharedKeys.v35199, maskMove541), (EN.Certificate.SharedKeys.v39464,
       maskMove1306)]⟩,
     ⟨(blockIndex 108), (blockIndex 231), mark108, mark231, template374, [
       (EN.Certificate.SharedKeys.v35210, maskMove539), (EN.Certificate.SharedKeys.v39466,
       maskMove1306)]⟩,
     ⟨(blockIndex 108), (blockIndex 232), mark108, mark232, template374, [
       (EN.Certificate.SharedKeys.v35205, maskMove541), (EN.Certificate.SharedKeys.v39461,
       maskMove1306)]⟩,
     ⟨(blockIndex 108), (blockIndex 233), mark108, mark233, template374, [
       (EN.Certificate.SharedKeys.v35214, maskMove539), (EN.Certificate.SharedKeys.v39463,
       maskMove1306)]⟩,
     ⟨(blockIndex 108), (blockIndex 234), mark108, mark234, template375, [
       (EN.Certificate.SharedKeys.v35346, maskMove544), (EN.Certificate.SharedKeys.v39529,
       maskMove1309)]⟩,
     ⟨(blockIndex 108), (blockIndex 235), mark108, mark235, template375, [
       (EN.Certificate.SharedKeys.v35367, maskMove544), (EN.Certificate.SharedKeys.v39550,
       maskMove1309)]⟩,
     ⟨(blockIndex 108), (blockIndex 236), mark108, mark236, template375, [
       (EN.Certificate.SharedKeys.v35361, maskMove544), (EN.Certificate.SharedKeys.v39551,
       maskMove1309)]⟩,
     ⟨(blockIndex 108), (blockIndex 237), mark108, mark237, template375, [
       (EN.Certificate.SharedKeys.v35354, maskMove544), (EN.Certificate.SharedKeys.v39517,
       maskMove1309)]⟩,
     ⟨(blockIndex 108), (blockIndex 238), mark108, mark238, template375, [
       (EN.Certificate.SharedKeys.v35373, maskMove544), (EN.Certificate.SharedKeys.v39559,
       maskMove1309)]⟩,
     ⟨(blockIndex 108), (blockIndex 239), mark108, mark239, template375, [
       (EN.Certificate.SharedKeys.v35369, maskMove544), (EN.Certificate.SharedKeys.v39555,
       maskMove1309)]⟩,
     ⟨(blockIndex 108), (blockIndex 240), mark108, mark240, template375, [
       (EN.Certificate.SharedKeys.v35371, maskMove544), (EN.Certificate.SharedKeys.v39557,
       maskMove1309)]⟩,
     ⟨(blockIndex 108), (blockIndex 241), mark108, mark241, template375, [
       (EN.Certificate.SharedKeys.v35370, maskMove544), (EN.Certificate.SharedKeys.v39552,
       maskMove1309)]⟩,
     ⟨(blockIndex 108), (blockIndex 242), mark108, mark242, template375, [
       (EN.Certificate.SharedKeys.v35375, maskMove544), (EN.Certificate.SharedKeys.v39554,
       maskMove1309)]⟩,
     ⟨(blockIndex 108), (blockIndex 243), mark108, mark243, template376, [
       (EN.Certificate.SharedKeys.v35911, maskMove551), (EN.Certificate.SharedKeys.v40006,
       maskMove1316)]⟩,
     ⟨(blockIndex 108), (blockIndex 244), mark108, mark244, template376, [
       (EN.Certificate.SharedKeys.v35926, maskMove551), (EN.Certificate.SharedKeys.v40029,
       maskMove1316)]⟩,
     ⟨(blockIndex 108), (blockIndex 245), mark108, mark245, template376, [
       (EN.Certificate.SharedKeys.v35919, maskMove551), (EN.Certificate.SharedKeys.v40030,
       maskMove1316)]⟩,
     ⟨(blockIndex 108), (blockIndex 246), mark108, mark246, template376, [
       (EN.Certificate.SharedKeys.v35930, maskMove551), (EN.Certificate.SharedKeys.v40037,
       maskMove1316)]⟩,
     ⟨(blockIndex 108), (blockIndex 247), mark108, mark247, template376, [
       (EN.Certificate.SharedKeys.v35928, maskMove551), (EN.Certificate.SharedKeys.v40035,
       maskMove1316)]⟩,
     ⟨(blockIndex 108), (blockIndex 248), mark108, mark248, template376, [
       (EN.Certificate.SharedKeys.v35929, maskMove551), (EN.Certificate.SharedKeys.v40031,
       maskMove1316)]⟩] (by checked_rfl)

end Representatives14944

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives14976


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 108), (blockIndex 249), mark108, mark249, template376, [
      (EN.Certificate.SharedKeys.v35933, maskMove551), (EN.Certificate.SharedKeys.v40039,
      maskMove1316)]⟩,
     ⟨(blockIndex 108), (blockIndex 250), mark108, mark250, template376, [
       (EN.Certificate.SharedKeys.v35932, maskMove551), (EN.Certificate.SharedKeys.v40032,
       maskMove1316)]⟩,
     ⟨(blockIndex 108), (blockIndex 251), mark108, mark251, template376, [
       (EN.Certificate.SharedKeys.v35935, maskMove551), (EN.Certificate.SharedKeys.v40034,
       maskMove1316)]⟩,
     ⟨(blockIndex 108), (blockIndex 252), mark108, mark252, template377, [
       (EN.Certificate.SharedKeys.v36036, maskMove554), (EN.Certificate.SharedKeys.v40111,
       maskMove1318)]⟩,
     ⟨(blockIndex 108), (blockIndex 253), mark108, mark253, template377, [
       (EN.Certificate.SharedKeys.v36060, maskMove554), (EN.Certificate.SharedKeys.v40134,
       maskMove1318)]⟩,
     ⟨(blockIndex 108), (blockIndex 254), mark108, mark254, template377, [
       (EN.Certificate.SharedKeys.v36053, maskMove554), (EN.Certificate.SharedKeys.v40135,
       maskMove1318)]⟩,
     ⟨(blockIndex 108), (blockIndex 255), mark108, mark255, template377, [
       (EN.Certificate.SharedKeys.v36045, maskMove554), (EN.Certificate.SharedKeys.v40098,
       maskMove1318)]⟩,
     ⟨(blockIndex 108), (blockIndex 256), mark108, mark256, template377, [
       (EN.Certificate.SharedKeys.v36064, maskMove554), (EN.Certificate.SharedKeys.v40142,
       maskMove1318)]⟩,
     ⟨(blockIndex 108), (blockIndex 257), mark108, mark257, template377, [
       (EN.Certificate.SharedKeys.v36062, maskMove554), (EN.Certificate.SharedKeys.v40140,
       maskMove1318)]⟩,
     ⟨(blockIndex 108), (blockIndex 258), mark108, mark258, template377, [
       (EN.Certificate.SharedKeys.v36063, maskMove554), (EN.Certificate.SharedKeys.v40136,
       maskMove1318)]⟩,
     ⟨(blockIndex 108), (blockIndex 259), mark108, mark259, template377, [
       (EN.Certificate.SharedKeys.v36067, maskMove554), (EN.Certificate.SharedKeys.v40144,
       maskMove1318)]⟩,
     ⟨(blockIndex 108), (blockIndex 260), mark108, mark260, template377, [
       (EN.Certificate.SharedKeys.v36066, maskMove554), (EN.Certificate.SharedKeys.v40137,
       maskMove1318)]⟩,
     ⟨(blockIndex 108), (blockIndex 261), mark108, mark261, template377, [
       (EN.Certificate.SharedKeys.v36069, maskMove554), (EN.Certificate.SharedKeys.v40139,
       maskMove1318)]⟩,
     ⟨(blockIndex 108), (blockIndex 262), mark108, mark262, template378, [
       (EN.Certificate.SharedKeys.v39437, maskMove586), (EN.Certificate.SharedKeys.v40626,
       maskMove1353)]⟩,
     ⟨(blockIndex 108), (blockIndex 263), mark108, mark263, template378, [
       (EN.Certificate.SharedKeys.v39448, maskMove586), (EN.Certificate.SharedKeys.v40634,
       maskMove1353)]⟩,
     ⟨(blockIndex 108), (blockIndex 264), mark108, mark264, template378, [
       (EN.Certificate.SharedKeys.v39450, maskMove586), (EN.Certificate.SharedKeys.v40636,
       maskMove1353)]⟩,
     ⟨(blockIndex 108), (blockIndex 265), mark108, mark265, template378, [
       (EN.Certificate.SharedKeys.v39457, maskMove586), (EN.Certificate.SharedKeys.v40643,
       maskMove1353)]⟩,
     ⟨(blockIndex 108), (blockIndex 266), mark108, mark266, template378, [
       (EN.Certificate.SharedKeys.v39454, maskMove586), (EN.Certificate.SharedKeys.v40640,
       maskMove1353)]⟩,
     ⟨(blockIndex 108), (blockIndex 267), mark108, mark267, template378, [
       (EN.Certificate.SharedKeys.v39455, maskMove586), (EN.Certificate.SharedKeys.v40641,
       maskMove1353)]⟩,
     ⟨(blockIndex 108), (blockIndex 268), mark108, mark268, template378, [
       (EN.Certificate.SharedKeys.v39452, maskMove586), (EN.Certificate.SharedKeys.v40637,
       maskMove1353)]⟩,
     ⟨(blockIndex 108), (blockIndex 269), mark108, mark269, template378, [
       (EN.Certificate.SharedKeys.v39451, maskMove586), (EN.Certificate.SharedKeys.v40629,
       maskMove1355)]⟩,
     ⟨(blockIndex 108), (blockIndex 270), mark108, mark270, template378, [
       (EN.Certificate.SharedKeys.v39453, maskMove586), (EN.Certificate.SharedKeys.v40639,
       maskMove1353)]⟩,
     ⟨(blockIndex 108), (blockIndex 271), mark108, mark271, template379, [
       (EN.Certificate.SharedKeys.v39528, maskMove591), (EN.Certificate.SharedKeys.v40663,
       maskMove1358)]⟩,
     ⟨(blockIndex 108), (blockIndex 272), mark108, mark272, template379, [
       (EN.Certificate.SharedKeys.v39539, maskMove591), (EN.Certificate.SharedKeys.v40671,
       maskMove1358)]⟩,
     ⟨(blockIndex 108), (blockIndex 273), mark108, mark273, template379, [
       (EN.Certificate.SharedKeys.v39541, maskMove591), (EN.Certificate.SharedKeys.v40673,
       maskMove1358)]⟩,
     ⟨(blockIndex 108), (blockIndex 274), mark108, mark274, template379, [
       (EN.Certificate.SharedKeys.v39516, maskMove591), (EN.Certificate.SharedKeys.v40658,
       maskMove1358)]⟩,
     ⟨(blockIndex 108), (blockIndex 275), mark108, mark275, template379, [
       (EN.Certificate.SharedKeys.v39548, maskMove591), (EN.Certificate.SharedKeys.v40680,
       maskMove1358)]⟩,
     ⟨(blockIndex 108), (blockIndex 276), mark108, mark276, template379, [
       (EN.Certificate.SharedKeys.v39545, maskMove591), (EN.Certificate.SharedKeys.v40677,
       maskMove1358)]⟩,
     ⟨(blockIndex 108), (blockIndex 277), mark108, mark277, template379, [
       (EN.Certificate.SharedKeys.v39546, maskMove591), (EN.Certificate.SharedKeys.v40678,
       maskMove1358)]⟩,
     ⟨(blockIndex 108), (blockIndex 278), mark108, mark278, template379, [
       (EN.Certificate.SharedKeys.v39543, maskMove591), (EN.Certificate.SharedKeys.v40674,
       maskMove1358)]⟩,
     ⟨(blockIndex 108), (blockIndex 279), mark108, mark279, template379, [
       (EN.Certificate.SharedKeys.v39542, maskMove591), (EN.Certificate.SharedKeys.v40666,
       maskMove1360)]⟩,
     ⟨(blockIndex 108), (blockIndex 280), mark108, mark280, template379, [
       (EN.Certificate.SharedKeys.v39544, maskMove591), (EN.Certificate.SharedKeys.v40676,
       maskMove1358)]⟩] (by checked_rfl)

end Representatives14976

namespace Representatives15008


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 108), (blockIndex 281), mark108, mark281, template380, [
      (EN.Certificate.SharedKeys.v40005, maskMove602), (EN.Certificate.SharedKeys.v40732,
      maskMove1373)]⟩,
     ⟨(blockIndex 108), (blockIndex 282), mark108, mark282, template380, [
       (EN.Certificate.SharedKeys.v40017, maskMove602), (EN.Certificate.SharedKeys.v40737,
       maskMove1373)]⟩,
     ⟨(blockIndex 108), (blockIndex 283), mark108, mark283, template380, [
       (EN.Certificate.SharedKeys.v40019, maskMove602), (EN.Certificate.SharedKeys.v40739,
       maskMove1373)]⟩,
     ⟨(blockIndex 108), (blockIndex 284), mark108, mark284, template380, [
       (EN.Certificate.SharedKeys.v40025, maskMove602), (EN.Certificate.SharedKeys.v40741,
       maskMove1373)]⟩,
     ⟨(blockIndex 108), (blockIndex 285), mark108, mark285, template380, [
       (EN.Certificate.SharedKeys.v40024, maskMove602), (EN.Certificate.SharedKeys.v40740,
       maskMove1373)]⟩,
     ⟨(blockIndex 108), (blockIndex 286), mark108, mark286, template380, [
       (EN.Certificate.SharedKeys.v40020, maskMove602), (EN.Certificate.SharedKeys.v40698,
       maskMove1373)]⟩,
     ⟨(blockIndex 108), (blockIndex 287), mark108, mark287, template380, [
       (EN.Certificate.SharedKeys.v40027, maskMove602), (EN.Certificate.SharedKeys.v40743,
       maskMove1373)]⟩,
     ⟨(blockIndex 108), (blockIndex 288), mark108, mark288, template380, [
       (EN.Certificate.SharedKeys.v40022, maskMove602), (EN.Certificate.SharedKeys.v40716,
       maskMove1373)]⟩,
     ⟨(blockIndex 108), (blockIndex 289), mark108, mark289, template380, [
       (EN.Certificate.SharedKeys.v40021, maskMove602), (EN.Certificate.SharedKeys.v40707,
       maskMove1373)]⟩,
     ⟨(blockIndex 108), (blockIndex 290), mark108, mark290, template380, [
       (EN.Certificate.SharedKeys.v40023, maskMove602), (EN.Certificate.SharedKeys.v40726,
       maskMove1373)]⟩,
     ⟨(blockIndex 108), (blockIndex 291), mark108, mark291, template381, [
       (EN.Certificate.SharedKeys.v40110, maskMove605), (EN.Certificate.SharedKeys.v40808,
       maskMove1376)]⟩,
     ⟨(blockIndex 108), (blockIndex 292), mark108, mark292, template381, [
       (EN.Certificate.SharedKeys.v40122, maskMove605), (EN.Certificate.SharedKeys.v40813,
       maskMove1376)]⟩,
     ⟨(blockIndex 108), (blockIndex 293), mark108, mark293, template381, [
       (EN.Certificate.SharedKeys.v40124, maskMove605), (EN.Certificate.SharedKeys.v40815,
       maskMove1376)]⟩,
     ⟨(blockIndex 108), (blockIndex 294), mark108, mark294, template381, [
       (EN.Certificate.SharedKeys.v40097, maskMove605), (EN.Certificate.SharedKeys.v40764,
       maskMove1376)]⟩,
     ⟨(blockIndex 108), (blockIndex 295), mark108, mark295, template381, [
       (EN.Certificate.SharedKeys.v40130, maskMove605), (EN.Certificate.SharedKeys.v40817,
       maskMove1376)]⟩,
     ⟨(blockIndex 108), (blockIndex 296), mark108, mark296, template381, [
       (EN.Certificate.SharedKeys.v40129, maskMove605), (EN.Certificate.SharedKeys.v40816,
       maskMove1376)]⟩,
     ⟨(blockIndex 108), (blockIndex 297), mark108, mark297, template381, [
       (EN.Certificate.SharedKeys.v40125, maskMove605), (EN.Certificate.SharedKeys.v40774,
       maskMove1376)]⟩,
     ⟨(blockIndex 108), (blockIndex 298), mark108, mark298, template381, [
       (EN.Certificate.SharedKeys.v40132, maskMove605), (EN.Certificate.SharedKeys.v40819,
       maskMove1376)]⟩,
     ⟨(blockIndex 108), (blockIndex 299), mark108, mark299, template381, [
       (EN.Certificate.SharedKeys.v40127, maskMove605), (EN.Certificate.SharedKeys.v40792,
       maskMove1376)]⟩,
     ⟨(blockIndex 108), (blockIndex 300), mark108, mark300, template381, [
       (EN.Certificate.SharedKeys.v40126, maskMove605), (EN.Certificate.SharedKeys.v40783,
       maskMove1376)]⟩,
     ⟨(blockIndex 108), (blockIndex 301), mark108, mark301, template381, [
       (EN.Certificate.SharedKeys.v40128, maskMove605), (EN.Certificate.SharedKeys.v40802,
       maskMove1376)]⟩,
     ⟨(blockIndex 109), (blockIndex 109), mark109, mark109, template361, [
       (EN.Certificate.SharedKeys.v21055, maskMove230), (EN.Certificate.SharedKeys.v31215,
       maskMove966)]⟩,
     ⟨(blockIndex 109), (blockIndex 110), mark109, mark110, template361, [
       (EN.Certificate.SharedKeys.v21049, maskMove233), (EN.Certificate.SharedKeys.v31198,
       maskMove967)]⟩,
     ⟨(blockIndex 109), (blockIndex 111), mark109, mark111, template361, [
       (EN.Certificate.SharedKeys.v21057, maskMove230), (EN.Certificate.SharedKeys.v31218,
       maskMove966)]⟩,
     ⟨(blockIndex 109), (blockIndex 112), mark109, mark112, template361, [
       (EN.Certificate.SharedKeys.v21056, maskMove230), (EN.Certificate.SharedKeys.v31216,
       maskMove966)]⟩,
     ⟨(blockIndex 109), (blockIndex 113), mark109, mark113, template361, [
       (EN.Certificate.SharedKeys.v21057, maskMove233), (EN.Certificate.SharedKeys.v31217,
       maskMove967)]⟩,
     ⟨(blockIndex 109), (blockIndex 114), mark109, mark114, template361, [
       (EN.Certificate.SharedKeys.v21058, maskMove230), (EN.Certificate.SharedKeys.v31220,
       maskMove966)]⟩,
     ⟨(blockIndex 109), (blockIndex 115), mark109, mark115, template361, [
       (EN.Certificate.SharedKeys.v21058, maskMove233), (EN.Certificate.SharedKeys.v31219,
       maskMove967)]⟩,
     ⟨(blockIndex 109), (blockIndex 126), mark109, mark126, template362, [
       (EN.Certificate.SharedKeys.v27218, maskMove246), (EN.Certificate.SharedKeys.v36973,
       maskMove981)]⟩,
     ⟨(blockIndex 109), (blockIndex 127), mark109, mark127, template362, [
       (EN.Certificate.SharedKeys.v27210, maskMove246), (EN.Certificate.SharedKeys.v36967,
       maskMove979)]⟩,
     ⟨(blockIndex 109), (blockIndex 128), mark109, mark128, template362, [
       (EN.Certificate.SharedKeys.v27221, maskMove246), (EN.Certificate.SharedKeys.v36975,
       maskMove981)]⟩,
     ⟨(blockIndex 109), (blockIndex 129), mark109, mark129, template362, [
       (EN.Certificate.SharedKeys.v27219, maskMove246), (EN.Certificate.SharedKeys.v36974,
       maskMove977)]⟩] (by checked_rfl)

end Representatives15008

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives15040


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 109), (blockIndex 130), mark109, mark130, template362, [
      (EN.Certificate.SharedKeys.v27219, maskMove247), (EN.Certificate.SharedKeys.v36974,
      maskMove981)]⟩,
     ⟨(blockIndex 109), (blockIndex 131), mark109, mark131, template362, [
       (EN.Certificate.SharedKeys.v27222, maskMove247), (EN.Certificate.SharedKeys.v36975,
       maskMove983)]⟩,
     ⟨(blockIndex 109), (blockIndex 132), mark109, mark132, template362, [
       (EN.Certificate.SharedKeys.v27220, maskMove246), (EN.Certificate.SharedKeys.v36974,
       maskMove979)]⟩,
     ⟨(blockIndex 109), (blockIndex 133), mark109, mark133, template363, [
       (EN.Certificate.SharedKeys.v31020, maskMove264), (EN.Certificate.SharedKeys.v38029,
       maskMove997)]⟩,
     ⟨(blockIndex 109), (blockIndex 134), mark109, mark134, template363, [
       (EN.Certificate.SharedKeys.v31031, maskMove264), (EN.Certificate.SharedKeys.v38036,
       maskMove997)]⟩,
     ⟨(blockIndex 109), (blockIndex 135), mark109, mark135, template363, [
       (EN.Certificate.SharedKeys.v31050, maskMove264), (EN.Certificate.SharedKeys.v38043,
       maskMove997)]⟩,
     ⟨(blockIndex 109), (blockIndex 136), mark109, mark136, template363, [
       (EN.Certificate.SharedKeys.v31052, maskMove264), (EN.Certificate.SharedKeys.v38045,
       maskMove997)]⟩,
     ⟨(blockIndex 109), (blockIndex 137), mark109, mark137, template363, [
       (EN.Certificate.SharedKeys.v31051, maskMove264), (EN.Certificate.SharedKeys.v38044,
       maskMove997)]⟩,
     ⟨(blockIndex 109), (blockIndex 138), mark109, mark138, template363, [
       (EN.Certificate.SharedKeys.v31053, maskMove264), (EN.Certificate.SharedKeys.v38044,
       maskMove998)]⟩,
     ⟨(blockIndex 109), (blockIndex 139), mark109, mark139, template363, [
       (EN.Certificate.SharedKeys.v31055, maskMove264), (EN.Certificate.SharedKeys.v38047,
       maskMove997)]⟩,
     ⟨(blockIndex 109), (blockIndex 140), mark109, mark140, template363, [
       (EN.Certificate.SharedKeys.v31058, maskMove264), (EN.Certificate.SharedKeys.v38047,
       maskMove998)]⟩,
     ⟨(blockIndex 109), (blockIndex 141), mark109, mark141, template363, [
       (EN.Certificate.SharedKeys.v31056, maskMove264), (EN.Certificate.SharedKeys.v38046,
       maskMove997)]⟩,
     ⟨(blockIndex 109), (blockIndex 142), mark109, mark142, template364, [
       (EN.Certificate.SharedKeys.v31188, maskMove267), (EN.Certificate.SharedKeys.v38068,
       maskMove1003)]⟩,
     ⟨(blockIndex 109), (blockIndex 143), mark109, mark143, template364, [
       (EN.Certificate.SharedKeys.v31198, maskMove267), (EN.Certificate.SharedKeys.v38077,
       maskMove1003)]⟩,
     ⟨(blockIndex 109), (blockIndex 144), mark109, mark144, template364, [
       (EN.Certificate.SharedKeys.v31215, maskMove267), (EN.Certificate.SharedKeys.v38084,
       maskMove1003)]⟩,
     ⟨(blockIndex 109), (blockIndex 145), mark109, mark145, template364, [
       (EN.Certificate.SharedKeys.v31198, maskMove268), (EN.Certificate.SharedKeys.v38068,
       maskMove1005)]⟩,
     ⟨(blockIndex 109), (blockIndex 146), mark109, mark146, template364, [
       (EN.Certificate.SharedKeys.v31217, maskMove267), (EN.Certificate.SharedKeys.v38087,
       maskMove1003)]⟩,
     ⟨(blockIndex 109), (blockIndex 147), mark109, mark147, template364, [
       (EN.Certificate.SharedKeys.v31216, maskMove267), (EN.Certificate.SharedKeys.v38086,
       maskMove1003)]⟩,
     ⟨(blockIndex 109), (blockIndex 148), mark109, mark148, template364, [
       (EN.Certificate.SharedKeys.v31217, maskMove268), (EN.Certificate.SharedKeys.v38085,
       maskMove1003)]⟩,
     ⟨(blockIndex 109), (blockIndex 149), mark109, mark149, template364, [
       (EN.Certificate.SharedKeys.v31219, maskMove267), (EN.Certificate.SharedKeys.v38088,
       maskMove1003)]⟩,
     ⟨(blockIndex 109), (blockIndex 150), mark109, mark150, template364, [
       (EN.Certificate.SharedKeys.v31221, maskMove267), (EN.Certificate.SharedKeys.v38087,
       maskMove1005)]⟩,
     ⟨(blockIndex 109), (blockIndex 151), mark109, mark151, template364, [
       (EN.Certificate.SharedKeys.v31219, maskMove268), (EN.Certificate.SharedKeys.v38086,
       maskMove1005)]⟩,
     ⟨(blockIndex 109), (blockIndex 152), mark109, mark152, template365, [
       (EN.Certificate.SharedKeys.v09192, maskMove23)]⟩,
     ⟨(blockIndex 109), (blockIndex 153), mark109, mark153, template366, [
       (EN.Certificate.SharedKeys.v34717, maskMove370), (EN.Certificate.SharedKeys.v38497,
       maskMove1123)]⟩,
     ⟨(blockIndex 109), (blockIndex 154), mark109, mark154, template365, [
       (EN.Certificate.SharedKeys.v09231, maskMove23)]⟩,
     ⟨(blockIndex 109), (blockIndex 155), mark109, mark155, template366, [
       (EN.Certificate.SharedKeys.v34724, maskMove370), (EN.Certificate.SharedKeys.v38512,
       maskMove1123)]⟩,
     ⟨(blockIndex 109), (blockIndex 156), mark109, mark156, template365, [
       (EN.Certificate.SharedKeys.v09273, maskMove23)]⟩,
     ⟨(blockIndex 109), (blockIndex 157), mark109, mark157, template366, [
       (EN.Certificate.SharedKeys.v34723, maskMove370), (EN.Certificate.SharedKeys.v38519,
       maskMove1123)]⟩,
     ⟨(blockIndex 109), (blockIndex 158), mark109, mark158, template365, [
       (EN.Certificate.SharedKeys.v09285, maskMove23)]⟩,
     ⟨(blockIndex 109), (blockIndex 159), mark109, mark159, template366, [
       (EN.Certificate.SharedKeys.v34726, maskMove370), (EN.Certificate.SharedKeys.v38523,
       maskMove1123)]⟩,
     ⟨(blockIndex 109), (blockIndex 160), mark109, mark160, template365, [
       (EN.Certificate.SharedKeys.v09279, maskMove23)]⟩,
     ⟨(blockIndex 109), (blockIndex 161), mark109, mark161, template366, [
       (EN.Certificate.SharedKeys.v34725, maskMove370), (EN.Certificate.SharedKeys.v38522,
       maskMove1123)]⟩] (by checked_rfl)

end Representatives15040

namespace Representatives15072


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 109), (blockIndex 162), mark109, mark162, template365, [
      (EN.Certificate.SharedKeys.v09292, maskMove23)]⟩,
     ⟨(blockIndex 109), (blockIndex 163), mark109, mark163, template366, [
       (EN.Certificate.SharedKeys.v34727, maskMove370), (EN.Certificate.SharedKeys.v38524,
       maskMove1123)]⟩,
     ⟨(blockIndex 109), (blockIndex 164), mark109, mark164, template366, [
       (EN.Certificate.SharedKeys.v34728, maskMove370), (EN.Certificate.SharedKeys.v38521,
       maskMove1123)]⟩,
     ⟨(blockIndex 109), (blockIndex 165), mark109, mark165, template367, [
       (EN.Certificate.SharedKeys.v34800, maskMove374), (EN.Certificate.SharedKeys.v38547,
       maskMove1126)]⟩,
     ⟨(blockIndex 109), (blockIndex 166), mark109, mark166, template367, [
       (EN.Certificate.SharedKeys.v34808, maskMove374), (EN.Certificate.SharedKeys.v38566,
       maskMove1126)]⟩,
     ⟨(blockIndex 109), (blockIndex 167), mark109, mark167, template367, [
       (EN.Certificate.SharedKeys.v34806, maskMove374), (EN.Certificate.SharedKeys.v38574,
       maskMove1126)]⟩,
     ⟨(blockIndex 109), (blockIndex 168), mark109, mark168, template367, [
       (EN.Certificate.SharedKeys.v34807, maskMove374), (EN.Certificate.SharedKeys.v38536,
       maskMove1126)]⟩,
     ⟨(blockIndex 109), (blockIndex 169), mark109, mark169, template367, [
       (EN.Certificate.SharedKeys.v34810, maskMove374), (EN.Certificate.SharedKeys.v38579,
       maskMove1126)]⟩,
     ⟨(blockIndex 109), (blockIndex 170), mark109, mark170, template367, [
       (EN.Certificate.SharedKeys.v34809, maskMove374), (EN.Certificate.SharedKeys.v38577,
       maskMove1126)]⟩,
     ⟨(blockIndex 109), (blockIndex 171), mark109, mark171, template367, [
       (EN.Certificate.SharedKeys.v34811, maskMove374), (EN.Certificate.SharedKeys.v38581,
       maskMove1126)]⟩,
     ⟨(blockIndex 109), (blockIndex 172), mark109, mark172, template367, [
       (EN.Certificate.SharedKeys.v34812, maskMove374), (EN.Certificate.SharedKeys.v38576,
       maskMove1126)]⟩,
     ⟨(blockIndex 109), (blockIndex 173), mark109, mark173, template368, [
       (EN.Certificate.SharedKeys.v34965, maskMove383), (EN.Certificate.SharedKeys.v39270,
       maskMove1134)]⟩,
     ⟨(blockIndex 109), (blockIndex 174), mark109, mark174, template368, [
       (EN.Certificate.SharedKeys.v34991, maskMove383), (EN.Certificate.SharedKeys.v39291,
       maskMove1134)]⟩,
     ⟨(blockIndex 109), (blockIndex 175), mark109, mark175, template368, [
       (EN.Certificate.SharedKeys.v34990, maskMove383), (EN.Certificate.SharedKeys.v39300,
       maskMove1134)]⟩,
     ⟨(blockIndex 109), (blockIndex 176), mark109, mark176, template368, [
       (EN.Certificate.SharedKeys.v34984, maskMove383), (EN.Certificate.SharedKeys.v39306,
       maskMove1134)]⟩,
     ⟨(blockIndex 109), (blockIndex 177), mark109, mark177, template368, [
       (EN.Certificate.SharedKeys.v34972, maskMove383), (EN.Certificate.SharedKeys.v39304,
       maskMove1134)]⟩,
     ⟨(blockIndex 109), (blockIndex 178), mark109, mark178, template368, [
       (EN.Certificate.SharedKeys.v34978, maskMove383), (EN.Certificate.SharedKeys.v39301,
       maskMove1134)]⟩,
     ⟨(blockIndex 109), (blockIndex 179), mark109, mark179, template368, [
       (EN.Certificate.SharedKeys.v34992, maskMove383), (EN.Certificate.SharedKeys.v39308,
       maskMove1134)]⟩,
     ⟨(blockIndex 109), (blockIndex 180), mark109, mark180, template368, [
       (EN.Certificate.SharedKeys.v34993, maskMove383), (EN.Certificate.SharedKeys.v39303,
       maskMove1134)]⟩,
     ⟨(blockIndex 109), (blockIndex 181), mark109, mark181, template369, [
       (EN.Certificate.SharedKeys.v35294, maskMove386), (EN.Certificate.SharedKeys.v39361,
       maskMove1137)]⟩,
     ⟨(blockIndex 109), (blockIndex 182), mark109, mark182, template369, [
       (EN.Certificate.SharedKeys.v35310, maskMove386), (EN.Certificate.SharedKeys.v39382,
       maskMove1137)]⟩,
     ⟨(blockIndex 109), (blockIndex 183), mark109, mark183, template369, [
       (EN.Certificate.SharedKeys.v35309, maskMove386), (EN.Certificate.SharedKeys.v39391,
       maskMove1137)]⟩,
     ⟨(blockIndex 109), (blockIndex 184), mark109, mark184, template369, [
       (EN.Certificate.SharedKeys.v35302, maskMove386), (EN.Certificate.SharedKeys.v39349,
       maskMove1137)]⟩,
     ⟨(blockIndex 109), (blockIndex 185), mark109, mark185, template369, [
       (EN.Certificate.SharedKeys.v35313, maskMove386), (EN.Certificate.SharedKeys.v39397,
       maskMove1137)]⟩,
     ⟨(blockIndex 109), (blockIndex 186), mark109, mark186, template369, [
       (EN.Certificate.SharedKeys.v35311, maskMove386), (EN.Certificate.SharedKeys.v39395,
       maskMove1137)]⟩,
     ⟨(blockIndex 109), (blockIndex 187), mark109, mark187, template369, [
       (EN.Certificate.SharedKeys.v35312, maskMove386), (EN.Certificate.SharedKeys.v39392,
       maskMove1137)]⟩,
     ⟨(blockIndex 109), (blockIndex 188), mark109, mark188, template369, [
       (EN.Certificate.SharedKeys.v35314, maskMove386), (EN.Certificate.SharedKeys.v39399,
       maskMove1137)]⟩,
     ⟨(blockIndex 109), (blockIndex 189), mark109, mark189, template369, [
       (EN.Certificate.SharedKeys.v35315, maskMove386), (EN.Certificate.SharedKeys.v39394,
       maskMove1137)]⟩,
     ⟨(blockIndex 109), (blockIndex 190), mark109, mark190, template370, [
       (EN.Certificate.SharedKeys.v38497, maskMove421), (EN.Certificate.SharedKeys.v40367,
       maskMove1160)]⟩,
     ⟨(blockIndex 109), (blockIndex 191), mark109, mark191, template370, [
       (EN.Certificate.SharedKeys.v38507, maskMove421), (EN.Certificate.SharedKeys.v40375,
       maskMove1160)]⟩,
     ⟨(blockIndex 109), (blockIndex 192), mark109, mark192, template370, [
       (EN.Certificate.SharedKeys.v38519, maskMove421), (EN.Certificate.SharedKeys.v40384,
       maskMove1160)]⟩,
     ⟨(blockIndex 109), (blockIndex 193), mark109, mark193, template370, [
       (EN.Certificate.SharedKeys.v38498, maskMove422), (EN.Certificate.SharedKeys.v40388,
       maskMove1160)]⟩] (by checked_rfl)

end Representatives15072

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives15104


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 109), (blockIndex 194), mark109, mark194, template370, [
      (EN.Certificate.SharedKeys.v38522, maskMove421), (EN.Certificate.SharedKeys.v40387,
      maskMove1160)]⟩,
     ⟨(blockIndex 109), (blockIndex 195), mark109, mark195, template370, [
       (EN.Certificate.SharedKeys.v38513, maskMove422), (EN.Certificate.SharedKeys.v40389,
       maskMove1160)]⟩,
     ⟨(blockIndex 109), (blockIndex 196), mark109, mark196, template370, [
       (EN.Certificate.SharedKeys.v38520, maskMove422), (EN.Certificate.SharedKeys.v40385,
       maskMove1160)]⟩,
     ⟨(blockIndex 109), (blockIndex 197), mark109, mark197, template370, [
       (EN.Certificate.SharedKeys.v38521, maskMove421), (EN.Certificate.SharedKeys.v40386,
       maskMove1160)]⟩,
     ⟨(blockIndex 109), (blockIndex 198), mark109, mark198, template371, [
       (EN.Certificate.SharedKeys.v38547, maskMove425), (EN.Certificate.SharedKeys.v40422,
       maskMove1163)]⟩,
     ⟨(blockIndex 109), (blockIndex 199), mark109, mark199, template371, [
       (EN.Certificate.SharedKeys.v38557, maskMove425), (EN.Certificate.SharedKeys.v40430,
       maskMove1163)]⟩,
     ⟨(blockIndex 109), (blockIndex 200), mark109, mark200, template371, [
       (EN.Certificate.SharedKeys.v38574, maskMove425), (EN.Certificate.SharedKeys.v40439,
       maskMove1163)]⟩,
     ⟨(blockIndex 109), (blockIndex 201), mark109, mark201, template371, [
       (EN.Certificate.SharedKeys.v38536, maskMove425), (EN.Certificate.SharedKeys.v40414,
       maskMove1163)]⟩,
     ⟨(blockIndex 109), (blockIndex 202), mark109, mark202, template371, [
       (EN.Certificate.SharedKeys.v38578, maskMove425), (EN.Certificate.SharedKeys.v40443,
       maskMove1163)]⟩,
     ⟨(blockIndex 109), (blockIndex 203), mark109, mark203, template371, [
       (EN.Certificate.SharedKeys.v38577, maskMove425), (EN.Certificate.SharedKeys.v40442,
       maskMove1163)]⟩,
     ⟨(blockIndex 109), (blockIndex 204), mark109, mark204, template371, [
       (EN.Certificate.SharedKeys.v38580, maskMove425), (EN.Certificate.SharedKeys.v40444,
       maskMove1163)]⟩,
     ⟨(blockIndex 109), (blockIndex 205), mark109, mark205, template371, [
       (EN.Certificate.SharedKeys.v38575, maskMove425), (EN.Certificate.SharedKeys.v40440,
       maskMove1163)]⟩,
     ⟨(blockIndex 109), (blockIndex 206), mark109, mark206, template371, [
       (EN.Certificate.SharedKeys.v38576, maskMove425), (EN.Certificate.SharedKeys.v40441,
       maskMove1163)]⟩,
     ⟨(blockIndex 109), (blockIndex 207), mark109, mark207, template372, [
       (EN.Certificate.SharedKeys.v39270, maskMove439), (EN.Certificate.SharedKeys.v40552,
       maskMove1180)]⟩,
     ⟨(blockIndex 109), (blockIndex 208), mark109, mark208, template372, [
       (EN.Certificate.SharedKeys.v39281, maskMove439), (EN.Certificate.SharedKeys.v40561,
       maskMove1180)]⟩,
     ⟨(blockIndex 109), (blockIndex 209), mark109, mark209, template372, [
       (EN.Certificate.SharedKeys.v39300, maskMove439), (EN.Certificate.SharedKeys.v40570,
       maskMove1180)]⟩,
     ⟨(blockIndex 109), (blockIndex 210), mark109, mark210, template372, [
       (EN.Certificate.SharedKeys.v39305, maskMove439), (EN.Certificate.SharedKeys.v40573,
       maskMove1180)]⟩,
     ⟨(blockIndex 109), (blockIndex 211), mark109, mark211, template372, [
       (EN.Certificate.SharedKeys.v39304, maskMove439), (EN.Certificate.SharedKeys.v40572,
       maskMove1180)]⟩,
     ⟨(blockIndex 109), (blockIndex 212), mark109, mark212, template372, [
       (EN.Certificate.SharedKeys.v39301, maskMove439), (EN.Certificate.SharedKeys.v40555,
       maskMove1182)]⟩,
     ⟨(blockIndex 109), (blockIndex 213), mark109, mark213, template372, [
       (EN.Certificate.SharedKeys.v39307, maskMove439), (EN.Certificate.SharedKeys.v40574,
       maskMove1180)]⟩,
     ⟨(blockIndex 109), (blockIndex 214), mark109, mark214, template372, [
       (EN.Certificate.SharedKeys.v39302, maskMove439), (EN.Certificate.SharedKeys.v40564,
       maskMove1182)]⟩,
     ⟨(blockIndex 109), (blockIndex 215), mark109, mark215, template372, [
       (EN.Certificate.SharedKeys.v39303, maskMove439), (EN.Certificate.SharedKeys.v40571,
       maskMove1180)]⟩,
     ⟨(blockIndex 109), (blockIndex 216), mark109, mark216, template373, [
       (EN.Certificate.SharedKeys.v39361, maskMove442), (EN.Certificate.SharedKeys.v40593,
       maskMove1185)]⟩,
     ⟨(blockIndex 109), (blockIndex 217), mark109, mark217, template373, [
       (EN.Certificate.SharedKeys.v39372, maskMove442), (EN.Certificate.SharedKeys.v40602,
       maskMove1185)]⟩,
     ⟨(blockIndex 109), (blockIndex 218), mark109, mark218, template373, [
       (EN.Certificate.SharedKeys.v39391, maskMove442), (EN.Certificate.SharedKeys.v40611,
       maskMove1185)]⟩,
     ⟨(blockIndex 109), (blockIndex 219), mark109, mark219, template373, [
       (EN.Certificate.SharedKeys.v39349, maskMove442), (EN.Certificate.SharedKeys.v40587,
       maskMove1185)]⟩,
     ⟨(blockIndex 109), (blockIndex 220), mark109, mark220, template373, [
       (EN.Certificate.SharedKeys.v39396, maskMove442), (EN.Certificate.SharedKeys.v40614,
       maskMove1185)]⟩,
     ⟨(blockIndex 109), (blockIndex 221), mark109, mark221, template373, [
       (EN.Certificate.SharedKeys.v39395, maskMove442), (EN.Certificate.SharedKeys.v40613,
       maskMove1185)]⟩,
     ⟨(blockIndex 109), (blockIndex 222), mark109, mark222, template373, [
       (EN.Certificate.SharedKeys.v39392, maskMove442), (EN.Certificate.SharedKeys.v40596,
       maskMove1187)]⟩,
     ⟨(blockIndex 109), (blockIndex 223), mark109, mark223, template373, [
       (EN.Certificate.SharedKeys.v39398, maskMove442), (EN.Certificate.SharedKeys.v40615,
       maskMove1185)]⟩,
     ⟨(blockIndex 109), (blockIndex 224), mark109, mark224, template373, [
       (EN.Certificate.SharedKeys.v39393, maskMove442), (EN.Certificate.SharedKeys.v40605,
       maskMove1187)]⟩,
     ⟨(blockIndex 109), (blockIndex 225), mark109, mark225, template373, [
       (EN.Certificate.SharedKeys.v39394, maskMove442), (EN.Certificate.SharedKeys.v40612,
       maskMove1185)]⟩] (by checked_rfl)

end Representatives15104

namespace Representatives15136


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 109), (blockIndex 226), mark109, mark226, template374, [
      (EN.Certificate.SharedKeys.v35195, maskMove539), (EN.Certificate.SharedKeys.v39439,
      maskMove1306)]⟩,
     ⟨(blockIndex 109), (blockIndex 227), mark109, mark227, template374, [
       (EN.Certificate.SharedKeys.v35203, maskMove539), (EN.Certificate.SharedKeys.v39460,
       maskMove1306)]⟩,
     ⟨(blockIndex 109), (blockIndex 228), mark109, mark228, template374, [
       (EN.Certificate.SharedKeys.v35202, maskMove539), (EN.Certificate.SharedKeys.v39469,
       maskMove1306)]⟩,
     ⟨(blockIndex 109), (blockIndex 229), mark109, mark229, template374, [
       (EN.Certificate.SharedKeys.v35206, maskMove539), (EN.Certificate.SharedKeys.v39477,
       maskMove1306)]⟩,
     ⟨(blockIndex 109), (blockIndex 230), mark109, mark230, template374, [
       (EN.Certificate.SharedKeys.v35198, maskMove541), (EN.Certificate.SharedKeys.v39473,
       maskMove1306)]⟩,
     ⟨(blockIndex 109), (blockIndex 231), mark109, mark231, template374, [
       (EN.Certificate.SharedKeys.v35205, maskMove539), (EN.Certificate.SharedKeys.v39475,
       maskMove1306)]⟩,
     ⟨(blockIndex 109), (blockIndex 232), mark109, mark232, template374, [
       (EN.Certificate.SharedKeys.v35204, maskMove539), (EN.Certificate.SharedKeys.v39470,
       maskMove1306)]⟩,
     ⟨(blockIndex 109), (blockIndex 233), mark109, mark233, template374, [
       (EN.Certificate.SharedKeys.v35207, maskMove539), (EN.Certificate.SharedKeys.v39472,
       maskMove1306)]⟩,
     ⟨(blockIndex 109), (blockIndex 234), mark109, mark234, template375, [
       (EN.Certificate.SharedKeys.v35345, maskMove544), (EN.Certificate.SharedKeys.v39530,
       maskMove1309)]⟩,
     ⟨(blockIndex 109), (blockIndex 235), mark109, mark235, template375, [
       (EN.Certificate.SharedKeys.v35361, maskMove544), (EN.Certificate.SharedKeys.v39551,
       maskMove1309)]⟩,
     ⟨(blockIndex 109), (blockIndex 236), mark109, mark236, template375, [
       (EN.Certificate.SharedKeys.v35360, maskMove544), (EN.Certificate.SharedKeys.v39560,
       maskMove1309)]⟩,
     ⟨(blockIndex 109), (blockIndex 237), mark109, mark237, template375, [
       (EN.Certificate.SharedKeys.v35353, maskMove544), (EN.Certificate.SharedKeys.v39518,
       maskMove1309)]⟩,
     ⟨(blockIndex 109), (blockIndex 238), mark109, mark238, template375, [
       (EN.Certificate.SharedKeys.v35365, maskMove544), (EN.Certificate.SharedKeys.v39568,
       maskMove1309)]⟩,
     ⟨(blockIndex 109), (blockIndex 239), mark109, mark239, template375, [
       (EN.Certificate.SharedKeys.v35362, maskMove544), (EN.Certificate.SharedKeys.v39564,
       maskMove1309)]⟩,
     ⟨(blockIndex 109), (blockIndex 240), mark109, mark240, template375, [
       (EN.Certificate.SharedKeys.v35364, maskMove544), (EN.Certificate.SharedKeys.v39566,
       maskMove1309)]⟩,
     ⟨(blockIndex 109), (blockIndex 241), mark109, mark241, template375, [
       (EN.Certificate.SharedKeys.v35363, maskMove544), (EN.Certificate.SharedKeys.v39561,
       maskMove1309)]⟩,
     ⟨(blockIndex 109), (blockIndex 242), mark109, mark242, template375, [
       (EN.Certificate.SharedKeys.v35366, maskMove544), (EN.Certificate.SharedKeys.v39563,
       maskMove1309)]⟩,
     ⟨(blockIndex 109), (blockIndex 243), mark109, mark243, template376, [
       (EN.Certificate.SharedKeys.v35910, maskMove551), (EN.Certificate.SharedKeys.v40007,
       maskMove1316)]⟩,
     ⟨(blockIndex 109), (blockIndex 244), mark109, mark244, template376, [
       (EN.Certificate.SharedKeys.v35919, maskMove551), (EN.Certificate.SharedKeys.v40030,
       maskMove1316)]⟩,
     ⟨(blockIndex 109), (blockIndex 245), mark109, mark245, template376, [
       (EN.Certificate.SharedKeys.v35918, maskMove551), (EN.Certificate.SharedKeys.v40040,
       maskMove1316)]⟩,
     ⟨(blockIndex 109), (blockIndex 246), mark109, mark246, template376, [
       (EN.Certificate.SharedKeys.v35922, maskMove551), (EN.Certificate.SharedKeys.v40047,
       maskMove1316)]⟩,
     ⟨(blockIndex 109), (blockIndex 247), mark109, mark247, template376, [
       (EN.Certificate.SharedKeys.v35920, maskMove551), (EN.Certificate.SharedKeys.v40045,
       maskMove1316)]⟩,
     ⟨(blockIndex 109), (blockIndex 248), mark109, mark248, template376, [
       (EN.Certificate.SharedKeys.v35921, maskMove551), (EN.Certificate.SharedKeys.v40041,
       maskMove1316)]⟩,
     ⟨(blockIndex 109), (blockIndex 249), mark109, mark249, template376, [
       (EN.Certificate.SharedKeys.v35924, maskMove551), (EN.Certificate.SharedKeys.v40049,
       maskMove1316)]⟩,
     ⟨(blockIndex 109), (blockIndex 250), mark109, mark250, template376, [
       (EN.Certificate.SharedKeys.v35923, maskMove551), (EN.Certificate.SharedKeys.v40042,
       maskMove1316)]⟩,
     ⟨(blockIndex 109), (blockIndex 251), mark109, mark251, template376, [
       (EN.Certificate.SharedKeys.v35925, maskMove551), (EN.Certificate.SharedKeys.v40044,
       maskMove1316)]⟩,
     ⟨(blockIndex 109), (blockIndex 252), mark109, mark252, template377, [
       (EN.Certificate.SharedKeys.v36035, maskMove554), (EN.Certificate.SharedKeys.v40112,
       maskMove1318)]⟩,
     ⟨(blockIndex 109), (blockIndex 253), mark109, mark253, template377, [
       (EN.Certificate.SharedKeys.v36053, maskMove554), (EN.Certificate.SharedKeys.v40135,
       maskMove1318)]⟩,
     ⟨(blockIndex 109), (blockIndex 254), mark109, mark254, template377, [
       (EN.Certificate.SharedKeys.v36052, maskMove554), (EN.Certificate.SharedKeys.v40145,
       maskMove1318)]⟩,
     ⟨(blockIndex 109), (blockIndex 255), mark109, mark255, template377, [
       (EN.Certificate.SharedKeys.v36044, maskMove554), (EN.Certificate.SharedKeys.v40099,
       maskMove1318)]⟩,
     ⟨(blockIndex 109), (blockIndex 256), mark109, mark256, template377, [
       (EN.Certificate.SharedKeys.v36056, maskMove554), (EN.Certificate.SharedKeys.v40152,
       maskMove1318)]⟩,
     ⟨(blockIndex 109), (blockIndex 257), mark109, mark257, template377, [
       (EN.Certificate.SharedKeys.v36054, maskMove554), (EN.Certificate.SharedKeys.v40150,
       maskMove1318)]⟩] (by checked_rfl)

end Representatives15136

end EN.Certificate.ReplayFlagActions.Block339
end
end
end

section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives15168


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 109), (blockIndex 258), mark109, mark258, template377, [
      (EN.Certificate.SharedKeys.v36055, maskMove554), (EN.Certificate.SharedKeys.v40146,
      maskMove1318)]⟩,
     ⟨(blockIndex 109), (blockIndex 259), mark109, mark259, template377, [
       (EN.Certificate.SharedKeys.v36058, maskMove554), (EN.Certificate.SharedKeys.v40154,
       maskMove1318)]⟩,
     ⟨(blockIndex 109), (blockIndex 260), mark109, mark260, template377, [
       (EN.Certificate.SharedKeys.v36057, maskMove554), (EN.Certificate.SharedKeys.v40147,
       maskMove1318)]⟩,
     ⟨(blockIndex 109), (blockIndex 261), mark109, mark261, template377, [
       (EN.Certificate.SharedKeys.v36059, maskMove554), (EN.Certificate.SharedKeys.v40149,
       maskMove1318)]⟩,
     ⟨(blockIndex 109), (blockIndex 262), mark109, mark262, template378, [
       (EN.Certificate.SharedKeys.v39439, maskMove586), (EN.Certificate.SharedKeys.v40627,
       maskMove1353)]⟩,
     ⟨(blockIndex 109), (blockIndex 263), mark109, mark263, template378, [
       (EN.Certificate.SharedKeys.v39450, maskMove586), (EN.Certificate.SharedKeys.v40636,
       maskMove1353)]⟩,
     ⟨(blockIndex 109), (blockIndex 264), mark109, mark264, template378, [
       (EN.Certificate.SharedKeys.v39469, maskMove586), (EN.Certificate.SharedKeys.v40645,
       maskMove1353)]⟩,
     ⟨(blockIndex 109), (blockIndex 265), mark109, mark265, template378, [
       (EN.Certificate.SharedKeys.v39476, maskMove586), (EN.Certificate.SharedKeys.v40649,
       maskMove1353)]⟩,
     ⟨(blockIndex 109), (blockIndex 266), mark109, mark266, template378, [
       (EN.Certificate.SharedKeys.v39473, maskMove586), (EN.Certificate.SharedKeys.v40647,
       maskMove1353)]⟩,
     ⟨(blockIndex 109), (blockIndex 267), mark109, mark267, template378, [
       (EN.Certificate.SharedKeys.v39474, maskMove586), (EN.Certificate.SharedKeys.v40648,
       maskMove1353)]⟩,
     ⟨(blockIndex 109), (blockIndex 268), mark109, mark268, template378, [
       (EN.Certificate.SharedKeys.v39471, maskMove586), (EN.Certificate.SharedKeys.v40639,
       maskMove1355)]⟩,
     ⟨(blockIndex 109), (blockIndex 269), mark109, mark269, template378, [
       (EN.Certificate.SharedKeys.v39470, maskMove586), (EN.Certificate.SharedKeys.v40630,
       maskMove1355)]⟩,
     ⟨(blockIndex 109), (blockIndex 270), mark109, mark270, template378, [
       (EN.Certificate.SharedKeys.v39472, maskMove586), (EN.Certificate.SharedKeys.v40646,
       maskMove1353)]⟩,
     ⟨(blockIndex 109), (blockIndex 271), mark109, mark271, template379, [
       (EN.Certificate.SharedKeys.v39530, maskMove591), (EN.Certificate.SharedKeys.v40664,
       maskMove1358)]⟩,
     ⟨(blockIndex 109), (blockIndex 272), mark109, mark272, template379, [
       (EN.Certificate.SharedKeys.v39541, maskMove591), (EN.Certificate.SharedKeys.v40673,
       maskMove1358)]⟩,
     ⟨(blockIndex 109), (blockIndex 273), mark109, mark273, template379, [
       (EN.Certificate.SharedKeys.v39560, maskMove591), (EN.Certificate.SharedKeys.v40682,
       maskMove1358)]⟩,
     ⟨(blockIndex 109), (blockIndex 274), mark109, mark274, template379, [
       (EN.Certificate.SharedKeys.v39518, maskMove591), (EN.Certificate.SharedKeys.v40659,
       maskMove1358)]⟩,
     ⟨(blockIndex 109), (blockIndex 275), mark109, mark275, template379, [
       (EN.Certificate.SharedKeys.v39567, maskMove591), (EN.Certificate.SharedKeys.v40686,
       maskMove1358)]⟩,
     ⟨(blockIndex 109), (blockIndex 276), mark109, mark276, template379, [
       (EN.Certificate.SharedKeys.v39564, maskMove591), (EN.Certificate.SharedKeys.v40684,
       maskMove1358)]⟩,
     ⟨(blockIndex 109), (blockIndex 277), mark109, mark277, template379, [
       (EN.Certificate.SharedKeys.v39565, maskMove591), (EN.Certificate.SharedKeys.v40685,
       maskMove1358)]⟩,
     ⟨(blockIndex 109), (blockIndex 278), mark109, mark278, template379, [
       (EN.Certificate.SharedKeys.v39562, maskMove591), (EN.Certificate.SharedKeys.v40676,
       maskMove1360)]⟩,
     ⟨(blockIndex 109), (blockIndex 279), mark109, mark279, template379, [
       (EN.Certificate.SharedKeys.v39561, maskMove591), (EN.Certificate.SharedKeys.v40667,
       maskMove1360)]⟩,
     ⟨(blockIndex 109), (blockIndex 280), mark109, mark280, template379, [
       (EN.Certificate.SharedKeys.v39563, maskMove591), (EN.Certificate.SharedKeys.v40683,
       maskMove1358)]⟩,
     ⟨(blockIndex 109), (blockIndex 281), mark109, mark281, template380, [
       (EN.Certificate.SharedKeys.v40007, maskMove602), (EN.Certificate.SharedKeys.v40733,
       maskMove1373)]⟩,
     ⟨(blockIndex 109), (blockIndex 282), mark109, mark282, template380, [
       (EN.Certificate.SharedKeys.v40019, maskMove602), (EN.Certificate.SharedKeys.v40739,
       maskMove1373)]⟩,
     ⟨(blockIndex 109), (blockIndex 283), mark109, mark283, template380, [
       (EN.Certificate.SharedKeys.v40040, maskMove602), (EN.Certificate.SharedKeys.v40745,
       maskMove1373)]⟩,
     ⟨(blockIndex 109), (blockIndex 284), mark109, mark284, template380, [
       (EN.Certificate.SharedKeys.v40046, maskMove602), (EN.Certificate.SharedKeys.v40747,
       maskMove1373)]⟩,
     ⟨(blockIndex 109), (blockIndex 285), mark109, mark285, template380, [
       (EN.Certificate.SharedKeys.v40045, maskMove602), (EN.Certificate.SharedKeys.v40746,
       maskMove1373)]⟩,
     ⟨(blockIndex 109), (blockIndex 286), mark109, mark286, template380, [
       (EN.Certificate.SharedKeys.v40041, maskMove602), (EN.Certificate.SharedKeys.v40699,
       maskMove1373)]⟩,
     ⟨(blockIndex 109), (blockIndex 287), mark109, mark287, template380, [
       (EN.Certificate.SharedKeys.v40048, maskMove602), (EN.Certificate.SharedKeys.v40748,
       maskMove1373)]⟩,
     ⟨(blockIndex 109), (blockIndex 288), mark109, mark288, template380, [
       (EN.Certificate.SharedKeys.v40043, maskMove602), (EN.Certificate.SharedKeys.v40718,
       maskMove1373)]⟩,
     ⟨(blockIndex 109), (blockIndex 289), mark109, mark289, template380, [
       (EN.Certificate.SharedKeys.v40042, maskMove602), (EN.Certificate.SharedKeys.v40708,
       maskMove1373)]⟩] (by checked_rfl)

end Representatives15168

namespace Representatives15200


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 109), (blockIndex 290), mark109, mark290, template380, [
      (EN.Certificate.SharedKeys.v40044, maskMove602), (EN.Certificate.SharedKeys.v40727,
      maskMove1373)]⟩,
     ⟨(blockIndex 109), (blockIndex 291), mark109, mark291, template381, [
       (EN.Certificate.SharedKeys.v40112, maskMove605), (EN.Certificate.SharedKeys.v40809,
       maskMove1376)]⟩,
     ⟨(blockIndex 109), (blockIndex 292), mark109, mark292, template381, [
       (EN.Certificate.SharedKeys.v40124, maskMove605), (EN.Certificate.SharedKeys.v40815,
       maskMove1376)]⟩,
     ⟨(blockIndex 109), (blockIndex 293), mark109, mark293, template381, [
       (EN.Certificate.SharedKeys.v40145, maskMove605), (EN.Certificate.SharedKeys.v40821,
       maskMove1376)]⟩,
     ⟨(blockIndex 109), (blockIndex 294), mark109, mark294, template381, [
       (EN.Certificate.SharedKeys.v40099, maskMove605), (EN.Certificate.SharedKeys.v40765,
       maskMove1376)]⟩,
     ⟨(blockIndex 109), (blockIndex 295), mark109, mark295, template381, [
       (EN.Certificate.SharedKeys.v40151, maskMove605), (EN.Certificate.SharedKeys.v40823,
       maskMove1376)]⟩,
     ⟨(blockIndex 109), (blockIndex 296), mark109, mark296, template381, [
       (EN.Certificate.SharedKeys.v40150, maskMove605), (EN.Certificate.SharedKeys.v40822,
       maskMove1376)]⟩,
     ⟨(blockIndex 109), (blockIndex 297), mark109, mark297, template381, [
       (EN.Certificate.SharedKeys.v40146, maskMove605), (EN.Certificate.SharedKeys.v40775,
       maskMove1376)]⟩,
     ⟨(blockIndex 109), (blockIndex 298), mark109, mark298, template381, [
       (EN.Certificate.SharedKeys.v40153, maskMove605), (EN.Certificate.SharedKeys.v40824,
       maskMove1376)]⟩,
     ⟨(blockIndex 109), (blockIndex 299), mark109, mark299, template381, [
       (EN.Certificate.SharedKeys.v40148, maskMove605), (EN.Certificate.SharedKeys.v40794,
       maskMove1376)]⟩,
     ⟨(blockIndex 109), (blockIndex 300), mark109, mark300, template381, [
       (EN.Certificate.SharedKeys.v40147, maskMove605), (EN.Certificate.SharedKeys.v40784,
       maskMove1376)]⟩,
     ⟨(blockIndex 109), (blockIndex 301), mark109, mark301, template381, [
       (EN.Certificate.SharedKeys.v40149, maskMove605), (EN.Certificate.SharedKeys.v40803,
       maskMove1376)]⟩,
     ⟨(blockIndex 110), (blockIndex 110), mark110, mark110, template361, [
       (EN.Certificate.SharedKeys.v21048, maskMove235), (EN.Certificate.SharedKeys.v31196,
       maskMove966)]⟩,
     ⟨(blockIndex 110), (blockIndex 111), mark110, mark111, template361, [
       (EN.Certificate.SharedKeys.v21052, maskMove232), (EN.Certificate.SharedKeys.v31202,
       maskMove966)]⟩,
     ⟨(blockIndex 110), (blockIndex 112), mark110, mark112, template361, [
       (EN.Certificate.SharedKeys.v21050, maskMove232), (EN.Certificate.SharedKeys.v31199,
       maskMove966)]⟩,
     ⟨(blockIndex 110), (blockIndex 113), mark110, mark113, template361, [
       (EN.Certificate.SharedKeys.v21052, maskMove234), (EN.Certificate.SharedKeys.v31201,
       maskMove966)]⟩,
     ⟨(blockIndex 110), (blockIndex 114), mark110, mark114, template361, [
       (EN.Certificate.SharedKeys.v21054, maskMove232), (EN.Certificate.SharedKeys.v31205,
       maskMove966)]⟩,
     ⟨(blockIndex 110), (blockIndex 115), mark110, mark115, template361, [
       (EN.Certificate.SharedKeys.v21054, maskMove234), (EN.Certificate.SharedKeys.v31204,
       maskMove966)]⟩,
     ⟨(blockIndex 110), (blockIndex 127), mark110, mark127, template362, [
       (EN.Certificate.SharedKeys.v27209, maskMove246), (EN.Certificate.SharedKeys.v36966,
       maskMove984)]⟩,
     ⟨(blockIndex 110), (blockIndex 128), mark110, mark128, template362, [
       (EN.Certificate.SharedKeys.v27215, maskMove247), (EN.Certificate.SharedKeys.v36972,
       maskMove982)]⟩,
     ⟨(blockIndex 110), (blockIndex 129), mark110, mark129, template362, [
       (EN.Certificate.SharedKeys.v27212, maskMove247), (EN.Certificate.SharedKeys.v36970,
       maskMove982)]⟩,
     ⟨(blockIndex 110), (blockIndex 130), mark110, mark130, template362, [
       (EN.Certificate.SharedKeys.v27211, maskMove247), (EN.Certificate.SharedKeys.v36969,
       maskMove982)]⟩,
     ⟨(blockIndex 110), (blockIndex 131), mark110, mark131, template362, [
       (EN.Certificate.SharedKeys.v27216, maskMove247), (EN.Certificate.SharedKeys.v36972,
       maskMove984)]⟩,
     ⟨(blockIndex 110), (blockIndex 132), mark110, mark132, template362, [
       (EN.Certificate.SharedKeys.v27214, maskMove247), (EN.Certificate.SharedKeys.v36970,
       maskMove984)]⟩,
     ⟨(blockIndex 110), (blockIndex 133), mark110, mark133, template363, [
       (EN.Certificate.SharedKeys.v31019, maskMove264), (EN.Certificate.SharedKeys.v38028,
       maskMove999)]⟩,
     ⟨(blockIndex 110), (blockIndex 134), mark110, mark134, template363, [
       (EN.Certificate.SharedKeys.v31030, maskMove264), (EN.Certificate.SharedKeys.v38035,
       maskMove997)]⟩,
     ⟨(blockIndex 110), (blockIndex 135), mark110, mark135, template363, [
       (EN.Certificate.SharedKeys.v31041, maskMove264), (EN.Certificate.SharedKeys.v38036,
       maskMove999)]⟩,
     ⟨(blockIndex 110), (blockIndex 136), mark110, mark136, template363, [
       (EN.Certificate.SharedKeys.v31043, maskMove264), (EN.Certificate.SharedKeys.v38039,
       maskMove999)]⟩,
     ⟨(blockIndex 110), (blockIndex 137), mark110, mark137, template363, [
       (EN.Certificate.SharedKeys.v31042, maskMove264), (EN.Certificate.SharedKeys.v38037,
       maskMove999)]⟩,
     ⟨(blockIndex 110), (blockIndex 138), mark110, mark138, template363, [
       (EN.Certificate.SharedKeys.v31044, maskMove264), (EN.Certificate.SharedKeys.v38037,
       maskMove1000)]⟩,
     ⟨(blockIndex 110), (blockIndex 139), mark110, mark139, template363, [
       (EN.Certificate.SharedKeys.v31046, maskMove264), (EN.Certificate.SharedKeys.v38042,
       maskMove999)]⟩,
     ⟨(blockIndex 110), (blockIndex 140), mark110, mark140, template363, [
       (EN.Certificate.SharedKeys.v31049, maskMove264), (EN.Certificate.SharedKeys.v38042,
       maskMove1000)]⟩] (by checked_rfl)

end Representatives15200

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives15232


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 110), (blockIndex 141), mark110, mark141, template363, [
      (EN.Certificate.SharedKeys.v31047, maskMove264), (EN.Certificate.SharedKeys.v38040,
      maskMove999)]⟩,
     ⟨(blockIndex 110), (blockIndex 142), mark110, mark142, template364, [
       (EN.Certificate.SharedKeys.v31187, maskMove267), (EN.Certificate.SharedKeys.v38067,
       maskMove1004)]⟩,
     ⟨(blockIndex 110), (blockIndex 143), mark110, mark143, template364, [
       (EN.Certificate.SharedKeys.v31197, maskMove267), (EN.Certificate.SharedKeys.v38076,
       maskMove1003)]⟩,
     ⟨(blockIndex 110), (blockIndex 144), mark110, mark144, template364, [
       (EN.Certificate.SharedKeys.v31208, maskMove267), (EN.Certificate.SharedKeys.v38077,
       maskMove1004)]⟩,
     ⟨(blockIndex 110), (blockIndex 145), mark110, mark145, template364, [
       (EN.Certificate.SharedKeys.v31197, maskMove268), (EN.Certificate.SharedKeys.v38067,
       maskMove1006)]⟩,
     ⟨(blockIndex 110), (blockIndex 146), mark110, mark146, template364, [
       (EN.Certificate.SharedKeys.v31210, maskMove267), (EN.Certificate.SharedKeys.v38081,
       maskMove1004)]⟩,
     ⟨(blockIndex 110), (blockIndex 147), mark110, mark147, template364, [
       (EN.Certificate.SharedKeys.v31209, maskMove267), (EN.Certificate.SharedKeys.v38079,
       maskMove1004)]⟩,
     ⟨(blockIndex 110), (blockIndex 148), mark110, mark148, template364, [
       (EN.Certificate.SharedKeys.v31210, maskMove268), (EN.Certificate.SharedKeys.v38078,
       maskMove1004)]⟩,
     ⟨(blockIndex 110), (blockIndex 149), mark110, mark149, template364, [
       (EN.Certificate.SharedKeys.v31212, maskMove267), (EN.Certificate.SharedKeys.v38083,
       maskMove1004)]⟩,
     ⟨(blockIndex 110), (blockIndex 150), mark110, mark150, template364, [
       (EN.Certificate.SharedKeys.v31214, maskMove267), (EN.Certificate.SharedKeys.v38081,
       maskMove1006)]⟩,
     ⟨(blockIndex 110), (blockIndex 151), mark110, mark151, template364, [
       (EN.Certificate.SharedKeys.v31212, maskMove268), (EN.Certificate.SharedKeys.v38079,
       maskMove1006)]⟩,
     ⟨(blockIndex 110), (blockIndex 152), mark110, mark152, template365, [
       (EN.Certificate.SharedKeys.v09185, maskMove24)]⟩,
     ⟨(blockIndex 110), (blockIndex 153), mark110, mark153, template366, [
       (EN.Certificate.SharedKeys.v34718, maskMove371), (EN.Certificate.SharedKeys.v38495,
       maskMove1123)]⟩,
     ⟨(blockIndex 110), (blockIndex 154), mark110, mark154, template365, [
       (EN.Certificate.SharedKeys.v09225, maskMove23)]⟩,
     ⟨(blockIndex 110), (blockIndex 155), mark110, mark155, template366, [
       (EN.Certificate.SharedKeys.v34730, maskMove370), (EN.Certificate.SharedKeys.v38506,
       maskMove1123)]⟩,
     ⟨(blockIndex 110), (blockIndex 156), mark110, mark156, template365, [
       (EN.Certificate.SharedKeys.v09231, maskMove24)]⟩,
     ⟨(blockIndex 110), (blockIndex 157), mark110, mark157, template366, [
       (EN.Certificate.SharedKeys.v34724, maskMove371), (EN.Certificate.SharedKeys.v38507,
       maskMove1123)]⟩,
     ⟨(blockIndex 110), (blockIndex 158), mark110, mark158, template365, [
       (EN.Certificate.SharedKeys.v09252, maskMove24)]⟩,
     ⟨(blockIndex 110), (blockIndex 159), mark110, mark159, template366, [
       (EN.Certificate.SharedKeys.v34733, maskMove371), (EN.Certificate.SharedKeys.v38509,
       maskMove1124)]⟩,
     ⟨(blockIndex 110), (blockIndex 160), mark110, mark160, template365, [
       (EN.Certificate.SharedKeys.v09238, maskMove24)]⟩,
     ⟨(blockIndex 110), (blockIndex 161), mark110, mark161, template366, [
       (EN.Certificate.SharedKeys.v34731, maskMove371), (EN.Certificate.SharedKeys.v38509,
       maskMove1123)]⟩,
     ⟨(blockIndex 110), (blockIndex 162), mark110, mark162, template365, [
       (EN.Certificate.SharedKeys.v09266, maskMove24)]⟩,
     ⟨(blockIndex 110), (blockIndex 163), mark110, mark163, template366, [
       (EN.Certificate.SharedKeys.v34735, maskMove371), (EN.Certificate.SharedKeys.v38510,
       maskMove1124)]⟩,
     ⟨(blockIndex 110), (blockIndex 164), mark110, mark164, template366, [
       (EN.Certificate.SharedKeys.v34736, maskMove371), (EN.Certificate.SharedKeys.v38508,
       maskMove1124)]⟩,
     ⟨(blockIndex 110), (blockIndex 165), mark110, mark165, template367, [
       (EN.Certificate.SharedKeys.v34801, maskMove376), (EN.Certificate.SharedKeys.v38545,
       maskMove1126)]⟩,
     ⟨(blockIndex 110), (blockIndex 166), mark110, mark166, template367, [
       (EN.Certificate.SharedKeys.v34814, maskMove374), (EN.Certificate.SharedKeys.v38556,
       maskMove1126)]⟩,
     ⟨(blockIndex 110), (blockIndex 167), mark110, mark167, template367, [
       (EN.Certificate.SharedKeys.v34808, maskMove376), (EN.Certificate.SharedKeys.v38557,
       maskMove1126)]⟩,
     ⟨(blockIndex 110), (blockIndex 168), mark110, mark168, template367, [
       (EN.Certificate.SharedKeys.v34808, maskMove377), (EN.Certificate.SharedKeys.v38534,
       maskMove1126)]⟩,
     ⟨(blockIndex 110), (blockIndex 169), mark110, mark169, template367, [
       (EN.Certificate.SharedKeys.v34817, maskMove376), (EN.Certificate.SharedKeys.v38562,
       maskMove1126)]⟩,
     ⟨(blockIndex 110), (blockIndex 170), mark110, mark170, template367, [
       (EN.Certificate.SharedKeys.v34815, maskMove376), (EN.Certificate.SharedKeys.v38560,
       maskMove1126)]⟩,
     ⟨(blockIndex 110), (blockIndex 171), mark110, mark171, template367, [
       (EN.Certificate.SharedKeys.v34819, maskMove376), (EN.Certificate.SharedKeys.v38564,
       maskMove1126)]⟩,
     ⟨(blockIndex 110), (blockIndex 172), mark110, mark172, template367, [
       (EN.Certificate.SharedKeys.v34820, maskMove376), (EN.Certificate.SharedKeys.v38559,
       maskMove1126)]⟩] (by checked_rfl)

end Representatives15232

namespace Representatives15264


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 110), (blockIndex 173), mark110, mark173, template368, [
      (EN.Certificate.SharedKeys.v34966, maskMove384), (EN.Certificate.SharedKeys.v39268,
      maskMove1134)]⟩,
     ⟨(blockIndex 110), (blockIndex 174), mark110, mark174, template368, [
       (EN.Certificate.SharedKeys.v34995, maskMove383), (EN.Certificate.SharedKeys.v39280,
       maskMove1134)]⟩,
     ⟨(blockIndex 110), (blockIndex 175), mark110, mark175, template368, [
       (EN.Certificate.SharedKeys.v34991, maskMove384), (EN.Certificate.SharedKeys.v39281,
       maskMove1134)]⟩,
     ⟨(blockIndex 110), (blockIndex 176), mark110, mark176, template368, [
       (EN.Certificate.SharedKeys.v34986, maskMove383), (EN.Certificate.SharedKeys.v39287,
       maskMove1134)]⟩,
     ⟨(blockIndex 110), (blockIndex 177), mark110, mark177, template368, [
       (EN.Certificate.SharedKeys.v34973, maskMove384), (EN.Certificate.SharedKeys.v39285,
       maskMove1134)]⟩,
     ⟨(blockIndex 110), (blockIndex 178), mark110, mark178, template368, [
       (EN.Certificate.SharedKeys.v34979, maskMove384), (EN.Certificate.SharedKeys.v39282,
       maskMove1134)]⟩,
     ⟨(blockIndex 110), (blockIndex 179), mark110, mark179, template368, [
       (EN.Certificate.SharedKeys.v34997, maskMove384), (EN.Certificate.SharedKeys.v39289,
       maskMove1134)]⟩,
     ⟨(blockIndex 110), (blockIndex 180), mark110, mark180, template368, [
       (EN.Certificate.SharedKeys.v34998, maskMove384), (EN.Certificate.SharedKeys.v39284,
       maskMove1134)]⟩,
     ⟨(blockIndex 110), (blockIndex 181), mark110, mark181, template369, [
       (EN.Certificate.SharedKeys.v35295, maskMove387), (EN.Certificate.SharedKeys.v39359,
       maskMove1137)]⟩,
     ⟨(blockIndex 110), (blockIndex 182), mark110, mark182, template369, [
       (EN.Certificate.SharedKeys.v35317, maskMove386), (EN.Certificate.SharedKeys.v39371,
       maskMove1137)]⟩,
     ⟨(blockIndex 110), (blockIndex 183), mark110, mark183, template369, [
       (EN.Certificate.SharedKeys.v35310, maskMove387), (EN.Certificate.SharedKeys.v39372,
       maskMove1137)]⟩,
     ⟨(blockIndex 110), (blockIndex 184), mark110, mark184, template369, [
       (EN.Certificate.SharedKeys.v35303, maskMove387), (EN.Certificate.SharedKeys.v39347,
       maskMove1137)]⟩,
     ⟨(blockIndex 110), (blockIndex 185), mark110, mark185, template369, [
       (EN.Certificate.SharedKeys.v35321, maskMove387), (EN.Certificate.SharedKeys.v39378,
       maskMove1137)]⟩,
     ⟨(blockIndex 110), (blockIndex 186), mark110, mark186, template369, [
       (EN.Certificate.SharedKeys.v35318, maskMove387), (EN.Certificate.SharedKeys.v39376,
       maskMove1137)]⟩,
     ⟨(blockIndex 110), (blockIndex 187), mark110, mark187, template369, [
       (EN.Certificate.SharedKeys.v35319, maskMove387), (EN.Certificate.SharedKeys.v39373,
       maskMove1137)]⟩,
     ⟨(blockIndex 110), (blockIndex 188), mark110, mark188, template369, [
       (EN.Certificate.SharedKeys.v35323, maskMove387), (EN.Certificate.SharedKeys.v39380,
       maskMove1137)]⟩,
     ⟨(blockIndex 110), (blockIndex 189), mark110, mark189, template369, [
       (EN.Certificate.SharedKeys.v35324, maskMove387), (EN.Certificate.SharedKeys.v39375,
       maskMove1137)]⟩,
     ⟨(blockIndex 110), (blockIndex 190), mark110, mark190, template370, [
       (EN.Certificate.SharedKeys.v38496, maskMove421), (EN.Certificate.SharedKeys.v40366,
       maskMove1161)]⟩,
     ⟨(blockIndex 110), (blockIndex 191), mark110, mark191, template370, [
       (EN.Certificate.SharedKeys.v38506, maskMove421), (EN.Certificate.SharedKeys.v40374,
       maskMove1160)]⟩,
     ⟨(blockIndex 110), (blockIndex 192), mark110, mark192, template370, [
       (EN.Certificate.SharedKeys.v38512, maskMove421), (EN.Certificate.SharedKeys.v40375,
       maskMove1161)]⟩,
     ⟨(blockIndex 110), (blockIndex 193), mark110, mark193, template370, [
       (EN.Certificate.SharedKeys.v38503, maskMove422), (EN.Certificate.SharedKeys.v40381,
       maskMove1161)]⟩,
     ⟨(blockIndex 110), (blockIndex 194), mark110, mark194, template370, [
       (EN.Certificate.SharedKeys.v38515, maskMove421), (EN.Certificate.SharedKeys.v40379,
       maskMove1161)]⟩,
     ⟨(blockIndex 110), (blockIndex 195), mark110, mark195, template370, [
       (EN.Certificate.SharedKeys.v38517, maskMove422), (EN.Certificate.SharedKeys.v40383,
       maskMove1161)]⟩,
     ⟨(blockIndex 110), (blockIndex 196), mark110, mark196, template370, [
       (EN.Certificate.SharedKeys.v38513, maskMove421), (EN.Certificate.SharedKeys.v40377,
       maskMove1161)]⟩,
     ⟨(blockIndex 110), (blockIndex 197), mark110, mark197, template370, [
       (EN.Certificate.SharedKeys.v38514, maskMove421), (EN.Certificate.SharedKeys.v40378,
       maskMove1161)]⟩,
     ⟨(blockIndex 110), (blockIndex 198), mark110, mark198, template371, [
       (EN.Certificate.SharedKeys.v38546, maskMove425), (EN.Certificate.SharedKeys.v40421,
       maskMove1164)]⟩,
     ⟨(blockIndex 110), (blockIndex 199), mark110, mark199, template371, [
       (EN.Certificate.SharedKeys.v38556, maskMove425), (EN.Certificate.SharedKeys.v40429,
       maskMove1163)]⟩,
     ⟨(blockIndex 110), (blockIndex 200), mark110, mark200, template371, [
       (EN.Certificate.SharedKeys.v38566, maskMove425), (EN.Certificate.SharedKeys.v40430,
       maskMove1164)]⟩,
     ⟨(blockIndex 110), (blockIndex 201), mark110, mark201, template371, [
       (EN.Certificate.SharedKeys.v38535, maskMove425), (EN.Certificate.SharedKeys.v40413,
       maskMove1164)]⟩,
     ⟨(blockIndex 110), (blockIndex 202), mark110, mark202, template371, [
       (EN.Certificate.SharedKeys.v38570, maskMove425), (EN.Certificate.SharedKeys.v40436,
       maskMove1164)]⟩,
     ⟨(blockIndex 110), (blockIndex 203), mark110, mark203, template371, [
       (EN.Certificate.SharedKeys.v38569, maskMove425), (EN.Certificate.SharedKeys.v40434,
       maskMove1164)]⟩,
     ⟨(blockIndex 110), (blockIndex 204), mark110, mark204, template371, [
       (EN.Certificate.SharedKeys.v38572, maskMove425), (EN.Certificate.SharedKeys.v40438,
       maskMove1164)]⟩] (by checked_rfl)

end Representatives15264

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives15296


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 110), (blockIndex 205), mark110, mark205, template371, [
      (EN.Certificate.SharedKeys.v38567, maskMove425), (EN.Certificate.SharedKeys.v40432,
      maskMove1164)]⟩,
     ⟨(blockIndex 110), (blockIndex 206), mark110, mark206, template371, [
       (EN.Certificate.SharedKeys.v38568, maskMove425), (EN.Certificate.SharedKeys.v40433,
       maskMove1164)]⟩,
     ⟨(blockIndex 110), (blockIndex 207), mark110, mark207, template372, [
       (EN.Certificate.SharedKeys.v39269, maskMove439), (EN.Certificate.SharedKeys.v40551,
       maskMove1181)]⟩,
     ⟨(blockIndex 110), (blockIndex 208), mark110, mark208, template372, [
       (EN.Certificate.SharedKeys.v39280, maskMove439), (EN.Certificate.SharedKeys.v40560,
       maskMove1180)]⟩,
     ⟨(blockIndex 110), (blockIndex 209), mark110, mark209, template372, [
       (EN.Certificate.SharedKeys.v39291, maskMove439), (EN.Certificate.SharedKeys.v40561,
       maskMove1181)]⟩,
     ⟨(blockIndex 110), (blockIndex 210), mark110, mark210, template372, [
       (EN.Certificate.SharedKeys.v39296, maskMove439), (EN.Certificate.SharedKeys.v40567,
       maskMove1181)]⟩,
     ⟨(blockIndex 110), (blockIndex 211), mark110, mark211, template372, [
       (EN.Certificate.SharedKeys.v39295, maskMove439), (EN.Certificate.SharedKeys.v40565,
       maskMove1181)]⟩,
     ⟨(blockIndex 110), (blockIndex 212), mark110, mark212, template372, [
       (EN.Certificate.SharedKeys.v39292, maskMove439), (EN.Certificate.SharedKeys.v40554,
       maskMove1183)]⟩,
     ⟨(blockIndex 110), (blockIndex 213), mark110, mark213, template372, [
       (EN.Certificate.SharedKeys.v39298, maskMove439), (EN.Certificate.SharedKeys.v40569,
       maskMove1181)]⟩,
     ⟨(blockIndex 110), (blockIndex 214), mark110, mark214, template372, [
       (EN.Certificate.SharedKeys.v39293, maskMove439), (EN.Certificate.SharedKeys.v40563,
       maskMove1181)]⟩,
     ⟨(blockIndex 110), (blockIndex 215), mark110, mark215, template372, [
       (EN.Certificate.SharedKeys.v39294, maskMove439), (EN.Certificate.SharedKeys.v40564,
       maskMove1181)]⟩,
     ⟨(blockIndex 110), (blockIndex 216), mark110, mark216, template373, [
       (EN.Certificate.SharedKeys.v39360, maskMove442), (EN.Certificate.SharedKeys.v40592,
       maskMove1186)]⟩,
     ⟨(blockIndex 110), (blockIndex 217), mark110, mark217, template373, [
       (EN.Certificate.SharedKeys.v39371, maskMove442), (EN.Certificate.SharedKeys.v40601,
       maskMove1185)]⟩,
     ⟨(blockIndex 110), (blockIndex 218), mark110, mark218, template373, [
       (EN.Certificate.SharedKeys.v39382, maskMove442), (EN.Certificate.SharedKeys.v40602,
       maskMove1186)]⟩,
     ⟨(blockIndex 110), (blockIndex 219), mark110, mark219, template373, [
       (EN.Certificate.SharedKeys.v39348, maskMove442), (EN.Certificate.SharedKeys.v40586,
       maskMove1186)]⟩,
     ⟨(blockIndex 110), (blockIndex 220), mark110, mark220, template373, [
       (EN.Certificate.SharedKeys.v39387, maskMove442), (EN.Certificate.SharedKeys.v40608,
       maskMove1186)]⟩,
     ⟨(blockIndex 110), (blockIndex 221), mark110, mark221, template373, [
       (EN.Certificate.SharedKeys.v39386, maskMove442), (EN.Certificate.SharedKeys.v40606,
       maskMove1186)]⟩,
     ⟨(blockIndex 110), (blockIndex 222), mark110, mark222, template373, [
       (EN.Certificate.SharedKeys.v39383, maskMove442), (EN.Certificate.SharedKeys.v40595,
       maskMove1188)]⟩,
     ⟨(blockIndex 110), (blockIndex 223), mark110, mark223, template373, [
       (EN.Certificate.SharedKeys.v39389, maskMove442), (EN.Certificate.SharedKeys.v40610,
       maskMove1186)]⟩,
     ⟨(blockIndex 110), (blockIndex 224), mark110, mark224, template373, [
       (EN.Certificate.SharedKeys.v39384, maskMove442), (EN.Certificate.SharedKeys.v40604,
       maskMove1186)]⟩,
     ⟨(blockIndex 110), (blockIndex 225), mark110, mark225, template373, [
       (EN.Certificate.SharedKeys.v39385, maskMove442), (EN.Certificate.SharedKeys.v40605,
       maskMove1186)]⟩,
     ⟨(blockIndex 110), (blockIndex 226), mark110, mark226, template374, [
       (EN.Certificate.SharedKeys.v35196, maskMove540), (EN.Certificate.SharedKeys.v39437,
       maskMove1306)]⟩,
     ⟨(blockIndex 110), (blockIndex 227), mark110, mark227, template374, [
       (EN.Certificate.SharedKeys.v35209, maskMove539), (EN.Certificate.SharedKeys.v39449,
       maskMove1306)]⟩,
     ⟨(blockIndex 110), (blockIndex 228), mark110, mark228, template374, [
       (EN.Certificate.SharedKeys.v35203, maskMove540), (EN.Certificate.SharedKeys.v39450,
       maskMove1306)]⟩,
     ⟨(blockIndex 110), (blockIndex 229), mark110, mark229, template374, [
       (EN.Certificate.SharedKeys.v35213, maskMove540), (EN.Certificate.SharedKeys.v39458,
       maskMove1306)]⟩,
     ⟨(blockIndex 110), (blockIndex 230), mark110, mark230, template374, [
       (EN.Certificate.SharedKeys.v35199, maskMove542), (EN.Certificate.SharedKeys.v39454,
       maskMove1306)]⟩,
     ⟨(blockIndex 110), (blockIndex 231), mark110, mark231, template374, [
       (EN.Certificate.SharedKeys.v35211, maskMove540), (EN.Certificate.SharedKeys.v39456,
       maskMove1306)]⟩,
     ⟨(blockIndex 110), (blockIndex 232), mark110, mark232, template374, [
       (EN.Certificate.SharedKeys.v35205, maskMove542), (EN.Certificate.SharedKeys.v39451,
       maskMove1306)]⟩,
     ⟨(blockIndex 110), (blockIndex 233), mark110, mark233, template374, [
       (EN.Certificate.SharedKeys.v35214, maskMove540), (EN.Certificate.SharedKeys.v39453,
       maskMove1306)]⟩,
     ⟨(blockIndex 110), (blockIndex 234), mark110, mark234, template375, [
       (EN.Certificate.SharedKeys.v35346, maskMove545), (EN.Certificate.SharedKeys.v39528,
       maskMove1309)]⟩,
     ⟨(blockIndex 110), (blockIndex 235), mark110, mark235, template375, [
       (EN.Certificate.SharedKeys.v35368, maskMove544), (EN.Certificate.SharedKeys.v39540,
       maskMove1309)]⟩,
     ⟨(blockIndex 110), (blockIndex 236), mark110, mark236, template375, [
       (EN.Certificate.SharedKeys.v35361, maskMove545), (EN.Certificate.SharedKeys.v39541,
       maskMove1309)]⟩] (by checked_rfl)

end Representatives15296

namespace Representatives15328


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 110), (blockIndex 237), mark110, mark237, template375, [
      (EN.Certificate.SharedKeys.v35354, maskMove545), (EN.Certificate.SharedKeys.v39516,
      maskMove1309)]⟩,
     ⟨(blockIndex 110), (blockIndex 238), mark110, mark238, template375, [
       (EN.Certificate.SharedKeys.v35374, maskMove545), (EN.Certificate.SharedKeys.v39549,
       maskMove1309)]⟩,
     ⟨(blockIndex 110), (blockIndex 239), mark110, mark239, template375, [
       (EN.Certificate.SharedKeys.v35369, maskMove545), (EN.Certificate.SharedKeys.v39545,
       maskMove1309)]⟩,
     ⟨(blockIndex 110), (blockIndex 240), mark110, mark240, template375, [
       (EN.Certificate.SharedKeys.v35372, maskMove545), (EN.Certificate.SharedKeys.v39547,
       maskMove1309)]⟩,
     ⟨(blockIndex 110), (blockIndex 241), mark110, mark241, template375, [
       (EN.Certificate.SharedKeys.v35370, maskMove545), (EN.Certificate.SharedKeys.v39542,
       maskMove1309)]⟩,
     ⟨(blockIndex 110), (blockIndex 242), mark110, mark242, template375, [
       (EN.Certificate.SharedKeys.v35375, maskMove545), (EN.Certificate.SharedKeys.v39544,
       maskMove1309)]⟩,
     ⟨(blockIndex 110), (blockIndex 243), mark110, mark243, template376, [
       (EN.Certificate.SharedKeys.v35911, maskMove552), (EN.Certificate.SharedKeys.v40005,
       maskMove1316)]⟩,
     ⟨(blockIndex 110), (blockIndex 244), mark110, mark244, template376, [
       (EN.Certificate.SharedKeys.v35927, maskMove551), (EN.Certificate.SharedKeys.v40018,
       maskMove1316)]⟩,
     ⟨(blockIndex 110), (blockIndex 245), mark110, mark245, template376, [
       (EN.Certificate.SharedKeys.v35919, maskMove552), (EN.Certificate.SharedKeys.v40019,
       maskMove1316)]⟩,
     ⟨(blockIndex 110), (blockIndex 246), mark110, mark246, template376, [
       (EN.Certificate.SharedKeys.v35931, maskMove552), (EN.Certificate.SharedKeys.v40026,
       maskMove1316)]⟩,
     ⟨(blockIndex 110), (blockIndex 247), mark110, mark247, template376, [
       (EN.Certificate.SharedKeys.v35928, maskMove552), (EN.Certificate.SharedKeys.v40024,
       maskMove1316)]⟩,
     ⟨(blockIndex 110), (blockIndex 248), mark110, mark248, template376, [
       (EN.Certificate.SharedKeys.v35929, maskMove552), (EN.Certificate.SharedKeys.v40020,
       maskMove1316)]⟩,
     ⟨(blockIndex 110), (blockIndex 249), mark110, mark249, template376, [
       (EN.Certificate.SharedKeys.v35934, maskMove552), (EN.Certificate.SharedKeys.v40028,
       maskMove1316)]⟩,
     ⟨(blockIndex 110), (blockIndex 250), mark110, mark250, template376, [
       (EN.Certificate.SharedKeys.v35932, maskMove552), (EN.Certificate.SharedKeys.v40021,
       maskMove1316)]⟩,
     ⟨(blockIndex 110), (blockIndex 251), mark110, mark251, template376, [
       (EN.Certificate.SharedKeys.v35935, maskMove552), (EN.Certificate.SharedKeys.v40023,
       maskMove1316)]⟩,
     ⟨(blockIndex 110), (blockIndex 252), mark110, mark252, template377, [
       (EN.Certificate.SharedKeys.v36036, maskMove555), (EN.Certificate.SharedKeys.v40110,
       maskMove1318)]⟩,
     ⟨(blockIndex 110), (blockIndex 253), mark110, mark253, template377, [
       (EN.Certificate.SharedKeys.v36061, maskMove554), (EN.Certificate.SharedKeys.v40123,
       maskMove1318)]⟩,
     ⟨(blockIndex 110), (blockIndex 254), mark110, mark254, template377, [
       (EN.Certificate.SharedKeys.v36053, maskMove555), (EN.Certificate.SharedKeys.v40124,
       maskMove1318)]⟩,
     ⟨(blockIndex 110), (blockIndex 255), mark110, mark255, template377, [
       (EN.Certificate.SharedKeys.v36045, maskMove555), (EN.Certificate.SharedKeys.v40097,
       maskMove1318)]⟩,
     ⟨(blockIndex 110), (blockIndex 256), mark110, mark256, template377, [
       (EN.Certificate.SharedKeys.v36065, maskMove555), (EN.Certificate.SharedKeys.v40131,
       maskMove1318)]⟩,
     ⟨(blockIndex 110), (blockIndex 257), mark110, mark257, template377, [
       (EN.Certificate.SharedKeys.v36062, maskMove555), (EN.Certificate.SharedKeys.v40129,
       maskMove1318)]⟩,
     ⟨(blockIndex 110), (blockIndex 258), mark110, mark258, template377, [
       (EN.Certificate.SharedKeys.v36063, maskMove555), (EN.Certificate.SharedKeys.v40125,
       maskMove1318)]⟩,
     ⟨(blockIndex 110), (blockIndex 259), mark110, mark259, template377, [
       (EN.Certificate.SharedKeys.v36068, maskMove555), (EN.Certificate.SharedKeys.v40133,
       maskMove1318)]⟩,
     ⟨(blockIndex 110), (blockIndex 260), mark110, mark260, template377, [
       (EN.Certificate.SharedKeys.v36066, maskMove555), (EN.Certificate.SharedKeys.v40126,
       maskMove1318)]⟩,
     ⟨(blockIndex 110), (blockIndex 261), mark110, mark261, template377, [
       (EN.Certificate.SharedKeys.v36069, maskMove555), (EN.Certificate.SharedKeys.v40128,
       maskMove1318)]⟩,
     ⟨(blockIndex 110), (blockIndex 262), mark110, mark262, template378, [
       (EN.Certificate.SharedKeys.v39438, maskMove586), (EN.Certificate.SharedKeys.v40626,
       maskMove1354)]⟩,
     ⟨(blockIndex 110), (blockIndex 263), mark110, mark263, template378, [
       (EN.Certificate.SharedKeys.v39449, maskMove586), (EN.Certificate.SharedKeys.v40635,
       maskMove1353)]⟩,
     ⟨(blockIndex 110), (blockIndex 264), mark110, mark264, template378, [
       (EN.Certificate.SharedKeys.v39460, maskMove586), (EN.Certificate.SharedKeys.v40636,
       maskMove1354)]⟩,
     ⟨(blockIndex 110), (blockIndex 265), mark110, mark265, template378, [
       (EN.Certificate.SharedKeys.v39467, maskMove586), (EN.Certificate.SharedKeys.v40644,
       maskMove1354)]⟩,
     ⟨(blockIndex 110), (blockIndex 266), mark110, mark266, template378, [
       (EN.Certificate.SharedKeys.v39464, maskMove586), (EN.Certificate.SharedKeys.v40640,
       maskMove1354)]⟩,
     ⟨(blockIndex 110), (blockIndex 267), mark110, mark267, template378, [
       (EN.Certificate.SharedKeys.v39465, maskMove586), (EN.Certificate.SharedKeys.v40642,
       maskMove1354)]⟩,
     ⟨(blockIndex 110), (blockIndex 268), mark110, mark268, template378, [
       (EN.Certificate.SharedKeys.v39462, maskMove586), (EN.Certificate.SharedKeys.v40638,
       maskMove1354)]⟩] (by checked_rfl)

end Representatives15328

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives1536


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0001

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0003

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 7), (blockIndex 287), mark7, mark287, template107, [
      (EN.Certificate.SharedKeys.v23338, maskMove504), (EN.Certificate.SharedKeys.v24044,
      maskMove1267)]⟩,
     ⟨(blockIndex 7), (blockIndex 288), mark7, mark288, template107, [
       (EN.Certificate.SharedKeys.v23333, maskMove504), (EN.Certificate.SharedKeys.v24021,
       maskMove1269)]⟩,
     ⟨(blockIndex 7), (blockIndex 289), mark7, mark289, template107, [
       (EN.Certificate.SharedKeys.v23334, maskMove504), (EN.Certificate.SharedKeys.v24028,
       maskMove1267)]⟩,
     ⟨(blockIndex 7), (blockIndex 290), mark7, mark290, template107, [
       (EN.Certificate.SharedKeys.v23335, maskMove504), (EN.Certificate.SharedKeys.v24034,
       maskMove1267)]⟩,
     ⟨(blockIndex 7), (blockIndex 291), mark7, mark291, template108, [
       (EN.Certificate.SharedKeys.v23379, maskMove506), (EN.Certificate.SharedKeys.v24084,
       maskMove1270)]⟩,
     ⟨(blockIndex 7), (blockIndex 292), mark7, mark292, template108, [
       (EN.Certificate.SharedKeys.v23380, maskMove506), (EN.Certificate.SharedKeys.v24085,
       maskMove1270)]⟩,
     ⟨(blockIndex 7), (blockIndex 293), mark7, mark293, template108, [
       (EN.Certificate.SharedKeys.v23381, maskMove506), (EN.Certificate.SharedKeys.v24086,
       maskMove1270)]⟩,
     ⟨(blockIndex 7), (blockIndex 294), mark7, mark294, template108, [
       (EN.Certificate.SharedKeys.v23371, maskMove506), (EN.Certificate.SharedKeys.v24057,
       maskMove1270)]⟩,
     ⟨(blockIndex 7), (blockIndex 295), mark7, mark295, template108, [
       (EN.Certificate.SharedKeys.v23387, maskMove506), (EN.Certificate.SharedKeys.v24087,
       maskMove1270)]⟩,
     ⟨(blockIndex 7), (blockIndex 296), mark7, mark296, template108, [
       (EN.Certificate.SharedKeys.v23388, maskMove506), (EN.Certificate.SharedKeys.v24088,
       maskMove1270)]⟩,
     ⟨(blockIndex 7), (blockIndex 297), mark7, mark297, template108, [
       (EN.Certificate.SharedKeys.v23383, maskMove506), (EN.Certificate.SharedKeys.v24065,
       maskMove1270)]⟩,
     ⟨(blockIndex 7), (blockIndex 298), mark7, mark298, template108, [
       (EN.Certificate.SharedKeys.v23389, maskMove506), (EN.Certificate.SharedKeys.v24089,
       maskMove1270)]⟩,
     ⟨(blockIndex 7), (blockIndex 299), mark7, mark299, template108, [
       (EN.Certificate.SharedKeys.v23384, maskMove506), (EN.Certificate.SharedKeys.v24066,
       maskMove1272)]⟩,
     ⟨(blockIndex 7), (blockIndex 300), mark7, mark300, template108, [
       (EN.Certificate.SharedKeys.v23385, maskMove506), (EN.Certificate.SharedKeys.v24073,
       maskMove1270)]⟩,
     ⟨(blockIndex 7), (blockIndex 301), mark7, mark301, template108, [
       (EN.Certificate.SharedKeys.v23386, maskMove506), (EN.Certificate.SharedKeys.v24079,
       maskMove1270)]⟩,
     ⟨(blockIndex 10), (blockIndex 10), mark10, mark10, template37, [
       (EN.Certificate.SharedKeys.v02164, maskMove0)]⟩,
     ⟨(blockIndex 10), (blockIndex 11), mark10, mark11, template38, [
       (EN.Certificate.SharedKeys.v04601, maskMove2)]⟩,
     ⟨(blockIndex 10), (blockIndex 12), mark10, mark12, template38, [
       (EN.Certificate.SharedKeys.v04606, maskMove2)]⟩,
     ⟨(blockIndex 10), (blockIndex 13), mark10, mark13, template37, [
       (EN.Certificate.SharedKeys.v02180, maskMove0)]⟩,
     ⟨(blockIndex 10), (blockIndex 14), mark10, mark14, template38, [
       (EN.Certificate.SharedKeys.v04612, maskMove2)]⟩,
     ⟨(blockIndex 10), (blockIndex 15), mark10, mark15, template37, [
       (EN.Certificate.SharedKeys.v02201, maskMove0)]⟩,
     ⟨(blockIndex 10), (blockIndex 16), mark10, mark16, template38, [
       (EN.Certificate.SharedKeys.v04619, maskMove2)]⟩,
     ⟨(blockIndex 10), (blockIndex 19), mark10, mark19, template39, [
       (EN.Certificate.SharedKeys.v02084, maskMove0)]⟩,
     ⟨(blockIndex 10), (blockIndex 20), mark10, mark20, template40, [
       (EN.Certificate.SharedKeys.v05253, maskMove6)]⟩,
     ⟨(blockIndex 10), (blockIndex 21), mark10, mark21, template39, [
       (EN.Certificate.SharedKeys.v02083, maskMove1)]⟩,
     ⟨(blockIndex 10), (blockIndex 22), mark10, mark22, template40, [
       (EN.Certificate.SharedKeys.v05379, maskMove6)]⟩,
     ⟨(blockIndex 10), (blockIndex 23), mark10, mark23, template39, [
       (EN.Certificate.SharedKeys.v02163, maskMove1)]⟩,
     ⟨(blockIndex 10), (blockIndex 24), mark10, mark24, template40, [
       (EN.Certificate.SharedKeys.v05393, maskMove6)]⟩,
     ⟨(blockIndex 10), (blockIndex 25), mark10, mark25, template39, [
       (EN.Certificate.SharedKeys.v02179, maskMove1)]⟩,
     ⟨(blockIndex 10), (blockIndex 26), mark10, mark26, template40, [
       (EN.Certificate.SharedKeys.v05295, maskMove6)]⟩,
     ⟨(blockIndex 10), (blockIndex 27), mark10, mark27, template39, [
       (EN.Certificate.SharedKeys.v02200, maskMove0)]⟩,
     ⟨(blockIndex 10), (blockIndex 28), mark10, mark28, template40, [
       (EN.Certificate.SharedKeys.v05330, maskMove6)]⟩] (by checked_rfl)

end Representatives1536

namespace Representatives1568


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0001

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 10), (blockIndex 29), mark10, mark29, template40, [
      (EN.Certificate.SharedKeys.v05358, maskMove6)]⟩,
     ⟨(blockIndex 10), (blockIndex 30), mark10, mark30, template39, [
       (EN.Certificate.SharedKeys.v02199, maskMove1)]⟩,
     ⟨(blockIndex 10), (blockIndex 31), mark10, mark31, template40, [
       (EN.Certificate.SharedKeys.v05400, maskMove6)]⟩,
     ⟨(blockIndex 10), (blockIndex 32), mark10, mark32, template41, [
       (EN.Certificate.SharedKeys.v06430, maskMove7)]⟩,
     ⟨(blockIndex 10), (blockIndex 33), mark10, mark33, template41, [
       (EN.Certificate.SharedKeys.v06479, maskMove7)]⟩,
     ⟨(blockIndex 10), (blockIndex 34), mark10, mark34, template41, [
       (EN.Certificate.SharedKeys.v06556, maskMove7)]⟩,
     ⟨(blockIndex 10), (blockIndex 35), mark10, mark35, template41, [
       (EN.Certificate.SharedKeys.v06521, maskMove7)]⟩,
     ⟨(blockIndex 10), (blockIndex 36), mark10, mark36, template41, [
       (EN.Certificate.SharedKeys.v06563, maskMove7)]⟩,
     ⟨(blockIndex 10), (blockIndex 37), mark10, mark37, template41, [
       (EN.Certificate.SharedKeys.v06570, maskMove7)]⟩,
     ⟨(blockIndex 10), (blockIndex 38), mark10, mark38, template41, [
       (EN.Certificate.SharedKeys.v06577, maskMove7)]⟩,
     ⟨(blockIndex 10), (blockIndex 39), mark10, mark39, template41, [
       (EN.Certificate.SharedKeys.v06584, maskMove7)]⟩,
     ⟨(blockIndex 10), (blockIndex 61), mark10, mark61, template45, [
       (EN.Certificate.SharedKeys.v07525, maskMove10)]⟩,
     ⟨(blockIndex 10), (blockIndex 63), mark10, mark63, template45, [
       (EN.Certificate.SharedKeys.v07562, maskMove10)]⟩,
     ⟨(blockIndex 10), (blockIndex 64), mark10, mark64, template45, [
       (EN.Certificate.SharedKeys.v07495, maskMove10)]⟩,
     ⟨(blockIndex 10), (blockIndex 65), mark10, mark65, template45, [
       (EN.Certificate.SharedKeys.v07556, maskMove10)]⟩,
     ⟨(blockIndex 10), (blockIndex 66), mark10, mark66, template45, [
       (EN.Certificate.SharedKeys.v07556, maskMove11)]⟩,
     ⟨(blockIndex 10), (blockIndex 69), mark10, mark69, template46, [
       (EN.Certificate.SharedKeys.v08934, maskMove14)]⟩,
     ⟨(blockIndex 10), (blockIndex 71), mark10, mark71, template46, [
       (EN.Certificate.SharedKeys.v09007, maskMove14)]⟩,
     ⟨(blockIndex 10), (blockIndex 72), mark10, mark72, template46, [
       (EN.Certificate.SharedKeys.v08981, maskMove14)]⟩,
     ⟨(blockIndex 10), (blockIndex 73), mark10, mark73, template46, [
       (EN.Certificate.SharedKeys.v09013, maskMove14)]⟩,
     ⟨(blockIndex 10), (blockIndex 74), mark10, mark74, template46, [
       (EN.Certificate.SharedKeys.v09027, maskMove14)]⟩,
     ⟨(blockIndex 10), (blockIndex 75), mark10, mark75, template46, [
       (EN.Certificate.SharedKeys.v09020, maskMove14)]⟩,
     ⟨(blockIndex 10), (blockIndex 78), mark10, mark78, template47, [
       (EN.Certificate.SharedKeys.v02082, maskMove0)]⟩,
     ⟨(blockIndex 10), (blockIndex 79), mark10, mark79, template48, [
       (EN.Certificate.SharedKeys.v05840, maskMove16)]⟩,
     ⟨(blockIndex 10), (blockIndex 82), mark10, mark82, template47, [
       (EN.Certificate.SharedKeys.v02162, maskMove0)]⟩,
     ⟨(blockIndex 10), (blockIndex 83), mark10, mark83, template48, [
       (EN.Certificate.SharedKeys.v05869, maskMove16)]⟩,
     ⟨(blockIndex 10), (blockIndex 84), mark10, mark84, template47, [
       (EN.Certificate.SharedKeys.v02178, maskMove0)]⟩,
     ⟨(blockIndex 10), (blockIndex 85), mark10, mark85, template48, [
       (EN.Certificate.SharedKeys.v05879, maskMove16)]⟩,
     ⟨(blockIndex 10), (blockIndex 86), mark10, mark86, template47, [
       (EN.Certificate.SharedKeys.v02198, maskMove0)]⟩,
     ⟨(blockIndex 10), (blockIndex 87), mark10, mark87, template48, [
       (EN.Certificate.SharedKeys.v05855, maskMove18)]⟩,
     ⟨(blockIndex 10), (blockIndex 90), mark10, mark90, template48, [
       (EN.Certificate.SharedKeys.v05873, maskMove18)]⟩,
     ⟨(blockIndex 10), (blockIndex 91), mark10, mark91, template49, [
       (EN.Certificate.SharedKeys.v06681, maskMove20)]⟩] (by checked_rfl)

end Representatives1568

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives15360


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 110), (blockIndex 269), mark110, mark269, template378, [
      (EN.Certificate.SharedKeys.v39461, maskMove586), (EN.Certificate.SharedKeys.v40629,
      maskMove1356)]⟩,
     ⟨(blockIndex 110), (blockIndex 270), mark110, mark270, template378, [
       (EN.Certificate.SharedKeys.v39463, maskMove586), (EN.Certificate.SharedKeys.v40639,
       maskMove1354)]⟩,
     ⟨(blockIndex 110), (blockIndex 271), mark110, mark271, template379, [
       (EN.Certificate.SharedKeys.v39529, maskMove591), (EN.Certificate.SharedKeys.v40663,
       maskMove1359)]⟩,
     ⟨(blockIndex 110), (blockIndex 272), mark110, mark272, template379, [
       (EN.Certificate.SharedKeys.v39540, maskMove591), (EN.Certificate.SharedKeys.v40672,
       maskMove1358)]⟩,
     ⟨(blockIndex 110), (blockIndex 273), mark110, mark273, template379, [
       (EN.Certificate.SharedKeys.v39551, maskMove591), (EN.Certificate.SharedKeys.v40673,
       maskMove1359)]⟩,
     ⟨(blockIndex 110), (blockIndex 274), mark110, mark274, template379, [
       (EN.Certificate.SharedKeys.v39517, maskMove591), (EN.Certificate.SharedKeys.v40658,
       maskMove1359)]⟩,
     ⟨(blockIndex 110), (blockIndex 275), mark110, mark275, template379, [
       (EN.Certificate.SharedKeys.v39558, maskMove591), (EN.Certificate.SharedKeys.v40681,
       maskMove1359)]⟩,
     ⟨(blockIndex 110), (blockIndex 276), mark110, mark276, template379, [
       (EN.Certificate.SharedKeys.v39555, maskMove591), (EN.Certificate.SharedKeys.v40677,
       maskMove1359)]⟩,
     ⟨(blockIndex 110), (blockIndex 277), mark110, mark277, template379, [
       (EN.Certificate.SharedKeys.v39556, maskMove591), (EN.Certificate.SharedKeys.v40679,
       maskMove1359)]⟩,
     ⟨(blockIndex 110), (blockIndex 278), mark110, mark278, template379, [
       (EN.Certificate.SharedKeys.v39553, maskMove591), (EN.Certificate.SharedKeys.v40675,
       maskMove1359)]⟩,
     ⟨(blockIndex 110), (blockIndex 279), mark110, mark279, template379, [
       (EN.Certificate.SharedKeys.v39552, maskMove591), (EN.Certificate.SharedKeys.v40666,
       maskMove1361)]⟩,
     ⟨(blockIndex 110), (blockIndex 280), mark110, mark280, template379, [
       (EN.Certificate.SharedKeys.v39554, maskMove591), (EN.Certificate.SharedKeys.v40676,
       maskMove1359)]⟩,
     ⟨(blockIndex 110), (blockIndex 281), mark110, mark281, template380, [
       (EN.Certificate.SharedKeys.v40006, maskMove602), (EN.Certificate.SharedKeys.v40732,
       maskMove1374)]⟩,
     ⟨(blockIndex 110), (blockIndex 282), mark110, mark282, template380, [
       (EN.Certificate.SharedKeys.v40018, maskMove602), (EN.Certificate.SharedKeys.v40738,
       maskMove1373)]⟩,
     ⟨(blockIndex 110), (blockIndex 283), mark110, mark283, template380, [
       (EN.Certificate.SharedKeys.v40030, maskMove602), (EN.Certificate.SharedKeys.v40739,
       maskMove1374)]⟩,
     ⟨(blockIndex 110), (blockIndex 284), mark110, mark284, template380, [
       (EN.Certificate.SharedKeys.v40036, maskMove602), (EN.Certificate.SharedKeys.v40742,
       maskMove1374)]⟩,
     ⟨(blockIndex 110), (blockIndex 285), mark110, mark285, template380, [
       (EN.Certificate.SharedKeys.v40035, maskMove602), (EN.Certificate.SharedKeys.v40740,
       maskMove1374)]⟩,
     ⟨(blockIndex 110), (blockIndex 286), mark110, mark286, template380, [
       (EN.Certificate.SharedKeys.v40031, maskMove602), (EN.Certificate.SharedKeys.v40698,
       maskMove1374)]⟩,
     ⟨(blockIndex 110), (blockIndex 287), mark110, mark287, template380, [
       (EN.Certificate.SharedKeys.v40038, maskMove602), (EN.Certificate.SharedKeys.v40744,
       maskMove1374)]⟩,
     ⟨(blockIndex 110), (blockIndex 288), mark110, mark288, template380, [
       (EN.Certificate.SharedKeys.v40033, maskMove602), (EN.Certificate.SharedKeys.v40717,
       maskMove1373)]⟩,
     ⟨(blockIndex 110), (blockIndex 289), mark110, mark289, template380, [
       (EN.Certificate.SharedKeys.v40032, maskMove602), (EN.Certificate.SharedKeys.v40707,
       maskMove1374)]⟩,
     ⟨(blockIndex 110), (blockIndex 290), mark110, mark290, template380, [
       (EN.Certificate.SharedKeys.v40034, maskMove602), (EN.Certificate.SharedKeys.v40726,
       maskMove1374)]⟩,
     ⟨(blockIndex 110), (blockIndex 291), mark110, mark291, template381, [
       (EN.Certificate.SharedKeys.v40111, maskMove605), (EN.Certificate.SharedKeys.v40808,
       maskMove1377)]⟩,
     ⟨(blockIndex 110), (blockIndex 292), mark110, mark292, template381, [
       (EN.Certificate.SharedKeys.v40123, maskMove605), (EN.Certificate.SharedKeys.v40814,
       maskMove1376)]⟩,
     ⟨(blockIndex 110), (blockIndex 293), mark110, mark293, template381, [
       (EN.Certificate.SharedKeys.v40135, maskMove605), (EN.Certificate.SharedKeys.v40815,
       maskMove1377)]⟩,
     ⟨(blockIndex 110), (blockIndex 294), mark110, mark294, template381, [
       (EN.Certificate.SharedKeys.v40098, maskMove605), (EN.Certificate.SharedKeys.v40764,
       maskMove1377)]⟩,
     ⟨(blockIndex 110), (blockIndex 295), mark110, mark295, template381, [
       (EN.Certificate.SharedKeys.v40141, maskMove605), (EN.Certificate.SharedKeys.v40818,
       maskMove1377)]⟩,
     ⟨(blockIndex 110), (blockIndex 296), mark110, mark296, template381, [
       (EN.Certificate.SharedKeys.v40140, maskMove605), (EN.Certificate.SharedKeys.v40816,
       maskMove1377)]⟩,
     ⟨(blockIndex 110), (blockIndex 297), mark110, mark297, template381, [
       (EN.Certificate.SharedKeys.v40136, maskMove605), (EN.Certificate.SharedKeys.v40774,
       maskMove1377)]⟩,
     ⟨(blockIndex 110), (blockIndex 298), mark110, mark298, template381, [
       (EN.Certificate.SharedKeys.v40143, maskMove605), (EN.Certificate.SharedKeys.v40820,
       maskMove1377)]⟩,
     ⟨(blockIndex 110), (blockIndex 299), mark110, mark299, template381, [
       (EN.Certificate.SharedKeys.v40138, maskMove605), (EN.Certificate.SharedKeys.v40793,
       maskMove1376)]⟩,
     ⟨(blockIndex 110), (blockIndex 300), mark110, mark300, template381, [
       (EN.Certificate.SharedKeys.v40137, maskMove605), (EN.Certificate.SharedKeys.v40783,
       maskMove1377)]⟩] (by checked_rfl)

end Representatives15360

namespace Representatives15392


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 110), (blockIndex 301), mark110, mark301, template381, [
      (EN.Certificate.SharedKeys.v40139, maskMove605), (EN.Certificate.SharedKeys.v40802,
      maskMove1377)]⟩,
     ⟨(blockIndex 111), (blockIndex 111), mark111, mark111, template361, [
       (EN.Certificate.SharedKeys.v21062, maskMove230), (EN.Certificate.SharedKeys.v31235,
       maskMove966)]⟩,
     ⟨(blockIndex 111), (blockIndex 112), mark111, mark112, template361, [
       (EN.Certificate.SharedKeys.v21060, maskMove230), (EN.Certificate.SharedKeys.v31224,
       maskMove966)]⟩,
     ⟨(blockIndex 111), (blockIndex 113), mark111, mark113, template361, [
       (EN.Certificate.SharedKeys.v21063, maskMove231), (EN.Certificate.SharedKeys.v31230,
       maskMove967)]⟩,
     ⟨(blockIndex 111), (blockIndex 114), mark111, mark114, template361, [
       (EN.Certificate.SharedKeys.v21064, maskMove230), (EN.Certificate.SharedKeys.v31237,
       maskMove966)]⟩,
     ⟨(blockIndex 111), (blockIndex 115), mark111, mark115, template361, [
       (EN.Certificate.SharedKeys.v21065, maskMove231), (EN.Certificate.SharedKeys.v31236,
       maskMove967)]⟩,
     ⟨(blockIndex 111), (blockIndex 128), mark111, mark128, template362, [
       (EN.Certificate.SharedKeys.v27235, maskMove246), (EN.Certificate.SharedKeys.v36981,
       maskMove981)]⟩,
     ⟨(blockIndex 111), (blockIndex 129), mark111, mark129, template362, [
       (EN.Certificate.SharedKeys.v27227, maskMove246), (EN.Certificate.SharedKeys.v36979,
       maskMove977)]⟩,
     ⟨(blockIndex 111), (blockIndex 130), mark111, mark130, template362, [
       (EN.Certificate.SharedKeys.v27227, maskMove247), (EN.Certificate.SharedKeys.v36979,
       maskMove981)]⟩,
     ⟨(blockIndex 111), (blockIndex 131), mark111, mark131, template362, [
       (EN.Certificate.SharedKeys.v27236, maskMove247), (EN.Certificate.SharedKeys.v36982,
       maskMove981)]⟩,
     ⟨(blockIndex 111), (blockIndex 132), mark111, mark132, template362, [
       (EN.Certificate.SharedKeys.v27232, maskMove246), (EN.Certificate.SharedKeys.v36980,
       maskMove979)]⟩,
     ⟨(blockIndex 111), (blockIndex 133), mark111, mark133, template363, [
       (EN.Certificate.SharedKeys.v31022, maskMove264), (EN.Certificate.SharedKeys.v38031,
       maskMove997)]⟩,
     ⟨(blockIndex 111), (blockIndex 134), mark111, mark134, template363, [
       (EN.Certificate.SharedKeys.v31033, maskMove264), (EN.Certificate.SharedKeys.v38038,
       maskMove997)]⟩,
     ⟨(blockIndex 111), (blockIndex 135), mark111, mark135, template363, [
       (EN.Certificate.SharedKeys.v31052, maskMove264), (EN.Certificate.SharedKeys.v38045,
       maskMove997)]⟩,
     ⟨(blockIndex 111), (blockIndex 136), mark111, mark136, template363, [
       (EN.Certificate.SharedKeys.v31067, maskMove264), (EN.Certificate.SharedKeys.v38054,
       maskMove997)]⟩,
     ⟨(blockIndex 111), (blockIndex 137), mark111, mark137, template363, [
       (EN.Certificate.SharedKeys.v31060, maskMove264), (EN.Certificate.SharedKeys.v38050,
       maskMove997)]⟩,
     ⟨(blockIndex 111), (blockIndex 138), mark111, mark138, template363, [
       (EN.Certificate.SharedKeys.v31068, maskMove264), (EN.Certificate.SharedKeys.v38050,
       maskMove998)]⟩,
     ⟨(blockIndex 111), (blockIndex 139), mark111, mark139, template363, [
       (EN.Certificate.SharedKeys.v31070, maskMove264), (EN.Certificate.SharedKeys.v38057,
       maskMove997)]⟩,
     ⟨(blockIndex 111), (blockIndex 140), mark111, mark140, template363, [
       (EN.Certificate.SharedKeys.v31073, maskMove264), (EN.Certificate.SharedKeys.v38057,
       maskMove998)]⟩,
     ⟨(blockIndex 111), (blockIndex 141), mark111, mark141, template363, [
       (EN.Certificate.SharedKeys.v31071, maskMove264), (EN.Certificate.SharedKeys.v38056,
       maskMove997)]⟩,
     ⟨(blockIndex 111), (blockIndex 142), mark111, mark142, template364, [
       (EN.Certificate.SharedKeys.v31190, maskMove267), (EN.Certificate.SharedKeys.v38071,
       maskMove1003)]⟩,
     ⟨(blockIndex 111), (blockIndex 143), mark111, mark143, template364, [
       (EN.Certificate.SharedKeys.v31200, maskMove267), (EN.Certificate.SharedKeys.v38080,
       maskMove1003)]⟩,
     ⟨(blockIndex 111), (blockIndex 144), mark111, mark144, template364, [
       (EN.Certificate.SharedKeys.v31217, maskMove267), (EN.Certificate.SharedKeys.v38087,
       maskMove1003)]⟩,
     ⟨(blockIndex 111), (blockIndex 145), mark111, mark145, template364, [
       (EN.Certificate.SharedKeys.v31201, maskMove268), (EN.Certificate.SharedKeys.v38073,
       maskMove1005)]⟩,
     ⟨(blockIndex 111), (blockIndex 146), mark111, mark146, template364, [
       (EN.Certificate.SharedKeys.v31228, maskMove267), (EN.Certificate.SharedKeys.v38098,
       maskMove1003)]⟩,
     ⟨(blockIndex 111), (blockIndex 147), mark111, mark147, template364, [
       (EN.Certificate.SharedKeys.v31223, maskMove267), (EN.Certificate.SharedKeys.v38094,
       maskMove1003)]⟩,
     ⟨(blockIndex 111), (blockIndex 148), mark111, mark148, template364, [
       (EN.Certificate.SharedKeys.v31229, maskMove267), (EN.Certificate.SharedKeys.v38091,
       maskMove1003)]⟩,
     ⟨(blockIndex 111), (blockIndex 149), mark111, mark149, template364, [
       (EN.Certificate.SharedKeys.v31231, maskMove267), (EN.Certificate.SharedKeys.v38102,
       maskMove1003)]⟩,
     ⟨(blockIndex 111), (blockIndex 150), mark111, mark150, template364, [
       (EN.Certificate.SharedKeys.v31234, maskMove267), (EN.Certificate.SharedKeys.v38100,
       maskMove1003)]⟩,
     ⟨(blockIndex 111), (blockIndex 151), mark111, mark151, template364, [
       (EN.Certificate.SharedKeys.v31232, maskMove267), (EN.Certificate.SharedKeys.v38096,
       maskMove1005)]⟩,
     ⟨(blockIndex 111), (blockIndex 152), mark111, mark152, template365, [
       (EN.Certificate.SharedKeys.v09204, maskMove23)]⟩,
     ⟨(blockIndex 111), (blockIndex 153), mark111, mark153, template366, [
       (EN.Certificate.SharedKeys.v34720, maskMove370), (EN.Certificate.SharedKeys.v38502,
       maskMove1123)]⟩] (by checked_rfl)

end Representatives15392

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives15424


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 111), (blockIndex 154), mark111, mark154, template365, [
      (EN.Certificate.SharedKeys.v09245, maskMove23)]⟩,
     ⟨(blockIndex 111), (blockIndex 155), mark111, mark155, template366, [
       (EN.Certificate.SharedKeys.v34732, maskMove370), (EN.Certificate.SharedKeys.v38516,
       maskMove1123)]⟩,
     ⟨(blockIndex 111), (blockIndex 156), mark111, mark156, template365, [
       (EN.Certificate.SharedKeys.v09285, maskMove23)]⟩,
     ⟨(blockIndex 111), (blockIndex 157), mark111, mark157, template366, [
       (EN.Certificate.SharedKeys.v34726, maskMove370), (EN.Certificate.SharedKeys.v38523,
       maskMove1123)]⟩,
     ⟨(blockIndex 111), (blockIndex 158), mark111, mark158, template365, [
       (EN.Certificate.SharedKeys.v09319, maskMove23)]⟩,
     ⟨(blockIndex 111), (blockIndex 159), mark111, mark159, template366, [
       (EN.Certificate.SharedKeys.v34741, maskMove370), (EN.Certificate.SharedKeys.v38528,
       maskMove1124)]⟩,
     ⟨(blockIndex 111), (blockIndex 160), mark111, mark160, template365, [
       (EN.Certificate.SharedKeys.v09305, maskMove23)]⟩,
     ⟨(blockIndex 111), (blockIndex 161), mark111, mark161, template366, [
       (EN.Certificate.SharedKeys.v34738, maskMove370), (EN.Certificate.SharedKeys.v38529,
       maskMove1124)]⟩,
     ⟨(blockIndex 111), (blockIndex 162), mark111, mark162, template365, [
       (EN.Certificate.SharedKeys.v09332, maskMove23)]⟩,
     ⟨(blockIndex 111), (blockIndex 163), mark111, mark163, template366, [
       (EN.Certificate.SharedKeys.v34743, maskMove370), (EN.Certificate.SharedKeys.v38530,
       maskMove1124)]⟩,
     ⟨(blockIndex 111), (blockIndex 164), mark111, mark164, template366, [
       (EN.Certificate.SharedKeys.v34745, maskMove370), (EN.Certificate.SharedKeys.v38526,
       maskMove1124)]⟩,
     ⟨(blockIndex 111), (blockIndex 165), mark111, mark165, template367, [
       (EN.Certificate.SharedKeys.v34803, maskMove374), (EN.Certificate.SharedKeys.v38552,
       maskMove1126)]⟩,
     ⟨(blockIndex 111), (blockIndex 166), mark111, mark166, template367, [
       (EN.Certificate.SharedKeys.v34816, maskMove374), (EN.Certificate.SharedKeys.v38571,
       maskMove1126)]⟩,
     ⟨(blockIndex 111), (blockIndex 167), mark111, mark167, template367, [
       (EN.Certificate.SharedKeys.v34810, maskMove374), (EN.Certificate.SharedKeys.v38579,
       maskMove1126)]⟩,
     ⟨(blockIndex 111), (blockIndex 168), mark111, mark168, template367, [
       (EN.Certificate.SharedKeys.v34810, maskMove375), (EN.Certificate.SharedKeys.v38541,
       maskMove1126)]⟩,
     ⟨(blockIndex 111), (blockIndex 169), mark111, mark169, template367, [
       (EN.Certificate.SharedKeys.v34825, maskMove374), (EN.Certificate.SharedKeys.v38604,
       maskMove1126)]⟩,
     ⟨(blockIndex 111), (blockIndex 170), mark111, mark170, template367, [
       (EN.Certificate.SharedKeys.v34822, maskMove374), (EN.Certificate.SharedKeys.v38597,
       maskMove1126)]⟩,
     ⟨(blockIndex 111), (blockIndex 171), mark111, mark171, template367, [
       (EN.Certificate.SharedKeys.v34827, maskMove374), (EN.Certificate.SharedKeys.v38606,
       maskMove1126)]⟩,
     ⟨(blockIndex 111), (blockIndex 172), mark111, mark172, template367, [
       (EN.Certificate.SharedKeys.v34829, maskMove374), (EN.Certificate.SharedKeys.v38592,
       maskMove1126)]⟩,
     ⟨(blockIndex 111), (blockIndex 173), mark111, mark173, template368, [
       (EN.Certificate.SharedKeys.v34964, maskMove383), (EN.Certificate.SharedKeys.v39276,
       maskMove1134)]⟩,
     ⟨(blockIndex 111), (blockIndex 174), mark111, mark174, template368, [
       (EN.Certificate.SharedKeys.v34985, maskMove383), (EN.Certificate.SharedKeys.v39297,
       maskMove1134)]⟩,
     ⟨(blockIndex 111), (blockIndex 175), mark111, mark175, template368, [
       (EN.Certificate.SharedKeys.v34984, maskMove383), (EN.Certificate.SharedKeys.v39306,
       maskMove1134)]⟩,
     ⟨(blockIndex 111), (blockIndex 176), mark111, mark176, template368, [
       (EN.Certificate.SharedKeys.v34982, maskMove383), (EN.Certificate.SharedKeys.v39339,
       maskMove1134)]⟩,
     ⟨(blockIndex 111), (blockIndex 177), mark111, mark177, template368, [
       (EN.Certificate.SharedKeys.v34971, maskMove383), (EN.Certificate.SharedKeys.v39332,
       maskMove1134)]⟩,
     ⟨(blockIndex 111), (blockIndex 178), mark111, mark178, template368, [
       (EN.Certificate.SharedKeys.v34977, maskMove383), (EN.Certificate.SharedKeys.v39314,
       maskMove1134)]⟩,
     ⟨(blockIndex 111), (blockIndex 179), mark111, mark179, template368, [
       (EN.Certificate.SharedKeys.v34987, maskMove383), (EN.Certificate.SharedKeys.v39341,
       maskMove1134)]⟩,
     ⟨(blockIndex 111), (blockIndex 180), mark111, mark180, template368, [
       (EN.Certificate.SharedKeys.v34989, maskMove383), (EN.Certificate.SharedKeys.v39327,
       maskMove1134)]⟩,
     ⟨(blockIndex 111), (blockIndex 181), mark111, mark181, template369, [
       (EN.Certificate.SharedKeys.v35298, maskMove386), (EN.Certificate.SharedKeys.v39367,
       maskMove1137)]⟩,
     ⟨(blockIndex 111), (blockIndex 182), mark111, mark182, template369, [
       (EN.Certificate.SharedKeys.v35320, maskMove386), (EN.Certificate.SharedKeys.v39388,
       maskMove1137)]⟩,
     ⟨(blockIndex 111), (blockIndex 183), mark111, mark183, template369, [
       (EN.Certificate.SharedKeys.v35313, maskMove386), (EN.Certificate.SharedKeys.v39397,
       maskMove1137)]⟩,
     ⟨(blockIndex 111), (blockIndex 184), mark111, mark184, template369, [
       (EN.Certificate.SharedKeys.v35306, maskMove386), (EN.Certificate.SharedKeys.v39355,
       maskMove1137)]⟩,
     ⟨(blockIndex 111), (blockIndex 185), mark111, mark185, template369, [
       (EN.Certificate.SharedKeys.v35334, maskMove386), (EN.Certificate.SharedKeys.v39430,
       maskMove1137)]⟩] (by checked_rfl)

end Representatives15424

namespace Representatives15456


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 111), (blockIndex 186), mark111, mark186, template369, [
      (EN.Certificate.SharedKeys.v35327, maskMove386), (EN.Certificate.SharedKeys.v39423,
      maskMove1137)]⟩,
     ⟨(blockIndex 111), (blockIndex 187), mark111, mark187, template369, [
       (EN.Certificate.SharedKeys.v35331, maskMove386), (EN.Certificate.SharedKeys.v39405,
       maskMove1137)]⟩,
     ⟨(blockIndex 111), (blockIndex 188), mark111, mark188, template369, [
       (EN.Certificate.SharedKeys.v35336, maskMove386), (EN.Certificate.SharedKeys.v39432,
       maskMove1137)]⟩,
     ⟨(blockIndex 111), (blockIndex 189), mark111, mark189, template369, [
       (EN.Certificate.SharedKeys.v35338, maskMove386), (EN.Certificate.SharedKeys.v39418,
       maskMove1137)]⟩,
     ⟨(blockIndex 111), (blockIndex 190), mark111, mark190, template370, [
       (EN.Certificate.SharedKeys.v38501, maskMove422), (EN.Certificate.SharedKeys.v40371,
       maskMove1160)]⟩,
     ⟨(blockIndex 111), (blockIndex 191), mark111, mark191, template370, [
       (EN.Certificate.SharedKeys.v38495, maskMove422), (EN.Certificate.SharedKeys.v40380,
       maskMove1160)]⟩,
     ⟨(blockIndex 111), (blockIndex 192), mark111, mark192, template370, [
       (EN.Certificate.SharedKeys.v38498, maskMove422), (EN.Certificate.SharedKeys.v40388,
       maskMove1160)]⟩,
     ⟨(blockIndex 111), (blockIndex 193), mark111, mark193, template370, [
       (EN.Certificate.SharedKeys.v38494, maskMove422), (EN.Certificate.SharedKeys.v40405,
       maskMove1160)]⟩,
     ⟨(blockIndex 111), (blockIndex 194), mark111, mark194, template370, [
       (EN.Certificate.SharedKeys.v38502, maskMove422), (EN.Certificate.SharedKeys.v40403,
       maskMove1160)]⟩,
     ⟨(blockIndex 111), (blockIndex 195), mark111, mark195, template370, [
       (EN.Certificate.SharedKeys.v38496, maskMove422), (EN.Certificate.SharedKeys.v40407,
       maskMove1160)]⟩,
     ⟨(blockIndex 111), (blockIndex 196), mark111, mark196, template370, [
       (EN.Certificate.SharedKeys.v38497, maskMove422), (EN.Certificate.SharedKeys.v40394,
       maskMove1160)]⟩,
     ⟨(blockIndex 111), (blockIndex 197), mark111, mark197, template370, [
       (EN.Certificate.SharedKeys.v38499, maskMove422), (EN.Certificate.SharedKeys.v40400,
       maskMove1160)]⟩,
     ⟨(blockIndex 111), (blockIndex 198), mark111, mark198, template371, [
       (EN.Certificate.SharedKeys.v38551, maskMove425), (EN.Certificate.SharedKeys.v40426,
       maskMove1163)]⟩,
     ⟨(blockIndex 111), (blockIndex 199), mark111, mark199, template371, [
       (EN.Certificate.SharedKeys.v38561, maskMove425), (EN.Certificate.SharedKeys.v40435,
       maskMove1163)]⟩,
     ⟨(blockIndex 111), (blockIndex 200), mark111, mark200, template371, [
       (EN.Certificate.SharedKeys.v38578, maskMove425), (EN.Certificate.SharedKeys.v40443,
       maskMove1163)]⟩,
     ⟨(blockIndex 111), (blockIndex 201), mark111, mark201, template371, [
       (EN.Certificate.SharedKeys.v38540, maskMove425), (EN.Certificate.SharedKeys.v40418,
       maskMove1163)]⟩,
     ⟨(blockIndex 111), (blockIndex 202), mark111, mark202, template371, [
       (EN.Certificate.SharedKeys.v38600, maskMove425), (EN.Certificate.SharedKeys.v40460,
       maskMove1163)]⟩,
     ⟨(blockIndex 111), (blockIndex 203), mark111, mark203, template371, [
       (EN.Certificate.SharedKeys.v38596, maskMove425), (EN.Certificate.SharedKeys.v40458,
       maskMove1163)]⟩,
     ⟨(blockIndex 111), (blockIndex 204), mark111, mark204, template371, [
       (EN.Certificate.SharedKeys.v38602, maskMove425), (EN.Certificate.SharedKeys.v40462,
       maskMove1163)]⟩,
     ⟨(blockIndex 111), (blockIndex 205), mark111, mark205, template371, [
       (EN.Certificate.SharedKeys.v38585, maskMove425), (EN.Certificate.SharedKeys.v40449,
       maskMove1163)]⟩,
     ⟨(blockIndex 111), (blockIndex 206), mark111, mark206, template371, [
       (EN.Certificate.SharedKeys.v38591, maskMove425), (EN.Certificate.SharedKeys.v40455,
       maskMove1163)]⟩,
     ⟨(blockIndex 111), (blockIndex 207), mark111, mark207, template372, [
       (EN.Certificate.SharedKeys.v39275, maskMove439), (EN.Certificate.SharedKeys.v40557,
       maskMove1180)]⟩,
     ⟨(blockIndex 111), (blockIndex 208), mark111, mark208, template372, [
       (EN.Certificate.SharedKeys.v39286, maskMove439), (EN.Certificate.SharedKeys.v40566,
       maskMove1180)]⟩,
     ⟨(blockIndex 111), (blockIndex 209), mark111, mark209, template372, [
       (EN.Certificate.SharedKeys.v39305, maskMove439), (EN.Certificate.SharedKeys.v40573,
       maskMove1180)]⟩,
     ⟨(blockIndex 111), (blockIndex 210), mark111, mark210, template372, [
       (EN.Certificate.SharedKeys.v39335, maskMove439), (EN.Certificate.SharedKeys.v40578,
       maskMove1180)]⟩,
     ⟨(blockIndex 111), (blockIndex 211), mark111, mark211, template372, [
       (EN.Certificate.SharedKeys.v39331, maskMove439), (EN.Certificate.SharedKeys.v40576,
       maskMove1180)]⟩,
     ⟨(blockIndex 111), (blockIndex 212), mark111, mark212, template372, [
       (EN.Certificate.SharedKeys.v39313, maskMove439), (EN.Certificate.SharedKeys.v40557,
       maskMove1182)]⟩,
     ⟨(blockIndex 111), (blockIndex 213), mark111, mark213, template372, [
       (EN.Certificate.SharedKeys.v39337, maskMove439), (EN.Certificate.SharedKeys.v40580,
       maskMove1180)]⟩,
     ⟨(blockIndex 111), (blockIndex 214), mark111, mark214, template372, [
       (EN.Certificate.SharedKeys.v39320, maskMove439), (EN.Certificate.SharedKeys.v40566,
       maskMove1182)]⟩,
     ⟨(blockIndex 111), (blockIndex 215), mark111, mark215, template372, [
       (EN.Certificate.SharedKeys.v39326, maskMove439), (EN.Certificate.SharedKeys.v40573,
       maskMove1182)]⟩,
     ⟨(blockIndex 111), (blockIndex 216), mark111, mark216, template373, [
       (EN.Certificate.SharedKeys.v39366, maskMove442), (EN.Certificate.SharedKeys.v40598,
       maskMove1185)]⟩,
     ⟨(blockIndex 111), (blockIndex 217), mark111, mark217, template373, [
       (EN.Certificate.SharedKeys.v39377, maskMove442), (EN.Certificate.SharedKeys.v40607,
       maskMove1185)]⟩] (by checked_rfl)

end Representatives15456

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives15488


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 111), (blockIndex 218), mark111, mark218, template373, [
      (EN.Certificate.SharedKeys.v39396, maskMove442), (EN.Certificate.SharedKeys.v40614,
      maskMove1185)]⟩,
     ⟨(blockIndex 111), (blockIndex 219), mark111, mark219, template373, [
       (EN.Certificate.SharedKeys.v39354, maskMove442), (EN.Certificate.SharedKeys.v40589,
       maskMove1185)]⟩,
     ⟨(blockIndex 111), (blockIndex 220), mark111, mark220, template373, [
       (EN.Certificate.SharedKeys.v39426, maskMove442), (EN.Certificate.SharedKeys.v40619,
       maskMove1185)]⟩,
     ⟨(blockIndex 111), (blockIndex 221), mark111, mark221, template373, [
       (EN.Certificate.SharedKeys.v39422, maskMove442), (EN.Certificate.SharedKeys.v40617,
       maskMove1185)]⟩,
     ⟨(blockIndex 111), (blockIndex 222), mark111, mark222, template373, [
       (EN.Certificate.SharedKeys.v39404, maskMove442), (EN.Certificate.SharedKeys.v40598,
       maskMove1187)]⟩,
     ⟨(blockIndex 111), (blockIndex 223), mark111, mark223, template373, [
       (EN.Certificate.SharedKeys.v39428, maskMove442), (EN.Certificate.SharedKeys.v40621,
       maskMove1185)]⟩,
     ⟨(blockIndex 111), (blockIndex 224), mark111, mark224, template373, [
       (EN.Certificate.SharedKeys.v39411, maskMove442), (EN.Certificate.SharedKeys.v40607,
       maskMove1187)]⟩,
     ⟨(blockIndex 111), (blockIndex 225), mark111, mark225, template373, [
       (EN.Certificate.SharedKeys.v39417, maskMove442), (EN.Certificate.SharedKeys.v40614,
       maskMove1187)]⟩,
     ⟨(blockIndex 111), (blockIndex 226), mark111, mark226, template374, [
       (EN.Certificate.SharedKeys.v35200, maskMove539), (EN.Certificate.SharedKeys.v39447,
       maskMove1306)]⟩,
     ⟨(blockIndex 111), (blockIndex 227), mark111, mark227, template374, [
       (EN.Certificate.SharedKeys.v35212, maskMove539), (EN.Certificate.SharedKeys.v39468,
       maskMove1306)]⟩,
     ⟨(blockIndex 111), (blockIndex 228), mark111, mark228, template374, [
       (EN.Certificate.SharedKeys.v35206, maskMove539), (EN.Certificate.SharedKeys.v39477,
       maskMove1306)]⟩,
     ⟨(blockIndex 111), (blockIndex 229), mark111, mark229, template374, [
       (EN.Certificate.SharedKeys.v35215, maskMove539), (EN.Certificate.SharedKeys.v39513,
       maskMove1306)]⟩,
     ⟨(blockIndex 111), (blockIndex 230), mark111, mark230, template374, [
       (EN.Certificate.SharedKeys.v35200, maskMove541), (EN.Certificate.SharedKeys.v39503,
       maskMove1306)]⟩,
     ⟨(blockIndex 111), (blockIndex 231), mark111, mark231, template374, [
       (EN.Certificate.SharedKeys.v35212, maskMove541), (EN.Certificate.SharedKeys.v39510,
       maskMove1306)]⟩,
     ⟨(blockIndex 111), (blockIndex 232), mark111, mark232, template374, [
       (EN.Certificate.SharedKeys.v35206, maskMove541), (EN.Certificate.SharedKeys.v39485,
       maskMove1306)]⟩,
     ⟨(blockIndex 111), (blockIndex 233), mark111, mark233, template374, [
       (EN.Certificate.SharedKeys.v35217, maskMove539), (EN.Certificate.SharedKeys.v39498,
       maskMove1306)]⟩,
     ⟨(blockIndex 111), (blockIndex 234), mark111, mark234, template375, [
       (EN.Certificate.SharedKeys.v35350, maskMove544), (EN.Certificate.SharedKeys.v39538,
       maskMove1309)]⟩,
     ⟨(blockIndex 111), (blockIndex 235), mark111, mark235, template375, [
       (EN.Certificate.SharedKeys.v35373, maskMove544), (EN.Certificate.SharedKeys.v39559,
       maskMove1309)]⟩,
     ⟨(blockIndex 111), (blockIndex 236), mark111, mark236, template375, [
       (EN.Certificate.SharedKeys.v35365, maskMove544), (EN.Certificate.SharedKeys.v39568,
       maskMove1309)]⟩,
     ⟨(blockIndex 111), (blockIndex 237), mark111, mark237, template375, [
       (EN.Certificate.SharedKeys.v35358, maskMove544), (EN.Certificate.SharedKeys.v39526,
       maskMove1309)]⟩,
     ⟨(blockIndex 111), (blockIndex 238), mark111, mark238, template375, [
       (EN.Certificate.SharedKeys.v35390, maskMove544), (EN.Certificate.SharedKeys.v39604,
       maskMove1309)]⟩,
     ⟨(blockIndex 111), (blockIndex 239), mark111, mark239, template375, [
       (EN.Certificate.SharedKeys.v35379, maskMove544), (EN.Certificate.SharedKeys.v39594,
       maskMove1309)]⟩,
     ⟨(blockIndex 111), (blockIndex 240), mark111, mark240, template375, [
       (EN.Certificate.SharedKeys.v35387, maskMove544), (EN.Certificate.SharedKeys.v39601,
       maskMove1309)]⟩,
     ⟨(blockIndex 111), (blockIndex 241), mark111, mark241, template375, [
       (EN.Certificate.SharedKeys.v35383, maskMove544), (EN.Certificate.SharedKeys.v39576,
       maskMove1309)]⟩,
     ⟨(blockIndex 111), (blockIndex 242), mark111, mark242, template375, [
       (EN.Certificate.SharedKeys.v35392, maskMove544), (EN.Certificate.SharedKeys.v39589,
       maskMove1309)]⟩,
     ⟨(blockIndex 111), (blockIndex 243), mark111, mark243, template376, [
       (EN.Certificate.SharedKeys.v35914, maskMove551), (EN.Certificate.SharedKeys.v40014,
       maskMove1316)]⟩,
     ⟨(blockIndex 111), (blockIndex 244), mark111, mark244, template376, [
       (EN.Certificate.SharedKeys.v35930, maskMove551), (EN.Certificate.SharedKeys.v40037,
       maskMove1316)]⟩,
     ⟨(blockIndex 111), (blockIndex 245), mark111, mark245, template376, [
       (EN.Certificate.SharedKeys.v35922, maskMove551), (EN.Certificate.SharedKeys.v40047,
       maskMove1316)]⟩,
     ⟨(blockIndex 111), (blockIndex 246), mark111, mark246, template376, [
       (EN.Certificate.SharedKeys.v35947, maskMove551), (EN.Certificate.SharedKeys.v40089,
       maskMove1316)]⟩,
     ⟨(blockIndex 111), (blockIndex 247), mark111, mark247, template376, [
       (EN.Certificate.SharedKeys.v35938, maskMove551), (EN.Certificate.SharedKeys.v40082,
       maskMove1316)]⟩,
     ⟨(blockIndex 111), (blockIndex 248), mark111, mark248, template376, [
       (EN.Certificate.SharedKeys.v35943, maskMove551), (EN.Certificate.SharedKeys.v40056,
       maskMove1316)]⟩,
     ⟨(blockIndex 111), (blockIndex 249), mark111, mark249, template376, [
       (EN.Certificate.SharedKeys.v35950, maskMove551), (EN.Certificate.SharedKeys.v40091,
       maskMove1316)]⟩] (by checked_rfl)

end Representatives15488

namespace Representatives15520


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 111), (blockIndex 250), mark111, mark250, template376, [
      (EN.Certificate.SharedKeys.v35949, maskMove551), (EN.Certificate.SharedKeys.v40064,
      maskMove1316)]⟩,
     ⟨(blockIndex 111), (blockIndex 251), mark111, mark251, template376, [
       (EN.Certificate.SharedKeys.v35952, maskMove551), (EN.Certificate.SharedKeys.v40077,
       maskMove1316)]⟩,
     ⟨(blockIndex 111), (blockIndex 252), mark111, mark252, template377, [
       (EN.Certificate.SharedKeys.v36039, maskMove554), (EN.Certificate.SharedKeys.v40119,
       maskMove1318)]⟩,
     ⟨(blockIndex 111), (blockIndex 253), mark111, mark253, template377, [
       (EN.Certificate.SharedKeys.v36064, maskMove554), (EN.Certificate.SharedKeys.v40142,
       maskMove1318)]⟩,
     ⟨(blockIndex 111), (blockIndex 254), mark111, mark254, template377, [
       (EN.Certificate.SharedKeys.v36056, maskMove554), (EN.Certificate.SharedKeys.v40152,
       maskMove1318)]⟩,
     ⟨(blockIndex 111), (blockIndex 255), mark111, mark255, template377, [
       (EN.Certificate.SharedKeys.v36048, maskMove554), (EN.Certificate.SharedKeys.v40106,
       maskMove1318)]⟩,
     ⟨(blockIndex 111), (blockIndex 256), mark111, mark256, template377, [
       (EN.Certificate.SharedKeys.v36081, maskMove554), (EN.Certificate.SharedKeys.v40194,
       maskMove1318)]⟩,
     ⟨(blockIndex 111), (blockIndex 257), mark111, mark257, template377, [
       (EN.Certificate.SharedKeys.v36072, maskMove554), (EN.Certificate.SharedKeys.v40187,
       maskMove1318)]⟩,
     ⟨(blockIndex 111), (blockIndex 258), mark111, mark258, template377, [
       (EN.Certificate.SharedKeys.v36077, maskMove554), (EN.Certificate.SharedKeys.v40161,
       maskMove1318)]⟩,
     ⟨(blockIndex 111), (blockIndex 259), mark111, mark259, template377, [
       (EN.Certificate.SharedKeys.v36084, maskMove554), (EN.Certificate.SharedKeys.v40196,
       maskMove1318)]⟩,
     ⟨(blockIndex 111), (blockIndex 260), mark111, mark260, template377, [
       (EN.Certificate.SharedKeys.v36083, maskMove554), (EN.Certificate.SharedKeys.v40169,
       maskMove1318)]⟩,
     ⟨(blockIndex 111), (blockIndex 261), mark111, mark261, template377, [
       (EN.Certificate.SharedKeys.v36086, maskMove554), (EN.Certificate.SharedKeys.v40182,
       maskMove1318)]⟩,
     ⟨(blockIndex 111), (blockIndex 262), mark111, mark262, template378, [
       (EN.Certificate.SharedKeys.v39446, maskMove586), (EN.Certificate.SharedKeys.v40633,
       maskMove1353)]⟩,
     ⟨(blockIndex 111), (blockIndex 263), mark111, mark263, template378, [
       (EN.Certificate.SharedKeys.v39457, maskMove586), (EN.Certificate.SharedKeys.v40643,
       maskMove1353)]⟩,
     ⟨(blockIndex 111), (blockIndex 264), mark111, mark264, template378, [
       (EN.Certificate.SharedKeys.v39476, maskMove586), (EN.Certificate.SharedKeys.v40649,
       maskMove1353)]⟩,
     ⟨(blockIndex 111), (blockIndex 265), mark111, mark265, template378, [
       (EN.Certificate.SharedKeys.v39511, maskMove586), (EN.Certificate.SharedKeys.v40652,
       maskMove1355)]⟩,
     ⟨(blockIndex 111), (blockIndex 266), mark111, mark266, template378, [
       (EN.Certificate.SharedKeys.v39502, maskMove586), (EN.Certificate.SharedKeys.v40651,
       maskMove1355)]⟩,
     ⟨(blockIndex 111), (blockIndex 267), mark111, mark267, template378, [
       (EN.Certificate.SharedKeys.v39506, maskMove586), (EN.Certificate.SharedKeys.v40654,
       maskMove1353)]⟩,
     ⟨(blockIndex 111), (blockIndex 268), mark111, mark268, template378, [
       (EN.Certificate.SharedKeys.v39491, maskMove586), (EN.Certificate.SharedKeys.v40641,
       maskMove1355)]⟩,
     ⟨(blockIndex 111), (blockIndex 269), mark111, mark269, template378, [
       (EN.Certificate.SharedKeys.v39484, maskMove586), (EN.Certificate.SharedKeys.v40632,
       maskMove1355)]⟩,
     ⟨(blockIndex 111), (blockIndex 270), mark111, mark270, template378, [
       (EN.Certificate.SharedKeys.v39497, maskMove586), (EN.Certificate.SharedKeys.v40648,
       maskMove1355)]⟩,
     ⟨(blockIndex 111), (blockIndex 271), mark111, mark271, template379, [
       (EN.Certificate.SharedKeys.v39537, maskMove591), (EN.Certificate.SharedKeys.v40670,
       maskMove1358)]⟩,
     ⟨(blockIndex 111), (blockIndex 272), mark111, mark272, template379, [
       (EN.Certificate.SharedKeys.v39548, maskMove591), (EN.Certificate.SharedKeys.v40680,
       maskMove1358)]⟩,
     ⟨(blockIndex 111), (blockIndex 273), mark111, mark273, template379, [
       (EN.Certificate.SharedKeys.v39567, maskMove591), (EN.Certificate.SharedKeys.v40686,
       maskMove1358)]⟩,
     ⟨(blockIndex 111), (blockIndex 274), mark111, mark274, template379, [
       (EN.Certificate.SharedKeys.v39525, maskMove591), (EN.Certificate.SharedKeys.v40661,
       maskMove1360)]⟩,
     ⟨(blockIndex 111), (blockIndex 275), mark111, mark275, template379, [
       (EN.Certificate.SharedKeys.v39602, maskMove591), (EN.Certificate.SharedKeys.v40689,
       maskMove1360)]⟩,
     ⟨(blockIndex 111), (blockIndex 276), mark111, mark276, template379, [
       (EN.Certificate.SharedKeys.v39593, maskMove591), (EN.Certificate.SharedKeys.v40688,
       maskMove1360)]⟩,
     ⟨(blockIndex 111), (blockIndex 277), mark111, mark277, template379, [
       (EN.Certificate.SharedKeys.v39597, maskMove591), (EN.Certificate.SharedKeys.v40691,
       maskMove1358)]⟩,
     ⟨(blockIndex 111), (blockIndex 278), mark111, mark278, template379, [
       (EN.Certificate.SharedKeys.v39582, maskMove591), (EN.Certificate.SharedKeys.v40678,
       maskMove1360)]⟩,
     ⟨(blockIndex 111), (blockIndex 279), mark111, mark279, template379, [
       (EN.Certificate.SharedKeys.v39575, maskMove591), (EN.Certificate.SharedKeys.v40669,
       maskMove1360)]⟩,
     ⟨(blockIndex 111), (blockIndex 280), mark111, mark280, template379, [
       (EN.Certificate.SharedKeys.v39588, maskMove591), (EN.Certificate.SharedKeys.v40685,
       maskMove1360)]⟩,
     ⟨(blockIndex 111), (blockIndex 281), mark111, mark281, template380, [
       (EN.Certificate.SharedKeys.v40013, maskMove602), (EN.Certificate.SharedKeys.v40735,
       maskMove1373)]⟩] (by checked_rfl)

end Representatives15520

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives15552


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 111), (blockIndex 282), mark111, mark282, template380, [
      (EN.Certificate.SharedKeys.v40025, maskMove602), (EN.Certificate.SharedKeys.v40741,
      maskMove1373)]⟩,
     ⟨(blockIndex 111), (blockIndex 283), mark111, mark283, template380, [
       (EN.Certificate.SharedKeys.v40046, maskMove602), (EN.Certificate.SharedKeys.v40747,
       maskMove1373)]⟩,
     ⟨(blockIndex 111), (blockIndex 284), mark111, mark284, template380, [
       (EN.Certificate.SharedKeys.v40085, maskMove602), (EN.Certificate.SharedKeys.v40752,
       maskMove1373)]⟩,
     ⟨(blockIndex 111), (blockIndex 285), mark111, mark285, template380, [
       (EN.Certificate.SharedKeys.v40081, maskMove602), (EN.Certificate.SharedKeys.v40750,
       maskMove1373)]⟩,
     ⟨(blockIndex 111), (blockIndex 286), mark111, mark286, template380, [
       (EN.Certificate.SharedKeys.v40055, maskMove602), (EN.Certificate.SharedKeys.v40701,
       maskMove1373)]⟩,
     ⟨(blockIndex 111), (blockIndex 287), mark111, mark287, template380, [
       (EN.Certificate.SharedKeys.v40087, maskMove602), (EN.Certificate.SharedKeys.v40754,
       maskMove1373)]⟩,
     ⟨(blockIndex 111), (blockIndex 288), mark111, mark288, template380, [
       (EN.Certificate.SharedKeys.v40070, maskMove602), (EN.Certificate.SharedKeys.v40720,
       maskMove1373)]⟩,
     ⟨(blockIndex 111), (blockIndex 289), mark111, mark289, template380, [
       (EN.Certificate.SharedKeys.v40063, maskMove602), (EN.Certificate.SharedKeys.v40710,
       maskMove1373)]⟩,
     ⟨(blockIndex 111), (blockIndex 290), mark111, mark290, template380, [
       (EN.Certificate.SharedKeys.v40076, maskMove602), (EN.Certificate.SharedKeys.v40729,
       maskMove1373)]⟩,
     ⟨(blockIndex 111), (blockIndex 291), mark111, mark291, template381, [
       (EN.Certificate.SharedKeys.v40118, maskMove605), (EN.Certificate.SharedKeys.v40811,
       maskMove1376)]⟩,
     ⟨(blockIndex 111), (blockIndex 292), mark111, mark292, template381, [
       (EN.Certificate.SharedKeys.v40130, maskMove605), (EN.Certificate.SharedKeys.v40817,
       maskMove1376)]⟩,
     ⟨(blockIndex 111), (blockIndex 293), mark111, mark293, template381, [
       (EN.Certificate.SharedKeys.v40151, maskMove605), (EN.Certificate.SharedKeys.v40823,
       maskMove1376)]⟩,
     ⟨(blockIndex 111), (blockIndex 294), mark111, mark294, template381, [
       (EN.Certificate.SharedKeys.v40105, maskMove605), (EN.Certificate.SharedKeys.v40767,
       maskMove1376)]⟩,
     ⟨(blockIndex 111), (blockIndex 295), mark111, mark295, template381, [
       (EN.Certificate.SharedKeys.v40190, maskMove605), (EN.Certificate.SharedKeys.v40828,
       maskMove1376)]⟩,
     ⟨(blockIndex 111), (blockIndex 296), mark111, mark296, template381, [
       (EN.Certificate.SharedKeys.v40186, maskMove605), (EN.Certificate.SharedKeys.v40826,
       maskMove1376)]⟩,
     ⟨(blockIndex 111), (blockIndex 297), mark111, mark297, template381, [
       (EN.Certificate.SharedKeys.v40160, maskMove605), (EN.Certificate.SharedKeys.v40777,
       maskMove1376)]⟩,
     ⟨(blockIndex 111), (blockIndex 298), mark111, mark298, template381, [
       (EN.Certificate.SharedKeys.v40192, maskMove605), (EN.Certificate.SharedKeys.v40830,
       maskMove1376)]⟩,
     ⟨(blockIndex 111), (blockIndex 299), mark111, mark299, template381, [
       (EN.Certificate.SharedKeys.v40175, maskMove605), (EN.Certificate.SharedKeys.v40796,
       maskMove1376)]⟩,
     ⟨(blockIndex 111), (blockIndex 300), mark111, mark300, template381, [
       (EN.Certificate.SharedKeys.v40168, maskMove605), (EN.Certificate.SharedKeys.v40786,
       maskMove1376)]⟩,
     ⟨(blockIndex 111), (blockIndex 301), mark111, mark301, template381, [
       (EN.Certificate.SharedKeys.v40181, maskMove605), (EN.Certificate.SharedKeys.v40805,
       maskMove1376)]⟩,
     ⟨(blockIndex 112), (blockIndex 112), mark112, mark112, template361, [
       (EN.Certificate.SharedKeys.v21059, maskMove230), (EN.Certificate.SharedKeys.v31222,
       maskMove966)]⟩,
     ⟨(blockIndex 112), (blockIndex 113), mark112, mark113, template361, [
       (EN.Certificate.SharedKeys.v21060, maskMove233), (EN.Certificate.SharedKeys.v31223,
       maskMove967)]⟩,
     ⟨(blockIndex 112), (blockIndex 114), mark112, mark114, template361, [
       (EN.Certificate.SharedKeys.v21061, maskMove230), (EN.Certificate.SharedKeys.v31226,
       maskMove966)]⟩,
     ⟨(blockIndex 112), (blockIndex 115), mark112, mark115, template361, [
       (EN.Certificate.SharedKeys.v21061, maskMove233), (EN.Certificate.SharedKeys.v31225,
       maskMove967)]⟩,
     ⟨(blockIndex 112), (blockIndex 129), mark112, mark129, template362, [
       (EN.Certificate.SharedKeys.v27223, maskMove246), (EN.Certificate.SharedKeys.v36976,
       maskMove977)]⟩,
     ⟨(blockIndex 112), (blockIndex 130), mark112, mark130, template362, [
       (EN.Certificate.SharedKeys.v27224, maskMove246), (EN.Certificate.SharedKeys.v36978,
       maskMove981)]⟩,
     ⟨(blockIndex 112), (blockIndex 131), mark112, mark131, template362, [
       (EN.Certificate.SharedKeys.v27229, maskMove246), (EN.Certificate.SharedKeys.v36980,
       maskMove977)]⟩,
     ⟨(blockIndex 112), (blockIndex 132), mark112, mark132, template362, [
       (EN.Certificate.SharedKeys.v27225, maskMove246), (EN.Certificate.SharedKeys.v36977,
       maskMove977)]⟩,
     ⟨(blockIndex 112), (blockIndex 133), mark112, mark133, template363, [
       (EN.Certificate.SharedKeys.v31021, maskMove264), (EN.Certificate.SharedKeys.v38030,
       maskMove997)]⟩,
     ⟨(blockIndex 112), (blockIndex 134), mark112, mark134, template363, [
       (EN.Certificate.SharedKeys.v31032, maskMove264), (EN.Certificate.SharedKeys.v38037,
       maskMove997)]⟩,
     ⟨(blockIndex 112), (blockIndex 135), mark112, mark135, template363, [
       (EN.Certificate.SharedKeys.v31051, maskMove264), (EN.Certificate.SharedKeys.v38044,
       maskMove997)]⟩,
     ⟨(blockIndex 112), (blockIndex 136), mark112, mark136, template363, [
       (EN.Certificate.SharedKeys.v31060, maskMove264), (EN.Certificate.SharedKeys.v38050,
       maskMove997)]⟩] (by checked_rfl)

end Representatives15552

namespace Representatives15584


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 112), (blockIndex 137), mark112, mark137, template363, [
      (EN.Certificate.SharedKeys.v31059, maskMove264), (EN.Certificate.SharedKeys.v38048,
      maskMove997)]⟩,
     ⟨(blockIndex 112), (blockIndex 138), mark112, mark138, template363, [
       (EN.Certificate.SharedKeys.v31061, maskMove264), (EN.Certificate.SharedKeys.v38049,
       maskMove997)]⟩,
     ⟨(blockIndex 112), (blockIndex 139), mark112, mark139, template363, [
       (EN.Certificate.SharedKeys.v31063, maskMove264), (EN.Certificate.SharedKeys.v38052,
       maskMove997)]⟩,
     ⟨(blockIndex 112), (blockIndex 140), mark112, mark140, template363, [
       (EN.Certificate.SharedKeys.v31066, maskMove264), (EN.Certificate.SharedKeys.v38053,
       maskMove997)]⟩,
     ⟨(blockIndex 112), (blockIndex 141), mark112, mark141, template363, [
       (EN.Certificate.SharedKeys.v31064, maskMove264), (EN.Certificate.SharedKeys.v38051,
       maskMove997)]⟩,
     ⟨(blockIndex 112), (blockIndex 142), mark112, mark142, template364, [
       (EN.Certificate.SharedKeys.v31189, maskMove267), (EN.Certificate.SharedKeys.v38070,
       maskMove1003)]⟩,
     ⟨(blockIndex 112), (blockIndex 143), mark112, mark143, template364, [
       (EN.Certificate.SharedKeys.v31199, maskMove267), (EN.Certificate.SharedKeys.v38079,
       maskMove1003)]⟩,
     ⟨(blockIndex 112), (blockIndex 144), mark112, mark144, template364, [
       (EN.Certificate.SharedKeys.v31216, maskMove267), (EN.Certificate.SharedKeys.v38086,
       maskMove1003)]⟩,
     ⟨(blockIndex 112), (blockIndex 145), mark112, mark145, template364, [
       (EN.Certificate.SharedKeys.v31199, maskMove268), (EN.Certificate.SharedKeys.v38072,
       maskMove1005)]⟩,
     ⟨(blockIndex 112), (blockIndex 146), mark112, mark146, template364, [
       (EN.Certificate.SharedKeys.v31223, maskMove267), (EN.Certificate.SharedKeys.v38094,
       maskMove1003)]⟩,
     ⟨(blockIndex 112), (blockIndex 147), mark112, mark147, template364, [
       (EN.Certificate.SharedKeys.v31222, maskMove267), (EN.Certificate.SharedKeys.v38093,
       maskMove1003)]⟩,
     ⟨(blockIndex 112), (blockIndex 148), mark112, mark148, template364, [
       (EN.Certificate.SharedKeys.v31223, maskMove268), (EN.Certificate.SharedKeys.v38090,
       maskMove1003)]⟩,
     ⟨(blockIndex 112), (blockIndex 149), mark112, mark149, template364, [
       (EN.Certificate.SharedKeys.v31225, maskMove267), (EN.Certificate.SharedKeys.v38097,
       maskMove1003)]⟩,
     ⟨(blockIndex 112), (blockIndex 150), mark112, mark150, template364, [
       (EN.Certificate.SharedKeys.v31227, maskMove267), (EN.Certificate.SharedKeys.v38096,
       maskMove1003)]⟩,
     ⟨(blockIndex 112), (blockIndex 151), mark112, mark151, template364, [
       (EN.Certificate.SharedKeys.v31225, maskMove268), (EN.Certificate.SharedKeys.v38095,
       maskMove1003)]⟩,
     ⟨(blockIndex 112), (blockIndex 152), mark112, mark152, template365, [
       (EN.Certificate.SharedKeys.v09198, maskMove23)]⟩,
     ⟨(blockIndex 112), (blockIndex 153), mark112, mark153, template366, [
       (EN.Certificate.SharedKeys.v34719, maskMove370), (EN.Certificate.SharedKeys.v38500,
       maskMove1123)]⟩,
     ⟨(blockIndex 112), (blockIndex 154), mark112, mark154, template365, [
       (EN.Certificate.SharedKeys.v09238, maskMove23)]⟩,
     ⟨(blockIndex 112), (blockIndex 155), mark112, mark155, template366, [
       (EN.Certificate.SharedKeys.v34731, maskMove370), (EN.Certificate.SharedKeys.v38515,
       maskMove1123)]⟩,
     ⟨(blockIndex 112), (blockIndex 156), mark112, mark156, template365, [
       (EN.Certificate.SharedKeys.v09279, maskMove23)]⟩,
     ⟨(blockIndex 112), (blockIndex 157), mark112, mark157, template366, [
       (EN.Certificate.SharedKeys.v34725, maskMove370), (EN.Certificate.SharedKeys.v38522,
       maskMove1123)]⟩,
     ⟨(blockIndex 112), (blockIndex 158), mark112, mark158, template365, [
       (EN.Certificate.SharedKeys.v09305, maskMove23)]⟩,
     ⟨(blockIndex 112), (blockIndex 159), mark112, mark159, template366, [
       (EN.Certificate.SharedKeys.v34738, maskMove370), (EN.Certificate.SharedKeys.v38529,
       maskMove1124)]⟩,
     ⟨(blockIndex 112), (blockIndex 160), mark112, mark160, template365, [
       (EN.Certificate.SharedKeys.v09299, maskMove23)]⟩,
     ⟨(blockIndex 112), (blockIndex 161), mark112, mark161, template366, [
       (EN.Certificate.SharedKeys.v34737, maskMove370), (EN.Certificate.SharedKeys.v38528,
       maskMove1123)]⟩,
     ⟨(blockIndex 112), (blockIndex 162), mark112, mark162, template365, [
       (EN.Certificate.SharedKeys.v09312, maskMove23)]⟩,
     ⟨(blockIndex 112), (blockIndex 163), mark112, mark163, template366, [
       (EN.Certificate.SharedKeys.v34739, maskMove370), (EN.Certificate.SharedKeys.v38530,
       maskMove1123)]⟩,
     ⟨(blockIndex 112), (blockIndex 164), mark112, mark164, template366, [
       (EN.Certificate.SharedKeys.v34740, maskMove370), (EN.Certificate.SharedKeys.v38526,
       maskMove1123)]⟩,
     ⟨(blockIndex 112), (blockIndex 165), mark112, mark165, template367, [
       (EN.Certificate.SharedKeys.v34802, maskMove374), (EN.Certificate.SharedKeys.v38550,
       maskMove1126)]⟩,
     ⟨(blockIndex 112), (blockIndex 166), mark112, mark166, template367, [
       (EN.Certificate.SharedKeys.v34815, maskMove374), (EN.Certificate.SharedKeys.v38569,
       maskMove1126)]⟩,
     ⟨(blockIndex 112), (blockIndex 167), mark112, mark167, template367, [
       (EN.Certificate.SharedKeys.v34809, maskMove374), (EN.Certificate.SharedKeys.v38577,
       maskMove1126)]⟩,
     ⟨(blockIndex 112), (blockIndex 168), mark112, mark168, template367, [
       (EN.Certificate.SharedKeys.v34809, maskMove375), (EN.Certificate.SharedKeys.v38539,
       maskMove1126)]⟩] (by checked_rfl)

end Representatives15584

end EN.Certificate.ReplayFlagActions.Block339
end
end
end
end

/- ENReplay.Batches.GroupedProofsBlock339.B0014 -/
section
section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives15616


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 112), (blockIndex 169), mark112, mark169, template367, [
      (EN.Certificate.SharedKeys.v34822, maskMove374), (EN.Certificate.SharedKeys.v38597,
      maskMove1126)]⟩,
     ⟨(blockIndex 112), (blockIndex 170), mark112, mark170, template367, [
       (EN.Certificate.SharedKeys.v34821, maskMove374), (EN.Certificate.SharedKeys.v38595,
       maskMove1126)]⟩,
     ⟨(blockIndex 112), (blockIndex 171), mark112, mark171, template367, [
       (EN.Certificate.SharedKeys.v34823, maskMove374), (EN.Certificate.SharedKeys.v38599,
       maskMove1126)]⟩,
     ⟨(blockIndex 112), (blockIndex 172), mark112, mark172, template367, [
       (EN.Certificate.SharedKeys.v34824, maskMove374), (EN.Certificate.SharedKeys.v38590,
       maskMove1126)]⟩,
     ⟨(blockIndex 112), (blockIndex 173), mark112, mark173, template368, [
       (EN.Certificate.SharedKeys.v34962, maskMove383), (EN.Certificate.SharedKeys.v39274,
       maskMove1134)]⟩,
     ⟨(blockIndex 112), (blockIndex 174), mark112, mark174, template368, [
       (EN.Certificate.SharedKeys.v34973, maskMove383), (EN.Certificate.SharedKeys.v39295,
       maskMove1134)]⟩,
     ⟨(blockIndex 112), (blockIndex 175), mark112, mark175, template368, [
       (EN.Certificate.SharedKeys.v34972, maskMove383), (EN.Certificate.SharedKeys.v39304,
       maskMove1134)]⟩,
     ⟨(blockIndex 112), (blockIndex 176), mark112, mark176, template368, [
       (EN.Certificate.SharedKeys.v34971, maskMove383), (EN.Certificate.SharedKeys.v39332,
       maskMove1134)]⟩,
     ⟨(blockIndex 112), (blockIndex 177), mark112, mark177, template368, [
       (EN.Certificate.SharedKeys.v34969, maskMove383), (EN.Certificate.SharedKeys.v39330,
       maskMove1134)]⟩,
     ⟨(blockIndex 112), (blockIndex 178), mark112, mark178, template368, [
       (EN.Certificate.SharedKeys.v34970, maskMove383), (EN.Certificate.SharedKeys.v39312,
       maskMove1134)]⟩,
     ⟨(blockIndex 112), (blockIndex 179), mark112, mark179, template368, [
       (EN.Certificate.SharedKeys.v34974, maskMove383), (EN.Certificate.SharedKeys.v39334,
       maskMove1134)]⟩,
     ⟨(blockIndex 112), (blockIndex 180), mark112, mark180, template368, [
       (EN.Certificate.SharedKeys.v34975, maskMove383), (EN.Certificate.SharedKeys.v39325,
       maskMove1134)]⟩,
     ⟨(blockIndex 112), (blockIndex 181), mark112, mark181, template369, [
       (EN.Certificate.SharedKeys.v35296, maskMove386), (EN.Certificate.SharedKeys.v39365,
       maskMove1137)]⟩,
     ⟨(blockIndex 112), (blockIndex 182), mark112, mark182, template369, [
       (EN.Certificate.SharedKeys.v35318, maskMove386), (EN.Certificate.SharedKeys.v39386,
       maskMove1137)]⟩,
     ⟨(blockIndex 112), (blockIndex 183), mark112, mark183, template369, [
       (EN.Certificate.SharedKeys.v35311, maskMove386), (EN.Certificate.SharedKeys.v39395,
       maskMove1137)]⟩,
     ⟨(blockIndex 112), (blockIndex 184), mark112, mark184, template369, [
       (EN.Certificate.SharedKeys.v35304, maskMove386), (EN.Certificate.SharedKeys.v39353,
       maskMove1137)]⟩,
     ⟨(blockIndex 112), (blockIndex 185), mark112, mark185, template369, [
       (EN.Certificate.SharedKeys.v35327, maskMove386), (EN.Certificate.SharedKeys.v39423,
       maskMove1137)]⟩,
     ⟨(blockIndex 112), (blockIndex 186), mark112, mark186, template369, [
       (EN.Certificate.SharedKeys.v35325, maskMove386), (EN.Certificate.SharedKeys.v39421,
       maskMove1137)]⟩,
     ⟨(blockIndex 112), (blockIndex 187), mark112, mark187, template369, [
       (EN.Certificate.SharedKeys.v35326, maskMove386), (EN.Certificate.SharedKeys.v39403,
       maskMove1137)]⟩,
     ⟨(blockIndex 112), (blockIndex 188), mark112, mark188, template369, [
       (EN.Certificate.SharedKeys.v35328, maskMove386), (EN.Certificate.SharedKeys.v39425,
       maskMove1137)]⟩,
     ⟨(blockIndex 112), (blockIndex 189), mark112, mark189, template369, [
       (EN.Certificate.SharedKeys.v35329, maskMove386), (EN.Certificate.SharedKeys.v39416,
       maskMove1137)]⟩,
     ⟨(blockIndex 112), (blockIndex 190), mark112, mark190, template370, [
       (EN.Certificate.SharedKeys.v38500, maskMove421), (EN.Certificate.SharedKeys.v40370,
       maskMove1160)]⟩,
     ⟨(blockIndex 112), (blockIndex 191), mark112, mark191, template370, [
       (EN.Certificate.SharedKeys.v38509, maskMove421), (EN.Certificate.SharedKeys.v40379,
       maskMove1160)]⟩,
     ⟨(blockIndex 112), (blockIndex 192), mark112, mark192, template370, [
       (EN.Certificate.SharedKeys.v38522, maskMove421), (EN.Certificate.SharedKeys.v40387,
       maskMove1160)]⟩,
     ⟨(blockIndex 112), (blockIndex 193), mark112, mark193, template370, [
       (EN.Certificate.SharedKeys.v38502, maskMove422), (EN.Certificate.SharedKeys.v40403,
       maskMove1160)]⟩,
     ⟨(blockIndex 112), (blockIndex 194), mark112, mark194, template370, [
       (EN.Certificate.SharedKeys.v38528, maskMove421), (EN.Certificate.SharedKeys.v40402,
       maskMove1160)]⟩,
     ⟨(blockIndex 112), (blockIndex 195), mark112, mark195, template370, [
       (EN.Certificate.SharedKeys.v38516, maskMove422), (EN.Certificate.SharedKeys.v40404,
       maskMove1160)]⟩,
     ⟨(blockIndex 112), (blockIndex 196), mark112, mark196, template370, [
       (EN.Certificate.SharedKeys.v38523, maskMove422), (EN.Certificate.SharedKeys.v40393,
       maskMove1160)]⟩,
     ⟨(blockIndex 112), (blockIndex 197), mark112, mark197, template370, [
       (EN.Certificate.SharedKeys.v38526, maskMove421), (EN.Certificate.SharedKeys.v40399,
       maskMove1160)]⟩,
     ⟨(blockIndex 112), (blockIndex 198), mark112, mark198, template371, [
       (EN.Certificate.SharedKeys.v38550, maskMove425), (EN.Certificate.SharedKeys.v40425,
       maskMove1163)]⟩,
     ⟨(blockIndex 112), (blockIndex 199), mark112, mark199, template371, [
       (EN.Certificate.SharedKeys.v38560, maskMove425), (EN.Certificate.SharedKeys.v40434,
       maskMove1163)]⟩,
     ⟨(blockIndex 112), (blockIndex 200), mark112, mark200, template371, [
       (EN.Certificate.SharedKeys.v38577, maskMove425), (EN.Certificate.SharedKeys.v40442,
       maskMove1163)]⟩] (by checked_rfl)

end Representatives15616

namespace Representatives15648


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 112), (blockIndex 201), mark112, mark201, template371, [
      (EN.Certificate.SharedKeys.v38539, maskMove425), (EN.Certificate.SharedKeys.v40417,
      maskMove1163)]⟩,
     ⟨(blockIndex 112), (blockIndex 202), mark112, mark202, template371, [
       (EN.Certificate.SharedKeys.v38596, maskMove425), (EN.Certificate.SharedKeys.v40458,
       maskMove1163)]⟩,
     ⟨(blockIndex 112), (blockIndex 203), mark112, mark203, template371, [
       (EN.Certificate.SharedKeys.v38595, maskMove425), (EN.Certificate.SharedKeys.v40457,
       maskMove1163)]⟩,
     ⟨(blockIndex 112), (blockIndex 204), mark112, mark204, template371, [
       (EN.Certificate.SharedKeys.v38598, maskMove425), (EN.Certificate.SharedKeys.v40459,
       maskMove1163)]⟩,
     ⟨(blockIndex 112), (blockIndex 205), mark112, mark205, template371, [
       (EN.Certificate.SharedKeys.v38584, maskMove425), (EN.Certificate.SharedKeys.v40448,
       maskMove1163)]⟩,
     ⟨(blockIndex 112), (blockIndex 206), mark112, mark206, template371, [
       (EN.Certificate.SharedKeys.v38590, maskMove425), (EN.Certificate.SharedKeys.v40454,
       maskMove1163)]⟩,
     ⟨(blockIndex 112), (blockIndex 207), mark112, mark207, template372, [
       (EN.Certificate.SharedKeys.v39274, maskMove439), (EN.Certificate.SharedKeys.v40556,
       maskMove1180)]⟩,
     ⟨(blockIndex 112), (blockIndex 208), mark112, mark208, template372, [
       (EN.Certificate.SharedKeys.v39285, maskMove439), (EN.Certificate.SharedKeys.v40565,
       maskMove1180)]⟩,
     ⟨(blockIndex 112), (blockIndex 209), mark112, mark209, template372, [
       (EN.Certificate.SharedKeys.v39304, maskMove439), (EN.Certificate.SharedKeys.v40572,
       maskMove1180)]⟩,
     ⟨(blockIndex 112), (blockIndex 210), mark112, mark210, template372, [
       (EN.Certificate.SharedKeys.v39331, maskMove439), (EN.Certificate.SharedKeys.v40576,
       maskMove1180)]⟩,
     ⟨(blockIndex 112), (blockIndex 211), mark112, mark211, template372, [
       (EN.Certificate.SharedKeys.v39330, maskMove439), (EN.Certificate.SharedKeys.v40575,
       maskMove1180)]⟩,
     ⟨(blockIndex 112), (blockIndex 212), mark112, mark212, template372, [
       (EN.Certificate.SharedKeys.v39312, maskMove439), (EN.Certificate.SharedKeys.v40556,
       maskMove1182)]⟩,
     ⟨(blockIndex 112), (blockIndex 213), mark112, mark213, template372, [
       (EN.Certificate.SharedKeys.v39333, maskMove439), (EN.Certificate.SharedKeys.v40577,
       maskMove1180)]⟩,
     ⟨(blockIndex 112), (blockIndex 214), mark112, mark214, template372, [
       (EN.Certificate.SharedKeys.v39319, maskMove439), (EN.Certificate.SharedKeys.v40565,
       maskMove1182)]⟩,
     ⟨(blockIndex 112), (blockIndex 215), mark112, mark215, template372, [
       (EN.Certificate.SharedKeys.v39325, maskMove439), (EN.Certificate.SharedKeys.v40572,
       maskMove1182)]⟩,
     ⟨(blockIndex 112), (blockIndex 216), mark112, mark216, template373, [
       (EN.Certificate.SharedKeys.v39365, maskMove442), (EN.Certificate.SharedKeys.v40597,
       maskMove1185)]⟩,
     ⟨(blockIndex 112), (blockIndex 217), mark112, mark217, template373, [
       (EN.Certificate.SharedKeys.v39376, maskMove442), (EN.Certificate.SharedKeys.v40606,
       maskMove1185)]⟩,
     ⟨(blockIndex 112), (blockIndex 218), mark112, mark218, template373, [
       (EN.Certificate.SharedKeys.v39395, maskMove442), (EN.Certificate.SharedKeys.v40613,
       maskMove1185)]⟩,
     ⟨(blockIndex 112), (blockIndex 219), mark112, mark219, template373, [
       (EN.Certificate.SharedKeys.v39353, maskMove442), (EN.Certificate.SharedKeys.v40588,
       maskMove1185)]⟩,
     ⟨(blockIndex 112), (blockIndex 220), mark112, mark220, template373, [
       (EN.Certificate.SharedKeys.v39422, maskMove442), (EN.Certificate.SharedKeys.v40617,
       maskMove1185)]⟩,
     ⟨(blockIndex 112), (blockIndex 221), mark112, mark221, template373, [
       (EN.Certificate.SharedKeys.v39421, maskMove442), (EN.Certificate.SharedKeys.v40616,
       maskMove1185)]⟩,
     ⟨(blockIndex 112), (blockIndex 222), mark112, mark222, template373, [
       (EN.Certificate.SharedKeys.v39403, maskMove442), (EN.Certificate.SharedKeys.v40597,
       maskMove1187)]⟩,
     ⟨(blockIndex 112), (blockIndex 223), mark112, mark223, template373, [
       (EN.Certificate.SharedKeys.v39424, maskMove442), (EN.Certificate.SharedKeys.v40618,
       maskMove1185)]⟩,
     ⟨(blockIndex 112), (blockIndex 224), mark112, mark224, template373, [
       (EN.Certificate.SharedKeys.v39410, maskMove442), (EN.Certificate.SharedKeys.v40606,
       maskMove1187)]⟩,
     ⟨(blockIndex 112), (blockIndex 225), mark112, mark225, template373, [
       (EN.Certificate.SharedKeys.v39416, maskMove442), (EN.Certificate.SharedKeys.v40613,
       maskMove1187)]⟩,
     ⟨(blockIndex 112), (blockIndex 226), mark112, mark226, template374, [
       (EN.Certificate.SharedKeys.v35197, maskMove539), (EN.Certificate.SharedKeys.v39443,
       maskMove1306)]⟩,
     ⟨(blockIndex 112), (blockIndex 227), mark112, mark227, template374, [
       (EN.Certificate.SharedKeys.v35199, maskMove541), (EN.Certificate.SharedKeys.v39464,
       maskMove1306)]⟩,
     ⟨(blockIndex 112), (blockIndex 228), mark112, mark228, template374, [
       (EN.Certificate.SharedKeys.v35198, maskMove541), (EN.Certificate.SharedKeys.v39473,
       maskMove1306)]⟩,
     ⟨(blockIndex 112), (blockIndex 229), mark112, mark229, template374, [
       (EN.Certificate.SharedKeys.v35200, maskMove541), (EN.Certificate.SharedKeys.v39503,
       maskMove1306)]⟩,
     ⟨(blockIndex 112), (blockIndex 230), mark112, mark230, template374, [
       (EN.Certificate.SharedKeys.v35194, maskMove541), (EN.Certificate.SharedKeys.v39499,
       maskMove1306)]⟩,
     ⟨(blockIndex 112), (blockIndex 231), mark112, mark231, template374, [
       (EN.Certificate.SharedKeys.v35196, maskMove541), (EN.Certificate.SharedKeys.v39501,
       maskMove1306)]⟩,
     ⟨(blockIndex 112), (blockIndex 232), mark112, mark232, template374, [
       (EN.Certificate.SharedKeys.v35195, maskMove541), (EN.Certificate.SharedKeys.v39481,
       maskMove1306)]⟩] (by checked_rfl)

end Representatives15648

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives15680


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 112), (blockIndex 233), mark112, mark233, template374, [
      (EN.Certificate.SharedKeys.v35201, maskMove541), (EN.Certificate.SharedKeys.v39494,
      maskMove1306)]⟩,
     ⟨(blockIndex 112), (blockIndex 234), mark112, mark234, template375, [
       (EN.Certificate.SharedKeys.v35347, maskMove544), (EN.Certificate.SharedKeys.v39534,
       maskMove1309)]⟩,
     ⟨(blockIndex 112), (blockIndex 235), mark112, mark235, template375, [
       (EN.Certificate.SharedKeys.v35369, maskMove544), (EN.Certificate.SharedKeys.v39555,
       maskMove1309)]⟩,
     ⟨(blockIndex 112), (blockIndex 236), mark112, mark236, template375, [
       (EN.Certificate.SharedKeys.v35362, maskMove544), (EN.Certificate.SharedKeys.v39564,
       maskMove1309)]⟩,
     ⟨(blockIndex 112), (blockIndex 237), mark112, mark237, template375, [
       (EN.Certificate.SharedKeys.v35355, maskMove544), (EN.Certificate.SharedKeys.v39522,
       maskMove1309)]⟩,
     ⟨(blockIndex 112), (blockIndex 238), mark112, mark238, template375, [
       (EN.Certificate.SharedKeys.v35379, maskMove544), (EN.Certificate.SharedKeys.v39594,
       maskMove1309)]⟩,
     ⟨(blockIndex 112), (blockIndex 239), mark112, mark239, template375, [
       (EN.Certificate.SharedKeys.v35376, maskMove544), (EN.Certificate.SharedKeys.v39590,
       maskMove1309)]⟩,
     ⟨(blockIndex 112), (blockIndex 240), mark112, mark240, template375, [
       (EN.Certificate.SharedKeys.v35378, maskMove544), (EN.Certificate.SharedKeys.v39592,
       maskMove1309)]⟩,
     ⟨(blockIndex 112), (blockIndex 241), mark112, mark241, template375, [
       (EN.Certificate.SharedKeys.v35377, maskMove544), (EN.Certificate.SharedKeys.v39572,
       maskMove1309)]⟩,
     ⟨(blockIndex 112), (blockIndex 242), mark112, mark242, template375, [
       (EN.Certificate.SharedKeys.v35380, maskMove544), (EN.Certificate.SharedKeys.v39585,
       maskMove1309)]⟩,
     ⟨(blockIndex 112), (blockIndex 243), mark112, mark243, template376, [
       (EN.Certificate.SharedKeys.v35912, maskMove551), (EN.Certificate.SharedKeys.v40012,
       maskMove1316)]⟩,
     ⟨(blockIndex 112), (blockIndex 244), mark112, mark244, template376, [
       (EN.Certificate.SharedKeys.v35928, maskMove551), (EN.Certificate.SharedKeys.v40035,
       maskMove1316)]⟩,
     ⟨(blockIndex 112), (blockIndex 245), mark112, mark245, template376, [
       (EN.Certificate.SharedKeys.v35920, maskMove551), (EN.Certificate.SharedKeys.v40045,
       maskMove1316)]⟩,
     ⟨(blockIndex 112), (blockIndex 246), mark112, mark246, template376, [
       (EN.Certificate.SharedKeys.v35938, maskMove551), (EN.Certificate.SharedKeys.v40082,
       maskMove1316)]⟩,
     ⟨(blockIndex 112), (blockIndex 247), mark112, mark247, template376, [
       (EN.Certificate.SharedKeys.v35936, maskMove551), (EN.Certificate.SharedKeys.v40080,
       maskMove1316)]⟩,
     ⟨(blockIndex 112), (blockIndex 248), mark112, mark248, template376, [
       (EN.Certificate.SharedKeys.v35937, maskMove551), (EN.Certificate.SharedKeys.v40054,
       maskMove1316)]⟩,
     ⟨(blockIndex 112), (blockIndex 249), mark112, mark249, template376, [
       (EN.Certificate.SharedKeys.v35940, maskMove551), (EN.Certificate.SharedKeys.v40084,
       maskMove1316)]⟩,
     ⟨(blockIndex 112), (blockIndex 250), mark112, mark250, template376, [
       (EN.Certificate.SharedKeys.v35939, maskMove551), (EN.Certificate.SharedKeys.v40062,
       maskMove1316)]⟩,
     ⟨(blockIndex 112), (blockIndex 251), mark112, mark251, template376, [
       (EN.Certificate.SharedKeys.v35941, maskMove551), (EN.Certificate.SharedKeys.v40075,
       maskMove1316)]⟩,
     ⟨(blockIndex 112), (blockIndex 252), mark112, mark252, template377, [
       (EN.Certificate.SharedKeys.v36037, maskMove554), (EN.Certificate.SharedKeys.v40117,
       maskMove1318)]⟩,
     ⟨(blockIndex 112), (blockIndex 253), mark112, mark253, template377, [
       (EN.Certificate.SharedKeys.v36062, maskMove554), (EN.Certificate.SharedKeys.v40140,
       maskMove1318)]⟩,
     ⟨(blockIndex 112), (blockIndex 254), mark112, mark254, template377, [
       (EN.Certificate.SharedKeys.v36054, maskMove554), (EN.Certificate.SharedKeys.v40150,
       maskMove1318)]⟩,
     ⟨(blockIndex 112), (blockIndex 255), mark112, mark255, template377, [
       (EN.Certificate.SharedKeys.v36046, maskMove554), (EN.Certificate.SharedKeys.v40104,
       maskMove1318)]⟩,
     ⟨(blockIndex 112), (blockIndex 256), mark112, mark256, template377, [
       (EN.Certificate.SharedKeys.v36072, maskMove554), (EN.Certificate.SharedKeys.v40187,
       maskMove1318)]⟩,
     ⟨(blockIndex 112), (blockIndex 257), mark112, mark257, template377, [
       (EN.Certificate.SharedKeys.v36070, maskMove554), (EN.Certificate.SharedKeys.v40185,
       maskMove1318)]⟩,
     ⟨(blockIndex 112), (blockIndex 258), mark112, mark258, template377, [
       (EN.Certificate.SharedKeys.v36071, maskMove554), (EN.Certificate.SharedKeys.v40159,
       maskMove1318)]⟩,
     ⟨(blockIndex 112), (blockIndex 259), mark112, mark259, template377, [
       (EN.Certificate.SharedKeys.v36074, maskMove554), (EN.Certificate.SharedKeys.v40189,
       maskMove1318)]⟩,
     ⟨(blockIndex 112), (blockIndex 260), mark112, mark260, template377, [
       (EN.Certificate.SharedKeys.v36073, maskMove554), (EN.Certificate.SharedKeys.v40167,
       maskMove1318)]⟩,
     ⟨(blockIndex 112), (blockIndex 261), mark112, mark261, template377, [
       (EN.Certificate.SharedKeys.v36075, maskMove554), (EN.Certificate.SharedKeys.v40180,
       maskMove1318)]⟩,
     ⟨(blockIndex 112), (blockIndex 262), mark112, mark262, template378, [
       (EN.Certificate.SharedKeys.v39443, maskMove586), (EN.Certificate.SharedKeys.v40631,
       maskMove1353)]⟩,
     ⟨(blockIndex 112), (blockIndex 263), mark112, mark263, template378, [
       (EN.Certificate.SharedKeys.v39454, maskMove586), (EN.Certificate.SharedKeys.v40640,
       maskMove1353)]⟩,
     ⟨(blockIndex 112), (blockIndex 264), mark112, mark264, template378, [
       (EN.Certificate.SharedKeys.v39473, maskMove586), (EN.Certificate.SharedKeys.v40647,
       maskMove1353)]⟩] (by checked_rfl)

end Representatives15680

namespace Representatives15712


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 112), (blockIndex 265), mark112, mark265, template378, [
      (EN.Certificate.SharedKeys.v39502, maskMove586), (EN.Certificate.SharedKeys.v40651,
      maskMove1355)]⟩,
     ⟨(blockIndex 112), (blockIndex 266), mark112, mark266, template378, [
       (EN.Certificate.SharedKeys.v39499, maskMove586), (EN.Certificate.SharedKeys.v40650,
       maskMove1353)]⟩,
     ⟨(blockIndex 112), (blockIndex 267), mark112, mark267, template378, [
       (EN.Certificate.SharedKeys.v39500, maskMove586), (EN.Certificate.SharedKeys.v40651,
       maskMove1353)]⟩,
     ⟨(blockIndex 112), (blockIndex 268), mark112, mark268, template378, [
       (EN.Certificate.SharedKeys.v39488, maskMove586), (EN.Certificate.SharedKeys.v40640,
       maskMove1355)]⟩,
     ⟨(blockIndex 112), (blockIndex 269), mark112, mark269, template378, [
       (EN.Certificate.SharedKeys.v39481, maskMove586), (EN.Certificate.SharedKeys.v40631,
       maskMove1355)]⟩,
     ⟨(blockIndex 112), (blockIndex 270), mark112, mark270, template378, [
       (EN.Certificate.SharedKeys.v39494, maskMove586), (EN.Certificate.SharedKeys.v40647,
       maskMove1355)]⟩,
     ⟨(blockIndex 112), (blockIndex 271), mark112, mark271, template379, [
       (EN.Certificate.SharedKeys.v39534, maskMove591), (EN.Certificate.SharedKeys.v40668,
       maskMove1358)]⟩,
     ⟨(blockIndex 112), (blockIndex 272), mark112, mark272, template379, [
       (EN.Certificate.SharedKeys.v39545, maskMove591), (EN.Certificate.SharedKeys.v40677,
       maskMove1358)]⟩,
     ⟨(blockIndex 112), (blockIndex 273), mark112, mark273, template379, [
       (EN.Certificate.SharedKeys.v39564, maskMove591), (EN.Certificate.SharedKeys.v40684,
       maskMove1358)]⟩,
     ⟨(blockIndex 112), (blockIndex 274), mark112, mark274, template379, [
       (EN.Certificate.SharedKeys.v39522, maskMove591), (EN.Certificate.SharedKeys.v40660,
       maskMove1358)]⟩,
     ⟨(blockIndex 112), (blockIndex 275), mark112, mark275, template379, [
       (EN.Certificate.SharedKeys.v39593, maskMove591), (EN.Certificate.SharedKeys.v40688,
       maskMove1360)]⟩,
     ⟨(blockIndex 112), (blockIndex 276), mark112, mark276, template379, [
       (EN.Certificate.SharedKeys.v39590, maskMove591), (EN.Certificate.SharedKeys.v40687,
       maskMove1358)]⟩,
     ⟨(blockIndex 112), (blockIndex 277), mark112, mark277, template379, [
       (EN.Certificate.SharedKeys.v39591, maskMove591), (EN.Certificate.SharedKeys.v40688,
       maskMove1358)]⟩,
     ⟨(blockIndex 112), (blockIndex 278), mark112, mark278, template379, [
       (EN.Certificate.SharedKeys.v39579, maskMove591), (EN.Certificate.SharedKeys.v40677,
       maskMove1360)]⟩,
     ⟨(blockIndex 112), (blockIndex 279), mark112, mark279, template379, [
       (EN.Certificate.SharedKeys.v39572, maskMove591), (EN.Certificate.SharedKeys.v40668,
       maskMove1360)]⟩,
     ⟨(blockIndex 112), (blockIndex 280), mark112, mark280, template379, [
       (EN.Certificate.SharedKeys.v39585, maskMove591), (EN.Certificate.SharedKeys.v40684,
       maskMove1360)]⟩,
     ⟨(blockIndex 112), (blockIndex 281), mark112, mark281, template380, [
       (EN.Certificate.SharedKeys.v40012, maskMove602), (EN.Certificate.SharedKeys.v40734,
       maskMove1373)]⟩,
     ⟨(blockIndex 112), (blockIndex 282), mark112, mark282, template380, [
       (EN.Certificate.SharedKeys.v40024, maskMove602), (EN.Certificate.SharedKeys.v40740,
       maskMove1373)]⟩,
     ⟨(blockIndex 112), (blockIndex 283), mark112, mark283, template380, [
       (EN.Certificate.SharedKeys.v40045, maskMove602), (EN.Certificate.SharedKeys.v40746,
       maskMove1373)]⟩,
     ⟨(blockIndex 112), (blockIndex 284), mark112, mark284, template380, [
       (EN.Certificate.SharedKeys.v40081, maskMove602), (EN.Certificate.SharedKeys.v40750,
       maskMove1373)]⟩,
     ⟨(blockIndex 112), (blockIndex 285), mark112, mark285, template380, [
       (EN.Certificate.SharedKeys.v40080, maskMove602), (EN.Certificate.SharedKeys.v40749,
       maskMove1373)]⟩,
     ⟨(blockIndex 112), (blockIndex 286), mark112, mark286, template380, [
       (EN.Certificate.SharedKeys.v40054, maskMove602), (EN.Certificate.SharedKeys.v40700,
       maskMove1373)]⟩,
     ⟨(blockIndex 112), (blockIndex 287), mark112, mark287, template380, [
       (EN.Certificate.SharedKeys.v40083, maskMove602), (EN.Certificate.SharedKeys.v40751,
       maskMove1373)]⟩,
     ⟨(blockIndex 112), (blockIndex 288), mark112, mark288, template380, [
       (EN.Certificate.SharedKeys.v40069, maskMove602), (EN.Certificate.SharedKeys.v40719,
       maskMove1373)]⟩,
     ⟨(blockIndex 112), (blockIndex 289), mark112, mark289, template380, [
       (EN.Certificate.SharedKeys.v40062, maskMove602), (EN.Certificate.SharedKeys.v40709,
       maskMove1373)]⟩,
     ⟨(blockIndex 112), (blockIndex 290), mark112, mark290, template380, [
       (EN.Certificate.SharedKeys.v40075, maskMove602), (EN.Certificate.SharedKeys.v40728,
       maskMove1373)]⟩,
     ⟨(blockIndex 112), (blockIndex 291), mark112, mark291, template381, [
       (EN.Certificate.SharedKeys.v40117, maskMove605), (EN.Certificate.SharedKeys.v40810,
       maskMove1376)]⟩,
     ⟨(blockIndex 112), (blockIndex 292), mark112, mark292, template381, [
       (EN.Certificate.SharedKeys.v40129, maskMove605), (EN.Certificate.SharedKeys.v40816,
       maskMove1376)]⟩,
     ⟨(blockIndex 112), (blockIndex 293), mark112, mark293, template381, [
       (EN.Certificate.SharedKeys.v40150, maskMove605), (EN.Certificate.SharedKeys.v40822,
       maskMove1376)]⟩,
     ⟨(blockIndex 112), (blockIndex 294), mark112, mark294, template381, [
       (EN.Certificate.SharedKeys.v40104, maskMove605), (EN.Certificate.SharedKeys.v40766,
       maskMove1376)]⟩,
     ⟨(blockIndex 112), (blockIndex 295), mark112, mark295, template381, [
       (EN.Certificate.SharedKeys.v40186, maskMove605), (EN.Certificate.SharedKeys.v40826,
       maskMove1376)]⟩,
     ⟨(blockIndex 112), (blockIndex 296), mark112, mark296, template381, [
       (EN.Certificate.SharedKeys.v40185, maskMove605), (EN.Certificate.SharedKeys.v40825,
       maskMove1376)]⟩] (by checked_rfl)

end Representatives15712

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives15744


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 112), (blockIndex 297), mark112, mark297, template381, [
      (EN.Certificate.SharedKeys.v40159, maskMove605), (EN.Certificate.SharedKeys.v40776,
      maskMove1376)]⟩,
     ⟨(blockIndex 112), (blockIndex 298), mark112, mark298, template381, [
       (EN.Certificate.SharedKeys.v40188, maskMove605), (EN.Certificate.SharedKeys.v40827,
       maskMove1376)]⟩,
     ⟨(blockIndex 112), (blockIndex 299), mark112, mark299, template381, [
       (EN.Certificate.SharedKeys.v40174, maskMove605), (EN.Certificate.SharedKeys.v40795,
       maskMove1376)]⟩,
     ⟨(blockIndex 112), (blockIndex 300), mark112, mark300, template381, [
       (EN.Certificate.SharedKeys.v40167, maskMove605), (EN.Certificate.SharedKeys.v40785,
       maskMove1376)]⟩,
     ⟨(blockIndex 112), (blockIndex 301), mark112, mark301, template381, [
       (EN.Certificate.SharedKeys.v40180, maskMove605), (EN.Certificate.SharedKeys.v40804,
       maskMove1376)]⟩,
     ⟨(blockIndex 113), (blockIndex 113), mark113, mark113, template361, [
       (EN.Certificate.SharedKeys.v21063, maskMove235), (EN.Certificate.SharedKeys.v31229,
       maskMove966)]⟩,
     ⟨(blockIndex 113), (blockIndex 114), mark113, mark114, template361, [
       (EN.Certificate.SharedKeys.v21065, maskMove232), (EN.Certificate.SharedKeys.v31233,
       maskMove966)]⟩,
     ⟨(blockIndex 113), (blockIndex 115), mark113, mark115, template361, [
       (EN.Certificate.SharedKeys.v21065, maskMove234), (EN.Certificate.SharedKeys.v31232,
       maskMove966)]⟩,
     ⟨(blockIndex 113), (blockIndex 129), mark113, mark129, template362, [
       (EN.Certificate.SharedKeys.v27228, maskMove246), (EN.Certificate.SharedKeys.v36979,
       maskMove978)]⟩,
     ⟨(blockIndex 113), (blockIndex 131), mark113, mark131, template362, [
       (EN.Certificate.SharedKeys.v27238, maskMove246), (EN.Certificate.SharedKeys.v36983,
       maskMove983)]⟩,
     ⟨(blockIndex 113), (blockIndex 132), mark113, mark132, template362, [
       (EN.Certificate.SharedKeys.v27233, maskMove246), (EN.Certificate.SharedKeys.v36980,
       maskMove980)]⟩,
     ⟨(blockIndex 113), (blockIndex 133), mark113, mark133, template363, [
       (EN.Certificate.SharedKeys.v31024, maskMove264), (EN.Certificate.SharedKeys.v38031,
       maskMove999)]⟩,
     ⟨(blockIndex 113), (blockIndex 134), mark113, mark134, template363, [
       (EN.Certificate.SharedKeys.v31035, maskMove264), (EN.Certificate.SharedKeys.v38039,
       maskMove997)]⟩,
     ⟨(blockIndex 113), (blockIndex 135), mark113, mark135, template363, [
       (EN.Certificate.SharedKeys.v31054, maskMove264), (EN.Certificate.SharedKeys.v38045,
       maskMove999)]⟩,
     ⟨(blockIndex 113), (blockIndex 136), mark113, mark136, template363, [
       (EN.Certificate.SharedKeys.v31069, maskMove264), (EN.Certificate.SharedKeys.v38055,
       maskMove997)]⟩,
     ⟨(blockIndex 113), (blockIndex 137), mark113, mark137, template363, [
       (EN.Certificate.SharedKeys.v31062, maskMove264), (EN.Certificate.SharedKeys.v38050,
       maskMove999)]⟩,
     ⟨(blockIndex 113), (blockIndex 138), mark113, mark138, template363, [
       (EN.Certificate.SharedKeys.v31075, maskMove264), (EN.Certificate.SharedKeys.v38050,
       maskMove1000)]⟩,
     ⟨(blockIndex 113), (blockIndex 139), mark113, mark139, template363, [
       (EN.Certificate.SharedKeys.v31081, maskMove264), (EN.Certificate.SharedKeys.v38058,
       maskMove999)]⟩,
     ⟨(blockIndex 113), (blockIndex 140), mark113, mark140, template363, [
       (EN.Certificate.SharedKeys.v31084, maskMove264), (EN.Certificate.SharedKeys.v38058,
       maskMove1000)]⟩,
     ⟨(blockIndex 113), (blockIndex 141), mark113, mark141, template363, [
       (EN.Certificate.SharedKeys.v31082, maskMove264), (EN.Certificate.SharedKeys.v38056,
       maskMove999)]⟩,
     ⟨(blockIndex 113), (blockIndex 142), mark113, mark142, template364, [
       (EN.Certificate.SharedKeys.v31191, maskMove267), (EN.Certificate.SharedKeys.v38071,
       maskMove1004)]⟩,
     ⟨(blockIndex 113), (blockIndex 143), mark113, mark143, template364, [
       (EN.Certificate.SharedKeys.v31202, maskMove267), (EN.Certificate.SharedKeys.v38081,
       maskMove1003)]⟩,
     ⟨(blockIndex 113), (blockIndex 144), mark113, mark144, template364, [
       (EN.Certificate.SharedKeys.v31218, maskMove267), (EN.Certificate.SharedKeys.v38087,
       maskMove1004)]⟩,
     ⟨(blockIndex 113), (blockIndex 145), mark113, mark145, template364, [
       (EN.Certificate.SharedKeys.v31202, maskMove268), (EN.Certificate.SharedKeys.v38073,
       maskMove1006)]⟩,
     ⟨(blockIndex 113), (blockIndex 146), mark113, mark146, template364, [
       (EN.Certificate.SharedKeys.v31230, maskMove267), (EN.Certificate.SharedKeys.v38099,
       maskMove1003)]⟩,
     ⟨(blockIndex 113), (blockIndex 147), mark113, mark147, template364, [
       (EN.Certificate.SharedKeys.v31224, maskMove267), (EN.Certificate.SharedKeys.v38094,
       maskMove1004)]⟩,
     ⟨(blockIndex 113), (blockIndex 148), mark113, mark148, template364, [
       (EN.Certificate.SharedKeys.v31230, maskMove268), (EN.Certificate.SharedKeys.v38091,
       maskMove1004)]⟩,
     ⟨(blockIndex 113), (blockIndex 149), mark113, mark149, template364, [
       (EN.Certificate.SharedKeys.v31236, maskMove267), (EN.Certificate.SharedKeys.v38103,
       maskMove1004)]⟩,
     ⟨(blockIndex 113), (blockIndex 150), mark113, mark150, template364, [
       (EN.Certificate.SharedKeys.v31238, maskMove267), (EN.Certificate.SharedKeys.v38101,
       maskMove1004)]⟩,
     ⟨(blockIndex 113), (blockIndex 151), mark113, mark151, template364, [
       (EN.Certificate.SharedKeys.v31236, maskMove268), (EN.Certificate.SharedKeys.v38096,
       maskMove1006)]⟩,
     ⟨(blockIndex 113), (blockIndex 152), mark113, mark152, template365, [
       (EN.Certificate.SharedKeys.v09204, maskMove24)]⟩,
     ⟨(blockIndex 113), (blockIndex 153), mark113, mark153, template366, [
       (EN.Certificate.SharedKeys.v34720, maskMove371), (EN.Certificate.SharedKeys.v38501,
       maskMove1124)]⟩] (by checked_rfl)

end Representatives15744

namespace Representatives15776


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 113), (blockIndex 154), mark113, mark154, template365, [
      (EN.Certificate.SharedKeys.v09252, maskMove23)]⟩,
     ⟨(blockIndex 113), (blockIndex 155), mark113, mark155, template366, [
       (EN.Certificate.SharedKeys.v34733, maskMove370), (EN.Certificate.SharedKeys.v38503,
       maskMove1124)]⟩,
     ⟨(blockIndex 113), (blockIndex 156), mark113, mark156, template365, [
       (EN.Certificate.SharedKeys.v09285, maskMove24)]⟩,
     ⟨(blockIndex 113), (blockIndex 157), mark113, mark157, template366, [
       (EN.Certificate.SharedKeys.v34726, maskMove371), (EN.Certificate.SharedKeys.v38498,
       maskMove1124)]⟩,
     ⟨(blockIndex 113), (blockIndex 158), mark113, mark158, template365, [
       (EN.Certificate.SharedKeys.v09326, maskMove23)]⟩,
     ⟨(blockIndex 113), (blockIndex 159), mark113, mark159, template366, [
       (EN.Certificate.SharedKeys.v34742, maskMove370), (EN.Certificate.SharedKeys.v38500,
       maskMove1124)]⟩,
     ⟨(blockIndex 113), (blockIndex 160), mark113, mark160, template365, [
       (EN.Certificate.SharedKeys.v09305, maskMove24)]⟩,
     ⟨(blockIndex 113), (blockIndex 161), mark113, mark161, template366, [
       (EN.Certificate.SharedKeys.v34738, maskMove371), (EN.Certificate.SharedKeys.v38502,
       maskMove1124)]⟩,
     ⟨(blockIndex 113), (blockIndex 162), mark113, mark162, template365, [
       (EN.Certificate.SharedKeys.v09339, maskMove24)]⟩,
     ⟨(blockIndex 113), (blockIndex 163), mark113, mark163, template366, [
       (EN.Certificate.SharedKeys.v34744, maskMove371), (EN.Certificate.SharedKeys.v38504,
       maskMove1124)]⟩,
     ⟨(blockIndex 113), (blockIndex 164), mark113, mark164, template366, [
       (EN.Certificate.SharedKeys.v34745, maskMove371), (EN.Certificate.SharedKeys.v38499,
       maskMove1124)]⟩,
     ⟨(blockIndex 113), (blockIndex 165), mark113, mark165, template367, [
       (EN.Certificate.SharedKeys.v34803, maskMove376), (EN.Certificate.SharedKeys.v38551,
       maskMove1126)]⟩,
     ⟨(blockIndex 113), (blockIndex 166), mark113, mark166, template367, [
       (EN.Certificate.SharedKeys.v34817, maskMove374), (EN.Certificate.SharedKeys.v38570,
       maskMove1126)]⟩,
     ⟨(blockIndex 113), (blockIndex 167), mark113, mark167, template367, [
       (EN.Certificate.SharedKeys.v34810, maskMove376), (EN.Certificate.SharedKeys.v38578,
       maskMove1126)]⟩,
     ⟨(blockIndex 113), (blockIndex 168), mark113, mark168, template367, [
       (EN.Certificate.SharedKeys.v34810, maskMove377), (EN.Certificate.SharedKeys.v38540,
       maskMove1126)]⟩,
     ⟨(blockIndex 113), (blockIndex 169), mark113, mark169, template367, [
       (EN.Certificate.SharedKeys.v34826, maskMove374), (EN.Certificate.SharedKeys.v38601,
       maskMove1126)]⟩,
     ⟨(blockIndex 113), (blockIndex 170), mark113, mark170, template367, [
       (EN.Certificate.SharedKeys.v34822, maskMove376), (EN.Certificate.SharedKeys.v38596,
       maskMove1126)]⟩,
     ⟨(blockIndex 113), (blockIndex 171), mark113, mark171, template367, [
       (EN.Certificate.SharedKeys.v34828, maskMove376), (EN.Certificate.SharedKeys.v38603,
       maskMove1126)]⟩,
     ⟨(blockIndex 113), (blockIndex 172), mark113, mark172, template367, [
       (EN.Certificate.SharedKeys.v34829, maskMove376), (EN.Certificate.SharedKeys.v38591,
       maskMove1126)]⟩,
     ⟨(blockIndex 113), (blockIndex 173), mark113, mark173, template368, [
       (EN.Certificate.SharedKeys.v34964, maskMove384), (EN.Certificate.SharedKeys.v39275,
       maskMove1134)]⟩,
     ⟨(blockIndex 113), (blockIndex 174), mark113, mark174, template368, [
       (EN.Certificate.SharedKeys.v34986, maskMove384), (EN.Certificate.SharedKeys.v39296,
       maskMove1134)]⟩,
     ⟨(blockIndex 113), (blockIndex 175), mark113, mark175, template368, [
       (EN.Certificate.SharedKeys.v34984, maskMove384), (EN.Certificate.SharedKeys.v39305,
       maskMove1134)]⟩,
     ⟨(blockIndex 113), (blockIndex 176), mark113, mark176, template368, [
       (EN.Certificate.SharedKeys.v34983, maskMove383), (EN.Certificate.SharedKeys.v39336,
       maskMove1134)]⟩,
     ⟨(blockIndex 113), (blockIndex 177), mark113, mark177, template368, [
       (EN.Certificate.SharedKeys.v34971, maskMove384), (EN.Certificate.SharedKeys.v39331,
       maskMove1134)]⟩,
     ⟨(blockIndex 113), (blockIndex 178), mark113, mark178, template368, [
       (EN.Certificate.SharedKeys.v34977, maskMove384), (EN.Certificate.SharedKeys.v39313,
       maskMove1134)]⟩,
     ⟨(blockIndex 113), (blockIndex 179), mark113, mark179, template368, [
       (EN.Certificate.SharedKeys.v34988, maskMove384), (EN.Certificate.SharedKeys.v39338,
       maskMove1134)]⟩,
     ⟨(blockIndex 113), (blockIndex 180), mark113, mark180, template368, [
       (EN.Certificate.SharedKeys.v34989, maskMove384), (EN.Certificate.SharedKeys.v39326,
       maskMove1134)]⟩,
     ⟨(blockIndex 113), (blockIndex 181), mark113, mark181, template369, [
       (EN.Certificate.SharedKeys.v35298, maskMove387), (EN.Certificate.SharedKeys.v39366,
       maskMove1137)]⟩,
     ⟨(blockIndex 113), (blockIndex 182), mark113, mark182, template369, [
       (EN.Certificate.SharedKeys.v35321, maskMove386), (EN.Certificate.SharedKeys.v39387,
       maskMove1137)]⟩,
     ⟨(blockIndex 113), (blockIndex 183), mark113, mark183, template369, [
       (EN.Certificate.SharedKeys.v35313, maskMove387), (EN.Certificate.SharedKeys.v39396,
       maskMove1137)]⟩,
     ⟨(blockIndex 113), (blockIndex 184), mark113, mark184, template369, [
       (EN.Certificate.SharedKeys.v35306, maskMove387), (EN.Certificate.SharedKeys.v39354,
       maskMove1137)]⟩,
     ⟨(blockIndex 113), (blockIndex 185), mark113, mark185, template369, [
       (EN.Certificate.SharedKeys.v35335, maskMove386), (EN.Certificate.SharedKeys.v39427,
       maskMove1137)]⟩] (by checked_rfl)

end Representatives15776

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives15808


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 113), (blockIndex 186), mark113, mark186, template369, [
      (EN.Certificate.SharedKeys.v35327, maskMove387), (EN.Certificate.SharedKeys.v39422,
      maskMove1137)]⟩,
     ⟨(blockIndex 113), (blockIndex 187), mark113, mark187, template369, [
       (EN.Certificate.SharedKeys.v35331, maskMove387), (EN.Certificate.SharedKeys.v39404,
       maskMove1137)]⟩,
     ⟨(blockIndex 113), (blockIndex 188), mark113, mark188, template369, [
       (EN.Certificate.SharedKeys.v35337, maskMove387), (EN.Certificate.SharedKeys.v39429,
       maskMove1137)]⟩,
     ⟨(blockIndex 113), (blockIndex 189), mark113, mark189, template369, [
       (EN.Certificate.SharedKeys.v35338, maskMove387), (EN.Certificate.SharedKeys.v39417,
       maskMove1137)]⟩,
     ⟨(blockIndex 113), (blockIndex 190), mark113, mark190, template370, [
       (EN.Certificate.SharedKeys.v38502, maskMove421), (EN.Certificate.SharedKeys.v40371,
       maskMove1161)]⟩,
     ⟨(blockIndex 113), (blockIndex 191), mark113, mark191, template370, [
       (EN.Certificate.SharedKeys.v38509, maskMove422), (EN.Certificate.SharedKeys.v40381,
       maskMove1160)]⟩,
     ⟨(blockIndex 113), (blockIndex 192), mark113, mark192, template370, [
       (EN.Certificate.SharedKeys.v38523, maskMove421), (EN.Certificate.SharedKeys.v40388,
       maskMove1161)]⟩,
     ⟨(blockIndex 113), (blockIndex 193), mark113, mark193, template370, [
       (EN.Certificate.SharedKeys.v38500, maskMove422), (EN.Certificate.SharedKeys.v40406,
       maskMove1160)]⟩,
     ⟨(blockIndex 113), (blockIndex 194), mark113, mark194, template370, [
       (EN.Certificate.SharedKeys.v38529, maskMove422), (EN.Certificate.SharedKeys.v40403,
       maskMove1161)]⟩,
     ⟨(blockIndex 113), (blockIndex 195), mark113, mark195, template370, [
       (EN.Certificate.SharedKeys.v38515, maskMove422), (EN.Certificate.SharedKeys.v40408,
       maskMove1161)]⟩,
     ⟨(blockIndex 113), (blockIndex 196), mark113, mark196, template370, [
       (EN.Certificate.SharedKeys.v38522, maskMove422), (EN.Certificate.SharedKeys.v40395,
       maskMove1160)]⟩,
     ⟨(blockIndex 113), (blockIndex 197), mark113, mark197, template370, [
       (EN.Certificate.SharedKeys.v38526, maskMove422), (EN.Certificate.SharedKeys.v40400,
       maskMove1161)]⟩,
     ⟨(blockIndex 113), (blockIndex 198), mark113, mark198, template371, [
       (EN.Certificate.SharedKeys.v38552, maskMove425), (EN.Certificate.SharedKeys.v40426,
       maskMove1164)]⟩,
     ⟨(blockIndex 113), (blockIndex 199), mark113, mark199, template371, [
       (EN.Certificate.SharedKeys.v38562, maskMove425), (EN.Certificate.SharedKeys.v40436,
       maskMove1163)]⟩,
     ⟨(blockIndex 113), (blockIndex 200), mark113, mark200, template371, [
       (EN.Certificate.SharedKeys.v38579, maskMove425), (EN.Certificate.SharedKeys.v40443,
       maskMove1164)]⟩,
     ⟨(blockIndex 113), (blockIndex 201), mark113, mark201, template371, [
       (EN.Certificate.SharedKeys.v38541, maskMove425), (EN.Certificate.SharedKeys.v40418,
       maskMove1164)]⟩,
     ⟨(blockIndex 113), (blockIndex 202), mark113, mark202, template371, [
       (EN.Certificate.SharedKeys.v38601, maskMove425), (EN.Certificate.SharedKeys.v40461,
       maskMove1163)]⟩,
     ⟨(blockIndex 113), (blockIndex 203), mark113, mark203, template371, [
       (EN.Certificate.SharedKeys.v38597, maskMove425), (EN.Certificate.SharedKeys.v40458,
       maskMove1164)]⟩,
     ⟨(blockIndex 113), (blockIndex 204), mark113, mark204, template371, [
       (EN.Certificate.SharedKeys.v38605, maskMove425), (EN.Certificate.SharedKeys.v40463,
       maskMove1164)]⟩,
     ⟨(blockIndex 113), (blockIndex 205), mark113, mark205, template371, [
       (EN.Certificate.SharedKeys.v38586, maskMove425), (EN.Certificate.SharedKeys.v40450,
       maskMove1163)]⟩,
     ⟨(blockIndex 113), (blockIndex 206), mark113, mark206, template371, [
       (EN.Certificate.SharedKeys.v38592, maskMove425), (EN.Certificate.SharedKeys.v40455,
       maskMove1164)]⟩,
     ⟨(blockIndex 113), (blockIndex 207), mark113, mark207, template372, [
       (EN.Certificate.SharedKeys.v39276, maskMove439), (EN.Certificate.SharedKeys.v40557,
       maskMove1181)]⟩,
     ⟨(blockIndex 113), (blockIndex 208), mark113, mark208, template372, [
       (EN.Certificate.SharedKeys.v39287, maskMove439), (EN.Certificate.SharedKeys.v40567,
       maskMove1180)]⟩,
     ⟨(blockIndex 113), (blockIndex 209), mark113, mark209, template372, [
       (EN.Certificate.SharedKeys.v39306, maskMove439), (EN.Certificate.SharedKeys.v40573,
       maskMove1181)]⟩,
     ⟨(blockIndex 113), (blockIndex 210), mark113, mark210, template372, [
       (EN.Certificate.SharedKeys.v39336, maskMove439), (EN.Certificate.SharedKeys.v40579,
       maskMove1180)]⟩,
     ⟨(blockIndex 113), (blockIndex 211), mark113, mark211, template372, [
       (EN.Certificate.SharedKeys.v39332, maskMove439), (EN.Certificate.SharedKeys.v40576,
       maskMove1181)]⟩,
     ⟨(blockIndex 113), (blockIndex 212), mark113, mark212, template372, [
       (EN.Certificate.SharedKeys.v39314, maskMove439), (EN.Certificate.SharedKeys.v40557,
       maskMove1183)]⟩,
     ⟨(blockIndex 113), (blockIndex 213), mark113, mark213, template372, [
       (EN.Certificate.SharedKeys.v39340, maskMove439), (EN.Certificate.SharedKeys.v40581,
       maskMove1181)]⟩,
     ⟨(blockIndex 113), (blockIndex 214), mark113, mark214, template372, [
       (EN.Certificate.SharedKeys.v39321, maskMove439), (EN.Certificate.SharedKeys.v40567,
       maskMove1182)]⟩,
     ⟨(blockIndex 113), (blockIndex 215), mark113, mark215, template372, [
       (EN.Certificate.SharedKeys.v39327, maskMove439), (EN.Certificate.SharedKeys.v40573,
       maskMove1183)]⟩,
     ⟨(blockIndex 113), (blockIndex 216), mark113, mark216, template373, [
       (EN.Certificate.SharedKeys.v39367, maskMove442), (EN.Certificate.SharedKeys.v40598,
       maskMove1186)]⟩,
     ⟨(blockIndex 113), (blockIndex 217), mark113, mark217, template373, [
       (EN.Certificate.SharedKeys.v39378, maskMove442), (EN.Certificate.SharedKeys.v40608,
       maskMove1185)]⟩] (by checked_rfl)

end Representatives15808

namespace Representatives15840


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 113), (blockIndex 218), mark113, mark218, template373, [
      (EN.Certificate.SharedKeys.v39397, maskMove442), (EN.Certificate.SharedKeys.v40614,
      maskMove1186)]⟩,
     ⟨(blockIndex 113), (blockIndex 219), mark113, mark219, template373, [
       (EN.Certificate.SharedKeys.v39355, maskMove442), (EN.Certificate.SharedKeys.v40589,
       maskMove1186)]⟩,
     ⟨(blockIndex 113), (blockIndex 220), mark113, mark220, template373, [
       (EN.Certificate.SharedKeys.v39427, maskMove442), (EN.Certificate.SharedKeys.v40620,
       maskMove1185)]⟩,
     ⟨(blockIndex 113), (blockIndex 221), mark113, mark221, template373, [
       (EN.Certificate.SharedKeys.v39423, maskMove442), (EN.Certificate.SharedKeys.v40617,
       maskMove1186)]⟩,
     ⟨(blockIndex 113), (blockIndex 222), mark113, mark222, template373, [
       (EN.Certificate.SharedKeys.v39405, maskMove442), (EN.Certificate.SharedKeys.v40598,
       maskMove1188)]⟩,
     ⟨(blockIndex 113), (blockIndex 223), mark113, mark223, template373, [
       (EN.Certificate.SharedKeys.v39431, maskMove442), (EN.Certificate.SharedKeys.v40622,
       maskMove1186)]⟩,
     ⟨(blockIndex 113), (blockIndex 224), mark113, mark224, template373, [
       (EN.Certificate.SharedKeys.v39412, maskMove442), (EN.Certificate.SharedKeys.v40608,
       maskMove1187)]⟩,
     ⟨(blockIndex 113), (blockIndex 225), mark113, mark225, template373, [
       (EN.Certificate.SharedKeys.v39418, maskMove442), (EN.Certificate.SharedKeys.v40614,
       maskMove1188)]⟩,
     ⟨(blockIndex 113), (blockIndex 226), mark113, mark226, template374, [
       (EN.Certificate.SharedKeys.v35200, maskMove540), (EN.Certificate.SharedKeys.v39446,
       maskMove1306)]⟩,
     ⟨(blockIndex 113), (blockIndex 227), mark113, mark227, template374, [
       (EN.Certificate.SharedKeys.v35213, maskMove539), (EN.Certificate.SharedKeys.v39467,
       maskMove1306)]⟩,
     ⟨(blockIndex 113), (blockIndex 228), mark113, mark228, template374, [
       (EN.Certificate.SharedKeys.v35206, maskMove540), (EN.Certificate.SharedKeys.v39476,
       maskMove1306)]⟩,
     ⟨(blockIndex 113), (blockIndex 229), mark113, mark229, template374, [
       (EN.Certificate.SharedKeys.v35216, maskMove539), (EN.Certificate.SharedKeys.v39512,
       maskMove1306)]⟩,
     ⟨(blockIndex 113), (blockIndex 230), mark113, mark230, template374, [
       (EN.Certificate.SharedKeys.v35200, maskMove542), (EN.Certificate.SharedKeys.v39502,
       maskMove1306)]⟩,
     ⟨(blockIndex 113), (blockIndex 231), mark113, mark231, template374, [
       (EN.Certificate.SharedKeys.v35213, maskMove541), (EN.Certificate.SharedKeys.v39509,
       maskMove1306)]⟩,
     ⟨(blockIndex 113), (blockIndex 232), mark113, mark232, template374, [
       (EN.Certificate.SharedKeys.v35206, maskMove542), (EN.Certificate.SharedKeys.v39484,
       maskMove1306)]⟩,
     ⟨(blockIndex 113), (blockIndex 233), mark113, mark233, template374, [
       (EN.Certificate.SharedKeys.v35217, maskMove540), (EN.Certificate.SharedKeys.v39497,
       maskMove1306)]⟩,
     ⟨(blockIndex 113), (blockIndex 234), mark113, mark234, template375, [
       (EN.Certificate.SharedKeys.v35350, maskMove545), (EN.Certificate.SharedKeys.v39537,
       maskMove1309)]⟩,
     ⟨(blockIndex 113), (blockIndex 235), mark113, mark235, template375, [
       (EN.Certificate.SharedKeys.v35374, maskMove544), (EN.Certificate.SharedKeys.v39558,
       maskMove1309)]⟩,
     ⟨(blockIndex 113), (blockIndex 236), mark113, mark236, template375, [
       (EN.Certificate.SharedKeys.v35365, maskMove545), (EN.Certificate.SharedKeys.v39567,
       maskMove1309)]⟩,
     ⟨(blockIndex 113), (blockIndex 237), mark113, mark237, template375, [
       (EN.Certificate.SharedKeys.v35358, maskMove545), (EN.Certificate.SharedKeys.v39525,
       maskMove1309)]⟩,
     ⟨(blockIndex 113), (blockIndex 238), mark113, mark238, template375, [
       (EN.Certificate.SharedKeys.v35391, maskMove544), (EN.Certificate.SharedKeys.v39603,
       maskMove1309)]⟩,
     ⟨(blockIndex 113), (blockIndex 239), mark113, mark239, template375, [
       (EN.Certificate.SharedKeys.v35379, maskMove545), (EN.Certificate.SharedKeys.v39593,
       maskMove1309)]⟩,
     ⟨(blockIndex 113), (blockIndex 240), mark113, mark240, template375, [
       (EN.Certificate.SharedKeys.v35388, maskMove544), (EN.Certificate.SharedKeys.v39600,
       maskMove1309)]⟩,
     ⟨(blockIndex 113), (blockIndex 241), mark113, mark241, template375, [
       (EN.Certificate.SharedKeys.v35383, maskMove545), (EN.Certificate.SharedKeys.v39575,
       maskMove1309)]⟩,
     ⟨(blockIndex 113), (blockIndex 242), mark113, mark242, template375, [
       (EN.Certificate.SharedKeys.v35392, maskMove545), (EN.Certificate.SharedKeys.v39588,
       maskMove1309)]⟩,
     ⟨(blockIndex 113), (blockIndex 243), mark113, mark243, template376, [
       (EN.Certificate.SharedKeys.v35914, maskMove552), (EN.Certificate.SharedKeys.v40013,
       maskMove1316)]⟩,
     ⟨(blockIndex 113), (blockIndex 244), mark113, mark244, template376, [
       (EN.Certificate.SharedKeys.v35931, maskMove551), (EN.Certificate.SharedKeys.v40036,
       maskMove1316)]⟩,
     ⟨(blockIndex 113), (blockIndex 245), mark113, mark245, template376, [
       (EN.Certificate.SharedKeys.v35922, maskMove552), (EN.Certificate.SharedKeys.v40046,
       maskMove1316)]⟩,
     ⟨(blockIndex 113), (blockIndex 246), mark113, mark246, template376, [
       (EN.Certificate.SharedKeys.v35948, maskMove551), (EN.Certificate.SharedKeys.v40086,
       maskMove1316)]⟩,
     ⟨(blockIndex 113), (blockIndex 247), mark113, mark247, template376, [
       (EN.Certificate.SharedKeys.v35938, maskMove552), (EN.Certificate.SharedKeys.v40081,
       maskMove1316)]⟩,
     ⟨(blockIndex 113), (blockIndex 248), mark113, mark248, template376, [
       (EN.Certificate.SharedKeys.v35943, maskMove552), (EN.Certificate.SharedKeys.v40055,
       maskMove1316)]⟩,
     ⟨(blockIndex 113), (blockIndex 249), mark113, mark249, template376, [
       (EN.Certificate.SharedKeys.v35951, maskMove552), (EN.Certificate.SharedKeys.v40088,
       maskMove1316)]⟩] (by checked_rfl)

end Representatives15840

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives15872


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 113), (blockIndex 250), mark113, mark250, template376, [
      (EN.Certificate.SharedKeys.v35949, maskMove552), (EN.Certificate.SharedKeys.v40063,
      maskMove1316)]⟩,
     ⟨(blockIndex 113), (blockIndex 251), mark113, mark251, template376, [
       (EN.Certificate.SharedKeys.v35952, maskMove552), (EN.Certificate.SharedKeys.v40076,
       maskMove1316)]⟩,
     ⟨(blockIndex 113), (blockIndex 252), mark113, mark252, template377, [
       (EN.Certificate.SharedKeys.v36039, maskMove555), (EN.Certificate.SharedKeys.v40118,
       maskMove1318)]⟩,
     ⟨(blockIndex 113), (blockIndex 253), mark113, mark253, template377, [
       (EN.Certificate.SharedKeys.v36065, maskMove554), (EN.Certificate.SharedKeys.v40141,
       maskMove1318)]⟩,
     ⟨(blockIndex 113), (blockIndex 254), mark113, mark254, template377, [
       (EN.Certificate.SharedKeys.v36056, maskMove555), (EN.Certificate.SharedKeys.v40151,
       maskMove1318)]⟩,
     ⟨(blockIndex 113), (blockIndex 255), mark113, mark255, template377, [
       (EN.Certificate.SharedKeys.v36048, maskMove555), (EN.Certificate.SharedKeys.v40105,
       maskMove1318)]⟩,
     ⟨(blockIndex 113), (blockIndex 256), mark113, mark256, template377, [
       (EN.Certificate.SharedKeys.v36082, maskMove554), (EN.Certificate.SharedKeys.v40191,
       maskMove1318)]⟩,
     ⟨(blockIndex 113), (blockIndex 257), mark113, mark257, template377, [
       (EN.Certificate.SharedKeys.v36072, maskMove555), (EN.Certificate.SharedKeys.v40186,
       maskMove1318)]⟩,
     ⟨(blockIndex 113), (blockIndex 258), mark113, mark258, template377, [
       (EN.Certificate.SharedKeys.v36077, maskMove555), (EN.Certificate.SharedKeys.v40160,
       maskMove1318)]⟩,
     ⟨(blockIndex 113), (blockIndex 259), mark113, mark259, template377, [
       (EN.Certificate.SharedKeys.v36085, maskMove555), (EN.Certificate.SharedKeys.v40193,
       maskMove1318)]⟩,
     ⟨(blockIndex 113), (blockIndex 260), mark113, mark260, template377, [
       (EN.Certificate.SharedKeys.v36083, maskMove555), (EN.Certificate.SharedKeys.v40168,
       maskMove1318)]⟩,
     ⟨(blockIndex 113), (blockIndex 261), mark113, mark261, template377, [
       (EN.Certificate.SharedKeys.v36086, maskMove555), (EN.Certificate.SharedKeys.v40181,
       maskMove1318)]⟩,
     ⟨(blockIndex 113), (blockIndex 262), mark113, mark262, template378, [
       (EN.Certificate.SharedKeys.v39447, maskMove586), (EN.Certificate.SharedKeys.v40633,
       maskMove1354)]⟩,
     ⟨(blockIndex 113), (blockIndex 263), mark113, mark263, template378, [
       (EN.Certificate.SharedKeys.v39458, maskMove586), (EN.Certificate.SharedKeys.v40644,
       maskMove1353)]⟩,
     ⟨(blockIndex 113), (blockIndex 264), mark113, mark264, template378, [
       (EN.Certificate.SharedKeys.v39477, maskMove586), (EN.Certificate.SharedKeys.v40649,
       maskMove1354)]⟩,
     ⟨(blockIndex 113), (blockIndex 265), mark113, mark265, template378, [
       (EN.Certificate.SharedKeys.v39512, maskMove586), (EN.Certificate.SharedKeys.v40653,
       maskMove1355)]⟩,
     ⟨(blockIndex 113), (blockIndex 266), mark113, mark266, template378, [
       (EN.Certificate.SharedKeys.v39503, maskMove586), (EN.Certificate.SharedKeys.v40651,
       maskMove1356)]⟩,
     ⟨(blockIndex 113), (blockIndex 267), mark113, mark267, template378, [
       (EN.Certificate.SharedKeys.v39507, maskMove586), (EN.Certificate.SharedKeys.v40655,
       maskMove1353)]⟩,
     ⟨(blockIndex 113), (blockIndex 268), mark113, mark268, template378, [
       (EN.Certificate.SharedKeys.v39492, maskMove586), (EN.Certificate.SharedKeys.v40642,
       maskMove1355)]⟩,
     ⟨(blockIndex 113), (blockIndex 269), mark113, mark269, template378, [
       (EN.Certificate.SharedKeys.v39485, maskMove586), (EN.Certificate.SharedKeys.v40632,
       maskMove1356)]⟩,
     ⟨(blockIndex 113), (blockIndex 270), mark113, mark270, template378, [
       (EN.Certificate.SharedKeys.v39498, maskMove586), (EN.Certificate.SharedKeys.v40648,
       maskMove1356)]⟩,
     ⟨(blockIndex 113), (blockIndex 271), mark113, mark271, template379, [
       (EN.Certificate.SharedKeys.v39538, maskMove591), (EN.Certificate.SharedKeys.v40670,
       maskMove1359)]⟩,
     ⟨(blockIndex 113), (blockIndex 272), mark113, mark272, template379, [
       (EN.Certificate.SharedKeys.v39549, maskMove591), (EN.Certificate.SharedKeys.v40681,
       maskMove1358)]⟩,
     ⟨(blockIndex 113), (blockIndex 273), mark113, mark273, template379, [
       (EN.Certificate.SharedKeys.v39568, maskMove591), (EN.Certificate.SharedKeys.v40686,
       maskMove1359)]⟩,
     ⟨(blockIndex 113), (blockIndex 274), mark113, mark274, template379, [
       (EN.Certificate.SharedKeys.v39526, maskMove591), (EN.Certificate.SharedKeys.v40661,
       maskMove1361)]⟩,
     ⟨(blockIndex 113), (blockIndex 275), mark113, mark275, template379, [
       (EN.Certificate.SharedKeys.v39603, maskMove591), (EN.Certificate.SharedKeys.v40690,
       maskMove1360)]⟩,
     ⟨(blockIndex 113), (blockIndex 276), mark113, mark276, template379, [
       (EN.Certificate.SharedKeys.v39594, maskMove591), (EN.Certificate.SharedKeys.v40688,
       maskMove1361)]⟩,
     ⟨(blockIndex 113), (blockIndex 277), mark113, mark277, template379, [
       (EN.Certificate.SharedKeys.v39598, maskMove591), (EN.Certificate.SharedKeys.v40692,
       maskMove1358)]⟩,
     ⟨(blockIndex 113), (blockIndex 278), mark113, mark278, template379, [
       (EN.Certificate.SharedKeys.v39583, maskMove591), (EN.Certificate.SharedKeys.v40679,
       maskMove1360)]⟩,
     ⟨(blockIndex 113), (blockIndex 279), mark113, mark279, template379, [
       (EN.Certificate.SharedKeys.v39576, maskMove591), (EN.Certificate.SharedKeys.v40669,
       maskMove1361)]⟩,
     ⟨(blockIndex 113), (blockIndex 280), mark113, mark280, template379, [
       (EN.Certificate.SharedKeys.v39589, maskMove591), (EN.Certificate.SharedKeys.v40685,
       maskMove1361)]⟩,
     ⟨(blockIndex 113), (blockIndex 281), mark113, mark281, template380, [
       (EN.Certificate.SharedKeys.v40014, maskMove602), (EN.Certificate.SharedKeys.v40735,
       maskMove1374)]⟩] (by checked_rfl)

end Representatives15872

namespace Representatives15904


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 113), (blockIndex 282), mark113, mark282, template380, [
      (EN.Certificate.SharedKeys.v40026, maskMove602), (EN.Certificate.SharedKeys.v40742,
      maskMove1373)]⟩,
     ⟨(blockIndex 113), (blockIndex 283), mark113, mark283, template380, [
       (EN.Certificate.SharedKeys.v40047, maskMove602), (EN.Certificate.SharedKeys.v40747,
       maskMove1374)]⟩,
     ⟨(blockIndex 113), (blockIndex 284), mark113, mark284, template380, [
       (EN.Certificate.SharedKeys.v40086, maskMove602), (EN.Certificate.SharedKeys.v40753,
       maskMove1373)]⟩,
     ⟨(blockIndex 113), (blockIndex 285), mark113, mark285, template380, [
       (EN.Certificate.SharedKeys.v40082, maskMove602), (EN.Certificate.SharedKeys.v40750,
       maskMove1374)]⟩,
     ⟨(blockIndex 113), (blockIndex 286), mark113, mark286, template380, [
       (EN.Certificate.SharedKeys.v40056, maskMove602), (EN.Certificate.SharedKeys.v40701,
       maskMove1374)]⟩,
     ⟨(blockIndex 113), (blockIndex 287), mark113, mark287, template380, [
       (EN.Certificate.SharedKeys.v40090, maskMove602), (EN.Certificate.SharedKeys.v40755,
       maskMove1374)]⟩,
     ⟨(blockIndex 113), (blockIndex 288), mark113, mark288, template380, [
       (EN.Certificate.SharedKeys.v40071, maskMove602), (EN.Certificate.SharedKeys.v40721,
       maskMove1373)]⟩,
     ⟨(blockIndex 113), (blockIndex 289), mark113, mark289, template380, [
       (EN.Certificate.SharedKeys.v40064, maskMove602), (EN.Certificate.SharedKeys.v40710,
       maskMove1374)]⟩,
     ⟨(blockIndex 113), (blockIndex 290), mark113, mark290, template380, [
       (EN.Certificate.SharedKeys.v40077, maskMove602), (EN.Certificate.SharedKeys.v40729,
       maskMove1374)]⟩,
     ⟨(blockIndex 113), (blockIndex 291), mark113, mark291, template381, [
       (EN.Certificate.SharedKeys.v40119, maskMove605), (EN.Certificate.SharedKeys.v40811,
       maskMove1377)]⟩,
     ⟨(blockIndex 113), (blockIndex 292), mark113, mark292, template381, [
       (EN.Certificate.SharedKeys.v40131, maskMove605), (EN.Certificate.SharedKeys.v40818,
       maskMove1376)]⟩,
     ⟨(blockIndex 113), (blockIndex 293), mark113, mark293, template381, [
       (EN.Certificate.SharedKeys.v40152, maskMove605), (EN.Certificate.SharedKeys.v40823,
       maskMove1377)]⟩,
     ⟨(blockIndex 113), (blockIndex 294), mark113, mark294, template381, [
       (EN.Certificate.SharedKeys.v40106, maskMove605), (EN.Certificate.SharedKeys.v40767,
       maskMove1377)]⟩,
     ⟨(blockIndex 113), (blockIndex 295), mark113, mark295, template381, [
       (EN.Certificate.SharedKeys.v40191, maskMove605), (EN.Certificate.SharedKeys.v40829,
       maskMove1376)]⟩,
     ⟨(blockIndex 113), (blockIndex 296), mark113, mark296, template381, [
       (EN.Certificate.SharedKeys.v40187, maskMove605), (EN.Certificate.SharedKeys.v40826,
       maskMove1377)]⟩,
     ⟨(blockIndex 113), (blockIndex 297), mark113, mark297, template381, [
       (EN.Certificate.SharedKeys.v40161, maskMove605), (EN.Certificate.SharedKeys.v40777,
       maskMove1377)]⟩,
     ⟨(blockIndex 113), (blockIndex 298), mark113, mark298, template381, [
       (EN.Certificate.SharedKeys.v40195, maskMove605), (EN.Certificate.SharedKeys.v40831,
       maskMove1377)]⟩,
     ⟨(blockIndex 113), (blockIndex 299), mark113, mark299, template381, [
       (EN.Certificate.SharedKeys.v40176, maskMove605), (EN.Certificate.SharedKeys.v40797,
       maskMove1376)]⟩,
     ⟨(blockIndex 113), (blockIndex 300), mark113, mark300, template381, [
       (EN.Certificate.SharedKeys.v40169, maskMove605), (EN.Certificate.SharedKeys.v40786,
       maskMove1377)]⟩,
     ⟨(blockIndex 113), (blockIndex 301), mark113, mark301, template381, [
       (EN.Certificate.SharedKeys.v40182, maskMove605), (EN.Certificate.SharedKeys.v40805,
       maskMove1377)]⟩,
     ⟨(blockIndex 114), (blockIndex 114), mark114, mark114, template361, [
       (EN.Certificate.SharedKeys.v21066, maskMove230), (EN.Certificate.SharedKeys.v31243,
       maskMove966)]⟩,
     ⟨(blockIndex 114), (blockIndex 115), mark114, mark115, template361, [
       (EN.Certificate.SharedKeys.v21067, maskMove231), (EN.Certificate.SharedKeys.v31241,
       maskMove967)]⟩,
     ⟨(blockIndex 114), (blockIndex 129), mark114, mark129, template362, [
       (EN.Certificate.SharedKeys.v27224, maskMove246), (EN.Certificate.SharedKeys.v36978,
       maskMove981)]⟩,
     ⟨(blockIndex 114), (blockIndex 132), mark114, mark132, template362, [
       (EN.Certificate.SharedKeys.v27226, maskMove247), (EN.Certificate.SharedKeys.v36978,
       maskMove983)]⟩,
     ⟨(blockIndex 114), (blockIndex 133), mark114, mark133, template363, [
       (EN.Certificate.SharedKeys.v31025, maskMove264), (EN.Certificate.SharedKeys.v38033,
       maskMove997)]⟩,
     ⟨(blockIndex 114), (blockIndex 134), mark114, mark134, template363, [
       (EN.Certificate.SharedKeys.v31036, maskMove264), (EN.Certificate.SharedKeys.v38041,
       maskMove997)]⟩,
     ⟨(blockIndex 114), (blockIndex 135), mark114, mark135, template363, [
       (EN.Certificate.SharedKeys.v31055, maskMove264), (EN.Certificate.SharedKeys.v38047,
       maskMove997)]⟩,
     ⟨(blockIndex 114), (blockIndex 136), mark114, mark136, template363, [
       (EN.Certificate.SharedKeys.v31070, maskMove264), (EN.Certificate.SharedKeys.v38057,
       maskMove997)]⟩,
     ⟨(blockIndex 114), (blockIndex 137), mark114, mark137, template363, [
       (EN.Certificate.SharedKeys.v31063, maskMove264), (EN.Certificate.SharedKeys.v38052,
       maskMove997)]⟩,
     ⟨(blockIndex 114), (blockIndex 138), mark114, mark138, template363, [
       (EN.Certificate.SharedKeys.v31076, maskMove264), (EN.Certificate.SharedKeys.v38053,
       maskMove998)]⟩,
     ⟨(blockIndex 114), (blockIndex 139), mark114, mark139, template363, [
       (EN.Certificate.SharedKeys.v31085, maskMove264), (EN.Certificate.SharedKeys.v38061,
       maskMove997)]⟩,
     ⟨(blockIndex 114), (blockIndex 140), mark114, mark140, template363, [
       (EN.Certificate.SharedKeys.v31088, maskMove264), (EN.Certificate.SharedKeys.v38063,
       maskMove997)]⟩] (by checked_rfl)

end Representatives15904

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives15936


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 114), (blockIndex 141), mark114, mark141, template363, [
      (EN.Certificate.SharedKeys.v31086, maskMove264), (EN.Certificate.SharedKeys.v38060,
      maskMove997)]⟩,
     ⟨(blockIndex 114), (blockIndex 142), mark114, mark142, template364, [
       (EN.Certificate.SharedKeys.v31192, maskMove267), (EN.Certificate.SharedKeys.v38074,
       maskMove1003)]⟩,
     ⟨(blockIndex 114), (blockIndex 143), mark114, mark143, template364, [
       (EN.Certificate.SharedKeys.v31203, maskMove267), (EN.Certificate.SharedKeys.v38082,
       maskMove1003)]⟩,
     ⟨(blockIndex 114), (blockIndex 144), mark114, mark144, template364, [
       (EN.Certificate.SharedKeys.v31219, maskMove267), (EN.Certificate.SharedKeys.v38088,
       maskMove1003)]⟩,
     ⟨(blockIndex 114), (blockIndex 145), mark114, mark145, template364, [
       (EN.Certificate.SharedKeys.v31204, maskMove268), (EN.Certificate.SharedKeys.v38074,
       maskMove1005)]⟩,
     ⟨(blockIndex 114), (blockIndex 146), mark114, mark146, template364, [
       (EN.Certificate.SharedKeys.v31231, maskMove267), (EN.Certificate.SharedKeys.v38102,
       maskMove1003)]⟩,
     ⟨(blockIndex 114), (blockIndex 147), mark114, mark147, template364, [
       (EN.Certificate.SharedKeys.v31225, maskMove267), (EN.Certificate.SharedKeys.v38097,
       maskMove1003)]⟩,
     ⟨(blockIndex 114), (blockIndex 148), mark114, mark148, template364, [
       (EN.Certificate.SharedKeys.v31232, maskMove268), (EN.Certificate.SharedKeys.v38092,
       maskMove1003)]⟩,
     ⟨(blockIndex 114), (blockIndex 149), mark114, mark149, template364, [
       (EN.Certificate.SharedKeys.v31239, maskMove267), (EN.Certificate.SharedKeys.v38104,
       maskMove1003)]⟩,
     ⟨(blockIndex 114), (blockIndex 150), mark114, mark150, template364, [
       (EN.Certificate.SharedKeys.v31242, maskMove267), (EN.Certificate.SharedKeys.v38102,
       maskMove1005)]⟩,
     ⟨(blockIndex 114), (blockIndex 151), mark114, mark151, template364, [
       (EN.Certificate.SharedKeys.v31240, maskMove267), (EN.Certificate.SharedKeys.v38097,
       maskMove1005)]⟩,
     ⟨(blockIndex 114), (blockIndex 152), mark114, mark152, template365, [
       (EN.Certificate.SharedKeys.v09211, maskMove23)]⟩,
     ⟨(blockIndex 114), (blockIndex 153), mark114, mark153, template366, [
       (EN.Certificate.SharedKeys.v34721, maskMove370), (EN.Certificate.SharedKeys.v38504,
       maskMove1123)]⟩,
     ⟨(blockIndex 114), (blockIndex 154), mark114, mark154, template365, [
       (EN.Certificate.SharedKeys.v09259, maskMove23)]⟩,
     ⟨(blockIndex 114), (blockIndex 155), mark114, mark155, template366, [
       (EN.Certificate.SharedKeys.v34734, maskMove370), (EN.Certificate.SharedKeys.v38518,
       maskMove1123)]⟩,
     ⟨(blockIndex 114), (blockIndex 156), mark114, mark156, template365, [
       (EN.Certificate.SharedKeys.v09292, maskMove23)]⟩,
     ⟨(blockIndex 114), (blockIndex 157), mark114, mark157, template366, [
       (EN.Certificate.SharedKeys.v34727, maskMove370), (EN.Certificate.SharedKeys.v38524,
       maskMove1123)]⟩,
     ⟨(blockIndex 114), (blockIndex 158), mark114, mark158, template365, [
       (EN.Certificate.SharedKeys.v09332, maskMove23)]⟩,
     ⟨(blockIndex 114), (blockIndex 159), mark114, mark159, template366, [
       (EN.Certificate.SharedKeys.v34743, maskMove370), (EN.Certificate.SharedKeys.v38530,
       maskMove1124)]⟩,
     ⟨(blockIndex 114), (blockIndex 160), mark114, mark160, template365, [
       (EN.Certificate.SharedKeys.v09312, maskMove23)]⟩,
     ⟨(blockIndex 114), (blockIndex 161), mark114, mark161, template366, [
       (EN.Certificate.SharedKeys.v34739, maskMove370), (EN.Certificate.SharedKeys.v38530,
       maskMove1123)]⟩,
     ⟨(blockIndex 114), (blockIndex 162), mark114, mark162, template365, [
       (EN.Certificate.SharedKeys.v09346, maskMove23)]⟩,
     ⟨(blockIndex 114), (blockIndex 163), mark114, mark163, template366, [
       (EN.Certificate.SharedKeys.v34746, maskMove370), (EN.Certificate.SharedKeys.v38531,
       maskMove1124)]⟩,
     ⟨(blockIndex 114), (blockIndex 164), mark114, mark164, template366, [
       (EN.Certificate.SharedKeys.v34748, maskMove370), (EN.Certificate.SharedKeys.v38527,
       maskMove1124)]⟩,
     ⟨(blockIndex 114), (blockIndex 165), mark114, mark165, template367, [
       (EN.Certificate.SharedKeys.v34804, maskMove374), (EN.Certificate.SharedKeys.v38554,
       maskMove1126)]⟩,
     ⟨(blockIndex 114), (blockIndex 166), mark114, mark166, template367, [
       (EN.Certificate.SharedKeys.v34818, maskMove374), (EN.Certificate.SharedKeys.v38573,
       maskMove1126)]⟩,
     ⟨(blockIndex 114), (blockIndex 167), mark114, mark167, template367, [
       (EN.Certificate.SharedKeys.v34811, maskMove374), (EN.Certificate.SharedKeys.v38581,
       maskMove1126)]⟩,
     ⟨(blockIndex 114), (blockIndex 168), mark114, mark168, template367, [
       (EN.Certificate.SharedKeys.v34811, maskMove375), (EN.Certificate.SharedKeys.v38543,
       maskMove1126)]⟩,
     ⟨(blockIndex 114), (blockIndex 169), mark114, mark169, template367, [
       (EN.Certificate.SharedKeys.v34827, maskMove374), (EN.Certificate.SharedKeys.v38606,
       maskMove1126)]⟩,
     ⟨(blockIndex 114), (blockIndex 170), mark114, mark170, template367, [
       (EN.Certificate.SharedKeys.v34823, maskMove374), (EN.Certificate.SharedKeys.v38599,
       maskMove1126)]⟩,
     ⟨(blockIndex 114), (blockIndex 171), mark114, mark171, template367, [
       (EN.Certificate.SharedKeys.v34830, maskMove374), (EN.Certificate.SharedKeys.v38609,
       maskMove1126)]⟩,
     ⟨(blockIndex 114), (blockIndex 172), mark114, mark172, template367, [
       (EN.Certificate.SharedKeys.v34832, maskMove374), (EN.Certificate.SharedKeys.v38594,
       maskMove1126)]⟩] (by checked_rfl)

end Representatives15936

namespace Representatives15968


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 114), (blockIndex 173), mark114, mark173, template368, [
      (EN.Certificate.SharedKeys.v34967, maskMove383), (EN.Certificate.SharedKeys.v39278,
      maskMove1134)]⟩,
     ⟨(blockIndex 114), (blockIndex 174), mark114, mark174, template368, [
       (EN.Certificate.SharedKeys.v34996, maskMove383), (EN.Certificate.SharedKeys.v39299,
       maskMove1134)]⟩,
     ⟨(blockIndex 114), (blockIndex 175), mark114, mark175, template368, [
       (EN.Certificate.SharedKeys.v34992, maskMove383), (EN.Certificate.SharedKeys.v39308,
       maskMove1134)]⟩,
     ⟨(blockIndex 114), (blockIndex 176), mark114, mark176, template368, [
       (EN.Certificate.SharedKeys.v34987, maskMove383), (EN.Certificate.SharedKeys.v39341,
       maskMove1134)]⟩,
     ⟨(blockIndex 114), (blockIndex 177), mark114, mark177, template368, [
       (EN.Certificate.SharedKeys.v34974, maskMove383), (EN.Certificate.SharedKeys.v39334,
       maskMove1134)]⟩,
     ⟨(blockIndex 114), (blockIndex 178), mark114, mark178, template368, [
       (EN.Certificate.SharedKeys.v34980, maskMove383), (EN.Certificate.SharedKeys.v39316,
       maskMove1134)]⟩,
     ⟨(blockIndex 114), (blockIndex 179), mark114, mark179, template368, [
       (EN.Certificate.SharedKeys.v34999, maskMove383), (EN.Certificate.SharedKeys.v39344,
       maskMove1134)]⟩,
     ⟨(blockIndex 114), (blockIndex 180), mark114, mark180, template368, [
       (EN.Certificate.SharedKeys.v35001, maskMove383), (EN.Certificate.SharedKeys.v39329,
       maskMove1134)]⟩,
     ⟨(blockIndex 114), (blockIndex 181), mark114, mark181, template369, [
       (EN.Certificate.SharedKeys.v35299, maskMove386), (EN.Certificate.SharedKeys.v39369,
       maskMove1137)]⟩,
     ⟨(blockIndex 114), (blockIndex 182), mark114, mark182, template369, [
       (EN.Certificate.SharedKeys.v35322, maskMove386), (EN.Certificate.SharedKeys.v39390,
       maskMove1137)]⟩,
     ⟨(blockIndex 114), (blockIndex 183), mark114, mark183, template369, [
       (EN.Certificate.SharedKeys.v35314, maskMove386), (EN.Certificate.SharedKeys.v39399,
       maskMove1137)]⟩,
     ⟨(blockIndex 114), (blockIndex 184), mark114, mark184, template369, [
       (EN.Certificate.SharedKeys.v35307, maskMove386), (EN.Certificate.SharedKeys.v39357,
       maskMove1137)]⟩,
     ⟨(blockIndex 114), (blockIndex 185), mark114, mark185, template369, [
       (EN.Certificate.SharedKeys.v35336, maskMove386), (EN.Certificate.SharedKeys.v39432,
       maskMove1137)]⟩,
     ⟨(blockIndex 114), (blockIndex 186), mark114, mark186, template369, [
       (EN.Certificate.SharedKeys.v35328, maskMove386), (EN.Certificate.SharedKeys.v39425,
       maskMove1137)]⟩,
     ⟨(blockIndex 114), (blockIndex 187), mark114, mark187, template369, [
       (EN.Certificate.SharedKeys.v35332, maskMove386), (EN.Certificate.SharedKeys.v39407,
       maskMove1137)]⟩,
     ⟨(blockIndex 114), (blockIndex 188), mark114, mark188, template369, [
       (EN.Certificate.SharedKeys.v35339, maskMove386), (EN.Certificate.SharedKeys.v39435,
       maskMove1137)]⟩,
     ⟨(blockIndex 114), (blockIndex 189), mark114, mark189, template369, [
       (EN.Certificate.SharedKeys.v35341, maskMove386), (EN.Certificate.SharedKeys.v39420,
       maskMove1137)]⟩,
     ⟨(blockIndex 114), (blockIndex 190), mark114, mark190, template370, [
       (EN.Certificate.SharedKeys.v38503, maskMove421), (EN.Certificate.SharedKeys.v40372,
       maskMove1160)]⟩,
     ⟨(blockIndex 114), (blockIndex 191), mark114, mark191, template370, [
       (EN.Certificate.SharedKeys.v38506, maskMove422), (EN.Certificate.SharedKeys.v40382,
       maskMove1160)]⟩,
     ⟨(blockIndex 114), (blockIndex 192), mark114, mark192, template370, [
       (EN.Certificate.SharedKeys.v38513, maskMove422), (EN.Certificate.SharedKeys.v40389,
       maskMove1160)]⟩,
     ⟨(blockIndex 114), (blockIndex 193), mark114, mark193, template370, [
       (EN.Certificate.SharedKeys.v38496, maskMove422), (EN.Certificate.SharedKeys.v40407,
       maskMove1160)]⟩,
     ⟨(blockIndex 114), (blockIndex 194), mark114, mark194, template370, [
       (EN.Certificate.SharedKeys.v38516, maskMove422), (EN.Certificate.SharedKeys.v40404,
       maskMove1160)]⟩,
     ⟨(blockIndex 114), (blockIndex 195), mark114, mark195, template370, [
       (EN.Certificate.SharedKeys.v38511, maskMove422), (EN.Certificate.SharedKeys.v40409,
       maskMove1160)]⟩,
     ⟨(blockIndex 114), (blockIndex 196), mark114, mark196, template370, [
       (EN.Certificate.SharedKeys.v38512, maskMove422), (EN.Certificate.SharedKeys.v40396,
       maskMove1160)]⟩,
     ⟨(blockIndex 114), (blockIndex 197), mark114, mark197, template370, [
       (EN.Certificate.SharedKeys.v38514, maskMove422), (EN.Certificate.SharedKeys.v40401,
       maskMove1160)]⟩,
     ⟨(blockIndex 114), (blockIndex 198), mark114, mark198, template371, [
       (EN.Certificate.SharedKeys.v38553, maskMove425), (EN.Certificate.SharedKeys.v40427,
       maskMove1163)]⟩,
     ⟨(blockIndex 114), (blockIndex 199), mark114, mark199, template371, [
       (EN.Certificate.SharedKeys.v38563, maskMove425), (EN.Certificate.SharedKeys.v40437,
       maskMove1163)]⟩,
     ⟨(blockIndex 114), (blockIndex 200), mark114, mark200, template371, [
       (EN.Certificate.SharedKeys.v38580, maskMove425), (EN.Certificate.SharedKeys.v40444,
       maskMove1163)]⟩,
     ⟨(blockIndex 114), (blockIndex 201), mark114, mark201, template371, [
       (EN.Certificate.SharedKeys.v38542, maskMove425), (EN.Certificate.SharedKeys.v40419,
       maskMove1163)]⟩,
     ⟨(blockIndex 114), (blockIndex 202), mark114, mark202, template371, [
       (EN.Certificate.SharedKeys.v38602, maskMove425), (EN.Certificate.SharedKeys.v40462,
       maskMove1163)]⟩,
     ⟨(blockIndex 114), (blockIndex 203), mark114, mark203, template371, [
       (EN.Certificate.SharedKeys.v38598, maskMove425), (EN.Certificate.SharedKeys.v40459,
       maskMove1163)]⟩,
     ⟨(blockIndex 114), (blockIndex 204), mark114, mark204, template371, [
       (EN.Certificate.SharedKeys.v38607, maskMove425), (EN.Certificate.SharedKeys.v40464,
       maskMove1163)]⟩] (by checked_rfl)

end Representatives15968

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives1600


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0001

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 10), (blockIndex 93), mark10, mark93, template49, [
      (EN.Certificate.SharedKeys.v06746, maskMove20)]⟩,
     ⟨(blockIndex 10), (blockIndex 94), mark10, mark94, template49, [
       (EN.Certificate.SharedKeys.v06721, maskMove20)]⟩,
     ⟨(blockIndex 10), (blockIndex 95), mark10, mark95, template49, [
       (EN.Certificate.SharedKeys.v06765, maskMove20)]⟩,
     ⟨(blockIndex 10), (blockIndex 96), mark10, mark96, template49, [
       (EN.Certificate.SharedKeys.v06753, maskMove20)]⟩,
     ⟨(blockIndex 10), (blockIndex 98), mark10, mark98, template49, [
       (EN.Certificate.SharedKeys.v06759, maskMove20)]⟩,
     ⟨(blockIndex 10), (blockIndex 99), mark10, mark99, template50, [
       (EN.Certificate.SharedKeys.v08676, maskMove22)]⟩,
     ⟨(blockIndex 10), (blockIndex 100), mark10, mark100, template50, [
       (EN.Certificate.SharedKeys.v08725, maskMove22)]⟩,
     ⟨(blockIndex 10), (blockIndex 101), mark10, mark101, template50, [
       (EN.Certificate.SharedKeys.v08767, maskMove22)]⟩,
     ⟨(blockIndex 10), (blockIndex 102), mark10, mark102, template50, [
       (EN.Certificate.SharedKeys.v08781, maskMove22)]⟩,
     ⟨(blockIndex 10), (blockIndex 103), mark10, mark103, template50, [
       (EN.Certificate.SharedKeys.v08774, maskMove22)]⟩,
     ⟨(blockIndex 10), (blockIndex 104), mark10, mark104, template50, [
       (EN.Certificate.SharedKeys.v08788, maskMove22)]⟩,
     ⟨(blockIndex 10), (blockIndex 105), mark10, mark105, template50, [
       (EN.Certificate.SharedKeys.v08795, maskMove22)]⟩,
     ⟨(blockIndex 10), (blockIndex 106), mark10, mark106, template50, [
       (EN.Certificate.SharedKeys.v08802, maskMove22)]⟩,
     ⟨(blockIndex 10), (blockIndex 107), mark10, mark107, template51, [
       (EN.Certificate.SharedKeys.v09196, maskMove23)]⟩,
     ⟨(blockIndex 10), (blockIndex 108), mark10, mark108, template51, [
       (EN.Certificate.SharedKeys.v09236, maskMove23)]⟩,
     ⟨(blockIndex 10), (blockIndex 109), mark10, mark109, template51, [
       (EN.Certificate.SharedKeys.v09277, maskMove23)]⟩,
     ⟨(blockIndex 10), (blockIndex 110), mark10, mark110, template51, [
       (EN.Certificate.SharedKeys.v09236, maskMove24)]⟩,
     ⟨(blockIndex 10), (blockIndex 111), mark10, mark111, template51, [
       (EN.Certificate.SharedKeys.v09290, maskMove23)]⟩,
     ⟨(blockIndex 10), (blockIndex 112), mark10, mark112, template51, [
       (EN.Certificate.SharedKeys.v09283, maskMove23)]⟩,
     ⟨(blockIndex 10), (blockIndex 113), mark10, mark113, template51, [
       (EN.Certificate.SharedKeys.v09290, maskMove24)]⟩,
     ⟨(blockIndex 10), (blockIndex 114), mark10, mark114, template51, [
       (EN.Certificate.SharedKeys.v09297, maskMove23)]⟩,
     ⟨(blockIndex 10), (blockIndex 115), mark10, mark115, template51, [
       (EN.Certificate.SharedKeys.v09297, maskMove24)]⟩,
     ⟨(blockIndex 10), (blockIndex 133), mark10, mark133, template54, [
       (EN.Certificate.SharedKeys.v12035, maskMove28)]⟩,
     ⟨(blockIndex 10), (blockIndex 135), mark10, mark135, template54, [
       (EN.Certificate.SharedKeys.v12066, maskMove28)]⟩,
     ⟨(blockIndex 10), (blockIndex 136), mark10, mark136, template54, [
       (EN.Certificate.SharedKeys.v12071, maskMove28)]⟩,
     ⟨(blockIndex 10), (blockIndex 137), mark10, mark137, template54, [
       (EN.Certificate.SharedKeys.v12078, maskMove28)]⟩,
     ⟨(blockIndex 10), (blockIndex 138), mark10, mark138, template54, [
       (EN.Certificate.SharedKeys.v12078, maskMove29)]⟩,
     ⟨(blockIndex 10), (blockIndex 141), mark10, mark141, template54, [
       (EN.Certificate.SharedKeys.v12083, maskMove28)]⟩,
     ⟨(blockIndex 10), (blockIndex 142), mark10, mark142, template55, [
       (EN.Certificate.SharedKeys.v12154, maskMove32)]⟩,
     ⟨(blockIndex 10), (blockIndex 144), mark10, mark144, template55, [
       (EN.Certificate.SharedKeys.v12185, maskMove32)]⟩,
     ⟨(blockIndex 10), (blockIndex 145), mark10, mark145, template55, [
       (EN.Certificate.SharedKeys.v12154, maskMove35)]⟩,
     ⟨(blockIndex 10), (blockIndex 146), mark10, mark146, template55, [
       (EN.Certificate.SharedKeys.v12191, maskMove32)]⟩] (by checked_rfl)

end Representatives1600

namespace Representatives1632


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0001

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 10), (blockIndex 147), mark10, mark147, template55, [
      (EN.Certificate.SharedKeys.v12197, maskMove32)]⟩,
     ⟨(blockIndex 10), (blockIndex 148), mark10, mark148, template55, [
       (EN.Certificate.SharedKeys.v12191, maskMove33)]⟩,
     ⟨(blockIndex 10), (blockIndex 151), mark10, mark151, template55, [
       (EN.Certificate.SharedKeys.v12197, maskMove35)]⟩,
     ⟨(blockIndex 10), (blockIndex 152), mark10, mark152, template56, [
       (EN.Certificate.SharedKeys.v02081, maskMove0)]⟩,
     ⟨(blockIndex 10), (blockIndex 153), mark10, mark153, template57, [
       (EN.Certificate.SharedKeys.v08559, maskMove38)]⟩,
     ⟨(blockIndex 10), (blockIndex 156), mark10, mark156, template56, [
       (EN.Certificate.SharedKeys.v02161, maskMove0)]⟩,
     ⟨(blockIndex 10), (blockIndex 157), mark10, mark157, template57, [
       (EN.Certificate.SharedKeys.v08541, maskMove38)]⟩,
     ⟨(blockIndex 10), (blockIndex 158), mark10, mark158, template56, [
       (EN.Certificate.SharedKeys.v02177, maskMove0)]⟩,
     ⟨(blockIndex 10), (blockIndex 159), mark10, mark159, template57, [
       (EN.Certificate.SharedKeys.v08553, maskMove38)]⟩,
     ⟨(blockIndex 10), (blockIndex 160), mark10, mark160, template56, [
       (EN.Certificate.SharedKeys.v02197, maskMove0)]⟩,
     ⟨(blockIndex 10), (blockIndex 161), mark10, mark161, template57, [
       (EN.Certificate.SharedKeys.v08566, maskMove38)]⟩,
     ⟨(blockIndex 10), (blockIndex 164), mark10, mark164, template57, [
       (EN.Certificate.SharedKeys.v08547, maskMove38)]⟩,
     ⟨(blockIndex 10), (blockIndex 165), mark10, mark165, template58, [
       (EN.Certificate.SharedKeys.v12347, maskMove40)]⟩,
     ⟨(blockIndex 10), (blockIndex 167), mark10, mark167, template58, [
       (EN.Certificate.SharedKeys.v12340, maskMove40)]⟩,
     ⟨(blockIndex 10), (blockIndex 168), mark10, mark168, template58, [
       (EN.Certificate.SharedKeys.v12352, maskMove40)]⟩,
     ⟨(blockIndex 10), (blockIndex 169), mark10, mark169, template58, [
       (EN.Certificate.SharedKeys.v12364, maskMove40)]⟩,
     ⟨(blockIndex 10), (blockIndex 170), mark10, mark170, template58, [
       (EN.Certificate.SharedKeys.v12371, maskMove40)]⟩,
     ⟨(blockIndex 10), (blockIndex 172), mark10, mark172, template58, [
       (EN.Certificate.SharedKeys.v12358, maskMove40)]⟩,
     ⟨(blockIndex 10), (blockIndex 173), mark10, mark173, template59, [
       (EN.Certificate.SharedKeys.v09893, maskMove44)]⟩,
     ⟨(blockIndex 10), (blockIndex 174), mark10, mark174, template59, [
       (EN.Certificate.SharedKeys.v09998, maskMove44)]⟩,
     ⟨(blockIndex 10), (blockIndex 175), mark10, mark175, template59, [
       (EN.Certificate.SharedKeys.v10033, maskMove44)]⟩,
     ⟨(blockIndex 10), (blockIndex 176), mark10, mark176, template59, [
       (EN.Certificate.SharedKeys.v09844, maskMove44)]⟩,
     ⟨(blockIndex 10), (blockIndex 177), mark10, mark177, template59, [
       (EN.Certificate.SharedKeys.v09970, maskMove44)]⟩,
     ⟨(blockIndex 10), (blockIndex 178), mark10, mark178, template59, [
       (EN.Certificate.SharedKeys.v09935, maskMove44)]⟩,
     ⟨(blockIndex 10), (blockIndex 179), mark10, mark179, template59, [
       (EN.Certificate.SharedKeys.v10019, maskMove44)]⟩,
     ⟨(blockIndex 10), (blockIndex 180), mark10, mark180, template59, [
       (EN.Certificate.SharedKeys.v10040, maskMove44)]⟩,
     ⟨(blockIndex 10), (blockIndex 181), mark10, mark181, template60, [
       (EN.Certificate.SharedKeys.v12663, maskMove45)]⟩,
     ⟨(blockIndex 10), (blockIndex 182), mark10, mark182, template60, [
       (EN.Certificate.SharedKeys.v12684, maskMove45)]⟩,
     ⟨(blockIndex 10), (blockIndex 183), mark10, mark183, template60, [
       (EN.Certificate.SharedKeys.v12716, maskMove45)]⟩,
     ⟨(blockIndex 10), (blockIndex 184), mark10, mark184, template60, [
       (EN.Certificate.SharedKeys.v12613, maskMove45)]⟩,
     ⟨(blockIndex 10), (blockIndex 185), mark10, mark185, template60, [
       (EN.Certificate.SharedKeys.v12636, maskMove46)]⟩,
     ⟨(blockIndex 10), (blockIndex 186), mark10, mark186, template60, [
       (EN.Certificate.SharedKeys.v12727, maskMove46)]⟩] (by checked_rfl)

end Representatives1632

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives16000


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 114), (blockIndex 205), mark114, mark205, template371, [
      (EN.Certificate.SharedKeys.v38587, maskMove425), (EN.Certificate.SharedKeys.v40451,
      maskMove1163)]⟩,
     ⟨(blockIndex 114), (blockIndex 206), mark114, mark206, template371, [
       (EN.Certificate.SharedKeys.v38593, maskMove425), (EN.Certificate.SharedKeys.v40456,
       maskMove1163)]⟩,
     ⟨(blockIndex 114), (blockIndex 207), mark114, mark207, template372, [
       (EN.Certificate.SharedKeys.v39277, maskMove439), (EN.Certificate.SharedKeys.v40558,
       maskMove1180)]⟩,
     ⟨(blockIndex 114), (blockIndex 208), mark114, mark208, template372, [
       (EN.Certificate.SharedKeys.v39288, maskMove439), (EN.Certificate.SharedKeys.v40568,
       maskMove1180)]⟩,
     ⟨(blockIndex 114), (blockIndex 209), mark114, mark209, template372, [
       (EN.Certificate.SharedKeys.v39307, maskMove439), (EN.Certificate.SharedKeys.v40574,
       maskMove1180)]⟩,
     ⟨(blockIndex 114), (blockIndex 210), mark114, mark210, template372, [
       (EN.Certificate.SharedKeys.v39337, maskMove439), (EN.Certificate.SharedKeys.v40580,
       maskMove1180)]⟩,
     ⟨(blockIndex 114), (blockIndex 211), mark114, mark211, template372, [
       (EN.Certificate.SharedKeys.v39333, maskMove439), (EN.Certificate.SharedKeys.v40577,
       maskMove1180)]⟩,
     ⟨(blockIndex 114), (blockIndex 212), mark114, mark212, template372, [
       (EN.Certificate.SharedKeys.v39315, maskMove439), (EN.Certificate.SharedKeys.v40558,
       maskMove1182)]⟩,
     ⟨(blockIndex 114), (blockIndex 213), mark114, mark213, template372, [
       (EN.Certificate.SharedKeys.v39342, maskMove439), (EN.Certificate.SharedKeys.v40582,
       maskMove1180)]⟩,
     ⟨(blockIndex 114), (blockIndex 214), mark114, mark214, template372, [
       (EN.Certificate.SharedKeys.v39322, maskMove439), (EN.Certificate.SharedKeys.v40568,
       maskMove1182)]⟩,
     ⟨(blockIndex 114), (blockIndex 215), mark114, mark215, template372, [
       (EN.Certificate.SharedKeys.v39328, maskMove439), (EN.Certificate.SharedKeys.v40574,
       maskMove1182)]⟩,
     ⟨(blockIndex 114), (blockIndex 216), mark114, mark216, template373, [
       (EN.Certificate.SharedKeys.v39368, maskMove442), (EN.Certificate.SharedKeys.v40599,
       maskMove1185)]⟩,
     ⟨(blockIndex 114), (blockIndex 217), mark114, mark217, template373, [
       (EN.Certificate.SharedKeys.v39379, maskMove442), (EN.Certificate.SharedKeys.v40609,
       maskMove1185)]⟩,
     ⟨(blockIndex 114), (blockIndex 218), mark114, mark218, template373, [
       (EN.Certificate.SharedKeys.v39398, maskMove442), (EN.Certificate.SharedKeys.v40615,
       maskMove1185)]⟩,
     ⟨(blockIndex 114), (blockIndex 219), mark114, mark219, template373, [
       (EN.Certificate.SharedKeys.v39356, maskMove442), (EN.Certificate.SharedKeys.v40590,
       maskMove1185)]⟩,
     ⟨(blockIndex 114), (blockIndex 220), mark114, mark220, template373, [
       (EN.Certificate.SharedKeys.v39428, maskMove442), (EN.Certificate.SharedKeys.v40621,
       maskMove1185)]⟩,
     ⟨(blockIndex 114), (blockIndex 221), mark114, mark221, template373, [
       (EN.Certificate.SharedKeys.v39424, maskMove442), (EN.Certificate.SharedKeys.v40618,
       maskMove1185)]⟩,
     ⟨(blockIndex 114), (blockIndex 222), mark114, mark222, template373, [
       (EN.Certificate.SharedKeys.v39406, maskMove442), (EN.Certificate.SharedKeys.v40599,
       maskMove1187)]⟩,
     ⟨(blockIndex 114), (blockIndex 223), mark114, mark223, template373, [
       (EN.Certificate.SharedKeys.v39433, maskMove442), (EN.Certificate.SharedKeys.v40623,
       maskMove1185)]⟩,
     ⟨(blockIndex 114), (blockIndex 224), mark114, mark224, template373, [
       (EN.Certificate.SharedKeys.v39413, maskMove442), (EN.Certificate.SharedKeys.v40609,
       maskMove1187)]⟩,
     ⟨(blockIndex 114), (blockIndex 225), mark114, mark225, template373, [
       (EN.Certificate.SharedKeys.v39419, maskMove442), (EN.Certificate.SharedKeys.v40615,
       maskMove1187)]⟩,
     ⟨(blockIndex 114), (blockIndex 226), mark114, mark226, template374, [
       (EN.Certificate.SharedKeys.v35199, maskMove539), (EN.Certificate.SharedKeys.v39445,
       maskMove1306)]⟩,
     ⟨(blockIndex 114), (blockIndex 227), mark114, mark227, template374, [
       (EN.Certificate.SharedKeys.v35210, maskMove539), (EN.Certificate.SharedKeys.v39466,
       maskMove1306)]⟩,
     ⟨(blockIndex 114), (blockIndex 228), mark114, mark228, template374, [
       (EN.Certificate.SharedKeys.v35205, maskMove539), (EN.Certificate.SharedKeys.v39475,
       maskMove1306)]⟩,
     ⟨(blockIndex 114), (blockIndex 229), mark114, mark229, template374, [
       (EN.Certificate.SharedKeys.v35212, maskMove541), (EN.Certificate.SharedKeys.v39510,
       maskMove1306)]⟩,
     ⟨(blockIndex 114), (blockIndex 230), mark114, mark230, template374, [
       (EN.Certificate.SharedKeys.v35196, maskMove541), (EN.Certificate.SharedKeys.v39501,
       maskMove1306)]⟩,
     ⟨(blockIndex 114), (blockIndex 231), mark114, mark231, template374, [
       (EN.Certificate.SharedKeys.v35208, maskMove541), (EN.Certificate.SharedKeys.v39508,
       maskMove1306)]⟩,
     ⟨(blockIndex 114), (blockIndex 232), mark114, mark232, template374, [
       (EN.Certificate.SharedKeys.v35203, maskMove541), (EN.Certificate.SharedKeys.v39483,
       maskMove1306)]⟩,
     ⟨(blockIndex 114), (blockIndex 233), mark114, mark233, template374, [
       (EN.Certificate.SharedKeys.v35214, maskMove541), (EN.Certificate.SharedKeys.v39496,
       maskMove1306)]⟩,
     ⟨(blockIndex 114), (blockIndex 234), mark114, mark234, template375, [
       (EN.Certificate.SharedKeys.v35349, maskMove544), (EN.Certificate.SharedKeys.v39536,
       maskMove1309)]⟩,
     ⟨(blockIndex 114), (blockIndex 235), mark114, mark235, template375, [
       (EN.Certificate.SharedKeys.v35371, maskMove544), (EN.Certificate.SharedKeys.v39557,
       maskMove1309)]⟩,
     ⟨(blockIndex 114), (blockIndex 236), mark114, mark236, template375, [
       (EN.Certificate.SharedKeys.v35364, maskMove544), (EN.Certificate.SharedKeys.v39566,
       maskMove1309)]⟩] (by checked_rfl)

end Representatives16000

namespace Representatives16032


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 114), (blockIndex 237), mark114, mark237, template375, [
      (EN.Certificate.SharedKeys.v35357, maskMove544), (EN.Certificate.SharedKeys.v39524,
      maskMove1309)]⟩,
     ⟨(blockIndex 114), (blockIndex 238), mark114, mark238, template375, [
       (EN.Certificate.SharedKeys.v35387, maskMove544), (EN.Certificate.SharedKeys.v39601,
       maskMove1309)]⟩,
     ⟨(blockIndex 114), (blockIndex 239), mark114, mark239, template375, [
       (EN.Certificate.SharedKeys.v35378, maskMove544), (EN.Certificate.SharedKeys.v39592,
       maskMove1309)]⟩,
     ⟨(blockIndex 114), (blockIndex 240), mark114, mark240, template375, [
       (EN.Certificate.SharedKeys.v35385, maskMove544), (EN.Certificate.SharedKeys.v39599,
       maskMove1309)]⟩,
     ⟨(blockIndex 114), (blockIndex 241), mark114, mark241, template375, [
       (EN.Certificate.SharedKeys.v35382, maskMove544), (EN.Certificate.SharedKeys.v39574,
       maskMove1309)]⟩,
     ⟨(blockIndex 114), (blockIndex 242), mark114, mark242, template375, [
       (EN.Certificate.SharedKeys.v35389, maskMove544), (EN.Certificate.SharedKeys.v39587,
       maskMove1309)]⟩,
     ⟨(blockIndex 114), (blockIndex 243), mark114, mark243, template376, [
       (EN.Certificate.SharedKeys.v35916, maskMove551), (EN.Certificate.SharedKeys.v40016,
       maskMove1316)]⟩,
     ⟨(blockIndex 114), (blockIndex 244), mark114, mark244, template376, [
       (EN.Certificate.SharedKeys.v35933, maskMove551), (EN.Certificate.SharedKeys.v40039,
       maskMove1316)]⟩,
     ⟨(blockIndex 114), (blockIndex 245), mark114, mark245, template376, [
       (EN.Certificate.SharedKeys.v35924, maskMove551), (EN.Certificate.SharedKeys.v40049,
       maskMove1316)]⟩,
     ⟨(blockIndex 114), (blockIndex 246), mark114, mark246, template376, [
       (EN.Certificate.SharedKeys.v35950, maskMove551), (EN.Certificate.SharedKeys.v40091,
       maskMove1316)]⟩,
     ⟨(blockIndex 114), (blockIndex 247), mark114, mark247, template376, [
       (EN.Certificate.SharedKeys.v35940, maskMove551), (EN.Certificate.SharedKeys.v40084,
       maskMove1316)]⟩,
     ⟨(blockIndex 114), (blockIndex 248), mark114, mark248, template376, [
       (EN.Certificate.SharedKeys.v35945, maskMove551), (EN.Certificate.SharedKeys.v40058,
       maskMove1316)]⟩,
     ⟨(blockIndex 114), (blockIndex 249), mark114, mark249, template376, [
       (EN.Certificate.SharedKeys.v35956, maskMove551), (EN.Certificate.SharedKeys.v40094,
       maskMove1316)]⟩,
     ⟨(blockIndex 114), (blockIndex 250), mark114, mark250, template376, [
       (EN.Certificate.SharedKeys.v35954, maskMove551), (EN.Certificate.SharedKeys.v40066,
       maskMove1316)]⟩,
     ⟨(blockIndex 114), (blockIndex 251), mark114, mark251, template376, [
       (EN.Certificate.SharedKeys.v35958, maskMove551), (EN.Certificate.SharedKeys.v40079,
       maskMove1316)]⟩,
     ⟨(blockIndex 114), (blockIndex 252), mark114, mark252, template377, [
       (EN.Certificate.SharedKeys.v36041, maskMove554), (EN.Certificate.SharedKeys.v40121,
       maskMove1318)]⟩,
     ⟨(blockIndex 114), (blockIndex 253), mark114, mark253, template377, [
       (EN.Certificate.SharedKeys.v36067, maskMove554), (EN.Certificate.SharedKeys.v40144,
       maskMove1318)]⟩,
     ⟨(blockIndex 114), (blockIndex 254), mark114, mark254, template377, [
       (EN.Certificate.SharedKeys.v36058, maskMove554), (EN.Certificate.SharedKeys.v40154,
       maskMove1318)]⟩,
     ⟨(blockIndex 114), (blockIndex 255), mark114, mark255, template377, [
       (EN.Certificate.SharedKeys.v36050, maskMove554), (EN.Certificate.SharedKeys.v40108,
       maskMove1318)]⟩,
     ⟨(blockIndex 114), (blockIndex 256), mark114, mark256, template377, [
       (EN.Certificate.SharedKeys.v36084, maskMove554), (EN.Certificate.SharedKeys.v40196,
       maskMove1318)]⟩,
     ⟨(blockIndex 114), (blockIndex 257), mark114, mark257, template377, [
       (EN.Certificate.SharedKeys.v36074, maskMove554), (EN.Certificate.SharedKeys.v40189,
       maskMove1318)]⟩,
     ⟨(blockIndex 114), (blockIndex 258), mark114, mark258, template377, [
       (EN.Certificate.SharedKeys.v36079, maskMove554), (EN.Certificate.SharedKeys.v40163,
       maskMove1318)]⟩,
     ⟨(blockIndex 114), (blockIndex 259), mark114, mark259, template377, [
       (EN.Certificate.SharedKeys.v36090, maskMove554), (EN.Certificate.SharedKeys.v40199,
       maskMove1318)]⟩,
     ⟨(blockIndex 114), (blockIndex 260), mark114, mark260, template377, [
       (EN.Certificate.SharedKeys.v36088, maskMove554), (EN.Certificate.SharedKeys.v40171,
       maskMove1318)]⟩,
     ⟨(blockIndex 114), (blockIndex 261), mark114, mark261, template377, [
       (EN.Certificate.SharedKeys.v36092, maskMove554), (EN.Certificate.SharedKeys.v40184,
       maskMove1318)]⟩,
     ⟨(blockIndex 114), (blockIndex 262), mark114, mark262, template378, [
       (EN.Certificate.SharedKeys.v39444, maskMove586), (EN.Certificate.SharedKeys.v40632,
       maskMove1353)]⟩,
     ⟨(blockIndex 114), (blockIndex 263), mark114, mark263, template378, [
       (EN.Certificate.SharedKeys.v39455, maskMove586), (EN.Certificate.SharedKeys.v40641,
       maskMove1353)]⟩,
     ⟨(blockIndex 114), (blockIndex 264), mark114, mark264, template378, [
       (EN.Certificate.SharedKeys.v39474, maskMove586), (EN.Certificate.SharedKeys.v40648,
       maskMove1353)]⟩,
     ⟨(blockIndex 114), (blockIndex 265), mark114, mark265, template378, [
       (EN.Certificate.SharedKeys.v39506, maskMove586), (EN.Certificate.SharedKeys.v40654,
       maskMove1353)]⟩,
     ⟨(blockIndex 114), (blockIndex 266), mark114, mark266, template378, [
       (EN.Certificate.SharedKeys.v39500, maskMove586), (EN.Certificate.SharedKeys.v40651,
       maskMove1353)]⟩,
     ⟨(blockIndex 114), (blockIndex 267), mark114, mark267, template378, [
       (EN.Certificate.SharedKeys.v39504, maskMove586), (EN.Certificate.SharedKeys.v40652,
       maskMove1353)]⟩,
     ⟨(blockIndex 114), (blockIndex 268), mark114, mark268, template378, [
       (EN.Certificate.SharedKeys.v39489, maskMove586), (EN.Certificate.SharedKeys.v40643,
       maskMove1355)]⟩] (by checked_rfl)

end Representatives16032

end EN.Certificate.ReplayFlagActions.Block339
end
end
end
end
