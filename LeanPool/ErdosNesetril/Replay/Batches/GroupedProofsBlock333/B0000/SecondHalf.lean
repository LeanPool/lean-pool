/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Replay.Batches.GroupedProofsBlock333.B0000.FirstHalf

public import LeanPool.ErdosNesetril.Replay.FlagShapes.ShapePage326337
meta import LeanPool.ErdosNesetril.Replay.KernelRfl
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block333.Flags
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions
public import LeanPool.ErdosNesetril.Certificate.ReplayObjectiveWitness
public import LeanPool.ErdosNesetril.Certificate.ReplayDirectWitness
public import LeanPool.ErdosNesetril.Certificate.ReplayCompactTargets
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum5
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum6
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part002
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part004
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part009
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part010
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part013
public import LeanPool.ErdosNesetril.Certificate.ReplayRepresentativeBuilders
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock333FlagMarksPart.B0000
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock333MaskMovesPart.B0000
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock333TemplatesPart.B0000
public import LeanPool.ErdosNesetril.Replay.Keys.P004
public import LeanPool.ErdosNesetril.Replay.Keys.P009
public import LeanPool.ErdosNesetril.Replay.Keys.P014
public import LeanPool.ErdosNesetril.Replay.Keys.P015
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum7
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part008
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part019
public import LeanPool.ErdosNesetril.Certificate.ReplayPreparedTargets
public import LeanPool.ErdosNesetril.Replay.Keys.P020
public import LeanPool.ErdosNesetril.Replay.Keys.P021
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions.Block333.FlagMarks.Part012
public import LeanPool.ErdosNesetril.Replay.Keys.P022
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part018
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part032
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part039
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0007930
public import LeanPool.ErdosNesetril.Replay.Keys.P029
public import LeanPool.ErdosNesetril.Replay.Keys.P030
public import LeanPool.ErdosNesetril.Replay.Keys.P031
public import LeanPool.ErdosNesetril.Replay.Keys.P035
public import LeanPool.ErdosNesetril.Replay.Keys.P033
public import LeanPool.ErdosNesetril.Replay.Keys.P036
public import LeanPool.ErdosNesetril.Replay.Keys.P034
public import LeanPool.ErdosNesetril.Replay.Keys.P037
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part053
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0040698
public import LeanPool.ErdosNesetril.Replay.Keys.P040
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part060
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0042486
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part067
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0044287
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0044539
public import LeanPool.ErdosNesetril.Certificate.ReplayFastTargetImages
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0044536
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0045055
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0048754
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0048828
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0048756
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0048892
public import LeanPool.ErdosNesetril.Replay.Keys.P041
public import LeanPool.ErdosNesetril.Replay.Keys.P042
public import LeanPool.ErdosNesetril.Replay.Keys.P043
public import LeanPool.ErdosNesetril.Replay.Keys.P044
public import LeanPool.ErdosNesetril.Replay.Keys.P049
public import LeanPool.ErdosNesetril.Replay.Keys.P050
public import LeanPool.ErdosNesetril.Replay.Keys.P054
public import LeanPool.ErdosNesetril.Replay.Keys.P055
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0059132
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0061176
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0058935
public import LeanPool.ErdosNesetril.Replay.Keys.P048
public import LeanPool.ErdosNesetril.Replay.Keys.P051
public import LeanPool.ErdosNesetril.Replay.Keys.P056
public import LeanPool.ErdosNesetril.Replay.Keys.P058
public import LeanPool.ErdosNesetril.Replay.Keys.P059
public import LeanPool.ErdosNesetril.Replay.Keys.P046
public import LeanPool.ErdosNesetril.Replay.Keys.P047
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0065468
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0111991
public import LeanPool.ErdosNesetril.Replay.Keys.P057
public import LeanPool.ErdosNesetril.Replay.Keys.P060
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0114169
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0120383
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0120831
public import LeanPool.ErdosNesetril.Replay.Keys.P061
public import LeanPool.ErdosNesetril.Replay.Keys.P066
public import LeanPool.ErdosNesetril.Replay.Keys.P068
public import LeanPool.ErdosNesetril.Replay.Keys.P069
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0128831

/-! Check a batch of rooted flag data and its contribution to the gluing sum. -/

@[expose] public section
section
section
noncomputable section
section
end

section
namespace EN.Certificate.ReplayFlagActions.Block333

namespace Representatives1920


open EN.Certificate.ReplayGluingRows.Block333

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block333.Templates.Part0004

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 43), (blockIndex 260), mark43, mark260, template144, [
      (EN.Certificate.SharedKeys.v35156, maskMove362), (EN.Certificate.SharedKeys.v35743,
      maskMove723)]⟩,
     ⟨(blockIndex 43), (blockIndex 261), mark43, mark261, template144, [
       (EN.Certificate.SharedKeys.v35157, maskMove362), (EN.Certificate.SharedKeys.v35744,
       maskMove724)]⟩,
     ⟨(blockIndex 43), (blockIndex 262), mark43, mark262, template145, [
       (EN.Certificate.SharedKeys.v20885, maskMove390), (EN.Certificate.SharedKeys.v35769,
       maskMove767)]⟩,
     ⟨(blockIndex 43), (blockIndex 263), mark43, mark263, template145, [
       (EN.Certificate.SharedKeys.v20889, maskMove390), (EN.Certificate.SharedKeys.v35771,
       maskMove765)]⟩,
     ⟨(blockIndex 43), (blockIndex 264), mark43, mark264, template145, [
       (EN.Certificate.SharedKeys.v20891, maskMove390), (EN.Certificate.SharedKeys.v35772,
       maskMove765)]⟩,
     ⟨(blockIndex 43), (blockIndex 265), mark43, mark265, template145, [
       (EN.Certificate.SharedKeys.v20886, maskMove392), (EN.Certificate.SharedKeys.v35770,
       maskMove768)]⟩,
     ⟨(blockIndex 43), (blockIndex 266), mark43, mark266, template145, [
       (EN.Certificate.SharedKeys.v20890, maskMove390), (EN.Certificate.SharedKeys.v35772,
       maskMove767)]⟩,
     ⟨(blockIndex 43), (blockIndex 267), mark43, mark267, template145, [
       (EN.Certificate.SharedKeys.v20892, maskMove390), (EN.Certificate.SharedKeys.v35773,
       maskMove765)]⟩,
     ⟨(blockIndex 43), (blockIndex 268), mark43, mark268, template145, [
       (EN.Certificate.SharedKeys.v20886, maskMove393), (EN.Certificate.SharedKeys.v35760,
       maskMove765)]⟩,
     ⟨(blockIndex 43), (blockIndex 269), mark43, mark269, template145, [
       (EN.Certificate.SharedKeys.v20890, maskMove391), (EN.Certificate.SharedKeys.v35769,
       maskMove765)]⟩,
     ⟨(blockIndex 43), (blockIndex 270), mark43, mark270, template145, [
       (EN.Certificate.SharedKeys.v20892, maskMove391), (EN.Certificate.SharedKeys.v35770,
       maskMove766)]⟩,
     ⟨(blockIndex 43), (blockIndex 271), mark43, mark271, template146, [
       (EN.Certificate.SharedKeys.v30635, maskMove399), (EN.Certificate.SharedKeys.v35808,
       maskMove773)]⟩,
     ⟨(blockIndex 43), (blockIndex 272), mark43, mark272, template146, [
       (EN.Certificate.SharedKeys.v30648, maskMove399), (EN.Certificate.SharedKeys.v35812,
       maskMove773)]⟩,
     ⟨(blockIndex 43), (blockIndex 273), mark43, mark273, template146, [
       (EN.Certificate.SharedKeys.v30651, maskMove399), (EN.Certificate.SharedKeys.v35813,
       maskMove773)]⟩,
     ⟨(blockIndex 43), (blockIndex 274), mark43, mark274, template146, [
       (EN.Certificate.SharedKeys.v30654, maskMove399), (EN.Certificate.SharedKeys.v35779,
       maskMove773)]⟩,
     ⟨(blockIndex 43), (blockIndex 275), mark43, mark275, template146, [
       (EN.Certificate.SharedKeys.v30641, maskMove399), (EN.Certificate.SharedKeys.v35814,
       maskMove773)]⟩,
     ⟨(blockIndex 43), (blockIndex 276), mark43, mark276, template146, [
       (EN.Certificate.SharedKeys.v30650, maskMove399), (EN.Certificate.SharedKeys.v35815,
       maskMove773)]⟩,
     ⟨(blockIndex 43), (blockIndex 277), mark43, mark277, template146, [
       (EN.Certificate.SharedKeys.v30653, maskMove399), (EN.Certificate.SharedKeys.v35816,
       maskMove773)]⟩,
     ⟨(blockIndex 43), (blockIndex 278), mark43, mark278, template146, [
       (EN.Certificate.SharedKeys.v30636, maskMove400), (EN.Certificate.SharedKeys.v35787,
       maskMove773)]⟩,
     ⟨(blockIndex 43), (blockIndex 279), mark43, mark279, template146, [
       (EN.Certificate.SharedKeys.v30649, maskMove399), (EN.Certificate.SharedKeys.v35801,
       maskMove773)]⟩,
     ⟨(blockIndex 43), (blockIndex 280), mark43, mark280, template146, [
       (EN.Certificate.SharedKeys.v30652, maskMove399), (EN.Certificate.SharedKeys.v35802,
       maskMove774)]⟩,
     ⟨(blockIndex 43), (blockIndex 281), mark43, mark281, template147, [
       (EN.Certificate.SharedKeys.v30642, maskMove406), (EN.Certificate.SharedKeys.v35819,
       maskMove788)]⟩,
     ⟨(blockIndex 43), (blockIndex 282), mark43, mark282, template147, [
       (EN.Certificate.SharedKeys.v30655, maskMove406), (EN.Certificate.SharedKeys.v35821,
       maskMove788)]⟩,
     ⟨(blockIndex 43), (blockIndex 283), mark43, mark283, template147, [
       (EN.Certificate.SharedKeys.v30656, maskMove406), (EN.Certificate.SharedKeys.v35822,
       maskMove788)]⟩,
     ⟨(blockIndex 43), (blockIndex 284), mark43, mark284, template147, [
       (EN.Certificate.SharedKeys.v30637, maskMove406), (EN.Certificate.SharedKeys.v35810,
       maskMove788)]⟩,
     ⟨(blockIndex 43), (blockIndex 285), mark43, mark285, template147, [
       (EN.Certificate.SharedKeys.v30650, maskMove406), (EN.Certificate.SharedKeys.v35815,
       maskMove788)]⟩,
     ⟨(blockIndex 43), (blockIndex 286), mark43, mark286, template147, [
       (EN.Certificate.SharedKeys.v30653, maskMove407), (EN.Certificate.SharedKeys.v35816,
       maskMove789)]⟩,
     ⟨(blockIndex 43), (blockIndex 287), mark43, mark287, template147, [
       (EN.Certificate.SharedKeys.v30657, maskMove406), (EN.Certificate.SharedKeys.v35781,
       maskMove788)]⟩,
     ⟨(blockIndex 43), (blockIndex 288), mark43, mark288, template147, [
       (EN.Certificate.SharedKeys.v30637, maskMove408), (EN.Certificate.SharedKeys.v35789,
       maskMove788)]⟩,
     ⟨(blockIndex 43), (blockIndex 289), mark43, mark289, template147, [
       (EN.Certificate.SharedKeys.v30650, maskMove408), (EN.Certificate.SharedKeys.v35804,
       maskMove788)]⟩,
     ⟨(blockIndex 43), (blockIndex 290), mark43, mark290, template147, [
       (EN.Certificate.SharedKeys.v30653, maskMove409), (EN.Certificate.SharedKeys.v35805,
       maskMove789)]⟩,
     ⟨(blockIndex 43), (blockIndex 291), mark43, mark291, template148, [
       (EN.Certificate.SharedKeys.v35661, maskMove413), (EN.Certificate.SharedKeys.v35853,
       maskMove792)]⟩] (by checked_rfl)

end Representatives1920

namespace Representatives1952


open EN.Certificate.ReplayGluingRows.Block333

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block333.Templates.Part0003

open EN.Certificate.ReplayFlagActions.Block333.Templates.Part0004

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 43), (blockIndex 292), mark43, mark292, template148, [
      (EN.Certificate.SharedKeys.v35665, maskMove413), (EN.Certificate.SharedKeys.v35857,
      maskMove792)]⟩,
     ⟨(blockIndex 43), (blockIndex 293), mark43, mark293, template148, [
       (EN.Certificate.SharedKeys.v35666, maskMove413), (EN.Certificate.SharedKeys.v35858,
       maskMove792)]⟩,
     ⟨(blockIndex 43), (blockIndex 294), mark43, mark294, template148, [
       (EN.Certificate.SharedKeys.v35645, maskMove413), (EN.Certificate.SharedKeys.v35831,
       maskMove792)]⟩,
     ⟨(blockIndex 43), (blockIndex 295), mark43, mark295, template148, [
       (EN.Certificate.SharedKeys.v35663, maskMove415), (EN.Certificate.SharedKeys.v35855,
       maskMove794)]⟩,
     ⟨(blockIndex 43), (blockIndex 296), mark43, mark296, template148, [
       (EN.Certificate.SharedKeys.v35667, maskMove413), (EN.Certificate.SharedKeys.v35859,
       maskMove792)]⟩,
     ⟨(blockIndex 43), (blockIndex 297), mark43, mark297, template148, [
       (EN.Certificate.SharedKeys.v35668, maskMove413), (EN.Certificate.SharedKeys.v35860,
       maskMove792)]⟩,
     ⟨(blockIndex 43), (blockIndex 298), mark43, mark298, template148, [
       (EN.Certificate.SharedKeys.v35647, maskMove415), (EN.Certificate.SharedKeys.v35833,
       maskMove794)]⟩,
     ⟨(blockIndex 43), (blockIndex 299), mark43, mark299, template148, [
       (EN.Certificate.SharedKeys.v35652, maskMove413), (EN.Certificate.SharedKeys.v35839,
       maskMove792)]⟩,
     ⟨(blockIndex 43), (blockIndex 300), mark43, mark300, template148, [
       (EN.Certificate.SharedKeys.v35657, maskMove413), (EN.Certificate.SharedKeys.v35849,
       maskMove792)]⟩,
     ⟨(blockIndex 43), (blockIndex 301), mark43, mark301, template148, [
       (EN.Certificate.SharedKeys.v35658, maskMove414), (EN.Certificate.SharedKeys.v35850,
       maskMove793)]⟩,
     ⟨(blockIndex 52), (blockIndex 52), mark52, mark52, template127, [
       (EN.Certificate.SharedKeys.v17673, maskMove170), (EN.Certificate.SharedKeys.v23624,
       maskMove526)]⟩,
     ⟨(blockIndex 52), (blockIndex 53), mark52, mark53, template129, [
       (EN.Certificate.SharedKeys.v18989, maskMove172), (EN.Certificate.SharedKeys.v23695,
       maskMove528)]⟩,
     ⟨(blockIndex 52), (blockIndex 54), mark52, mark54, template129, [
       (EN.Certificate.SharedKeys.v19005, maskMove172), (EN.Certificate.SharedKeys.v23710,
       maskMove528)]⟩,
     ⟨(blockIndex 52), (blockIndex 56), mark52, mark56, template129, [
       (EN.Certificate.SharedKeys.v19006, maskMove172), (EN.Certificate.SharedKeys.v23702,
       maskMove528)]⟩,
     ⟨(blockIndex 52), (blockIndex 57), mark52, mark57, template129, [
       (EN.Certificate.SharedKeys.v18995, maskMove172), (EN.Certificate.SharedKeys.v23715,
       maskMove528)]⟩,
     ⟨(blockIndex 52), (blockIndex 58), mark52, mark58, template129, [
       (EN.Certificate.SharedKeys.v19007, maskMove172), (EN.Certificate.SharedKeys.v23720,
       maskMove528)]⟩,
     ⟨(blockIndex 52), (blockIndex 60), mark52, mark60, template129, [
       (EN.Certificate.SharedKeys.v19000, maskMove172), (EN.Certificate.SharedKeys.v23723,
       maskMove528)]⟩,
     ⟨(blockIndex 52), (blockIndex 69), mark52, mark69, template131, [
       (EN.Certificate.SharedKeys.v20369, maskMove180), (EN.Certificate.SharedKeys.v23920,
       maskMove536)]⟩,
     ⟨(blockIndex 52), (blockIndex 70), mark52, mark70, template131, [
       (EN.Certificate.SharedKeys.v20381, maskMove180), (EN.Certificate.SharedKeys.v23927,
       maskMove536)]⟩,
     ⟨(blockIndex 52), (blockIndex 72), mark52, mark72, template131, [
       (EN.Certificate.SharedKeys.v20375, maskMove180), (EN.Certificate.SharedKeys.v23921,
       maskMove537)]⟩,
     ⟨(blockIndex 52), (blockIndex 77), mark52, mark77, template131, [
       (EN.Certificate.SharedKeys.v20383, maskMove180), (EN.Certificate.SharedKeys.v23929,
       maskMove536)]⟩,
     ⟨(blockIndex 52), (blockIndex 90), mark52, mark90, template133, [
       (EN.Certificate.SharedKeys.v18838, maskMove205), (EN.Certificate.SharedKeys.v29676,
       maskMove566)]⟩,
     ⟨(blockIndex 52), (blockIndex 91), mark52, mark91, template134, [
       (EN.Certificate.SharedKeys.v24763, maskMove208), (EN.Certificate.SharedKeys.v29717,
       maskMove567)]⟩,
     ⟨(blockIndex 52), (blockIndex 92), mark52, mark92, template134, [
       (EN.Certificate.SharedKeys.v24771, maskMove208), (EN.Certificate.SharedKeys.v29725,
       maskMove567)]⟩,
     ⟨(blockIndex 52), (blockIndex 93), mark52, mark93, template134, [
       (EN.Certificate.SharedKeys.v24784, maskMove208), (EN.Certificate.SharedKeys.v29732,
       maskMove567)]⟩,
     ⟨(blockIndex 52), (blockIndex 94), mark52, mark94, template134, [
       (EN.Certificate.SharedKeys.v24778, maskMove208), (EN.Certificate.SharedKeys.v29708,
       maskMove567)]⟩,
     ⟨(blockIndex 52), (blockIndex 95), mark52, mark95, template134, [
       (EN.Certificate.SharedKeys.v24789, maskMove208), (EN.Certificate.SharedKeys.v29738,
       maskMove567)]⟩,
     ⟨(blockIndex 52), (blockIndex 96), mark52, mark96, template134, [
       (EN.Certificate.SharedKeys.v24793, maskMove208), (EN.Certificate.SharedKeys.v29743,
       maskMove567)]⟩,
     ⟨(blockIndex 52), (blockIndex 97), mark52, mark97, template134, [
       (EN.Certificate.SharedKeys.v24796, maskMove208), (EN.Certificate.SharedKeys.v29747,
       maskMove567)]⟩,
     ⟨(blockIndex 52), (blockIndex 98), mark52, mark98, template134, [
       (EN.Certificate.SharedKeys.v24799, maskMove208), (EN.Certificate.SharedKeys.v29752,
       maskMove567)]⟩,
     ⟨(blockIndex 52), (blockIndex 107), mark52, mark107, template136, [
       (EN.Certificate.SharedKeys.v25316, maskMove214), (EN.Certificate.SharedKeys.v29923,
       maskMove573)]⟩,
     ⟨(blockIndex 52), (blockIndex 108), mark52, mark108, template136, [
       (EN.Certificate.SharedKeys.v25324, maskMove214), (EN.Certificate.SharedKeys.v29930,
       maskMove573)]⟩] (by checked_rfl)

end Representatives1952

end EN.Certificate.ReplayFlagActions.Block333
end

section
namespace EN.Certificate.ReplayFlagActions.Block333

namespace Representatives1984


open EN.Certificate.ReplayGluingRows.Block333

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block333.Templates.Part0004

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 52), (blockIndex 109), mark52, mark109, template136, [
      (EN.Certificate.SharedKeys.v25328, maskMove214), (EN.Certificate.SharedKeys.v29935,
      maskMove573)]⟩,
     ⟨(blockIndex 52), (blockIndex 110), mark52, mark110, template136, [
       (EN.Certificate.SharedKeys.v25324, maskMove215), (EN.Certificate.SharedKeys.v29914,
       maskMove573)]⟩,
     ⟨(blockIndex 52), (blockIndex 115), mark52, mark115, template136, [
       (EN.Certificate.SharedKeys.v25331, maskMove214), (EN.Certificate.SharedKeys.v29940,
       maskMove573)]⟩,
     ⟨(blockIndex 52), (blockIndex 116), mark52, mark116, template137, [
       (EN.Certificate.SharedKeys.v19201, maskMove244), (EN.Certificate.SharedKeys.v33094,
       maskMove604)]⟩,
     ⟨(blockIndex 52), (blockIndex 117), mark52, mark117, template137, [
       (EN.Certificate.SharedKeys.v19213, maskMove244), (EN.Certificate.SharedKeys.v33102,
       maskMove604)]⟩,
     ⟨(blockIndex 52), (blockIndex 118), mark52, mark118, template137, [
       (EN.Certificate.SharedKeys.v19215, maskMove244), (EN.Certificate.SharedKeys.v33108,
       maskMove604)]⟩,
     ⟨(blockIndex 52), (blockIndex 122), mark52, mark122, template137, [
       (EN.Certificate.SharedKeys.v19208, maskMove244), (EN.Certificate.SharedKeys.v33112,
       maskMove604)]⟩,
     ⟨(blockIndex 52), (blockIndex 123), mark52, mark123, template137, [
       (EN.Certificate.SharedKeys.v19214, maskMove244), (EN.Certificate.SharedKeys.v33117,
       maskMove604)]⟩,
     ⟨(blockIndex 52), (blockIndex 124), mark52, mark124, template138, [
       (EN.Certificate.SharedKeys.v26109, maskMove248), (EN.Certificate.SharedKeys.v33181,
       maskMove607)]⟩,
     ⟨(blockIndex 52), (blockIndex 125), mark52, mark125, template138, [
       (EN.Certificate.SharedKeys.v26134, maskMove248), (EN.Certificate.SharedKeys.v33190,
       maskMove607)]⟩,
     ⟨(blockIndex 52), (blockIndex 126), mark52, mark126, template138, [
       (EN.Certificate.SharedKeys.v26135, maskMove248), (EN.Certificate.SharedKeys.v33198,
       maskMove607)]⟩,
     ⟨(blockIndex 52), (blockIndex 127), mark52, mark127, template138, [
       (EN.Certificate.SharedKeys.v26136, maskMove248), (EN.Certificate.SharedKeys.v33171,
       maskMove607)]⟩,
     ⟨(blockIndex 52), (blockIndex 128), mark52, mark128, template138, [
       (EN.Certificate.SharedKeys.v26118, maskMove248), (EN.Certificate.SharedKeys.v33205,
       maskMove607)]⟩,
     ⟨(blockIndex 52), (blockIndex 129), mark52, mark129, template138, [
       (EN.Certificate.SharedKeys.v26137, maskMove248), (EN.Certificate.SharedKeys.v33211,
       maskMove607)]⟩,
     ⟨(blockIndex 52), (blockIndex 130), mark52, mark130, template138, [
       (EN.Certificate.SharedKeys.v26139, maskMove248), (EN.Certificate.SharedKeys.v33216,
       maskMove607)]⟩,
     ⟨(blockIndex 52), (blockIndex 131), mark52, mark131, template138, [
       (EN.Certificate.SharedKeys.v26126, maskMove248), (EN.Certificate.SharedKeys.v33220,
       maskMove607)]⟩,
     ⟨(blockIndex 52), (blockIndex 132), mark52, mark132, template138, [
       (EN.Certificate.SharedKeys.v26138, maskMove248), (EN.Certificate.SharedKeys.v33225,
       maskMove607)]⟩,
     ⟨(blockIndex 52), (blockIndex 142), mark52, mark142, template140, [
       (EN.Certificate.SharedKeys.v28928, maskMove255), (EN.Certificate.SharedKeys.v33852,
       maskMove616)]⟩,
     ⟨(blockIndex 52), (blockIndex 143), mark52, mark143, template140, [
       (EN.Certificate.SharedKeys.v28944, maskMove255), (EN.Certificate.SharedKeys.v33860,
       maskMove616)]⟩,
     ⟨(blockIndex 52), (blockIndex 144), mark52, mark144, template140, [
       (EN.Certificate.SharedKeys.v28949, maskMove255), (EN.Certificate.SharedKeys.v33866,
       maskMove616)]⟩,
     ⟨(blockIndex 52), (blockIndex 145), mark52, mark145, template140, [
       (EN.Certificate.SharedKeys.v28937, maskMove255), (EN.Certificate.SharedKeys.v33842,
       maskMove616)]⟩,
     ⟨(blockIndex 52), (blockIndex 150), mark52, mark150, template140, [
       (EN.Certificate.SharedKeys.v28952, maskMove255), (EN.Certificate.SharedKeys.v33870,
       maskMove616)]⟩,
     ⟨(blockIndex 52), (blockIndex 151), mark52, mark151, template140, [
       (EN.Certificate.SharedKeys.v28955, maskMove255), (EN.Certificate.SharedKeys.v33875,
       maskMove616)]⟩,
     ⟨(blockIndex 52), (blockIndex 226), mark52, mark226, template141, [
       (EN.Certificate.SharedKeys.v20808, maskMove346), (EN.Certificate.SharedKeys.v35672,
       maskMove706)]⟩,
     ⟨(blockIndex 52), (blockIndex 227), mark52, mark227, template141, [
       (EN.Certificate.SharedKeys.v20813, maskMove346), (EN.Certificate.SharedKeys.v35674,
       maskMove706)]⟩,
     ⟨(blockIndex 52), (blockIndex 232), mark52, mark232, template141, [
       (EN.Certificate.SharedKeys.v20814, maskMove346), (EN.Certificate.SharedKeys.v35673,
       maskMove706)]⟩,
     ⟨(blockIndex 52), (blockIndex 234), mark52, mark234, template142, [
       (EN.Certificate.SharedKeys.v30487, maskMove350), (EN.Certificate.SharedKeys.v35712,
       maskMove711)]⟩,
     ⟨(blockIndex 52), (blockIndex 235), mark52, mark235, template142, [
       (EN.Certificate.SharedKeys.v30499, maskMove350), (EN.Certificate.SharedKeys.v35718,
       maskMove711)]⟩,
     ⟨(blockIndex 52), (blockIndex 237), mark52, mark237, template142, [
       (EN.Certificate.SharedKeys.v30502, maskMove350), (EN.Certificate.SharedKeys.v35691,
       maskMove711)]⟩,
     ⟨(blockIndex 52), (blockIndex 238), mark52, mark238, template142, [
       (EN.Certificate.SharedKeys.v30493, maskMove350), (EN.Certificate.SharedKeys.v35721,
       maskMove711)]⟩,
     ⟨(blockIndex 52), (blockIndex 239), mark52, mark239, template142, [
       (EN.Certificate.SharedKeys.v30501, maskMove350), (EN.Certificate.SharedKeys.v35724,
       maskMove711)]⟩,
     ⟨(blockIndex 52), (blockIndex 241), mark52, mark241, template142, [
       (EN.Certificate.SharedKeys.v30500, maskMove350), (EN.Certificate.SharedKeys.v35707,
       maskMove711)]⟩] (by checked_rfl)

end Representatives1984

namespace Representatives2016


open EN.Certificate.ReplayGluingRows.Block333

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block333.Templates.Part0004

open EN.Certificate.ReplayFlagActions.Block333.Templates.Part0005

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 52), (blockIndex 252), mark52, mark252, template144, [
      (EN.Certificate.SharedKeys.v35151, maskMove362), (EN.Certificate.SharedKeys.v35750,
      maskMove723)]⟩,
     ⟨(blockIndex 52), (blockIndex 253), mark52, mark253, template144, [
       (EN.Certificate.SharedKeys.v35158, maskMove362), (EN.Certificate.SharedKeys.v35755,
       maskMove723)]⟩,
     ⟨(blockIndex 52), (blockIndex 255), mark52, mark255, template144, [
       (EN.Certificate.SharedKeys.v35145, maskMove362), (EN.Certificate.SharedKeys.v35734,
       maskMove723)]⟩,
     ⟨(blockIndex 52), (blockIndex 260), mark52, mark260, template144, [
       (EN.Certificate.SharedKeys.v35161, maskMove362), (EN.Certificate.SharedKeys.v35745,
       maskMove723)]⟩,
     ⟨(blockIndex 52), (blockIndex 262), mark52, mark262, template145, [
       (EN.Certificate.SharedKeys.v20884, maskMove390), (EN.Certificate.SharedKeys.v35762,
       maskMove767)]⟩,
     ⟨(blockIndex 52), (blockIndex 263), mark52, mark263, template145, [
       (EN.Certificate.SharedKeys.v20888, maskMove390), (EN.Certificate.SharedKeys.v35764,
       maskMove767)]⟩,
     ⟨(blockIndex 52), (blockIndex 268), mark52, mark268, template145, [
       (EN.Certificate.SharedKeys.v20884, maskMove393), (EN.Certificate.SharedKeys.v35758,
       maskMove767)]⟩,
     ⟨(blockIndex 52), (blockIndex 269), mark52, mark269, template145, [
       (EN.Certificate.SharedKeys.v20888, maskMove393), (EN.Certificate.SharedKeys.v35763,
       maskMove767)]⟩,
     ⟨(blockIndex 52), (blockIndex 271), mark52, mark271, template146, [
       (EN.Certificate.SharedKeys.v30634, maskMove399), (EN.Certificate.SharedKeys.v35811,
       maskMove773)]⟩,
     ⟨(blockIndex 52), (blockIndex 272), mark52, mark272, template146, [
       (EN.Certificate.SharedKeys.v30645, maskMove399), (EN.Certificate.SharedKeys.v35817,
       maskMove773)]⟩,
     ⟨(blockIndex 52), (blockIndex 274), mark52, mark274, template146, [
       (EN.Certificate.SharedKeys.v30647, maskMove399), (EN.Certificate.SharedKeys.v35782,
       maskMove773)]⟩,
     ⟨(blockIndex 52), (blockIndex 275), mark52, mark275, template146, [
       (EN.Certificate.SharedKeys.v30640, maskMove399), (EN.Certificate.SharedKeys.v35820,
       maskMove773)]⟩,
     ⟨(blockIndex 52), (blockIndex 276), mark52, mark276, template146, [
       (EN.Certificate.SharedKeys.v30646, maskMove399), (EN.Certificate.SharedKeys.v35823,
       maskMove773)]⟩,
     ⟨(blockIndex 52), (blockIndex 278), mark52, mark278, template146, [
       (EN.Certificate.SharedKeys.v30634, maskMove400), (EN.Certificate.SharedKeys.v35790,
       maskMove773)]⟩,
     ⟨(blockIndex 52), (blockIndex 279), mark52, mark279, template146, [
       (EN.Certificate.SharedKeys.v30645, maskMove400), (EN.Certificate.SharedKeys.v35806,
       maskMove773)]⟩,
     ⟨(blockIndex 52), (blockIndex 291), mark52, mark291, template148, [
       (EN.Certificate.SharedKeys.v35664, maskMove413), (EN.Certificate.SharedKeys.v35856,
       maskMove792)]⟩,
     ⟨(blockIndex 52), (blockIndex 292), mark52, mark292, template148, [
       (EN.Certificate.SharedKeys.v35669, maskMove413), (EN.Certificate.SharedKeys.v35861,
       maskMove792)]⟩,
     ⟨(blockIndex 52), (blockIndex 294), mark52, mark294, template148, [
       (EN.Certificate.SharedKeys.v35648, maskMove413), (EN.Certificate.SharedKeys.v35834,
       maskMove792)]⟩,
     ⟨(blockIndex 52), (blockIndex 299), mark52, mark299, template148, [
       (EN.Certificate.SharedKeys.v35653, maskMove413), (EN.Certificate.SharedKeys.v35840,
       maskMove792)]⟩,
     ⟨(blockIndex 52), (blockIndex 300), mark52, mark300, template148, [
       (EN.Certificate.SharedKeys.v35659, maskMove413), (EN.Certificate.SharedKeys.v35851,
       maskMove792)]⟩,
     ⟨(blockIndex 53), (blockIndex 53), mark53, mark53, template166, [
       (EN.Certificate.SharedKeys.v19952, maskMove173), (EN.Certificate.SharedKeys.v23837,
       maskMove529)]⟩,
     ⟨(blockIndex 53), (blockIndex 54), mark53, mark54, template166, [
       (EN.Certificate.SharedKeys.v19953, maskMove173), (EN.Certificate.SharedKeys.v23839,
       maskMove529)]⟩,
     ⟨(blockIndex 53), (blockIndex 56), mark53, mark56, template166, [
       (EN.Certificate.SharedKeys.v19954, maskMove174), (EN.Certificate.SharedKeys.v23838,
       maskMove530)]⟩,
     ⟨(blockIndex 53), (blockIndex 57), mark53, mark57, template166, [
       (EN.Certificate.SharedKeys.v19955, maskMove173), (EN.Certificate.SharedKeys.v23840,
       maskMove529)]⟩,
     ⟨(blockIndex 53), (blockIndex 58), mark53, mark58, template166, [
       (EN.Certificate.SharedKeys.v19957, maskMove173), (EN.Certificate.SharedKeys.v23841,
       maskMove529)]⟩,
     ⟨(blockIndex 53), (blockIndex 60), mark53, mark60, template166, [
       (EN.Certificate.SharedKeys.v19956, maskMove174), (EN.Certificate.SharedKeys.v23842,
       maskMove530)]⟩,
     ⟨(blockIndex 53), (blockIndex 61), mark53, mark61, template167, [
       (EN.Certificate.SharedKeys.v20414, maskMove177), (EN.Certificate.SharedKeys.v23956,
       maskMove533)]⟩,
     ⟨(blockIndex 53), (blockIndex 62), mark53, mark62, template167, [
       (EN.Certificate.SharedKeys.v20416, maskMove177), (EN.Certificate.SharedKeys.v23958,
       maskMove533)]⟩,
     ⟨(blockIndex 53), (blockIndex 64), mark53, mark64, template167, [
       (EN.Certificate.SharedKeys.v20417, maskMove177), (EN.Certificate.SharedKeys.v23959,
       maskMove533)]⟩,
     ⟨(blockIndex 53), (blockIndex 65), mark53, mark65, template167, [
       (EN.Certificate.SharedKeys.v20419, maskMove177), (EN.Certificate.SharedKeys.v23961,
       maskMove533)]⟩,
     ⟨(blockIndex 53), (blockIndex 67), mark53, mark67, template167, [
       (EN.Certificate.SharedKeys.v20418, maskMove177), (EN.Certificate.SharedKeys.v23960,
       maskMove533)]⟩,
     ⟨(blockIndex 53), (blockIndex 68), mark53, mark68, template167, [
       (EN.Certificate.SharedKeys.v20420, maskMove177), (EN.Certificate.SharedKeys.v23962,
       maskMove533)]⟩] (by checked_rfl)

end Representatives2016

end EN.Certificate.ReplayFlagActions.Block333
end
end
end

section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block333

namespace Representatives2048


open EN.Certificate.ReplayGluingRows.Block333

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block333.Templates.Part0005

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 53), (blockIndex 69), mark53, mark69, template168, [
      (EN.Certificate.SharedKeys.v20550, maskMove182), (EN.Certificate.SharedKeys.v24016,
      maskMove540)]⟩,
     ⟨(blockIndex 53), (blockIndex 70), mark53, mark70, template168, [
       (EN.Certificate.SharedKeys.v20553, maskMove182), (EN.Certificate.SharedKeys.v24019,
       maskMove540)]⟩,
     ⟨(blockIndex 53), (blockIndex 72), mark53, mark72, template168, [
       (EN.Certificate.SharedKeys.v20551, maskMove182), (EN.Certificate.SharedKeys.v24017,
       maskMove540)]⟩,
     ⟨(blockIndex 53), (blockIndex 73), mark53, mark73, template168, [
       (EN.Certificate.SharedKeys.v20554, maskMove182), (EN.Certificate.SharedKeys.v24020,
       maskMove540)]⟩,
     ⟨(blockIndex 53), (blockIndex 74), mark53, mark74, template168, [
       (EN.Certificate.SharedKeys.v20556, maskMove182), (EN.Certificate.SharedKeys.v24022,
       maskMove540)]⟩,
     ⟨(blockIndex 53), (blockIndex 76), mark53, mark76, template168, [
       (EN.Certificate.SharedKeys.v20555, maskMove182), (EN.Certificate.SharedKeys.v24021,
       maskMove540)]⟩,
     ⟨(blockIndex 53), (blockIndex 77), mark53, mark77, template168, [
       (EN.Certificate.SharedKeys.v20557, maskMove182), (EN.Certificate.SharedKeys.v24023,
       maskMove540)]⟩,
     ⟨(blockIndex 53), (blockIndex 91), mark53, mark91, template169, [
       (EN.Certificate.SharedKeys.v24986, maskMove209), (EN.Certificate.SharedKeys.v29831,
       maskMove568)]⟩,
     ⟨(blockIndex 53), (blockIndex 92), mark53, mark92, template169, [
       (EN.Certificate.SharedKeys.v24987, maskMove209), (EN.Certificate.SharedKeys.v29832,
       maskMove569)]⟩,
     ⟨(blockIndex 53), (blockIndex 93), mark53, mark93, template169, [
       (EN.Certificate.SharedKeys.v24990, maskMove209), (EN.Certificate.SharedKeys.v29833,
       maskMove568)]⟩,
     ⟨(blockIndex 53), (blockIndex 94), mark53, mark94, template169, [
       (EN.Certificate.SharedKeys.v24988, maskMove209), (EN.Certificate.SharedKeys.v29822,
       maskMove568)]⟩,
     ⟨(blockIndex 53), (blockIndex 95), mark53, mark95, template169, [
       (EN.Certificate.SharedKeys.v24991, maskMove209), (EN.Certificate.SharedKeys.v29834,
       maskMove568)]⟩,
     ⟨(blockIndex 53), (blockIndex 96), mark53, mark96, template169, [
       (EN.Certificate.SharedKeys.v24992, maskMove209), (EN.Certificate.SharedKeys.v29835,
       maskMove568)]⟩,
     ⟨(blockIndex 53), (blockIndex 97), mark53, mark97, template169, [
       (EN.Certificate.SharedKeys.v24993, maskMove209), (EN.Certificate.SharedKeys.v29836,
       maskMove568)]⟩,
     ⟨(blockIndex 53), (blockIndex 98), mark53, mark98, template169, [
       (EN.Certificate.SharedKeys.v24995, maskMove209), (EN.Certificate.SharedKeys.v29838,
       maskMove568)]⟩,
     ⟨(blockIndex 53), (blockIndex 99), mark53, mark99, template170, [
       (EN.Certificate.SharedKeys.v25362, maskMove212), (EN.Certificate.SharedKeys.v29999,
       maskMove571)]⟩,
     ⟨(blockIndex 53), (blockIndex 100), mark53, mark100, template170, [
       (EN.Certificate.SharedKeys.v25363, maskMove212), (EN.Certificate.SharedKeys.v30000,
       maskMove571)]⟩,
     ⟨(blockIndex 53), (blockIndex 101), mark53, mark101, template170, [
       (EN.Certificate.SharedKeys.v25365, maskMove212), (EN.Certificate.SharedKeys.v30001,
       maskMove571)]⟩,
     ⟨(blockIndex 53), (blockIndex 102), mark53, mark102, template170, [
       (EN.Certificate.SharedKeys.v25366, maskMove212), (EN.Certificate.SharedKeys.v30002,
       maskMove571)]⟩,
     ⟨(blockIndex 53), (blockIndex 103), mark53, mark103, template170, [
       (EN.Certificate.SharedKeys.v25367, maskMove212), (EN.Certificate.SharedKeys.v30003,
       maskMove571)]⟩,
     ⟨(blockIndex 53), (blockIndex 104), mark53, mark104, template170, [
       (EN.Certificate.SharedKeys.v25369, maskMove212), (EN.Certificate.SharedKeys.v30004,
       maskMove571)]⟩,
     ⟨(blockIndex 53), (blockIndex 105), mark53, mark105, template170, [
       (EN.Certificate.SharedKeys.v25368, maskMove212), (EN.Certificate.SharedKeys.v29994,
       maskMove572)]⟩,
     ⟨(blockIndex 53), (blockIndex 106), mark53, mark106, template170, [
       (EN.Certificate.SharedKeys.v25371, maskMove212), (EN.Certificate.SharedKeys.v30006,
       maskMove571)]⟩,
     ⟨(blockIndex 53), (blockIndex 107), mark53, mark107, template171, [
       (EN.Certificate.SharedKeys.v25480, maskMove217), (EN.Certificate.SharedKeys.v30090,
       maskMove575)]⟩,
     ⟨(blockIndex 53), (blockIndex 108), mark53, mark108, template171, [
       (EN.Certificate.SharedKeys.v25481, maskMove217), (EN.Certificate.SharedKeys.v30091,
       maskMove575)]⟩,
     ⟨(blockIndex 53), (blockIndex 109), mark53, mark109, template171, [
       (EN.Certificate.SharedKeys.v25483, maskMove217), (EN.Certificate.SharedKeys.v30092,
       maskMove575)]⟩,
     ⟨(blockIndex 53), (blockIndex 110), mark53, mark110, template171, [
       (EN.Certificate.SharedKeys.v25481, maskMove218), (EN.Certificate.SharedKeys.v30069,
       maskMove575)]⟩,
     ⟨(blockIndex 53), (blockIndex 111), mark53, mark111, template171, [
       (EN.Certificate.SharedKeys.v25484, maskMove217), (EN.Certificate.SharedKeys.v30094,
       maskMove575)]⟩,
     ⟨(blockIndex 53), (blockIndex 112), mark53, mark112, template171, [
       (EN.Certificate.SharedKeys.v25485, maskMove217), (EN.Certificate.SharedKeys.v30095,
       maskMove575)]⟩,
     ⟨(blockIndex 53), (blockIndex 113), mark53, mark113, template171, [
       (EN.Certificate.SharedKeys.v25486, maskMove217), (EN.Certificate.SharedKeys.v30096,
       maskMove575)]⟩,
     ⟨(blockIndex 53), (blockIndex 114), mark53, mark114, template171, [
       (EN.Certificate.SharedKeys.v25485, maskMove218), (EN.Certificate.SharedKeys.v30093,
       maskMove575)]⟩,
     ⟨(blockIndex 53), (blockIndex 115), mark53, mark115, template171, [
       (EN.Certificate.SharedKeys.v25488, maskMove217), (EN.Certificate.SharedKeys.v30098,
       maskMove575)]⟩] (by checked_rfl)

end Representatives2048

namespace Representatives2080


open EN.Certificate.ReplayGluingRows.Block333

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block333.Templates.Part0005

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 53), (blockIndex 116), mark53, mark116, template172, [
      (EN.Certificate.SharedKeys.v27782, maskMove246), (EN.Certificate.SharedKeys.v33518,
      maskMove606)]⟩,
     ⟨(blockIndex 53), (blockIndex 117), mark53, mark117, template172, [
       (EN.Certificate.SharedKeys.v27783, maskMove246), (EN.Certificate.SharedKeys.v33520,
       maskMove606)]⟩,
     ⟨(blockIndex 53), (blockIndex 118), mark53, mark118, template172, [
       (EN.Certificate.SharedKeys.v27784, maskMove246), (EN.Certificate.SharedKeys.v33521,
       maskMove606)]⟩,
     ⟨(blockIndex 53), (blockIndex 119), mark53, mark119, template172, [
       (EN.Certificate.SharedKeys.v27783, maskMove247), (EN.Certificate.SharedKeys.v33522,
       maskMove606)]⟩,
     ⟨(blockIndex 53), (blockIndex 120), mark53, mark120, template172, [
       (EN.Certificate.SharedKeys.v27786, maskMove246), (EN.Certificate.SharedKeys.v33523,
       maskMove606)]⟩,
     ⟨(blockIndex 53), (blockIndex 121), mark53, mark121, template172, [
       (EN.Certificate.SharedKeys.v27787, maskMove246), (EN.Certificate.SharedKeys.v33524,
       maskMove606)]⟩,
     ⟨(blockIndex 53), (blockIndex 122), mark53, mark122, template172, [
       (EN.Certificate.SharedKeys.v27784, maskMove247), (EN.Certificate.SharedKeys.v33525,
       maskMove606)]⟩,
     ⟨(blockIndex 53), (blockIndex 123), mark53, mark123, template172, [
       (EN.Certificate.SharedKeys.v27787, maskMove247), (EN.Certificate.SharedKeys.v33527,
       maskMove606)]⟩,
     ⟨(blockIndex 53), (blockIndex 124), mark53, mark124, template173, [
       (EN.Certificate.SharedKeys.v27965, maskMove249), (EN.Certificate.SharedKeys.v33674,
       maskMove608)]⟩,
     ⟨(blockIndex 53), (blockIndex 125), mark53, mark125, template173, [
       (EN.Certificate.SharedKeys.v27966, maskMove249), (EN.Certificate.SharedKeys.v33676,
       maskMove608)]⟩,
     ⟨(blockIndex 53), (blockIndex 126), mark53, mark126, template173, [
       (EN.Certificate.SharedKeys.v27968, maskMove249), (EN.Certificate.SharedKeys.v33677,
       maskMove608)]⟩,
     ⟨(blockIndex 53), (blockIndex 127), mark53, mark127, template173, [
       (EN.Certificate.SharedKeys.v27967, maskMove249), (EN.Certificate.SharedKeys.v33663,
       maskMove608)]⟩,
     ⟨(blockIndex 53), (blockIndex 128), mark53, mark128, template173, [
       (EN.Certificate.SharedKeys.v27970, maskMove249), (EN.Certificate.SharedKeys.v33678,
       maskMove608)]⟩,
     ⟨(blockIndex 53), (blockIndex 129), mark53, mark129, template173, [
       (EN.Certificate.SharedKeys.v27973, maskMove249), (EN.Certificate.SharedKeys.v33679,
       maskMove608)]⟩,
     ⟨(blockIndex 53), (blockIndex 130), mark53, mark130, template173, [
       (EN.Certificate.SharedKeys.v27974, maskMove249), (EN.Certificate.SharedKeys.v33680,
       maskMove608)]⟩,
     ⟨(blockIndex 53), (blockIndex 131), mark53, mark131, template173, [
       (EN.Certificate.SharedKeys.v27971, maskMove249), (EN.Certificate.SharedKeys.v33681,
       maskMove608)]⟩,
     ⟨(blockIndex 53), (blockIndex 132), mark53, mark132, template173, [
       (EN.Certificate.SharedKeys.v27975, maskMove249), (EN.Certificate.SharedKeys.v33683,
       maskMove608)]⟩,
     ⟨(blockIndex 53), (blockIndex 133), mark53, mark133, template174, [
       (EN.Certificate.SharedKeys.v29203, maskMove254), (EN.Certificate.SharedKeys.v34026,
       maskMove615)]⟩,
     ⟨(blockIndex 53), (blockIndex 134), mark53, mark134, template174, [
       (EN.Certificate.SharedKeys.v29204, maskMove254), (EN.Certificate.SharedKeys.v34028,
       maskMove615)]⟩,
     ⟨(blockIndex 53), (blockIndex 135), mark53, mark135, template174, [
       (EN.Certificate.SharedKeys.v29206, maskMove254), (EN.Certificate.SharedKeys.v34029,
       maskMove615)]⟩,
     ⟨(blockIndex 53), (blockIndex 136), mark53, mark136, template174, [
       (EN.Certificate.SharedKeys.v29207, maskMove254), (EN.Certificate.SharedKeys.v34031,
       maskMove615)]⟩,
     ⟨(blockIndex 53), (blockIndex 137), mark53, mark137, template174, [
       (EN.Certificate.SharedKeys.v29209, maskMove254), (EN.Certificate.SharedKeys.v34032,
       maskMove615)]⟩,
     ⟨(blockIndex 53), (blockIndex 138), mark53, mark138, template174, [
       (EN.Certificate.SharedKeys.v29210, maskMove254), (EN.Certificate.SharedKeys.v34033,
       maskMove615)]⟩,
     ⟨(blockIndex 53), (blockIndex 139), mark53, mark139, template174, [
       (EN.Certificate.SharedKeys.v29208, maskMove254), (EN.Certificate.SharedKeys.v34030,
       maskMove615)]⟩,
     ⟨(blockIndex 53), (blockIndex 140), mark53, mark140, template174, [
       (EN.Certificate.SharedKeys.v29211, maskMove254), (EN.Certificate.SharedKeys.v34034,
       maskMove615)]⟩,
     ⟨(blockIndex 53), (blockIndex 141), mark53, mark141, template174, [
       (EN.Certificate.SharedKeys.v29213, maskMove254), (EN.Certificate.SharedKeys.v34036,
       maskMove615)]⟩,
     ⟨(blockIndex 53), (blockIndex 142), mark53, mark142, template175, [
       (EN.Certificate.SharedKeys.v29491, maskMove257), (EN.Certificate.SharedKeys.v34208,
       maskMove618)]⟩,
     ⟨(blockIndex 53), (blockIndex 143), mark53, mark143, template175, [
       (EN.Certificate.SharedKeys.v29493, maskMove257), (EN.Certificate.SharedKeys.v34210,
       maskMove618)]⟩,
     ⟨(blockIndex 53), (blockIndex 144), mark53, mark144, template175, [
       (EN.Certificate.SharedKeys.v29495, maskMove257), (EN.Certificate.SharedKeys.v34211,
       maskMove618)]⟩,
     ⟨(blockIndex 53), (blockIndex 145), mark53, mark145, template175, [
       (EN.Certificate.SharedKeys.v29492, maskMove257), (EN.Certificate.SharedKeys.v34196,
       maskMove618)]⟩,
     ⟨(blockIndex 53), (blockIndex 146), mark53, mark146, template175, [
       (EN.Certificate.SharedKeys.v29496, maskMove257), (EN.Certificate.SharedKeys.v34213,
       maskMove618)]⟩,
     ⟨(blockIndex 53), (blockIndex 147), mark53, mark147, template175, [
       (EN.Certificate.SharedKeys.v29498, maskMove257), (EN.Certificate.SharedKeys.v34214,
       maskMove618)]⟩] (by checked_rfl)

end Representatives2080

end EN.Certificate.ReplayFlagActions.Block333
end

section
namespace EN.Certificate.ReplayFlagActions.Block333

namespace Representatives2112


open EN.Certificate.ReplayGluingRows.Block333

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block333.Templates.Part0005

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 53), (blockIndex 148), mark53, mark148, template175, [
      (EN.Certificate.SharedKeys.v29499, maskMove257), (EN.Certificate.SharedKeys.v34215,
      maskMove618)]⟩,
     ⟨(blockIndex 53), (blockIndex 149), mark53, mark149, template175, [
       (EN.Certificate.SharedKeys.v29497, maskMove257), (EN.Certificate.SharedKeys.v34212,
       maskMove618)]⟩,
     ⟨(blockIndex 53), (blockIndex 150), mark53, mark150, template175, [
       (EN.Certificate.SharedKeys.v29500, maskMove257), (EN.Certificate.SharedKeys.v34216,
       maskMove618)]⟩,
     ⟨(blockIndex 53), (blockIndex 151), mark53, mark151, template175, [
       (EN.Certificate.SharedKeys.v29502, maskMove257), (EN.Certificate.SharedKeys.v34218,
       maskMove618)]⟩,
     ⟨(blockIndex 53), (blockIndex 226), mark53, mark226, template176, [
       (EN.Certificate.SharedKeys.v33109, maskMove348), (EN.Certificate.SharedKeys.v36140,
       maskMove710)]⟩,
     ⟨(blockIndex 53), (blockIndex 227), mark53, mark227, template176, [
       (EN.Certificate.SharedKeys.v33091, maskMove348), (EN.Certificate.SharedKeys.v36142,
       maskMove710)]⟩,
     ⟨(blockIndex 53), (blockIndex 229), mark53, mark229, template176, [
       (EN.Certificate.SharedKeys.v33111, maskMove348), (EN.Certificate.SharedKeys.v36145,
       maskMove710)]⟩,
     ⟨(blockIndex 53), (blockIndex 230), mark53, mark230, template176, [
       (EN.Certificate.SharedKeys.v33099, maskMove348), (EN.Certificate.SharedKeys.v36146,
       maskMove710)]⟩,
     ⟨(blockIndex 53), (blockIndex 232), mark53, mark232, template176, [
       (EN.Certificate.SharedKeys.v33105, maskMove348), (EN.Certificate.SharedKeys.v36144,
       maskMove710)]⟩,
     ⟨(blockIndex 53), (blockIndex 234), mark53, mark234, template177, [
       (EN.Certificate.SharedKeys.v35053, maskMove351), (EN.Certificate.SharedKeys.v36174,
       maskMove713)]⟩,
     ⟨(blockIndex 53), (blockIndex 235), mark53, mark235, template177, [
       (EN.Certificate.SharedKeys.v35055, maskMove351), (EN.Certificate.SharedKeys.v36176,
       maskMove713)]⟩,
     ⟨(blockIndex 53), (blockIndex 237), mark53, mark237, template177, [
       (EN.Certificate.SharedKeys.v35046, maskMove351), (EN.Certificate.SharedKeys.v36166,
       maskMove713)]⟩,
     ⟨(blockIndex 53), (blockIndex 238), mark53, mark238, template177, [
       (EN.Certificate.SharedKeys.v35056, maskMove351), (EN.Certificate.SharedKeys.v36179,
       maskMove713)]⟩,
     ⟨(blockIndex 53), (blockIndex 239), mark53, mark239, template177, [
       (EN.Certificate.SharedKeys.v35057, maskMove351), (EN.Certificate.SharedKeys.v36180,
       maskMove713)]⟩,
     ⟨(blockIndex 53), (blockIndex 241), mark53, mark241, template177, [
       (EN.Certificate.SharedKeys.v35058, maskMove351), (EN.Certificate.SharedKeys.v36178,
       maskMove713)]⟩,
     ⟨(blockIndex 53), (blockIndex 243), mark53, mark243, template178, [
       (EN.Certificate.SharedKeys.v35250, maskMove360), (EN.Certificate.SharedKeys.v36251,
       maskMove722)]⟩,
     ⟨(blockIndex 53), (blockIndex 244), mark53, mark244, template178, [
       (EN.Certificate.SharedKeys.v35252, maskMove360), (EN.Certificate.SharedKeys.v36253,
       maskMove722)]⟩,
     ⟨(blockIndex 53), (blockIndex 246), mark53, mark246, template178, [
       (EN.Certificate.SharedKeys.v35254, maskMove360), (EN.Certificate.SharedKeys.v36257,
       maskMove722)]⟩,
     ⟨(blockIndex 53), (blockIndex 247), mark53, mark247, template178, [
       (EN.Certificate.SharedKeys.v35255, maskMove360), (EN.Certificate.SharedKeys.v36258,
       maskMove722)]⟩,
     ⟨(blockIndex 53), (blockIndex 249), mark53, mark249, template178, [
       (EN.Certificate.SharedKeys.v35253, maskMove360), (EN.Certificate.SharedKeys.v36254,
       maskMove722)]⟩,
     ⟨(blockIndex 53), (blockIndex 250), mark53, mark250, template178, [
       (EN.Certificate.SharedKeys.v35256, maskMove360), (EN.Certificate.SharedKeys.v36256,
       maskMove722)]⟩,
     ⟨(blockIndex 53), (blockIndex 252), mark53, mark252, template179, [
       (EN.Certificate.SharedKeys.v35352, maskMove364), (EN.Certificate.SharedKeys.v36292,
       maskMove726)]⟩,
     ⟨(blockIndex 53), (blockIndex 253), mark53, mark253, template179, [
       (EN.Certificate.SharedKeys.v35354, maskMove364), (EN.Certificate.SharedKeys.v36294,
       maskMove726)]⟩,
     ⟨(blockIndex 53), (blockIndex 255), mark53, mark255, template179, [
       (EN.Certificate.SharedKeys.v35344, maskMove364), (EN.Certificate.SharedKeys.v36283,
       maskMove726)]⟩,
     ⟨(blockIndex 53), (blockIndex 256), mark53, mark256, template179, [
       (EN.Certificate.SharedKeys.v35356, maskMove364), (EN.Certificate.SharedKeys.v36298,
       maskMove726)]⟩,
     ⟨(blockIndex 53), (blockIndex 257), mark53, mark257, template179, [
       (EN.Certificate.SharedKeys.v35357, maskMove364), (EN.Certificate.SharedKeys.v36299,
       maskMove726)]⟩,
     ⟨(blockIndex 53), (blockIndex 259), mark53, mark259, template179, [
       (EN.Certificate.SharedKeys.v35355, maskMove364), (EN.Certificate.SharedKeys.v36295,
       maskMove726)]⟩,
     ⟨(blockIndex 53), (blockIndex 260), mark53, mark260, template179, [
       (EN.Certificate.SharedKeys.v35358, maskMove364), (EN.Certificate.SharedKeys.v36297,
       maskMove726)]⟩,
     ⟨(blockIndex 53), (blockIndex 262), mark53, mark262, template180, [
       (EN.Certificate.SharedKeys.v35757, maskMove397), (EN.Certificate.SharedKeys.v36385,
       maskMove769)]⟩,
     ⟨(blockIndex 53), (blockIndex 263), mark53, mark263, template180, [
       (EN.Certificate.SharedKeys.v35759, maskMove394), (EN.Certificate.SharedKeys.v36387,
       maskMove769)]⟩,
     ⟨(blockIndex 53), (blockIndex 265), mark53, mark265, template180, [
       (EN.Certificate.SharedKeys.v35759, maskMove397), (EN.Certificate.SharedKeys.v36391,
       maskMove769)]⟩,
     ⟨(blockIndex 53), (blockIndex 266), mark53, mark266, template180, [
       (EN.Certificate.SharedKeys.v35760, maskMove397), (EN.Certificate.SharedKeys.v36392,
       maskMove769)]⟩] (by checked_rfl)

end Representatives2112

namespace Representatives2144


open EN.Certificate.ReplayGluingRows.Block333

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block333.Templates.Part0005

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 53), (blockIndex 268), mark53, mark268, template180, [
      (EN.Certificate.SharedKeys.v35759, maskMove398), (EN.Certificate.SharedKeys.v36388,
      maskMove769)]⟩,
     ⟨(blockIndex 53), (blockIndex 269), mark53, mark269, template180, [
       (EN.Certificate.SharedKeys.v35760, maskMove398), (EN.Certificate.SharedKeys.v36390,
       maskMove769)]⟩,
     ⟨(blockIndex 53), (blockIndex 271), mark53, mark271, template181, [
       (EN.Certificate.SharedKeys.v35783, maskMove401), (EN.Certificate.SharedKeys.v36423,
       maskMove775)]⟩,
     ⟨(blockIndex 53), (blockIndex 272), mark53, mark272, template181, [
       (EN.Certificate.SharedKeys.v35785, maskMove401), (EN.Certificate.SharedKeys.v36425,
       maskMove775)]⟩,
     ⟨(blockIndex 53), (blockIndex 274), mark53, mark274, template181, [
       (EN.Certificate.SharedKeys.v35775, maskMove401), (EN.Certificate.SharedKeys.v36417,
       maskMove775)]⟩,
     ⟨(blockIndex 53), (blockIndex 275), mark53, mark275, template181, [
       (EN.Certificate.SharedKeys.v35788, maskMove401), (EN.Certificate.SharedKeys.v36429,
       maskMove775)]⟩,
     ⟨(blockIndex 53), (blockIndex 276), mark53, mark276, template181, [
       (EN.Certificate.SharedKeys.v35789, maskMove401), (EN.Certificate.SharedKeys.v36430,
       maskMove775)]⟩,
     ⟨(blockIndex 53), (blockIndex 278), mark53, mark278, template181, [
       (EN.Certificate.SharedKeys.v35786, maskMove401), (EN.Certificate.SharedKeys.v36426,
       maskMove775)]⟩,
     ⟨(blockIndex 53), (blockIndex 279), mark53, mark279, template181, [
       (EN.Certificate.SharedKeys.v35787, maskMove401), (EN.Certificate.SharedKeys.v36428,
       maskMove775)]⟩,
     ⟨(blockIndex 53), (blockIndex 281), mark53, mark281, template182, [
       (EN.Certificate.SharedKeys.v35998, maskMove410), (EN.Certificate.SharedKeys.v36491,
       maskMove790)]⟩,
     ⟨(blockIndex 53), (blockIndex 282), mark53, mark282, template182, [
       (EN.Certificate.SharedKeys.v36000, maskMove410), (EN.Certificate.SharedKeys.v36493,
       maskMove790)]⟩,
     ⟨(blockIndex 53), (blockIndex 284), mark53, mark284, template182, [
       (EN.Certificate.SharedKeys.v36002, maskMove410), (EN.Certificate.SharedKeys.v36494,
       maskMove790)]⟩,
     ⟨(blockIndex 53), (blockIndex 285), mark53, mark285, template182, [
       (EN.Certificate.SharedKeys.v36003, maskMove410), (EN.Certificate.SharedKeys.v36495,
       maskMove790)]⟩,
     ⟨(blockIndex 53), (blockIndex 287), mark53, mark287, template182, [
       (EN.Certificate.SharedKeys.v36001, maskMove410), (EN.Certificate.SharedKeys.v36458,
       maskMove790)]⟩,
     ⟨(blockIndex 53), (blockIndex 288), mark53, mark288, template182, [
       (EN.Certificate.SharedKeys.v36002, maskMove412), (EN.Certificate.SharedKeys.v36467,
       maskMove790)]⟩,
     ⟨(blockIndex 53), (blockIndex 289), mark53, mark289, template182, [
       (EN.Certificate.SharedKeys.v36003, maskMove412), (EN.Certificate.SharedKeys.v36483,
       maskMove790)]⟩,
     ⟨(blockIndex 53), (blockIndex 291), mark53, mark291, template183, [
       (EN.Certificate.SharedKeys.v36043, maskMove416), (EN.Certificate.SharedKeys.v36563,
       maskMove795)]⟩,
     ⟨(blockIndex 53), (blockIndex 292), mark53, mark292, template183, [
       (EN.Certificate.SharedKeys.v36045, maskMove416), (EN.Certificate.SharedKeys.v36565,
       maskMove795)]⟩,
     ⟨(blockIndex 53), (blockIndex 294), mark53, mark294, template183, [
       (EN.Certificate.SharedKeys.v36034, maskMove416), (EN.Certificate.SharedKeys.v36520,
       maskMove795)]⟩,
     ⟨(blockIndex 53), (blockIndex 295), mark53, mark295, template183, [
       (EN.Certificate.SharedKeys.v36049, maskMove416), (EN.Certificate.SharedKeys.v36566,
       maskMove795)]⟩,
     ⟨(blockIndex 53), (blockIndex 296), mark53, mark296, template183, [
       (EN.Certificate.SharedKeys.v36050, maskMove416), (EN.Certificate.SharedKeys.v36567,
       maskMove795)]⟩,
     ⟨(blockIndex 53), (blockIndex 298), mark53, mark298, template183, [
       (EN.Certificate.SharedKeys.v36046, maskMove416), (EN.Certificate.SharedKeys.v36530,
       maskMove795)]⟩,
     ⟨(blockIndex 53), (blockIndex 299), mark53, mark299, template183, [
       (EN.Certificate.SharedKeys.v36047, maskMove416), (EN.Certificate.SharedKeys.v36539,
       maskMove795)]⟩,
     ⟨(blockIndex 53), (blockIndex 300), mark53, mark300, template183, [
       (EN.Certificate.SharedKeys.v36048, maskMove416), (EN.Certificate.SharedKeys.v36555,
       maskMove795)]⟩,
     ⟨(blockIndex 54), (blockIndex 54), mark54, mark54, template166, [
       (EN.Certificate.SharedKeys.v19958, maskMove173), (EN.Certificate.SharedKeys.v23852,
       maskMove529)]⟩,
     ⟨(blockIndex 54), (blockIndex 55), mark54, mark55, template166, [
       (EN.Certificate.SharedKeys.v19959, maskMove173), (EN.Certificate.SharedKeys.v23853,
       maskMove529)]⟩,
     ⟨(blockIndex 54), (blockIndex 56), mark54, mark56, template166, [
       (EN.Certificate.SharedKeys.v19960, maskMove174), (EN.Certificate.SharedKeys.v23846,
       maskMove530)]⟩,
     ⟨(blockIndex 54), (blockIndex 57), mark54, mark57, template166, [
       (EN.Certificate.SharedKeys.v19961, maskMove173), (EN.Certificate.SharedKeys.v23854,
       maskMove529)]⟩,
     ⟨(blockIndex 54), (blockIndex 58), mark54, mark58, template166, [
       (EN.Certificate.SharedKeys.v19963, maskMove173), (EN.Certificate.SharedKeys.v23855,
       maskMove529)]⟩,
     ⟨(blockIndex 54), (blockIndex 59), mark54, mark59, template166, [
       (EN.Certificate.SharedKeys.v19964, maskMove173), (EN.Certificate.SharedKeys.v23856,
       maskMove529)]⟩,
     ⟨(blockIndex 54), (blockIndex 60), mark54, mark60, template166, [
       (EN.Certificate.SharedKeys.v19962, maskMove174), (EN.Certificate.SharedKeys.v23857,
       maskMove530)]⟩,
     ⟨(blockIndex 54), (blockIndex 61), mark54, mark61, template167, [
       (EN.Certificate.SharedKeys.v20416, maskMove177), (EN.Certificate.SharedKeys.v23958,
       maskMove533)]⟩] (by checked_rfl)

end Representatives2144

end EN.Certificate.ReplayFlagActions.Block333
end

section
namespace EN.Certificate.ReplayFlagActions.Block333

namespace Representatives2176


open EN.Certificate.ReplayGluingRows.Block333

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block333.Templates.Part0005

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 54), (blockIndex 62), mark54, mark62, template167, [
      (EN.Certificate.SharedKeys.v20428, maskMove177), (EN.Certificate.SharedKeys.v23972,
      maskMove533)]⟩,
     ⟨(blockIndex 54), (blockIndex 63), mark54, mark63, template167, [
       (EN.Certificate.SharedKeys.v20429, maskMove177), (EN.Certificate.SharedKeys.v23973,
       maskMove533)]⟩,
     ⟨(blockIndex 54), (blockIndex 65), mark54, mark65, template167, [
       (EN.Certificate.SharedKeys.v20430, maskMove177), (EN.Certificate.SharedKeys.v23974,
       maskMove533)]⟩,
     ⟨(blockIndex 54), (blockIndex 66), mark54, mark66, template167, [
       (EN.Certificate.SharedKeys.v20431, maskMove177), (EN.Certificate.SharedKeys.v23975,
       maskMove533)]⟩,
     ⟨(blockIndex 54), (blockIndex 67), mark54, mark67, template167, [
       (EN.Certificate.SharedKeys.v20425, maskMove179), (EN.Certificate.SharedKeys.v23968,
       maskMove535)]⟩,
     ⟨(blockIndex 54), (blockIndex 68), mark54, mark68, template167, [
       (EN.Certificate.SharedKeys.v20432, maskMove177), (EN.Certificate.SharedKeys.v23976,
       maskMove533)]⟩,
     ⟨(blockIndex 54), (blockIndex 69), mark54, mark69, template168, [
       (EN.Certificate.SharedKeys.v20553, maskMove182), (EN.Certificate.SharedKeys.v24019,
       maskMove540)]⟩,
     ⟨(blockIndex 54), (blockIndex 70), mark54, mark70, template168, [
       (EN.Certificate.SharedKeys.v20574, maskMove182), (EN.Certificate.SharedKeys.v24032,
       maskMove540)]⟩,
     ⟨(blockIndex 54), (blockIndex 71), mark54, mark71, template168, [
       (EN.Certificate.SharedKeys.v20575, maskMove182), (EN.Certificate.SharedKeys.v24033,
       maskMove540)]⟩,
     ⟨(blockIndex 54), (blockIndex 72), mark54, mark72, template168, [
       (EN.Certificate.SharedKeys.v20561, maskMove182), (EN.Certificate.SharedKeys.v24019,
       maskMove542)]⟩,
     ⟨(blockIndex 54), (blockIndex 73), mark54, mark73, template168, [
       (EN.Certificate.SharedKeys.v20576, maskMove182), (EN.Certificate.SharedKeys.v24034,
       maskMove540)]⟩,
     ⟨(blockIndex 54), (blockIndex 74), mark54, mark74, template168, [
       (EN.Certificate.SharedKeys.v20578, maskMove182), (EN.Certificate.SharedKeys.v24035,
       maskMove540)]⟩,
     ⟨(blockIndex 54), (blockIndex 75), mark54, mark75, template168, [
       (EN.Certificate.SharedKeys.v20579, maskMove182), (EN.Certificate.SharedKeys.v24036,
       maskMove540)]⟩,
     ⟨(blockIndex 54), (blockIndex 76), mark54, mark76, template168, [
       (EN.Certificate.SharedKeys.v20577, maskMove182), (EN.Certificate.SharedKeys.v24034,
       maskMove542)]⟩,
     ⟨(blockIndex 54), (blockIndex 77), mark54, mark77, template168, [
       (EN.Certificate.SharedKeys.v20580, maskMove182), (EN.Certificate.SharedKeys.v24037,
       maskMove540)]⟩,
     ⟨(blockIndex 54), (blockIndex 91), mark54, mark91, template169, [
       (EN.Certificate.SharedKeys.v24987, maskMove209), (EN.Certificate.SharedKeys.v29832,
       maskMove569)]⟩,
     ⟨(blockIndex 54), (blockIndex 93), mark54, mark93, template169, [
       (EN.Certificate.SharedKeys.v24990, maskMove210), (EN.Certificate.SharedKeys.v29833,
       maskMove569)]⟩,
     ⟨(blockIndex 54), (blockIndex 94), mark54, mark94, template169, [
       (EN.Certificate.SharedKeys.v24989, maskMove210), (EN.Certificate.SharedKeys.v29823,
       maskMove568)]⟩,
     ⟨(blockIndex 54), (blockIndex 95), mark54, mark95, template169, [
       (EN.Certificate.SharedKeys.v24992, maskMove210), (EN.Certificate.SharedKeys.v29835,
       maskMove569)]⟩,
     ⟨(blockIndex 54), (blockIndex 96), mark54, mark96, template169, [
       (EN.Certificate.SharedKeys.v24991, maskMove210), (EN.Certificate.SharedKeys.v29834,
       maskMove569)]⟩,
     ⟨(blockIndex 54), (blockIndex 97), mark54, mark97, template169, [
       (EN.Certificate.SharedKeys.v24993, maskMove210), (EN.Certificate.SharedKeys.v29836,
       maskMove569)]⟩,
     ⟨(blockIndex 54), (blockIndex 98), mark54, mark98, template169, [
       (EN.Certificate.SharedKeys.v24994, maskMove210), (EN.Certificate.SharedKeys.v29839,
       maskMove569)]⟩,
     ⟨(blockIndex 54), (blockIndex 99), mark54, mark99, template170, [
       (EN.Certificate.SharedKeys.v25363, maskMove212), (EN.Certificate.SharedKeys.v30000,
       maskMove571)]⟩,
     ⟨(blockIndex 54), (blockIndex 100), mark54, mark100, template170, [
       (EN.Certificate.SharedKeys.v25372, maskMove212), (EN.Certificate.SharedKeys.v30008,
       maskMove571)]⟩,
     ⟨(blockIndex 54), (blockIndex 101), mark54, mark101, template170, [
       (EN.Certificate.SharedKeys.v25374, maskMove212), (EN.Certificate.SharedKeys.v30009,
       maskMove571)]⟩,
     ⟨(blockIndex 54), (blockIndex 102), mark54, mark102, template170, [
       (EN.Certificate.SharedKeys.v25375, maskMove212), (EN.Certificate.SharedKeys.v30010,
       maskMove571)]⟩,
     ⟨(blockIndex 54), (blockIndex 104), mark54, mark104, template170, [
       (EN.Certificate.SharedKeys.v25377, maskMove212), (EN.Certificate.SharedKeys.v30011,
       maskMove571)]⟩,
     ⟨(blockIndex 54), (blockIndex 105), mark54, mark105, template170, [
       (EN.Certificate.SharedKeys.v25376, maskMove212), (EN.Certificate.SharedKeys.v29993,
       maskMove572)]⟩,
     ⟨(blockIndex 54), (blockIndex 106), mark54, mark106, template170, [
       (EN.Certificate.SharedKeys.v25379, maskMove212), (EN.Certificate.SharedKeys.v30013,
       maskMove571)]⟩,
     ⟨(blockIndex 54), (blockIndex 107), mark54, mark107, template171, [
       (EN.Certificate.SharedKeys.v25481, maskMove217), (EN.Certificate.SharedKeys.v30091,
       maskMove575)]⟩,
     ⟨(blockIndex 54), (blockIndex 108), mark54, mark108, template171, [
       (EN.Certificate.SharedKeys.v25489, maskMove217), (EN.Certificate.SharedKeys.v30100,
       maskMove575)]⟩,
     ⟨(blockIndex 54), (blockIndex 109), mark54, mark109, template171, [
       (EN.Certificate.SharedKeys.v25492, maskMove217), (EN.Certificate.SharedKeys.v30101,
       maskMove575)]⟩] (by checked_rfl)

end Representatives2176

namespace Representatives2208


open EN.Certificate.ReplayGluingRows.Block333

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block333.Templates.Part0005

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 54), (blockIndex 110), mark54, mark110, template171, [
      (EN.Certificate.SharedKeys.v25490, maskMove217), (EN.Certificate.SharedKeys.v30070,
      maskMove575)]⟩,
     ⟨(blockIndex 54), (blockIndex 111), mark54, mark111, template171, [
       (EN.Certificate.SharedKeys.v25493, maskMove217), (EN.Certificate.SharedKeys.v30103,
       maskMove575)]⟩,
     ⟨(blockIndex 54), (blockIndex 112), mark54, mark112, template171, [
       (EN.Certificate.SharedKeys.v25494, maskMove217), (EN.Certificate.SharedKeys.v30104,
       maskMove575)]⟩,
     ⟨(blockIndex 54), (blockIndex 113), mark54, mark113, template171, [
       (EN.Certificate.SharedKeys.v25496, maskMove217), (EN.Certificate.SharedKeys.v30105,
       maskMove575)]⟩,
     ⟨(blockIndex 54), (blockIndex 114), mark54, mark114, template171, [
       (EN.Certificate.SharedKeys.v25495, maskMove217), (EN.Certificate.SharedKeys.v30102,
       maskMove575)]⟩,
     ⟨(blockIndex 54), (blockIndex 115), mark54, mark115, template171, [
       (EN.Certificate.SharedKeys.v25498, maskMove217), (EN.Certificate.SharedKeys.v30107,
       maskMove575)]⟩,
     ⟨(blockIndex 54), (blockIndex 116), mark54, mark116, template172, [
       (EN.Certificate.SharedKeys.v27783, maskMove246), (EN.Certificate.SharedKeys.v33520,
       maskMove606)]⟩,
     ⟨(blockIndex 54), (blockIndex 117), mark54, mark117, template172, [
       (EN.Certificate.SharedKeys.v27788, maskMove246), (EN.Certificate.SharedKeys.v33539,
       maskMove606)]⟩,
     ⟨(blockIndex 54), (blockIndex 118), mark54, mark118, template172, [
       (EN.Certificate.SharedKeys.v27789, maskMove246), (EN.Certificate.SharedKeys.v33540,
       maskMove606)]⟩,
     ⟨(blockIndex 54), (blockIndex 119), mark54, mark119, template172, [
       (EN.Certificate.SharedKeys.v27791, maskMove246), (EN.Certificate.SharedKeys.v33541,
       maskMove606)]⟩,
     ⟨(blockIndex 54), (blockIndex 120), mark54, mark120, template172, [
       (EN.Certificate.SharedKeys.v27794, maskMove246), (EN.Certificate.SharedKeys.v33542,
       maskMove606)]⟩,
     ⟨(blockIndex 54), (blockIndex 121), mark54, mark121, template172, [
       (EN.Certificate.SharedKeys.v27795, maskMove246), (EN.Certificate.SharedKeys.v33543,
       maskMove606)]⟩,
     ⟨(blockIndex 54), (blockIndex 122), mark54, mark122, template172, [
       (EN.Certificate.SharedKeys.v27792, maskMove246), (EN.Certificate.SharedKeys.v33544,
       maskMove606)]⟩,
     ⟨(blockIndex 54), (blockIndex 123), mark54, mark123, template172, [
       (EN.Certificate.SharedKeys.v27796, maskMove246), (EN.Certificate.SharedKeys.v33546,
       maskMove606)]⟩,
     ⟨(blockIndex 54), (blockIndex 124), mark54, mark124, template173, [
       (EN.Certificate.SharedKeys.v27966, maskMove249), (EN.Certificate.SharedKeys.v33676,
       maskMove608)]⟩,
     ⟨(blockIndex 54), (blockIndex 125), mark54, mark125, template173, [
       (EN.Certificate.SharedKeys.v27976, maskMove249), (EN.Certificate.SharedKeys.v33695,
       maskMove608)]⟩,
     ⟨(blockIndex 54), (blockIndex 126), mark54, mark126, template173, [
       (EN.Certificate.SharedKeys.v27978, maskMove249), (EN.Certificate.SharedKeys.v33696,
       maskMove608)]⟩,
     ⟨(blockIndex 54), (blockIndex 127), mark54, mark127, template173, [
       (EN.Certificate.SharedKeys.v27977, maskMove249), (EN.Certificate.SharedKeys.v33665,
       maskMove608)]⟩,
     ⟨(blockIndex 54), (blockIndex 128), mark54, mark128, template173, [
       (EN.Certificate.SharedKeys.v27980, maskMove249), (EN.Certificate.SharedKeys.v33697,
       maskMove608)]⟩,
     ⟨(blockIndex 54), (blockIndex 129), mark54, mark129, template173, [
       (EN.Certificate.SharedKeys.v27983, maskMove249), (EN.Certificate.SharedKeys.v33698,
       maskMove608)]⟩,
     ⟨(blockIndex 54), (blockIndex 130), mark54, mark130, template173, [
       (EN.Certificate.SharedKeys.v27984, maskMove249), (EN.Certificate.SharedKeys.v33699,
       maskMove608)]⟩,
     ⟨(blockIndex 54), (blockIndex 131), mark54, mark131, template173, [
       (EN.Certificate.SharedKeys.v27981, maskMove249), (EN.Certificate.SharedKeys.v33700,
       maskMove608)]⟩,
     ⟨(blockIndex 54), (blockIndex 132), mark54, mark132, template173, [
       (EN.Certificate.SharedKeys.v27985, maskMove249), (EN.Certificate.SharedKeys.v33702,
       maskMove608)]⟩,
     ⟨(blockIndex 54), (blockIndex 133), mark54, mark133, template174, [
       (EN.Certificate.SharedKeys.v29204, maskMove254), (EN.Certificate.SharedKeys.v34028,
       maskMove615)]⟩,
     ⟨(blockIndex 54), (blockIndex 134), mark54, mark134, template174, [
       (EN.Certificate.SharedKeys.v29214, maskMove254), (EN.Certificate.SharedKeys.v34049,
       maskMove615)]⟩,
     ⟨(blockIndex 54), (blockIndex 135), mark54, mark135, template174, [
       (EN.Certificate.SharedKeys.v29216, maskMove254), (EN.Certificate.SharedKeys.v34050,
       maskMove615)]⟩,
     ⟨(blockIndex 54), (blockIndex 136), mark54, mark136, template174, [
       (EN.Certificate.SharedKeys.v29217, maskMove254), (EN.Certificate.SharedKeys.v34052,
       maskMove615)]⟩,
     ⟨(blockIndex 54), (blockIndex 137), mark54, mark137, template174, [
       (EN.Certificate.SharedKeys.v29219, maskMove254), (EN.Certificate.SharedKeys.v34053,
       maskMove615)]⟩,
     ⟨(blockIndex 54), (blockIndex 138), mark54, mark138, template174, [
       (EN.Certificate.SharedKeys.v29220, maskMove254), (EN.Certificate.SharedKeys.v34054,
       maskMove615)]⟩,
     ⟨(blockIndex 54), (blockIndex 139), mark54, mark139, template174, [
       (EN.Certificate.SharedKeys.v29218, maskMove254), (EN.Certificate.SharedKeys.v34051,
       maskMove615)]⟩,
     ⟨(blockIndex 54), (blockIndex 140), mark54, mark140, template174, [
       (EN.Certificate.SharedKeys.v29221, maskMove254), (EN.Certificate.SharedKeys.v34055,
       maskMove615)]⟩,
     ⟨(blockIndex 54), (blockIndex 141), mark54, mark141, template174, [
       (EN.Certificate.SharedKeys.v29223, maskMove254), (EN.Certificate.SharedKeys.v34057,
       maskMove615)]⟩] (by checked_rfl)

end Representatives2208

end EN.Certificate.ReplayFlagActions.Block333
end

section
namespace EN.Certificate.ReplayFlagActions.Block333

namespace Representatives2240


open EN.Certificate.ReplayGluingRows.Block333

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block333.Templates.Part0005

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 54), (blockIndex 142), mark54, mark142, template175, [
      (EN.Certificate.SharedKeys.v29493, maskMove257), (EN.Certificate.SharedKeys.v34210,
      maskMove618)]⟩,
     ⟨(blockIndex 54), (blockIndex 143), mark54, mark143, template175, [
       (EN.Certificate.SharedKeys.v29514, maskMove257), (EN.Certificate.SharedKeys.v34231,
       maskMove618)]⟩,
     ⟨(blockIndex 54), (blockIndex 144), mark54, mark144, template175, [
       (EN.Certificate.SharedKeys.v29516, maskMove257), (EN.Certificate.SharedKeys.v34232,
       maskMove618)]⟩,
     ⟨(blockIndex 54), (blockIndex 145), mark54, mark145, template175, [
       (EN.Certificate.SharedKeys.v29504, maskMove257), (EN.Certificate.SharedKeys.v34198,
       maskMove618)]⟩,
     ⟨(blockIndex 54), (blockIndex 146), mark54, mark146, template175, [
       (EN.Certificate.SharedKeys.v29517, maskMove257), (EN.Certificate.SharedKeys.v34234,
       maskMove618)]⟩,
     ⟨(blockIndex 54), (blockIndex 147), mark54, mark147, template175, [
       (EN.Certificate.SharedKeys.v29519, maskMove257), (EN.Certificate.SharedKeys.v34235,
       maskMove618)]⟩,
     ⟨(blockIndex 54), (blockIndex 148), mark54, mark148, template175, [
       (EN.Certificate.SharedKeys.v29520, maskMove257), (EN.Certificate.SharedKeys.v34236,
       maskMove618)]⟩,
     ⟨(blockIndex 54), (blockIndex 149), mark54, mark149, template175, [
       (EN.Certificate.SharedKeys.v29518, maskMove257), (EN.Certificate.SharedKeys.v34233,
       maskMove618)]⟩,
     ⟨(blockIndex 54), (blockIndex 150), mark54, mark150, template175, [
       (EN.Certificate.SharedKeys.v29521, maskMove257), (EN.Certificate.SharedKeys.v34237,
       maskMove618)]⟩,
     ⟨(blockIndex 54), (blockIndex 151), mark54, mark151, template175, [
       (EN.Certificate.SharedKeys.v29523, maskMove257), (EN.Certificate.SharedKeys.v34239,
       maskMove618)]⟩,
     ⟨(blockIndex 54), (blockIndex 166), mark54, mark166, template184, [
       (EN.Certificate.SharedKeys.v25004, maskMove288), (EN.Certificate.SharedKeys.v29840,
       maskMove649)]⟩,
     ⟨(blockIndex 54), (blockIndex 168), mark54, mark168, template184, [
       (EN.Certificate.SharedKeys.v24998, maskMove288), (EN.Certificate.SharedKeys.v29824,
       maskMove648)]⟩,
     ⟨(blockIndex 54), (blockIndex 169), mark54, mark169, template184, [
       (EN.Certificate.SharedKeys.v25005, maskMove288), (EN.Certificate.SharedKeys.v29841,
       maskMove648)]⟩,
     ⟨(blockIndex 54), (blockIndex 170), mark54, mark170, template184, [
       (EN.Certificate.SharedKeys.v25006, maskMove288), (EN.Certificate.SharedKeys.v29842,
       maskMove649)]⟩,
     ⟨(blockIndex 54), (blockIndex 171), mark54, mark171, template184, [
       (EN.Certificate.SharedKeys.v25005, maskMove289), (EN.Certificate.SharedKeys.v29841,
       maskMove649)]⟩,
     ⟨(blockIndex 54), (blockIndex 172), mark54, mark172, template184, [
       (EN.Certificate.SharedKeys.v25007, maskMove289), (EN.Certificate.SharedKeys.v29844,
       maskMove648)]⟩,
     ⟨(blockIndex 54), (blockIndex 173), mark54, mark173, template185, [
       (EN.Certificate.SharedKeys.v25365, maskMove291), (EN.Certificate.SharedKeys.v30001,
       maskMove651)]⟩,
     ⟨(blockIndex 54), (blockIndex 174), mark54, mark174, template185, [
       (EN.Certificate.SharedKeys.v25386, maskMove291), (EN.Certificate.SharedKeys.v30015,
       maskMove651)]⟩,
     ⟨(blockIndex 54), (blockIndex 175), mark54, mark175, template185, [
       (EN.Certificate.SharedKeys.v25374, maskMove291), (EN.Certificate.SharedKeys.v30009,
       maskMove651)]⟩,
     ⟨(blockIndex 54), (blockIndex 177), mark54, mark177, template185, [
       (EN.Certificate.SharedKeys.v25387, maskMove291), (EN.Certificate.SharedKeys.v30016,
       maskMove651)]⟩,
     ⟨(blockIndex 54), (blockIndex 179), mark54, mark179, template185, [
       (EN.Certificate.SharedKeys.v25383, maskMove292), (EN.Certificate.SharedKeys.v29995,
       maskMove652)]⟩,
     ⟨(blockIndex 54), (blockIndex 180), mark54, mark180, template185, [
       (EN.Certificate.SharedKeys.v25389, maskMove291), (EN.Certificate.SharedKeys.v30018,
       maskMove651)]⟩,
     ⟨(blockIndex 54), (blockIndex 181), mark54, mark181, template186, [
       (EN.Certificate.SharedKeys.v25483, maskMove297), (EN.Certificate.SharedKeys.v30092,
       maskMove655)]⟩,
     ⟨(blockIndex 54), (blockIndex 182), mark54, mark182, template186, [
       (EN.Certificate.SharedKeys.v25506, maskMove297), (EN.Certificate.SharedKeys.v30109,
       maskMove655)]⟩,
     ⟨(blockIndex 54), (blockIndex 183), mark54, mark183, template186, [
       (EN.Certificate.SharedKeys.v25492, maskMove297), (EN.Certificate.SharedKeys.v30101,
       maskMove655)]⟩,
     ⟨(blockIndex 54), (blockIndex 184), mark54, mark184, template186, [
       (EN.Certificate.SharedKeys.v25492, maskMove298), (EN.Certificate.SharedKeys.v30071,
       maskMove655)]⟩,
     ⟨(blockIndex 54), (blockIndex 185), mark54, mark185, template186, [
       (EN.Certificate.SharedKeys.v25507, maskMove297), (EN.Certificate.SharedKeys.v30111,
       maskMove655)]⟩,
     ⟨(blockIndex 54), (blockIndex 186), mark54, mark186, template186, [
       (EN.Certificate.SharedKeys.v25509, maskMove297), (EN.Certificate.SharedKeys.v30113,
       maskMove655)]⟩,
     ⟨(blockIndex 54), (blockIndex 187), mark54, mark187, template186, [
       (EN.Certificate.SharedKeys.v25508, maskMove297), (EN.Certificate.SharedKeys.v30112,
       maskMove655)]⟩,
     ⟨(blockIndex 54), (blockIndex 188), mark54, mark188, template186, [
       (EN.Certificate.SharedKeys.v25508, maskMove298), (EN.Certificate.SharedKeys.v30110,
       maskMove655)]⟩,
     ⟨(blockIndex 54), (blockIndex 189), mark54, mark189, template186, [
       (EN.Certificate.SharedKeys.v25511, maskMove297), (EN.Certificate.SharedKeys.v30115,
       maskMove655)]⟩,
     ⟨(blockIndex 54), (blockIndex 190), mark54, mark190, template187, [
       (EN.Certificate.SharedKeys.v27784, maskMove304), (EN.Certificate.SharedKeys.v33521,
       maskMove661)]⟩] (by checked_rfl)

end Representatives2240

namespace Representatives2272


open EN.Certificate.ReplayGluingRows.Block333

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block333.Templates.Part0005

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 54), (blockIndex 191), mark54, mark191, template187, [
      (EN.Certificate.SharedKeys.v27797, maskMove304), (EN.Certificate.SharedKeys.v33548,
      maskMove661)]⟩,
     ⟨(blockIndex 54), (blockIndex 192), mark54, mark192, template187, [
       (EN.Certificate.SharedKeys.v27789, maskMove304), (EN.Certificate.SharedKeys.v33540,
       maskMove661)]⟩,
     ⟨(blockIndex 54), (blockIndex 193), mark54, mark193, template187, [
       (EN.Certificate.SharedKeys.v27792, maskMove305), (EN.Certificate.SharedKeys.v33549,
       maskMove661)]⟩,
     ⟨(blockIndex 54), (blockIndex 194), mark54, mark194, template187, [
       (EN.Certificate.SharedKeys.v27802, maskMove304), (EN.Certificate.SharedKeys.v33551,
       maskMove661)]⟩,
     ⟨(blockIndex 54), (blockIndex 195), mark54, mark195, template187, [
       (EN.Certificate.SharedKeys.v27801, maskMove304), (EN.Certificate.SharedKeys.v33550,
       maskMove661)]⟩,
     ⟨(blockIndex 54), (blockIndex 196), mark54, mark196, template187, [
       (EN.Certificate.SharedKeys.v27799, maskMove304), (EN.Certificate.SharedKeys.v33552,
       maskMove661)]⟩,
     ⟨(blockIndex 54), (blockIndex 197), mark54, mark197, template187, [
       (EN.Certificate.SharedKeys.v27803, maskMove304), (EN.Certificate.SharedKeys.v33554,
       maskMove661)]⟩,
     ⟨(blockIndex 54), (blockIndex 198), mark54, mark198, template188, [
       (EN.Certificate.SharedKeys.v27968, maskMove307), (EN.Certificate.SharedKeys.v33677,
       maskMove663)]⟩,
     ⟨(blockIndex 54), (blockIndex 199), mark54, mark199, template188, [
       (EN.Certificate.SharedKeys.v27995, maskMove307), (EN.Certificate.SharedKeys.v33704,
       maskMove663)]⟩,
     ⟨(blockIndex 54), (blockIndex 200), mark54, mark200, template188, [
       (EN.Certificate.SharedKeys.v27978, maskMove307), (EN.Certificate.SharedKeys.v33696,
       maskMove663)]⟩,
     ⟨(blockIndex 54), (blockIndex 201), mark54, mark201, template188, [
       (EN.Certificate.SharedKeys.v27987, maskMove307), (EN.Certificate.SharedKeys.v33666,
       maskMove663)]⟩,
     ⟨(blockIndex 54), (blockIndex 202), mark54, mark202, template188, [
       (EN.Certificate.SharedKeys.v27997, maskMove307), (EN.Certificate.SharedKeys.v33705,
       maskMove663)]⟩,
     ⟨(blockIndex 54), (blockIndex 203), mark54, mark203, template188, [
       (EN.Certificate.SharedKeys.v28001, maskMove307), (EN.Certificate.SharedKeys.v33707,
       maskMove663)]⟩,
     ⟨(blockIndex 54), (blockIndex 204), mark54, mark204, template188, [
       (EN.Certificate.SharedKeys.v28000, maskMove307), (EN.Certificate.SharedKeys.v33706,
       maskMove663)]⟩,
     ⟨(blockIndex 54), (blockIndex 205), mark54, mark205, template188, [
       (EN.Certificate.SharedKeys.v27998, maskMove307), (EN.Certificate.SharedKeys.v33708,
       maskMove663)]⟩,
     ⟨(blockIndex 54), (blockIndex 206), mark54, mark206, template188, [
       (EN.Certificate.SharedKeys.v28002, maskMove307), (EN.Certificate.SharedKeys.v33710,
       maskMove663)]⟩,
     ⟨(blockIndex 54), (blockIndex 207), mark54, mark207, template189, [
       (EN.Certificate.SharedKeys.v29206, maskMove312), (EN.Certificate.SharedKeys.v34029,
       maskMove668)]⟩,
     ⟨(blockIndex 54), (blockIndex 208), mark54, mark208, template189, [
       (EN.Certificate.SharedKeys.v29233, maskMove312), (EN.Certificate.SharedKeys.v34059,
       maskMove668)]⟩,
     ⟨(blockIndex 54), (blockIndex 209), mark54, mark209, template189, [
       (EN.Certificate.SharedKeys.v29216, maskMove312), (EN.Certificate.SharedKeys.v34050,
       maskMove668)]⟩,
     ⟨(blockIndex 54), (blockIndex 210), mark54, mark210, template189, [
       (EN.Certificate.SharedKeys.v29234, maskMove312), (EN.Certificate.SharedKeys.v34061,
       maskMove668)]⟩,
     ⟨(blockIndex 54), (blockIndex 211), mark54, mark211, template189, [
       (EN.Certificate.SharedKeys.v29237, maskMove312), (EN.Certificate.SharedKeys.v34063,
       maskMove668)]⟩,
     ⟨(blockIndex 54), (blockIndex 212), mark54, mark212, template189, [
       (EN.Certificate.SharedKeys.v29236, maskMove312), (EN.Certificate.SharedKeys.v34062,
       maskMove668)]⟩,
     ⟨(blockIndex 54), (blockIndex 213), mark54, mark213, template189, [
       (EN.Certificate.SharedKeys.v29235, maskMove312), (EN.Certificate.SharedKeys.v34060,
       maskMove668)]⟩,
     ⟨(blockIndex 54), (blockIndex 214), mark54, mark214, template189, [
       (EN.Certificate.SharedKeys.v29238, maskMove312), (EN.Certificate.SharedKeys.v34064,
       maskMove668)]⟩,
     ⟨(blockIndex 54), (blockIndex 215), mark54, mark215, template189, [
       (EN.Certificate.SharedKeys.v29240, maskMove312), (EN.Certificate.SharedKeys.v34066,
       maskMove668)]⟩,
     ⟨(blockIndex 54), (blockIndex 216), mark54, mark216, template190, [
       (EN.Certificate.SharedKeys.v29495, maskMove315), (EN.Certificate.SharedKeys.v34211,
       maskMove671)]⟩,
     ⟨(blockIndex 54), (blockIndex 217), mark54, mark217, template190, [
       (EN.Certificate.SharedKeys.v29533, maskMove315), (EN.Certificate.SharedKeys.v34241,
       maskMove671)]⟩,
     ⟨(blockIndex 54), (blockIndex 218), mark54, mark218, template190, [
       (EN.Certificate.SharedKeys.v29516, maskMove315), (EN.Certificate.SharedKeys.v34232,
       maskMove671)]⟩,
     ⟨(blockIndex 54), (blockIndex 219), mark54, mark219, template190, [
       (EN.Certificate.SharedKeys.v29506, maskMove315), (EN.Certificate.SharedKeys.v34199,
       maskMove671)]⟩,
     ⟨(blockIndex 54), (blockIndex 220), mark54, mark220, template190, [
       (EN.Certificate.SharedKeys.v29534, maskMove315), (EN.Certificate.SharedKeys.v34243,
       maskMove671)]⟩,
     ⟨(blockIndex 54), (blockIndex 221), mark54, mark221, template190, [
       (EN.Certificate.SharedKeys.v29537, maskMove315), (EN.Certificate.SharedKeys.v34245,
       maskMove671)]⟩,
     ⟨(blockIndex 54), (blockIndex 222), mark54, mark222, template190, [
       (EN.Certificate.SharedKeys.v29536, maskMove315), (EN.Certificate.SharedKeys.v34244,
       maskMove671)]⟩] (by checked_rfl)

end Representatives2272

end EN.Certificate.ReplayFlagActions.Block333
end

section
namespace EN.Certificate.ReplayFlagActions.Block333

namespace Representatives2304


open EN.Certificate.ReplayGluingRows.Block333

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block333.Templates.Part0005

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 54), (blockIndex 223), mark54, mark223, template190, [
      (EN.Certificate.SharedKeys.v29535, maskMove315), (EN.Certificate.SharedKeys.v34242,
      maskMove671)]⟩,
     ⟨(blockIndex 54), (blockIndex 224), mark54, mark224, template190, [
       (EN.Certificate.SharedKeys.v29538, maskMove315), (EN.Certificate.SharedKeys.v34246,
       maskMove671)]⟩,
     ⟨(blockIndex 54), (blockIndex 225), mark54, mark225, template190, [
       (EN.Certificate.SharedKeys.v29540, maskMove315), (EN.Certificate.SharedKeys.v34248,
       maskMove671)]⟩,
     ⟨(blockIndex 54), (blockIndex 226), mark54, mark226, template176, [
       (EN.Certificate.SharedKeys.v33091, maskMove348), (EN.Certificate.SharedKeys.v36142,
       maskMove710)]⟩,
     ⟨(blockIndex 54), (blockIndex 227), mark54, mark227, template176, [
       (EN.Certificate.SharedKeys.v33085, maskMove348), (EN.Certificate.SharedKeys.v36148,
       maskMove708)]⟩,
     ⟨(blockIndex 54), (blockIndex 228), mark54, mark228, template176, [
       (EN.Certificate.SharedKeys.v33088, maskMove348), (EN.Certificate.SharedKeys.v36149,
       maskMove708)]⟩,
     ⟨(blockIndex 54), (blockIndex 229), mark54, mark229, template176, [
       (EN.Certificate.SharedKeys.v33093, maskMove348), (EN.Certificate.SharedKeys.v36150,
       maskMove708)]⟩,
     ⟨(blockIndex 54), (blockIndex 230), mark54, mark230, template176, [
       (EN.Certificate.SharedKeys.v33086, maskMove348), (EN.Certificate.SharedKeys.v36151,
       maskMove708)]⟩,
     ⟨(blockIndex 54), (blockIndex 231), mark54, mark231, template176, [
       (EN.Certificate.SharedKeys.v33089, maskMove348), (EN.Certificate.SharedKeys.v36152,
       maskMove708)]⟩,
     ⟨(blockIndex 54), (blockIndex 232), mark54, mark232, template176, [
       (EN.Certificate.SharedKeys.v33087, maskMove348), (EN.Certificate.SharedKeys.v36151,
       maskMove710)]⟩,
     ⟨(blockIndex 54), (blockIndex 233), mark54, mark233, template176, [
       (EN.Certificate.SharedKeys.v33090, maskMove348), (EN.Certificate.SharedKeys.v36152,
       maskMove710)]⟩,
     ⟨(blockIndex 54), (blockIndex 234), mark54, mark234, template177, [
       (EN.Certificate.SharedKeys.v35055, maskMove351), (EN.Certificate.SharedKeys.v36176,
       maskMove713)]⟩,
     ⟨(blockIndex 54), (blockIndex 235), mark54, mark235, template177, [
       (EN.Certificate.SharedKeys.v35066, maskMove351), (EN.Certificate.SharedKeys.v36189,
       maskMove713)]⟩,
     ⟨(blockIndex 54), (blockIndex 236), mark54, mark236, template177, [
       (EN.Certificate.SharedKeys.v35067, maskMove351), (EN.Certificate.SharedKeys.v36190,
       maskMove713)]⟩,
     ⟨(blockIndex 54), (blockIndex 237), mark54, mark237, template177, [
       (EN.Certificate.SharedKeys.v35048, maskMove351), (EN.Certificate.SharedKeys.v36168,
       maskMove713)]⟩,
     ⟨(blockIndex 54), (blockIndex 238), mark54, mark238, template177, [
       (EN.Certificate.SharedKeys.v35068, maskMove351), (EN.Certificate.SharedKeys.v36194,
       maskMove713)]⟩,
     ⟨(blockIndex 54), (blockIndex 239), mark54, mark239, template177, [
       (EN.Certificate.SharedKeys.v35069, maskMove351), (EN.Certificate.SharedKeys.v36195,
       maskMove713)]⟩,
     ⟨(blockIndex 54), (blockIndex 240), mark54, mark240, template177, [
       (EN.Certificate.SharedKeys.v35070, maskMove351), (EN.Certificate.SharedKeys.v36196,
       maskMove713)]⟩,
     ⟨(blockIndex 54), (blockIndex 241), mark54, mark241, template177, [
       (EN.Certificate.SharedKeys.v35071, maskMove351), (EN.Certificate.SharedKeys.v36192,
       maskMove713)]⟩,
     ⟨(blockIndex 54), (blockIndex 242), mark54, mark242, template177, [
       (EN.Certificate.SharedKeys.v35072, maskMove351), (EN.Certificate.SharedKeys.v36193,
       maskMove713)]⟩,
     ⟨(blockIndex 54), (blockIndex 243), mark54, mark243, template178, [
       (EN.Certificate.SharedKeys.v35252, maskMove360), (EN.Certificate.SharedKeys.v36253,
       maskMove722)]⟩,
     ⟨(blockIndex 54), (blockIndex 244), mark54, mark244, template178, [
       (EN.Certificate.SharedKeys.v35265, maskMove360), (EN.Certificate.SharedKeys.v36260,
       maskMove720)]⟩,
     ⟨(blockIndex 54), (blockIndex 245), mark54, mark245, template178, [
       (EN.Certificate.SharedKeys.v35266, maskMove360), (EN.Certificate.SharedKeys.v36261,
       maskMove720)]⟩,
     ⟨(blockIndex 54), (blockIndex 246), mark54, mark246, template178, [
       (EN.Certificate.SharedKeys.v35268, maskMove360), (EN.Certificate.SharedKeys.v36263,
       maskMove720)]⟩,
     ⟨(blockIndex 54), (blockIndex 247), mark54, mark247, template178, [
       (EN.Certificate.SharedKeys.v35269, maskMove360), (EN.Certificate.SharedKeys.v36264,
       maskMove720)]⟩,
     ⟨(blockIndex 54), (blockIndex 248), mark54, mark248, template178, [
       (EN.Certificate.SharedKeys.v35270, maskMove360), (EN.Certificate.SharedKeys.v36265,
       maskMove720)]⟩,
     ⟨(blockIndex 54), (blockIndex 249), mark54, mark249, template178, [
       (EN.Certificate.SharedKeys.v35267, maskMove360), (EN.Certificate.SharedKeys.v36262,
       maskMove720)]⟩,
     ⟨(blockIndex 54), (blockIndex 250), mark54, mark250, template178, [
       (EN.Certificate.SharedKeys.v35271, maskMove360), (EN.Certificate.SharedKeys.v36264,
       maskMove722)]⟩,
     ⟨(blockIndex 54), (blockIndex 251), mark54, mark251, template178, [
       (EN.Certificate.SharedKeys.v35272, maskMove360), (EN.Certificate.SharedKeys.v36265,
       maskMove722)]⟩,
     ⟨(blockIndex 54), (blockIndex 252), mark54, mark252, template179, [
       (EN.Certificate.SharedKeys.v35354, maskMove364), (EN.Certificate.SharedKeys.v36294,
       maskMove726)]⟩,
     ⟨(blockIndex 54), (blockIndex 253), mark54, mark253, template179, [
       (EN.Certificate.SharedKeys.v35367, maskMove364), (EN.Certificate.SharedKeys.v36309,
       maskMove726)]⟩,
     ⟨(blockIndex 54), (blockIndex 254), mark54, mark254, template179, [
       (EN.Certificate.SharedKeys.v35368, maskMove364), (EN.Certificate.SharedKeys.v36310,
       maskMove726)]⟩] (by checked_rfl)

end Representatives2304

namespace Representatives2336


open EN.Certificate.ReplayGluingRows.Block333

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block333.Templates.Part0005

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 54), (blockIndex 255), mark54, mark255, template179, [
      (EN.Certificate.SharedKeys.v35346, maskMove364), (EN.Certificate.SharedKeys.v36285,
      maskMove726)]⟩,
     ⟨(blockIndex 54), (blockIndex 256), mark54, mark256, template179, [
       (EN.Certificate.SharedKeys.v35370, maskMove364), (EN.Certificate.SharedKeys.v36315,
       maskMove726)]⟩,
     ⟨(blockIndex 54), (blockIndex 257), mark54, mark257, template179, [
       (EN.Certificate.SharedKeys.v35371, maskMove364), (EN.Certificate.SharedKeys.v36316,
       maskMove726)]⟩,
     ⟨(blockIndex 54), (blockIndex 258), mark54, mark258, template179, [
       (EN.Certificate.SharedKeys.v35372, maskMove364), (EN.Certificate.SharedKeys.v36317,
       maskMove726)]⟩,
     ⟨(blockIndex 54), (blockIndex 259), mark54, mark259, template179, [
       (EN.Certificate.SharedKeys.v35369, maskMove364), (EN.Certificate.SharedKeys.v36311,
       maskMove726)]⟩,
     ⟨(blockIndex 54), (blockIndex 260), mark54, mark260, template179, [
       (EN.Certificate.SharedKeys.v35373, maskMove364), (EN.Certificate.SharedKeys.v36313,
       maskMove726)]⟩,
     ⟨(blockIndex 54), (blockIndex 261), mark54, mark261, template179, [
       (EN.Certificate.SharedKeys.v35374, maskMove364), (EN.Certificate.SharedKeys.v36314,
       maskMove726)]⟩,
     ⟨(blockIndex 54), (blockIndex 262), mark54, mark262, template180, [
       (EN.Certificate.SharedKeys.v35759, maskMove394), (EN.Certificate.SharedKeys.v36387,
       maskMove769)]⟩,
     ⟨(blockIndex 54), (blockIndex 263), mark54, mark263, template180, [
       (EN.Certificate.SharedKeys.v35766, maskMove394), (EN.Certificate.SharedKeys.v36401,
       maskMove769)]⟩,
     ⟨(blockIndex 54), (blockIndex 264), mark54, mark264, template180, [
       (EN.Certificate.SharedKeys.v35767, maskMove394), (EN.Certificate.SharedKeys.v36402,
       maskMove769)]⟩,
     ⟨(blockIndex 54), (blockIndex 265), mark54, mark265, template180, [
       (EN.Certificate.SharedKeys.v35768, maskMove397), (EN.Certificate.SharedKeys.v36405,
       maskMove769)]⟩,
     ⟨(blockIndex 54), (blockIndex 266), mark54, mark266, template180, [
       (EN.Certificate.SharedKeys.v35769, maskMove394), (EN.Certificate.SharedKeys.v36406,
       maskMove769)]⟩,
     ⟨(blockIndex 54), (blockIndex 267), mark54, mark267, template180, [
       (EN.Certificate.SharedKeys.v35770, maskMove394), (EN.Certificate.SharedKeys.v36407,
       maskMove769)]⟩,
     ⟨(blockIndex 54), (blockIndex 268), mark54, mark268, template180, [
       (EN.Certificate.SharedKeys.v35768, maskMove398), (EN.Certificate.SharedKeys.v36390,
       maskMove771)]⟩,
     ⟨(blockIndex 54), (blockIndex 269), mark54, mark269, template180, [
       (EN.Certificate.SharedKeys.v35769, maskMove396), (EN.Certificate.SharedKeys.v36403,
       maskMove769)]⟩,
     ⟨(blockIndex 54), (blockIndex 270), mark54, mark270, template180, [
       (EN.Certificate.SharedKeys.v35770, maskMove396), (EN.Certificate.SharedKeys.v36404,
       maskMove769)]⟩,
     ⟨(blockIndex 54), (blockIndex 271), mark54, mark271, template181, [
       (EN.Certificate.SharedKeys.v35785, maskMove401), (EN.Certificate.SharedKeys.v36425,
       maskMove775)]⟩,
     ⟨(blockIndex 54), (blockIndex 272), mark54, mark272, template181, [
       (EN.Certificate.SharedKeys.v35798, maskMove401), (EN.Certificate.SharedKeys.v36439,
       maskMove775)]⟩,
     ⟨(blockIndex 54), (blockIndex 273), mark54, mark273, template181, [
       (EN.Certificate.SharedKeys.v35799, maskMove401), (EN.Certificate.SharedKeys.v36440,
       maskMove775)]⟩,
     ⟨(blockIndex 54), (blockIndex 274), mark54, mark274, template181, [
       (EN.Certificate.SharedKeys.v35777, maskMove401), (EN.Certificate.SharedKeys.v36419,
       maskMove775)]⟩,
     ⟨(blockIndex 54), (blockIndex 275), mark54, mark275, template181, [
       (EN.Certificate.SharedKeys.v35803, maskMove401), (EN.Certificate.SharedKeys.v36443,
       maskMove775)]⟩,
     ⟨(blockIndex 54), (blockIndex 276), mark54, mark276, template181, [
       (EN.Certificate.SharedKeys.v35804, maskMove401), (EN.Certificate.SharedKeys.v36444,
       maskMove775)]⟩,
     ⟨(blockIndex 54), (blockIndex 277), mark54, mark277, template181, [
       (EN.Certificate.SharedKeys.v35805, maskMove401), (EN.Certificate.SharedKeys.v36445,
       maskMove775)]⟩,
     ⟨(blockIndex 54), (blockIndex 278), mark54, mark278, template181, [
       (EN.Certificate.SharedKeys.v35800, maskMove401), (EN.Certificate.SharedKeys.v36428,
       maskMove777)]⟩,
     ⟨(blockIndex 54), (blockIndex 279), mark54, mark279, template181, [
       (EN.Certificate.SharedKeys.v35801, maskMove401), (EN.Certificate.SharedKeys.v36441,
       maskMove775)]⟩,
     ⟨(blockIndex 54), (blockIndex 280), mark54, mark280, template181, [
       (EN.Certificate.SharedKeys.v35802, maskMove401), (EN.Certificate.SharedKeys.v36442,
       maskMove775)]⟩,
     ⟨(blockIndex 54), (blockIndex 281), mark54, mark281, template182, [
       (EN.Certificate.SharedKeys.v36000, maskMove410), (EN.Certificate.SharedKeys.v36493,
       maskMove790)]⟩,
     ⟨(blockIndex 54), (blockIndex 282), mark54, mark282, template182, [
       (EN.Certificate.SharedKeys.v36011, maskMove410), (EN.Certificate.SharedKeys.v36502,
       maskMove790)]⟩,
     ⟨(blockIndex 54), (blockIndex 283), mark54, mark283, template182, [
       (EN.Certificate.SharedKeys.v36012, maskMove410), (EN.Certificate.SharedKeys.v36503,
       maskMove790)]⟩,
     ⟨(blockIndex 54), (blockIndex 284), mark54, mark284, template182, [
       (EN.Certificate.SharedKeys.v36014, maskMove410), (EN.Certificate.SharedKeys.v36504,
       maskMove790)]⟩,
     ⟨(blockIndex 54), (blockIndex 285), mark54, mark285, template182, [
       (EN.Certificate.SharedKeys.v36015, maskMove410), (EN.Certificate.SharedKeys.v36505,
       maskMove790)]⟩,
     ⟨(blockIndex 54), (blockIndex 286), mark54, mark286, template182, [
       (EN.Certificate.SharedKeys.v36016, maskMove410), (EN.Certificate.SharedKeys.v36506,
       maskMove790)]⟩] (by checked_rfl)

end Representatives2336

end EN.Certificate.ReplayFlagActions.Block333
end

section
namespace EN.Certificate.ReplayFlagActions.Block333

namespace Representatives2368


open EN.Certificate.ReplayGluingRows.Block333

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block333.Templates.Part0005

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 54), (blockIndex 287), mark54, mark287, template182, [
      (EN.Certificate.SharedKeys.v36013, maskMove410), (EN.Certificate.SharedKeys.v36460,
      maskMove790)]⟩,
     ⟨(blockIndex 54), (blockIndex 288), mark54, mark288, template182, [
       (EN.Certificate.SharedKeys.v36014, maskMove412), (EN.Certificate.SharedKeys.v36469,
       maskMove790)]⟩,
     ⟨(blockIndex 54), (blockIndex 289), mark54, mark289, template182, [
       (EN.Certificate.SharedKeys.v36015, maskMove412), (EN.Certificate.SharedKeys.v36485,
       maskMove790)]⟩,
     ⟨(blockIndex 54), (blockIndex 290), mark54, mark290, template182, [
       (EN.Certificate.SharedKeys.v36016, maskMove412), (EN.Certificate.SharedKeys.v36486,
       maskMove791)]⟩,
     ⟨(blockIndex 54), (blockIndex 291), mark54, mark291, template183, [
       (EN.Certificate.SharedKeys.v36045, maskMove416), (EN.Certificate.SharedKeys.v36565,
       maskMove795)]⟩,
     ⟨(blockIndex 54), (blockIndex 292), mark54, mark292, template183, [
       (EN.Certificate.SharedKeys.v36060, maskMove416), (EN.Certificate.SharedKeys.v36574,
       maskMove795)]⟩,
     ⟨(blockIndex 54), (blockIndex 293), mark54, mark293, template183, [
       (EN.Certificate.SharedKeys.v36061, maskMove416), (EN.Certificate.SharedKeys.v36575,
       maskMove795)]⟩,
     ⟨(blockIndex 54), (blockIndex 294), mark54, mark294, template183, [
       (EN.Certificate.SharedKeys.v36036, maskMove416), (EN.Certificate.SharedKeys.v36522,
       maskMove795)]⟩,
     ⟨(blockIndex 54), (blockIndex 295), mark54, mark295, template183, [
       (EN.Certificate.SharedKeys.v36066, maskMove416), (EN.Certificate.SharedKeys.v36576,
       maskMove795)]⟩,
     ⟨(blockIndex 54), (blockIndex 296), mark54, mark296, template183, [
       (EN.Certificate.SharedKeys.v36067, maskMove416), (EN.Certificate.SharedKeys.v36577,
       maskMove795)]⟩,
     ⟨(blockIndex 54), (blockIndex 297), mark54, mark297, template183, [
       (EN.Certificate.SharedKeys.v36068, maskMove416), (EN.Certificate.SharedKeys.v36578,
       maskMove795)]⟩,
     ⟨(blockIndex 54), (blockIndex 298), mark54, mark298, template183, [
       (EN.Certificate.SharedKeys.v36062, maskMove416), (EN.Certificate.SharedKeys.v36532,
       maskMove795)]⟩,
     ⟨(blockIndex 54), (blockIndex 299), mark54, mark299, template183, [
       (EN.Certificate.SharedKeys.v36063, maskMove416), (EN.Certificate.SharedKeys.v36541,
       maskMove795)]⟩,
     ⟨(blockIndex 54), (blockIndex 300), mark54, mark300, template183, [
       (EN.Certificate.SharedKeys.v36064, maskMove416), (EN.Certificate.SharedKeys.v36557,
       maskMove795)]⟩,
     ⟨(blockIndex 54), (blockIndex 301), mark54, mark301, template183, [
       (EN.Certificate.SharedKeys.v36065, maskMove416), (EN.Certificate.SharedKeys.v36558,
       maskMove796)]⟩,
     ⟨(blockIndex 56), (blockIndex 56), mark56, mark56, template166, [
       (EN.Certificate.SharedKeys.v19966, maskMove173), (EN.Certificate.SharedKeys.v23845,
       maskMove529)]⟩,
     ⟨(blockIndex 56), (blockIndex 57), mark56, mark57, template166, [
       (EN.Certificate.SharedKeys.v19967, maskMove173), (EN.Certificate.SharedKeys.v23847,
       maskMove529)]⟩,
     ⟨(blockIndex 56), (blockIndex 58), mark56, mark58, template166, [
       (EN.Certificate.SharedKeys.v19970, maskMove173), (EN.Certificate.SharedKeys.v23848,
       maskMove529)]⟩,
     ⟨(blockIndex 56), (blockIndex 60), mark56, mark60, template166, [
       (EN.Certificate.SharedKeys.v19969, maskMove173), (EN.Certificate.SharedKeys.v23850,
       maskMove529)]⟩,
     ⟨(blockIndex 56), (blockIndex 61), mark56, mark61, template167, [
       (EN.Certificate.SharedKeys.v20415, maskMove177), (EN.Certificate.SharedKeys.v23957,
       maskMove533)]⟩,
     ⟨(blockIndex 56), (blockIndex 62), mark56, mark62, template167, [
       (EN.Certificate.SharedKeys.v20423, maskMove177), (EN.Certificate.SharedKeys.v23966,
       maskMove533)]⟩,
     ⟨(blockIndex 56), (blockIndex 67), mark56, mark67, template167, [
       (EN.Certificate.SharedKeys.v20424, maskMove177), (EN.Certificate.SharedKeys.v23967,
       maskMove533)]⟩,
     ⟨(blockIndex 56), (blockIndex 68), mark56, mark68, template167, [
       (EN.Certificate.SharedKeys.v20426, maskMove177), (EN.Certificate.SharedKeys.v23969,
       maskMove533)]⟩,
     ⟨(blockIndex 56), (blockIndex 69), mark56, mark69, template168, [
       (EN.Certificate.SharedKeys.v20552, maskMove182), (EN.Certificate.SharedKeys.v24018,
       maskMove540)]⟩,
     ⟨(blockIndex 56), (blockIndex 70), mark56, mark70, template168, [
       (EN.Certificate.SharedKeys.v20568, maskMove182), (EN.Certificate.SharedKeys.v24027,
       maskMove540)]⟩,
     ⟨(blockIndex 56), (blockIndex 72), mark56, mark72, template168, [
       (EN.Certificate.SharedKeys.v20560, maskMove182), (EN.Certificate.SharedKeys.v24018,
       maskMove542)]⟩,
     ⟨(blockIndex 56), (blockIndex 73), mark56, mark73, template168, [
       (EN.Certificate.SharedKeys.v20569, maskMove182), (EN.Certificate.SharedKeys.v24028,
       maskMove540)]⟩,
     ⟨(blockIndex 56), (blockIndex 74), mark56, mark74, template168, [
       (EN.Certificate.SharedKeys.v20571, maskMove182), (EN.Certificate.SharedKeys.v24029,
       maskMove540)]⟩,
     ⟨(blockIndex 56), (blockIndex 76), mark56, mark76, template168, [
       (EN.Certificate.SharedKeys.v20570, maskMove182), (EN.Certificate.SharedKeys.v24028,
       maskMove542)]⟩,
     ⟨(blockIndex 56), (blockIndex 77), mark56, mark77, template168, [
       (EN.Certificate.SharedKeys.v20572, maskMove182), (EN.Certificate.SharedKeys.v24030,
       maskMove540)]⟩,
     ⟨(blockIndex 56), (blockIndex 94), mark56, mark94, template169, [
       (EN.Certificate.SharedKeys.v24997, maskMove209), (EN.Certificate.SharedKeys.v29821,
       maskMove569)]⟩,
     ⟨(blockIndex 56), (blockIndex 95), mark56, mark95, template169, [
       (EN.Certificate.SharedKeys.v25000, maskMove210), (EN.Certificate.SharedKeys.v29826,
       maskMove569)]⟩] (by checked_rfl)

end Representatives2368

namespace Representatives2400


open EN.Certificate.ReplayGluingRows.Block333

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block333.Templates.Part0005

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 56), (blockIndex 96), mark56, mark96, template169, [
      (EN.Certificate.SharedKeys.v24999, maskMove210), (EN.Certificate.SharedKeys.v29825,
      maskMove569)]⟩,
     ⟨(blockIndex 56), (blockIndex 97), mark56, mark97, template169, [
       (EN.Certificate.SharedKeys.v25001, maskMove210), (EN.Certificate.SharedKeys.v29827,
       maskMove569)]⟩,
     ⟨(blockIndex 56), (blockIndex 98), mark56, mark98, template169, [
       (EN.Certificate.SharedKeys.v25002, maskMove210), (EN.Certificate.SharedKeys.v29830,
       maskMove569)]⟩,
     ⟨(blockIndex 56), (blockIndex 99), mark56, mark99, template170, [
       (EN.Certificate.SharedKeys.v25364, maskMove212), (EN.Certificate.SharedKeys.v29989,
       maskMove571)]⟩,
     ⟨(blockIndex 56), (blockIndex 100), mark56, mark100, template170, [
       (EN.Certificate.SharedKeys.v25373, maskMove212), (EN.Certificate.SharedKeys.v29990,
       maskMove571)]⟩,
     ⟨(blockIndex 56), (blockIndex 101), mark56, mark101, template170, [
       (EN.Certificate.SharedKeys.v25381, maskMove212), (EN.Certificate.SharedKeys.v29991,
       maskMove571)]⟩,
     ⟨(blockIndex 56), (blockIndex 105), mark56, mark105, template170, [
       (EN.Certificate.SharedKeys.v25382, maskMove212), (EN.Certificate.SharedKeys.v29992,
       maskMove571)]⟩,
     ⟨(blockIndex 56), (blockIndex 106), mark56, mark106, template170, [
       (EN.Certificate.SharedKeys.v25385, maskMove212), (EN.Certificate.SharedKeys.v29997,
       maskMove571)]⟩,
     ⟨(blockIndex 56), (blockIndex 107), mark56, mark107, template171, [
       (EN.Certificate.SharedKeys.v25482, maskMove217), (EN.Certificate.SharedKeys.v30080,
       maskMove575)]⟩,
     ⟨(blockIndex 56), (blockIndex 108), mark56, mark108, template171, [
       (EN.Certificate.SharedKeys.v25491, maskMove217), (EN.Certificate.SharedKeys.v30081,
       maskMove575)]⟩,
     ⟨(blockIndex 56), (blockIndex 109), mark56, mark109, template171, [
       (EN.Certificate.SharedKeys.v25500, maskMove217), (EN.Certificate.SharedKeys.v30082,
       maskMove575)]⟩,
     ⟨(blockIndex 56), (blockIndex 110), mark56, mark110, template171, [
       (EN.Certificate.SharedKeys.v25491, maskMove218), (EN.Certificate.SharedKeys.v30068,
       maskMove575)]⟩,
     ⟨(blockIndex 56), (blockIndex 111), mark56, mark111, template171, [
       (EN.Certificate.SharedKeys.v25501, maskMove217), (EN.Certificate.SharedKeys.v30084,
       maskMove575)]⟩,
     ⟨(blockIndex 56), (blockIndex 112), mark56, mark112, template171, [
       (EN.Certificate.SharedKeys.v25502, maskMove217), (EN.Certificate.SharedKeys.v30085,
       maskMove575)]⟩,
     ⟨(blockIndex 56), (blockIndex 113), mark56, mark113, template171, [
       (EN.Certificate.SharedKeys.v25503, maskMove217), (EN.Certificate.SharedKeys.v30086,
       maskMove575)]⟩,
     ⟨(blockIndex 56), (blockIndex 114), mark56, mark114, template171, [
       (EN.Certificate.SharedKeys.v25502, maskMove218), (EN.Certificate.SharedKeys.v30083,
       maskMove575)]⟩,
     ⟨(blockIndex 56), (blockIndex 115), mark56, mark115, template171, [
       (EN.Certificate.SharedKeys.v25505, maskMove217), (EN.Certificate.SharedKeys.v30088,
       maskMove575)]⟩,
     ⟨(blockIndex 56), (blockIndex 116), mark56, mark116, template172, [
       (EN.Certificate.SharedKeys.v27785, maskMove246), (EN.Certificate.SharedKeys.v33519,
       maskMove606)]⟩,
     ⟨(blockIndex 56), (blockIndex 117), mark56, mark117, template172, [
       (EN.Certificate.SharedKeys.v27790, maskMove246), (EN.Certificate.SharedKeys.v33530,
       maskMove606)]⟩,
     ⟨(blockIndex 56), (blockIndex 118), mark56, mark118, template172, [
       (EN.Certificate.SharedKeys.v27798, maskMove246), (EN.Certificate.SharedKeys.v33531,
       maskMove606)]⟩,
     ⟨(blockIndex 56), (blockIndex 119), mark56, mark119, template172, [
       (EN.Certificate.SharedKeys.v27793, maskMove247), (EN.Certificate.SharedKeys.v33532,
       maskMove606)]⟩,
     ⟨(blockIndex 56), (blockIndex 120), mark56, mark120, template172, [
       (EN.Certificate.SharedKeys.v27806, maskMove246), (EN.Certificate.SharedKeys.v33533,
       maskMove606)]⟩,
     ⟨(blockIndex 56), (blockIndex 121), mark56, mark121, template172, [
       (EN.Certificate.SharedKeys.v27807, maskMove246), (EN.Certificate.SharedKeys.v33534,
       maskMove606)]⟩,
     ⟨(blockIndex 56), (blockIndex 122), mark56, mark122, template172, [
       (EN.Certificate.SharedKeys.v27800, maskMove247), (EN.Certificate.SharedKeys.v33535,
       maskMove606)]⟩,
     ⟨(blockIndex 56), (blockIndex 123), mark56, mark123, template172, [
       (EN.Certificate.SharedKeys.v27808, maskMove246), (EN.Certificate.SharedKeys.v33537,
       maskMove606)]⟩,
     ⟨(blockIndex 56), (blockIndex 124), mark56, mark124, template173, [
       (EN.Certificate.SharedKeys.v27969, maskMove249), (EN.Certificate.SharedKeys.v33675,
       maskMove608)]⟩,
     ⟨(blockIndex 56), (blockIndex 125), mark56, mark125, template173, [
       (EN.Certificate.SharedKeys.v27979, maskMove249), (EN.Certificate.SharedKeys.v33686,
       maskMove608)]⟩,
     ⟨(blockIndex 56), (blockIndex 126), mark56, mark126, template173, [
       (EN.Certificate.SharedKeys.v27996, maskMove249), (EN.Certificate.SharedKeys.v33687,
       maskMove608)]⟩,
     ⟨(blockIndex 56), (blockIndex 127), mark56, mark127, template173, [
       (EN.Certificate.SharedKeys.v27988, maskMove249), (EN.Certificate.SharedKeys.v33664,
       maskMove608)]⟩,
     ⟨(blockIndex 56), (blockIndex 128), mark56, mark128, template173, [
       (EN.Certificate.SharedKeys.v28004, maskMove249), (EN.Certificate.SharedKeys.v33688,
       maskMove608)]⟩,
     ⟨(blockIndex 56), (blockIndex 129), mark56, mark129, template173, [
       (EN.Certificate.SharedKeys.v28007, maskMove249), (EN.Certificate.SharedKeys.v33689,
       maskMove608)]⟩,
     ⟨(blockIndex 56), (blockIndex 130), mark56, mark130, template173, [
       (EN.Certificate.SharedKeys.v28008, maskMove249), (EN.Certificate.SharedKeys.v33690,
       maskMove608)]⟩] (by checked_rfl)

end Representatives2400

end EN.Certificate.ReplayFlagActions.Block333
end

section
namespace EN.Certificate.ReplayFlagActions.Block333

namespace Representatives2432


open EN.Certificate.ReplayGluingRows.Block333

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block333.Templates.Part0005

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 56), (blockIndex 131), mark56, mark131, template173, [
      (EN.Certificate.SharedKeys.v28005, maskMove249), (EN.Certificate.SharedKeys.v33691,
      maskMove608)]⟩,
     ⟨(blockIndex 56), (blockIndex 132), mark56, mark132, template173, [
       (EN.Certificate.SharedKeys.v28009, maskMove249), (EN.Certificate.SharedKeys.v33693,
       maskMove608)]⟩,
     ⟨(blockIndex 56), (blockIndex 133), mark56, mark133, template174, [
       (EN.Certificate.SharedKeys.v29205, maskMove254), (EN.Certificate.SharedKeys.v34027,
       maskMove615)]⟩,
     ⟨(blockIndex 56), (blockIndex 134), mark56, mark134, template174, [
       (EN.Certificate.SharedKeys.v29215, maskMove254), (EN.Certificate.SharedKeys.v34039,
       maskMove615)]⟩,
     ⟨(blockIndex 56), (blockIndex 135), mark56, mark135, template174, [
       (EN.Certificate.SharedKeys.v29225, maskMove254), (EN.Certificate.SharedKeys.v34040,
       maskMove615)]⟩,
     ⟨(blockIndex 56), (blockIndex 136), mark56, mark136, template174, [
       (EN.Certificate.SharedKeys.v29226, maskMove254), (EN.Certificate.SharedKeys.v34042,
       maskMove615)]⟩,
     ⟨(blockIndex 56), (blockIndex 137), mark56, mark137, template174, [
       (EN.Certificate.SharedKeys.v29228, maskMove254), (EN.Certificate.SharedKeys.v34043,
       maskMove615)]⟩,
     ⟨(blockIndex 56), (blockIndex 138), mark56, mark138, template174, [
       (EN.Certificate.SharedKeys.v29229, maskMove254), (EN.Certificate.SharedKeys.v34044,
       maskMove615)]⟩,
     ⟨(blockIndex 56), (blockIndex 139), mark56, mark139, template174, [
       (EN.Certificate.SharedKeys.v29227, maskMove254), (EN.Certificate.SharedKeys.v34041,
       maskMove615)]⟩,
     ⟨(blockIndex 56), (blockIndex 140), mark56, mark140, template174, [
       (EN.Certificate.SharedKeys.v29230, maskMove254), (EN.Certificate.SharedKeys.v34045,
       maskMove615)]⟩,
     ⟨(blockIndex 56), (blockIndex 141), mark56, mark141, template174, [
       (EN.Certificate.SharedKeys.v29232, maskMove254), (EN.Certificate.SharedKeys.v34047,
       maskMove615)]⟩,
     ⟨(blockIndex 56), (blockIndex 142), mark56, mark142, template175, [
       (EN.Certificate.SharedKeys.v29494, maskMove257), (EN.Certificate.SharedKeys.v34209,
       maskMove618)]⟩,
     ⟨(blockIndex 56), (blockIndex 143), mark56, mark143, template175, [
       (EN.Certificate.SharedKeys.v29515, maskMove257), (EN.Certificate.SharedKeys.v34221,
       maskMove618)]⟩,
     ⟨(blockIndex 56), (blockIndex 144), mark56, mark144, template175, [
       (EN.Certificate.SharedKeys.v29525, maskMove257), (EN.Certificate.SharedKeys.v34222,
       maskMove618)]⟩,
     ⟨(blockIndex 56), (blockIndex 145), mark56, mark145, template175, [
       (EN.Certificate.SharedKeys.v29505, maskMove257), (EN.Certificate.SharedKeys.v34197,
       maskMove618)]⟩,
     ⟨(blockIndex 56), (blockIndex 146), mark56, mark146, template175, [
       (EN.Certificate.SharedKeys.v29526, maskMove257), (EN.Certificate.SharedKeys.v34224,
       maskMove618)]⟩,
     ⟨(blockIndex 56), (blockIndex 147), mark56, mark147, template175, [
       (EN.Certificate.SharedKeys.v29528, maskMove257), (EN.Certificate.SharedKeys.v34225,
       maskMove618)]⟩,
     ⟨(blockIndex 56), (blockIndex 148), mark56, mark148, template175, [
       (EN.Certificate.SharedKeys.v29529, maskMove257), (EN.Certificate.SharedKeys.v34226,
       maskMove618)]⟩,
     ⟨(blockIndex 56), (blockIndex 149), mark56, mark149, template175, [
       (EN.Certificate.SharedKeys.v29527, maskMove257), (EN.Certificate.SharedKeys.v34223,
       maskMove618)]⟩,
     ⟨(blockIndex 56), (blockIndex 150), mark56, mark150, template175, [
       (EN.Certificate.SharedKeys.v29530, maskMove257), (EN.Certificate.SharedKeys.v34227,
       maskMove618)]⟩,
     ⟨(blockIndex 56), (blockIndex 151), mark56, mark151, template175, [
       (EN.Certificate.SharedKeys.v29532, maskMove257), (EN.Certificate.SharedKeys.v34229,
       maskMove618)]⟩,
     ⟨(blockIndex 56), (blockIndex 226), mark56, mark226, template176, [
       (EN.Certificate.SharedKeys.v33112, maskMove348), (EN.Certificate.SharedKeys.v36141,
       maskMove708)]⟩,
     ⟨(blockIndex 56), (blockIndex 227), mark56, mark227, template176, [
       (EN.Certificate.SharedKeys.v33094, maskMove348), (EN.Certificate.SharedKeys.v36142,
       maskMove708)]⟩,
     ⟨(blockIndex 56), (blockIndex 229), mark56, mark229, template176, [
       (EN.Certificate.SharedKeys.v33117, maskMove348), (EN.Certificate.SharedKeys.v36143,
       maskMove708)]⟩,
     ⟨(blockIndex 56), (blockIndex 230), mark56, mark230, template176, [
       (EN.Certificate.SharedKeys.v33102, maskMove348), (EN.Certificate.SharedKeys.v36144,
       maskMove708)]⟩,
     ⟨(blockIndex 56), (blockIndex 232), mark56, mark232, template176, [
       (EN.Certificate.SharedKeys.v33108, maskMove348), (EN.Certificate.SharedKeys.v36146,
       maskMove708)]⟩,
     ⟨(blockIndex 56), (blockIndex 234), mark56, mark234, template177, [
       (EN.Certificate.SharedKeys.v35054, maskMove351), (EN.Certificate.SharedKeys.v36175,
       maskMove713)]⟩,
     ⟨(blockIndex 56), (blockIndex 235), mark56, mark235, template177, [
       (EN.Certificate.SharedKeys.v35061, maskMove351), (EN.Certificate.SharedKeys.v36183,
       maskMove713)]⟩,
     ⟨(blockIndex 56), (blockIndex 237), mark56, mark237, template177, [
       (EN.Certificate.SharedKeys.v35047, maskMove351), (EN.Certificate.SharedKeys.v36167,
       maskMove713)]⟩,
     ⟨(blockIndex 56), (blockIndex 238), mark56, mark238, template177, [
       (EN.Certificate.SharedKeys.v35062, maskMove351), (EN.Certificate.SharedKeys.v36186,
       maskMove713)]⟩,
     ⟨(blockIndex 56), (blockIndex 239), mark56, mark239, template177, [
       (EN.Certificate.SharedKeys.v35063, maskMove351), (EN.Certificate.SharedKeys.v36187,
       maskMove713)]⟩,
     ⟨(blockIndex 56), (blockIndex 241), mark56, mark241, template177, [
       (EN.Certificate.SharedKeys.v35064, maskMove351), (EN.Certificate.SharedKeys.v36185,
       maskMove713)]⟩] (by checked_rfl)

end Representatives2432

namespace Representatives2464


open EN.Certificate.ReplayGluingRows.Block333

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block333.Templates.Part0005

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 56), (blockIndex 243), mark56, mark243, template178, [
      (EN.Certificate.SharedKeys.v35251, maskMove360), (EN.Certificate.SharedKeys.v36252,
      maskMove720)]⟩,
     ⟨(blockIndex 56), (blockIndex 244), mark56, mark244, template178, [
       (EN.Certificate.SharedKeys.v35259, maskMove360), (EN.Certificate.SharedKeys.v36253,
       maskMove720)]⟩,
     ⟨(blockIndex 56), (blockIndex 246), mark56, mark246, template178, [
       (EN.Certificate.SharedKeys.v35261, maskMove360), (EN.Certificate.SharedKeys.v36255,
       maskMove720)]⟩,
     ⟨(blockIndex 56), (blockIndex 247), mark56, mark247, template178, [
       (EN.Certificate.SharedKeys.v35262, maskMove360), (EN.Certificate.SharedKeys.v36256,
       maskMove720)]⟩,
     ⟨(blockIndex 56), (blockIndex 249), mark56, mark249, template178, [
       (EN.Certificate.SharedKeys.v35260, maskMove360), (EN.Certificate.SharedKeys.v36254,
       maskMove720)]⟩,
     ⟨(blockIndex 56), (blockIndex 250), mark56, mark250, template178, [
       (EN.Certificate.SharedKeys.v35263, maskMove360), (EN.Certificate.SharedKeys.v36258,
       maskMove720)]⟩,
     ⟨(blockIndex 56), (blockIndex 252), mark56, mark252, template179, [
       (EN.Certificate.SharedKeys.v35353, maskMove364), (EN.Certificate.SharedKeys.v36293,
       maskMove726)]⟩,
     ⟨(blockIndex 56), (blockIndex 253), mark56, mark253, template179, [
       (EN.Certificate.SharedKeys.v35361, maskMove364), (EN.Certificate.SharedKeys.v36302,
       maskMove726)]⟩,
     ⟨(blockIndex 56), (blockIndex 255), mark56, mark255, template179, [
       (EN.Certificate.SharedKeys.v35345, maskMove364), (EN.Certificate.SharedKeys.v36284,
       maskMove726)]⟩,
     ⟨(blockIndex 56), (blockIndex 256), mark56, mark256, template179, [
       (EN.Certificate.SharedKeys.v35363, maskMove364), (EN.Certificate.SharedKeys.v36306,
       maskMove726)]⟩,
     ⟨(blockIndex 56), (blockIndex 257), mark56, mark257, template179, [
       (EN.Certificate.SharedKeys.v35364, maskMove364), (EN.Certificate.SharedKeys.v36307,
       maskMove726)]⟩,
     ⟨(blockIndex 56), (blockIndex 259), mark56, mark259, template179, [
       (EN.Certificate.SharedKeys.v35362, maskMove364), (EN.Certificate.SharedKeys.v36303,
       maskMove726)]⟩,
     ⟨(blockIndex 56), (blockIndex 260), mark56, mark260, template179, [
       (EN.Certificate.SharedKeys.v35365, maskMove364), (EN.Certificate.SharedKeys.v36305,
       maskMove726)]⟩,
     ⟨(blockIndex 56), (blockIndex 262), mark56, mark262, template180, [
       (EN.Certificate.SharedKeys.v35758, maskMove394), (EN.Certificate.SharedKeys.v36386,
       maskMove769)]⟩,
     ⟨(blockIndex 56), (blockIndex 263), mark56, mark263, template180, [
       (EN.Certificate.SharedKeys.v35762, maskMove394), (EN.Certificate.SharedKeys.v36395,
       maskMove769)]⟩,
     ⟨(blockIndex 56), (blockIndex 265), mark56, mark265, template180, [
       (EN.Certificate.SharedKeys.v35763, maskMove394), (EN.Certificate.SharedKeys.v36398,
       maskMove769)]⟩,
     ⟨(blockIndex 56), (blockIndex 266), mark56, mark266, template180, [
       (EN.Certificate.SharedKeys.v35764, maskMove394), (EN.Certificate.SharedKeys.v36399,
       maskMove769)]⟩,
     ⟨(blockIndex 56), (blockIndex 268), mark56, mark268, template180, [
       (EN.Certificate.SharedKeys.v35763, maskMove396), (EN.Certificate.SharedKeys.v36389,
       maskMove771)]⟩,
     ⟨(blockIndex 56), (blockIndex 269), mark56, mark269, template180, [
       (EN.Certificate.SharedKeys.v35764, maskMove396), (EN.Certificate.SharedKeys.v36397,
       maskMove769)]⟩,
     ⟨(blockIndex 56), (blockIndex 271), mark56, mark271, template181, [
       (EN.Certificate.SharedKeys.v35784, maskMove401), (EN.Certificate.SharedKeys.v36424,
       maskMove775)]⟩,
     ⟨(blockIndex 56), (blockIndex 272), mark56, mark272, template181, [
       (EN.Certificate.SharedKeys.v35792, maskMove401), (EN.Certificate.SharedKeys.v36433,
       maskMove775)]⟩,
     ⟨(blockIndex 56), (blockIndex 274), mark56, mark274, template181, [
       (EN.Certificate.SharedKeys.v35776, maskMove401), (EN.Certificate.SharedKeys.v36418,
       maskMove775)]⟩,
     ⟨(blockIndex 56), (blockIndex 275), mark56, mark275, template181, [
       (EN.Certificate.SharedKeys.v35795, maskMove401), (EN.Certificate.SharedKeys.v36436,
       maskMove775)]⟩,
     ⟨(blockIndex 56), (blockIndex 276), mark56, mark276, template181, [
       (EN.Certificate.SharedKeys.v35796, maskMove401), (EN.Certificate.SharedKeys.v36437,
       maskMove775)]⟩,
     ⟨(blockIndex 56), (blockIndex 278), mark56, mark278, template181, [
       (EN.Certificate.SharedKeys.v35793, maskMove401), (EN.Certificate.SharedKeys.v36427,
       maskMove777)]⟩,
     ⟨(blockIndex 56), (blockIndex 279), mark56, mark279, template181, [
       (EN.Certificate.SharedKeys.v35794, maskMove401), (EN.Certificate.SharedKeys.v36435,
       maskMove775)]⟩,
     ⟨(blockIndex 56), (blockIndex 281), mark56, mark281, template182, [
       (EN.Certificate.SharedKeys.v35999, maskMove410), (EN.Certificate.SharedKeys.v36492,
       maskMove790)]⟩,
     ⟨(blockIndex 56), (blockIndex 282), mark56, mark282, template182, [
       (EN.Certificate.SharedKeys.v36006, maskMove410), (EN.Certificate.SharedKeys.v36498,
       maskMove790)]⟩,
     ⟨(blockIndex 56), (blockIndex 284), mark56, mark284, template182, [
       (EN.Certificate.SharedKeys.v36008, maskMove410), (EN.Certificate.SharedKeys.v36499,
       maskMove790)]⟩,
     ⟨(blockIndex 56), (blockIndex 285), mark56, mark285, template182, [
       (EN.Certificate.SharedKeys.v36009, maskMove410), (EN.Certificate.SharedKeys.v36500,
       maskMove790)]⟩,
     ⟨(blockIndex 56), (blockIndex 287), mark56, mark287, template182, [
       (EN.Certificate.SharedKeys.v36007, maskMove410), (EN.Certificate.SharedKeys.v36459,
       maskMove790)]⟩,
     ⟨(blockIndex 56), (blockIndex 288), mark56, mark288, template182, [
       (EN.Certificate.SharedKeys.v36008, maskMove412), (EN.Certificate.SharedKeys.v36468,
       maskMove790)]⟩] (by checked_rfl)

end Representatives2464

end EN.Certificate.ReplayFlagActions.Block333
end

section
namespace EN.Certificate.ReplayFlagActions.Block333

namespace Representatives2496


open EN.Certificate.ReplayGluingRows.Block333

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block333.Templates.Part0005

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 56), (blockIndex 289), mark56, mark289, template182, [
      (EN.Certificate.SharedKeys.v36009, maskMove412), (EN.Certificate.SharedKeys.v36484,
      maskMove790)]⟩,
     ⟨(blockIndex 56), (blockIndex 291), mark56, mark291, template183, [
       (EN.Certificate.SharedKeys.v36044, maskMove416), (EN.Certificate.SharedKeys.v36564,
       maskMove795)]⟩,
     ⟨(blockIndex 56), (blockIndex 292), mark56, mark292, template183, [
       (EN.Certificate.SharedKeys.v36053, maskMove416), (EN.Certificate.SharedKeys.v36570,
       maskMove795)]⟩,
     ⟨(blockIndex 56), (blockIndex 294), mark56, mark294, template183, [
       (EN.Certificate.SharedKeys.v36035, maskMove416), (EN.Certificate.SharedKeys.v36521,
       maskMove795)]⟩,
     ⟨(blockIndex 56), (blockIndex 295), mark56, mark295, template183, [
       (EN.Certificate.SharedKeys.v36057, maskMove416), (EN.Certificate.SharedKeys.v36571,
       maskMove795)]⟩,
     ⟨(blockIndex 56), (blockIndex 296), mark56, mark296, template183, [
       (EN.Certificate.SharedKeys.v36058, maskMove416), (EN.Certificate.SharedKeys.v36572,
       maskMove795)]⟩,
     ⟨(blockIndex 56), (blockIndex 298), mark56, mark298, template183, [
       (EN.Certificate.SharedKeys.v36054, maskMove416), (EN.Certificate.SharedKeys.v36531,
       maskMove795)]⟩,
     ⟨(blockIndex 56), (blockIndex 299), mark56, mark299, template183, [
       (EN.Certificate.SharedKeys.v36055, maskMove416), (EN.Certificate.SharedKeys.v36540,
       maskMove795)]⟩,
     ⟨(blockIndex 56), (blockIndex 300), mark56, mark300, template183, [
       (EN.Certificate.SharedKeys.v36056, maskMove416), (EN.Certificate.SharedKeys.v36556,
       maskMove795)]⟩,
     ⟨(blockIndex 57), (blockIndex 57), mark57, mark57, template166, [
       (EN.Certificate.SharedKeys.v19971, maskMove173), (EN.Certificate.SharedKeys.v23859,
       maskMove529)]⟩,
     ⟨(blockIndex 57), (blockIndex 58), mark57, mark58, template166, [
       (EN.Certificate.SharedKeys.v19973, maskMove173), (EN.Certificate.SharedKeys.v23860,
       maskMove529)]⟩,
     ⟨(blockIndex 57), (blockIndex 60), mark57, mark60, template166, [
       (EN.Certificate.SharedKeys.v19972, maskMove174), (EN.Certificate.SharedKeys.v23861,
       maskMove530)]⟩,
     ⟨(blockIndex 57), (blockIndex 61), mark57, mark61, template167, [
       (EN.Certificate.SharedKeys.v20417, maskMove177), (EN.Certificate.SharedKeys.v23959,
       maskMove533)]⟩,
     ⟨(blockIndex 57), (blockIndex 62), mark57, mark62, template167, [
       (EN.Certificate.SharedKeys.v20419, maskMove179), (EN.Certificate.SharedKeys.v23961,
       maskMove535)]⟩,
     ⟨(blockIndex 57), (blockIndex 68), mark57, mark68, template167, [
       (EN.Certificate.SharedKeys.v20421, maskMove179), (EN.Certificate.SharedKeys.v23963,
       maskMove535)]⟩,
     ⟨(blockIndex 57), (blockIndex 69), mark57, mark69, template168, [
       (EN.Certificate.SharedKeys.v20554, maskMove182), (EN.Certificate.SharedKeys.v24020,
       maskMove540)]⟩,
     ⟨(blockIndex 57), (blockIndex 70), mark57, mark70, template168, [
       (EN.Certificate.SharedKeys.v20576, maskMove182), (EN.Certificate.SharedKeys.v24034,
       maskMove540)]⟩,
     ⟨(blockIndex 57), (blockIndex 72), mark57, mark72, template168, [
       (EN.Certificate.SharedKeys.v20562, maskMove182), (EN.Certificate.SharedKeys.v24021,
       maskMove542)]⟩,
     ⟨(blockIndex 57), (blockIndex 73), mark57, mark73, template168, [
       (EN.Certificate.SharedKeys.v20582, maskMove182), (EN.Certificate.SharedKeys.v24039,
       maskMove540)]⟩,
     ⟨(blockIndex 57), (blockIndex 74), mark57, mark74, template168, [
       (EN.Certificate.SharedKeys.v20584, maskMove182), (EN.Certificate.SharedKeys.v24041,
       maskMove540)]⟩,
     ⟨(blockIndex 57), (blockIndex 76), mark57, mark76, template168, [
       (EN.Certificate.SharedKeys.v20583, maskMove182), (EN.Certificate.SharedKeys.v24040,
       maskMove540)]⟩,
     ⟨(blockIndex 57), (blockIndex 77), mark57, mark77, template168, [
       (EN.Certificate.SharedKeys.v20585, maskMove182), (EN.Certificate.SharedKeys.v24042,
       maskMove540)]⟩,
     ⟨(blockIndex 57), (blockIndex 95), mark57, mark95, template169, [
       (EN.Certificate.SharedKeys.v25008, maskMove209), (EN.Certificate.SharedKeys.v29845,
       maskMove568)]⟩,
     ⟨(blockIndex 57), (blockIndex 96), mark57, mark96, template169, [
       (EN.Certificate.SharedKeys.v25009, maskMove209), (EN.Certificate.SharedKeys.v29846,
       maskMove569)]⟩,
     ⟨(blockIndex 57), (blockIndex 97), mark57, mark97, template169, [
       (EN.Certificate.SharedKeys.v25010, maskMove209), (EN.Certificate.SharedKeys.v29847,
       maskMove568)]⟩,
     ⟨(blockIndex 57), (blockIndex 98), mark57, mark98, template169, [
       (EN.Certificate.SharedKeys.v25012, maskMove209), (EN.Certificate.SharedKeys.v29849,
       maskMove568)]⟩,
     ⟨(blockIndex 57), (blockIndex 99), mark57, mark99, template170, [
       (EN.Certificate.SharedKeys.v25366, maskMove212), (EN.Certificate.SharedKeys.v30002,
       maskMove571)]⟩,
     ⟨(blockIndex 57), (blockIndex 100), mark57, mark100, template170, [
       (EN.Certificate.SharedKeys.v25375, maskMove212), (EN.Certificate.SharedKeys.v30010,
       maskMove571)]⟩,
     ⟨(blockIndex 57), (blockIndex 101), mark57, mark101, template170, [
       (EN.Certificate.SharedKeys.v25377, maskMove213), (EN.Certificate.SharedKeys.v30011,
       maskMove572)]⟩,
     ⟨(blockIndex 57), (blockIndex 106), mark57, mark106, template170, [
       (EN.Certificate.SharedKeys.v25378, maskMove213), (EN.Certificate.SharedKeys.v30014,
       maskMove572)]⟩,
     ⟨(blockIndex 57), (blockIndex 107), mark57, mark107, template171, [
       (EN.Certificate.SharedKeys.v25484, maskMove217), (EN.Certificate.SharedKeys.v30094,
       maskMove575)]⟩,
     ⟨(blockIndex 57), (blockIndex 108), mark57, mark108, template171, [
       (EN.Certificate.SharedKeys.v25493, maskMove217), (EN.Certificate.SharedKeys.v30103,
       maskMove575)]⟩] (by checked_rfl)

end Representatives2496

namespace Representatives2528


open EN.Certificate.ReplayGluingRows.Block333

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block333.Templates.Part0005

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 57), (blockIndex 109), mark57, mark109, template171, [
      (EN.Certificate.SharedKeys.v25507, maskMove217), (EN.Certificate.SharedKeys.v30111,
      maskMove575)]⟩,
     ⟨(blockIndex 57), (blockIndex 110), mark57, mark110, template171, [
       (EN.Certificate.SharedKeys.v25493, maskMove218), (EN.Certificate.SharedKeys.v30073,
       maskMove575)]⟩,
     ⟨(blockIndex 57), (blockIndex 111), mark57, mark111, template171, [
       (EN.Certificate.SharedKeys.v25512, maskMove217), (EN.Certificate.SharedKeys.v30124,
       maskMove575)]⟩,
     ⟨(blockIndex 57), (blockIndex 112), mark57, mark112, template171, [
       (EN.Certificate.SharedKeys.v25513, maskMove217), (EN.Certificate.SharedKeys.v30125,
       maskMove575)]⟩,
     ⟨(blockIndex 57), (blockIndex 113), mark57, mark113, template171, [
       (EN.Certificate.SharedKeys.v25514, maskMove217), (EN.Certificate.SharedKeys.v30126,
       maskMove575)]⟩,
     ⟨(blockIndex 57), (blockIndex 114), mark57, mark114, template171, [
       (EN.Certificate.SharedKeys.v25513, maskMove218), (EN.Certificate.SharedKeys.v30118,
       maskMove575)]⟩,
     ⟨(blockIndex 57), (blockIndex 115), mark57, mark115, template171, [
       (EN.Certificate.SharedKeys.v25516, maskMove217), (EN.Certificate.SharedKeys.v30128,
       maskMove575)]⟩,
     ⟨(blockIndex 57), (blockIndex 116), mark57, mark116, template172, [
       (EN.Certificate.SharedKeys.v27783, maskMove247), (EN.Certificate.SharedKeys.v33522,
       maskMove606)]⟩,
     ⟨(blockIndex 57), (blockIndex 117), mark57, mark117, template172, [
       (EN.Certificate.SharedKeys.v27791, maskMove246), (EN.Certificate.SharedKeys.v33541,
       maskMove606)]⟩,
     ⟨(blockIndex 57), (blockIndex 118), mark57, mark118, template172, [
       (EN.Certificate.SharedKeys.v27792, maskMove247), (EN.Certificate.SharedKeys.v33549,
       maskMove606)]⟩,
     ⟨(blockIndex 57), (blockIndex 119), mark57, mark119, template172, [
       (EN.Certificate.SharedKeys.v27788, maskMove247), (EN.Certificate.SharedKeys.v33556,
       maskMove606)]⟩,
     ⟨(blockIndex 57), (blockIndex 120), mark57, mark120, template172, [
       (EN.Certificate.SharedKeys.v27794, maskMove247), (EN.Certificate.SharedKeys.v33557,
       maskMove606)]⟩,
     ⟨(blockIndex 57), (blockIndex 121), mark57, mark121, template172, [
       (EN.Certificate.SharedKeys.v27796, maskMove247), (EN.Certificate.SharedKeys.v33558,
       maskMove606)]⟩,
     ⟨(blockIndex 57), (blockIndex 122), mark57, mark122, template172, [
       (EN.Certificate.SharedKeys.v27789, maskMove247), (EN.Certificate.SharedKeys.v33559,
       maskMove606)]⟩,
     ⟨(blockIndex 57), (blockIndex 123), mark57, mark123, template172, [
       (EN.Certificate.SharedKeys.v27795, maskMove247), (EN.Certificate.SharedKeys.v33561,
       maskMove606)]⟩,
     ⟨(blockIndex 57), (blockIndex 124), mark57, mark124, template173, [
       (EN.Certificate.SharedKeys.v27970, maskMove249), (EN.Certificate.SharedKeys.v33678,
       maskMove608)]⟩,
     ⟨(blockIndex 57), (blockIndex 125), mark57, mark125, template173, [
       (EN.Certificate.SharedKeys.v27980, maskMove249), (EN.Certificate.SharedKeys.v33697,
       maskMove608)]⟩,
     ⟨(blockIndex 57), (blockIndex 126), mark57, mark126, template173, [
       (EN.Certificate.SharedKeys.v27997, maskMove249), (EN.Certificate.SharedKeys.v33705,
       maskMove608)]⟩,
     ⟨(blockIndex 57), (blockIndex 127), mark57, mark127, template173, [
       (EN.Certificate.SharedKeys.v27989, maskMove249), (EN.Certificate.SharedKeys.v33667,
       maskMove608)]⟩,
     ⟨(blockIndex 57), (blockIndex 128), mark57, mark128, template173, [
       (EN.Certificate.SharedKeys.v28010, maskMove249), (EN.Certificate.SharedKeys.v33712,
       maskMove608)]⟩,
     ⟨(blockIndex 57), (blockIndex 129), mark57, mark129, template173, [
       (EN.Certificate.SharedKeys.v28013, maskMove249), (EN.Certificate.SharedKeys.v33713,
       maskMove608)]⟩,
     ⟨(blockIndex 57), (blockIndex 130), mark57, mark130, template173, [
       (EN.Certificate.SharedKeys.v28014, maskMove249), (EN.Certificate.SharedKeys.v33714,
       maskMove608)]⟩,
     ⟨(blockIndex 57), (blockIndex 131), mark57, mark131, template173, [
       (EN.Certificate.SharedKeys.v28011, maskMove249), (EN.Certificate.SharedKeys.v33715,
       maskMove608)]⟩,
     ⟨(blockIndex 57), (blockIndex 132), mark57, mark132, template173, [
       (EN.Certificate.SharedKeys.v28015, maskMove249), (EN.Certificate.SharedKeys.v33717,
       maskMove608)]⟩,
     ⟨(blockIndex 57), (blockIndex 133), mark57, mark133, template174, [
       (EN.Certificate.SharedKeys.v29207, maskMove254), (EN.Certificate.SharedKeys.v34031,
       maskMove615)]⟩,
     ⟨(blockIndex 57), (blockIndex 134), mark57, mark134, template174, [
       (EN.Certificate.SharedKeys.v29217, maskMove254), (EN.Certificate.SharedKeys.v34052,
       maskMove615)]⟩,
     ⟨(blockIndex 57), (blockIndex 135), mark57, mark135, template174, [
       (EN.Certificate.SharedKeys.v29234, maskMove254), (EN.Certificate.SharedKeys.v34061,
       maskMove615)]⟩,
     ⟨(blockIndex 57), (blockIndex 136), mark57, mark136, template174, [
       (EN.Certificate.SharedKeys.v29241, maskMove254), (EN.Certificate.SharedKeys.v34076,
       maskMove615)]⟩,
     ⟨(blockIndex 57), (blockIndex 137), mark57, mark137, template174, [
       (EN.Certificate.SharedKeys.v29243, maskMove254), (EN.Certificate.SharedKeys.v34077,
       maskMove615)]⟩,
     ⟨(blockIndex 57), (blockIndex 138), mark57, mark138, template174, [
       (EN.Certificate.SharedKeys.v29244, maskMove254), (EN.Certificate.SharedKeys.v34078,
       maskMove615)]⟩,
     ⟨(blockIndex 57), (blockIndex 139), mark57, mark139, template174, [
       (EN.Certificate.SharedKeys.v29242, maskMove254), (EN.Certificate.SharedKeys.v34069,
       maskMove615)]⟩,
     ⟨(blockIndex 57), (blockIndex 140), mark57, mark140, template174, [
       (EN.Certificate.SharedKeys.v29245, maskMove254), (EN.Certificate.SharedKeys.v34079,
       maskMove615)]⟩] (by checked_rfl)

end Representatives2528

end EN.Certificate.ReplayFlagActions.Block333
end
end
end
end

/- ENReplay.Batches.GroupedProofsBlock333.B0005 -/
section
section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block333

namespace Representatives2560


open EN.Certificate.ReplayGluingRows.Block333

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block333.Templates.Part0005

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 57), (blockIndex 141), mark57, mark141, template174, [
      (EN.Certificate.SharedKeys.v29247, maskMove254), (EN.Certificate.SharedKeys.v34081,
      maskMove615)]⟩,
     ⟨(blockIndex 57), (blockIndex 142), mark57, mark142, template175, [
       (EN.Certificate.SharedKeys.v29496, maskMove257), (EN.Certificate.SharedKeys.v34213,
       maskMove618)]⟩,
     ⟨(blockIndex 57), (blockIndex 143), mark57, mark143, template175, [
       (EN.Certificate.SharedKeys.v29517, maskMove257), (EN.Certificate.SharedKeys.v34234,
       maskMove618)]⟩,
     ⟨(blockIndex 57), (blockIndex 144), mark57, mark144, template175, [
       (EN.Certificate.SharedKeys.v29534, maskMove257), (EN.Certificate.SharedKeys.v34243,
       maskMove618)]⟩,
     ⟨(blockIndex 57), (blockIndex 145), mark57, mark145, template175, [
       (EN.Certificate.SharedKeys.v29507, maskMove257), (EN.Certificate.SharedKeys.v34201,
       maskMove618)]⟩,
     ⟨(blockIndex 57), (blockIndex 146), mark57, mark146, template175, [
       (EN.Certificate.SharedKeys.v29541, maskMove257), (EN.Certificate.SharedKeys.v34258,
       maskMove618)]⟩,
     ⟨(blockIndex 57), (blockIndex 147), mark57, mark147, template175, [
       (EN.Certificate.SharedKeys.v29543, maskMove257), (EN.Certificate.SharedKeys.v34259,
       maskMove618)]⟩,
     ⟨(blockIndex 57), (blockIndex 148), mark57, mark148, template175, [
       (EN.Certificate.SharedKeys.v29544, maskMove257), (EN.Certificate.SharedKeys.v34260,
       maskMove618)]⟩,
     ⟨(blockIndex 57), (blockIndex 149), mark57, mark149, template175, [
       (EN.Certificate.SharedKeys.v29542, maskMove257), (EN.Certificate.SharedKeys.v34251,
       maskMove618)]⟩,
     ⟨(blockIndex 57), (blockIndex 150), mark57, mark150, template175, [
       (EN.Certificate.SharedKeys.v29545, maskMove257), (EN.Certificate.SharedKeys.v34261,
       maskMove618)]⟩,
     ⟨(blockIndex 57), (blockIndex 151), mark57, mark151, template175, [
       (EN.Certificate.SharedKeys.v29547, maskMove257), (EN.Certificate.SharedKeys.v34263,
       maskMove618)]⟩,
     ⟨(blockIndex 57), (blockIndex 226), mark57, mark226, template176, [
       (EN.Certificate.SharedKeys.v33111, maskMove348), (EN.Certificate.SharedKeys.v36145,
       maskMove710)]⟩,
     ⟨(blockIndex 57), (blockIndex 227), mark57, mark227, template176, [
       (EN.Certificate.SharedKeys.v33093, maskMove348), (EN.Certificate.SharedKeys.v36150,
       maskMove708)]⟩,
     ⟨(blockIndex 57), (blockIndex 229), mark57, mark229, template176, [
       (EN.Certificate.SharedKeys.v33116, maskMove348), (EN.Certificate.SharedKeys.v36154,
       maskMove708)]⟩,
     ⟨(blockIndex 57), (blockIndex 230), mark57, mark230, template176, [
       (EN.Certificate.SharedKeys.v33101, maskMove348), (EN.Certificate.SharedKeys.v36155,
       maskMove708)]⟩,
     ⟨(blockIndex 57), (blockIndex 232), mark57, mark232, template176, [
       (EN.Certificate.SharedKeys.v33107, maskMove348), (EN.Certificate.SharedKeys.v36157,
       maskMove708)]⟩,
     ⟨(blockIndex 57), (blockIndex 234), mark57, mark234, template177, [
       (EN.Certificate.SharedKeys.v35056, maskMove351), (EN.Certificate.SharedKeys.v36179,
       maskMove713)]⟩,
     ⟨(blockIndex 57), (blockIndex 235), mark57, mark235, template177, [
       (EN.Certificate.SharedKeys.v35068, maskMove351), (EN.Certificate.SharedKeys.v36194,
       maskMove713)]⟩,
     ⟨(blockIndex 57), (blockIndex 237), mark57, mark237, template177, [
       (EN.Certificate.SharedKeys.v35049, maskMove351), (EN.Certificate.SharedKeys.v36171,
       maskMove713)]⟩,
     ⟨(blockIndex 57), (blockIndex 238), mark57, mark238, template177, [
       (EN.Certificate.SharedKeys.v35074, maskMove351), (EN.Certificate.SharedKeys.v36209,
       maskMove713)]⟩,
     ⟨(blockIndex 57), (blockIndex 239), mark57, mark239, template177, [
       (EN.Certificate.SharedKeys.v35075, maskMove351), (EN.Certificate.SharedKeys.v36210,
       maskMove713)]⟩,
     ⟨(blockIndex 57), (blockIndex 241), mark57, mark241, template177, [
       (EN.Certificate.SharedKeys.v35076, maskMove351), (EN.Certificate.SharedKeys.v36205,
       maskMove713)]⟩,
     ⟨(blockIndex 57), (blockIndex 243), mark57, mark243, template178, [
       (EN.Certificate.SharedKeys.v35254, maskMove360), (EN.Certificate.SharedKeys.v36257,
       maskMove722)]⟩,
     ⟨(blockIndex 57), (blockIndex 244), mark57, mark244, template178, [
       (EN.Certificate.SharedKeys.v35268, maskMove360), (EN.Certificate.SharedKeys.v36263,
       maskMove720)]⟩,
     ⟨(blockIndex 57), (blockIndex 246), mark57, mark246, template178, [
       (EN.Certificate.SharedKeys.v35279, maskMove360), (EN.Certificate.SharedKeys.v36271,
       maskMove720)]⟩,
     ⟨(blockIndex 57), (blockIndex 247), mark57, mark247, template178, [
       (EN.Certificate.SharedKeys.v35280, maskMove360), (EN.Certificate.SharedKeys.v36272,
       maskMove720)]⟩,
     ⟨(blockIndex 57), (blockIndex 249), mark57, mark249, template178, [
       (EN.Certificate.SharedKeys.v35275, maskMove360), (EN.Certificate.SharedKeys.v36268,
       maskMove720)]⟩,
     ⟨(blockIndex 57), (blockIndex 250), mark57, mark250, template178, [
       (EN.Certificate.SharedKeys.v35281, maskMove360), (EN.Certificate.SharedKeys.v36274,
       maskMove720)]⟩,
     ⟨(blockIndex 57), (blockIndex 252), mark57, mark252, template179, [
       (EN.Certificate.SharedKeys.v35356, maskMove364), (EN.Certificate.SharedKeys.v36298,
       maskMove726)]⟩,
     ⟨(blockIndex 57), (blockIndex 253), mark57, mark253, template179, [
       (EN.Certificate.SharedKeys.v35370, maskMove364), (EN.Certificate.SharedKeys.v36315,
       maskMove726)]⟩,
     ⟨(blockIndex 57), (blockIndex 255), mark57, mark255, template179, [
       (EN.Certificate.SharedKeys.v35348, maskMove364), (EN.Certificate.SharedKeys.v36289,
       maskMove726)]⟩,
     ⟨(blockIndex 57), (blockIndex 256), mark57, mark256, template179, [
       (EN.Certificate.SharedKeys.v35381, maskMove364), (EN.Certificate.SharedKeys.v36336,
       maskMove726)]⟩] (by checked_rfl)

end Representatives2560

namespace Representatives2592


open EN.Certificate.ReplayGluingRows.Block333

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block333.Templates.Part0005

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 57), (blockIndex 257), mark57, mark257, template179, [
      (EN.Certificate.SharedKeys.v35382, maskMove364), (EN.Certificate.SharedKeys.v36337,
      maskMove726)]⟩,
     ⟨(blockIndex 57), (blockIndex 259), mark57, mark259, template179, [
       (EN.Certificate.SharedKeys.v35377, maskMove364), (EN.Certificate.SharedKeys.v36322,
       maskMove726)]⟩,
     ⟨(blockIndex 57), (blockIndex 260), mark57, mark260, template179, [
       (EN.Certificate.SharedKeys.v35383, maskMove364), (EN.Certificate.SharedKeys.v36332,
       maskMove726)]⟩,
     ⟨(blockIndex 57), (blockIndex 262), mark57, mark262, template180, [
       (EN.Certificate.SharedKeys.v35759, maskMove397), (EN.Certificate.SharedKeys.v36391,
       maskMove769)]⟩,
     ⟨(blockIndex 57), (blockIndex 263), mark57, mark263, template180, [
       (EN.Certificate.SharedKeys.v35768, maskMove397), (EN.Certificate.SharedKeys.v36405,
       maskMove769)]⟩,
     ⟨(blockIndex 57), (blockIndex 265), mark57, mark265, template180, [
       (EN.Certificate.SharedKeys.v35766, maskMove397), (EN.Certificate.SharedKeys.v36409,
       maskMove769)]⟩,
     ⟨(blockIndex 57), (blockIndex 266), mark57, mark266, template180, [
       (EN.Certificate.SharedKeys.v35769, maskMove397), (EN.Certificate.SharedKeys.v36410,
       maskMove769)]⟩,
     ⟨(blockIndex 57), (blockIndex 268), mark57, mark268, template180, [
       (EN.Certificate.SharedKeys.v35767, maskMove397), (EN.Certificate.SharedKeys.v36391,
       maskMove771)]⟩,
     ⟨(blockIndex 57), (blockIndex 269), mark57, mark269, template180, [
       (EN.Certificate.SharedKeys.v35770, maskMove397), (EN.Certificate.SharedKeys.v36405,
       maskMove771)]⟩,
     ⟨(blockIndex 57), (blockIndex 271), mark57, mark271, template181, [
       (EN.Certificate.SharedKeys.v35788, maskMove401), (EN.Certificate.SharedKeys.v36429,
       maskMove775)]⟩,
     ⟨(blockIndex 57), (blockIndex 272), mark57, mark272, template181, [
       (EN.Certificate.SharedKeys.v35803, maskMove401), (EN.Certificate.SharedKeys.v36443,
       maskMove775)]⟩,
     ⟨(blockIndex 57), (blockIndex 274), mark57, mark274, template181, [
       (EN.Certificate.SharedKeys.v35780, maskMove401), (EN.Certificate.SharedKeys.v36420,
       maskMove775)]⟩,
     ⟨(blockIndex 57), (blockIndex 275), mark57, mark275, template181, [
       (EN.Certificate.SharedKeys.v35818, maskMove401), (EN.Certificate.SharedKeys.v36447,
       maskMove775)]⟩,
     ⟨(blockIndex 57), (blockIndex 276), mark57, mark276, template181, [
       (EN.Certificate.SharedKeys.v35819, maskMove401), (EN.Certificate.SharedKeys.v36448,
       maskMove775)]⟩,
     ⟨(blockIndex 57), (blockIndex 278), mark57, mark278, template181, [
       (EN.Certificate.SharedKeys.v35809, maskMove401), (EN.Certificate.SharedKeys.v36429,
       maskMove777)]⟩,
     ⟨(blockIndex 57), (blockIndex 279), mark57, mark279, template181, [
       (EN.Certificate.SharedKeys.v35814, maskMove401), (EN.Certificate.SharedKeys.v36443,
       maskMove777)]⟩,
     ⟨(blockIndex 57), (blockIndex 281), mark57, mark281, template182, [
       (EN.Certificate.SharedKeys.v36002, maskMove410), (EN.Certificate.SharedKeys.v36494,
       maskMove790)]⟩,
     ⟨(blockIndex 57), (blockIndex 282), mark57, mark282, template182, [
       (EN.Certificate.SharedKeys.v36014, maskMove410), (EN.Certificate.SharedKeys.v36504,
       maskMove790)]⟩,
     ⟨(blockIndex 57), (blockIndex 284), mark57, mark284, template182, [
       (EN.Certificate.SharedKeys.v36022, maskMove410), (EN.Certificate.SharedKeys.v36508,
       maskMove790)]⟩,
     ⟨(blockIndex 57), (blockIndex 285), mark57, mark285, template182, [
       (EN.Certificate.SharedKeys.v36023, maskMove410), (EN.Certificate.SharedKeys.v36509,
       maskMove790)]⟩,
     ⟨(blockIndex 57), (blockIndex 287), mark57, mark287, template182, [
       (EN.Certificate.SharedKeys.v36019, maskMove410), (EN.Certificate.SharedKeys.v36461,
       maskMove790)]⟩,
     ⟨(blockIndex 57), (blockIndex 288), mark57, mark288, template182, [
       (EN.Certificate.SharedKeys.v36024, maskMove410), (EN.Certificate.SharedKeys.v36470,
       maskMove790)]⟩,
     ⟨(blockIndex 57), (blockIndex 289), mark57, mark289, template182, [
       (EN.Certificate.SharedKeys.v36025, maskMove410), (EN.Certificate.SharedKeys.v36487,
       maskMove790)]⟩,
     ⟨(blockIndex 57), (blockIndex 291), mark57, mark291, template183, [
       (EN.Certificate.SharedKeys.v36049, maskMove416), (EN.Certificate.SharedKeys.v36566,
       maskMove795)]⟩,
     ⟨(blockIndex 57), (blockIndex 292), mark57, mark292, template183, [
       (EN.Certificate.SharedKeys.v36066, maskMove416), (EN.Certificate.SharedKeys.v36576,
       maskMove795)]⟩,
     ⟨(blockIndex 57), (blockIndex 294), mark57, mark294, template183, [
       (EN.Certificate.SharedKeys.v36040, maskMove416), (EN.Certificate.SharedKeys.v36523,
       maskMove795)]⟩,
     ⟨(blockIndex 57), (blockIndex 295), mark57, mark295, template183, [
       (EN.Certificate.SharedKeys.v36087, maskMove416), (EN.Certificate.SharedKeys.v36580,
       maskMove795)]⟩,
     ⟨(blockIndex 57), (blockIndex 296), mark57, mark296, template183, [
       (EN.Certificate.SharedKeys.v36088, maskMove416), (EN.Certificate.SharedKeys.v36581,
       maskMove795)]⟩,
     ⟨(blockIndex 57), (blockIndex 298), mark57, mark298, template183, [
       (EN.Certificate.SharedKeys.v36073, maskMove416), (EN.Certificate.SharedKeys.v36533,
       maskMove795)]⟩,
     ⟨(blockIndex 57), (blockIndex 299), mark57, mark299, template183, [
       (EN.Certificate.SharedKeys.v36078, maskMove416), (EN.Certificate.SharedKeys.v36542,
       maskMove795)]⟩,
     ⟨(blockIndex 57), (blockIndex 300), mark57, mark300, template183, [
       (EN.Certificate.SharedKeys.v36083, maskMove416), (EN.Certificate.SharedKeys.v36559,
       maskMove795)]⟩,
     ⟨(blockIndex 58), (blockIndex 58), mark58, mark58, template166, [
       (EN.Certificate.SharedKeys.v19977, maskMove173), (EN.Certificate.SharedKeys.v23863,
       maskMove529)]⟩] (by checked_rfl)

end Representatives2592

end EN.Certificate.ReplayFlagActions.Block333
end

section
namespace EN.Certificate.ReplayFlagActions.Block333

namespace Representatives2624


open EN.Certificate.ReplayGluingRows.Block333

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block333.Templates.Part0005

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 58), (blockIndex 59), mark58, mark59, template166, [
      (EN.Certificate.SharedKeys.v19978, maskMove173), (EN.Certificate.SharedKeys.v23864,
      maskMove529)]⟩,
     ⟨(blockIndex 58), (blockIndex 60), mark58, mark60, template166, [
       (EN.Certificate.SharedKeys.v19976, maskMove174), (EN.Certificate.SharedKeys.v23865,
       maskMove530)]⟩,
     ⟨(blockIndex 58), (blockIndex 62), mark58, mark62, template167, [
       (EN.Certificate.SharedKeys.v20430, maskMove177), (EN.Certificate.SharedKeys.v23974,
       maskMove533)]⟩,
     ⟨(blockIndex 58), (blockIndex 63), mark58, mark63, template167, [
       (EN.Certificate.SharedKeys.v20431, maskMove178), (EN.Certificate.SharedKeys.v23975,
       maskMove534)]⟩,
     ⟨(blockIndex 58), (blockIndex 68), mark58, mark68, template167, [
       (EN.Certificate.SharedKeys.v20433, maskMove179), (EN.Certificate.SharedKeys.v23977,
       maskMove535)]⟩,
     ⟨(blockIndex 58), (blockIndex 69), mark58, mark69, template168, [
       (EN.Certificate.SharedKeys.v20556, maskMove182), (EN.Certificate.SharedKeys.v24022,
       maskMove540)]⟩,
     ⟨(blockIndex 58), (blockIndex 70), mark58, mark70, template168, [
       (EN.Certificate.SharedKeys.v20578, maskMove182), (EN.Certificate.SharedKeys.v24035,
       maskMove540)]⟩,
     ⟨(blockIndex 58), (blockIndex 71), mark58, mark71, template168, [
       (EN.Certificate.SharedKeys.v20579, maskMove183), (EN.Certificate.SharedKeys.v24036,
       maskMove541)]⟩,
     ⟨(blockIndex 58), (blockIndex 72), mark58, mark72, template168, [
       (EN.Certificate.SharedKeys.v20564, maskMove182), (EN.Certificate.SharedKeys.v24022,
       maskMove542)]⟩,
     ⟨(blockIndex 58), (blockIndex 73), mark58, mark73, template168, [
       (EN.Certificate.SharedKeys.v20584, maskMove182), (EN.Certificate.SharedKeys.v24041,
       maskMove540)]⟩,
     ⟨(blockIndex 58), (blockIndex 74), mark58, mark74, template168, [
       (EN.Certificate.SharedKeys.v20591, maskMove182), (EN.Certificate.SharedKeys.v24045,
       maskMove540)]⟩,
     ⟨(blockIndex 58), (blockIndex 75), mark58, mark75, template168, [
       (EN.Certificate.SharedKeys.v20592, maskMove182), (EN.Certificate.SharedKeys.v24046,
       maskMove540)]⟩,
     ⟨(blockIndex 58), (blockIndex 76), mark58, mark76, template168, [
       (EN.Certificate.SharedKeys.v20588, maskMove182), (EN.Certificate.SharedKeys.v24041,
       maskMove542)]⟩,
     ⟨(blockIndex 58), (blockIndex 77), mark58, mark77, template168, [
       (EN.Certificate.SharedKeys.v20593, maskMove182), (EN.Certificate.SharedKeys.v24047,
       maskMove540)]⟩,
     ⟨(blockIndex 58), (blockIndex 95), mark58, mark95, template169, [
       (EN.Certificate.SharedKeys.v25009, maskMove209), (EN.Certificate.SharedKeys.v29846,
       maskMove569)]⟩,
     ⟨(blockIndex 58), (blockIndex 97), mark58, mark97, template169, [
       (EN.Certificate.SharedKeys.v25010, maskMove210), (EN.Certificate.SharedKeys.v29847,
       maskMove569)]⟩,
     ⟨(blockIndex 58), (blockIndex 98), mark58, mark98, template169, [
       (EN.Certificate.SharedKeys.v25011, maskMove210), (EN.Certificate.SharedKeys.v29850,
       maskMove569)]⟩,
     ⟨(blockIndex 58), (blockIndex 99), mark58, mark99, template170, [
       (EN.Certificate.SharedKeys.v25367, maskMove212), (EN.Certificate.SharedKeys.v30003,
       maskMove571)]⟩,
     ⟨(blockIndex 58), (blockIndex 101), mark58, mark101, template170, [
       (EN.Certificate.SharedKeys.v25369, maskMove213), (EN.Certificate.SharedKeys.v30004,
       maskMove572)]⟩,
     ⟨(blockIndex 58), (blockIndex 106), mark58, mark106, template170, [
       (EN.Certificate.SharedKeys.v25370, maskMove213), (EN.Certificate.SharedKeys.v30007,
       maskMove572)]⟩,
     ⟨(blockIndex 58), (blockIndex 107), mark58, mark107, template171, [
       (EN.Certificate.SharedKeys.v25485, maskMove217), (EN.Certificate.SharedKeys.v30095,
       maskMove575)]⟩,
     ⟨(blockIndex 58), (blockIndex 108), mark58, mark108, template171, [
       (EN.Certificate.SharedKeys.v25494, maskMove217), (EN.Certificate.SharedKeys.v30104,
       maskMove575)]⟩,
     ⟨(blockIndex 58), (blockIndex 109), mark58, mark109, template171, [
       (EN.Certificate.SharedKeys.v25508, maskMove217), (EN.Certificate.SharedKeys.v30112,
       maskMove575)]⟩,
     ⟨(blockIndex 58), (blockIndex 110), mark58, mark110, template171, [
       (EN.Certificate.SharedKeys.v25495, maskMove218), (EN.Certificate.SharedKeys.v30074,
       maskMove575)]⟩,
     ⟨(blockIndex 58), (blockIndex 111), mark58, mark111, template171, [
       (EN.Certificate.SharedKeys.v25513, maskMove217), (EN.Certificate.SharedKeys.v30125,
       maskMove575)]⟩,
     ⟨(blockIndex 58), (blockIndex 112), mark58, mark112, template171, [
       (EN.Certificate.SharedKeys.v25517, maskMove217), (EN.Certificate.SharedKeys.v30130,
       maskMove575)]⟩,
     ⟨(blockIndex 58), (blockIndex 113), mark58, mark113, template171, [
       (EN.Certificate.SharedKeys.v25519, maskMove217), (EN.Certificate.SharedKeys.v30131,
       maskMove575)]⟩,
     ⟨(blockIndex 58), (blockIndex 114), mark58, mark114, template171, [
       (EN.Certificate.SharedKeys.v25518, maskMove217), (EN.Certificate.SharedKeys.v30119,
       maskMove575)]⟩,
     ⟨(blockIndex 58), (blockIndex 115), mark58, mark115, template171, [
       (EN.Certificate.SharedKeys.v25521, maskMove217), (EN.Certificate.SharedKeys.v30133,
       maskMove575)]⟩,
     ⟨(blockIndex 58), (blockIndex 116), mark58, mark116, template172, [
       (EN.Certificate.SharedKeys.v27786, maskMove246), (EN.Certificate.SharedKeys.v33523,
       maskMove606)]⟩,
     ⟨(blockIndex 58), (blockIndex 117), mark58, mark117, template172, [
       (EN.Certificate.SharedKeys.v27794, maskMove246), (EN.Certificate.SharedKeys.v33542,
       maskMove606)]⟩,
     ⟨(blockIndex 58), (blockIndex 118), mark58, mark118, template172, [
       (EN.Certificate.SharedKeys.v27801, maskMove246), (EN.Certificate.SharedKeys.v33550,
       maskMove606)]⟩] (by checked_rfl)

end Representatives2624

namespace Representatives2656


open EN.Certificate.ReplayGluingRows.Block333

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block333.Templates.Part0005

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 58), (blockIndex 119), mark58, mark119, template172, [
      (EN.Certificate.SharedKeys.v27794, maskMove247), (EN.Certificate.SharedKeys.v33557,
      maskMove606)]⟩,
     ⟨(blockIndex 58), (blockIndex 120), mark58, mark120, template172, [
       (EN.Certificate.SharedKeys.v27809, maskMove246), (EN.Certificate.SharedKeys.v33563,
       maskMove606)]⟩,
     ⟨(blockIndex 58), (blockIndex 121), mark58, mark121, template172, [
       (EN.Certificate.SharedKeys.v27810, maskMove246), (EN.Certificate.SharedKeys.v33564,
       maskMove606)]⟩,
     ⟨(blockIndex 58), (blockIndex 122), mark58, mark122, template172, [
       (EN.Certificate.SharedKeys.v27801, maskMove247), (EN.Certificate.SharedKeys.v33565,
       maskMove606)]⟩,
     ⟨(blockIndex 58), (blockIndex 123), mark58, mark123, template172, [
       (EN.Certificate.SharedKeys.v27810, maskMove247), (EN.Certificate.SharedKeys.v33567,
       maskMove606)]⟩,
     ⟨(blockIndex 58), (blockIndex 124), mark58, mark124, template173, [
       (EN.Certificate.SharedKeys.v27973, maskMove249), (EN.Certificate.SharedKeys.v33679,
       maskMove608)]⟩,
     ⟨(blockIndex 58), (blockIndex 125), mark58, mark125, template173, [
       (EN.Certificate.SharedKeys.v27983, maskMove249), (EN.Certificate.SharedKeys.v33698,
       maskMove608)]⟩,
     ⟨(blockIndex 58), (blockIndex 126), mark58, mark126, template173, [
       (EN.Certificate.SharedKeys.v28000, maskMove249), (EN.Certificate.SharedKeys.v33706,
       maskMove608)]⟩,
     ⟨(blockIndex 58), (blockIndex 127), mark58, mark127, template173, [
       (EN.Certificate.SharedKeys.v27992, maskMove249), (EN.Certificate.SharedKeys.v33668,
       maskMove608)]⟩,
     ⟨(blockIndex 58), (blockIndex 128), mark58, mark128, template173, [
       (EN.Certificate.SharedKeys.v28013, maskMove249), (EN.Certificate.SharedKeys.v33713,
       maskMove608)]⟩,
     ⟨(blockIndex 58), (blockIndex 129), mark58, mark129, template173, [
       (EN.Certificate.SharedKeys.v28025, maskMove249), (EN.Certificate.SharedKeys.v33719,
       maskMove608)]⟩,
     ⟨(blockIndex 58), (blockIndex 130), mark58, mark130, template173, [
       (EN.Certificate.SharedKeys.v28026, maskMove249), (EN.Certificate.SharedKeys.v33720,
       maskMove608)]⟩,
     ⟨(blockIndex 58), (blockIndex 131), mark58, mark131, template173, [
       (EN.Certificate.SharedKeys.v28018, maskMove249), (EN.Certificate.SharedKeys.v33721,
       maskMove608)]⟩,
     ⟨(blockIndex 58), (blockIndex 132), mark58, mark132, template173, [
       (EN.Certificate.SharedKeys.v28027, maskMove249), (EN.Certificate.SharedKeys.v33723,
       maskMove608)]⟩,
     ⟨(blockIndex 58), (blockIndex 133), mark58, mark133, template174, [
       (EN.Certificate.SharedKeys.v29209, maskMove254), (EN.Certificate.SharedKeys.v34032,
       maskMove615)]⟩,
     ⟨(blockIndex 58), (blockIndex 134), mark58, mark134, template174, [
       (EN.Certificate.SharedKeys.v29219, maskMove254), (EN.Certificate.SharedKeys.v34053,
       maskMove615)]⟩,
     ⟨(blockIndex 58), (blockIndex 135), mark58, mark135, template174, [
       (EN.Certificate.SharedKeys.v29236, maskMove254), (EN.Certificate.SharedKeys.v34062,
       maskMove615)]⟩,
     ⟨(blockIndex 58), (blockIndex 136), mark58, mark136, template174, [
       (EN.Certificate.SharedKeys.v29243, maskMove254), (EN.Certificate.SharedKeys.v34077,
       maskMove615)]⟩,
     ⟨(blockIndex 58), (blockIndex 137), mark58, mark137, template174, [
       (EN.Certificate.SharedKeys.v29254, maskMove254), (EN.Certificate.SharedKeys.v34083,
       maskMove615)]⟩,
     ⟨(blockIndex 58), (blockIndex 138), mark58, mark138, template174, [
       (EN.Certificate.SharedKeys.v29255, maskMove254), (EN.Certificate.SharedKeys.v34084,
       maskMove615)]⟩,
     ⟨(blockIndex 58), (blockIndex 139), mark58, mark139, template174, [
       (EN.Certificate.SharedKeys.v29249, maskMove254), (EN.Certificate.SharedKeys.v34070,
       maskMove615)]⟩,
     ⟨(blockIndex 58), (blockIndex 140), mark58, mark140, template174, [
       (EN.Certificate.SharedKeys.v29256, maskMove254), (EN.Certificate.SharedKeys.v34085,
       maskMove615)]⟩,
     ⟨(blockIndex 58), (blockIndex 141), mark58, mark141, template174, [
       (EN.Certificate.SharedKeys.v29258, maskMove254), (EN.Certificate.SharedKeys.v34087,
       maskMove615)]⟩,
     ⟨(blockIndex 58), (blockIndex 142), mark58, mark142, template175, [
       (EN.Certificate.SharedKeys.v29498, maskMove257), (EN.Certificate.SharedKeys.v34214,
       maskMove618)]⟩,
     ⟨(blockIndex 58), (blockIndex 143), mark58, mark143, template175, [
       (EN.Certificate.SharedKeys.v29519, maskMove257), (EN.Certificate.SharedKeys.v34235,
       maskMove618)]⟩,
     ⟨(blockIndex 58), (blockIndex 144), mark58, mark144, template175, [
       (EN.Certificate.SharedKeys.v29536, maskMove257), (EN.Certificate.SharedKeys.v34244,
       maskMove618)]⟩,
     ⟨(blockIndex 58), (blockIndex 145), mark58, mark145, template175, [
       (EN.Certificate.SharedKeys.v29509, maskMove257), (EN.Certificate.SharedKeys.v34202,
       maskMove618)]⟩,
     ⟨(blockIndex 58), (blockIndex 146), mark58, mark146, template175, [
       (EN.Certificate.SharedKeys.v29543, maskMove257), (EN.Certificate.SharedKeys.v34259,
       maskMove618)]⟩,
     ⟨(blockIndex 58), (blockIndex 147), mark58, mark147, template175, [
       (EN.Certificate.SharedKeys.v29554, maskMove257), (EN.Certificate.SharedKeys.v34265,
       maskMove618)]⟩,
     ⟨(blockIndex 58), (blockIndex 148), mark58, mark148, template175, [
       (EN.Certificate.SharedKeys.v29555, maskMove257), (EN.Certificate.SharedKeys.v34266,
       maskMove618)]⟩,
     ⟨(blockIndex 58), (blockIndex 149), mark58, mark149, template175, [
       (EN.Certificate.SharedKeys.v29549, maskMove257), (EN.Certificate.SharedKeys.v34252,
       maskMove618)]⟩,
     ⟨(blockIndex 58), (blockIndex 150), mark58, mark150, template175, [
       (EN.Certificate.SharedKeys.v29556, maskMove257), (EN.Certificate.SharedKeys.v34267,
       maskMove618)]⟩] (by checked_rfl)

end Representatives2656

end EN.Certificate.ReplayFlagActions.Block333
end

section
namespace EN.Certificate.ReplayFlagActions.Block333

namespace Representatives2688


open EN.Certificate.ReplayGluingRows.Block333

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block333.Templates.Part0005

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 58), (blockIndex 151), mark58, mark151, template175, [
      (EN.Certificate.SharedKeys.v29558, maskMove257), (EN.Certificate.SharedKeys.v34269,
      maskMove618)]⟩,
     ⟨(blockIndex 58), (blockIndex 170), mark58, mark170, template184, [
       (EN.Certificate.SharedKeys.v25013, maskMove288), (EN.Certificate.SharedKeys.v29851,
       maskMove649)]⟩,
     ⟨(blockIndex 58), (blockIndex 172), mark58, mark172, template184, [
       (EN.Certificate.SharedKeys.v25014, maskMove289), (EN.Certificate.SharedKeys.v29853,
       maskMove648)]⟩,
     ⟨(blockIndex 58), (blockIndex 174), mark58, mark174, template185, [
       (EN.Certificate.SharedKeys.v25387, maskMove291), (EN.Certificate.SharedKeys.v30016,
       maskMove651)]⟩,
     ⟨(blockIndex 58), (blockIndex 180), mark58, mark180, template185, [
       (EN.Certificate.SharedKeys.v25388, maskMove292), (EN.Certificate.SharedKeys.v30019,
       maskMove652)]⟩,
     ⟨(blockIndex 58), (blockIndex 181), mark58, mark181, template186, [
       (EN.Certificate.SharedKeys.v25486, maskMove297), (EN.Certificate.SharedKeys.v30096,
       maskMove655)]⟩,
     ⟨(blockIndex 58), (blockIndex 182), mark58, mark182, template186, [
       (EN.Certificate.SharedKeys.v25509, maskMove297), (EN.Certificate.SharedKeys.v30113,
       maskMove655)]⟩,
     ⟨(blockIndex 58), (blockIndex 183), mark58, mark183, template186, [
       (EN.Certificate.SharedKeys.v25496, maskMove297), (EN.Certificate.SharedKeys.v30105,
       maskMove655)]⟩,
     ⟨(blockIndex 58), (blockIndex 184), mark58, mark184, template186, [
       (EN.Certificate.SharedKeys.v25496, maskMove298), (EN.Certificate.SharedKeys.v30075,
       maskMove655)]⟩,
     ⟨(blockIndex 58), (blockIndex 185), mark58, mark185, template186, [
       (EN.Certificate.SharedKeys.v25514, maskMove297), (EN.Certificate.SharedKeys.v30126,
       maskMove655)]⟩,
     ⟨(blockIndex 58), (blockIndex 186), mark58, mark186, template186, [
       (EN.Certificate.SharedKeys.v25522, maskMove297), (EN.Certificate.SharedKeys.v30135,
       maskMove655)]⟩,
     ⟨(blockIndex 58), (blockIndex 187), mark58, mark187, template186, [
       (EN.Certificate.SharedKeys.v25519, maskMove297), (EN.Certificate.SharedKeys.v30131,
       maskMove655)]⟩,
     ⟨(blockIndex 58), (blockIndex 188), mark58, mark188, template186, [
       (EN.Certificate.SharedKeys.v25519, maskMove298), (EN.Certificate.SharedKeys.v30120,
       maskMove655)]⟩,
     ⟨(blockIndex 58), (blockIndex 189), mark58, mark189, template186, [
       (EN.Certificate.SharedKeys.v25524, maskMove297), (EN.Certificate.SharedKeys.v30137,
       maskMove655)]⟩,
     ⟨(blockIndex 58), (blockIndex 190), mark58, mark190, template187, [
       (EN.Certificate.SharedKeys.v27787, maskMove304), (EN.Certificate.SharedKeys.v33524,
       maskMove661)]⟩,
     ⟨(blockIndex 58), (blockIndex 191), mark58, mark191, template187, [
       (EN.Certificate.SharedKeys.v27802, maskMove304), (EN.Certificate.SharedKeys.v33551,
       maskMove661)]⟩,
     ⟨(blockIndex 58), (blockIndex 192), mark58, mark192, template187, [
       (EN.Certificate.SharedKeys.v27795, maskMove304), (EN.Certificate.SharedKeys.v33543,
       maskMove661)]⟩,
     ⟨(blockIndex 58), (blockIndex 193), mark58, mark193, template187, [
       (EN.Certificate.SharedKeys.v27796, maskMove305), (EN.Certificate.SharedKeys.v33558,
       maskMove661)]⟩,
     ⟨(blockIndex 58), (blockIndex 194), mark58, mark194, template187, [
       (EN.Certificate.SharedKeys.v27811, maskMove304), (EN.Certificate.SharedKeys.v33569,
       maskMove661)]⟩,
     ⟨(blockIndex 58), (blockIndex 195), mark58, mark195, template187, [
       (EN.Certificate.SharedKeys.v27810, maskMove304), (EN.Certificate.SharedKeys.v33564,
       maskMove661)]⟩,
     ⟨(blockIndex 58), (blockIndex 196), mark58, mark196, template187, [
       (EN.Certificate.SharedKeys.v27803, maskMove305), (EN.Certificate.SharedKeys.v33570,
       maskMove661)]⟩,
     ⟨(blockIndex 58), (blockIndex 197), mark58, mark197, template187, [
       (EN.Certificate.SharedKeys.v27812, maskMove304), (EN.Certificate.SharedKeys.v33572,
       maskMove661)]⟩,
     ⟨(blockIndex 58), (blockIndex 198), mark58, mark198, template188, [
       (EN.Certificate.SharedKeys.v27974, maskMove307), (EN.Certificate.SharedKeys.v33680,
       maskMove663)]⟩,
     ⟨(blockIndex 58), (blockIndex 199), mark58, mark199, template188, [
       (EN.Certificate.SharedKeys.v28001, maskMove307), (EN.Certificate.SharedKeys.v33707,
       maskMove663)]⟩,
     ⟨(blockIndex 58), (blockIndex 200), mark58, mark200, template188, [
       (EN.Certificate.SharedKeys.v27984, maskMove307), (EN.Certificate.SharedKeys.v33699,
       maskMove663)]⟩,
     ⟨(blockIndex 58), (blockIndex 201), mark58, mark201, template188, [
       (EN.Certificate.SharedKeys.v27993, maskMove307), (EN.Certificate.SharedKeys.v33669,
       maskMove663)]⟩,
     ⟨(blockIndex 58), (blockIndex 202), mark58, mark202, template188, [
       (EN.Certificate.SharedKeys.v28014, maskMove307), (EN.Certificate.SharedKeys.v33714,
       maskMove663)]⟩,
     ⟨(blockIndex 58), (blockIndex 203), mark58, mark203, template188, [
       (EN.Certificate.SharedKeys.v28028, maskMove307), (EN.Certificate.SharedKeys.v33725,
       maskMove663)]⟩,
     ⟨(blockIndex 58), (blockIndex 204), mark58, mark204, template188, [
       (EN.Certificate.SharedKeys.v28026, maskMove307), (EN.Certificate.SharedKeys.v33720,
       maskMove663)]⟩,
     ⟨(blockIndex 58), (blockIndex 205), mark58, mark205, template188, [
       (EN.Certificate.SharedKeys.v28019, maskMove307), (EN.Certificate.SharedKeys.v33726,
       maskMove663)]⟩,
     ⟨(blockIndex 58), (blockIndex 206), mark58, mark206, template188, [
       (EN.Certificate.SharedKeys.v28029, maskMove307), (EN.Certificate.SharedKeys.v33728,
       maskMove663)]⟩,
     ⟨(blockIndex 58), (blockIndex 207), mark58, mark207, template189, [
       (EN.Certificate.SharedKeys.v29210, maskMove312), (EN.Certificate.SharedKeys.v34033,
       maskMove668)]⟩] (by checked_rfl)

end Representatives2688

namespace Representatives2720


open EN.Certificate.ReplayGluingRows.Block333

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block333.Templates.Part0005

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 58), (blockIndex 208), mark58, mark208, template189, [
      (EN.Certificate.SharedKeys.v29237, maskMove312), (EN.Certificate.SharedKeys.v34063,
      maskMove668)]⟩,
     ⟨(blockIndex 58), (blockIndex 209), mark58, mark209, template189, [
       (EN.Certificate.SharedKeys.v29220, maskMove312), (EN.Certificate.SharedKeys.v34054,
       maskMove668)]⟩,
     ⟨(blockIndex 58), (blockIndex 210), mark58, mark210, template189, [
       (EN.Certificate.SharedKeys.v29244, maskMove312), (EN.Certificate.SharedKeys.v34078,
       maskMove668)]⟩,
     ⟨(blockIndex 58), (blockIndex 211), mark58, mark211, template189, [
       (EN.Certificate.SharedKeys.v29259, maskMove312), (EN.Certificate.SharedKeys.v34089,
       maskMove668)]⟩,
     ⟨(blockIndex 58), (blockIndex 212), mark58, mark212, template189, [
       (EN.Certificate.SharedKeys.v29255, maskMove312), (EN.Certificate.SharedKeys.v34084,
       maskMove668)]⟩,
     ⟨(blockIndex 58), (blockIndex 213), mark58, mark213, template189, [
       (EN.Certificate.SharedKeys.v29250, maskMove312), (EN.Certificate.SharedKeys.v34071,
       maskMove668)]⟩,
     ⟨(blockIndex 58), (blockIndex 214), mark58, mark214, template189, [
       (EN.Certificate.SharedKeys.v29260, maskMove312), (EN.Certificate.SharedKeys.v34090,
       maskMove668)]⟩,
     ⟨(blockIndex 58), (blockIndex 215), mark58, mark215, template189, [
       (EN.Certificate.SharedKeys.v29262, maskMove312), (EN.Certificate.SharedKeys.v34092,
       maskMove668)]⟩,
     ⟨(blockIndex 58), (blockIndex 216), mark58, mark216, template190, [
       (EN.Certificate.SharedKeys.v29499, maskMove315), (EN.Certificate.SharedKeys.v34215,
       maskMove671)]⟩,
     ⟨(blockIndex 58), (blockIndex 217), mark58, mark217, template190, [
       (EN.Certificate.SharedKeys.v29537, maskMove315), (EN.Certificate.SharedKeys.v34245,
       maskMove671)]⟩,
     ⟨(blockIndex 58), (blockIndex 218), mark58, mark218, template190, [
       (EN.Certificate.SharedKeys.v29520, maskMove315), (EN.Certificate.SharedKeys.v34236,
       maskMove671)]⟩,
     ⟨(blockIndex 58), (blockIndex 219), mark58, mark219, template190, [
       (EN.Certificate.SharedKeys.v29510, maskMove315), (EN.Certificate.SharedKeys.v34203,
       maskMove671)]⟩,
     ⟨(blockIndex 58), (blockIndex 220), mark58, mark220, template190, [
       (EN.Certificate.SharedKeys.v29544, maskMove315), (EN.Certificate.SharedKeys.v34260,
       maskMove671)]⟩,
     ⟨(blockIndex 58), (blockIndex 221), mark58, mark221, template190, [
       (EN.Certificate.SharedKeys.v29559, maskMove315), (EN.Certificate.SharedKeys.v34271,
       maskMove671)]⟩,
     ⟨(blockIndex 58), (blockIndex 222), mark58, mark222, template190, [
       (EN.Certificate.SharedKeys.v29555, maskMove315), (EN.Certificate.SharedKeys.v34266,
       maskMove671)]⟩,
     ⟨(blockIndex 58), (blockIndex 223), mark58, mark223, template190, [
       (EN.Certificate.SharedKeys.v29550, maskMove315), (EN.Certificate.SharedKeys.v34253,
       maskMove671)]⟩,
     ⟨(blockIndex 58), (blockIndex 224), mark58, mark224, template190, [
       (EN.Certificate.SharedKeys.v29560, maskMove315), (EN.Certificate.SharedKeys.v34272,
       maskMove671)]⟩,
     ⟨(blockIndex 58), (blockIndex 225), mark58, mark225, template190, [
       (EN.Certificate.SharedKeys.v29562, maskMove315), (EN.Certificate.SharedKeys.v34274,
       maskMove671)]⟩,
     ⟨(blockIndex 58), (blockIndex 226), mark58, mark226, template176, [
       (EN.Certificate.SharedKeys.v33099, maskMove348), (EN.Certificate.SharedKeys.v36146,
       maskMove710)]⟩,
     ⟨(blockIndex 58), (blockIndex 227), mark58, mark227, template176, [
       (EN.Certificate.SharedKeys.v33086, maskMove348), (EN.Certificate.SharedKeys.v36151,
       maskMove708)]⟩,
     ⟨(blockIndex 58), (blockIndex 228), mark58, mark228, template176, [
       (EN.Certificate.SharedKeys.v33089, maskMove349), (EN.Certificate.SharedKeys.v36152,
       maskMove709)]⟩,
     ⟨(blockIndex 58), (blockIndex 229), mark58, mark229, template176, [
       (EN.Certificate.SharedKeys.v33101, maskMove348), (EN.Certificate.SharedKeys.v36155,
       maskMove708)]⟩,
     ⟨(blockIndex 58), (blockIndex 230), mark58, mark230, template176, [
       (EN.Certificate.SharedKeys.v33095, maskMove348), (EN.Certificate.SharedKeys.v36159,
       maskMove708)]⟩,
     ⟨(blockIndex 58), (blockIndex 231), mark58, mark231, template176, [
       (EN.Certificate.SharedKeys.v33097, maskMove348), (EN.Certificate.SharedKeys.v36160,
       maskMove708)]⟩,
     ⟨(blockIndex 58), (blockIndex 232), mark58, mark232, template176, [
       (EN.Certificate.SharedKeys.v33096, maskMove348), (EN.Certificate.SharedKeys.v36161,
       maskMove708)]⟩,
     ⟨(blockIndex 58), (blockIndex 233), mark58, mark233, template176, [
       (EN.Certificate.SharedKeys.v33098, maskMove348), (EN.Certificate.SharedKeys.v36162,
       maskMove708)]⟩,
     ⟨(blockIndex 58), (blockIndex 234), mark58, mark234, template177, [
       (EN.Certificate.SharedKeys.v35057, maskMove351), (EN.Certificate.SharedKeys.v36180,
       maskMove713)]⟩,
     ⟨(blockIndex 58), (blockIndex 235), mark58, mark235, template177, [
       (EN.Certificate.SharedKeys.v35069, maskMove351), (EN.Certificate.SharedKeys.v36195,
       maskMove713)]⟩,
     ⟨(blockIndex 58), (blockIndex 236), mark58, mark236, template177, [
       (EN.Certificate.SharedKeys.v35070, maskMove352), (EN.Certificate.SharedKeys.v36196,
       maskMove714)]⟩,
     ⟨(blockIndex 58), (blockIndex 237), mark58, mark237, template177, [
       (EN.Certificate.SharedKeys.v35050, maskMove351), (EN.Certificate.SharedKeys.v36172,
       maskMove713)]⟩,
     ⟨(blockIndex 58), (blockIndex 238), mark58, mark238, template177, [
       (EN.Certificate.SharedKeys.v35075, maskMove351), (EN.Certificate.SharedKeys.v36210,
       maskMove713)]⟩,
     ⟨(blockIndex 58), (blockIndex 239), mark58, mark239, template177, [
       (EN.Certificate.SharedKeys.v35078, maskMove351), (EN.Certificate.SharedKeys.v36212,
       maskMove713)]⟩] (by checked_rfl)

end Representatives2720

end EN.Certificate.ReplayFlagActions.Block333
end

section
namespace EN.Certificate.ReplayFlagActions.Block333

namespace Representatives2752


open EN.Certificate.ReplayGluingRows.Block333

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block333.Templates.Part0005

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 58), (blockIndex 240), mark58, mark240, template177, [
      (EN.Certificate.SharedKeys.v35079, maskMove351), (EN.Certificate.SharedKeys.v36213,
      maskMove713)]⟩,
     ⟨(blockIndex 58), (blockIndex 241), mark58, mark241, template177, [
       (EN.Certificate.SharedKeys.v35080, maskMove351), (EN.Certificate.SharedKeys.v36206,
       maskMove713)]⟩,
     ⟨(blockIndex 58), (blockIndex 242), mark58, mark242, template177, [
       (EN.Certificate.SharedKeys.v35081, maskMove351), (EN.Certificate.SharedKeys.v36207,
       maskMove714)]⟩,
     ⟨(blockIndex 58), (blockIndex 243), mark58, mark243, template178, [
       (EN.Certificate.SharedKeys.v35255, maskMove360), (EN.Certificate.SharedKeys.v36258,
       maskMove722)]⟩,
     ⟨(blockIndex 58), (blockIndex 244), mark58, mark244, template178, [
       (EN.Certificate.SharedKeys.v35269, maskMove360), (EN.Certificate.SharedKeys.v36264,
       maskMove720)]⟩,
     ⟨(blockIndex 58), (blockIndex 245), mark58, mark245, template178, [
       (EN.Certificate.SharedKeys.v35270, maskMove361), (EN.Certificate.SharedKeys.v36265,
       maskMove721)]⟩,
     ⟨(blockIndex 58), (blockIndex 246), mark58, mark246, template178, [
       (EN.Certificate.SharedKeys.v35280, maskMove360), (EN.Certificate.SharedKeys.v36272,
       maskMove720)]⟩,
     ⟨(blockIndex 58), (blockIndex 247), mark58, mark247, template178, [
       (EN.Certificate.SharedKeys.v35283, maskMove360), (EN.Certificate.SharedKeys.v36276,
       maskMove720)]⟩,
     ⟨(blockIndex 58), (blockIndex 248), mark58, mark248, template178, [
       (EN.Certificate.SharedKeys.v35284, maskMove360), (EN.Certificate.SharedKeys.v36277,
       maskMove720)]⟩,
     ⟨(blockIndex 58), (blockIndex 249), mark58, mark249, template178, [
       (EN.Certificate.SharedKeys.v35276, maskMove360), (EN.Certificate.SharedKeys.v36269,
       maskMove720)]⟩,
     ⟨(blockIndex 58), (blockIndex 250), mark58, mark250, template178, [
       (EN.Certificate.SharedKeys.v35285, maskMove360), (EN.Certificate.SharedKeys.v36278,
       maskMove720)]⟩,
     ⟨(blockIndex 58), (blockIndex 251), mark58, mark251, template178, [
       (EN.Certificate.SharedKeys.v35286, maskMove360), (EN.Certificate.SharedKeys.v36279,
       maskMove720)]⟩,
     ⟨(blockIndex 58), (blockIndex 252), mark58, mark252, template179, [
       (EN.Certificate.SharedKeys.v35357, maskMove364), (EN.Certificate.SharedKeys.v36299,
       maskMove726)]⟩,
     ⟨(blockIndex 58), (blockIndex 253), mark58, mark253, template179, [
       (EN.Certificate.SharedKeys.v35371, maskMove364), (EN.Certificate.SharedKeys.v36316,
       maskMove726)]⟩,
     ⟨(blockIndex 58), (blockIndex 254), mark58, mark254, template179, [
       (EN.Certificate.SharedKeys.v35372, maskMove365), (EN.Certificate.SharedKeys.v36317,
       maskMove727)]⟩,
     ⟨(blockIndex 58), (blockIndex 255), mark58, mark255, template179, [
       (EN.Certificate.SharedKeys.v35349, maskMove364), (EN.Certificate.SharedKeys.v36290,
       maskMove726)]⟩,
     ⟨(blockIndex 58), (blockIndex 256), mark58, mark256, template179, [
       (EN.Certificate.SharedKeys.v35382, maskMove364), (EN.Certificate.SharedKeys.v36337,
       maskMove726)]⟩,
     ⟨(blockIndex 58), (blockIndex 257), mark58, mark257, template179, [
       (EN.Certificate.SharedKeys.v35385, maskMove364), (EN.Certificate.SharedKeys.v36339,
       maskMove726)]⟩,
     ⟨(blockIndex 58), (blockIndex 258), mark58, mark258, template179, [
       (EN.Certificate.SharedKeys.v35386, maskMove364), (EN.Certificate.SharedKeys.v36340,
       maskMove726)]⟩,
     ⟨(blockIndex 58), (blockIndex 259), mark58, mark259, template179, [
       (EN.Certificate.SharedKeys.v35378, maskMove364), (EN.Certificate.SharedKeys.v36323,
       maskMove726)]⟩,
     ⟨(blockIndex 58), (blockIndex 260), mark58, mark260, template179, [
       (EN.Certificate.SharedKeys.v35387, maskMove364), (EN.Certificate.SharedKeys.v36333,
       maskMove726)]⟩,
     ⟨(blockIndex 58), (blockIndex 261), mark58, mark261, template179, [
       (EN.Certificate.SharedKeys.v35388, maskMove364), (EN.Certificate.SharedKeys.v36334,
       maskMove727)]⟩,
     ⟨(blockIndex 58), (blockIndex 262), mark58, mark262, template180, [
       (EN.Certificate.SharedKeys.v35760, maskMove397), (EN.Certificate.SharedKeys.v36392,
       maskMove769)]⟩,
     ⟨(blockIndex 58), (blockIndex 263), mark58, mark263, template180, [
       (EN.Certificate.SharedKeys.v35769, maskMove394), (EN.Certificate.SharedKeys.v36406,
       maskMove769)]⟩,
     ⟨(blockIndex 58), (blockIndex 264), mark58, mark264, template180, [
       (EN.Certificate.SharedKeys.v35770, maskMove395), (EN.Certificate.SharedKeys.v36407,
       maskMove770)]⟩,
     ⟨(blockIndex 58), (blockIndex 265), mark58, mark265, template180, [
       (EN.Certificate.SharedKeys.v35769, maskMove397), (EN.Certificate.SharedKeys.v36410,
       maskMove769)]⟩,
     ⟨(blockIndex 58), (blockIndex 266), mark58, mark266, template180, [
       (EN.Certificate.SharedKeys.v35771, maskMove397), (EN.Certificate.SharedKeys.v36412,
       maskMove769)]⟩,
     ⟨(blockIndex 58), (blockIndex 267), mark58, mark267, template180, [
       (EN.Certificate.SharedKeys.v35772, maskMove394), (EN.Certificate.SharedKeys.v36413,
       maskMove769)]⟩,
     ⟨(blockIndex 58), (blockIndex 268), mark58, mark268, template180, [
       (EN.Certificate.SharedKeys.v35770, maskMove398), (EN.Certificate.SharedKeys.v36392,
       maskMove771)]⟩,
     ⟨(blockIndex 58), (blockIndex 269), mark58, mark269, template180, [
       (EN.Certificate.SharedKeys.v35772, maskMove397), (EN.Certificate.SharedKeys.v36406,
       maskMove771)]⟩,
     ⟨(blockIndex 58), (blockIndex 270), mark58, mark270, template180, [
       (EN.Certificate.SharedKeys.v35773, maskMove397), (EN.Certificate.SharedKeys.v36407,
       maskMove772)]⟩,
     ⟨(blockIndex 58), (blockIndex 271), mark58, mark271, template181, [
       (EN.Certificate.SharedKeys.v35789, maskMove401), (EN.Certificate.SharedKeys.v36430,
       maskMove775)]⟩] (by checked_rfl)

end Representatives2752

namespace Representatives2784


open EN.Certificate.ReplayGluingRows.Block333

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block333.Templates.Part0005

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 58), (blockIndex 272), mark58, mark272, template181, [
      (EN.Certificate.SharedKeys.v35804, maskMove401), (EN.Certificate.SharedKeys.v36444,
      maskMove775)]⟩,
     ⟨(blockIndex 58), (blockIndex 273), mark58, mark273, template181, [
       (EN.Certificate.SharedKeys.v35805, maskMove402), (EN.Certificate.SharedKeys.v36445,
       maskMove776)]⟩,
     ⟨(blockIndex 58), (blockIndex 274), mark58, mark274, template181, [
       (EN.Certificate.SharedKeys.v35781, maskMove401), (EN.Certificate.SharedKeys.v36421,
       maskMove775)]⟩,
     ⟨(blockIndex 58), (blockIndex 275), mark58, mark275, template181, [
       (EN.Certificate.SharedKeys.v35819, maskMove401), (EN.Certificate.SharedKeys.v36448,
       maskMove775)]⟩,
     ⟨(blockIndex 58), (blockIndex 276), mark58, mark276, template181, [
       (EN.Certificate.SharedKeys.v35821, maskMove401), (EN.Certificate.SharedKeys.v36450,
       maskMove775)]⟩,
     ⟨(blockIndex 58), (blockIndex 277), mark58, mark277, template181, [
       (EN.Certificate.SharedKeys.v35822, maskMove401), (EN.Certificate.SharedKeys.v36451,
       maskMove775)]⟩,
     ⟨(blockIndex 58), (blockIndex 278), mark58, mark278, template181, [
       (EN.Certificate.SharedKeys.v35810, maskMove401), (EN.Certificate.SharedKeys.v36430,
       maskMove777)]⟩,
     ⟨(blockIndex 58), (blockIndex 279), mark58, mark279, template181, [
       (EN.Certificate.SharedKeys.v35815, maskMove401), (EN.Certificate.SharedKeys.v36444,
       maskMove777)]⟩,
     ⟨(blockIndex 58), (blockIndex 280), mark58, mark280, template181, [
       (EN.Certificate.SharedKeys.v35816, maskMove402), (EN.Certificate.SharedKeys.v36445,
       maskMove778)]⟩,
     ⟨(blockIndex 58), (blockIndex 281), mark58, mark281, template182, [
       (EN.Certificate.SharedKeys.v36003, maskMove410), (EN.Certificate.SharedKeys.v36495,
       maskMove790)]⟩,
     ⟨(blockIndex 58), (blockIndex 282), mark58, mark282, template182, [
       (EN.Certificate.SharedKeys.v36015, maskMove410), (EN.Certificate.SharedKeys.v36505,
       maskMove790)]⟩,
     ⟨(blockIndex 58), (blockIndex 283), mark58, mark283, template182, [
       (EN.Certificate.SharedKeys.v36016, maskMove411), (EN.Certificate.SharedKeys.v36506,
       maskMove791)]⟩,
     ⟨(blockIndex 58), (blockIndex 284), mark58, mark284, template182, [
       (EN.Certificate.SharedKeys.v36023, maskMove410), (EN.Certificate.SharedKeys.v36509,
       maskMove790)]⟩,
     ⟨(blockIndex 58), (blockIndex 285), mark58, mark285, template182, [
       (EN.Certificate.SharedKeys.v36027, maskMove410), (EN.Certificate.SharedKeys.v36511,
       maskMove790)]⟩,
     ⟨(blockIndex 58), (blockIndex 286), mark58, mark286, template182, [
       (EN.Certificate.SharedKeys.v36028, maskMove410), (EN.Certificate.SharedKeys.v36512,
       maskMove790)]⟩,
     ⟨(blockIndex 58), (blockIndex 287), mark58, mark287, template182, [
       (EN.Certificate.SharedKeys.v36020, maskMove410), (EN.Certificate.SharedKeys.v36462,
       maskMove790)]⟩,
     ⟨(blockIndex 58), (blockIndex 288), mark58, mark288, template182, [
       (EN.Certificate.SharedKeys.v36025, maskMove412), (EN.Certificate.SharedKeys.v36471,
       maskMove790)]⟩,
     ⟨(blockIndex 58), (blockIndex 289), mark58, mark289, template182, [
       (EN.Certificate.SharedKeys.v36029, maskMove410), (EN.Certificate.SharedKeys.v36488,
       maskMove790)]⟩,
     ⟨(blockIndex 58), (blockIndex 290), mark58, mark290, template182, [
       (EN.Certificate.SharedKeys.v36030, maskMove410), (EN.Certificate.SharedKeys.v36489,
       maskMove791)]⟩,
     ⟨(blockIndex 58), (blockIndex 291), mark58, mark291, template183, [
       (EN.Certificate.SharedKeys.v36050, maskMove416), (EN.Certificate.SharedKeys.v36567,
       maskMove795)]⟩,
     ⟨(blockIndex 58), (blockIndex 292), mark58, mark292, template183, [
       (EN.Certificate.SharedKeys.v36067, maskMove416), (EN.Certificate.SharedKeys.v36577,
       maskMove795)]⟩,
     ⟨(blockIndex 58), (blockIndex 293), mark58, mark293, template183, [
       (EN.Certificate.SharedKeys.v36068, maskMove417), (EN.Certificate.SharedKeys.v36578,
       maskMove796)]⟩,
     ⟨(blockIndex 58), (blockIndex 294), mark58, mark294, template183, [
       (EN.Certificate.SharedKeys.v36041, maskMove416), (EN.Certificate.SharedKeys.v36524,
       maskMove795)]⟩,
     ⟨(blockIndex 58), (blockIndex 295), mark58, mark295, template183, [
       (EN.Certificate.SharedKeys.v36088, maskMove416), (EN.Certificate.SharedKeys.v36581,
       maskMove795)]⟩,
     ⟨(blockIndex 58), (blockIndex 296), mark58, mark296, template183, [
       (EN.Certificate.SharedKeys.v36090, maskMove416), (EN.Certificate.SharedKeys.v36583,
       maskMove795)]⟩,
     ⟨(blockIndex 58), (blockIndex 297), mark58, mark297, template183, [
       (EN.Certificate.SharedKeys.v36091, maskMove416), (EN.Certificate.SharedKeys.v36584,
       maskMove795)]⟩,
     ⟨(blockIndex 58), (blockIndex 298), mark58, mark298, template183, [
       (EN.Certificate.SharedKeys.v36074, maskMove416), (EN.Certificate.SharedKeys.v36534,
       maskMove795)]⟩,
     ⟨(blockIndex 58), (blockIndex 299), mark58, mark299, template183, [
       (EN.Certificate.SharedKeys.v36079, maskMove416), (EN.Certificate.SharedKeys.v36543,
       maskMove795)]⟩,
     ⟨(blockIndex 58), (blockIndex 300), mark58, mark300, template183, [
       (EN.Certificate.SharedKeys.v36084, maskMove416), (EN.Certificate.SharedKeys.v36560,
       maskMove795)]⟩,
     ⟨(blockIndex 58), (blockIndex 301), mark58, mark301, template183, [
       (EN.Certificate.SharedKeys.v36085, maskMove417), (EN.Certificate.SharedKeys.v36561,
       maskMove796)]⟩,
     ⟨(blockIndex 60), (blockIndex 60), mark60, mark60, template166, [
       (EN.Certificate.SharedKeys.v19975, maskMove173), (EN.Certificate.SharedKeys.v23868,
       maskMove529)]⟩,
     ⟨(blockIndex 60), (blockIndex 68), mark60, mark68, template167, [
       (EN.Certificate.SharedKeys.v20435, maskMove177), (EN.Certificate.SharedKeys.v23980,
       maskMove533)]⟩] (by checked_rfl)

end Representatives2784

end EN.Certificate.ReplayFlagActions.Block333
end

section
namespace EN.Certificate.ReplayFlagActions.Block333

namespace Representatives2816


open EN.Certificate.ReplayGluingRows.Block333

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block333.Templates.Part0005

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 60), (blockIndex 69), mark60, mark69, template168, [
      (EN.Certificate.SharedKeys.v20558, maskMove182), (EN.Certificate.SharedKeys.v24024,
      maskMove540)]⟩,
     ⟨(blockIndex 60), (blockIndex 70), mark60, mark70, template168, [
       (EN.Certificate.SharedKeys.v20581, maskMove182), (EN.Certificate.SharedKeys.v24038,
       maskMove540)]⟩,
     ⟨(blockIndex 60), (blockIndex 72), mark60, mark72, template168, [
       (EN.Certificate.SharedKeys.v20566, maskMove182), (EN.Certificate.SharedKeys.v24025,
       maskMove542)]⟩,
     ⟨(blockIndex 60), (blockIndex 73), mark60, mark73, template168, [
       (EN.Certificate.SharedKeys.v20586, maskMove182), (EN.Certificate.SharedKeys.v24043,
       maskMove540)]⟩,
     ⟨(blockIndex 60), (blockIndex 74), mark60, mark74, template168, [
       (EN.Certificate.SharedKeys.v20594, maskMove182), (EN.Certificate.SharedKeys.v24048,
       maskMove540)]⟩,
     ⟨(blockIndex 60), (blockIndex 76), mark60, mark76, template168, [
       (EN.Certificate.SharedKeys.v20590, maskMove182), (EN.Certificate.SharedKeys.v24044,
       maskMove542)]⟩,
     ⟨(blockIndex 60), (blockIndex 77), mark60, mark77, template168, [
       (EN.Certificate.SharedKeys.v20596, maskMove182), (EN.Certificate.SharedKeys.v24050,
       maskMove540)]⟩,
     ⟨(blockIndex 60), (blockIndex 98), mark60, mark98, template169, [
       (EN.Certificate.SharedKeys.v25016, maskMove209), (EN.Certificate.SharedKeys.v29857,
       maskMove569)]⟩,
     ⟨(blockIndex 60), (blockIndex 106), mark60, mark106, template170, [
       (EN.Certificate.SharedKeys.v25391, maskMove212), (EN.Certificate.SharedKeys.v30023,
       maskMove571)]⟩,
     ⟨(blockIndex 60), (blockIndex 107), mark60, mark107, template171, [
       (EN.Certificate.SharedKeys.v25487, maskMove217), (EN.Certificate.SharedKeys.v30099,
       maskMove575)]⟩,
     ⟨(blockIndex 60), (blockIndex 108), mark60, mark108, template171, [
       (EN.Certificate.SharedKeys.v25497, maskMove217), (EN.Certificate.SharedKeys.v30108,
       maskMove575)]⟩,
     ⟨(blockIndex 60), (blockIndex 109), mark60, mark109, template171, [
       (EN.Certificate.SharedKeys.v25510, maskMove217), (EN.Certificate.SharedKeys.v30116,
       maskMove575)]⟩,
     ⟨(blockIndex 60), (blockIndex 110), mark60, mark110, template171, [
       (EN.Certificate.SharedKeys.v25497, maskMove218), (EN.Certificate.SharedKeys.v30078,
       maskMove575)]⟩,
     ⟨(blockIndex 60), (blockIndex 111), mark60, mark111, template171, [
       (EN.Certificate.SharedKeys.v25515, maskMove217), (EN.Certificate.SharedKeys.v30129,
       maskMove575)]⟩,
     ⟨(blockIndex 60), (blockIndex 112), mark60, mark112, template171, [
       (EN.Certificate.SharedKeys.v25520, maskMove217), (EN.Certificate.SharedKeys.v30134,
       maskMove575)]⟩,
     ⟨(blockIndex 60), (blockIndex 113), mark60, mark113, template171, [
       (EN.Certificate.SharedKeys.v25523, maskMove217), (EN.Certificate.SharedKeys.v30138,
       maskMove575)]⟩,
     ⟨(blockIndex 60), (blockIndex 114), mark60, mark114, template171, [
       (EN.Certificate.SharedKeys.v25520, maskMove218), (EN.Certificate.SharedKeys.v30123,
       maskMove575)]⟩,
     ⟨(blockIndex 60), (blockIndex 115), mark60, mark115, template171, [
       (EN.Certificate.SharedKeys.v25526, maskMove217), (EN.Certificate.SharedKeys.v30143,
       maskMove575)]⟩,
     ⟨(blockIndex 60), (blockIndex 116), mark60, mark116, template172, [
       (EN.Certificate.SharedKeys.v27785, maskMove247), (EN.Certificate.SharedKeys.v33528,
       maskMove606)]⟩,
     ⟨(blockIndex 60), (blockIndex 117), mark60, mark117, template172, [
       (EN.Certificate.SharedKeys.v27793, maskMove246), (EN.Certificate.SharedKeys.v33547,
       maskMove606)]⟩,
     ⟨(blockIndex 60), (blockIndex 118), mark60, mark118, template172, [
       (EN.Certificate.SharedKeys.v27800, maskMove246), (EN.Certificate.SharedKeys.v33555,
       maskMove606)]⟩,
     ⟨(blockIndex 60), (blockIndex 119), mark60, mark119, template172, [
       (EN.Certificate.SharedKeys.v27790, maskMove247), (EN.Certificate.SharedKeys.v33562,
       maskMove606)]⟩,
     ⟨(blockIndex 60), (blockIndex 120), mark60, mark120, template172, [
       (EN.Certificate.SharedKeys.v27806, maskMove247), (EN.Certificate.SharedKeys.v33568,
       maskMove606)]⟩,
     ⟨(blockIndex 60), (blockIndex 121), mark60, mark121, template172, [
       (EN.Certificate.SharedKeys.v27808, maskMove247), (EN.Certificate.SharedKeys.v33573,
       maskMove606)]⟩,
     ⟨(blockIndex 60), (blockIndex 122), mark60, mark122, template172, [
       (EN.Certificate.SharedKeys.v27798, maskMove247), (EN.Certificate.SharedKeys.v33577,
       maskMove606)]⟩,
     ⟨(blockIndex 60), (blockIndex 123), mark60, mark123, template172, [
       (EN.Certificate.SharedKeys.v27807, maskMove247), (EN.Certificate.SharedKeys.v33582,
       maskMove606)]⟩,
     ⟨(blockIndex 60), (blockIndex 124), mark60, mark124, template173, [
       (EN.Certificate.SharedKeys.v27972, maskMove249), (EN.Certificate.SharedKeys.v33684,
       maskMove608)]⟩,
     ⟨(blockIndex 60), (blockIndex 125), mark60, mark125, template173, [
       (EN.Certificate.SharedKeys.v27982, maskMove249), (EN.Certificate.SharedKeys.v33703,
       maskMove608)]⟩,
     ⟨(blockIndex 60), (blockIndex 126), mark60, mark126, template173, [
       (EN.Certificate.SharedKeys.v27999, maskMove249), (EN.Certificate.SharedKeys.v33711,
       maskMove608)]⟩,
     ⟨(blockIndex 60), (blockIndex 127), mark60, mark127, template173, [
       (EN.Certificate.SharedKeys.v27991, maskMove249), (EN.Certificate.SharedKeys.v33673,
       maskMove608)]⟩,
     ⟨(blockIndex 60), (blockIndex 128), mark60, mark128, template173, [
       (EN.Certificate.SharedKeys.v28012, maskMove249), (EN.Certificate.SharedKeys.v33718,
       maskMove608)]⟩,
     ⟨(blockIndex 60), (blockIndex 129), mark60, mark129, template173, [
       (EN.Certificate.SharedKeys.v28022, maskMove249), (EN.Certificate.SharedKeys.v33724,
       maskMove608)]⟩] (by checked_rfl)

end Representatives2816

namespace Representatives2848


open EN.Certificate.ReplayGluingRows.Block333

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block333.Templates.Part0005

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 60), (blockIndex 130), mark60, mark130, template173, [
      (EN.Certificate.SharedKeys.v28023, maskMove249), (EN.Certificate.SharedKeys.v33729,
      maskMove608)]⟩,
     ⟨(blockIndex 60), (blockIndex 131), mark60, mark131, template173, [
       (EN.Certificate.SharedKeys.v28017, maskMove249), (EN.Certificate.SharedKeys.v33733,
       maskMove608)]⟩,
     ⟨(blockIndex 60), (blockIndex 132), mark60, mark132, template173, [
       (EN.Certificate.SharedKeys.v28024, maskMove249), (EN.Certificate.SharedKeys.v33738,
       maskMove608)]⟩,
     ⟨(blockIndex 60), (blockIndex 133), mark60, mark133, template174, [
       (EN.Certificate.SharedKeys.v29212, maskMove254), (EN.Certificate.SharedKeys.v34037,
       maskMove615)]⟩,
     ⟨(blockIndex 60), (blockIndex 134), mark60, mark134, template174, [
       (EN.Certificate.SharedKeys.v29222, maskMove254), (EN.Certificate.SharedKeys.v34058,
       maskMove615)]⟩,
     ⟨(blockIndex 60), (blockIndex 135), mark60, mark135, template174, [
       (EN.Certificate.SharedKeys.v29239, maskMove254), (EN.Certificate.SharedKeys.v34067,
       maskMove615)]⟩,
     ⟨(blockIndex 60), (blockIndex 136), mark60, mark136, template174, [
       (EN.Certificate.SharedKeys.v29246, maskMove254), (EN.Certificate.SharedKeys.v34082,
       maskMove615)]⟩,
     ⟨(blockIndex 60), (blockIndex 137), mark60, mark137, template174, [
       (EN.Certificate.SharedKeys.v29257, maskMove254), (EN.Certificate.SharedKeys.v34088,
       maskMove615)]⟩,
     ⟨(blockIndex 60), (blockIndex 138), mark60, mark138, template174, [
       (EN.Certificate.SharedKeys.v29261, maskMove254), (EN.Certificate.SharedKeys.v34093,
       maskMove615)]⟩,
     ⟨(blockIndex 60), (blockIndex 139), mark60, mark139, template174, [
       (EN.Certificate.SharedKeys.v29252, maskMove254), (EN.Certificate.SharedKeys.v34075,
       maskMove615)]⟩,
     ⟨(blockIndex 60), (blockIndex 140), mark60, mark140, template174, [
       (EN.Certificate.SharedKeys.v29264, maskMove254), (EN.Certificate.SharedKeys.v34097,
       maskMove615)]⟩,
     ⟨(blockIndex 60), (blockIndex 141), mark60, mark141, template174, [
       (EN.Certificate.SharedKeys.v29267, maskMove254), (EN.Certificate.SharedKeys.v34102,
       maskMove615)]⟩,
     ⟨(blockIndex 60), (blockIndex 142), mark60, mark142, template175, [
       (EN.Certificate.SharedKeys.v29501, maskMove257), (EN.Certificate.SharedKeys.v34219,
       maskMove618)]⟩,
     ⟨(blockIndex 60), (blockIndex 143), mark60, mark143, template175, [
       (EN.Certificate.SharedKeys.v29522, maskMove257), (EN.Certificate.SharedKeys.v34240,
       maskMove618)]⟩,
     ⟨(blockIndex 60), (blockIndex 144), mark60, mark144, template175, [
       (EN.Certificate.SharedKeys.v29539, maskMove257), (EN.Certificate.SharedKeys.v34249,
       maskMove618)]⟩,
     ⟨(blockIndex 60), (blockIndex 145), mark60, mark145, template175, [
       (EN.Certificate.SharedKeys.v29512, maskMove257), (EN.Certificate.SharedKeys.v34207,
       maskMove618)]⟩,
     ⟨(blockIndex 60), (blockIndex 146), mark60, mark146, template175, [
       (EN.Certificate.SharedKeys.v29546, maskMove257), (EN.Certificate.SharedKeys.v34264,
       maskMove618)]⟩,
     ⟨(blockIndex 60), (blockIndex 147), mark60, mark147, template175, [
       (EN.Certificate.SharedKeys.v29557, maskMove257), (EN.Certificate.SharedKeys.v34270,
       maskMove618)]⟩,
     ⟨(blockIndex 60), (blockIndex 148), mark60, mark148, template175, [
       (EN.Certificate.SharedKeys.v29561, maskMove257), (EN.Certificate.SharedKeys.v34275,
       maskMove618)]⟩,
     ⟨(blockIndex 60), (blockIndex 149), mark60, mark149, template175, [
       (EN.Certificate.SharedKeys.v29552, maskMove257), (EN.Certificate.SharedKeys.v34257,
       maskMove618)]⟩,
     ⟨(blockIndex 60), (blockIndex 150), mark60, mark150, template175, [
       (EN.Certificate.SharedKeys.v29564, maskMove257), (EN.Certificate.SharedKeys.v34279,
       maskMove618)]⟩,
     ⟨(blockIndex 60), (blockIndex 151), mark60, mark151, template175, [
       (EN.Certificate.SharedKeys.v29567, maskMove257), (EN.Certificate.SharedKeys.v34284,
       maskMove618)]⟩,
     ⟨(blockIndex 60), (blockIndex 226), mark60, mark226, template176, [
       (EN.Certificate.SharedKeys.v33110, maskMove348), (EN.Certificate.SharedKeys.v36147,
       maskMove710)]⟩,
     ⟨(blockIndex 60), (blockIndex 227), mark60, mark227, template176, [
       (EN.Certificate.SharedKeys.v33092, maskMove348), (EN.Certificate.SharedKeys.v36153,
       maskMove708)]⟩,
     ⟨(blockIndex 60), (blockIndex 229), mark60, mark229, template176, [
       (EN.Certificate.SharedKeys.v33114, maskMove348), (EN.Certificate.SharedKeys.v36158,
       maskMove708)]⟩,
     ⟨(blockIndex 60), (blockIndex 230), mark60, mark230, template176, [
       (EN.Certificate.SharedKeys.v33100, maskMove348), (EN.Certificate.SharedKeys.v36163,
       maskMove708)]⟩,
     ⟨(blockIndex 60), (blockIndex 232), mark60, mark232, template176, [
       (EN.Certificate.SharedKeys.v33106, maskMove348), (EN.Certificate.SharedKeys.v36163,
       maskMove710)]⟩,
     ⟨(blockIndex 60), (blockIndex 234), mark60, mark234, template177, [
       (EN.Certificate.SharedKeys.v35059, maskMove351), (EN.Certificate.SharedKeys.v36181,
       maskMove713)]⟩,
     ⟨(blockIndex 60), (blockIndex 235), mark60, mark235, template177, [
       (EN.Certificate.SharedKeys.v35073, maskMove351), (EN.Certificate.SharedKeys.v36197,
       maskMove713)]⟩,
     ⟨(blockIndex 60), (blockIndex 237), mark60, mark237, template177, [
       (EN.Certificate.SharedKeys.v35052, maskMove351), (EN.Certificate.SharedKeys.v36173,
       maskMove713)]⟩,
     ⟨(blockIndex 60), (blockIndex 238), mark60, mark238, template177, [
       (EN.Certificate.SharedKeys.v35077, maskMove351), (EN.Certificate.SharedKeys.v36211,
       maskMove713)]⟩,
     ⟨(blockIndex 60), (blockIndex 239), mark60, mark239, template177, [
       (EN.Certificate.SharedKeys.v35082, maskMove351), (EN.Certificate.SharedKeys.v36214,
       maskMove713)]⟩] (by checked_rfl)

end Representatives2848

end EN.Certificate.ReplayFlagActions.Block333
end

section
namespace EN.Certificate.ReplayFlagActions.Block333

namespace Representatives2880


open EN.Certificate.ReplayGluingRows.Block333

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block333.Templates.Part0005

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 60), (blockIndex 241), mark60, mark241, template177, [
      (EN.Certificate.SharedKeys.v35085, maskMove351), (EN.Certificate.SharedKeys.v36208,
      maskMove713)]⟩,
     ⟨(blockIndex 60), (blockIndex 243), mark60, mark243, template178, [
       (EN.Certificate.SharedKeys.v35257, maskMove360), (EN.Certificate.SharedKeys.v36259,
       maskMove722)]⟩,
     ⟨(blockIndex 60), (blockIndex 244), mark60, mark244, template178, [
       (EN.Certificate.SharedKeys.v35273, maskMove360), (EN.Certificate.SharedKeys.v36266,
       maskMove720)]⟩,
     ⟨(blockIndex 60), (blockIndex 246), mark60, mark246, template178, [
       (EN.Certificate.SharedKeys.v35282, maskMove360), (EN.Certificate.SharedKeys.v36275,
       maskMove720)]⟩,
     ⟨(blockIndex 60), (blockIndex 247), mark60, mark247, template178, [
       (EN.Certificate.SharedKeys.v35287, maskMove360), (EN.Certificate.SharedKeys.v36280,
       maskMove720)]⟩,
     ⟨(blockIndex 60), (blockIndex 249), mark60, mark249, template178, [
       (EN.Certificate.SharedKeys.v35278, maskMove360), (EN.Certificate.SharedKeys.v36270,
       maskMove720)]⟩,
     ⟨(blockIndex 60), (blockIndex 250), mark60, mark250, template178, [
       (EN.Certificate.SharedKeys.v35290, maskMove360), (EN.Certificate.SharedKeys.v36280,
       maskMove722)]⟩,
     ⟨(blockIndex 60), (blockIndex 252), mark60, mark252, template179, [
       (EN.Certificate.SharedKeys.v35359, maskMove364), (EN.Certificate.SharedKeys.v36300,
       maskMove726)]⟩,
     ⟨(blockIndex 60), (blockIndex 253), mark60, mark253, template179, [
       (EN.Certificate.SharedKeys.v35375, maskMove364), (EN.Certificate.SharedKeys.v36318,
       maskMove726)]⟩,
     ⟨(blockIndex 60), (blockIndex 255), mark60, mark255, template179, [
       (EN.Certificate.SharedKeys.v35351, maskMove364), (EN.Certificate.SharedKeys.v36291,
       maskMove726)]⟩,
     ⟨(blockIndex 60), (blockIndex 256), mark60, mark256, template179, [
       (EN.Certificate.SharedKeys.v35384, maskMove364), (EN.Certificate.SharedKeys.v36338,
       maskMove726)]⟩,
     ⟨(blockIndex 60), (blockIndex 257), mark60, mark257, template179, [
       (EN.Certificate.SharedKeys.v35389, maskMove364), (EN.Certificate.SharedKeys.v36341,
       maskMove726)]⟩,
     ⟨(blockIndex 60), (blockIndex 259), mark60, mark259, template179, [
       (EN.Certificate.SharedKeys.v35380, maskMove364), (EN.Certificate.SharedKeys.v36324,
       maskMove726)]⟩,
     ⟨(blockIndex 60), (blockIndex 260), mark60, mark260, template179, [
       (EN.Certificate.SharedKeys.v35392, maskMove364), (EN.Certificate.SharedKeys.v36335,
       maskMove726)]⟩,
     ⟨(blockIndex 60), (blockIndex 262), mark60, mark262, template180, [
       (EN.Certificate.SharedKeys.v35758, maskMove397), (EN.Certificate.SharedKeys.v36393,
       maskMove769)]⟩,
     ⟨(blockIndex 60), (blockIndex 263), mark60, mark263, template180, [
       (EN.Certificate.SharedKeys.v35763, maskMove397), (EN.Certificate.SharedKeys.v36408,
       maskMove769)]⟩,
     ⟨(blockIndex 60), (blockIndex 265), mark60, mark265, template180, [
       (EN.Certificate.SharedKeys.v35762, maskMove397), (EN.Certificate.SharedKeys.v36411,
       maskMove769)]⟩,
     ⟨(blockIndex 60), (blockIndex 266), mark60, mark266, template180, [
       (EN.Certificate.SharedKeys.v35764, maskMove397), (EN.Certificate.SharedKeys.v36414,
       maskMove769)]⟩,
     ⟨(blockIndex 60), (blockIndex 268), mark60, mark268, template180, [
       (EN.Certificate.SharedKeys.v35762, maskMove398), (EN.Certificate.SharedKeys.v36393,
       maskMove771)]⟩,
     ⟨(blockIndex 60), (blockIndex 269), mark60, mark269, template180, [
       (EN.Certificate.SharedKeys.v35764, maskMove398), (EN.Certificate.SharedKeys.v36408,
       maskMove771)]⟩,
     ⟨(blockIndex 60), (blockIndex 271), mark60, mark271, template181, [
       (EN.Certificate.SharedKeys.v35790, maskMove401), (EN.Certificate.SharedKeys.v36431,
       maskMove775)]⟩,
     ⟨(blockIndex 60), (blockIndex 272), mark60, mark272, template181, [
       (EN.Certificate.SharedKeys.v35806, maskMove401), (EN.Certificate.SharedKeys.v36446,
       maskMove775)]⟩,
     ⟨(blockIndex 60), (blockIndex 274), mark60, mark274, template181, [
       (EN.Certificate.SharedKeys.v35782, maskMove401), (EN.Certificate.SharedKeys.v36422,
       maskMove775)]⟩,
     ⟨(blockIndex 60), (blockIndex 275), mark60, mark275, template181, [
       (EN.Certificate.SharedKeys.v35820, maskMove401), (EN.Certificate.SharedKeys.v36449,
       maskMove775)]⟩,
     ⟨(blockIndex 60), (blockIndex 276), mark60, mark276, template181, [
       (EN.Certificate.SharedKeys.v35823, maskMove401), (EN.Certificate.SharedKeys.v36452,
       maskMove775)]⟩,
     ⟨(blockIndex 60), (blockIndex 278), mark60, mark278, template181, [
       (EN.Certificate.SharedKeys.v35811, maskMove401), (EN.Certificate.SharedKeys.v36431,
       maskMove777)]⟩,
     ⟨(blockIndex 60), (blockIndex 279), mark60, mark279, template181, [
       (EN.Certificate.SharedKeys.v35817, maskMove401), (EN.Certificate.SharedKeys.v36446,
       maskMove777)]⟩,
     ⟨(blockIndex 60), (blockIndex 281), mark60, mark281, template182, [
       (EN.Certificate.SharedKeys.v36004, maskMove410), (EN.Certificate.SharedKeys.v36496,
       maskMove790)]⟩,
     ⟨(blockIndex 60), (blockIndex 282), mark60, mark282, template182, [
       (EN.Certificate.SharedKeys.v36017, maskMove410), (EN.Certificate.SharedKeys.v36507,
       maskMove790)]⟩,
     ⟨(blockIndex 60), (blockIndex 284), mark60, mark284, template182, [
       (EN.Certificate.SharedKeys.v36026, maskMove410), (EN.Certificate.SharedKeys.v36510,
       maskMove790)]⟩,
     ⟨(blockIndex 60), (blockIndex 285), mark60, mark285, template182, [
       (EN.Certificate.SharedKeys.v36031, maskMove410), (EN.Certificate.SharedKeys.v36513,
       maskMove790)]⟩,
     ⟨(blockIndex 60), (blockIndex 287), mark60, mark287, template182, [
       (EN.Certificate.SharedKeys.v36021, maskMove410), (EN.Certificate.SharedKeys.v36463,
       maskMove790)]⟩] (by checked_rfl)

end Representatives2880

namespace Representatives2912


open EN.Certificate.ReplayGluingRows.Block333

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block333.Templates.Part0005

open EN.Certificate.ReplayFlagActions.Block333.Templates.Part0006

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 60), (blockIndex 288), mark60, mark288, template182, [
      (EN.Certificate.SharedKeys.v36026, maskMove412), (EN.Certificate.SharedKeys.v36472,
      maskMove790)]⟩,
     ⟨(blockIndex 60), (blockIndex 289), mark60, mark289, template182, [
       (EN.Certificate.SharedKeys.v36031, maskMove412), (EN.Certificate.SharedKeys.v36490,
       maskMove790)]⟩,
     ⟨(blockIndex 60), (blockIndex 291), mark60, mark291, template183, [
       (EN.Certificate.SharedKeys.v36051, maskMove416), (EN.Certificate.SharedKeys.v36568,
       maskMove795)]⟩,
     ⟨(blockIndex 60), (blockIndex 292), mark60, mark292, template183, [
       (EN.Certificate.SharedKeys.v36069, maskMove416), (EN.Certificate.SharedKeys.v36579,
       maskMove795)]⟩,
     ⟨(blockIndex 60), (blockIndex 294), mark60, mark294, template183, [
       (EN.Certificate.SharedKeys.v36042, maskMove416), (EN.Certificate.SharedKeys.v36525,
       maskMove795)]⟩,
     ⟨(blockIndex 60), (blockIndex 295), mark60, mark295, template183, [
       (EN.Certificate.SharedKeys.v36089, maskMove416), (EN.Certificate.SharedKeys.v36582,
       maskMove795)]⟩,
     ⟨(blockIndex 60), (blockIndex 296), mark60, mark296, template183, [
       (EN.Certificate.SharedKeys.v36092, maskMove416), (EN.Certificate.SharedKeys.v36585,
       maskMove795)]⟩,
     ⟨(blockIndex 60), (blockIndex 298), mark60, mark298, template183, [
       (EN.Certificate.SharedKeys.v36075, maskMove416), (EN.Certificate.SharedKeys.v36535,
       maskMove795)]⟩,
     ⟨(blockIndex 60), (blockIndex 299), mark60, mark299, template183, [
       (EN.Certificate.SharedKeys.v36080, maskMove416), (EN.Certificate.SharedKeys.v36544,
       maskMove795)]⟩,
     ⟨(blockIndex 60), (blockIndex 300), mark60, mark300, template183, [
       (EN.Certificate.SharedKeys.v36086, maskMove416), (EN.Certificate.SharedKeys.v36562,
       maskMove795)]⟩,
     ⟨(blockIndex 69), (blockIndex 69), mark69, mark69, template191, [
       (EN.Certificate.SharedKeys.v20757, maskMove184), (EN.Certificate.SharedKeys.v24098,
       maskMove543)]⟩,
     ⟨(blockIndex 69), (blockIndex 70), mark69, mark70, template191, [
       (EN.Certificate.SharedKeys.v20759, maskMove184), (EN.Certificate.SharedKeys.v24100,
       maskMove543)]⟩,
     ⟨(blockIndex 69), (blockIndex 72), mark69, mark72, template191, [
       (EN.Certificate.SharedKeys.v20758, maskMove185), (EN.Certificate.SharedKeys.v24099,
       maskMove544)]⟩,
     ⟨(blockIndex 69), (blockIndex 73), mark69, mark73, template191, [
       (EN.Certificate.SharedKeys.v20760, maskMove184), (EN.Certificate.SharedKeys.v24101,
       maskMove543)]⟩,
     ⟨(blockIndex 69), (blockIndex 74), mark69, mark74, template191, [
       (EN.Certificate.SharedKeys.v20762, maskMove184), (EN.Certificate.SharedKeys.v24103,
       maskMove543)]⟩,
     ⟨(blockIndex 69), (blockIndex 76), mark69, mark76, template191, [
       (EN.Certificate.SharedKeys.v20761, maskMove185), (EN.Certificate.SharedKeys.v24102,
       maskMove544)]⟩,
     ⟨(blockIndex 69), (blockIndex 77), mark69, mark77, template191, [
       (EN.Certificate.SharedKeys.v20763, maskMove185), (EN.Certificate.SharedKeys.v24104,
       maskMove544)]⟩,
     ⟨(blockIndex 69), (blockIndex 107), mark69, mark107, template192, [
       (EN.Certificate.SharedKeys.v25586, maskMove219), (EN.Certificate.SharedKeys.v30249,
       maskMove576)]⟩,
     ⟨(blockIndex 69), (blockIndex 108), mark69, mark108, template192, [
       (EN.Certificate.SharedKeys.v25587, maskMove221), (EN.Certificate.SharedKeys.v30250,
       maskMove577)]⟩,
     ⟨(blockIndex 69), (blockIndex 109), mark69, mark109, template192, [
       (EN.Certificate.SharedKeys.v25589, maskMove219), (EN.Certificate.SharedKeys.v30251,
       maskMove576)]⟩,
     ⟨(blockIndex 69), (blockIndex 110), mark69, mark110, template192, [
       (EN.Certificate.SharedKeys.v25587, maskMove220), (EN.Certificate.SharedKeys.v30238,
       maskMove576)]⟩,
     ⟨(blockIndex 69), (blockIndex 111), mark69, mark111, template192, [
       (EN.Certificate.SharedKeys.v25590, maskMove219), (EN.Certificate.SharedKeys.v30252,
       maskMove576)]⟩,
     ⟨(blockIndex 69), (blockIndex 112), mark69, mark112, template192, [
       (EN.Certificate.SharedKeys.v25591, maskMove219), (EN.Certificate.SharedKeys.v30253,
       maskMove576)]⟩,
     ⟨(blockIndex 69), (blockIndex 113), mark69, mark113, template192, [
       (EN.Certificate.SharedKeys.v25593, maskMove219), (EN.Certificate.SharedKeys.v30254,
       maskMove576)]⟩,
     ⟨(blockIndex 69), (blockIndex 114), mark69, mark114, template192, [
       (EN.Certificate.SharedKeys.v25591, maskMove220), (EN.Certificate.SharedKeys.v30243,
       maskMove578)]⟩,
     ⟨(blockIndex 69), (blockIndex 115), mark69, mark115, template192, [
       (EN.Certificate.SharedKeys.v25595, maskMove219), (EN.Certificate.SharedKeys.v30256,
       maskMove576)]⟩,
     ⟨(blockIndex 69), (blockIndex 116), mark69, mark116, template193, [
       (EN.Certificate.SharedKeys.v29904, maskMove250), (EN.Certificate.SharedKeys.v34391,
       maskMove609)]⟩,
     ⟨(blockIndex 69), (blockIndex 117), mark69, mark117, template193, [
       (EN.Certificate.SharedKeys.v29905, maskMove250), (EN.Certificate.SharedKeys.v34393,
       maskMove609)]⟩,
     ⟨(blockIndex 69), (blockIndex 118), mark69, mark118, template193, [
       (EN.Certificate.SharedKeys.v29907, maskMove250), (EN.Certificate.SharedKeys.v34394,
       maskMove609)]⟩,
     ⟨(blockIndex 69), (blockIndex 119), mark69, mark119, template193, [
       (EN.Certificate.SharedKeys.v29908, maskMove250), (EN.Certificate.SharedKeys.v34395,
       maskMove609)]⟩,
     ⟨(blockIndex 69), (blockIndex 120), mark69, mark120, template193, [
       (EN.Certificate.SharedKeys.v29909, maskMove250), (EN.Certificate.SharedKeys.v34397,
       maskMove609)]⟩,
     ⟨(blockIndex 69), (blockIndex 121), mark69, mark121, template193, [
       (EN.Certificate.SharedKeys.v29911, maskMove250), (EN.Certificate.SharedKeys.v34398,
       maskMove609)]⟩] (by checked_rfl)

end Representatives2912

end EN.Certificate.ReplayFlagActions.Block333
end

section
namespace EN.Certificate.ReplayFlagActions.Block333

namespace Representatives2944


open EN.Certificate.ReplayGluingRows.Block333

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block333.Templates.Part0006

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 69), (blockIndex 122), mark69, mark122, template193, [
      (EN.Certificate.SharedKeys.v29912, maskMove250), (EN.Certificate.SharedKeys.v34399,
      maskMove609)]⟩,
     ⟨(blockIndex 69), (blockIndex 123), mark69, mark123, template193, [
       (EN.Certificate.SharedKeys.v29914, maskMove250), (EN.Certificate.SharedKeys.v34401,
       maskMove609)]⟩,
     ⟨(blockIndex 69), (blockIndex 124), mark69, mark124, template194, [
       (EN.Certificate.SharedKeys.v30067, maskMove252), (EN.Certificate.SharedKeys.v34470,
       maskMove612)]⟩,
     ⟨(blockIndex 69), (blockIndex 125), mark69, mark125, template194, [
       (EN.Certificate.SharedKeys.v30069, maskMove252), (EN.Certificate.SharedKeys.v34472,
       maskMove612)]⟩,
     ⟨(blockIndex 69), (blockIndex 126), mark69, mark126, template194, [
       (EN.Certificate.SharedKeys.v30071, maskMove252), (EN.Certificate.SharedKeys.v34473,
       maskMove612)]⟩,
     ⟨(blockIndex 69), (blockIndex 127), mark69, mark127, template194, [
       (EN.Certificate.SharedKeys.v30068, maskMove252), (EN.Certificate.SharedKeys.v34461,
       maskMove612)]⟩,
     ⟨(blockIndex 69), (blockIndex 128), mark69, mark128, template194, [
       (EN.Certificate.SharedKeys.v30072, maskMove252), (EN.Certificate.SharedKeys.v34474,
       maskMove612)]⟩,
     ⟨(blockIndex 69), (blockIndex 129), mark69, mark129, template194, [
       (EN.Certificate.SharedKeys.v30073, maskMove252), (EN.Certificate.SharedKeys.v34476,
       maskMove612)]⟩,
     ⟨(blockIndex 69), (blockIndex 130), mark69, mark130, template194, [
       (EN.Certificate.SharedKeys.v30075, maskMove252), (EN.Certificate.SharedKeys.v34477,
       maskMove612)]⟩,
     ⟨(blockIndex 69), (blockIndex 131), mark69, mark131, template194, [
       (EN.Certificate.SharedKeys.v30076, maskMove252), (EN.Certificate.SharedKeys.v34478,
       maskMove612)]⟩,
     ⟨(blockIndex 69), (blockIndex 132), mark69, mark132, template194, [
       (EN.Certificate.SharedKeys.v30078, maskMove252), (EN.Certificate.SharedKeys.v34480,
       maskMove612)]⟩,
     ⟨(blockIndex 69), (blockIndex 133), mark69, mark133, template195, [
       (EN.Certificate.SharedKeys.v30117, maskMove258), (EN.Certificate.SharedKeys.v34497,
       maskMove619)]⟩,
     ⟨(blockIndex 69), (blockIndex 134), mark69, mark134, template195, [
       (EN.Certificate.SharedKeys.v30118, maskMove258), (EN.Certificate.SharedKeys.v34499,
       maskMove619)]⟩,
     ⟨(blockIndex 69), (blockIndex 135), mark69, mark135, template195, [
       (EN.Certificate.SharedKeys.v30120, maskMove258), (EN.Certificate.SharedKeys.v34500,
       maskMove619)]⟩,
     ⟨(blockIndex 69), (blockIndex 136), mark69, mark136, template195, [
       (EN.Certificate.SharedKeys.v30072, maskMove258), (EN.Certificate.SharedKeys.v34474,
       maskMove619)]⟩,
     ⟨(blockIndex 69), (blockIndex 137), mark69, mark137, template195, [
       (EN.Certificate.SharedKeys.v30093, maskMove258), (EN.Certificate.SharedKeys.v34484,
       maskMove619)]⟩,
     ⟨(blockIndex 69), (blockIndex 138), mark69, mark138, template195, [
       (EN.Certificate.SharedKeys.v30110, maskMove258), (EN.Certificate.SharedKeys.v34491,
       maskMove619)]⟩,
     ⟨(blockIndex 69), (blockIndex 139), mark69, mark139, template195, [
       (EN.Certificate.SharedKeys.v30083, maskMove258), (EN.Certificate.SharedKeys.v34464,
       maskMove619)]⟩,
     ⟨(blockIndex 69), (blockIndex 140), mark69, mark140, template195, [
       (EN.Certificate.SharedKeys.v30121, maskMove258), (EN.Certificate.SharedKeys.v34501,
       maskMove619)]⟩,
     ⟨(blockIndex 69), (blockIndex 141), mark69, mark141, template195, [
       (EN.Certificate.SharedKeys.v30123, maskMove258), (EN.Certificate.SharedKeys.v34503,
       maskMove619)]⟩,
     ⟨(blockIndex 69), (blockIndex 142), mark69, mark142, template196, [
       (EN.Certificate.SharedKeys.v30236, maskMove259), (EN.Certificate.SharedKeys.v34604,
       maskMove621)]⟩,
     ⟨(blockIndex 69), (blockIndex 143), mark69, mark143, template196, [
       (EN.Certificate.SharedKeys.v30238, maskMove259), (EN.Certificate.SharedKeys.v34606,
       maskMove621)]⟩,
     ⟨(blockIndex 69), (blockIndex 144), mark69, mark144, template196, [
       (EN.Certificate.SharedKeys.v30240, maskMove259), (EN.Certificate.SharedKeys.v34607,
       maskMove621)]⟩,
     ⟨(blockIndex 69), (blockIndex 145), mark69, mark145, template196, [
       (EN.Certificate.SharedKeys.v30237, maskMove259), (EN.Certificate.SharedKeys.v34594,
       maskMove621)]⟩,
     ⟨(blockIndex 69), (blockIndex 146), mark69, mark146, template196, [
       (EN.Certificate.SharedKeys.v30241, maskMove259), (EN.Certificate.SharedKeys.v34608,
       maskMove621)]⟩,
     ⟨(blockIndex 69), (blockIndex 147), mark69, mark147, template196, [
       (EN.Certificate.SharedKeys.v30243, maskMove259), (EN.Certificate.SharedKeys.v34610,
       maskMove621)]⟩,
     ⟨(blockIndex 69), (blockIndex 148), mark69, mark148, template196, [
       (EN.Certificate.SharedKeys.v30245, maskMove259), (EN.Certificate.SharedKeys.v34611,
       maskMove621)]⟩,
     ⟨(blockIndex 69), (blockIndex 149), mark69, mark149, template196, [
       (EN.Certificate.SharedKeys.v30242, maskMove259), (EN.Certificate.SharedKeys.v34598,
       maskMove623)]⟩,
     ⟨(blockIndex 69), (blockIndex 150), mark69, mark150, template196, [
       (EN.Certificate.SharedKeys.v30246, maskMove259), (EN.Certificate.SharedKeys.v34612,
       maskMove621)]⟩,
     ⟨(blockIndex 69), (blockIndex 151), mark69, mark151, template196, [
       (EN.Certificate.SharedKeys.v30248, maskMove259), (EN.Certificate.SharedKeys.v34614,
       maskMove621)]⟩,
     ⟨(blockIndex 69), (blockIndex 226), mark69, mark226, template197, [
       (EN.Certificate.SharedKeys.v35455, maskMove353), (EN.Certificate.SharedKeys.v36394,
       maskMove715)]⟩,
     ⟨(blockIndex 69), (blockIndex 227), mark69, mark227, template197, [
       (EN.Certificate.SharedKeys.v35457, maskMove353), (EN.Certificate.SharedKeys.v36395,
       maskMove715)]⟩] (by checked_rfl)

end Representatives2944

namespace Representatives2976


open EN.Certificate.ReplayGluingRows.Block333

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block333.Templates.Part0006

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 69), (blockIndex 229), mark69, mark229, template197, [
      (EN.Certificate.SharedKeys.v35458, maskMove353), (EN.Certificate.SharedKeys.v36396,
      maskMove715)]⟩,
     ⟨(blockIndex 69), (blockIndex 230), mark69, mark230, template197, [
       (EN.Certificate.SharedKeys.v35460, maskMove353), (EN.Certificate.SharedKeys.v36397,
       maskMove715)]⟩,
     ⟨(blockIndex 69), (blockIndex 232), mark69, mark232, template197, [
       (EN.Certificate.SharedKeys.v35461, maskMove353), (EN.Certificate.SharedKeys.v36399,
       maskMove715)]⟩,
     ⟨(blockIndex 69), (blockIndex 234), mark69, mark234, template198, [
       (EN.Certificate.SharedKeys.v35505, maskMove356), (EN.Certificate.SharedKeys.v36473,
       maskMove717)]⟩,
     ⟨(blockIndex 69), (blockIndex 235), mark69, mark235, template198, [
       (EN.Certificate.SharedKeys.v35507, maskMove356), (EN.Certificate.SharedKeys.v36474,
       maskMove717)]⟩,
     ⟨(blockIndex 69), (blockIndex 237), mark69, mark237, template198, [
       (EN.Certificate.SharedKeys.v35499, maskMove356), (EN.Certificate.SharedKeys.v36456,
       maskMove717)]⟩,
     ⟨(blockIndex 69), (blockIndex 238), mark69, mark238, template198, [
       (EN.Certificate.SharedKeys.v35508, maskMove356), (EN.Certificate.SharedKeys.v36476,
       maskMove717)]⟩,
     ⟨(blockIndex 69), (blockIndex 239), mark69, mark239, template198, [
       (EN.Certificate.SharedKeys.v35510, maskMove356), (EN.Certificate.SharedKeys.v36477,
       maskMove717)]⟩,
     ⟨(blockIndex 69), (blockIndex 241), mark69, mark241, template198, [
       (EN.Certificate.SharedKeys.v35511, maskMove356), (EN.Certificate.SharedKeys.v36479,
       maskMove717)]⟩,
     ⟨(blockIndex 69), (blockIndex 243), mark69, mark243, template199, [
       (EN.Certificate.SharedKeys.v35521, maskMove366), (EN.Certificate.SharedKeys.v36497,
       maskMove728)]⟩,
     ⟨(blockIndex 69), (blockIndex 244), mark69, mark244, template199, [
       (EN.Certificate.SharedKeys.v35523, maskMove366), (EN.Certificate.SharedKeys.v36498,
       maskMove728)]⟩,
     ⟨(blockIndex 69), (blockIndex 246), mark69, mark246, template199, [
       (EN.Certificate.SharedKeys.v35508, maskMove366), (EN.Certificate.SharedKeys.v36476,
       maskMove728)]⟩,
     ⟨(blockIndex 69), (blockIndex 247), mark69, mark247, template199, [
       (EN.Certificate.SharedKeys.v35515, maskMove366), (EN.Certificate.SharedKeys.v36484,
       maskMove728)]⟩,
     ⟨(blockIndex 69), (blockIndex 249), mark69, mark249, template199, [
       (EN.Certificate.SharedKeys.v35501, maskMove366), (EN.Certificate.SharedKeys.v36459,
       maskMove728)]⟩,
     ⟨(blockIndex 69), (blockIndex 250), mark69, mark250, template199, [
       (EN.Certificate.SharedKeys.v35524, maskMove366), (EN.Certificate.SharedKeys.v36500,
       maskMove728)]⟩,
     ⟨(blockIndex 69), (blockIndex 252), mark69, mark252, template200, [
       (EN.Certificate.SharedKeys.v35588, maskMove369), (EN.Certificate.SharedKeys.v36607,
       maskMove730)]⟩,
     ⟨(blockIndex 69), (blockIndex 253), mark69, mark253, template200, [
       (EN.Certificate.SharedKeys.v35590, maskMove369), (EN.Certificate.SharedKeys.v36608,
       maskMove730)]⟩,
     ⟨(blockIndex 69), (blockIndex 255), mark69, mark255, template200, [
       (EN.Certificate.SharedKeys.v35581, maskMove369), (EN.Certificate.SharedKeys.v36589,
       maskMove730)]⟩,
     ⟨(blockIndex 69), (blockIndex 256), mark69, mark256, template200, [
       (EN.Certificate.SharedKeys.v35591, maskMove369), (EN.Certificate.SharedKeys.v36609,
       maskMove730)]⟩,
     ⟨(blockIndex 69), (blockIndex 257), mark69, mark257, template200, [
       (EN.Certificate.SharedKeys.v35593, maskMove369), (EN.Certificate.SharedKeys.v36610,
       maskMove730)]⟩,
     ⟨(blockIndex 69), (blockIndex 259), mark69, mark259, template200, [
       (EN.Certificate.SharedKeys.v35584, maskMove371), (EN.Certificate.SharedKeys.v36593,
       maskMove731)]⟩,
     ⟨(blockIndex 69), (blockIndex 260), mark69, mark260, template200, [
       (EN.Certificate.SharedKeys.v35594, maskMove369), (EN.Certificate.SharedKeys.v36612,
       maskMove730)]⟩,
     ⟨(blockIndex 69), (blockIndex 262), mark69, mark262, template201, [
       (EN.Certificate.SharedKeys.v36385, maskMove403), (EN.Certificate.SharedKeys.v36679,
       maskMove779)]⟩,
     ⟨(blockIndex 69), (blockIndex 263), mark69, mark263, template201, [
       (EN.Certificate.SharedKeys.v36387, maskMove403), (EN.Certificate.SharedKeys.v36681,
       maskMove779)]⟩,
     ⟨(blockIndex 69), (blockIndex 265), mark69, mark265, template201, [
       (EN.Certificate.SharedKeys.v36388, maskMove403), (EN.Certificate.SharedKeys.v36682,
       maskMove779)]⟩,
     ⟨(blockIndex 69), (blockIndex 266), mark69, mark266, template201, [
       (EN.Certificate.SharedKeys.v36390, maskMove403), (EN.Certificate.SharedKeys.v36684,
       maskMove779)]⟩,
     ⟨(blockIndex 69), (blockIndex 268), mark69, mark268, template201, [
       (EN.Certificate.SharedKeys.v36391, maskMove403), (EN.Certificate.SharedKeys.v36682,
       maskMove781)]⟩,
     ⟨(blockIndex 69), (blockIndex 269), mark69, mark269, template201, [
       (EN.Certificate.SharedKeys.v36392, maskMove403), (EN.Certificate.SharedKeys.v36684,
       maskMove781)]⟩,
     ⟨(blockIndex 69), (blockIndex 271), mark69, mark271, template202, [
       (EN.Certificate.SharedKeys.v36464, maskMove405), (EN.Certificate.SharedKeys.v36698,
       maskMove785)]⟩,
     ⟨(blockIndex 69), (blockIndex 272), mark69, mark272, template202, [
       (EN.Certificate.SharedKeys.v36466, maskMove405), (EN.Certificate.SharedKeys.v36700,
       maskMove785)]⟩,
     ⟨(blockIndex 69), (blockIndex 274), mark69, mark274, template202, [
       (EN.Certificate.SharedKeys.v36455, maskMove405), (EN.Certificate.SharedKeys.v36693,
       maskMove785)]⟩,
     ⟨(blockIndex 69), (blockIndex 275), mark69, mark275, template202, [
       (EN.Certificate.SharedKeys.v36467, maskMove405), (EN.Certificate.SharedKeys.v36704,
       maskMove785)]⟩] (by checked_rfl)

end Representatives2976

end EN.Certificate.ReplayFlagActions.Block333
end

section
namespace EN.Certificate.ReplayFlagActions.Block333

namespace Representatives3008


open EN.Certificate.ReplayGluingRows.Block333

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block333.Templates.Part0005

open EN.Certificate.ReplayFlagActions.Block333.Templates.Part0006

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 69), (blockIndex 276), mark69, mark276, template202, [
      (EN.Certificate.SharedKeys.v36469, maskMove405), (EN.Certificate.SharedKeys.v36706,
      maskMove785)]⟩,
     ⟨(blockIndex 69), (blockIndex 278), mark69, mark278, template202, [
       (EN.Certificate.SharedKeys.v36470, maskMove405), (EN.Certificate.SharedKeys.v36701,
       maskMove785)]⟩,
     ⟨(blockIndex 69), (blockIndex 279), mark69, mark279, template202, [
       (EN.Certificate.SharedKeys.v36471, maskMove405), (EN.Certificate.SharedKeys.v36703,
       maskMove785)]⟩,
     ⟨(blockIndex 69), (blockIndex 281), mark69, mark281, template203, [
       (EN.Certificate.SharedKeys.v36491, maskMove418), (EN.Certificate.SharedKeys.v36716,
       maskMove797)]⟩,
     ⟨(blockIndex 69), (blockIndex 282), mark69, mark282, template203, [
       (EN.Certificate.SharedKeys.v36493, maskMove418), (EN.Certificate.SharedKeys.v36718,
       maskMove797)]⟩,
     ⟨(blockIndex 69), (blockIndex 284), mark69, mark284, template203, [
       (EN.Certificate.SharedKeys.v36467, maskMove418), (EN.Certificate.SharedKeys.v36704,
       maskMove797)]⟩,
     ⟨(blockIndex 69), (blockIndex 285), mark69, mark285, template203, [
       (EN.Certificate.SharedKeys.v36483, maskMove418), (EN.Certificate.SharedKeys.v36712,
       maskMove797)]⟩,
     ⟨(blockIndex 69), (blockIndex 287), mark69, mark287, template203, [
       (EN.Certificate.SharedKeys.v36458, maskMove418), (EN.Certificate.SharedKeys.v36695,
       maskMove797)]⟩,
     ⟨(blockIndex 69), (blockIndex 288), mark69, mark288, template203, [
       (EN.Certificate.SharedKeys.v36494, maskMove418), (EN.Certificate.SharedKeys.v36704,
       maskMove800)]⟩,
     ⟨(blockIndex 69), (blockIndex 289), mark69, mark289, template203, [
       (EN.Certificate.SharedKeys.v36495, maskMove418), (EN.Certificate.SharedKeys.v36712,
       maskMove800)]⟩,
     ⟨(blockIndex 69), (blockIndex 291), mark69, mark291, template204, [
       (EN.Certificate.SharedKeys.v36598, maskMove420), (EN.Certificate.SharedKeys.v36746,
       maskMove803)]⟩,
     ⟨(blockIndex 69), (blockIndex 292), mark69, mark292, template204, [
       (EN.Certificate.SharedKeys.v36600, maskMove420), (EN.Certificate.SharedKeys.v36748,
       maskMove803)]⟩,
     ⟨(blockIndex 69), (blockIndex 294), mark69, mark294, template204, [
       (EN.Certificate.SharedKeys.v36588, maskMove420), (EN.Certificate.SharedKeys.v36728,
       maskMove803)]⟩,
     ⟨(blockIndex 69), (blockIndex 295), mark69, mark295, template204, [
       (EN.Certificate.SharedKeys.v36601, maskMove420), (EN.Certificate.SharedKeys.v36749,
       maskMove803)]⟩,
     ⟨(blockIndex 69), (blockIndex 296), mark69, mark296, template204, [
       (EN.Certificate.SharedKeys.v36603, maskMove420), (EN.Certificate.SharedKeys.v36751,
       maskMove803)]⟩,
     ⟨(blockIndex 69), (blockIndex 298), mark69, mark298, template204, [
       (EN.Certificate.SharedKeys.v36592, maskMove421), (EN.Certificate.SharedKeys.v36730,
       maskMove806)]⟩,
     ⟨(blockIndex 69), (blockIndex 299), mark69, mark299, template204, [
       (EN.Certificate.SharedKeys.v36604, maskMove420), (EN.Certificate.SharedKeys.v36736,
       maskMove803)]⟩,
     ⟨(blockIndex 69), (blockIndex 300), mark69, mark300, template204, [
       (EN.Certificate.SharedKeys.v36605, maskMove420), (EN.Certificate.SharedKeys.v36742,
       maskMove803)]⟩,
     ⟨(blockIndex 70), (blockIndex 70), mark70, mark70, template191, [
       (EN.Certificate.SharedKeys.v20772, maskMove184), (EN.Certificate.SharedKeys.v24106,
       maskMove543)]⟩,
     ⟨(blockIndex 70), (blockIndex 71), mark70, mark71, template191, [
       (EN.Certificate.SharedKeys.v20773, maskMove184), (EN.Certificate.SharedKeys.v24107,
       maskMove543)]⟩,
     ⟨(blockIndex 70), (blockIndex 72), mark70, mark72, template191, [
       (EN.Certificate.SharedKeys.v20766, maskMove185), (EN.Certificate.SharedKeys.v24100,
       maskMove546)]⟩,
     ⟨(blockIndex 70), (blockIndex 74), mark70, mark74, template191, [
       (EN.Certificate.SharedKeys.v20774, maskMove184), (EN.Certificate.SharedKeys.v24108,
       maskMove543)]⟩,
     ⟨(blockIndex 70), (blockIndex 75), mark70, mark75, template191, [
       (EN.Certificate.SharedKeys.v20775, maskMove184), (EN.Certificate.SharedKeys.v24109,
       maskMove543)]⟩,
     ⟨(blockIndex 70), (blockIndex 76), mark70, mark76, template191, [
       (EN.Certificate.SharedKeys.v20769, maskMove186), (EN.Certificate.SharedKeys.v24103,
       maskMove549)]⟩,
     ⟨(blockIndex 70), (blockIndex 77), mark70, mark77, template191, [
       (EN.Certificate.SharedKeys.v20776, maskMove185), (EN.Certificate.SharedKeys.v24110,
       maskMove544)]⟩,
     ⟨(blockIndex 70), (blockIndex 107), mark70, mark107, template192, [
       (EN.Certificate.SharedKeys.v25587, maskMove221), (EN.Certificate.SharedKeys.v30250,
       maskMove577)]⟩,
     ⟨(blockIndex 70), (blockIndex 109), mark70, mark109, template192, [
       (EN.Certificate.SharedKeys.v25589, maskMove221), (EN.Certificate.SharedKeys.v30251,
       maskMove577)]⟩,
     ⟨(blockIndex 70), (blockIndex 110), mark70, mark110, template192, [
       (EN.Certificate.SharedKeys.v25588, maskMove221), (EN.Certificate.SharedKeys.v30239,
       maskMove576)]⟩,
     ⟨(blockIndex 70), (blockIndex 111), mark70, mark111, template192, [
       (EN.Certificate.SharedKeys.v25591, maskMove221), (EN.Certificate.SharedKeys.v30253,
       maskMove577)]⟩,
     ⟨(blockIndex 70), (blockIndex 113), mark70, mark113, template192, [
       (EN.Certificate.SharedKeys.v25593, maskMove221), (EN.Certificate.SharedKeys.v30254,
       maskMove577)]⟩,
     ⟨(blockIndex 70), (blockIndex 114), mark70, mark114, template192, [
       (EN.Certificate.SharedKeys.v25592, maskMove221), (EN.Certificate.SharedKeys.v30244,
       maskMove578)]⟩,
     ⟨(blockIndex 70), (blockIndex 115), mark70, mark115, template192, [
       (EN.Certificate.SharedKeys.v25594, maskMove221), (EN.Certificate.SharedKeys.v30257,
       maskMove577)]⟩] (by checked_rfl)

end Representatives3008

namespace Representatives3040


open EN.Certificate.ReplayGluingRows.Block333

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block333.Templates.Part0006

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 70), (blockIndex 116), mark70, mark116, template193, [
      (EN.Certificate.SharedKeys.v29905, maskMove250), (EN.Certificate.SharedKeys.v34393,
      maskMove609)]⟩,
     ⟨(blockIndex 70), (blockIndex 117), mark70, mark117, template193, [
       (EN.Certificate.SharedKeys.v29915, maskMove250), (EN.Certificate.SharedKeys.v34403,
       maskMove609)]⟩,
     ⟨(blockIndex 70), (blockIndex 118), mark70, mark118, template193, [
       (EN.Certificate.SharedKeys.v29917, maskMove250), (EN.Certificate.SharedKeys.v34404,
       maskMove609)]⟩,
     ⟨(blockIndex 70), (blockIndex 119), mark70, mark119, template193, [
       (EN.Certificate.SharedKeys.v29909, maskMove251), (EN.Certificate.SharedKeys.v34397,
       maskMove611)]⟩,
     ⟨(blockIndex 70), (blockIndex 120), mark70, mark120, template193, [
       (EN.Certificate.SharedKeys.v29918, maskMove250), (EN.Certificate.SharedKeys.v34405,
       maskMove609)]⟩,
     ⟨(blockIndex 70), (blockIndex 121), mark70, mark121, template193, [
       (EN.Certificate.SharedKeys.v29920, maskMove250), (EN.Certificate.SharedKeys.v34406,
       maskMove609)]⟩,
     ⟨(blockIndex 70), (blockIndex 122), mark70, mark122, template193, [
       (EN.Certificate.SharedKeys.v29921, maskMove250), (EN.Certificate.SharedKeys.v34407,
       maskMove609)]⟩,
     ⟨(blockIndex 70), (blockIndex 123), mark70, mark123, template193, [
       (EN.Certificate.SharedKeys.v29923, maskMove250), (EN.Certificate.SharedKeys.v34408,
       maskMove609)]⟩,
     ⟨(blockIndex 70), (blockIndex 124), mark70, mark124, template194, [
       (EN.Certificate.SharedKeys.v30069, maskMove252), (EN.Certificate.SharedKeys.v34472,
       maskMove612)]⟩,
     ⟨(blockIndex 70), (blockIndex 125), mark70, mark125, template194, [
       (EN.Certificate.SharedKeys.v30090, maskMove252), (EN.Certificate.SharedKeys.v34482,
       maskMove612)]⟩,
     ⟨(blockIndex 70), (blockIndex 126), mark70, mark126, template194, [
       (EN.Certificate.SharedKeys.v30092, maskMove252), (EN.Certificate.SharedKeys.v34483,
       maskMove612)]⟩,
     ⟨(blockIndex 70), (blockIndex 127), mark70, mark127, template194, [
       (EN.Certificate.SharedKeys.v30080, maskMove252), (EN.Certificate.SharedKeys.v34462,
       maskMove612)]⟩,
     ⟨(blockIndex 70), (blockIndex 128), mark70, mark128, template194, [
       (EN.Certificate.SharedKeys.v30093, maskMove252), (EN.Certificate.SharedKeys.v34484,
       maskMove612)]⟩,
     ⟨(blockIndex 70), (blockIndex 129), mark70, mark129, template194, [
       (EN.Certificate.SharedKeys.v30094, maskMove252), (EN.Certificate.SharedKeys.v34485,
       maskMove612)]⟩,
     ⟨(blockIndex 70), (blockIndex 130), mark70, mark130, template194, [
       (EN.Certificate.SharedKeys.v30096, maskMove252), (EN.Certificate.SharedKeys.v34486,
       maskMove612)]⟩,
     ⟨(blockIndex 70), (blockIndex 131), mark70, mark131, template194, [
       (EN.Certificate.SharedKeys.v30097, maskMove252), (EN.Certificate.SharedKeys.v34487,
       maskMove612)]⟩,
     ⟨(blockIndex 70), (blockIndex 132), mark70, mark132, template194, [
       (EN.Certificate.SharedKeys.v30099, maskMove252), (EN.Certificate.SharedKeys.v34488,
       maskMove612)]⟩,
     ⟨(blockIndex 70), (blockIndex 133), mark70, mark133, template195, [
       (EN.Certificate.SharedKeys.v30118, maskMove258), (EN.Certificate.SharedKeys.v34499,
       maskMove619)]⟩,
     ⟨(blockIndex 70), (blockIndex 134), mark70, mark134, template195, [
       (EN.Certificate.SharedKeys.v30124, maskMove258), (EN.Certificate.SharedKeys.v34505,
       maskMove619)]⟩,
     ⟨(blockIndex 70), (blockIndex 135), mark70, mark135, template195, [
       (EN.Certificate.SharedKeys.v30126, maskMove258), (EN.Certificate.SharedKeys.v34506,
       maskMove619)]⟩,
     ⟨(blockIndex 70), (blockIndex 136), mark70, mark136, template195, [
       (EN.Certificate.SharedKeys.v30073, maskMove258), (EN.Certificate.SharedKeys.v34476,
       maskMove619)]⟩,
     ⟨(blockIndex 70), (blockIndex 137), mark70, mark137, template195, [
       (EN.Certificate.SharedKeys.v30094, maskMove258), (EN.Certificate.SharedKeys.v34485,
       maskMove619)]⟩,
     ⟨(blockIndex 70), (blockIndex 138), mark70, mark138, template195, [
       (EN.Certificate.SharedKeys.v30111, maskMove258), (EN.Certificate.SharedKeys.v34492,
       maskMove619)]⟩,
     ⟨(blockIndex 70), (blockIndex 139), mark70, mark139, template195, [
       (EN.Certificate.SharedKeys.v30084, maskMove258), (EN.Certificate.SharedKeys.v34465,
       maskMove619)]⟩,
     ⟨(blockIndex 70), (blockIndex 140), mark70, mark140, template195, [
       (EN.Certificate.SharedKeys.v30127, maskMove258), (EN.Certificate.SharedKeys.v34507,
       maskMove619)]⟩,
     ⟨(blockIndex 70), (blockIndex 141), mark70, mark141, template195, [
       (EN.Certificate.SharedKeys.v30129, maskMove258), (EN.Certificate.SharedKeys.v34508,
       maskMove619)]⟩,
     ⟨(blockIndex 70), (blockIndex 142), mark70, mark142, template196, [
       (EN.Certificate.SharedKeys.v30238, maskMove259), (EN.Certificate.SharedKeys.v34606,
       maskMove621)]⟩,
     ⟨(blockIndex 70), (blockIndex 143), mark70, mark143, template196, [
       (EN.Certificate.SharedKeys.v30249, maskMove259), (EN.Certificate.SharedKeys.v34616,
       maskMove621)]⟩,
     ⟨(blockIndex 70), (blockIndex 144), mark70, mark144, template196, [
       (EN.Certificate.SharedKeys.v30251, maskMove259), (EN.Certificate.SharedKeys.v34617,
       maskMove621)]⟩,
     ⟨(blockIndex 70), (blockIndex 145), mark70, mark145, template196, [
       (EN.Certificate.SharedKeys.v30239, maskMove260), (EN.Certificate.SharedKeys.v34595,
       maskMove621)]⟩,
     ⟨(blockIndex 70), (blockIndex 146), mark70, mark146, template196, [
       (EN.Certificate.SharedKeys.v30243, maskMove261), (EN.Certificate.SharedKeys.v34610,
       maskMove623)]⟩,
     ⟨(blockIndex 70), (blockIndex 147), mark70, mark147, template196, [
       (EN.Certificate.SharedKeys.v30252, maskMove259), (EN.Certificate.SharedKeys.v34618,
       maskMove621)]⟩] (by checked_rfl)

end Representatives3040

end EN.Certificate.ReplayFlagActions.Block333
end
end
end

section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block333

namespace Representatives3072


open EN.Certificate.ReplayGluingRows.Block333

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block333.Templates.Part0006

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 70), (blockIndex 148), mark70, mark148, template196, [
      (EN.Certificate.SharedKeys.v30254, maskMove259), (EN.Certificate.SharedKeys.v34619,
      maskMove621)]⟩,
     ⟨(blockIndex 70), (blockIndex 149), mark70, mark149, template196, [
       (EN.Certificate.SharedKeys.v30244, maskMove262), (EN.Certificate.SharedKeys.v34599,
       maskMove623)]⟩,
     ⟨(blockIndex 70), (blockIndex 150), mark70, mark150, template196, [
       (EN.Certificate.SharedKeys.v30255, maskMove259), (EN.Certificate.SharedKeys.v34620,
       maskMove621)]⟩,
     ⟨(blockIndex 70), (blockIndex 151), mark70, mark151, template196, [
       (EN.Certificate.SharedKeys.v30257, maskMove259), (EN.Certificate.SharedKeys.v34621,
       maskMove621)]⟩,
     ⟨(blockIndex 70), (blockIndex 182), mark70, mark182, template205, [
       (EN.Certificate.SharedKeys.v25596, maskMove299), (EN.Certificate.SharedKeys.v30258,
       maskMove657)]⟩,
     ⟨(blockIndex 70), (blockIndex 184), mark70, mark184, template205, [
       (EN.Certificate.SharedKeys.v25589, maskMove300), (EN.Certificate.SharedKeys.v30240,
       maskMove656)]⟩,
     ⟨(blockIndex 70), (blockIndex 186), mark70, mark186, template205, [
       (EN.Certificate.SharedKeys.v25597, maskMove299), (EN.Certificate.SharedKeys.v30259,
       maskMove657)]⟩,
     ⟨(blockIndex 70), (blockIndex 188), mark70, mark188, template205, [
       (EN.Certificate.SharedKeys.v25593, maskMove301), (EN.Certificate.SharedKeys.v30245,
       maskMove658)]⟩,
     ⟨(blockIndex 70), (blockIndex 189), mark70, mark189, template205, [
       (EN.Certificate.SharedKeys.v25598, maskMove299), (EN.Certificate.SharedKeys.v30261,
       maskMove656)]⟩,
     ⟨(blockIndex 70), (blockIndex 190), mark70, mark190, template206, [
       (EN.Certificate.SharedKeys.v29907, maskMove308), (EN.Certificate.SharedKeys.v34394,
       maskMove664)]⟩,
     ⟨(blockIndex 70), (blockIndex 191), mark70, mark191, template206, [
       (EN.Certificate.SharedKeys.v29931, maskMove308), (EN.Certificate.SharedKeys.v34410,
       maskMove664)]⟩,
     ⟨(blockIndex 70), (blockIndex 192), mark70, mark192, template206, [
       (EN.Certificate.SharedKeys.v29917, maskMove308), (EN.Certificate.SharedKeys.v34404,
       maskMove664)]⟩,
     ⟨(blockIndex 70), (blockIndex 193), mark70, mark193, template206, [
       (EN.Certificate.SharedKeys.v29911, maskMove309), (EN.Certificate.SharedKeys.v34398,
       maskMove665)]⟩,
     ⟨(blockIndex 70), (blockIndex 194), mark70, mark194, template206, [
       (EN.Certificate.SharedKeys.v29932, maskMove308), (EN.Certificate.SharedKeys.v34411,
       maskMove664)]⟩,
     ⟨(blockIndex 70), (blockIndex 195), mark70, mark195, template206, [
       (EN.Certificate.SharedKeys.v29920, maskMove309), (EN.Certificate.SharedKeys.v34406,
       maskMove665)]⟩,
     ⟨(blockIndex 70), (blockIndex 196), mark70, mark196, template206, [
       (EN.Certificate.SharedKeys.v29933, maskMove308), (EN.Certificate.SharedKeys.v34412,
       maskMove664)]⟩,
     ⟨(blockIndex 70), (blockIndex 197), mark70, mark197, template206, [
       (EN.Certificate.SharedKeys.v29935, maskMove308), (EN.Certificate.SharedKeys.v34413,
       maskMove664)]⟩,
     ⟨(blockIndex 70), (blockIndex 198), mark70, mark198, template207, [
       (EN.Certificate.SharedKeys.v30071, maskMove310), (EN.Certificate.SharedKeys.v34473,
       maskMove666)]⟩,
     ⟨(blockIndex 70), (blockIndex 199), mark70, mark199, template207, [
       (EN.Certificate.SharedKeys.v30109, maskMove310), (EN.Certificate.SharedKeys.v34490,
       maskMove666)]⟩,
     ⟨(blockIndex 70), (blockIndex 200), mark70, mark200, template207, [
       (EN.Certificate.SharedKeys.v30092, maskMove310), (EN.Certificate.SharedKeys.v34483,
       maskMove666)]⟩,
     ⟨(blockIndex 70), (blockIndex 201), mark70, mark201, template207, [
       (EN.Certificate.SharedKeys.v30082, maskMove310), (EN.Certificate.SharedKeys.v34463,
       maskMove666)]⟩,
     ⟨(blockIndex 70), (blockIndex 202), mark70, mark202, template207, [
       (EN.Certificate.SharedKeys.v30110, maskMove310), (EN.Certificate.SharedKeys.v34491,
       maskMove666)]⟩,
     ⟨(blockIndex 70), (blockIndex 203), mark70, mark203, template207, [
       (EN.Certificate.SharedKeys.v30113, maskMove310), (EN.Certificate.SharedKeys.v34493,
       maskMove666)]⟩,
     ⟨(blockIndex 70), (blockIndex 204), mark70, mark204, template207, [
       (EN.Certificate.SharedKeys.v30111, maskMove310), (EN.Certificate.SharedKeys.v34492,
       maskMove666)]⟩,
     ⟨(blockIndex 70), (blockIndex 205), mark70, mark205, template207, [
       (EN.Certificate.SharedKeys.v30114, maskMove310), (EN.Certificate.SharedKeys.v34494,
       maskMove666)]⟩,
     ⟨(blockIndex 70), (blockIndex 206), mark70, mark206, template207, [
       (EN.Certificate.SharedKeys.v30116, maskMove310), (EN.Certificate.SharedKeys.v34495,
       maskMove666)]⟩,
     ⟨(blockIndex 70), (blockIndex 207), mark70, mark207, template208, [
       (EN.Certificate.SharedKeys.v30120, maskMove316), (EN.Certificate.SharedKeys.v34500,
       maskMove672)]⟩,
     ⟨(blockIndex 70), (blockIndex 208), mark70, mark208, template208, [
       (EN.Certificate.SharedKeys.v30135, maskMove316), (EN.Certificate.SharedKeys.v34510,
       maskMove672)]⟩,
     ⟨(blockIndex 70), (blockIndex 209), mark70, mark209, template208, [
       (EN.Certificate.SharedKeys.v30126, maskMove316), (EN.Certificate.SharedKeys.v34506,
       maskMove672)]⟩,
     ⟨(blockIndex 70), (blockIndex 210), mark70, mark210, template208, [
       (EN.Certificate.SharedKeys.v30075, maskMove316), (EN.Certificate.SharedKeys.v34477,
       maskMove672)]⟩,
     ⟨(blockIndex 70), (blockIndex 211), mark70, mark211, template208, [
       (EN.Certificate.SharedKeys.v30113, maskMove316), (EN.Certificate.SharedKeys.v34493,
       maskMove672)]⟩,
     ⟨(blockIndex 70), (blockIndex 212), mark70, mark212, template208, [
       (EN.Certificate.SharedKeys.v30096, maskMove316), (EN.Certificate.SharedKeys.v34486,
       maskMove672)]⟩] (by checked_rfl)

end Representatives3072

namespace Representatives3104


open EN.Certificate.ReplayGluingRows.Block333

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block333.Templates.Part0006

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 70), (blockIndex 213), mark70, mark213, template208, [
      (EN.Certificate.SharedKeys.v30086, maskMove316), (EN.Certificate.SharedKeys.v34466,
      maskMove672)]⟩,
     ⟨(blockIndex 70), (blockIndex 214), mark70, mark214, template208, [
       (EN.Certificate.SharedKeys.v30136, maskMove316), (EN.Certificate.SharedKeys.v34511,
       maskMove672)]⟩,
     ⟨(blockIndex 70), (blockIndex 215), mark70, mark215, template208, [
       (EN.Certificate.SharedKeys.v30138, maskMove316), (EN.Certificate.SharedKeys.v34512,
       maskMove672)]⟩,
     ⟨(blockIndex 70), (blockIndex 216), mark70, mark216, template209, [
       (EN.Certificate.SharedKeys.v30240, maskMove317), (EN.Certificate.SharedKeys.v34607,
       maskMove673)]⟩,
     ⟨(blockIndex 70), (blockIndex 217), mark70, mark217, template209, [
       (EN.Certificate.SharedKeys.v30258, maskMove317), (EN.Certificate.SharedKeys.v34623,
       maskMove673)]⟩,
     ⟨(blockIndex 70), (blockIndex 218), mark70, mark218, template209, [
       (EN.Certificate.SharedKeys.v30251, maskMove317), (EN.Certificate.SharedKeys.v34617,
       maskMove673)]⟩,
     ⟨(blockIndex 70), (blockIndex 219), mark70, mark219, template209, [
       (EN.Certificate.SharedKeys.v30240, maskMove318), (EN.Certificate.SharedKeys.v34596,
       maskMove673)]⟩,
     ⟨(blockIndex 70), (blockIndex 220), mark70, mark220, template209, [
       (EN.Certificate.SharedKeys.v30245, maskMove319), (EN.Certificate.SharedKeys.v34611,
       maskMove674)]⟩,
     ⟨(blockIndex 70), (blockIndex 221), mark70, mark221, template209, [
       (EN.Certificate.SharedKeys.v30259, maskMove317), (EN.Certificate.SharedKeys.v34624,
       maskMove673)]⟩,
     ⟨(blockIndex 70), (blockIndex 222), mark70, mark222, template209, [
       (EN.Certificate.SharedKeys.v30254, maskMove319), (EN.Certificate.SharedKeys.v34619,
       maskMove674)]⟩,
     ⟨(blockIndex 70), (blockIndex 223), mark70, mark223, template209, [
       (EN.Certificate.SharedKeys.v30245, maskMove320), (EN.Certificate.SharedKeys.v34600,
       maskMove674)]⟩,
     ⟨(blockIndex 70), (blockIndex 224), mark70, mark224, template209, [
       (EN.Certificate.SharedKeys.v30260, maskMove317), (EN.Certificate.SharedKeys.v34625,
       maskMove673)]⟩,
     ⟨(blockIndex 70), (blockIndex 225), mark70, mark225, template209, [
       (EN.Certificate.SharedKeys.v30261, maskMove318), (EN.Certificate.SharedKeys.v34626,
       maskMove673)]⟩,
     ⟨(blockIndex 70), (blockIndex 226), mark70, mark226, template197, [
       (EN.Certificate.SharedKeys.v35457, maskMove353), (EN.Certificate.SharedKeys.v36395,
       maskMove715)]⟩,
     ⟨(blockIndex 70), (blockIndex 227), mark70, mark227, template197, [
       (EN.Certificate.SharedKeys.v35463, maskMove353), (EN.Certificate.SharedKeys.v36401,
       maskMove715)]⟩,
     ⟨(blockIndex 70), (blockIndex 228), mark70, mark228, template197, [
       (EN.Certificate.SharedKeys.v35464, maskMove353), (EN.Certificate.SharedKeys.v36402,
       maskMove715)]⟩,
     ⟨(blockIndex 70), (blockIndex 229), mark70, mark229, template197, [
       (EN.Certificate.SharedKeys.v35460, maskMove355), (EN.Certificate.SharedKeys.v36397,
       maskMove716)]⟩,
     ⟨(blockIndex 70), (blockIndex 230), mark70, mark230, template197, [
       (EN.Certificate.SharedKeys.v35465, maskMove353), (EN.Certificate.SharedKeys.v36403,
       maskMove715)]⟩,
     ⟨(blockIndex 70), (blockIndex 231), mark70, mark231, template197, [
       (EN.Certificate.SharedKeys.v35466, maskMove353), (EN.Certificate.SharedKeys.v36404,
       maskMove715)]⟩,
     ⟨(blockIndex 70), (blockIndex 232), mark70, mark232, template197, [
       (EN.Certificate.SharedKeys.v35467, maskMove353), (EN.Certificate.SharedKeys.v36406,
       maskMove715)]⟩,
     ⟨(blockIndex 70), (blockIndex 233), mark70, mark233, template197, [
       (EN.Certificate.SharedKeys.v35468, maskMove353), (EN.Certificate.SharedKeys.v36407,
       maskMove715)]⟩,
     ⟨(blockIndex 70), (blockIndex 234), mark70, mark234, template198, [
       (EN.Certificate.SharedKeys.v35507, maskMove356), (EN.Certificate.SharedKeys.v36474,
       maskMove717)]⟩,
     ⟨(blockIndex 70), (blockIndex 235), mark70, mark235, template198, [
       (EN.Certificate.SharedKeys.v35513, maskMove356), (EN.Certificate.SharedKeys.v36481,
       maskMove717)]⟩,
     ⟨(blockIndex 70), (blockIndex 236), mark70, mark236, template198, [
       (EN.Certificate.SharedKeys.v35514, maskMove356), (EN.Certificate.SharedKeys.v36482,
       maskMove717)]⟩,
     ⟨(blockIndex 70), (blockIndex 237), mark70, mark237, template198, [
       (EN.Certificate.SharedKeys.v35500, maskMove356), (EN.Certificate.SharedKeys.v36457,
       maskMove717)]⟩,
     ⟨(blockIndex 70), (blockIndex 238), mark70, mark238, template198, [
       (EN.Certificate.SharedKeys.v35515, maskMove356), (EN.Certificate.SharedKeys.v36484,
       maskMove717)]⟩,
     ⟨(blockIndex 70), (blockIndex 239), mark70, mark239, template198, [
       (EN.Certificate.SharedKeys.v35516, maskMove356), (EN.Certificate.SharedKeys.v36485,
       maskMove717)]⟩,
     ⟨(blockIndex 70), (blockIndex 240), mark70, mark240, template198, [
       (EN.Certificate.SharedKeys.v35517, maskMove356), (EN.Certificate.SharedKeys.v36486,
       maskMove717)]⟩,
     ⟨(blockIndex 70), (blockIndex 241), mark70, mark241, template198, [
       (EN.Certificate.SharedKeys.v35518, maskMove356), (EN.Certificate.SharedKeys.v36488,
       maskMove717)]⟩,
     ⟨(blockIndex 70), (blockIndex 242), mark70, mark242, template198, [
       (EN.Certificate.SharedKeys.v35519, maskMove356), (EN.Certificate.SharedKeys.v36489,
       maskMove717)]⟩,
     ⟨(blockIndex 70), (blockIndex 243), mark70, mark243, template199, [
       (EN.Certificate.SharedKeys.v35523, maskMove366), (EN.Certificate.SharedKeys.v36498,
       maskMove728)]⟩,
     ⟨(blockIndex 70), (blockIndex 244), mark70, mark244, template199, [
       (EN.Certificate.SharedKeys.v35526, maskMove366), (EN.Certificate.SharedKeys.v36502,
       maskMove728)]⟩] (by checked_rfl)

end Representatives3104

end EN.Certificate.ReplayFlagActions.Block333
end

section
namespace EN.Certificate.ReplayFlagActions.Block333

namespace Representatives3136


open EN.Certificate.ReplayGluingRows.Block333

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block333.Templates.Part0006

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 70), (blockIndex 245), mark70, mark245, template199, [
      (EN.Certificate.SharedKeys.v35527, maskMove366), (EN.Certificate.SharedKeys.v36503,
      maskMove728)]⟩,
     ⟨(blockIndex 70), (blockIndex 246), mark70, mark246, template199, [
       (EN.Certificate.SharedKeys.v35510, maskMove366), (EN.Certificate.SharedKeys.v36477,
       maskMove728)]⟩,
     ⟨(blockIndex 70), (blockIndex 247), mark70, mark247, template199, [
       (EN.Certificate.SharedKeys.v35516, maskMove366), (EN.Certificate.SharedKeys.v36485,
       maskMove728)]⟩,
     ⟨(blockIndex 70), (blockIndex 248), mark70, mark248, template199, [
       (EN.Certificate.SharedKeys.v35517, maskMove367), (EN.Certificate.SharedKeys.v36486,
       maskMove729)]⟩,
     ⟨(blockIndex 70), (blockIndex 249), mark70, mark249, template199, [
       (EN.Certificate.SharedKeys.v35502, maskMove366), (EN.Certificate.SharedKeys.v36460,
       maskMove728)]⟩,
     ⟨(blockIndex 70), (blockIndex 250), mark70, mark250, template199, [
       (EN.Certificate.SharedKeys.v35528, maskMove366), (EN.Certificate.SharedKeys.v36505,
       maskMove728)]⟩,
     ⟨(blockIndex 70), (blockIndex 251), mark70, mark251, template199, [
       (EN.Certificate.SharedKeys.v35529, maskMove366), (EN.Certificate.SharedKeys.v36506,
       maskMove728)]⟩,
     ⟨(blockIndex 70), (blockIndex 252), mark70, mark252, template200, [
       (EN.Certificate.SharedKeys.v35590, maskMove369), (EN.Certificate.SharedKeys.v36608,
       maskMove730)]⟩,
     ⟨(blockIndex 70), (blockIndex 253), mark70, mark253, template200, [
       (EN.Certificate.SharedKeys.v35596, maskMove369), (EN.Certificate.SharedKeys.v36614,
       maskMove730)]⟩,
     ⟨(blockIndex 70), (blockIndex 254), mark70, mark254, template200, [
       (EN.Certificate.SharedKeys.v35597, maskMove369), (EN.Certificate.SharedKeys.v36615,
       maskMove730)]⟩,
     ⟨(blockIndex 70), (blockIndex 255), mark70, mark255, template200, [
       (EN.Certificate.SharedKeys.v35582, maskMove369), (EN.Certificate.SharedKeys.v36590,
       maskMove730)]⟩,
     ⟨(blockIndex 70), (blockIndex 256), mark70, mark256, template200, [
       (EN.Certificate.SharedKeys.v35593, maskMove371), (EN.Certificate.SharedKeys.v36610,
       maskMove731)]⟩,
     ⟨(blockIndex 70), (blockIndex 257), mark70, mark257, template200, [
       (EN.Certificate.SharedKeys.v35598, maskMove369), (EN.Certificate.SharedKeys.v36616,
       maskMove730)]⟩,
     ⟨(blockIndex 70), (blockIndex 258), mark70, mark258, template200, [
       (EN.Certificate.SharedKeys.v35599, maskMove369), (EN.Certificate.SharedKeys.v36617,
       maskMove730)]⟩,
     ⟨(blockIndex 70), (blockIndex 259), mark70, mark259, template200, [
       (EN.Certificate.SharedKeys.v35585, maskMove371), (EN.Certificate.SharedKeys.v36594,
       maskMove731)]⟩,
     ⟨(blockIndex 70), (blockIndex 260), mark70, mark260, template200, [
       (EN.Certificate.SharedKeys.v35600, maskMove369), (EN.Certificate.SharedKeys.v36619,
       maskMove730)]⟩,
     ⟨(blockIndex 70), (blockIndex 261), mark70, mark261, template200, [
       (EN.Certificate.SharedKeys.v35601, maskMove369), (EN.Certificate.SharedKeys.v36620,
       maskMove730)]⟩,
     ⟨(blockIndex 70), (blockIndex 262), mark70, mark262, template201, [
       (EN.Certificate.SharedKeys.v36387, maskMove403), (EN.Certificate.SharedKeys.v36681,
       maskMove779)]⟩,
     ⟨(blockIndex 70), (blockIndex 263), mark70, mark263, template201, [
       (EN.Certificate.SharedKeys.v36401, maskMove403), (EN.Certificate.SharedKeys.v36686,
       maskMove779)]⟩,
     ⟨(blockIndex 70), (blockIndex 264), mark70, mark264, template201, [
       (EN.Certificate.SharedKeys.v36402, maskMove403), (EN.Certificate.SharedKeys.v36687,
       maskMove779)]⟩,
     ⟨(blockIndex 70), (blockIndex 265), mark70, mark265, template201, [
       (EN.Certificate.SharedKeys.v36390, maskMove404), (EN.Certificate.SharedKeys.v36684,
       maskMove783)]⟩,
     ⟨(blockIndex 70), (blockIndex 266), mark70, mark266, template201, [
       (EN.Certificate.SharedKeys.v36403, maskMove403), (EN.Certificate.SharedKeys.v36688,
       maskMove779)]⟩,
     ⟨(blockIndex 70), (blockIndex 267), mark70, mark267, template201, [
       (EN.Certificate.SharedKeys.v36404, maskMove403), (EN.Certificate.SharedKeys.v36689,
       maskMove779)]⟩,
     ⟨(blockIndex 70), (blockIndex 268), mark70, mark268, template201, [
       (EN.Certificate.SharedKeys.v36405, maskMove403), (EN.Certificate.SharedKeys.v36684,
       maskMove784)]⟩,
     ⟨(blockIndex 70), (blockIndex 269), mark70, mark269, template201, [
       (EN.Certificate.SharedKeys.v36406, maskMove403), (EN.Certificate.SharedKeys.v36688,
       maskMove781)]⟩,
     ⟨(blockIndex 70), (blockIndex 270), mark70, mark270, template201, [
       (EN.Certificate.SharedKeys.v36407, maskMove403), (EN.Certificate.SharedKeys.v36689,
       maskMove781)]⟩,
     ⟨(blockIndex 70), (blockIndex 271), mark70, mark271, template202, [
       (EN.Certificate.SharedKeys.v36466, maskMove405), (EN.Certificate.SharedKeys.v36700,
       maskMove785)]⟩,
     ⟨(blockIndex 70), (blockIndex 272), mark70, mark272, template202, [
       (EN.Certificate.SharedKeys.v36481, maskMove405), (EN.Certificate.SharedKeys.v36708,
       maskMove785)]⟩,
     ⟨(blockIndex 70), (blockIndex 273), mark70, mark273, template202, [
       (EN.Certificate.SharedKeys.v36482, maskMove405), (EN.Certificate.SharedKeys.v36709,
       maskMove785)]⟩,
     ⟨(blockIndex 70), (blockIndex 274), mark70, mark274, template202, [
       (EN.Certificate.SharedKeys.v36457, maskMove405), (EN.Certificate.SharedKeys.v36694,
       maskMove785)]⟩,
     ⟨(blockIndex 70), (blockIndex 275), mark70, mark275, template202, [
       (EN.Certificate.SharedKeys.v36483, maskMove405), (EN.Certificate.SharedKeys.v36712,
       maskMove785)]⟩,
     ⟨(blockIndex 70), (blockIndex 276), mark70, mark276, template202, [
       (EN.Certificate.SharedKeys.v36485, maskMove405), (EN.Certificate.SharedKeys.v36713,
       maskMove785)]⟩] (by checked_rfl)

end Representatives3136

namespace Representatives3168


open EN.Certificate.ReplayGluingRows.Block333

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block333.Templates.Part0005

open EN.Certificate.ReplayFlagActions.Block333.Templates.Part0006

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 70), (blockIndex 277), mark70, mark277, template202, [
      (EN.Certificate.SharedKeys.v36486, maskMove405), (EN.Certificate.SharedKeys.v36714,
      maskMove785)]⟩,
     ⟨(blockIndex 70), (blockIndex 278), mark70, mark278, template202, [
       (EN.Certificate.SharedKeys.v36487, maskMove405), (EN.Certificate.SharedKeys.v36703,
       maskMove787)]⟩,
     ⟨(blockIndex 70), (blockIndex 279), mark70, mark279, template202, [
       (EN.Certificate.SharedKeys.v36488, maskMove405), (EN.Certificate.SharedKeys.v36710,
       maskMove785)]⟩,
     ⟨(blockIndex 70), (blockIndex 280), mark70, mark280, template202, [
       (EN.Certificate.SharedKeys.v36489, maskMove405), (EN.Certificate.SharedKeys.v36711,
       maskMove785)]⟩,
     ⟨(blockIndex 70), (blockIndex 281), mark70, mark281, template203, [
       (EN.Certificate.SharedKeys.v36493, maskMove418), (EN.Certificate.SharedKeys.v36718,
       maskMove797)]⟩,
     ⟨(blockIndex 70), (blockIndex 282), mark70, mark282, template203, [
       (EN.Certificate.SharedKeys.v36502, maskMove418), (EN.Certificate.SharedKeys.v36720,
       maskMove797)]⟩,
     ⟨(blockIndex 70), (blockIndex 283), mark70, mark283, template203, [
       (EN.Certificate.SharedKeys.v36503, maskMove418), (EN.Certificate.SharedKeys.v36721,
       maskMove797)]⟩,
     ⟨(blockIndex 70), (blockIndex 284), mark70, mark284, template203, [
       (EN.Certificate.SharedKeys.v36469, maskMove418), (EN.Certificate.SharedKeys.v36706,
       maskMove797)]⟩,
     ⟨(blockIndex 70), (blockIndex 285), mark70, mark285, template203, [
       (EN.Certificate.SharedKeys.v36485, maskMove418), (EN.Certificate.SharedKeys.v36713,
       maskMove797)]⟩,
     ⟨(blockIndex 70), (blockIndex 286), mark70, mark286, template203, [
       (EN.Certificate.SharedKeys.v36486, maskMove419), (EN.Certificate.SharedKeys.v36714,
       maskMove798)]⟩,
     ⟨(blockIndex 70), (blockIndex 287), mark70, mark287, template203, [
       (EN.Certificate.SharedKeys.v36460, maskMove418), (EN.Certificate.SharedKeys.v36696,
       maskMove797)]⟩,
     ⟨(blockIndex 70), (blockIndex 288), mark70, mark288, template203, [
       (EN.Certificate.SharedKeys.v36504, maskMove418), (EN.Certificate.SharedKeys.v36706,
       maskMove800)]⟩,
     ⟨(blockIndex 70), (blockIndex 289), mark70, mark289, template203, [
       (EN.Certificate.SharedKeys.v36505, maskMove418), (EN.Certificate.SharedKeys.v36713,
       maskMove800)]⟩,
     ⟨(blockIndex 70), (blockIndex 290), mark70, mark290, template203, [
       (EN.Certificate.SharedKeys.v36506, maskMove418), (EN.Certificate.SharedKeys.v36714,
       maskMove801)]⟩,
     ⟨(blockIndex 70), (blockIndex 291), mark70, mark291, template204, [
       (EN.Certificate.SharedKeys.v36600, maskMove420), (EN.Certificate.SharedKeys.v36748,
       maskMove803)]⟩,
     ⟨(blockIndex 70), (blockIndex 292), mark70, mark292, template204, [
       (EN.Certificate.SharedKeys.v36614, maskMove420), (EN.Certificate.SharedKeys.v36753,
       maskMove803)]⟩,
     ⟨(blockIndex 70), (blockIndex 293), mark70, mark293, template204, [
       (EN.Certificate.SharedKeys.v36615, maskMove420), (EN.Certificate.SharedKeys.v36754,
       maskMove803)]⟩,
     ⟨(blockIndex 70), (blockIndex 294), mark70, mark294, template204, [
       (EN.Certificate.SharedKeys.v36590, maskMove420), (EN.Certificate.SharedKeys.v36729,
       maskMove803)]⟩,
     ⟨(blockIndex 70), (blockIndex 295), mark70, mark295, template204, [
       (EN.Certificate.SharedKeys.v36603, maskMove421), (EN.Certificate.SharedKeys.v36751,
       maskMove806)]⟩,
     ⟨(blockIndex 70), (blockIndex 296), mark70, mark296, template204, [
       (EN.Certificate.SharedKeys.v36616, maskMove420), (EN.Certificate.SharedKeys.v36755,
       maskMove803)]⟩,
     ⟨(blockIndex 70), (blockIndex 297), mark70, mark297, template204, [
       (EN.Certificate.SharedKeys.v36617, maskMove420), (EN.Certificate.SharedKeys.v36756,
       maskMove803)]⟩,
     ⟨(blockIndex 70), (blockIndex 298), mark70, mark298, template204, [
       (EN.Certificate.SharedKeys.v36594, maskMove421), (EN.Certificate.SharedKeys.v36731,
       maskMove806)]⟩,
     ⟨(blockIndex 70), (blockIndex 299), mark70, mark299, template204, [
       (EN.Certificate.SharedKeys.v36618, maskMove420), (EN.Certificate.SharedKeys.v36738,
       maskMove803)]⟩,
     ⟨(blockIndex 70), (blockIndex 300), mark70, mark300, template204, [
       (EN.Certificate.SharedKeys.v36619, maskMove420), (EN.Certificate.SharedKeys.v36743,
       maskMove803)]⟩,
     ⟨(blockIndex 70), (blockIndex 301), mark70, mark301, template204, [
       (EN.Certificate.SharedKeys.v36620, maskMove420), (EN.Certificate.SharedKeys.v36744,
       maskMove804)]⟩,
     ⟨(blockIndex 72), (blockIndex 72), mark72, mark72, template191, [
       (EN.Certificate.SharedKeys.v20765, maskMove184), (EN.Certificate.SharedKeys.v24099,
       maskMove548)]⟩,
     ⟨(blockIndex 72), (blockIndex 76), mark72, mark76, template191, [
       (EN.Certificate.SharedKeys.v20768, maskMove184), (EN.Certificate.SharedKeys.v24102,
       maskMove547)]⟩,
     ⟨(blockIndex 72), (blockIndex 77), mark72, mark77, template191, [
       (EN.Certificate.SharedKeys.v20771, maskMove184), (EN.Certificate.SharedKeys.v24105,
       maskMove545)]⟩,
     ⟨(blockIndex 72), (blockIndex 110), mark72, mark110, template192, [
       (EN.Certificate.SharedKeys.v25587, maskMove223), (EN.Certificate.SharedKeys.v30237,
       maskMove577)]⟩,
     ⟨(blockIndex 72), (blockIndex 114), mark72, mark114, template192, [
       (EN.Certificate.SharedKeys.v25591, maskMove223), (EN.Certificate.SharedKeys.v30242,
       maskMove577)]⟩,
     ⟨(blockIndex 72), (blockIndex 115), mark72, mark115, template192, [
       (EN.Certificate.SharedKeys.v25595, maskMove222), (EN.Certificate.SharedKeys.v30248,
       maskMove577)]⟩,
     ⟨(blockIndex 72), (blockIndex 116), mark72, mark116, template193, [
       (EN.Certificate.SharedKeys.v29906, maskMove250), (EN.Certificate.SharedKeys.v34392,
       maskMove609)]⟩] (by checked_rfl)

end Representatives3168

end EN.Certificate.ReplayFlagActions.Block333
end

section
namespace EN.Certificate.ReplayFlagActions.Block333

namespace Representatives3200


open EN.Certificate.ReplayGluingRows.Block333

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block333.Templates.Part0006

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 72), (blockIndex 117), mark72, mark117, template193, [
      (EN.Certificate.SharedKeys.v29916, maskMove250), (EN.Certificate.SharedKeys.v34393,
      maskMove610)]⟩,
     ⟨(blockIndex 72), (blockIndex 118), mark72, mark118, template193, [
       (EN.Certificate.SharedKeys.v29925, maskMove250), (EN.Certificate.SharedKeys.v34394,
       maskMove610)]⟩,
     ⟨(blockIndex 72), (blockIndex 119), mark72, mark119, template193, [
       (EN.Certificate.SharedKeys.v29910, maskMove251), (EN.Certificate.SharedKeys.v34396,
       maskMove610)]⟩,
     ⟨(blockIndex 72), (blockIndex 120), mark72, mark120, template193, [
       (EN.Certificate.SharedKeys.v29919, maskMove251), (EN.Certificate.SharedKeys.v34397,
       maskMove610)]⟩,
     ⟨(blockIndex 72), (blockIndex 121), mark72, mark121, template193, [
       (EN.Certificate.SharedKeys.v29927, maskMove250), (EN.Certificate.SharedKeys.v34398,
       maskMove610)]⟩,
     ⟨(blockIndex 72), (blockIndex 122), mark72, mark122, template193, [
       (EN.Certificate.SharedKeys.v29928, maskMove250), (EN.Certificate.SharedKeys.v34400,
       maskMove610)]⟩,
     ⟨(blockIndex 72), (blockIndex 123), mark72, mark123, template193, [
       (EN.Certificate.SharedKeys.v29930, maskMove250), (EN.Certificate.SharedKeys.v34401,
       maskMove610)]⟩,
     ⟨(blockIndex 72), (blockIndex 124), mark72, mark124, template194, [
       (EN.Certificate.SharedKeys.v30070, maskMove252), (EN.Certificate.SharedKeys.v34471,
       maskMove612)]⟩,
     ⟨(blockIndex 72), (blockIndex 125), mark72, mark125, template194, [
       (EN.Certificate.SharedKeys.v30091, maskMove252), (EN.Certificate.SharedKeys.v34472,
       maskMove613)]⟩,
     ⟨(blockIndex 72), (blockIndex 126), mark72, mark126, template194, [
       (EN.Certificate.SharedKeys.v30101, maskMove252), (EN.Certificate.SharedKeys.v34473,
       maskMove613)]⟩,
     ⟨(blockIndex 72), (blockIndex 127), mark72, mark127, template194, [
       (EN.Certificate.SharedKeys.v30081, maskMove252), (EN.Certificate.SharedKeys.v34461,
       maskMove613)]⟩,
     ⟨(blockIndex 72), (blockIndex 128), mark72, mark128, template194, [
       (EN.Certificate.SharedKeys.v30102, maskMove252), (EN.Certificate.SharedKeys.v34475,
       maskMove613)]⟩,
     ⟨(blockIndex 72), (blockIndex 129), mark72, mark129, template194, [
       (EN.Certificate.SharedKeys.v30103, maskMove252), (EN.Certificate.SharedKeys.v34476,
       maskMove613)]⟩,
     ⟨(blockIndex 72), (blockIndex 130), mark72, mark130, template194, [
       (EN.Certificate.SharedKeys.v30105, maskMove252), (EN.Certificate.SharedKeys.v34477,
       maskMove613)]⟩,
     ⟨(blockIndex 72), (blockIndex 131), mark72, mark131, template194, [
       (EN.Certificate.SharedKeys.v30106, maskMove252), (EN.Certificate.SharedKeys.v34479,
       maskMove613)]⟩,
     ⟨(blockIndex 72), (blockIndex 132), mark72, mark132, template194, [
       (EN.Certificate.SharedKeys.v30108, maskMove252), (EN.Certificate.SharedKeys.v34480,
       maskMove613)]⟩,
     ⟨(blockIndex 72), (blockIndex 133), mark72, mark133, template195, [
       (EN.Certificate.SharedKeys.v30119, maskMove258), (EN.Certificate.SharedKeys.v34498,
       maskMove619)]⟩,
     ⟨(blockIndex 72), (blockIndex 134), mark72, mark134, template195, [
       (EN.Certificate.SharedKeys.v30125, maskMove258), (EN.Certificate.SharedKeys.v34499,
       maskMove620)]⟩,
     ⟨(blockIndex 72), (blockIndex 135), mark72, mark135, template195, [
       (EN.Certificate.SharedKeys.v30131, maskMove258), (EN.Certificate.SharedKeys.v34500,
       maskMove620)]⟩,
     ⟨(blockIndex 72), (blockIndex 136), mark72, mark136, template195, [
       (EN.Certificate.SharedKeys.v30074, maskMove258), (EN.Certificate.SharedKeys.v34475,
       maskMove619)]⟩,
     ⟨(blockIndex 72), (blockIndex 137), mark72, mark137, template195, [
       (EN.Certificate.SharedKeys.v30095, maskMove258), (EN.Certificate.SharedKeys.v34484,
       maskMove620)]⟩,
     ⟨(blockIndex 72), (blockIndex 138), mark72, mark138, template195, [
       (EN.Certificate.SharedKeys.v30112, maskMove258), (EN.Certificate.SharedKeys.v34491,
       maskMove620)]⟩,
     ⟨(blockIndex 72), (blockIndex 139), mark72, mark139, template195, [
       (EN.Certificate.SharedKeys.v30085, maskMove258), (EN.Certificate.SharedKeys.v34464,
       maskMove620)]⟩,
     ⟨(blockIndex 72), (blockIndex 140), mark72, mark140, template195, [
       (EN.Certificate.SharedKeys.v30132, maskMove258), (EN.Certificate.SharedKeys.v34502,
       maskMove620)]⟩,
     ⟨(blockIndex 72), (blockIndex 141), mark72, mark141, template195, [
       (EN.Certificate.SharedKeys.v30134, maskMove258), (EN.Certificate.SharedKeys.v34503,
       maskMove620)]⟩,
     ⟨(blockIndex 72), (blockIndex 142), mark72, mark142, template196, [
       (EN.Certificate.SharedKeys.v30239, maskMove259), (EN.Certificate.SharedKeys.v34605,
       maskMove621)]⟩,
     ⟨(blockIndex 72), (blockIndex 143), mark72, mark143, template196, [
       (EN.Certificate.SharedKeys.v30250, maskMove259), (EN.Certificate.SharedKeys.v34606,
       maskMove622)]⟩,
     ⟨(blockIndex 72), (blockIndex 144), mark72, mark144, template196, [
       (EN.Certificate.SharedKeys.v30251, maskMove260), (EN.Certificate.SharedKeys.v34607,
       maskMove622)]⟩,
     ⟨(blockIndex 72), (blockIndex 145), mark72, mark145, template196, [
       (EN.Certificate.SharedKeys.v30238, maskMove260), (EN.Certificate.SharedKeys.v34594,
       maskMove622)]⟩,
     ⟨(blockIndex 72), (blockIndex 146), mark72, mark146, template196, [
       (EN.Certificate.SharedKeys.v30244, maskMove261), (EN.Certificate.SharedKeys.v34609,
       maskMove622)]⟩,
     ⟨(blockIndex 72), (blockIndex 147), mark72, mark147, template196, [
       (EN.Certificate.SharedKeys.v30253, maskMove260), (EN.Certificate.SharedKeys.v34610,
       maskMove622)]⟩,
     ⟨(blockIndex 72), (blockIndex 148), mark72, mark148, template196, [
       (EN.Certificate.SharedKeys.v30254, maskMove260), (EN.Certificate.SharedKeys.v34611,
       maskMove622)]⟩] (by checked_rfl)

end Representatives3200

namespace Representatives3232


open EN.Certificate.ReplayGluingRows.Block333

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block333.Templates.Part0006

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 72), (blockIndex 149), mark72, mark149, template196, [
      (EN.Certificate.SharedKeys.v30243, maskMove262), (EN.Certificate.SharedKeys.v34598,
      maskMove624)]⟩,
     ⟨(blockIndex 72), (blockIndex 150), mark72, mark150, template196, [
       (EN.Certificate.SharedKeys.v30255, maskMove260), (EN.Certificate.SharedKeys.v34613,
       maskMove622)]⟩,
     ⟨(blockIndex 72), (blockIndex 151), mark72, mark151, template196, [
       (EN.Certificate.SharedKeys.v30256, maskMove260), (EN.Certificate.SharedKeys.v34614,
       maskMove622)]⟩,
     ⟨(blockIndex 72), (blockIndex 226), mark72, mark226, template197, [
       (EN.Certificate.SharedKeys.v35456, maskMove353), (EN.Certificate.SharedKeys.v36386,
       maskMove715)]⟩,
     ⟨(blockIndex 72), (blockIndex 227), mark72, mark227, template197, [
       (EN.Certificate.SharedKeys.v35457, maskMove354), (EN.Certificate.SharedKeys.v36387,
       maskMove715)]⟩,
     ⟨(blockIndex 72), (blockIndex 229), mark72, mark229, template197, [
       (EN.Certificate.SharedKeys.v35459, maskMove354), (EN.Certificate.SharedKeys.v36389,
       maskMove715)]⟩,
     ⟨(blockIndex 72), (blockIndex 230), mark72, mark230, template197, [
       (EN.Certificate.SharedKeys.v35460, maskMove354), (EN.Certificate.SharedKeys.v36390,
       maskMove715)]⟩,
     ⟨(blockIndex 72), (blockIndex 232), mark72, mark232, template197, [
       (EN.Certificate.SharedKeys.v35461, maskMove354), (EN.Certificate.SharedKeys.v36392,
       maskMove715)]⟩,
     ⟨(blockIndex 72), (blockIndex 234), mark72, mark234, template198, [
       (EN.Certificate.SharedKeys.v35506, maskMove356), (EN.Certificate.SharedKeys.v36465,
       maskMove717)]⟩,
     ⟨(blockIndex 72), (blockIndex 235), mark72, mark235, template198, [
       (EN.Certificate.SharedKeys.v35507, maskMove357), (EN.Certificate.SharedKeys.v36466,
       maskMove717)]⟩,
     ⟨(blockIndex 72), (blockIndex 237), mark72, mark237, template198, [
       (EN.Certificate.SharedKeys.v35499, maskMove357), (EN.Certificate.SharedKeys.v36455,
       maskMove717)]⟩,
     ⟨(blockIndex 72), (blockIndex 238), mark72, mark238, template198, [
       (EN.Certificate.SharedKeys.v35509, maskMove357), (EN.Certificate.SharedKeys.v36468,
       maskMove717)]⟩,
     ⟨(blockIndex 72), (blockIndex 239), mark72, mark239, template198, [
       (EN.Certificate.SharedKeys.v35510, maskMove357), (EN.Certificate.SharedKeys.v36469,
       maskMove717)]⟩,
     ⟨(blockIndex 72), (blockIndex 241), mark72, mark241, template198, [
       (EN.Certificate.SharedKeys.v35511, maskMove357), (EN.Certificate.SharedKeys.v36471,
       maskMove717)]⟩,
     ⟨(blockIndex 72), (blockIndex 243), mark72, mark243, template199, [
       (EN.Certificate.SharedKeys.v35522, maskMove366), (EN.Certificate.SharedKeys.v36492,
       maskMove728)]⟩,
     ⟨(blockIndex 72), (blockIndex 244), mark72, mark244, template199, [
       (EN.Certificate.SharedKeys.v35523, maskMove368), (EN.Certificate.SharedKeys.v36493,
       maskMove728)]⟩,
     ⟨(blockIndex 72), (blockIndex 246), mark72, mark246, template199, [
       (EN.Certificate.SharedKeys.v35509, maskMove366), (EN.Certificate.SharedKeys.v36475,
       maskMove728)]⟩,
     ⟨(blockIndex 72), (blockIndex 247), mark72, mark247, template199, [
       (EN.Certificate.SharedKeys.v35515, maskMove368), (EN.Certificate.SharedKeys.v36483,
       maskMove728)]⟩,
     ⟨(blockIndex 72), (blockIndex 249), mark72, mark249, template199, [
       (EN.Certificate.SharedKeys.v35501, maskMove368), (EN.Certificate.SharedKeys.v36458,
       maskMove728)]⟩,
     ⟨(blockIndex 72), (blockIndex 250), mark72, mark250, template199, [
       (EN.Certificate.SharedKeys.v35524, maskMove368), (EN.Certificate.SharedKeys.v36495,
       maskMove728)]⟩,
     ⟨(blockIndex 72), (blockIndex 252), mark72, mark252, template200, [
       (EN.Certificate.SharedKeys.v35589, maskMove369), (EN.Certificate.SharedKeys.v36599,
       maskMove730)]⟩,
     ⟨(blockIndex 72), (blockIndex 253), mark72, mark253, template200, [
       (EN.Certificate.SharedKeys.v35590, maskMove370), (EN.Certificate.SharedKeys.v36600,
       maskMove730)]⟩,
     ⟨(blockIndex 72), (blockIndex 255), mark72, mark255, template200, [
       (EN.Certificate.SharedKeys.v35581, maskMove370), (EN.Certificate.SharedKeys.v36588,
       maskMove730)]⟩,
     ⟨(blockIndex 72), (blockIndex 256), mark72, mark256, template200, [
       (EN.Certificate.SharedKeys.v35592, maskMove370), (EN.Certificate.SharedKeys.v36602,
       maskMove730)]⟩,
     ⟨(blockIndex 72), (blockIndex 257), mark72, mark257, template200, [
       (EN.Certificate.SharedKeys.v35593, maskMove370), (EN.Certificate.SharedKeys.v36603,
       maskMove730)]⟩,
     ⟨(blockIndex 72), (blockIndex 259), mark72, mark259, template200, [
       (EN.Certificate.SharedKeys.v35584, maskMove372), (EN.Certificate.SharedKeys.v36592,
       maskMove731)]⟩,
     ⟨(blockIndex 72), (blockIndex 260), mark72, mark260, template200, [
       (EN.Certificate.SharedKeys.v35594, maskMove370), (EN.Certificate.SharedKeys.v36605,
       maskMove730)]⟩,
     ⟨(blockIndex 72), (blockIndex 262), mark72, mark262, template201, [
       (EN.Certificate.SharedKeys.v36386, maskMove403), (EN.Certificate.SharedKeys.v36680,
       maskMove779)]⟩,
     ⟨(blockIndex 72), (blockIndex 263), mark72, mark263, template201, [
       (EN.Certificate.SharedKeys.v36395, maskMove403), (EN.Certificate.SharedKeys.v36681,
       maskMove780)]⟩,
     ⟨(blockIndex 72), (blockIndex 265), mark72, mark265, template201, [
       (EN.Certificate.SharedKeys.v36389, maskMove404), (EN.Certificate.SharedKeys.v36683,
       maskMove780)]⟩,
     ⟨(blockIndex 72), (blockIndex 266), mark72, mark266, template201, [
       (EN.Certificate.SharedKeys.v36397, maskMove403), (EN.Certificate.SharedKeys.v36684,
       maskMove780)]⟩,
     ⟨(blockIndex 72), (blockIndex 268), mark72, mark268, template201, [
       (EN.Certificate.SharedKeys.v36398, maskMove403), (EN.Certificate.SharedKeys.v36683,
       maskMove782)]⟩] (by checked_rfl)

end Representatives3232

end EN.Certificate.ReplayFlagActions.Block333
end

section
namespace EN.Certificate.ReplayFlagActions.Block333

namespace Representatives3264


open EN.Certificate.ReplayGluingRows.Block333

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block333.Templates.Part0005

open EN.Certificate.ReplayFlagActions.Block333.Templates.Part0006

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 72), (blockIndex 269), mark72, mark269, template201, [
      (EN.Certificate.SharedKeys.v36399, maskMove403), (EN.Certificate.SharedKeys.v36684,
      maskMove782)]⟩,
     ⟨(blockIndex 72), (blockIndex 271), mark72, mark271, template202, [
       (EN.Certificate.SharedKeys.v36465, maskMove405), (EN.Certificate.SharedKeys.v36699,
       maskMove785)]⟩,
     ⟨(blockIndex 72), (blockIndex 272), mark72, mark272, template202, [
       (EN.Certificate.SharedKeys.v36474, maskMove405), (EN.Certificate.SharedKeys.v36700,
       maskMove786)]⟩,
     ⟨(blockIndex 72), (blockIndex 274), mark72, mark274, template202, [
       (EN.Certificate.SharedKeys.v36456, maskMove405), (EN.Certificate.SharedKeys.v36693,
       maskMove786)]⟩,
     ⟨(blockIndex 72), (blockIndex 275), mark72, mark275, template202, [
       (EN.Certificate.SharedKeys.v36475, maskMove405), (EN.Certificate.SharedKeys.v36705,
       maskMove786)]⟩,
     ⟨(blockIndex 72), (blockIndex 276), mark72, mark276, template202, [
       (EN.Certificate.SharedKeys.v36477, maskMove405), (EN.Certificate.SharedKeys.v36706,
       maskMove786)]⟩,
     ⟨(blockIndex 72), (blockIndex 278), mark72, mark278, template202, [
       (EN.Certificate.SharedKeys.v36478, maskMove405), (EN.Certificate.SharedKeys.v36702,
       maskMove786)]⟩,
     ⟨(blockIndex 72), (blockIndex 279), mark72, mark279, template202, [
       (EN.Certificate.SharedKeys.v36479, maskMove405), (EN.Certificate.SharedKeys.v36703,
       maskMove786)]⟩,
     ⟨(blockIndex 72), (blockIndex 281), mark72, mark281, template203, [
       (EN.Certificate.SharedKeys.v36492, maskMove418), (EN.Certificate.SharedKeys.v36717,
       maskMove797)]⟩,
     ⟨(blockIndex 72), (blockIndex 282), mark72, mark282, template203, [
       (EN.Certificate.SharedKeys.v36498, maskMove418), (EN.Certificate.SharedKeys.v36718,
       maskMove799)]⟩,
     ⟨(blockIndex 72), (blockIndex 284), mark72, mark284, template203, [
       (EN.Certificate.SharedKeys.v36468, maskMove418), (EN.Certificate.SharedKeys.v36705,
       maskMove797)]⟩,
     ⟨(blockIndex 72), (blockIndex 285), mark72, mark285, template203, [
       (EN.Certificate.SharedKeys.v36484, maskMove418), (EN.Certificate.SharedKeys.v36712,
       maskMove799)]⟩,
     ⟨(blockIndex 72), (blockIndex 287), mark72, mark287, template203, [
       (EN.Certificate.SharedKeys.v36459, maskMove418), (EN.Certificate.SharedKeys.v36695,
       maskMove799)]⟩,
     ⟨(blockIndex 72), (blockIndex 288), mark72, mark288, template203, [
       (EN.Certificate.SharedKeys.v36499, maskMove418), (EN.Certificate.SharedKeys.v36705,
       maskMove800)]⟩,
     ⟨(blockIndex 72), (blockIndex 289), mark72, mark289, template203, [
       (EN.Certificate.SharedKeys.v36500, maskMove418), (EN.Certificate.SharedKeys.v36712,
       maskMove802)]⟩,
     ⟨(blockIndex 72), (blockIndex 291), mark72, mark291, template204, [
       (EN.Certificate.SharedKeys.v36599, maskMove420), (EN.Certificate.SharedKeys.v36747,
       maskMove803)]⟩,
     ⟨(blockIndex 72), (blockIndex 292), mark72, mark292, template204, [
       (EN.Certificate.SharedKeys.v36608, maskMove420), (EN.Certificate.SharedKeys.v36748,
       maskMove805)]⟩,
     ⟨(blockIndex 72), (blockIndex 294), mark72, mark294, template204, [
       (EN.Certificate.SharedKeys.v36589, maskMove420), (EN.Certificate.SharedKeys.v36728,
       maskMove805)]⟩,
     ⟨(blockIndex 72), (blockIndex 295), mark72, mark295, template204, [
       (EN.Certificate.SharedKeys.v36602, maskMove421), (EN.Certificate.SharedKeys.v36750,
       maskMove805)]⟩,
     ⟨(blockIndex 72), (blockIndex 296), mark72, mark296, template204, [
       (EN.Certificate.SharedKeys.v36610, maskMove420), (EN.Certificate.SharedKeys.v36751,
       maskMove805)]⟩,
     ⟨(blockIndex 72), (blockIndex 298), mark72, mark298, template204, [
       (EN.Certificate.SharedKeys.v36593, maskMove421), (EN.Certificate.SharedKeys.v36730,
       maskMove807)]⟩,
     ⟨(blockIndex 72), (blockIndex 299), mark72, mark299, template204, [
       (EN.Certificate.SharedKeys.v36611, maskMove420), (EN.Certificate.SharedKeys.v36737,
       maskMove803)]⟩,
     ⟨(blockIndex 72), (blockIndex 300), mark72, mark300, template204, [
       (EN.Certificate.SharedKeys.v36612, maskMove420), (EN.Certificate.SharedKeys.v36742,
       maskMove805)]⟩,
     ⟨(blockIndex 77), (blockIndex 77), mark77, mark77, template191, [
       (EN.Certificate.SharedKeys.v20778, maskMove184), (EN.Certificate.SharedKeys.v24112,
       maskMove543)]⟩,
     ⟨(blockIndex 77), (blockIndex 115), mark77, mark115, template192, [
       (EN.Certificate.SharedKeys.v25600, maskMove221), (EN.Certificate.SharedKeys.v30265,
       maskMove577)]⟩,
     ⟨(blockIndex 77), (blockIndex 116), mark77, mark116, template193, [
       (EN.Certificate.SharedKeys.v29913, maskMove250), (EN.Certificate.SharedKeys.v34402,
       maskMove609)]⟩,
     ⟨(blockIndex 77), (blockIndex 117), mark77, mark117, template193, [
       (EN.Certificate.SharedKeys.v29922, maskMove250), (EN.Certificate.SharedKeys.v34409,
       maskMove609)]⟩,
     ⟨(blockIndex 77), (blockIndex 118), mark77, mark118, template193, [
       (EN.Certificate.SharedKeys.v29934, maskMove250), (EN.Certificate.SharedKeys.v34414,
       maskMove609)]⟩,
     ⟨(blockIndex 77), (blockIndex 122), mark77, mark122, template193, [
       (EN.Certificate.SharedKeys.v29937, maskMove250), (EN.Certificate.SharedKeys.v34418,
       maskMove609)]⟩,
     ⟨(blockIndex 77), (blockIndex 123), mark77, mark123, template193, [
       (EN.Certificate.SharedKeys.v29940, maskMove250), (EN.Certificate.SharedKeys.v34420,
       maskMove609)]⟩,
     ⟨(blockIndex 77), (blockIndex 124), mark77, mark124, template194, [
       (EN.Certificate.SharedKeys.v30077, maskMove252), (EN.Certificate.SharedKeys.v34481,
       maskMove612)]⟩,
     ⟨(blockIndex 77), (blockIndex 125), mark77, mark125, template194, [
       (EN.Certificate.SharedKeys.v30098, maskMove252), (EN.Certificate.SharedKeys.v34489,
       maskMove612)]⟩] (by checked_rfl)

end Representatives3264

namespace Representatives3296


open EN.Certificate.ReplayGluingRows.Block333

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block333.Templates.Part0006

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 77), (blockIndex 126), mark77, mark126, template194, [
      (EN.Certificate.SharedKeys.v30115, maskMove252), (EN.Certificate.SharedKeys.v34496,
      maskMove612)]⟩,
     ⟨(blockIndex 77), (blockIndex 127), mark77, mark127, template194, [
       (EN.Certificate.SharedKeys.v30088, maskMove252), (EN.Certificate.SharedKeys.v34469,
       maskMove612)]⟩,
     ⟨(blockIndex 77), (blockIndex 128), mark77, mark128, template194, [
       (EN.Certificate.SharedKeys.v30122, maskMove252), (EN.Certificate.SharedKeys.v34504,
       maskMove612)]⟩,
     ⟨(blockIndex 77), (blockIndex 129), mark77, mark129, template194, [
       (EN.Certificate.SharedKeys.v30128, maskMove252), (EN.Certificate.SharedKeys.v34509,
       maskMove612)]⟩,
     ⟨(blockIndex 77), (blockIndex 130), mark77, mark130, template194, [
       (EN.Certificate.SharedKeys.v30137, maskMove252), (EN.Certificate.SharedKeys.v34513,
       maskMove612)]⟩,
     ⟨(blockIndex 77), (blockIndex 131), mark77, mark131, template194, [
       (EN.Certificate.SharedKeys.v30140, maskMove252), (EN.Certificate.SharedKeys.v34517,
       maskMove612)]⟩,
     ⟨(blockIndex 77), (blockIndex 132), mark77, mark132, template194, [
       (EN.Certificate.SharedKeys.v30143, maskMove252), (EN.Certificate.SharedKeys.v34519,
       maskMove612)]⟩,
     ⟨(blockIndex 77), (blockIndex 142), mark77, mark142, template196, [
       (EN.Certificate.SharedKeys.v30247, maskMove259), (EN.Certificate.SharedKeys.v34615,
       maskMove621)]⟩,
     ⟨(blockIndex 77), (blockIndex 143), mark77, mark143, template196, [
       (EN.Certificate.SharedKeys.v30256, maskMove259), (EN.Certificate.SharedKeys.v34622,
       maskMove621)]⟩,
     ⟨(blockIndex 77), (blockIndex 144), mark77, mark144, template196, [
       (EN.Certificate.SharedKeys.v30261, maskMove259), (EN.Certificate.SharedKeys.v34627,
       maskMove621)]⟩,
     ⟨(blockIndex 77), (blockIndex 145), mark77, mark145, template196, [
       (EN.Certificate.SharedKeys.v30248, maskMove260), (EN.Certificate.SharedKeys.v34603,
       maskMove621)]⟩,
     ⟨(blockIndex 77), (blockIndex 150), mark77, mark150, template196, [
       (EN.Certificate.SharedKeys.v30263, maskMove259), (EN.Certificate.SharedKeys.v34631,
       maskMove621)]⟩,
     ⟨(blockIndex 77), (blockIndex 151), mark77, mark151, template196, [
       (EN.Certificate.SharedKeys.v30265, maskMove259), (EN.Certificate.SharedKeys.v34633,
       maskMove621)]⟩,
     ⟨(blockIndex 77), (blockIndex 226), mark77, mark226, template197, [
       (EN.Certificate.SharedKeys.v35462, maskMove353), (EN.Certificate.SharedKeys.v36400,
       maskMove715)]⟩,
     ⟨(blockIndex 77), (blockIndex 227), mark77, mark227, template197, [
       (EN.Certificate.SharedKeys.v35469, maskMove353), (EN.Certificate.SharedKeys.v36408,
       maskMove715)]⟩,
     ⟨(blockIndex 77), (blockIndex 232), mark77, mark232, template197, [
       (EN.Certificate.SharedKeys.v35472, maskMove353), (EN.Certificate.SharedKeys.v36414,
       maskMove715)]⟩,
     ⟨(blockIndex 77), (blockIndex 234), mark77, mark234, template198, [
       (EN.Certificate.SharedKeys.v35512, maskMove356), (EN.Certificate.SharedKeys.v36480,
       maskMove717)]⟩,
     ⟨(blockIndex 77), (blockIndex 235), mark77, mark235, template198, [
       (EN.Certificate.SharedKeys.v35520, maskMove356), (EN.Certificate.SharedKeys.v36490,
       maskMove717)]⟩,
     ⟨(blockIndex 77), (blockIndex 237), mark77, mark237, template198, [
       (EN.Certificate.SharedKeys.v35504, maskMove356), (EN.Certificate.SharedKeys.v36463,
       maskMove717)]⟩,
     ⟨(blockIndex 77), (blockIndex 238), mark77, mark238, template198, [
       (EN.Certificate.SharedKeys.v35525, maskMove356), (EN.Certificate.SharedKeys.v36501,
       maskMove717)]⟩,
     ⟨(blockIndex 77), (blockIndex 239), mark77, mark239, template198, [
       (EN.Certificate.SharedKeys.v35530, maskMove356), (EN.Certificate.SharedKeys.v36507,
       maskMove717)]⟩,
     ⟨(blockIndex 77), (blockIndex 241), mark77, mark241, template198, [
       (EN.Certificate.SharedKeys.v35533, maskMove356), (EN.Certificate.SharedKeys.v36513,
       maskMove717)]⟩,
     ⟨(blockIndex 77), (blockIndex 252), mark77, mark252, template200, [
       (EN.Certificate.SharedKeys.v35595, maskMove369), (EN.Certificate.SharedKeys.v36613,
       maskMove730)]⟩,
     ⟨(blockIndex 77), (blockIndex 253), mark77, mark253, template200, [
       (EN.Certificate.SharedKeys.v35602, maskMove369), (EN.Certificate.SharedKeys.v36621,
       maskMove730)]⟩,
     ⟨(blockIndex 77), (blockIndex 255), mark77, mark255, template200, [
       (EN.Certificate.SharedKeys.v35587, maskMove369), (EN.Certificate.SharedKeys.v36597,
       maskMove730)]⟩,
     ⟨(blockIndex 77), (blockIndex 260), mark77, mark260, template200, [
       (EN.Certificate.SharedKeys.v35605, maskMove369), (EN.Certificate.SharedKeys.v36627,
       maskMove730)]⟩,
     ⟨(blockIndex 77), (blockIndex 262), mark77, mark262, template201, [
       (EN.Certificate.SharedKeys.v36393, maskMove403), (EN.Certificate.SharedKeys.v36685,
       maskMove779)]⟩,
     ⟨(blockIndex 77), (blockIndex 263), mark77, mark263, template201, [
       (EN.Certificate.SharedKeys.v36408, maskMove403), (EN.Certificate.SharedKeys.v36690,
       maskMove779)]⟩,
     ⟨(blockIndex 77), (blockIndex 268), mark77, mark268, template201, [
       (EN.Certificate.SharedKeys.v36411, maskMove403), (EN.Certificate.SharedKeys.v36685,
       maskMove784)]⟩,
     ⟨(blockIndex 77), (blockIndex 269), mark77, mark269, template201, [
       (EN.Certificate.SharedKeys.v36414, maskMove403), (EN.Certificate.SharedKeys.v36690,
       maskMove784)]⟩,
     ⟨(blockIndex 77), (blockIndex 271), mark77, mark271, template202, [
       (EN.Certificate.SharedKeys.v36472, maskMove405), (EN.Certificate.SharedKeys.v36707,
       maskMove785)]⟩,
     ⟨(blockIndex 77), (blockIndex 272), mark77, mark272, template202, [
       (EN.Certificate.SharedKeys.v36490, maskMove405), (EN.Certificate.SharedKeys.v36715,
       maskMove785)]⟩] (by checked_rfl)

end Representatives3296

end EN.Certificate.ReplayFlagActions.Block333
end

section
namespace EN.Certificate.ReplayFlagActions.Block333

namespace Representatives3328


open EN.Certificate.ReplayGluingRows.Block333

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block333.Templates.Part0006

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 77), (blockIndex 274), mark77, mark274, template202, [
      (EN.Certificate.SharedKeys.v36463, maskMove405), (EN.Certificate.SharedKeys.v36697,
      maskMove785)]⟩,
     ⟨(blockIndex 77), (blockIndex 275), mark77, mark275, template202, [
       (EN.Certificate.SharedKeys.v36496, maskMove405), (EN.Certificate.SharedKeys.v36719,
       maskMove785)]⟩,
     ⟨(blockIndex 77), (blockIndex 276), mark77, mark276, template202, [
       (EN.Certificate.SharedKeys.v36507, maskMove405), (EN.Certificate.SharedKeys.v36722,
       maskMove785)]⟩,
     ⟨(blockIndex 77), (blockIndex 278), mark77, mark278, template202, [
       (EN.Certificate.SharedKeys.v36510, maskMove405), (EN.Certificate.SharedKeys.v36707,
       maskMove787)]⟩,
     ⟨(blockIndex 77), (blockIndex 279), mark77, mark279, template202, [
       (EN.Certificate.SharedKeys.v36513, maskMove405), (EN.Certificate.SharedKeys.v36715,
       maskMove787)]⟩,
     ⟨(blockIndex 77), (blockIndex 291), mark77, mark291, template204, [
       (EN.Certificate.SharedKeys.v36606, maskMove420), (EN.Certificate.SharedKeys.v36752,
       maskMove803)]⟩,
     ⟨(blockIndex 77), (blockIndex 292), mark77, mark292, template204, [
       (EN.Certificate.SharedKeys.v36621, maskMove420), (EN.Certificate.SharedKeys.v36757,
       maskMove803)]⟩,
     ⟨(blockIndex 77), (blockIndex 294), mark77, mark294, template204, [
       (EN.Certificate.SharedKeys.v36597, maskMove420), (EN.Certificate.SharedKeys.v36732,
       maskMove803)]⟩,
     ⟨(blockIndex 77), (blockIndex 299), mark77, mark299, template204, [
       (EN.Certificate.SharedKeys.v36624, maskMove420), (EN.Certificate.SharedKeys.v36739,
       maskMove803)]⟩,
     ⟨(blockIndex 77), (blockIndex 300), mark77, mark300, template204, [
       (EN.Certificate.SharedKeys.v36627, maskMove420), (EN.Certificate.SharedKeys.v36745,
       maskMove803)]⟩,
     ⟨(blockIndex 116), (blockIndex 116), mark116, mark116, template210, [
       (EN.Certificate.SharedKeys.v20656, maskMove263), (EN.Certificate.SharedKeys.v35463,
       maskMove625)]⟩,
     ⟨(blockIndex 116), (blockIndex 117), mark116, mark117, template210, [
       (EN.Certificate.SharedKeys.v20659, maskMove263), (EN.Certificate.SharedKeys.v35465,
       maskMove625)]⟩,
     ⟨(blockIndex 116), (blockIndex 118), mark116, mark118, template210, [
       (EN.Certificate.SharedKeys.v20662, maskMove263), (EN.Certificate.SharedKeys.v35467,
       maskMove625)]⟩,
     ⟨(blockIndex 116), (blockIndex 119), mark116, mark119, template210, [
       (EN.Certificate.SharedKeys.v20657, maskMove263), (EN.Certificate.SharedKeys.v35464,
       maskMove625)]⟩,
     ⟨(blockIndex 116), (blockIndex 120), mark116, mark120, template210, [
       (EN.Certificate.SharedKeys.v20660, maskMove263), (EN.Certificate.SharedKeys.v35466,
       maskMove625)]⟩,
     ⟨(blockIndex 116), (blockIndex 121), mark116, mark121, template210, [
       (EN.Certificate.SharedKeys.v20663, maskMove263), (EN.Certificate.SharedKeys.v35468,
       maskMove625)]⟩,
     ⟨(blockIndex 116), (blockIndex 122), mark116, mark122, template210, [
       (EN.Certificate.SharedKeys.v20658, maskMove264), (EN.Certificate.SharedKeys.v35457,
       maskMove626)]⟩,
     ⟨(blockIndex 116), (blockIndex 123), mark116, mark123, template210, [
       (EN.Certificate.SharedKeys.v20661, maskMove264), (EN.Certificate.SharedKeys.v35460,
       maskMove627)]⟩,
     ⟨(blockIndex 116), (blockIndex 124), mark116, mark124, template211, [
       (EN.Certificate.SharedKeys.v29904, maskMove265), (EN.Certificate.SharedKeys.v40373,
       maskMove628)]⟩,
     ⟨(blockIndex 116), (blockIndex 125), mark116, mark125, template211, [
       (EN.Certificate.SharedKeys.v29908, maskMove265), (EN.Certificate.SharedKeys.v40374,
       maskMove628)]⟩,
     ⟨(blockIndex 116), (blockIndex 126), mark116, mark126, template211, [
       (EN.Certificate.SharedKeys.v29912, maskMove265), (EN.Certificate.SharedKeys.v40375,
       maskMove628)]⟩,
     ⟨(blockIndex 116), (blockIndex 127), mark116, mark127, template211, [
       (EN.Certificate.SharedKeys.v29913, maskMove265), (EN.Certificate.SharedKeys.v40366,
       maskMove628)]⟩,
     ⟨(blockIndex 116), (blockIndex 128), mark116, mark128, template211, [
       (EN.Certificate.SharedKeys.v29905, maskMove265), (EN.Certificate.SharedKeys.v40376,
       maskMove628)]⟩,
     ⟨(blockIndex 116), (blockIndex 129), mark116, mark129, template211, [
       (EN.Certificate.SharedKeys.v29909, maskMove265), (EN.Certificate.SharedKeys.v40377,
       maskMove628)]⟩,
     ⟨(blockIndex 116), (blockIndex 130), mark116, mark130, template211, [
       (EN.Certificate.SharedKeys.v29914, maskMove265), (EN.Certificate.SharedKeys.v40378,
       maskMove628)]⟩,
     ⟨(blockIndex 116), (blockIndex 131), mark116, mark131, template211, [
       (EN.Certificate.SharedKeys.v29906, maskMove265), (EN.Certificate.SharedKeys.v40380,
       maskMove628)]⟩,
     ⟨(blockIndex 116), (blockIndex 132), mark116, mark132, template211, [
       (EN.Certificate.SharedKeys.v29910, maskMove265), (EN.Certificate.SharedKeys.v40381,
       maskMove628)]⟩,
     ⟨(blockIndex 116), (blockIndex 133), mark116, mark133, template212, [
       (EN.Certificate.SharedKeys.v29915, maskMove269), (EN.Certificate.SharedKeys.v40390,
       maskMove632)]⟩,
     ⟨(blockIndex 116), (blockIndex 134), mark116, mark134, template212, [
       (EN.Certificate.SharedKeys.v29918, maskMove269), (EN.Certificate.SharedKeys.v40391,
       maskMove632)]⟩,
     ⟨(blockIndex 116), (blockIndex 135), mark116, mark135, template212, [
       (EN.Certificate.SharedKeys.v29923, maskMove269), (EN.Certificate.SharedKeys.v40392,
       maskMove632)]⟩,
     ⟨(blockIndex 116), (blockIndex 136), mark116, mark136, template212, [
       (EN.Certificate.SharedKeys.v29905, maskMove269), (EN.Certificate.SharedKeys.v40376,
       maskMove632)]⟩,
     ⟨(blockIndex 116), (blockIndex 137), mark116, mark137, template212, [
       (EN.Certificate.SharedKeys.v29909, maskMove270), (EN.Certificate.SharedKeys.v40377,
       maskMove633)]⟩] (by checked_rfl)

end Representatives3328

namespace Representatives3360


open EN.Certificate.ReplayGluingRows.Block333

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block333.Templates.Part0006

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 116), (blockIndex 138), mark116, mark138, template212, [
      (EN.Certificate.SharedKeys.v29921, maskMove269), (EN.Certificate.SharedKeys.v40385,
      maskMove632)]⟩,
     ⟨(blockIndex 116), (blockIndex 139), mark116, mark139, template212, [
       (EN.Certificate.SharedKeys.v29922, maskMove269), (EN.Certificate.SharedKeys.v40368,
       maskMove632)]⟩,
     ⟨(blockIndex 116), (blockIndex 140), mark116, mark140, template212, [
       (EN.Certificate.SharedKeys.v29916, maskMove269), (EN.Certificate.SharedKeys.v40394,
       maskMove632)]⟩,
     ⟨(blockIndex 116), (blockIndex 141), mark116, mark141, template212, [
       (EN.Certificate.SharedKeys.v29919, maskMove269), (EN.Certificate.SharedKeys.v40395,
       maskMove632)]⟩,
     ⟨(blockIndex 116), (blockIndex 142), mark116, mark142, template213, [
       (EN.Certificate.SharedKeys.v37495, maskMove274), (EN.Certificate.SharedKeys.v40559,
       maskMove637)]⟩,
     ⟨(blockIndex 116), (blockIndex 143), mark116, mark143, template213, [
       (EN.Certificate.SharedKeys.v37496, maskMove274), (EN.Certificate.SharedKeys.v40560,
       maskMove637)]⟩,
     ⟨(blockIndex 116), (blockIndex 144), mark116, mark144, template213, [
       (EN.Certificate.SharedKeys.v37498, maskMove274), (EN.Certificate.SharedKeys.v40561,
       maskMove637)]⟩,
     ⟨(blockIndex 116), (blockIndex 145), mark116, mark145, template213, [
       (EN.Certificate.SharedKeys.v37497, maskMove274), (EN.Certificate.SharedKeys.v40551,
       maskMove637)]⟩,
     ⟨(blockIndex 116), (blockIndex 146), mark116, mark146, template213, [
       (EN.Certificate.SharedKeys.v37496, maskMove276), (EN.Certificate.SharedKeys.v40562,
       maskMove637)]⟩,
     ⟨(blockIndex 116), (blockIndex 147), mark116, mark147, template213, [
       (EN.Certificate.SharedKeys.v37499, maskMove274), (EN.Certificate.SharedKeys.v40563,
       maskMove637)]⟩,
     ⟨(blockIndex 116), (blockIndex 148), mark116, mark148, template213, [
       (EN.Certificate.SharedKeys.v37501, maskMove274), (EN.Certificate.SharedKeys.v40564,
       maskMove637)]⟩,
     ⟨(blockIndex 116), (blockIndex 149), mark116, mark149, template213, [
       (EN.Certificate.SharedKeys.v37500, maskMove274), (EN.Certificate.SharedKeys.v40554,
       maskMove639)]⟩,
     ⟨(blockIndex 116), (blockIndex 150), mark116, mark150, template213, [
       (EN.Certificate.SharedKeys.v37497, maskMove276), (EN.Certificate.SharedKeys.v40566,
       maskMove637)]⟩,
     ⟨(blockIndex 116), (blockIndex 151), mark116, mark151, template213, [
       (EN.Certificate.SharedKeys.v37500, maskMove276), (EN.Certificate.SharedKeys.v40567,
       maskMove637)]⟩,
     ⟨(blockIndex 116), (blockIndex 190), mark116, mark190, template214, [
       (EN.Certificate.SharedKeys.v21167, maskMove321), (EN.Certificate.SharedKeys.v36148,
       maskMove675)]⟩,
     ⟨(blockIndex 116), (blockIndex 191), mark116, mark191, template214, [
       (EN.Certificate.SharedKeys.v21170, maskMove321), (EN.Certificate.SharedKeys.v36151,
       maskMove675)]⟩,
     ⟨(blockIndex 116), (blockIndex 192), mark116, mark192, template214, [
       (EN.Certificate.SharedKeys.v21170, maskMove322), (EN.Certificate.SharedKeys.v36151,
       maskMove676)]⟩,
     ⟨(blockIndex 116), (blockIndex 193), mark116, mark193, template214, [
       (EN.Certificate.SharedKeys.v21168, maskMove321), (EN.Certificate.SharedKeys.v36149,
       maskMove675)]⟩,
     ⟨(blockIndex 116), (blockIndex 194), mark116, mark194, template214, [
       (EN.Certificate.SharedKeys.v21171, maskMove321), (EN.Certificate.SharedKeys.v36152,
       maskMove675)]⟩,
     ⟨(blockIndex 116), (blockIndex 195), mark116, mark195, template214, [
       (EN.Certificate.SharedKeys.v21171, maskMove322), (EN.Certificate.SharedKeys.v36152,
       maskMove676)]⟩,
     ⟨(blockIndex 116), (blockIndex 196), mark116, mark196, template214, [
       (EN.Certificate.SharedKeys.v21169, maskMove321), (EN.Certificate.SharedKeys.v36142,
       maskMove675)]⟩,
     ⟨(blockIndex 116), (blockIndex 197), mark116, mark197, template214, [
       (EN.Certificate.SharedKeys.v21172, maskMove322), (EN.Certificate.SharedKeys.v36150,
       maskMove676)]⟩,
     ⟨(blockIndex 116), (blockIndex 198), mark116, mark198, template215, [
       (EN.Certificate.SharedKeys.v33518, maskMove324), (EN.Certificate.SharedKeys.v42101,
       maskMove678)]⟩,
     ⟨(blockIndex 116), (blockIndex 199), mark116, mark199, template215, [
       (EN.Certificate.SharedKeys.v33522, maskMove324), (EN.Certificate.SharedKeys.v42102,
       maskMove678)]⟩,
     ⟨(blockIndex 116), (blockIndex 200), mark116, mark200, template215, [
       (EN.Certificate.SharedKeys.v33525, maskMove324), (EN.Certificate.SharedKeys.v42103,
       maskMove678)]⟩,
     ⟨(blockIndex 116), (blockIndex 201), mark116, mark201, template215, [
       (EN.Certificate.SharedKeys.v33528, maskMove324), (EN.Certificate.SharedKeys.v42090,
       maskMove678)]⟩,
     ⟨(blockIndex 116), (blockIndex 202), mark116, mark202, template215, [
       (EN.Certificate.SharedKeys.v33520, maskMove324), (EN.Certificate.SharedKeys.v42102,
       maskMove679)]⟩,
     ⟨(blockIndex 116), (blockIndex 203), mark116, mark203, template215, [
       (EN.Certificate.SharedKeys.v33523, maskMove324), (EN.Certificate.SharedKeys.v42104,
       maskMove678)]⟩,
     ⟨(blockIndex 116), (blockIndex 204), mark116, mark204, template215, [
       (EN.Certificate.SharedKeys.v33527, maskMove324), (EN.Certificate.SharedKeys.v42105,
       maskMove678)]⟩,
     ⟨(blockIndex 116), (blockIndex 205), mark116, mark205, template215, [
       (EN.Certificate.SharedKeys.v33519, maskMove324), (EN.Certificate.SharedKeys.v42090,
       maskMove679)]⟩,
     ⟨(blockIndex 116), (blockIndex 206), mark116, mark206, template215, [
       (EN.Certificate.SharedKeys.v33526, maskMove324), (EN.Certificate.SharedKeys.v42106,
       maskMove679)]⟩,
     ⟨(blockIndex 116), (blockIndex 207), mark116, mark207, template216, [
       (EN.Certificate.SharedKeys.v33539, maskMove327), (EN.Certificate.SharedKeys.v42107,
       maskMove683)]⟩] (by checked_rfl)

end Representatives3360

end EN.Certificate.ReplayFlagActions.Block333
end

section
namespace EN.Certificate.ReplayFlagActions.Block333

namespace Representatives3392


open EN.Certificate.ReplayGluingRows.Block333

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block333.Templates.Part0006

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 116), (blockIndex 208), mark116, mark208, template216, [
      (EN.Certificate.SharedKeys.v33542, maskMove327), (EN.Certificate.SharedKeys.v42110,
      maskMove683)]⟩,
     ⟨(blockIndex 116), (blockIndex 209), mark116, mark209, template216, [
       (EN.Certificate.SharedKeys.v33546, maskMove327), (EN.Certificate.SharedKeys.v42115,
       maskMove683)]⟩,
     ⟨(blockIndex 116), (blockIndex 210), mark116, mark210, template216, [
       (EN.Certificate.SharedKeys.v33520, maskMove327), (EN.Certificate.SharedKeys.v42102,
       maskMove683)]⟩,
     ⟨(blockIndex 116), (blockIndex 211), mark116, mark211, template216, [
       (EN.Certificate.SharedKeys.v33541, maskMove327), (EN.Certificate.SharedKeys.v42109,
       maskMove682)]⟩,
     ⟨(blockIndex 116), (blockIndex 212), mark116, mark212, template216, [
       (EN.Certificate.SharedKeys.v33544, maskMove327), (EN.Certificate.SharedKeys.v42114,
       maskMove683)]⟩,
     ⟨(blockIndex 116), (blockIndex 213), mark116, mark213, template216, [
       (EN.Certificate.SharedKeys.v33547, maskMove327), (EN.Certificate.SharedKeys.v42093,
       maskMove682)]⟩,
     ⟨(blockIndex 116), (blockIndex 214), mark116, mark214, template216, [
       (EN.Certificate.SharedKeys.v33530, maskMove327), (EN.Certificate.SharedKeys.v42091,
       maskMove683)]⟩,
     ⟨(blockIndex 116), (blockIndex 215), mark116, mark215, template216, [
       (EN.Certificate.SharedKeys.v33545, maskMove327), (EN.Certificate.SharedKeys.v42112,
       maskMove683)]⟩,
     ⟨(blockIndex 116), (blockIndex 216), mark116, mark216, template217, [
       (EN.Certificate.SharedKeys.v40373, maskMove330), (EN.Certificate.SharedKeys.v42347,
       maskMove686)]⟩,
     ⟨(blockIndex 116), (blockIndex 217), mark116, mark217, template217, [
       (EN.Certificate.SharedKeys.v40376, maskMove330), (EN.Certificate.SharedKeys.v42348,
       maskMove686)]⟩,
     ⟨(blockIndex 116), (blockIndex 218), mark116, mark218, template217, [
       (EN.Certificate.SharedKeys.v40382, maskMove330), (EN.Certificate.SharedKeys.v42349,
       maskMove686)]⟩,
     ⟨(blockIndex 116), (blockIndex 219), mark116, mark219, template217, [
       (EN.Certificate.SharedKeys.v40380, maskMove330), (EN.Certificate.SharedKeys.v42335,
       maskMove686)]⟩,
     ⟨(blockIndex 116), (blockIndex 220), mark116, mark220, template217, [
       (EN.Certificate.SharedKeys.v40374, maskMove330), (EN.Certificate.SharedKeys.v42350,
       maskMove686)]⟩,
     ⟨(blockIndex 116), (blockIndex 221), mark116, mark221, template217, [
       (EN.Certificate.SharedKeys.v40377, maskMove330), (EN.Certificate.SharedKeys.v42351,
       maskMove686)]⟩,
     ⟨(blockIndex 116), (blockIndex 222), mark116, mark222, template217, [
       (EN.Certificate.SharedKeys.v40383, maskMove330), (EN.Certificate.SharedKeys.v42352,
       maskMove686)]⟩,
     ⟨(blockIndex 116), (blockIndex 223), mark116, mark223, template217, [
       (EN.Certificate.SharedKeys.v40381, maskMove330), (EN.Certificate.SharedKeys.v42339,
       maskMove687)]⟩,
     ⟨(blockIndex 116), (blockIndex 224), mark116, mark224, template217, [
       (EN.Certificate.SharedKeys.v40366, maskMove330), (EN.Certificate.SharedKeys.v42354,
       maskMove686)]⟩,
     ⟨(blockIndex 116), (blockIndex 225), mark116, mark225, template217, [
       (EN.Certificate.SharedKeys.v40379, maskMove330), (EN.Certificate.SharedKeys.v42355,
       maskMove686)]⟩,
     ⟨(blockIndex 116), (blockIndex 226), mark116, mark226, template218, [
       (EN.Certificate.SharedKeys.v21179, maskMove422), (EN.Certificate.SharedKeys.v36159,
       maskMove808)]⟩,
     ⟨(blockIndex 116), (blockIndex 228), mark116, mark228, template218, [
       (EN.Certificate.SharedKeys.v21182, maskMove422), (EN.Certificate.SharedKeys.v36161,
       maskMove808)]⟩,
     ⟨(blockIndex 116), (blockIndex 229), mark116, mark229, template218, [
       (EN.Certificate.SharedKeys.v21180, maskMove422), (EN.Certificate.SharedKeys.v36160,
       maskMove808)]⟩,
     ⟨(blockIndex 116), (blockIndex 231), mark116, mark231, template218, [
       (EN.Certificate.SharedKeys.v21183, maskMove422), (EN.Certificate.SharedKeys.v36162,
       maskMove808)]⟩,
     ⟨(blockIndex 116), (blockIndex 232), mark116, mark232, template218, [
       (EN.Certificate.SharedKeys.v21175, maskMove422), (EN.Certificate.SharedKeys.v36144,
       maskMove808)]⟩,
     ⟨(blockIndex 116), (blockIndex 233), mark116, mark233, template218, [
       (EN.Certificate.SharedKeys.v21184, maskMove422), (EN.Certificate.SharedKeys.v36157,
       maskMove809)]⟩,
     ⟨(blockIndex 116), (blockIndex 234), mark116, mark234, template219, [
       (EN.Certificate.SharedKeys.v33556, maskMove423), (EN.Certificate.SharedKeys.v42107,
       maskMove810)]⟩,
     ⟨(blockIndex 116), (blockIndex 235), mark116, mark235, template219, [
       (EN.Certificate.SharedKeys.v33522, maskMove423), (EN.Certificate.SharedKeys.v42102,
       maskMove810)]⟩,
     ⟨(blockIndex 116), (blockIndex 236), mark116, mark236, template219, [
       (EN.Certificate.SharedKeys.v33559, maskMove423), (EN.Certificate.SharedKeys.v42108,
       maskMove810)]⟩,
     ⟨(blockIndex 116), (blockIndex 237), mark116, mark237, template219, [
       (EN.Certificate.SharedKeys.v33562, maskMove423), (EN.Certificate.SharedKeys.v42091,
       maskMove810)]⟩,
     ⟨(blockIndex 116), (blockIndex 238), mark116, mark238, template219, [
       (EN.Certificate.SharedKeys.v33557, maskMove423), (EN.Certificate.SharedKeys.v42110,
       maskMove810)]⟩,
     ⟨(blockIndex 116), (blockIndex 239), mark116, mark239, template219, [
       (EN.Certificate.SharedKeys.v33541, maskMove423), (EN.Certificate.SharedKeys.v42109,
       maskMove810)]⟩,
     ⟨(blockIndex 116), (blockIndex 240), mark116, mark240, template219, [
       (EN.Certificate.SharedKeys.v33561, maskMove423), (EN.Certificate.SharedKeys.v42111,
       maskMove810)]⟩,
     ⟨(blockIndex 116), (blockIndex 241), mark116, mark241, template219, [
       (EN.Certificate.SharedKeys.v33532, maskMove423), (EN.Certificate.SharedKeys.v42093,
       maskMove811)]⟩] (by checked_rfl)

end Representatives3392

namespace Representatives3424


open EN.Certificate.ReplayGluingRows.Block333

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block333.Templates.Part0006

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 116), (blockIndex 242), mark116, mark242, template219, [
      (EN.Certificate.SharedKeys.v33560, maskMove423), (EN.Certificate.SharedKeys.v42113,
      maskMove810)]⟩,
     ⟨(blockIndex 116), (blockIndex 243), mark116, mark243, template220, [
       (EN.Certificate.SharedKeys.v33563, maskMove425), (EN.Certificate.SharedKeys.v42123,
       maskMove814)]⟩,
     ⟨(blockIndex 116), (blockIndex 244), mark116, mark244, template220, [
       (EN.Certificate.SharedKeys.v33542, maskMove425), (EN.Certificate.SharedKeys.v42110,
       maskMove815)]⟩,
     ⟨(blockIndex 116), (blockIndex 245), mark116, mark245, template220, [
       (EN.Certificate.SharedKeys.v33567, maskMove425), (EN.Certificate.SharedKeys.v42124,
       maskMove814)]⟩,
     ⟨(blockIndex 116), (blockIndex 246), mark116, mark246, template220, [
       (EN.Certificate.SharedKeys.v33557, maskMove425), (EN.Certificate.SharedKeys.v42110,
       maskMove814)]⟩,
     ⟨(blockIndex 116), (blockIndex 247), mark116, mark247, template220, [
       (EN.Certificate.SharedKeys.v33523, maskMove425), (EN.Certificate.SharedKeys.v42104,
       maskMove814)]⟩,
     ⟨(blockIndex 116), (blockIndex 248), mark116, mark248, template220, [
       (EN.Certificate.SharedKeys.v33565, maskMove425), (EN.Certificate.SharedKeys.v42117,
       maskMove814)]⟩,
     ⟨(blockIndex 116), (blockIndex 249), mark116, mark249, template220, [
       (EN.Certificate.SharedKeys.v33568, maskMove425), (EN.Certificate.SharedKeys.v42094,
       maskMove814)]⟩,
     ⟨(blockIndex 116), (blockIndex 250), mark116, mark250, template220, [
       (EN.Certificate.SharedKeys.v33533, maskMove425), (EN.Certificate.SharedKeys.v42094,
       maskMove815)]⟩,
     ⟨(blockIndex 116), (blockIndex 251), mark116, mark251, template220, [
       (EN.Certificate.SharedKeys.v33566, maskMove425), (EN.Certificate.SharedKeys.v42125,
       maskMove815)]⟩,
     ⟨(blockIndex 116), (blockIndex 252), mark116, mark252, template221, [
       (EN.Certificate.SharedKeys.v40390, maskMove428), (EN.Certificate.SharedKeys.v42358,
       maskMove818)]⟩,
     ⟨(blockIndex 116), (blockIndex 253), mark116, mark253, template221, [
       (EN.Certificate.SharedKeys.v40376, maskMove428), (EN.Certificate.SharedKeys.v42348,
       maskMove818)]⟩,
     ⟨(blockIndex 116), (blockIndex 254), mark116, mark254, template221, [
       (EN.Certificate.SharedKeys.v40396, maskMove428), (EN.Certificate.SharedKeys.v42359,
       maskMove818)]⟩,
     ⟨(blockIndex 116), (blockIndex 255), mark116, mark255, template221, [
       (EN.Certificate.SharedKeys.v40394, maskMove428), (EN.Certificate.SharedKeys.v42336,
       maskMove818)]⟩,
     ⟨(blockIndex 116), (blockIndex 256), mark116, mark256, template221, [
       (EN.Certificate.SharedKeys.v40391, maskMove428), (EN.Certificate.SharedKeys.v42360,
       maskMove818)]⟩,
     ⟨(blockIndex 116), (blockIndex 257), mark116, mark257, template221, [
       (EN.Certificate.SharedKeys.v40377, maskMove429), (EN.Certificate.SharedKeys.v42351,
       maskMove819)]⟩,
     ⟨(blockIndex 116), (blockIndex 258), mark116, mark258, template221, [
       (EN.Certificate.SharedKeys.v40397, maskMove428), (EN.Certificate.SharedKeys.v42361,
       maskMove818)]⟩,
     ⟨(blockIndex 116), (blockIndex 259), mark116, mark259, template221, [
       (EN.Certificate.SharedKeys.v40395, maskMove428), (EN.Certificate.SharedKeys.v42340,
       maskMove819)]⟩,
     ⟨(blockIndex 116), (blockIndex 260), mark116, mark260, template221, [
       (EN.Certificate.SharedKeys.v40368, maskMove428), (EN.Certificate.SharedKeys.v42363,
       maskMove818)]⟩,
     ⟨(blockIndex 116), (blockIndex 261), mark116, mark261, template221, [
       (EN.Certificate.SharedKeys.v40393, maskMove428), (EN.Certificate.SharedKeys.v42364,
       maskMove818)]⟩,
     ⟨(blockIndex 116), (blockIndex 262), mark116, mark262, template222, [
       (EN.Certificate.SharedKeys.v21386, maskMove434), (EN.Certificate.SharedKeys.v36401,
       maskMove824)]⟩,
     ⟨(blockIndex 116), (blockIndex 263), mark116, mark263, template222, [
       (EN.Certificate.SharedKeys.v21389, maskMove434), (EN.Certificate.SharedKeys.v36403,
       maskMove824)]⟩,
     ⟨(blockIndex 116), (blockIndex 264), mark116, mark264, template222, [
       (EN.Certificate.SharedKeys.v21392, maskMove434), (EN.Certificate.SharedKeys.v36406,
       maskMove824)]⟩,
     ⟨(blockIndex 116), (blockIndex 265), mark116, mark265, template222, [
       (EN.Certificate.SharedKeys.v21387, maskMove434), (EN.Certificate.SharedKeys.v36402,
       maskMove824)]⟩,
     ⟨(blockIndex 116), (blockIndex 266), mark116, mark266, template222, [
       (EN.Certificate.SharedKeys.v21390, maskMove434), (EN.Certificate.SharedKeys.v36404,
       maskMove824)]⟩,
     ⟨(blockIndex 116), (blockIndex 267), mark116, mark267, template222, [
       (EN.Certificate.SharedKeys.v21393, maskMove434), (EN.Certificate.SharedKeys.v36407,
       maskMove824)]⟩,
     ⟨(blockIndex 116), (blockIndex 268), mark116, mark268, template222, [
       (EN.Certificate.SharedKeys.v21387, maskMove436), (EN.Certificate.SharedKeys.v36387,
       maskMove824)]⟩,
     ⟨(blockIndex 116), (blockIndex 269), mark116, mark269, template222, [
       (EN.Certificate.SharedKeys.v21390, maskMove436), (EN.Certificate.SharedKeys.v36390,
       maskMove825)]⟩,
     ⟨(blockIndex 116), (blockIndex 270), mark116, mark270, template222, [
       (EN.Certificate.SharedKeys.v21393, maskMove436), (EN.Certificate.SharedKeys.v36405,
       maskMove824)]⟩,
     ⟨(blockIndex 116), (blockIndex 271), mark116, mark271, template223, [
       (EN.Certificate.SharedKeys.v34391, maskMove443), (EN.Certificate.SharedKeys.v42347,
       maskMove833)]⟩,
     ⟨(blockIndex 116), (blockIndex 272), mark116, mark272, template223, [
       (EN.Certificate.SharedKeys.v34395, maskMove443), (EN.Certificate.SharedKeys.v42350,
       maskMove833)]⟩,
     ⟨(blockIndex 116), (blockIndex 273), mark116, mark273, template223, [
       (EN.Certificate.SharedKeys.v34399, maskMove443), (EN.Certificate.SharedKeys.v42356,
       maskMove833)]⟩] (by checked_rfl)

end Representatives3424

end EN.Certificate.ReplayFlagActions.Block333
end

section
namespace EN.Certificate.ReplayFlagActions.Block333

namespace Representatives3456


open EN.Certificate.ReplayGluingRows.Block333

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block333.Templates.Part0006

open EN.Certificate.ReplayFlagActions.Block333.Templates.Part0007

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 116), (blockIndex 274), mark116, mark274, template223, [
      (EN.Certificate.SharedKeys.v34402, maskMove443), (EN.Certificate.SharedKeys.v42354,
      maskMove833)]⟩,
     ⟨(blockIndex 116), (blockIndex 275), mark116, mark275, template223, [
       (EN.Certificate.SharedKeys.v34393, maskMove443), (EN.Certificate.SharedKeys.v42348,
       maskMove833)]⟩,
     ⟨(blockIndex 116), (blockIndex 276), mark116, mark276, template223, [
       (EN.Certificate.SharedKeys.v34397, maskMove443), (EN.Certificate.SharedKeys.v42351,
       maskMove833)]⟩,
     ⟨(blockIndex 116), (blockIndex 277), mark116, mark277, template223, [
       (EN.Certificate.SharedKeys.v34401, maskMove443), (EN.Certificate.SharedKeys.v42357,
       maskMove833)]⟩,
     ⟨(blockIndex 116), (blockIndex 278), mark116, mark278, template223, [
       (EN.Certificate.SharedKeys.v34392, maskMove443), (EN.Certificate.SharedKeys.v42335,
       maskMove833)]⟩,
     ⟨(blockIndex 116), (blockIndex 279), mark116, mark279, template223, [
       (EN.Certificate.SharedKeys.v34396, maskMove443), (EN.Certificate.SharedKeys.v42339,
       maskMove834)]⟩,
     ⟨(blockIndex 116), (blockIndex 280), mark116, mark280, template223, [
       (EN.Certificate.SharedKeys.v34400, maskMove443), (EN.Certificate.SharedKeys.v42353,
       maskMove833)]⟩,
     ⟨(blockIndex 116), (blockIndex 281), mark116, mark281, template224, [
       (EN.Certificate.SharedKeys.v34403, maskMove454), (EN.Certificate.SharedKeys.v42358,
       maskMove849)]⟩,
     ⟨(blockIndex 116), (blockIndex 282), mark116, mark282, template224, [
       (EN.Certificate.SharedKeys.v34405, maskMove454), (EN.Certificate.SharedKeys.v42360,
       maskMove849)]⟩,
     ⟨(blockIndex 116), (blockIndex 283), mark116, mark283, template224, [
       (EN.Certificate.SharedKeys.v34408, maskMove454), (EN.Certificate.SharedKeys.v42366,
       maskMove849)]⟩,
     ⟨(blockIndex 116), (blockIndex 284), mark116, mark284, template224, [
       (EN.Certificate.SharedKeys.v34393, maskMove454), (EN.Certificate.SharedKeys.v42348,
       maskMove849)]⟩,
     ⟨(blockIndex 116), (blockIndex 285), mark116, mark285, template224, [
       (EN.Certificate.SharedKeys.v34397, maskMove455), (EN.Certificate.SharedKeys.v42351,
       maskMove850)]⟩,
     ⟨(blockIndex 116), (blockIndex 286), mark116, mark286, template224, [
       (EN.Certificate.SharedKeys.v34407, maskMove454), (EN.Certificate.SharedKeys.v42365,
       maskMove849)]⟩,
     ⟨(blockIndex 116), (blockIndex 287), mark116, mark287, template224, [
       (EN.Certificate.SharedKeys.v34409, maskMove454), (EN.Certificate.SharedKeys.v42363,
       maskMove849)]⟩,
     ⟨(blockIndex 116), (blockIndex 288), mark116, mark288, template224, [
       (EN.Certificate.SharedKeys.v34393, maskMove456), (EN.Certificate.SharedKeys.v42336,
       maskMove849)]⟩,
     ⟨(blockIndex 116), (blockIndex 289), mark116, mark289, template224, [
       (EN.Certificate.SharedKeys.v34397, maskMove457), (EN.Certificate.SharedKeys.v42340,
       maskMove850)]⟩,
     ⟨(blockIndex 116), (blockIndex 290), mark116, mark290, template224, [
       (EN.Certificate.SharedKeys.v34407, maskMove456), (EN.Certificate.SharedKeys.v42362,
       maskMove849)]⟩,
     ⟨(blockIndex 116), (blockIndex 291), mark116, mark291, template225, [
       (EN.Certificate.SharedKeys.v40559, maskMove462), (EN.Certificate.SharedKeys.v42887,
       maskMove853)]⟩,
     ⟨(blockIndex 116), (blockIndex 292), mark116, mark292, template225, [
       (EN.Certificate.SharedKeys.v40562, maskMove462), (EN.Certificate.SharedKeys.v42888,
       maskMove853)]⟩,
     ⟨(blockIndex 116), (blockIndex 293), mark116, mark293, template225, [
       (EN.Certificate.SharedKeys.v40568, maskMove462), (EN.Certificate.SharedKeys.v42889,
       maskMove853)]⟩,
     ⟨(blockIndex 116), (blockIndex 294), mark116, mark294, template225, [
       (EN.Certificate.SharedKeys.v40566, maskMove462), (EN.Certificate.SharedKeys.v42877,
       maskMove853)]⟩,
     ⟨(blockIndex 116), (blockIndex 295), mark116, mark295, template225, [
       (EN.Certificate.SharedKeys.v40560, maskMove462), (EN.Certificate.SharedKeys.v42888,
       maskMove855)]⟩,
     ⟨(blockIndex 116), (blockIndex 296), mark116, mark296, template225, [
       (EN.Certificate.SharedKeys.v40563, maskMove462), (EN.Certificate.SharedKeys.v42890,
       maskMove853)]⟩,
     ⟨(blockIndex 116), (blockIndex 297), mark116, mark297, template225, [
       (EN.Certificate.SharedKeys.v40569, maskMove462), (EN.Certificate.SharedKeys.v42891,
       maskMove853)]⟩,
     ⟨(blockIndex 116), (blockIndex 298), mark116, mark298, template225, [
       (EN.Certificate.SharedKeys.v40567, maskMove462), (EN.Certificate.SharedKeys.v42879,
       maskMove854)]⟩,
     ⟨(blockIndex 116), (blockIndex 299), mark116, mark299, template225, [
       (EN.Certificate.SharedKeys.v40551, maskMove462), (EN.Certificate.SharedKeys.v42877,
       maskMove855)]⟩,
     ⟨(blockIndex 116), (blockIndex 300), mark116, mark300, template225, [
       (EN.Certificate.SharedKeys.v40554, maskMove463), (EN.Certificate.SharedKeys.v42879,
       maskMove856)]⟩,
     ⟨(blockIndex 116), (blockIndex 301), mark116, mark301, template225, [
       (EN.Certificate.SharedKeys.v40565, maskMove462), (EN.Certificate.SharedKeys.v42884,
       maskMove855)]⟩,
     ⟨(blockIndex 118), (blockIndex 118), mark118, mark118, template210, [
       (EN.Certificate.SharedKeys.v20669, maskMove263), (EN.Certificate.SharedKeys.v35470,
       maskMove625)]⟩,
     ⟨(blockIndex 118), (blockIndex 121), mark118, mark121, template210, [
       (EN.Certificate.SharedKeys.v20670, maskMove263), (EN.Certificate.SharedKeys.v35471,
       maskMove625)]⟩,
     ⟨(blockIndex 118), (blockIndex 122), mark118, mark122, template210, [
       (EN.Certificate.SharedKeys.v20668, maskMove264), (EN.Certificate.SharedKeys.v35461,
       maskMove626)]⟩,
     ⟨(blockIndex 118), (blockIndex 124), mark118, mark124, template211, [
       (EN.Certificate.SharedKeys.v29912, maskMove265), (EN.Certificate.SharedKeys.v40375,
       maskMove628)]⟩] (by checked_rfl)

end Representatives3456

namespace Representatives3488


open EN.Certificate.ReplayGluingRows.Block333

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block333.Templates.Part0006

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 118), (blockIndex 126), mark118, mark126, template211, [
      (EN.Certificate.SharedKeys.v29936, maskMove265), (EN.Certificate.SharedKeys.v40384,
      maskMove628)]⟩,
     ⟨(blockIndex 118), (blockIndex 127), mark118, mark127, template211, [
       (EN.Certificate.SharedKeys.v29937, maskMove265), (EN.Certificate.SharedKeys.v40367,
       maskMove628)]⟩,
     ⟨(blockIndex 118), (blockIndex 128), mark118, mark128, template211, [
       (EN.Certificate.SharedKeys.v29921, maskMove265), (EN.Certificate.SharedKeys.v40385,
       maskMove628)]⟩,
     ⟨(blockIndex 118), (blockIndex 130), mark118, mark130, template211, [
       (EN.Certificate.SharedKeys.v29938, maskMove265), (EN.Certificate.SharedKeys.v40386,
       maskMove628)]⟩,
     ⟨(blockIndex 118), (blockIndex 131), mark118, mark131, template211, [
       (EN.Certificate.SharedKeys.v29928, maskMove265), (EN.Certificate.SharedKeys.v40388,
       maskMove628)]⟩,
     ⟨(blockIndex 118), (blockIndex 133), mark118, mark133, template212, [
       (EN.Certificate.SharedKeys.v29923, maskMove269), (EN.Certificate.SharedKeys.v40392,
       maskMove632)]⟩,
     ⟨(blockIndex 118), (blockIndex 135), mark118, mark135, template212, [
       (EN.Certificate.SharedKeys.v29941, maskMove269), (EN.Certificate.SharedKeys.v40398,
       maskMove632)]⟩,
     ⟨(blockIndex 118), (blockIndex 136), mark118, mark136, template212, [
       (EN.Certificate.SharedKeys.v29914, maskMove269), (EN.Certificate.SharedKeys.v40378,
       maskMove632)]⟩,
     ⟨(blockIndex 118), (blockIndex 138), mark118, mark138, template212, [
       (EN.Certificate.SharedKeys.v29938, maskMove269), (EN.Certificate.SharedKeys.v40386,
       maskMove632)]⟩,
     ⟨(blockIndex 118), (blockIndex 139), mark118, mark139, template212, [
       (EN.Certificate.SharedKeys.v29940, maskMove269), (EN.Certificate.SharedKeys.v40369,
       maskMove632)]⟩,
     ⟨(blockIndex 118), (blockIndex 140), mark118, mark140, template212, [
       (EN.Certificate.SharedKeys.v29930, maskMove269), (EN.Certificate.SharedKeys.v40400,
       maskMove632)]⟩,
     ⟨(blockIndex 118), (blockIndex 142), mark118, mark142, template213, [
       (EN.Certificate.SharedKeys.v37498, maskMove274), (EN.Certificate.SharedKeys.v40561,
       maskMove637)]⟩,
     ⟨(blockIndex 118), (blockIndex 144), mark118, mark144, template213, [
       (EN.Certificate.SharedKeys.v37508, maskMove274), (EN.Certificate.SharedKeys.v40570,
       maskMove637)]⟩,
     ⟨(blockIndex 118), (blockIndex 145), mark118, mark145, template213, [
       (EN.Certificate.SharedKeys.v37503, maskMove274), (EN.Certificate.SharedKeys.v40552,
       maskMove637)]⟩,
     ⟨(blockIndex 118), (blockIndex 146), mark118, mark146, template213, [
       (EN.Certificate.SharedKeys.v37501, maskMove275), (EN.Certificate.SharedKeys.v40564,
       maskMove639)]⟩,
     ⟨(blockIndex 118), (blockIndex 148), mark118, mark148, template213, [
       (EN.Certificate.SharedKeys.v37509, maskMove274), (EN.Certificate.SharedKeys.v40571,
       maskMove637)]⟩,
     ⟨(blockIndex 118), (blockIndex 149), mark118, mark149, template213, [
       (EN.Certificate.SharedKeys.v37505, maskMove275), (EN.Certificate.SharedKeys.v40555,
       maskMove639)]⟩,
     ⟨(blockIndex 118), (blockIndex 150), mark118, mark150, template213, [
       (EN.Certificate.SharedKeys.v37507, maskMove276), (EN.Certificate.SharedKeys.v40573,
       maskMove637)]⟩,
     ⟨(blockIndex 118), (blockIndex 191), mark118, mark191, template214, [
       (EN.Certificate.SharedKeys.v21182, maskMove321), (EN.Certificate.SharedKeys.v36161,
       maskMove675)]⟩,
     ⟨(blockIndex 118), (blockIndex 194), mark118, mark194, template214, [
       (EN.Certificate.SharedKeys.v21183, maskMove323), (EN.Certificate.SharedKeys.v36162,
       maskMove677)]⟩,
     ⟨(blockIndex 118), (blockIndex 196), mark118, mark196, template214, [
       (EN.Certificate.SharedKeys.v21177, maskMove321), (EN.Certificate.SharedKeys.v36146,
       maskMove675)]⟩,
     ⟨(blockIndex 118), (blockIndex 197), mark118, mark197, template214, [
       (EN.Certificate.SharedKeys.v21181, maskMove322), (EN.Certificate.SharedKeys.v36155,
       maskMove676)]⟩,
     ⟨(blockIndex 118), (blockIndex 198), mark118, mark198, template215, [
       (EN.Certificate.SharedKeys.v33525, maskMove324), (EN.Certificate.SharedKeys.v42103,
       maskMove678)]⟩,
     ⟨(blockIndex 118), (blockIndex 199), mark118, mark199, template215, [
       (EN.Certificate.SharedKeys.v33559, maskMove324), (EN.Certificate.SharedKeys.v42108,
       maskMove678)]⟩,
     ⟨(blockIndex 118), (blockIndex 200), mark118, mark200, template215, [
       (EN.Certificate.SharedKeys.v33574, maskMove324), (EN.Certificate.SharedKeys.v42116,
       maskMove678)]⟩,
     ⟨(blockIndex 118), (blockIndex 201), mark118, mark201, template215, [
       (EN.Certificate.SharedKeys.v33577, maskMove324), (EN.Certificate.SharedKeys.v42092,
       maskMove678)]⟩,
     ⟨(blockIndex 118), (blockIndex 202), mark118, mark202, template215, [
       (EN.Certificate.SharedKeys.v33544, maskMove324), (EN.Certificate.SharedKeys.v42114,
       maskMove679)]⟩,
     ⟨(blockIndex 118), (blockIndex 203), mark118, mark203, template215, [
       (EN.Certificate.SharedKeys.v33565, maskMove324), (EN.Certificate.SharedKeys.v42117,
       maskMove678)]⟩,
     ⟨(blockIndex 118), (blockIndex 204), mark118, mark204, template215, [
       (EN.Certificate.SharedKeys.v33576, maskMove324), (EN.Certificate.SharedKeys.v42118,
       maskMove678)]⟩,
     ⟨(blockIndex 118), (blockIndex 205), mark118, mark205, template215, [
       (EN.Certificate.SharedKeys.v33535, maskMove324), (EN.Certificate.SharedKeys.v42099,
       maskMove679)]⟩,
     ⟨(blockIndex 118), (blockIndex 206), mark118, mark206, template215, [
       (EN.Certificate.SharedKeys.v33575, maskMove324), (EN.Certificate.SharedKeys.v42120,
       maskMove678)]⟩,
     ⟨(blockIndex 118), (blockIndex 207), mark118, mark207, template216, [
       (EN.Certificate.SharedKeys.v33546, maskMove327), (EN.Certificate.SharedKeys.v42115,
       maskMove683)]⟩] (by checked_rfl)

end Representatives3488

end EN.Certificate.ReplayFlagActions.Block333
end

section
namespace EN.Certificate.ReplayFlagActions.Block333

namespace Representatives3520


open EN.Certificate.ReplayGluingRows.Block333

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block333.Templates.Part0006

open EN.Certificate.ReplayFlagActions.Block333.Templates.Part0007

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 118), (blockIndex 208), mark118, mark208, template216, [
      (EN.Certificate.SharedKeys.v33567, maskMove327), (EN.Certificate.SharedKeys.v42124,
      maskMove682)]⟩,
     ⟨(blockIndex 118), (blockIndex 209), mark118, mark209, template216, [
       (EN.Certificate.SharedKeys.v33581, maskMove327), (EN.Certificate.SharedKeys.v42126,
       maskMove682)]⟩,
     ⟨(blockIndex 118), (blockIndex 210), mark118, mark210, template216, [
       (EN.Certificate.SharedKeys.v33527, maskMove327), (EN.Certificate.SharedKeys.v42105,
       maskMove682)]⟩,
     ⟨(blockIndex 118), (blockIndex 211), mark118, mark211, template216, [
       (EN.Certificate.SharedKeys.v33561, maskMove327), (EN.Certificate.SharedKeys.v42111,
       maskMove682)]⟩,
     ⟨(blockIndex 118), (blockIndex 212), mark118, mark212, template216, [
       (EN.Certificate.SharedKeys.v33576, maskMove327), (EN.Certificate.SharedKeys.v42118,
       maskMove682)]⟩,
     ⟨(blockIndex 118), (blockIndex 213), mark118, mark213, template216, [
       (EN.Certificate.SharedKeys.v33582, maskMove327), (EN.Certificate.SharedKeys.v42095,
       maskMove682)]⟩,
     ⟨(blockIndex 118), (blockIndex 214), mark118, mark214, template216, [
       (EN.Certificate.SharedKeys.v33537, maskMove327), (EN.Certificate.SharedKeys.v42100,
       maskMove683)]⟩,
     ⟨(blockIndex 118), (blockIndex 215), mark118, mark215, template216, [
       (EN.Certificate.SharedKeys.v33579, maskMove327), (EN.Certificate.SharedKeys.v42128,
       maskMove682)]⟩,
     ⟨(blockIndex 118), (blockIndex 216), mark118, mark216, template217, [
       (EN.Certificate.SharedKeys.v40382, maskMove330), (EN.Certificate.SharedKeys.v42349,
       maskMove686)]⟩,
     ⟨(blockIndex 118), (blockIndex 217), mark118, mark217, template217, [
       (EN.Certificate.SharedKeys.v40396, maskMove330), (EN.Certificate.SharedKeys.v42359,
       maskMove686)]⟩,
     ⟨(blockIndex 118), (blockIndex 218), mark118, mark218, template217, [
       (EN.Certificate.SharedKeys.v40409, maskMove330), (EN.Certificate.SharedKeys.v42367,
       maskMove686)]⟩,
     ⟨(blockIndex 118), (blockIndex 219), mark118, mark219, template217, [
       (EN.Certificate.SharedKeys.v40407, maskMove330), (EN.Certificate.SharedKeys.v42337,
       maskMove686)]⟩,
     ⟨(blockIndex 118), (blockIndex 220), mark118, mark220, template217, [
       (EN.Certificate.SharedKeys.v40383, maskMove331), (EN.Certificate.SharedKeys.v42352,
       maskMove687)]⟩,
     ⟨(blockIndex 118), (blockIndex 221), mark118, mark221, template217, [
       (EN.Certificate.SharedKeys.v40397, maskMove331), (EN.Certificate.SharedKeys.v42361,
       maskMove687)]⟩,
     ⟨(blockIndex 118), (blockIndex 222), mark118, mark222, template217, [
       (EN.Certificate.SharedKeys.v40410, maskMove330), (EN.Certificate.SharedKeys.v42368,
       maskMove686)]⟩,
     ⟨(blockIndex 118), (blockIndex 223), mark118, mark223, template217, [
       (EN.Certificate.SharedKeys.v40408, maskMove331), (EN.Certificate.SharedKeys.v42341,
       maskMove687)]⟩,
     ⟨(blockIndex 118), (blockIndex 224), mark118, mark224, template217, [
       (EN.Certificate.SharedKeys.v40372, maskMove330), (EN.Certificate.SharedKeys.v42370,
       maskMove686)]⟩,
     ⟨(blockIndex 118), (blockIndex 225), mark118, mark225, template217, [
       (EN.Certificate.SharedKeys.v40404, maskMove330), (EN.Certificate.SharedKeys.v42371,
       maskMove686)]⟩,
     ⟨(blockIndex 118), (blockIndex 262), mark118, mark262, template222, [
       (EN.Certificate.SharedKeys.v21392, maskMove434), (EN.Certificate.SharedKeys.v36406,
       maskMove824)]⟩,
     ⟨(blockIndex 118), (blockIndex 264), mark118, mark264, template222, [
       (EN.Certificate.SharedKeys.v21397, maskMove434), (EN.Certificate.SharedKeys.v36412,
       maskMove824)]⟩,
     ⟨(blockIndex 118), (blockIndex 265), mark118, mark265, template222, [
       (EN.Certificate.SharedKeys.v21393, maskMove437), (EN.Certificate.SharedKeys.v36407,
       maskMove826)]⟩,
     ⟨(blockIndex 118), (blockIndex 267), mark118, mark267, template222, [
       (EN.Certificate.SharedKeys.v21398, maskMove434), (EN.Certificate.SharedKeys.v36413,
       maskMove824)]⟩,
     ⟨(blockIndex 118), (blockIndex 268), mark118, mark268, template222, [
       (EN.Certificate.SharedKeys.v21393, maskMove438), (EN.Certificate.SharedKeys.v36392,
       maskMove824)]⟩,
     ⟨(blockIndex 118), (blockIndex 270), mark118, mark270, template222, [
       (EN.Certificate.SharedKeys.v21398, maskMove436), (EN.Certificate.SharedKeys.v36410,
       maskMove824)]⟩,
     ⟨(blockIndex 118), (blockIndex 271), mark118, mark271, template223, [
       (EN.Certificate.SharedKeys.v34399, maskMove443), (EN.Certificate.SharedKeys.v42356,
       maskMove833)]⟩,
     ⟨(blockIndex 118), (blockIndex 273), mark118, mark273, template223, [
       (EN.Certificate.SharedKeys.v34415, maskMove443), (EN.Certificate.SharedKeys.v42386,
       maskMove833)]⟩,
     ⟨(blockIndex 118), (blockIndex 274), mark118, mark274, template223, [
       (EN.Certificate.SharedKeys.v34418, maskMove443), (EN.Certificate.SharedKeys.v42381,
       maskMove833)]⟩,
     ⟨(blockIndex 118), (blockIndex 275), mark118, mark275, template223, [
       (EN.Certificate.SharedKeys.v34407, maskMove443), (EN.Certificate.SharedKeys.v42365,
       maskMove833)]⟩,
     ⟨(blockIndex 118), (blockIndex 277), mark118, mark277, template223, [
       (EN.Certificate.SharedKeys.v34417, maskMove443), (EN.Certificate.SharedKeys.v42387,
       maskMove833)]⟩,
     ⟨(blockIndex 118), (blockIndex 278), mark118, mark278, template223, [
       (EN.Certificate.SharedKeys.v34400, maskMove445), (EN.Certificate.SharedKeys.v42345,
       maskMove833)]⟩,
     ⟨(blockIndex 118), (blockIndex 280), mark118, mark280, template223, [
       (EN.Certificate.SharedKeys.v34416, maskMove443), (EN.Certificate.SharedKeys.v42377,
       maskMove833)]⟩,
     ⟨(blockIndex 118), (blockIndex 281), mark118, mark281, template224, [
       (EN.Certificate.SharedKeys.v34408, maskMove454), (EN.Certificate.SharedKeys.v42366,
       maskMove849)]⟩] (by checked_rfl)

end Representatives3520

namespace Representatives3552


open EN.Certificate.ReplayGluingRows.Block333

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block333.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block333.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block333.Templates.Part0006

open EN.Certificate.ReplayFlagActions.Block333.Templates.Part0007

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 118), (blockIndex 283), mark118, mark283, template224, [
      (EN.Certificate.SharedKeys.v34419, maskMove454), (EN.Certificate.SharedKeys.v42388,
      maskMove849)]⟩,
     ⟨(blockIndex 118), (blockIndex 284), mark118, mark284, template224, [
       (EN.Certificate.SharedKeys.v34401, maskMove454), (EN.Certificate.SharedKeys.v42357,
       maskMove849)]⟩,
     ⟨(blockIndex 118), (blockIndex 286), mark118, mark286, template224, [
       (EN.Certificate.SharedKeys.v34417, maskMove454), (EN.Certificate.SharedKeys.v42387,
       maskMove849)]⟩,
     ⟨(blockIndex 118), (blockIndex 287), mark118, mark287, template224, [
       (EN.Certificate.SharedKeys.v34420, maskMove454), (EN.Certificate.SharedKeys.v42382,
       maskMove849)]⟩,
     ⟨(blockIndex 118), (blockIndex 288), mark118, mark288, template224, [
       (EN.Certificate.SharedKeys.v34401, maskMove456), (EN.Certificate.SharedKeys.v42346,
       maskMove849)]⟩,
     ⟨(blockIndex 118), (blockIndex 290), mark118, mark290, template224, [
       (EN.Certificate.SharedKeys.v34417, maskMove456), (EN.Certificate.SharedKeys.v42378,
       maskMove849)]⟩,
     ⟨(blockIndex 118), (blockIndex 291), mark118, mark291, template225, [
       (EN.Certificate.SharedKeys.v40568, maskMove462), (EN.Certificate.SharedKeys.v42889,
       maskMove853)]⟩,
     ⟨(blockIndex 118), (blockIndex 293), mark118, mark293, template225, [
       (EN.Certificate.SharedKeys.v40582, maskMove462), (EN.Certificate.SharedKeys.v42892,
       maskMove853)]⟩,
     ⟨(blockIndex 118), (blockIndex 294), mark118, mark294, template225, [
       (EN.Certificate.SharedKeys.v40580, maskMove462), (EN.Certificate.SharedKeys.v42878,
       maskMove853)]⟩,
     ⟨(blockIndex 118), (blockIndex 295), mark118, mark295, template225, [
       (EN.Certificate.SharedKeys.v40569, maskMove464), (EN.Certificate.SharedKeys.v42891,
       maskMove854)]⟩,
     ⟨(blockIndex 118), (blockIndex 297), mark118, mark297, template225, [
       (EN.Certificate.SharedKeys.v40583, maskMove462), (EN.Certificate.SharedKeys.v42893,
       maskMove853)]⟩,
     ⟨(blockIndex 118), (blockIndex 298), mark118, mark298, template225, [
       (EN.Certificate.SharedKeys.v40581, maskMove464), (EN.Certificate.SharedKeys.v42880,
       maskMove854)]⟩,
     ⟨(blockIndex 118), (blockIndex 299), mark118, mark299, template225, [
       (EN.Certificate.SharedKeys.v40558, maskMove462), (EN.Certificate.SharedKeys.v42881,
       maskMove855)]⟩,
     ⟨(blockIndex 118), (blockIndex 301), mark118, mark301, template225, [
       (EN.Certificate.SharedKeys.v40577, maskMove462), (EN.Certificate.SharedKeys.v42886,
       maskMove855)]⟩,
     ⟨(blockIndex 122), (blockIndex 122), mark122, mark122, template210, [
       (EN.Certificate.SharedKeys.v20665, maskMove263), (EN.Certificate.SharedKeys.v35456,
       maskMove625)]⟩,
     ⟨(blockIndex 122), (blockIndex 123), mark122, mark123, template210, [
       (EN.Certificate.SharedKeys.v20667, maskMove263), (EN.Certificate.SharedKeys.v35459,
       maskMove625)]⟩,
     ⟨(blockIndex 122), (blockIndex 124), mark122, mark124, template211, [
       (EN.Certificate.SharedKeys.v29907, maskMove265), (EN.Certificate.SharedKeys.v40382,
       maskMove628)]⟩,
     ⟨(blockIndex 122), (blockIndex 125), mark122, mark125, template211, [
       (EN.Certificate.SharedKeys.v29911, maskMove266), (EN.Certificate.SharedKeys.v40383,
       maskMove629)]⟩,
     ⟨(blockIndex 122), (blockIndex 126), mark122, mark126, template211, [
       (EN.Certificate.SharedKeys.v29933, maskMove265), (EN.Certificate.SharedKeys.v40389,
       maskMove628)]⟩,
     ⟨(blockIndex 122), (blockIndex 127), mark122, mark127, template211, [
       (EN.Certificate.SharedKeys.v29934, maskMove265), (EN.Certificate.SharedKeys.v40372,
       maskMove628)]⟩,
     ⟨(blockIndex 122), (blockIndex 128), mark122, mark128, template211, [
       (EN.Certificate.SharedKeys.v29917, maskMove265), (EN.Certificate.SharedKeys.v40396,
       maskMove628)]⟩,
     ⟨(blockIndex 122), (blockIndex 129), mark122, mark129, template211, [
       (EN.Certificate.SharedKeys.v29920, maskMove266), (EN.Certificate.SharedKeys.v40397,
       maskMove629)]⟩,
     ⟨(blockIndex 122), (blockIndex 130), mark122, mark130, template211, [
       (EN.Certificate.SharedKeys.v29935, maskMove265), (EN.Certificate.SharedKeys.v40401,
       maskMove628)]⟩,
     ⟨(blockIndex 122), (blockIndex 131), mark122, mark131, template211, [
       (EN.Certificate.SharedKeys.v29925, maskMove265), (EN.Certificate.SharedKeys.v40407,
       maskMove628)]⟩,
     ⟨(blockIndex 122), (blockIndex 132), mark122, mark132, template211, [
       (EN.Certificate.SharedKeys.v29927, maskMove266), (EN.Certificate.SharedKeys.v40408,
       maskMove629)]⟩,
     ⟨(blockIndex 122), (blockIndex 142), mark122, mark142, template213, [
       (EN.Certificate.SharedKeys.v37498, maskMove276), (EN.Certificate.SharedKeys.v40568,
       maskMove637)]⟩,
     ⟨(blockIndex 122), (blockIndex 143), mark122, mark143, template213, [
       (EN.Certificate.SharedKeys.v37501, maskMove277), (EN.Certificate.SharedKeys.v40569,
       maskMove638)]⟩,
     ⟨(blockIndex 122), (blockIndex 144), mark122, mark144, template213, [
       (EN.Certificate.SharedKeys.v37510, maskMove274), (EN.Certificate.SharedKeys.v40574,
       maskMove637)]⟩,
     ⟨(blockIndex 122), (blockIndex 145), mark122, mark145, template213, [
       (EN.Certificate.SharedKeys.v37507, maskMove274), (EN.Certificate.SharedKeys.v40558,
       maskMove637)]⟩,
     ⟨(blockIndex 122), (blockIndex 150), mark122, mark150, template213, [
       (EN.Certificate.SharedKeys.v37503, maskMove276), (EN.Certificate.SharedKeys.v40580,
       maskMove637)]⟩,
     ⟨(blockIndex 122), (blockIndex 151), mark122, mark151, template213, [
       (EN.Certificate.SharedKeys.v37505, maskMove277), (EN.Certificate.SharedKeys.v40581,
       maskMove638)]⟩,
     ⟨(blockIndex 122), (blockIndex 196), mark122, mark196, template214, [
       (EN.Certificate.SharedKeys.v21174, maskMove321), (EN.Certificate.SharedKeys.v36141,
       maskMove675)]⟩] (by checked_rfl)

end Representatives3552

end EN.Certificate.ReplayFlagActions.Block333
end
end
end
end
