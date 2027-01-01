/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Replay.Batches.GroupedProofsBlock339.B0024.FirstHalf

public import LeanPool.ErdosNesetril.Replay.FlagShapes.ShapePage338345
meta import LeanPool.ErdosNesetril.Replay.KernelRfl
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block339.Flags
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions
public import LeanPool.ErdosNesetril.Certificate.ReplayObjectiveWitness
public import LeanPool.ErdosNesetril.Certificate.ReplayDirectWitness
public import LeanPool.ErdosNesetril.Certificate.ReplayCompactTargets
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum7
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part039
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part046
public import LeanPool.ErdosNesetril.Certificate.ReplayPreparedTargets
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0044287
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0044539
public import LeanPool.ErdosNesetril.Certificate.ReplayFastTargetImages
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0044536
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0044539
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0048115
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0048565
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0048627
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0048754
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0048756
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0048828
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0114034
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0114040
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0114169
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0120383
public import LeanPool.ErdosNesetril.Certificate.ReplayRepresentativeBuilders
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock339FlagMarksPart.B0000
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock339MaskMovesPart.B0000
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock339MaskMovesPart.B0001
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock339TemplatesPart.B0000
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0045055
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0065468
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0111991
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0111981
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0120570
public import LeanPool.ErdosNesetril.Replay.Keys.P036
public import LeanPool.ErdosNesetril.Replay.Keys.P048
public import LeanPool.ErdosNesetril.Replay.Keys.P049
public import LeanPool.ErdosNesetril.Replay.Keys.P052
public import LeanPool.ErdosNesetril.Replay.Keys.P055
public import LeanPool.ErdosNesetril.Replay.Keys.P061
public import LeanPool.ErdosNesetril.Replay.Keys.P064
public import LeanPool.ErdosNesetril.Replay.Keys.P066
public import LeanPool.ErdosNesetril.Replay.Keys.P067
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions.Block339.FlagMarks.Part012
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part032
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part075
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0044470
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0048694
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0113657
public import LeanPool.ErdosNesetril.Replay.Keys.P035
public import LeanPool.ErdosNesetril.Replay.Keys.P053
public import LeanPool.ErdosNesetril.Replay.Keys.P063
public import LeanPool.ErdosNesetril.Replay.Keys.P068
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum5
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum6
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part002
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part005
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part007
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part008
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part010
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part011
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part053
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part060
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0040698
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part012
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part013
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part008
public import LeanPool.ErdosNesetril.Replay.Keys.P005
public import LeanPool.ErdosNesetril.Replay.Keys.P010
public import LeanPool.ErdosNesetril.Replay.Keys.P011
public import LeanPool.ErdosNesetril.Replay.Keys.P013
public import LeanPool.ErdosNesetril.Replay.Keys.P015
public import LeanPool.ErdosNesetril.Replay.Keys.P017
public import LeanPool.ErdosNesetril.Replay.Keys.P039
public import LeanPool.ErdosNesetril.Replay.Keys.P040
public import LeanPool.ErdosNesetril.Replay.Keys.P041
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0059132
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0061176
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0259965
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0375919
public import LeanPool.ErdosNesetril.Replay.Keys.P058
public import LeanPool.ErdosNesetril.Replay.Keys.P071
public import LeanPool.ErdosNesetril.Replay.Keys.P072
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0376319
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0380407
public import LeanPool.ErdosNesetril.Replay.Keys.P073
public import LeanPool.ErdosNesetril.Replay.Keys.P074
public import LeanPool.ErdosNesetril.Replay.Keys.P012
public import LeanPool.ErdosNesetril.Replay.Keys.P016
public import LeanPool.ErdosNesetril.Replay.Keys.P018
public import LeanPool.ErdosNesetril.Replay.Keys.P019
public import LeanPool.ErdosNesetril.Replay.Keys.P022
public import LeanPool.ErdosNesetril.Replay.Keys.P023
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0048892
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0120831
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0128831
public import LeanPool.ErdosNesetril.Replay.Keys.P037
public import LeanPool.ErdosNesetril.Replay.Keys.P056
public import LeanPool.ErdosNesetril.Replay.Keys.P059
public import LeanPool.ErdosNesetril.Replay.Keys.P069
public import LeanPool.ErdosNesetril.Replay.Keys.P070
public import LeanPool.ErdosNesetril.Replay.Keys.P020
public import LeanPool.ErdosNesetril.Replay.Keys.P024
public import LeanPool.ErdosNesetril.Replay.Keys.P025
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0384699
public import LeanPool.ErdosNesetril.Replay.Keys.P075
public import LeanPool.ErdosNesetril.Replay.Keys.P054
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part019
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part010
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part018
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part025
public import LeanPool.ErdosNesetril.Replay.Keys.P026
public import LeanPool.ErdosNesetril.Replay.Keys.P029
public import LeanPool.ErdosNesetril.Replay.Keys.P030
public import LeanPool.ErdosNesetril.Replay.Keys.P031
public import LeanPool.ErdosNesetril.Replay.Keys.P038
public import LeanPool.ErdosNesetril.Replay.Keys.P065

/-! Check a batch of rooted flag data and its contribution to the gluing sum. -/

@[expose] public section
section
section
noncomputable section
section
end
end
end

section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives21696


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0011

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0012

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0015

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 211), (blockIndex 242), mark211, mark242, template497, [
      (EN.Certificate.SharedKeys.v42075, maskMove715), (EN.Certificate.SharedKeys.v42920,
      maskMove1514)]⟩,
     ⟨(blockIndex 211), (blockIndex 243), mark211, mark243, template498, [
       (EN.Certificate.SharedKeys.v36183, maskMove721), (EN.Certificate.SharedKeys.v42169,
       maskMove1520)]⟩,
     ⟨(blockIndex 211), (blockIndex 244), mark211, mark244, template498, [
       (EN.Certificate.SharedKeys.v36185, maskMove721), (EN.Certificate.SharedKeys.v42180,
       maskMove1520)]⟩,
     ⟨(blockIndex 211), (blockIndex 245), mark211, mark245, template498, [
       (EN.Certificate.SharedKeys.v36187, maskMove721), (EN.Certificate.SharedKeys.v42186,
       maskMove1520)]⟩,
     ⟨(blockIndex 211), (blockIndex 246), mark211, mark246, template498, [
       (EN.Certificate.SharedKeys.v36167, maskMove721), (EN.Certificate.SharedKeys.v42136,
       maskMove1520)]⟩,
     ⟨(blockIndex 211), (blockIndex 247), mark211, mark247, template498, [
       (EN.Certificate.SharedKeys.v36182, maskMove721), (EN.Certificate.SharedKeys.v42178,
       maskMove1520)]⟩,
     ⟨(blockIndex 211), (blockIndex 248), mark211, mark248, template498, [
       (EN.Certificate.SharedKeys.v36175, maskMove721), (EN.Certificate.SharedKeys.v42148,
       maskMove1520)]⟩,
     ⟨(blockIndex 211), (blockIndex 249), mark211, mark249, template498, [
       (EN.Certificate.SharedKeys.v36184, maskMove721), (EN.Certificate.SharedKeys.v42181,
       maskMove1520)]⟩,
     ⟨(blockIndex 211), (blockIndex 250), mark211, mark250, template498, [
       (EN.Certificate.SharedKeys.v36188, maskMove721), (EN.Certificate.SharedKeys.v42184,
       maskMove1520)]⟩,
     ⟨(blockIndex 211), (blockIndex 251), mark211, mark251, template498, [
       (EN.Certificate.SharedKeys.v36186, maskMove721), (EN.Certificate.SharedKeys.v42182,
       maskMove1520)]⟩,
     ⟨(blockIndex 211), (blockIndex 252), mark211, mark252, template499, [
       (EN.Certificate.SharedKeys.v42159, maskMove725), (EN.Certificate.SharedKeys.v42999,
       maskMove1523)]⟩,
     ⟨(blockIndex 211), (blockIndex 253), mark211, mark253, template499, [
       (EN.Certificate.SharedKeys.v42179, maskMove725), (EN.Certificate.SharedKeys.v43006,
       maskMove1523)]⟩,
     ⟨(blockIndex 211), (blockIndex 254), mark211, mark254, template499, [
       (EN.Certificate.SharedKeys.v42185, maskMove725), (EN.Certificate.SharedKeys.v43008,
       maskMove1523)]⟩,
     ⟨(blockIndex 211), (blockIndex 255), mark211, mark255, template499, [
       (EN.Certificate.SharedKeys.v42183, maskMove725), (EN.Certificate.SharedKeys.v42978,
       maskMove1523)]⟩,
     ⟨(blockIndex 211), (blockIndex 256), mark211, mark256, template499, [
       (EN.Certificate.SharedKeys.v42136, maskMove725), (EN.Certificate.SharedKeys.v42993,
       maskMove1523)]⟩,
     ⟨(blockIndex 211), (blockIndex 257), mark211, mark257, template499, [
       (EN.Certificate.SharedKeys.v42178, maskMove725), (EN.Certificate.SharedKeys.v43005,
       maskMove1523)]⟩,
     ⟨(blockIndex 211), (blockIndex 258), mark211, mark258, template499, [
       (EN.Certificate.SharedKeys.v42148, maskMove725), (EN.Certificate.SharedKeys.v42959,
       maskMove1523)]⟩,
     ⟨(blockIndex 211), (blockIndex 259), mark211, mark259, template499, [
       (EN.Certificate.SharedKeys.v42181, maskMove725), (EN.Certificate.SharedKeys.v43007,
       maskMove1523)]⟩,
     ⟨(blockIndex 211), (blockIndex 260), mark211, mark260, template499, [
       (EN.Certificate.SharedKeys.v42184, maskMove725), (EN.Certificate.SharedKeys.v42987,
       maskMove1523)]⟩,
     ⟨(blockIndex 211), (blockIndex 261), mark211, mark261, template499, [
       (EN.Certificate.SharedKeys.v42182, maskMove725), (EN.Certificate.SharedKeys.v42968,
       maskMove1523)]⟩,
     ⟨(blockIndex 211), (blockIndex 262), mark211, mark262, template500, [
       (EN.Certificate.SharedKeys.v36199, maskMove753), (EN.Certificate.SharedKeys.v42196,
       maskMove1553)]⟩,
     ⟨(blockIndex 211), (blockIndex 263), mark211, mark263, template500, [
       (EN.Certificate.SharedKeys.v36191, maskMove753), (EN.Certificate.SharedKeys.v42172,
       maskMove1553)]⟩,
     ⟨(blockIndex 211), (blockIndex 264), mark211, mark264, template500, [
       (EN.Certificate.SharedKeys.v36201, maskMove753), (EN.Certificate.SharedKeys.v42207,
       maskMove1553)]⟩,
     ⟨(blockIndex 211), (blockIndex 265), mark211, mark265, template500, [
       (EN.Certificate.SharedKeys.v36169, maskMove753), (EN.Certificate.SharedKeys.v42139,
       maskMove1553)]⟩,
     ⟨(blockIndex 211), (blockIndex 266), mark211, mark266, template500, [
       (EN.Certificate.SharedKeys.v36198, maskMove753), (EN.Certificate.SharedKeys.v42202,
       maskMove1553)]⟩,
     ⟨(blockIndex 211), (blockIndex 267), mark211, mark267, template500, [
       (EN.Certificate.SharedKeys.v36184, maskMove753), (EN.Certificate.SharedKeys.v42181,
       maskMove1553)]⟩,
     ⟨(blockIndex 211), (blockIndex 268), mark211, mark268, template500, [
       (EN.Certificate.SharedKeys.v36177, maskMove753), (EN.Certificate.SharedKeys.v42151,
       maskMove1553)]⟩,
     ⟨(blockIndex 211), (blockIndex 269), mark211, mark269, template500, [
       (EN.Certificate.SharedKeys.v36202, maskMove753), (EN.Certificate.SharedKeys.v42205,
       maskMove1553)]⟩,
     ⟨(blockIndex 211), (blockIndex 270), mark211, mark270, template500, [
       (EN.Certificate.SharedKeys.v36200, maskMove753), (EN.Certificate.SharedKeys.v42203,
       maskMove1553)]⟩,
     ⟨(blockIndex 211), (blockIndex 271), mark211, mark271, template501, [
       (EN.Certificate.SharedKeys.v42189, maskMove757), (EN.Certificate.SharedKeys.v43011,
       maskMove1556)]⟩,
     ⟨(blockIndex 211), (blockIndex 272), mark211, mark272, template501, [
       (EN.Certificate.SharedKeys.v42162, maskMove757), (EN.Certificate.SharedKeys.v43002,
       maskMove1556)]⟩,
     ⟨(blockIndex 211), (blockIndex 273), mark211, mark273, template501, [
       (EN.Certificate.SharedKeys.v42206, maskMove757), (EN.Certificate.SharedKeys.v43015,
       maskMove1556)]⟩] (by checked_rfl)

end Representatives21696

namespace Representatives21728


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0011

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0012

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0015

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 211), (blockIndex 274), mark211, mark274, template501, [
      (EN.Certificate.SharedKeys.v42204, maskMove757), (EN.Certificate.SharedKeys.v42981,
      maskMove1556)]⟩,
     ⟨(blockIndex 211), (blockIndex 275), mark211, mark275, template501, [
       (EN.Certificate.SharedKeys.v42139, maskMove757), (EN.Certificate.SharedKeys.v42995,
       maskMove1556)]⟩,
     ⟨(blockIndex 211), (blockIndex 276), mark211, mark276, template501, [
       (EN.Certificate.SharedKeys.v42202, maskMove757), (EN.Certificate.SharedKeys.v43014,
       maskMove1556)]⟩,
     ⟨(blockIndex 211), (blockIndex 277), mark211, mark277, template501, [
       (EN.Certificate.SharedKeys.v42181, maskMove757), (EN.Certificate.SharedKeys.v43007,
       maskMove1556)]⟩,
     ⟨(blockIndex 211), (blockIndex 278), mark211, mark278, template501, [
       (EN.Certificate.SharedKeys.v42151, maskMove757), (EN.Certificate.SharedKeys.v42961,
       maskMove1556)]⟩,
     ⟨(blockIndex 211), (blockIndex 279), mark211, mark279, template501, [
       (EN.Certificate.SharedKeys.v42205, maskMove757), (EN.Certificate.SharedKeys.v42989,
       maskMove1556)]⟩,
     ⟨(blockIndex 211), (blockIndex 280), mark211, mark280, template501, [
       (EN.Certificate.SharedKeys.v42203, maskMove757), (EN.Certificate.SharedKeys.v42970,
       maskMove1556)]⟩,
     ⟨(blockIndex 211), (blockIndex 281), mark211, mark281, template502, [
       (EN.Certificate.SharedKeys.v36433, maskMove760), (EN.Certificate.SharedKeys.v42424,
       maskMove1560)]⟩,
     ⟨(blockIndex 211), (blockIndex 282), mark211, mark282, template502, [
       (EN.Certificate.SharedKeys.v36435, maskMove760), (EN.Certificate.SharedKeys.v42426,
       maskMove1561)]⟩,
     ⟨(blockIndex 211), (blockIndex 283), mark211, mark283, template502, [
       (EN.Certificate.SharedKeys.v36437, maskMove760), (EN.Certificate.SharedKeys.v42438,
       maskMove1560)]⟩,
     ⟨(blockIndex 211), (blockIndex 284), mark211, mark284, template502, [
       (EN.Certificate.SharedKeys.v36418, maskMove760), (EN.Certificate.SharedKeys.v42393,
       maskMove1560)]⟩,
     ⟨(blockIndex 211), (blockIndex 285), mark211, mark285, template502, [
       (EN.Certificate.SharedKeys.v36432, maskMove760), (EN.Certificate.SharedKeys.v42432,
       maskMove1560)]⟩,
     ⟨(blockIndex 211), (blockIndex 286), mark211, mark286, template502, [
       (EN.Certificate.SharedKeys.v36424, maskMove760), (EN.Certificate.SharedKeys.v42402,
       maskMove1560)]⟩,
     ⟨(blockIndex 211), (blockIndex 287), mark211, mark287, template502, [
       (EN.Certificate.SharedKeys.v36434, maskMove760), (EN.Certificate.SharedKeys.v42433,
       maskMove1560)]⟩,
     ⟨(blockIndex 211), (blockIndex 288), mark211, mark288, template502, [
       (EN.Certificate.SharedKeys.v36427, maskMove761), (EN.Certificate.SharedKeys.v42406,
       maskMove1561)]⟩,
     ⟨(blockIndex 211), (blockIndex 289), mark211, mark289, template502, [
       (EN.Certificate.SharedKeys.v36438, maskMove760), (EN.Certificate.SharedKeys.v42436,
       maskMove1560)]⟩,
     ⟨(blockIndex 211), (blockIndex 290), mark211, mark290, template502, [
       (EN.Certificate.SharedKeys.v36436, maskMove760), (EN.Certificate.SharedKeys.v42434,
       maskMove1560)]⟩,
     ⟨(blockIndex 211), (blockIndex 291), mark211, mark291, template503, [
       (EN.Certificate.SharedKeys.v42414, maskMove768), (EN.Certificate.SharedKeys.v43056,
       maskMove1564)]⟩,
     ⟨(blockIndex 211), (blockIndex 292), mark211, mark292, template503, [
       (EN.Certificate.SharedKeys.v42417, maskMove769), (EN.Certificate.SharedKeys.v43059,
       maskMove1565)]⟩,
     ⟨(blockIndex 211), (blockIndex 293), mark211, mark293, template503, [
       (EN.Certificate.SharedKeys.v42437, maskMove768), (EN.Certificate.SharedKeys.v43064,
       maskMove1564)]⟩,
     ⟨(blockIndex 211), (blockIndex 294), mark211, mark294, template503, [
       (EN.Certificate.SharedKeys.v42435, maskMove768), (EN.Certificate.SharedKeys.v43042,
       maskMove1564)]⟩,
     ⟨(blockIndex 211), (blockIndex 295), mark211, mark295, template503, [
       (EN.Certificate.SharedKeys.v42393, maskMove768), (EN.Certificate.SharedKeys.v43052,
       maskMove1564)]⟩,
     ⟨(blockIndex 211), (blockIndex 296), mark211, mark296, template503, [
       (EN.Certificate.SharedKeys.v42432, maskMove768), (EN.Certificate.SharedKeys.v43062,
       maskMove1564)]⟩,
     ⟨(blockIndex 211), (blockIndex 297), mark211, mark297, template503, [
       (EN.Certificate.SharedKeys.v42402, maskMove768), (EN.Certificate.SharedKeys.v43025,
       maskMove1564)]⟩,
     ⟨(blockIndex 211), (blockIndex 298), mark211, mark298, template503, [
       (EN.Certificate.SharedKeys.v42433, maskMove768), (EN.Certificate.SharedKeys.v43063,
       maskMove1564)]⟩,
     ⟨(blockIndex 211), (blockIndex 299), mark211, mark299, template503, [
       (EN.Certificate.SharedKeys.v42406, maskMove769), (EN.Certificate.SharedKeys.v43027,
       maskMove1565)]⟩,
     ⟨(blockIndex 211), (blockIndex 300), mark211, mark300, template503, [
       (EN.Certificate.SharedKeys.v42436, maskMove768), (EN.Certificate.SharedKeys.v43048,
       maskMove1564)]⟩,
     ⟨(blockIndex 211), (blockIndex 301), mark211, mark301, template503, [
       (EN.Certificate.SharedKeys.v42434, maskMove768), (EN.Certificate.SharedKeys.v43034,
       maskMove1564)]⟩,
     ⟨(blockIndex 212), (blockIndex 212), mark212, mark212, template494, [
       (EN.Certificate.SharedKeys.v21404, maskMove671), (EN.Certificate.SharedKeys.v34430,
       maskMove1462)]⟩,
     ⟨(blockIndex 212), (blockIndex 214), mark212, mark214, template494, [
       (EN.Certificate.SharedKeys.v21407, maskMove670), (EN.Certificate.SharedKeys.v34434,
       maskMove1462)]⟩,
     ⟨(blockIndex 212), (blockIndex 215), mark212, mark215, template494, [
       (EN.Certificate.SharedKeys.v21410, maskMove670), (EN.Certificate.SharedKeys.v34438,
       maskMove1462)]⟩,
     ⟨(blockIndex 212), (blockIndex 216), mark212, mark216, template495, [
       (EN.Certificate.SharedKeys.v34431, maskMove672), (EN.Certificate.SharedKeys.v40601,
       maskMove1465)]⟩] (by checked_rfl)

end Representatives21728

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives2176


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0001

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0002

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 13), (blockIndex 177), mark13, mark177, template59, [
      (EN.Certificate.SharedKeys.v09823, maskMove44)]⟩,
     ⟨(blockIndex 13), (blockIndex 178), mark13, mark178, template59, [
       (EN.Certificate.SharedKeys.v09816, maskMove44)]⟩,
     ⟨(blockIndex 13), (blockIndex 179), mark13, mark179, template59, [
       (EN.Certificate.SharedKeys.v09837, maskMove44)]⟩,
     ⟨(blockIndex 13), (blockIndex 180), mark13, mark180, template59, [
       (EN.Certificate.SharedKeys.v09851, maskMove44)]⟩,
     ⟨(blockIndex 13), (blockIndex 181), mark13, mark181, template60, [
       (EN.Certificate.SharedKeys.v12597, maskMove46)]⟩,
     ⟨(blockIndex 13), (blockIndex 182), mark13, mark182, template60, [
       (EN.Certificate.SharedKeys.v12618, maskMove46)]⟩,
     ⟨(blockIndex 13), (blockIndex 183), mark13, mark183, template60, [
       (EN.Certificate.SharedKeys.v12636, maskMove46)]⟩,
     ⟨(blockIndex 13), (blockIndex 184), mark13, mark184, template60, [
       (EN.Certificate.SharedKeys.v12631, maskMove46)]⟩,
     ⟨(blockIndex 13), (blockIndex 185), mark13, mark185, template60, [
       (EN.Certificate.SharedKeys.v12590, maskMove46)]⟩,
     ⟨(blockIndex 13), (blockIndex 186), mark13, mark186, template60, [
       (EN.Certificate.SharedKeys.v12611, maskMove46)]⟩,
     ⟨(blockIndex 13), (blockIndex 187), mark13, mark187, template60, [
       (EN.Certificate.SharedKeys.v12604, maskMove46)]⟩,
     ⟨(blockIndex 13), (blockIndex 188), mark13, mark188, template60, [
       (EN.Certificate.SharedKeys.v12625, maskMove46)]⟩,
     ⟨(blockIndex 13), (blockIndex 189), mark13, mark189, template60, [
       (EN.Certificate.SharedKeys.v12643, maskMove46)]⟩,
     ⟨(blockIndex 13), (blockIndex 207), mark13, mark207, template63, [
       (EN.Certificate.SharedKeys.v10979, maskMove50)]⟩,
     ⟨(blockIndex 13), (blockIndex 209), mark13, mark209, template63, [
       (EN.Certificate.SharedKeys.v10992, maskMove50)]⟩,
     ⟨(blockIndex 13), (blockIndex 210), mark13, mark210, template63, [
       (EN.Certificate.SharedKeys.v10973, maskMove52)]⟩,
     ⟨(blockIndex 13), (blockIndex 211), mark13, mark211, template63, [
       (EN.Certificate.SharedKeys.v10985, maskMove52)]⟩,
     ⟨(blockIndex 13), (blockIndex 212), mark13, mark212, template63, [
       (EN.Certificate.SharedKeys.v10978, maskMove52)]⟩,
     ⟨(blockIndex 13), (blockIndex 215), mark13, mark215, template63, [
       (EN.Certificate.SharedKeys.v10991, maskMove52)]⟩,
     ⟨(blockIndex 13), (blockIndex 216), mark13, mark216, template64, [
       (EN.Certificate.SharedKeys.v13398, maskMove58)]⟩,
     ⟨(blockIndex 13), (blockIndex 218), mark13, mark218, template64, [
       (EN.Certificate.SharedKeys.v13414, maskMove58)]⟩,
     ⟨(blockIndex 13), (blockIndex 219), mark13, mark219, template64, [
       (EN.Certificate.SharedKeys.v13409, maskMove60)]⟩,
     ⟨(blockIndex 13), (blockIndex 220), mark13, mark220, template64, [
       (EN.Certificate.SharedKeys.v13392, maskMove60)]⟩,
     ⟨(blockIndex 13), (blockIndex 221), mark13, mark221, template64, [
       (EN.Certificate.SharedKeys.v13404, maskMove60)]⟩,
     ⟨(blockIndex 13), (blockIndex 222), mark13, mark222, template64, [
       (EN.Certificate.SharedKeys.v13397, maskMove60)]⟩,
     ⟨(blockIndex 13), (blockIndex 225), mark13, mark225, template64, [
       (EN.Certificate.SharedKeys.v13413, maskMove60)]⟩,
     ⟨(blockIndex 13), (blockIndex 226), mark13, mark226, template65, [
       (EN.Certificate.SharedKeys.v12795, maskMove62)]⟩,
     ⟨(blockIndex 13), (blockIndex 228), mark13, mark228, template65, [
       (EN.Certificate.SharedKeys.v12817, maskMove62)]⟩,
     ⟨(blockIndex 13), (blockIndex 229), mark13, mark229, template65, [
       (EN.Certificate.SharedKeys.v12829, maskMove64)]⟩,
     ⟨(blockIndex 13), (blockIndex 230), mark13, mark230, template65, [
       (EN.Certificate.SharedKeys.v12793, maskMove64)]⟩,
     ⟨(blockIndex 13), (blockIndex 232), mark13, mark232, template65, [
       (EN.Certificate.SharedKeys.v12815, maskMove64)]⟩,
     ⟨(blockIndex 13), (blockIndex 233), mark13, mark233, template65, [
       (EN.Certificate.SharedKeys.v12825, maskMove64)]⟩] (by checked_rfl)

end Representatives2176

namespace Representatives2208


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0002

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 13), (blockIndex 234), mark13, mark234, template66, [
      (EN.Certificate.SharedKeys.v12928, maskMove66)]⟩,
     ⟨(blockIndex 13), (blockIndex 236), mark13, mark236, template66, [
       (EN.Certificate.SharedKeys.v12959, maskMove66)]⟩,
     ⟨(blockIndex 13), (blockIndex 237), mark13, mark237, template66, [
       (EN.Certificate.SharedKeys.v12873, maskMove66)]⟩,
     ⟨(blockIndex 13), (blockIndex 238), mark13, mark238, template66, [
       (EN.Certificate.SharedKeys.v13029, maskMove66)]⟩,
     ⟨(blockIndex 13), (blockIndex 239), mark13, mark239, template66, [
       (EN.Certificate.SharedKeys.v13023, maskMove66)]⟩,
     ⟨(blockIndex 13), (blockIndex 241), mark13, mark241, template66, [
       (EN.Certificate.SharedKeys.v12984, maskMove66)]⟩,
     ⟨(blockIndex 13), (blockIndex 242), mark13, mark242, template66, [
       (EN.Certificate.SharedKeys.v13003, maskMove66)]⟩,
     ⟨(blockIndex 13), (blockIndex 243), mark13, mark243, template67, [
       (EN.Certificate.SharedKeys.v13511, maskMove68)]⟩,
     ⟨(blockIndex 13), (blockIndex 244), mark13, mark244, template67, [
       (EN.Certificate.SharedKeys.v13558, maskMove68)]⟩,
     ⟨(blockIndex 13), (blockIndex 245), mark13, mark245, template67, [
       (EN.Certificate.SharedKeys.v13591, maskMove68)]⟩,
     ⟨(blockIndex 13), (blockIndex 246), mark13, mark246, template67, [
       (EN.Certificate.SharedKeys.v13604, maskMove69)]⟩,
     ⟨(blockIndex 13), (blockIndex 247), mark13, mark247, template67, [
       (EN.Certificate.SharedKeys.v13610, maskMove69)]⟩,
     ⟨(blockIndex 13), (blockIndex 248), mark13, mark248, template67, [
       (EN.Certificate.SharedKeys.v13503, maskMove69)]⟩,
     ⟨(blockIndex 13), (blockIndex 249), mark13, mark249, template67, [
       (EN.Certificate.SharedKeys.v13616, maskMove69)]⟩,
     ⟨(blockIndex 13), (blockIndex 250), mark13, mark250, template67, [
       (EN.Certificate.SharedKeys.v13550, maskMove69)]⟩,
     ⟨(blockIndex 13), (blockIndex 251), mark13, mark251, template67, [
       (EN.Certificate.SharedKeys.v13583, maskMove69)]⟩,
     ⟨(blockIndex 13), (blockIndex 252), mark13, mark252, template68, [
       (EN.Certificate.SharedKeys.v13714, maskMove70)]⟩,
     ⟨(blockIndex 13), (blockIndex 253), mark13, mark253, template68, [
       (EN.Certificate.SharedKeys.v13761, maskMove70)]⟩,
     ⟨(blockIndex 13), (blockIndex 254), mark13, mark254, template68, [
       (EN.Certificate.SharedKeys.v13794, maskMove70)]⟩,
     ⟨(blockIndex 13), (blockIndex 255), mark13, mark255, template68, [
       (EN.Certificate.SharedKeys.v13654, maskMove71)]⟩,
     ⟨(blockIndex 13), (blockIndex 256), mark13, mark256, template68, [
       (EN.Certificate.SharedKeys.v13807, maskMove71)]⟩,
     ⟨(blockIndex 13), (blockIndex 257), mark13, mark257, template68, [
       (EN.Certificate.SharedKeys.v13813, maskMove71)]⟩,
     ⟨(blockIndex 13), (blockIndex 258), mark13, mark258, template68, [
       (EN.Certificate.SharedKeys.v13706, maskMove71)]⟩,
     ⟨(blockIndex 13), (blockIndex 259), mark13, mark259, template68, [
       (EN.Certificate.SharedKeys.v13819, maskMove71)]⟩,
     ⟨(blockIndex 13), (blockIndex 260), mark13, mark260, template68, [
       (EN.Certificate.SharedKeys.v13753, maskMove71)]⟩,
     ⟨(blockIndex 13), (blockIndex 261), mark13, mark261, template68, [
       (EN.Certificate.SharedKeys.v13786, maskMove71)]⟩,
     ⟨(blockIndex 13), (blockIndex 281), mark13, mark281, template71, [
       (EN.Certificate.SharedKeys.v13990, maskMove76)]⟩,
     ⟨(blockIndex 13), (blockIndex 283), mark13, mark283, template71, [
       (EN.Certificate.SharedKeys.v14016, maskMove76)]⟩,
     ⟨(blockIndex 13), (blockIndex 284), mark13, mark284, template71, [
       (EN.Certificate.SharedKeys.v14029, maskMove76)]⟩,
     ⟨(blockIndex 13), (blockIndex 285), mark13, mark285, template71, [
       (EN.Certificate.SharedKeys.v14036, maskMove76)]⟩,
     ⟨(blockIndex 13), (blockIndex 286), mark13, mark286, template71, [
       (EN.Certificate.SharedKeys.v13879, maskMove76)]⟩,
     ⟨(blockIndex 13), (blockIndex 289), mark13, mark289, template71, [
       (EN.Certificate.SharedKeys.v13924, maskMove76)]⟩] (by checked_rfl)

end Representatives2208

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives21760


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0011

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0015

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 212), (blockIndex 217), mark212, mark217, template495, [
      (EN.Certificate.SharedKeys.v34435, maskMove673), (EN.Certificate.SharedKeys.v40604,
      maskMove1467)]⟩,
     ⟨(blockIndex 212), (blockIndex 218), mark212, mark218, template495, [
       (EN.Certificate.SharedKeys.v34445, maskMove672), (EN.Certificate.SharedKeys.v40610,
       maskMove1467)]⟩,
     ⟨(blockIndex 212), (blockIndex 219), mark212, mark219, template495, [
       (EN.Certificate.SharedKeys.v34447, maskMove672), (EN.Certificate.SharedKeys.v40608,
       maskMove1467)]⟩,
     ⟨(blockIndex 212), (blockIndex 220), mark212, mark220, template495, [
       (EN.Certificate.SharedKeys.v34424, maskMove672), (EN.Certificate.SharedKeys.v40586,
       maskMove1467)]⟩,
     ⟨(blockIndex 212), (blockIndex 221), mark212, mark221, template495, [
       (EN.Certificate.SharedKeys.v34442, maskMove672), (EN.Certificate.SharedKeys.v40602,
       maskMove1467)]⟩,
     ⟨(blockIndex 212), (blockIndex 222), mark212, mark222, template495, [
       (EN.Certificate.SharedKeys.v34431, maskMove674), (EN.Certificate.SharedKeys.v40592,
       maskMove1467)]⟩,
     ⟨(blockIndex 212), (blockIndex 223), mark212, mark223, template495, [
       (EN.Certificate.SharedKeys.v34444, maskMove672), (EN.Certificate.SharedKeys.v40605,
       maskMove1467)]⟩,
     ⟨(blockIndex 212), (blockIndex 224), mark212, mark224, template495, [
       (EN.Certificate.SharedKeys.v34435, maskMove675), (EN.Certificate.SharedKeys.v40595,
       maskMove1468)]⟩,
     ⟨(blockIndex 212), (blockIndex 225), mark212, mark225, template495, [
       (EN.Certificate.SharedKeys.v34445, maskMove674), (EN.Certificate.SharedKeys.v40606,
       maskMove1467)]⟩,
     ⟨(blockIndex 212), (blockIndex 226), mark212, mark226, template496, [
       (EN.Certificate.SharedKeys.v35904, maskMove705), (EN.Certificate.SharedKeys.v42065,
       maskMove1510)]⟩,
     ⟨(blockIndex 212), (blockIndex 227), mark212, mark227, template496, [
       (EN.Certificate.SharedKeys.v35906, maskMove707), (EN.Certificate.SharedKeys.v42067,
       maskMove1510)]⟩,
     ⟨(blockIndex 212), (blockIndex 228), mark212, mark228, template496, [
       (EN.Certificate.SharedKeys.v35892, maskMove705), (EN.Certificate.SharedKeys.v42070,
       maskMove1511)]⟩,
     ⟨(blockIndex 212), (blockIndex 229), mark212, mark229, template496, [
       (EN.Certificate.SharedKeys.v35896, maskMove707), (EN.Certificate.SharedKeys.v42059,
       maskMove1511)]⟩,
     ⟨(blockIndex 212), (blockIndex 230), mark212, mark230, template496, [
       (EN.Certificate.SharedKeys.v35899, maskMove707), (EN.Certificate.SharedKeys.v42065,
       maskMove1511)]⟩,
     ⟨(blockIndex 212), (blockIndex 231), mark212, mark231, template496, [
       (EN.Certificate.SharedKeys.v35901, maskMove708), (EN.Certificate.SharedKeys.v42067,
       maskMove1511)]⟩,
     ⟨(blockIndex 212), (blockIndex 232), mark212, mark232, template496, [
       (EN.Certificate.SharedKeys.v35907, maskMove707), (EN.Certificate.SharedKeys.v42070,
       maskMove1510)]⟩,
     ⟨(blockIndex 212), (blockIndex 233), mark212, mark233, template496, [
       (EN.Certificate.SharedKeys.v35885, maskMove707), (EN.Certificate.SharedKeys.v42068,
       maskMove1511)]⟩,
     ⟨(blockIndex 212), (blockIndex 234), mark212, mark234, template497, [
       (EN.Certificate.SharedKeys.v42065, maskMove716), (EN.Certificate.SharedKeys.v42941,
       maskMove1514)]⟩,
     ⟨(blockIndex 212), (blockIndex 235), mark212, mark235, template497, [
       (EN.Certificate.SharedKeys.v42067, maskMove718), (EN.Certificate.SharedKeys.v42944,
       maskMove1516)]⟩,
     ⟨(blockIndex 212), (blockIndex 236), mark212, mark236, template497, [
       (EN.Certificate.SharedKeys.v42078, maskMove716), (EN.Certificate.SharedKeys.v42947,
       maskMove1516)]⟩,
     ⟨(blockIndex 212), (blockIndex 237), mark212, mark237, template497, [
       (EN.Certificate.SharedKeys.v42076, maskMove716), (EN.Certificate.SharedKeys.v42927,
       maskMove1514)]⟩,
     ⟨(blockIndex 212), (blockIndex 238), mark212, mark238, template497, [
       (EN.Certificate.SharedKeys.v42060, maskMove716), (EN.Certificate.SharedKeys.v42937,
       maskMove1516)]⟩,
     ⟨(blockIndex 212), (blockIndex 239), mark212, mark239, template497, [
       (EN.Certificate.SharedKeys.v42072, maskMove715), (EN.Certificate.SharedKeys.v42942,
       maskMove1516)]⟩,
     ⟨(blockIndex 212), (blockIndex 240), mark212, mark240, template497, [
       (EN.Certificate.SharedKeys.v42074, maskMove716), (EN.Certificate.SharedKeys.v42945,
       maskMove1516)]⟩,
     ⟨(blockIndex 212), (blockIndex 241), mark212, mark241, template497, [
       (EN.Certificate.SharedKeys.v42077, maskMove716), (EN.Certificate.SharedKeys.v42933,
       maskMove1516)]⟩,
     ⟨(blockIndex 212), (blockIndex 242), mark212, mark242, template497, [
       (EN.Certificate.SharedKeys.v42075, maskMove716), (EN.Certificate.SharedKeys.v42919,
       maskMove1516)]⟩,
     ⟨(blockIndex 212), (blockIndex 243), mark212, mark243, template498, [
       (EN.Certificate.SharedKeys.v36190, maskMove721), (EN.Certificate.SharedKeys.v42158,
       maskMove1520)]⟩,
     ⟨(blockIndex 212), (blockIndex 244), mark212, mark244, template498, [
       (EN.Certificate.SharedKeys.v36193, maskMove722), (EN.Certificate.SharedKeys.v42161,
       maskMove1520)]⟩,
     ⟨(blockIndex 212), (blockIndex 245), mark212, mark245, template498, [
       (EN.Certificate.SharedKeys.v36196, maskMove722), (EN.Certificate.SharedKeys.v42167,
       maskMove1520)]⟩,
     ⟨(blockIndex 212), (blockIndex 246), mark212, mark246, template498, [
       (EN.Certificate.SharedKeys.v36168, maskMove722), (EN.Certificate.SharedKeys.v42134,
       maskMove1520)]⟩,
     ⟨(blockIndex 212), (blockIndex 247), mark212, mark247, template498, [
       (EN.Certificate.SharedKeys.v36183, maskMove722), (EN.Certificate.SharedKeys.v42159,
       maskMove1520)]⟩,
     ⟨(blockIndex 212), (blockIndex 248), mark212, mark248, template498, [
       (EN.Certificate.SharedKeys.v36176, maskMove722), (EN.Certificate.SharedKeys.v42146,
       maskMove1520)]⟩] (by checked_rfl)

end Representatives21760

namespace Representatives21792


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0011

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0012

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0015

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 212), (blockIndex 249), mark212, mark249, template498, [
      (EN.Certificate.SharedKeys.v36191, maskMove722), (EN.Certificate.SharedKeys.v42162,
      maskMove1520)]⟩,
     ⟨(blockIndex 212), (blockIndex 250), mark212, mark250, template498, [
       (EN.Certificate.SharedKeys.v36197, maskMove722), (EN.Certificate.SharedKeys.v42165,
       maskMove1520)]⟩,
     ⟨(blockIndex 212), (blockIndex 251), mark212, mark251, template498, [
       (EN.Certificate.SharedKeys.v36194, maskMove722), (EN.Certificate.SharedKeys.v42163,
       maskMove1520)]⟩,
     ⟨(blockIndex 212), (blockIndex 252), mark212, mark252, template499, [
       (EN.Certificate.SharedKeys.v42158, maskMove725), (EN.Certificate.SharedKeys.v42998,
       maskMove1523)]⟩,
     ⟨(blockIndex 212), (blockIndex 253), mark212, mark253, template499, [
       (EN.Certificate.SharedKeys.v42170, maskMove725), (EN.Certificate.SharedKeys.v43001,
       maskMove1524)]⟩,
     ⟨(blockIndex 212), (blockIndex 254), mark212, mark254, template499, [
       (EN.Certificate.SharedKeys.v42176, maskMove725), (EN.Certificate.SharedKeys.v43004,
       maskMove1524)]⟩,
     ⟨(blockIndex 212), (blockIndex 255), mark212, mark255, template499, [
       (EN.Certificate.SharedKeys.v42174, maskMove725), (EN.Certificate.SharedKeys.v42977,
       maskMove1523)]⟩,
     ⟨(blockIndex 212), (blockIndex 256), mark212, mark256, template499, [
       (EN.Certificate.SharedKeys.v42135, maskMove725), (EN.Certificate.SharedKeys.v42992,
       maskMove1524)]⟩,
     ⟨(blockIndex 212), (blockIndex 257), mark212, mark257, template499, [
       (EN.Certificate.SharedKeys.v42169, maskMove725), (EN.Certificate.SharedKeys.v42999,
       maskMove1524)]⟩,
     ⟨(blockIndex 212), (blockIndex 258), mark212, mark258, template499, [
       (EN.Certificate.SharedKeys.v42147, maskMove725), (EN.Certificate.SharedKeys.v42958,
       maskMove1524)]⟩,
     ⟨(blockIndex 212), (blockIndex 259), mark212, mark259, template499, [
       (EN.Certificate.SharedKeys.v42172, maskMove725), (EN.Certificate.SharedKeys.v43002,
       maskMove1524)]⟩,
     ⟨(blockIndex 212), (blockIndex 260), mark212, mark260, template499, [
       (EN.Certificate.SharedKeys.v42175, maskMove725), (EN.Certificate.SharedKeys.v42986,
       maskMove1524)]⟩,
     ⟨(blockIndex 212), (blockIndex 261), mark212, mark261, template499, [
       (EN.Certificate.SharedKeys.v42173, maskMove725), (EN.Certificate.SharedKeys.v42967,
       maskMove1524)]⟩,
     ⟨(blockIndex 212), (blockIndex 262), mark212, mark262, template500, [
       (EN.Certificate.SharedKeys.v36204, maskMove753), (EN.Certificate.SharedKeys.v42188,
       maskMove1553)]⟩,
     ⟨(blockIndex 212), (blockIndex 263), mark212, mark263, template500, [
       (EN.Certificate.SharedKeys.v36193, maskMove753), (EN.Certificate.SharedKeys.v42170,
       maskMove1553)]⟩,
     ⟨(blockIndex 212), (blockIndex 264), mark212, mark264, template500, [
       (EN.Certificate.SharedKeys.v36207, maskMove754), (EN.Certificate.SharedKeys.v42194,
       maskMove1553)]⟩,
     ⟨(blockIndex 212), (blockIndex 265), mark212, mark265, template500, [
       (EN.Certificate.SharedKeys.v36170, maskMove754), (EN.Certificate.SharedKeys.v42137,
       maskMove1553)]⟩,
     ⟨(blockIndex 212), (blockIndex 266), mark212, mark266, template500, [
       (EN.Certificate.SharedKeys.v36199, maskMove754), (EN.Certificate.SharedKeys.v42189,
       maskMove1553)]⟩,
     ⟨(blockIndex 212), (blockIndex 267), mark212, mark267, template500, [
       (EN.Certificate.SharedKeys.v36185, maskMove754), (EN.Certificate.SharedKeys.v42179,
       maskMove1553)]⟩,
     ⟨(blockIndex 212), (blockIndex 268), mark212, mark268, template500, [
       (EN.Certificate.SharedKeys.v36178, maskMove754), (EN.Certificate.SharedKeys.v42149,
       maskMove1553)]⟩,
     ⟨(blockIndex 212), (blockIndex 269), mark212, mark269, template500, [
       (EN.Certificate.SharedKeys.v36208, maskMove754), (EN.Certificate.SharedKeys.v42192,
       maskMove1553)]⟩,
     ⟨(blockIndex 212), (blockIndex 270), mark212, mark270, template500, [
       (EN.Certificate.SharedKeys.v36205, maskMove754), (EN.Certificate.SharedKeys.v42190,
       maskMove1553)]⟩,
     ⟨(blockIndex 212), (blockIndex 271), mark212, mark271, template501, [
       (EN.Certificate.SharedKeys.v42188, maskMove757), (EN.Certificate.SharedKeys.v43010,
       maskMove1556)]⟩,
     ⟨(blockIndex 212), (blockIndex 272), mark212, mark272, template501, [
       (EN.Certificate.SharedKeys.v42161, maskMove757), (EN.Certificate.SharedKeys.v43001,
       maskMove1556)]⟩,
     ⟨(blockIndex 212), (blockIndex 273), mark212, mark273, template501, [
       (EN.Certificate.SharedKeys.v42200, maskMove757), (EN.Certificate.SharedKeys.v43013,
       maskMove1557)]⟩,
     ⟨(blockIndex 212), (blockIndex 274), mark212, mark274, template501, [
       (EN.Certificate.SharedKeys.v42198, maskMove757), (EN.Certificate.SharedKeys.v42980,
       maskMove1556)]⟩,
     ⟨(blockIndex 212), (blockIndex 275), mark212, mark275, template501, [
       (EN.Certificate.SharedKeys.v42138, maskMove757), (EN.Certificate.SharedKeys.v42994,
       maskMove1557)]⟩,
     ⟨(blockIndex 212), (blockIndex 276), mark212, mark276, template501, [
       (EN.Certificate.SharedKeys.v42196, maskMove757), (EN.Certificate.SharedKeys.v43011,
       maskMove1557)]⟩,
     ⟨(blockIndex 212), (blockIndex 277), mark212, mark277, template501, [
       (EN.Certificate.SharedKeys.v42180, maskMove757), (EN.Certificate.SharedKeys.v43006,
       maskMove1557)]⟩,
     ⟨(blockIndex 212), (blockIndex 278), mark212, mark278, template501, [
       (EN.Certificate.SharedKeys.v42150, maskMove757), (EN.Certificate.SharedKeys.v42960,
       maskMove1557)]⟩,
     ⟨(blockIndex 212), (blockIndex 279), mark212, mark279, template501, [
       (EN.Certificate.SharedKeys.v42199, maskMove757), (EN.Certificate.SharedKeys.v42988,
       maskMove1557)]⟩,
     ⟨(blockIndex 212), (blockIndex 280), mark212, mark280, template501, [
       (EN.Certificate.SharedKeys.v42197, maskMove757), (EN.Certificate.SharedKeys.v42969,
       maskMove1557)]⟩] (by checked_rfl)

end Representatives21792

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives21824


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0011

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0012

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0015

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 212), (blockIndex 281), mark212, mark281, template502, [
      (EN.Certificate.SharedKeys.v36440, maskMove760), (EN.Certificate.SharedKeys.v42413,
      maskMove1560)]⟩,
     ⟨(blockIndex 212), (blockIndex 282), mark212, mark282, template502, [
       (EN.Certificate.SharedKeys.v36442, maskMove762), (EN.Certificate.SharedKeys.v42416,
       maskMove1560)]⟩,
     ⟨(blockIndex 212), (blockIndex 283), mark212, mark283, template502, [
       (EN.Certificate.SharedKeys.v36445, maskMove762), (EN.Certificate.SharedKeys.v42422,
       maskMove1560)]⟩,
     ⟨(blockIndex 212), (blockIndex 284), mark212, mark284, template502, [
       (EN.Certificate.SharedKeys.v36419, maskMove762), (EN.Certificate.SharedKeys.v42391,
       maskMove1560)]⟩,
     ⟨(blockIndex 212), (blockIndex 285), mark212, mark285, template502, [
       (EN.Certificate.SharedKeys.v36433, maskMove762), (EN.Certificate.SharedKeys.v42414,
       maskMove1560)]⟩,
     ⟨(blockIndex 212), (blockIndex 286), mark212, mark286, template502, [
       (EN.Certificate.SharedKeys.v36425, maskMove762), (EN.Certificate.SharedKeys.v42400,
       maskMove1560)]⟩,
     ⟨(blockIndex 212), (blockIndex 287), mark212, mark287, template502, [
       (EN.Certificate.SharedKeys.v36435, maskMove763), (EN.Certificate.SharedKeys.v42417,
       maskMove1560)]⟩,
     ⟨(blockIndex 212), (blockIndex 288), mark212, mark288, template502, [
       (EN.Certificate.SharedKeys.v36428, maskMove763), (EN.Certificate.SharedKeys.v42404,
       maskMove1561)]⟩,
     ⟨(blockIndex 212), (blockIndex 289), mark212, mark289, template502, [
       (EN.Certificate.SharedKeys.v36446, maskMove762), (EN.Certificate.SharedKeys.v42420,
       maskMove1560)]⟩,
     ⟨(blockIndex 212), (blockIndex 290), mark212, mark290, template502, [
       (EN.Certificate.SharedKeys.v36443, maskMove762), (EN.Certificate.SharedKeys.v42418,
       maskMove1560)]⟩,
     ⟨(blockIndex 212), (blockIndex 291), mark212, mark291, template503, [
       (EN.Certificate.SharedKeys.v42413, maskMove768), (EN.Certificate.SharedKeys.v43055,
       maskMove1564)]⟩,
     ⟨(blockIndex 212), (blockIndex 292), mark212, mark292, template503, [
       (EN.Certificate.SharedKeys.v42416, maskMove769), (EN.Certificate.SharedKeys.v43058,
       maskMove1566)]⟩,
     ⟨(blockIndex 212), (blockIndex 293), mark212, mark293, template503, [
       (EN.Certificate.SharedKeys.v42430, maskMove768), (EN.Certificate.SharedKeys.v43061,
       maskMove1566)]⟩,
     ⟨(blockIndex 212), (blockIndex 294), mark212, mark294, template503, [
       (EN.Certificate.SharedKeys.v42428, maskMove768), (EN.Certificate.SharedKeys.v43041,
       maskMove1564)]⟩,
     ⟨(blockIndex 212), (blockIndex 295), mark212, mark295, template503, [
       (EN.Certificate.SharedKeys.v42392, maskMove768), (EN.Certificate.SharedKeys.v43051,
       maskMove1566)]⟩,
     ⟨(blockIndex 212), (blockIndex 296), mark212, mark296, template503, [
       (EN.Certificate.SharedKeys.v42424, maskMove768), (EN.Certificate.SharedKeys.v43056,
       maskMove1566)]⟩,
     ⟨(blockIndex 212), (blockIndex 297), mark212, mark297, template503, [
       (EN.Certificate.SharedKeys.v42401, maskMove768), (EN.Certificate.SharedKeys.v43024,
       maskMove1566)]⟩,
     ⟨(blockIndex 212), (blockIndex 298), mark212, mark298, template503, [
       (EN.Certificate.SharedKeys.v42426, maskMove768), (EN.Certificate.SharedKeys.v43059,
       maskMove1566)]⟩,
     ⟨(blockIndex 212), (blockIndex 299), mark212, mark299, template503, [
       (EN.Certificate.SharedKeys.v42405, maskMove769), (EN.Certificate.SharedKeys.v43026,
       maskMove1567)]⟩,
     ⟨(blockIndex 212), (blockIndex 300), mark212, mark300, template503, [
       (EN.Certificate.SharedKeys.v42429, maskMove768), (EN.Certificate.SharedKeys.v43047,
       maskMove1566)]⟩,
     ⟨(blockIndex 212), (blockIndex 301), mark212, mark301, template503, [
       (EN.Certificate.SharedKeys.v42427, maskMove768), (EN.Certificate.SharedKeys.v43033,
       maskMove1566)]⟩,
     ⟨(blockIndex 215), (blockIndex 215), mark215, mark215, template494, [
       (EN.Certificate.SharedKeys.v21415, maskMove671), (EN.Certificate.SharedKeys.v34454,
       maskMove1462)]⟩,
     ⟨(blockIndex 215), (blockIndex 216), mark215, mark216, template495, [
       (EN.Certificate.SharedKeys.v34439, maskMove672), (EN.Certificate.SharedKeys.v40610,
       maskMove1465)]⟩,
     ⟨(blockIndex 215), (blockIndex 218), mark215, mark218, template495, [
       (EN.Certificate.SharedKeys.v34455, maskMove672), (EN.Certificate.SharedKeys.v40624,
       maskMove1465)]⟩,
     ⟨(blockIndex 215), (blockIndex 219), mark215, mark219, template495, [
       (EN.Certificate.SharedKeys.v34458, maskMove672), (EN.Certificate.SharedKeys.v40622,
       maskMove1465)]⟩,
     ⟨(blockIndex 215), (blockIndex 220), mark215, mark220, template495, [
       (EN.Certificate.SharedKeys.v34427, maskMove672), (EN.Certificate.SharedKeys.v40590,
       maskMove1467)]⟩,
     ⟨(blockIndex 215), (blockIndex 221), mark215, mark221, template495, [
       (EN.Certificate.SharedKeys.v34451, maskMove672), (EN.Certificate.SharedKeys.v40615,
       maskMove1467)]⟩,
     ⟨(blockIndex 215), (blockIndex 222), mark215, mark222, template495, [
       (EN.Certificate.SharedKeys.v34439, maskMove674), (EN.Certificate.SharedKeys.v40599,
       maskMove1467)]⟩,
     ⟨(blockIndex 215), (blockIndex 225), mark215, mark225, template495, [
       (EN.Certificate.SharedKeys.v34455, maskMove674), (EN.Certificate.SharedKeys.v40618,
       maskMove1467)]⟩,
     ⟨(blockIndex 215), (blockIndex 226), mark215, mark226, template496, [
       (EN.Certificate.SharedKeys.v35892, maskMove707), (EN.Certificate.SharedKeys.v42078,
       maskMove1510)]⟩,
     ⟨(blockIndex 215), (blockIndex 228), mark215, mark228, template496, [
       (EN.Certificate.SharedKeys.v35888, maskMove705), (EN.Certificate.SharedKeys.v42084,
       maskMove1511)]⟩,
     ⟨(blockIndex 215), (blockIndex 229), mark215, mark229, template496, [
       (EN.Certificate.SharedKeys.v35889, maskMove707), (EN.Certificate.SharedKeys.v42062,
       maskMove1511)]⟩] (by checked_rfl)

end Representatives21824

namespace Representatives21856


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0011

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0012

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0015

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 215), (blockIndex 230), mark215, mark230, template496, [
      (EN.Certificate.SharedKeys.v35890, maskMove707), (EN.Certificate.SharedKeys.v42076,
      maskMove1511)]⟩,
     ⟨(blockIndex 215), (blockIndex 232), mark215, mark232, template496, [
       (EN.Certificate.SharedKeys.v35893, maskMove707), (EN.Certificate.SharedKeys.v42086,
       maskMove1511)]⟩,
     ⟨(blockIndex 215), (blockIndex 233), mark215, mark233, template496, [
       (EN.Certificate.SharedKeys.v35882, maskMove707), (EN.Certificate.SharedKeys.v42081,
       maskMove1511)]⟩,
     ⟨(blockIndex 215), (blockIndex 234), mark215, mark234, template497, [
       (EN.Certificate.SharedKeys.v42070, maskMove715), (EN.Certificate.SharedKeys.v42947,
       maskMove1514)]⟩,
     ⟨(blockIndex 215), (blockIndex 236), mark215, mark236, template497, [
       (EN.Certificate.SharedKeys.v42084, maskMove715), (EN.Certificate.SharedKeys.v42952,
       maskMove1514)]⟩,
     ⟨(blockIndex 215), (blockIndex 237), mark215, mark237, template497, [
       (EN.Certificate.SharedKeys.v42086, maskMove716), (EN.Certificate.SharedKeys.v42930,
       maskMove1514)]⟩,
     ⟨(blockIndex 215), (blockIndex 238), mark215, mark238, template497, [
       (EN.Certificate.SharedKeys.v42063, maskMove715), (EN.Certificate.SharedKeys.v42939,
       maskMove1516)]⟩,
     ⟨(blockIndex 215), (blockIndex 239), mark215, mark239, template497, [
       (EN.Certificate.SharedKeys.v42077, maskMove715), (EN.Certificate.SharedKeys.v42950,
       maskMove1516)]⟩,
     ⟨(blockIndex 215), (blockIndex 241), mark215, mark241, template497, [
       (EN.Certificate.SharedKeys.v42088, maskMove715), (EN.Certificate.SharedKeys.v42935,
       maskMove1516)]⟩,
     ⟨(blockIndex 215), (blockIndex 242), mark215, mark242, template497, [
       (EN.Certificate.SharedKeys.v42082, maskMove715), (EN.Certificate.SharedKeys.v42921,
       maskMove1516)]⟩,
     ⟨(blockIndex 215), (blockIndex 243), mark215, mark243, template498, [
       (EN.Certificate.SharedKeys.v36196, maskMove721), (EN.Certificate.SharedKeys.v42176,
       maskMove1520)]⟩,
     ⟨(blockIndex 215), (blockIndex 244), mark215, mark244, template498, [
       (EN.Certificate.SharedKeys.v36207, maskMove721), (EN.Certificate.SharedKeys.v42200,
       maskMove1520)]⟩,
     ⟨(blockIndex 215), (blockIndex 245), mark215, mark245, template498, [
       (EN.Certificate.SharedKeys.v36213, maskMove721), (EN.Certificate.SharedKeys.v42221,
       maskMove1520)]⟩,
     ⟨(blockIndex 215), (blockIndex 246), mark215, mark246, template498, [
       (EN.Certificate.SharedKeys.v36172, maskMove722), (EN.Certificate.SharedKeys.v42143,
       maskMove1520)]⟩,
     ⟨(blockIndex 215), (blockIndex 247), mark215, mark247, template498, [
       (EN.Certificate.SharedKeys.v36187, maskMove722), (EN.Certificate.SharedKeys.v42185,
       maskMove1520)]⟩,
     ⟨(blockIndex 215), (blockIndex 248), mark215, mark248, template498, [
       (EN.Certificate.SharedKeys.v36180, maskMove722), (EN.Certificate.SharedKeys.v42155,
       maskMove1520)]⟩,
     ⟨(blockIndex 215), (blockIndex 249), mark215, mark249, template498, [
       (EN.Certificate.SharedKeys.v36201, maskMove722), (EN.Certificate.SharedKeys.v42206,
       maskMove1520)]⟩,
     ⟨(blockIndex 215), (blockIndex 250), mark215, mark250, template498, [
       (EN.Certificate.SharedKeys.v36214, maskMove722), (EN.Certificate.SharedKeys.v42218,
       maskMove1520)]⟩,
     ⟨(blockIndex 215), (blockIndex 251), mark215, mark251, template498, [
       (EN.Certificate.SharedKeys.v36210, maskMove722), (EN.Certificate.SharedKeys.v42211,
       maskMove1520)]⟩,
     ⟨(blockIndex 215), (blockIndex 252), mark215, mark252, template499, [
       (EN.Certificate.SharedKeys.v42167, maskMove725), (EN.Certificate.SharedKeys.v43004,
       maskMove1523)]⟩,
     ⟨(blockIndex 215), (blockIndex 253), mark215, mark253, template499, [
       (EN.Certificate.SharedKeys.v42194, maskMove725), (EN.Certificate.SharedKeys.v43013,
       maskMove1523)]⟩,
     ⟨(blockIndex 215), (blockIndex 254), mark215, mark254, template499, [
       (EN.Certificate.SharedKeys.v42221, maskMove725), (EN.Certificate.SharedKeys.v43017,
       maskMove1523)]⟩,
     ⟨(blockIndex 215), (blockIndex 255), mark215, mark255, template499, [
       (EN.Certificate.SharedKeys.v42216, maskMove725), (EN.Certificate.SharedKeys.v42983,
       maskMove1523)]⟩,
     ⟨(blockIndex 215), (blockIndex 256), mark215, mark256, template499, [
       (EN.Certificate.SharedKeys.v42144, maskMove725), (EN.Certificate.SharedKeys.v42996,
       maskMove1524)]⟩,
     ⟨(blockIndex 215), (blockIndex 257), mark215, mark257, template499, [
       (EN.Certificate.SharedKeys.v42186, maskMove725), (EN.Certificate.SharedKeys.v43008,
       maskMove1524)]⟩,
     ⟨(blockIndex 215), (blockIndex 258), mark215, mark258, template499, [
       (EN.Certificate.SharedKeys.v42156, maskMove725), (EN.Certificate.SharedKeys.v42962,
       maskMove1524)]⟩,
     ⟨(blockIndex 215), (blockIndex 259), mark215, mark259, template499, [
       (EN.Certificate.SharedKeys.v42207, maskMove725), (EN.Certificate.SharedKeys.v43015,
       maskMove1524)]⟩,
     ⟨(blockIndex 215), (blockIndex 260), mark215, mark260, template499, [
       (EN.Certificate.SharedKeys.v42219, maskMove725), (EN.Certificate.SharedKeys.v42990,
       maskMove1524)]⟩,
     ⟨(blockIndex 215), (blockIndex 261), mark215, mark261, template499, [
       (EN.Certificate.SharedKeys.v42212, maskMove725), (EN.Certificate.SharedKeys.v42971,
       maskMove1524)]⟩,
     ⟨(blockIndex 215), (blockIndex 281), mark215, mark281, template502, [
       (EN.Certificate.SharedKeys.v36445, maskMove760), (EN.Certificate.SharedKeys.v42430,
       maskMove1560)]⟩,
     ⟨(blockIndex 215), (blockIndex 283), mark215, mark283, template502, [
       (EN.Certificate.SharedKeys.v36451, maskMove760), (EN.Certificate.SharedKeys.v42452,
       maskMove1560)]⟩,
     ⟨(blockIndex 215), (blockIndex 284), mark215, mark284, template502, [
       (EN.Certificate.SharedKeys.v36421, maskMove762), (EN.Certificate.SharedKeys.v42397,
       maskMove1560)]⟩] (by checked_rfl)

end Representatives21856

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives21888


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0011

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0012

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0015

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 215), (blockIndex 285), mark215, mark285, template502, [
      (EN.Certificate.SharedKeys.v36437, maskMove762), (EN.Certificate.SharedKeys.v42437,
      maskMove1560)]⟩,
     ⟨(blockIndex 215), (blockIndex 286), mark215, mark286, template502, [
       (EN.Certificate.SharedKeys.v36430, maskMove762), (EN.Certificate.SharedKeys.v42410,
       maskMove1560)]⟩,
     ⟨(blockIndex 215), (blockIndex 289), mark215, mark289, template502, [
       (EN.Certificate.SharedKeys.v36452, maskMove762), (EN.Certificate.SharedKeys.v42449,
       maskMove1560)]⟩,
     ⟨(blockIndex 215), (blockIndex 290), mark215, mark290, template502, [
       (EN.Certificate.SharedKeys.v36448, maskMove762), (EN.Certificate.SharedKeys.v42442,
       maskMove1560)]⟩,
     ⟨(blockIndex 215), (blockIndex 291), mark215, mark291, template503, [
       (EN.Certificate.SharedKeys.v42422, maskMove768), (EN.Certificate.SharedKeys.v43061,
       maskMove1564)]⟩,
     ⟨(blockIndex 215), (blockIndex 293), mark215, mark293, template503, [
       (EN.Certificate.SharedKeys.v42452, maskMove768), (EN.Certificate.SharedKeys.v43066,
       maskMove1564)]⟩,
     ⟨(blockIndex 215), (blockIndex 294), mark215, mark294, template503, [
       (EN.Certificate.SharedKeys.v42447, maskMove768), (EN.Certificate.SharedKeys.v43044,
       maskMove1564)]⟩,
     ⟨(blockIndex 215), (blockIndex 295), mark215, mark295, template503, [
       (EN.Certificate.SharedKeys.v42398, maskMove768), (EN.Certificate.SharedKeys.v43053,
       maskMove1566)]⟩,
     ⟨(blockIndex 215), (blockIndex 296), mark215, mark296, template503, [
       (EN.Certificate.SharedKeys.v42438, maskMove768), (EN.Certificate.SharedKeys.v43064,
       maskMove1566)]⟩,
     ⟨(blockIndex 215), (blockIndex 297), mark215, mark297, template503, [
       (EN.Certificate.SharedKeys.v42411, maskMove768), (EN.Certificate.SharedKeys.v43028,
       maskMove1566)]⟩,
     ⟨(blockIndex 215), (blockIndex 300), mark215, mark300, template503, [
       (EN.Certificate.SharedKeys.v42450, maskMove768), (EN.Certificate.SharedKeys.v43049,
       maskMove1566)]⟩,
     ⟨(blockIndex 215), (blockIndex 301), mark215, mark301, template503, [
       (EN.Certificate.SharedKeys.v42443, maskMove768), (EN.Certificate.SharedKeys.v43035,
       maskMove1566)]⟩,
     ⟨(blockIndex 216), (blockIndex 216), mark216, mark216, template504, [
       (EN.Certificate.SharedKeys.v40591, maskMove676), (EN.Certificate.SharedKeys.v44578,
       maskMove1469)]⟩,
     ⟨(blockIndex 216), (blockIndex 217), mark216, mark217, template504, [
       (EN.Certificate.SharedKeys.v40594, maskMove676), (EN.Certificate.SharedKeys.v44581,
       maskMove1469)]⟩,
     ⟨(blockIndex 216), (blockIndex 218), mark216, mark218, template504, [
       (EN.Certificate.SharedKeys.v40597, maskMove676), (EN.Certificate.SharedKeys.v44585,
       maskMove1469)]⟩,
     ⟨(blockIndex 216), (blockIndex 219), mark216, mark219, template504, [
       (EN.Certificate.SharedKeys.v40598, maskMove677), (EN.Certificate.SharedKeys.v44584,
       maskMove1470)]⟩,
     ⟨(blockIndex 216), (blockIndex 220), mark216, mark220, template504, [
       (EN.Certificate.SharedKeys.v40585, maskMove676), (EN.Certificate.SharedKeys.v44574,
       maskMove1469)]⟩,
     ⟨(blockIndex 216), (blockIndex 221), mark216, mark221, template504, [
       (EN.Certificate.SharedKeys.v40593, maskMove676), (EN.Certificate.SharedKeys.v44580,
       maskMove1469)]⟩,
     ⟨(blockIndex 216), (blockIndex 222), mark216, mark222, template504, [
       (EN.Certificate.SharedKeys.v40592, maskMove677), (EN.Certificate.SharedKeys.v44579,
       maskMove1470)]⟩,
     ⟨(blockIndex 216), (blockIndex 223), mark216, mark223, template504, [
       (EN.Certificate.SharedKeys.v40596, maskMove676), (EN.Certificate.SharedKeys.v44583,
       maskMove1469)]⟩,
     ⟨(blockIndex 216), (blockIndex 224), mark216, mark224, template504, [
       (EN.Certificate.SharedKeys.v40595, maskMove677), (EN.Certificate.SharedKeys.v44582,
       maskMove1470)]⟩,
     ⟨(blockIndex 216), (blockIndex 225), mark216, mark225, template504, [
       (EN.Certificate.SharedKeys.v40599, maskMove677), (EN.Certificate.SharedKeys.v44587,
       maskMove1470)]⟩,
     ⟨(blockIndex 216), (blockIndex 226), mark216, mark226, template505, [
       (EN.Certificate.SharedKeys.v44311, maskMove713), (EN.Certificate.SharedKeys.v45662,
       maskMove1512)]⟩,
     ⟨(blockIndex 216), (blockIndex 227), mark216, mark227, template505, [
       (EN.Certificate.SharedKeys.v44312, maskMove709), (EN.Certificate.SharedKeys.v45663,
       maskMove1512)]⟩,
     ⟨(blockIndex 216), (blockIndex 228), mark216, mark228, template505, [
       (EN.Certificate.SharedKeys.v44300, maskMove713), (EN.Certificate.SharedKeys.v45664,
       maskMove1512)]⟩,
     ⟨(blockIndex 216), (blockIndex 229), mark216, mark229, template505, [
       (EN.Certificate.SharedKeys.v44309, maskMove713), (EN.Certificate.SharedKeys.v45669,
       maskMove1512)]⟩,
     ⟨(blockIndex 216), (blockIndex 230), mark216, mark230, template505, [
       (EN.Certificate.SharedKeys.v44300, maskMove709), (EN.Certificate.SharedKeys.v45667,
       maskMove1512)]⟩,
     ⟨(blockIndex 216), (blockIndex 231), mark216, mark231, template505, [
       (EN.Certificate.SharedKeys.v44301, maskMove710), (EN.Certificate.SharedKeys.v45668,
       maskMove1512)]⟩,
     ⟨(blockIndex 216), (blockIndex 232), mark216, mark232, template505, [
       (EN.Certificate.SharedKeys.v44306, maskMove709), (EN.Certificate.SharedKeys.v45665,
       maskMove1512)]⟩,
     ⟨(blockIndex 216), (blockIndex 233), mark216, mark233, template505, [
       (EN.Certificate.SharedKeys.v44306, maskMove713), (EN.Certificate.SharedKeys.v45666,
       maskMove1512)]⟩,
     ⟨(blockIndex 216), (blockIndex 234), mark216, mark234, template506, [
       (EN.Certificate.SharedKeys.v45644, maskMove719), (EN.Certificate.SharedKeys.v45746,
       maskMove1517)]⟩,
     ⟨(blockIndex 216), (blockIndex 235), mark216, mark235, template506, [
       (EN.Certificate.SharedKeys.v45645, maskMove719), (EN.Certificate.SharedKeys.v45747,
       maskMove1517)]⟩] (by checked_rfl)

end Representatives21888

namespace Representatives21920


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0011

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0012

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0015

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 216), (blockIndex 236), mark216, mark236, template506, [
      (EN.Certificate.SharedKeys.v45646, maskMove719), (EN.Certificate.SharedKeys.v45748,
      maskMove1517)]⟩,
     ⟨(blockIndex 216), (blockIndex 237), mark216, mark237, template506, [
       (EN.Certificate.SharedKeys.v45636, maskMove719), (EN.Certificate.SharedKeys.v45737,
       maskMove1517)]⟩,
     ⟨(blockIndex 216), (blockIndex 238), mark216, mark238, template506, [
       (EN.Certificate.SharedKeys.v45654, maskMove719), (EN.Certificate.SharedKeys.v45756,
       maskMove1517)]⟩,
     ⟨(blockIndex 216), (blockIndex 239), mark216, mark239, template506, [
       (EN.Certificate.SharedKeys.v45652, maskMove719), (EN.Certificate.SharedKeys.v45754,
       maskMove1517)]⟩,
     ⟨(blockIndex 216), (blockIndex 240), mark216, mark240, template506, [
       (EN.Certificate.SharedKeys.v45653, maskMove719), (EN.Certificate.SharedKeys.v45755,
       maskMove1517)]⟩,
     ⟨(blockIndex 216), (blockIndex 241), mark216, mark241, template506, [
       (EN.Certificate.SharedKeys.v45650, maskMove719), (EN.Certificate.SharedKeys.v45752,
       maskMove1517)]⟩,
     ⟨(blockIndex 216), (blockIndex 242), mark216, mark242, template506, [
       (EN.Certificate.SharedKeys.v45651, maskMove719), (EN.Certificate.SharedKeys.v45753,
       maskMove1517)]⟩,
     ⟨(blockIndex 216), (blockIndex 243), mark216, mark243, template507, [
       (EN.Certificate.SharedKeys.v45644, maskMove723), (EN.Certificate.SharedKeys.v46240,
       maskMove1522)]⟩,
     ⟨(blockIndex 216), (blockIndex 244), mark216, mark244, template507, [
       (EN.Certificate.SharedKeys.v45647, maskMove723), (EN.Certificate.SharedKeys.v46243,
       maskMove1522)]⟩,
     ⟨(blockIndex 216), (blockIndex 245), mark216, mark245, template507, [
       (EN.Certificate.SharedKeys.v45652, maskMove723), (EN.Certificate.SharedKeys.v46246,
       maskMove1522)]⟩,
     ⟨(blockIndex 216), (blockIndex 246), mark216, mark246, template507, [
       (EN.Certificate.SharedKeys.v45627, maskMove723), (EN.Certificate.SharedKeys.v46227,
       maskMove1522)]⟩,
     ⟨(blockIndex 216), (blockIndex 247), mark216, mark247, template507, [
       (EN.Certificate.SharedKeys.v45646, maskMove723), (EN.Certificate.SharedKeys.v46241,
       maskMove1522)]⟩,
     ⟨(blockIndex 216), (blockIndex 248), mark216, mark248, template507, [
       (EN.Certificate.SharedKeys.v45636, maskMove723), (EN.Certificate.SharedKeys.v46205,
       maskMove1522)]⟩,
     ⟨(blockIndex 216), (blockIndex 249), mark216, mark249, template507, [
       (EN.Certificate.SharedKeys.v45649, maskMove723), (EN.Certificate.SharedKeys.v46244,
       maskMove1522)]⟩,
     ⟨(blockIndex 216), (blockIndex 250), mark216, mark250, template507, [
       (EN.Certificate.SharedKeys.v45651, maskMove723), (EN.Certificate.SharedKeys.v46219,
       maskMove1521)]⟩,
     ⟨(blockIndex 216), (blockIndex 251), mark216, mark251, template507, [
       (EN.Certificate.SharedKeys.v45650, maskMove723), (EN.Certificate.SharedKeys.v46217,
       maskMove1522)]⟩,
     ⟨(blockIndex 216), (blockIndex 252), mark216, mark252, template508, [
       (EN.Certificate.SharedKeys.v46235, maskMove727), (EN.Certificate.SharedKeys.v46305,
       maskMove1525)]⟩,
     ⟨(blockIndex 216), (blockIndex 253), mark216, mark253, template508, [
       (EN.Certificate.SharedKeys.v46236, maskMove726), (EN.Certificate.SharedKeys.v46306,
       maskMove1525)]⟩,
     ⟨(blockIndex 216), (blockIndex 254), mark216, mark254, template508, [
       (EN.Certificate.SharedKeys.v46237, maskMove726), (EN.Certificate.SharedKeys.v46307,
       maskMove1525)]⟩,
     ⟨(blockIndex 216), (blockIndex 255), mark216, mark255, template508, [
       (EN.Certificate.SharedKeys.v46204, maskMove726), (EN.Certificate.SharedKeys.v46262,
       maskMove1525)]⟩,
     ⟨(blockIndex 216), (blockIndex 256), mark216, mark256, template508, [
       (EN.Certificate.SharedKeys.v46226, maskMove727), (EN.Certificate.SharedKeys.v46311,
       maskMove1525)]⟩,
     ⟨(blockIndex 216), (blockIndex 257), mark216, mark257, template508, [
       (EN.Certificate.SharedKeys.v46237, maskMove727), (EN.Certificate.SharedKeys.v46312,
       maskMove1525)]⟩,
     ⟨(blockIndex 216), (blockIndex 258), mark216, mark258, template508, [
       (EN.Certificate.SharedKeys.v46204, maskMove727), (EN.Certificate.SharedKeys.v46275,
       maskMove1525)]⟩,
     ⟨(blockIndex 216), (blockIndex 259), mark216, mark259, template508, [
       (EN.Certificate.SharedKeys.v46239, maskMove727), (EN.Certificate.SharedKeys.v46313,
       maskMove1525)]⟩,
     ⟨(blockIndex 216), (blockIndex 260), mark216, mark260, template508, [
       (EN.Certificate.SharedKeys.v46216, maskMove726), (EN.Certificate.SharedKeys.v46284,
       maskMove1525)]⟩,
     ⟨(blockIndex 216), (blockIndex 261), mark216, mark261, template508, [
       (EN.Certificate.SharedKeys.v46216, maskMove727), (EN.Certificate.SharedKeys.v46292,
       maskMove1525)]⟩,
     ⟨(blockIndex 216), (blockIndex 262), mark216, mark262, template509, [
       (EN.Certificate.SharedKeys.v45662, maskMove755), (EN.Certificate.SharedKeys.v46252,
       maskMove1555)]⟩,
     ⟨(blockIndex 216), (blockIndex 263), mark216, mark263, template509, [
       (EN.Certificate.SharedKeys.v45647, maskMove755), (EN.Certificate.SharedKeys.v46243,
       maskMove1555)]⟩,
     ⟨(blockIndex 216), (blockIndex 264), mark216, mark264, template509, [
       (EN.Certificate.SharedKeys.v45667, maskMove755), (EN.Certificate.SharedKeys.v46253,
       maskMove1554)]⟩,
     ⟨(blockIndex 216), (blockIndex 265), mark216, mark265, template509, [
       (EN.Certificate.SharedKeys.v45629, maskMove755), (EN.Certificate.SharedKeys.v46230,
       maskMove1555)]⟩,
     ⟨(blockIndex 216), (blockIndex 266), mark216, mark266, template509, [
       (EN.Certificate.SharedKeys.v45664, maskMove755), (EN.Certificate.SharedKeys.v46253,
       maskMove1555)]⟩,
     ⟨(blockIndex 216), (blockIndex 267), mark216, mark267, template509, [
       (EN.Certificate.SharedKeys.v45656, maskMove755), (EN.Certificate.SharedKeys.v46248,
       maskMove1555)]⟩] (by checked_rfl)

end Representatives21920

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives21952


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0012

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0015

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0016

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 216), (blockIndex 268), mark216, mark268, template509, [
      (EN.Certificate.SharedKeys.v45638, maskMove755), (EN.Certificate.SharedKeys.v46208,
      maskMove1555)]⟩,
     ⟨(blockIndex 216), (blockIndex 269), mark216, mark269, template509, [
       (EN.Certificate.SharedKeys.v45666, maskMove755), (EN.Certificate.SharedKeys.v46220,
       maskMove1554)]⟩,
     ⟨(blockIndex 216), (blockIndex 270), mark216, mark270, template509, [
       (EN.Certificate.SharedKeys.v45665, maskMove755), (EN.Certificate.SharedKeys.v46220,
       maskMove1555)]⟩,
     ⟨(blockIndex 216), (blockIndex 271), mark216, mark271, template510, [
       (EN.Certificate.SharedKeys.v46240, maskMove758), (EN.Certificate.SharedKeys.v46314,
       maskMove1558)]⟩,
     ⟨(blockIndex 216), (blockIndex 272), mark216, mark272, template510, [
       (EN.Certificate.SharedKeys.v46236, maskMove758), (EN.Certificate.SharedKeys.v46306,
       maskMove1558)]⟩,
     ⟨(blockIndex 216), (blockIndex 273), mark216, mark273, template510, [
       (EN.Certificate.SharedKeys.v46241, maskMove758), (EN.Certificate.SharedKeys.v46315,
       maskMove1558)]⟩,
     ⟨(blockIndex 216), (blockIndex 274), mark216, mark274, template510, [
       (EN.Certificate.SharedKeys.v46205, maskMove758), (EN.Certificate.SharedKeys.v46263,
       maskMove1558)]⟩,
     ⟨(blockIndex 216), (blockIndex 275), mark216, mark275, template510, [
       (EN.Certificate.SharedKeys.v46229, maskMove759), (EN.Certificate.SharedKeys.v46318,
       maskMove1558)]⟩,
     ⟨(blockIndex 216), (blockIndex 276), mark216, mark276, template510, [
       (EN.Certificate.SharedKeys.v46246, maskMove758), (EN.Certificate.SharedKeys.v46320,
       maskMove1558)]⟩,
     ⟨(blockIndex 216), (blockIndex 277), mark216, mark277, template510, [
       (EN.Certificate.SharedKeys.v46245, maskMove758), (EN.Certificate.SharedKeys.v46319,
       maskMove1558)]⟩,
     ⟨(blockIndex 216), (blockIndex 278), mark216, mark278, template510, [
       (EN.Certificate.SharedKeys.v46207, maskMove759), (EN.Certificate.SharedKeys.v46276,
       maskMove1558)]⟩,
     ⟨(blockIndex 216), (blockIndex 279), mark216, mark279, template510, [
       (EN.Certificate.SharedKeys.v46217, maskMove758), (EN.Certificate.SharedKeys.v46285,
       maskMove1558)]⟩,
     ⟨(blockIndex 216), (blockIndex 280), mark216, mark280, template510, [
       (EN.Certificate.SharedKeys.v46219, maskMove759), (EN.Certificate.SharedKeys.v46293,
       maskMove1558)]⟩,
     ⟨(blockIndex 216), (blockIndex 281), mark216, mark281, template511, [
       (EN.Certificate.SharedKeys.v45746, maskMove764), (EN.Certificate.SharedKeys.v46314,
       maskMove1562)]⟩,
     ⟨(blockIndex 216), (blockIndex 282), mark216, mark282, template511, [
       (EN.Certificate.SharedKeys.v45749, maskMove764), (EN.Certificate.SharedKeys.v46316,
       maskMove1562)]⟩,
     ⟨(blockIndex 216), (blockIndex 283), mark216, mark283, template511, [
       (EN.Certificate.SharedKeys.v45754, maskMove764), (EN.Certificate.SharedKeys.v46320,
       maskMove1562)]⟩,
     ⟨(blockIndex 216), (blockIndex 284), mark216, mark284, template511, [
       (EN.Certificate.SharedKeys.v45730, maskMove764), (EN.Certificate.SharedKeys.v46300,
       maskMove1562)]⟩,
     ⟨(blockIndex 216), (blockIndex 285), mark216, mark285, template511, [
       (EN.Certificate.SharedKeys.v45748, maskMove764), (EN.Certificate.SharedKeys.v46315,
       maskMove1562)]⟩,
     ⟨(blockIndex 216), (blockIndex 286), mark216, mark286, template511, [
       (EN.Certificate.SharedKeys.v45737, maskMove764), (EN.Certificate.SharedKeys.v46263,
       maskMove1562)]⟩,
     ⟨(blockIndex 216), (blockIndex 287), mark216, mark287, template511, [
       (EN.Certificate.SharedKeys.v45751, maskMove764), (EN.Certificate.SharedKeys.v46317,
       maskMove1562)]⟩,
     ⟨(blockIndex 216), (blockIndex 288), mark216, mark288, template511, [
       (EN.Certificate.SharedKeys.v45740, maskMove765), (EN.Certificate.SharedKeys.v46266,
       maskMove1563)]⟩,
     ⟨(blockIndex 216), (blockIndex 289), mark216, mark289, template511, [
       (EN.Certificate.SharedKeys.v45753, maskMove764), (EN.Certificate.SharedKeys.v46293,
       maskMove1562)]⟩,
     ⟨(blockIndex 216), (blockIndex 290), mark216, mark290, template511, [
       (EN.Certificate.SharedKeys.v45752, maskMove764), (EN.Certificate.SharedKeys.v46285,
       maskMove1562)]⟩,
     ⟨(blockIndex 216), (blockIndex 291), mark216, mark291, template512, [
       (EN.Certificate.SharedKeys.v46305, maskMove770), (EN.Certificate.SharedKeys.v46356,
       maskMove1570)]⟩,
     ⟨(blockIndex 216), (blockIndex 292), mark216, mark292, template512, [
       (EN.Certificate.SharedKeys.v46308, maskMove770), (EN.Certificate.SharedKeys.v46357,
       maskMove1568)]⟩,
     ⟨(blockIndex 216), (blockIndex 293), mark216, mark293, template512, [
       (EN.Certificate.SharedKeys.v46312, maskMove770), (EN.Certificate.SharedKeys.v46358,
       maskMove1568)]⟩,
     ⟨(blockIndex 216), (blockIndex 294), mark216, mark294, template512, [
       (EN.Certificate.SharedKeys.v46275, maskMove770), (EN.Certificate.SharedKeys.v46338,
       maskMove1568)]⟩,
     ⟨(blockIndex 216), (blockIndex 295), mark216, mark295, template512, [
       (EN.Certificate.SharedKeys.v46299, maskMove770), (EN.Certificate.SharedKeys.v46352,
       maskMove1570)]⟩,
     ⟨(blockIndex 216), (blockIndex 296), mark216, mark296, template512, [
       (EN.Certificate.SharedKeys.v46307, maskMove770), (EN.Certificate.SharedKeys.v46358,
       maskMove1570)]⟩,
     ⟨(blockIndex 216), (blockIndex 297), mark216, mark297, template512, [
       (EN.Certificate.SharedKeys.v46262, maskMove770), (EN.Certificate.SharedKeys.v46338,
       maskMove1570)]⟩,
     ⟨(blockIndex 216), (blockIndex 298), mark216, mark298, template512, [
       (EN.Certificate.SharedKeys.v46310, maskMove770), (EN.Certificate.SharedKeys.v46360,
       maskMove1570)]⟩,
     ⟨(blockIndex 216), (blockIndex 299), mark216, mark299, template512, [
       (EN.Certificate.SharedKeys.v46265, maskMove771), (EN.Certificate.SharedKeys.v46340,
       maskMove1571)]⟩] (by checked_rfl)

end Representatives21952

namespace Representatives21984


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0011

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0012

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0015

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0016

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 216), (blockIndex 300), mark216, mark300, template512, [
      (EN.Certificate.SharedKeys.v46292, maskMove770), (EN.Certificate.SharedKeys.v46347,
      maskMove1568)]⟩,
     ⟨(blockIndex 216), (blockIndex 301), mark216, mark301, template512, [
       (EN.Certificate.SharedKeys.v46284, maskMove770), (EN.Certificate.SharedKeys.v46347,
       maskMove1570)]⟩,
     ⟨(blockIndex 218), (blockIndex 218), mark218, mark218, template504, [
       (EN.Certificate.SharedKeys.v40616, maskMove676), (EN.Certificate.SharedKeys.v44596,
       maskMove1469)]⟩,
     ⟨(blockIndex 218), (blockIndex 219), mark218, mark219, template504, [
       (EN.Certificate.SharedKeys.v40617, maskMove677), (EN.Certificate.SharedKeys.v44594,
       maskMove1470)]⟩,
     ⟨(blockIndex 218), (blockIndex 220), mark218, mark220, template504, [
       (EN.Certificate.SharedKeys.v40588, maskMove676), (EN.Certificate.SharedKeys.v44577,
       maskMove1469)]⟩,
     ⟨(blockIndex 218), (blockIndex 221), mark218, mark221, template504, [
       (EN.Certificate.SharedKeys.v40613, maskMove676), (EN.Certificate.SharedKeys.v44591,
       maskMove1469)]⟩,
     ⟨(blockIndex 218), (blockIndex 222), mark218, mark222, template504, [
       (EN.Certificate.SharedKeys.v40606, maskMove677), (EN.Certificate.SharedKeys.v44587,
       maskMove1471)]⟩,
     ⟨(blockIndex 218), (blockIndex 225), mark218, mark225, template504, [
       (EN.Certificate.SharedKeys.v40618, maskMove677), (EN.Certificate.SharedKeys.v44597,
       maskMove1470)]⟩,
     ⟨(blockIndex 218), (blockIndex 226), mark218, mark226, template505, [
       (EN.Certificate.SharedKeys.v44300, maskMove713), (EN.Certificate.SharedKeys.v45664,
       maskMove1512)]⟩,
     ⟨(blockIndex 218), (blockIndex 228), mark218, mark228, template505, [
       (EN.Certificate.SharedKeys.v44294, maskMove713), (EN.Certificate.SharedKeys.v45670,
       maskMove1512)]⟩,
     ⟨(blockIndex 218), (blockIndex 229), mark218, mark229, template505, [
       (EN.Certificate.SharedKeys.v44299, maskMove713), (EN.Certificate.SharedKeys.v45674,
       maskMove1512)]⟩,
     ⟨(blockIndex 218), (blockIndex 230), mark218, mark230, template505, [
       (EN.Certificate.SharedKeys.v44297, maskMove713), (EN.Certificate.SharedKeys.v45673,
       maskMove1512)]⟩,
     ⟨(blockIndex 218), (blockIndex 232), mark218, mark232, template505, [
       (EN.Certificate.SharedKeys.v44298, maskMove713), (EN.Certificate.SharedKeys.v45671,
       maskMove1512)]⟩,
     ⟨(blockIndex 218), (blockIndex 233), mark218, mark233, template505, [
       (EN.Certificate.SharedKeys.v44296, maskMove713), (EN.Certificate.SharedKeys.v45672,
       maskMove1512)]⟩,
     ⟨(blockIndex 218), (blockIndex 234), mark218, mark234, template506, [
       (EN.Certificate.SharedKeys.v45646, maskMove719), (EN.Certificate.SharedKeys.v45748,
       maskMove1517)]⟩,
     ⟨(blockIndex 218), (blockIndex 236), mark218, mark236, template506, [
       (EN.Certificate.SharedKeys.v45655, maskMove719), (EN.Certificate.SharedKeys.v45757,
       maskMove1517)]⟩,
     ⟨(blockIndex 218), (blockIndex 237), mark218, mark237, template506, [
       (EN.Certificate.SharedKeys.v45637, maskMove719), (EN.Certificate.SharedKeys.v45738,
       maskMove1517)]⟩,
     ⟨(blockIndex 218), (blockIndex 238), mark218, mark238, template506, [
       (EN.Certificate.SharedKeys.v45661, maskMove719), (EN.Certificate.SharedKeys.v45762,
       maskMove1517)]⟩,
     ⟨(blockIndex 218), (blockIndex 239), mark218, mark239, template506, [
       (EN.Certificate.SharedKeys.v45660, maskMove719), (EN.Certificate.SharedKeys.v45761,
       maskMove1517)]⟩,
     ⟨(blockIndex 218), (blockIndex 241), mark218, mark241, template506, [
       (EN.Certificate.SharedKeys.v45658, maskMove719), (EN.Certificate.SharedKeys.v45759,
       maskMove1517)]⟩,
     ⟨(blockIndex 218), (blockIndex 242), mark218, mark242, template506, [
       (EN.Certificate.SharedKeys.v45659, maskMove719), (EN.Certificate.SharedKeys.v45760,
       maskMove1517)]⟩,
     ⟨(blockIndex 218), (blockIndex 243), mark218, mark243, template507, [
       (EN.Certificate.SharedKeys.v45652, maskMove723), (EN.Certificate.SharedKeys.v46246,
       maskMove1522)]⟩,
     ⟨(blockIndex 218), (blockIndex 244), mark218, mark244, template507, [
       (EN.Certificate.SharedKeys.v45667, maskMove723), (EN.Certificate.SharedKeys.v46253,
       maskMove1521)]⟩,
     ⟨(blockIndex 218), (blockIndex 245), mark218, mark245, template507, [
       (EN.Certificate.SharedKeys.v45682, maskMove723), (EN.Certificate.SharedKeys.v46254,
       maskMove1521)]⟩,
     ⟨(blockIndex 218), (blockIndex 246), mark218, mark246, template507, [
       (EN.Certificate.SharedKeys.v45633, maskMove723), (EN.Certificate.SharedKeys.v46234,
       maskMove1522)]⟩,
     ⟨(blockIndex 218), (blockIndex 247), mark218, mark247, template507, [
       (EN.Certificate.SharedKeys.v45660, maskMove723), (EN.Certificate.SharedKeys.v46251,
       maskMove1522)]⟩,
     ⟨(blockIndex 218), (blockIndex 248), mark218, mark248, template507, [
       (EN.Certificate.SharedKeys.v45642, maskMove723), (EN.Certificate.SharedKeys.v46212,
       maskMove1522)]⟩,
     ⟨(blockIndex 218), (blockIndex 249), mark218, mark249, template507, [
       (EN.Certificate.SharedKeys.v45673, maskMove723), (EN.Certificate.SharedKeys.v46255,
       maskMove1522)]⟩,
     ⟨(blockIndex 218), (blockIndex 250), mark218, mark250, template507, [
       (EN.Certificate.SharedKeys.v45680, maskMove723), (EN.Certificate.SharedKeys.v46221,
       maskMove1521)]⟩,
     ⟨(blockIndex 218), (blockIndex 251), mark218, mark251, template507, [
       (EN.Certificate.SharedKeys.v45677, maskMove723), (EN.Certificate.SharedKeys.v46224,
       maskMove1522)]⟩,
     ⟨(blockIndex 218), (blockIndex 252), mark218, mark252, template508, [
       (EN.Certificate.SharedKeys.v46237, maskMove726), (EN.Certificate.SharedKeys.v46307,
       maskMove1525)]⟩,
     ⟨(blockIndex 218), (blockIndex 253), mark218, mark253, template508, [
       (EN.Certificate.SharedKeys.v46241, maskMove726), (EN.Certificate.SharedKeys.v46315,
       maskMove1525)]⟩] (by checked_rfl)

end Representatives21984

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives22016


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0011

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0012

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0015

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0016

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 218), (blockIndex 254), mark218, mark254, template508, [
      (EN.Certificate.SharedKeys.v46247, maskMove726), (EN.Certificate.SharedKeys.v46321,
      maskMove1525)]⟩,
     ⟨(blockIndex 218), (blockIndex 255), mark218, mark255, template508, [
       (EN.Certificate.SharedKeys.v46206, maskMove726), (EN.Certificate.SharedKeys.v46264,
       maskMove1525)]⟩,
     ⟨(blockIndex 218), (blockIndex 256), mark218, mark256, template508, [
       (EN.Certificate.SharedKeys.v46233, maskMove727), (EN.Certificate.SharedKeys.v46323,
       maskMove1525)]⟩,
     ⟨(blockIndex 218), (blockIndex 257), mark218, mark257, template508, [
       (EN.Certificate.SharedKeys.v46250, maskMove727), (EN.Certificate.SharedKeys.v46324,
       maskMove1525)]⟩,
     ⟨(blockIndex 218), (blockIndex 258), mark218, mark258, template508, [
       (EN.Certificate.SharedKeys.v46211, maskMove727), (EN.Certificate.SharedKeys.v46277,
       maskMove1525)]⟩,
     ⟨(blockIndex 218), (blockIndex 259), mark218, mark259, template508, [
       (EN.Certificate.SharedKeys.v46251, maskMove726), (EN.Certificate.SharedKeys.v46325,
       maskMove1525)]⟩,
     ⟨(blockIndex 218), (blockIndex 260), mark218, mark260, template508, [
       (EN.Certificate.SharedKeys.v46218, maskMove726), (EN.Certificate.SharedKeys.v46286,
       maskMove1525)]⟩,
     ⟨(blockIndex 218), (blockIndex 261), mark218, mark261, template508, [
       (EN.Certificate.SharedKeys.v46223, maskMove727), (EN.Certificate.SharedKeys.v46294,
       maskMove1525)]⟩,
     ⟨(blockIndex 218), (blockIndex 281), mark218, mark281, template511, [
       (EN.Certificate.SharedKeys.v45754, maskMove764), (EN.Certificate.SharedKeys.v46320,
       maskMove1562)]⟩,
     ⟨(blockIndex 218), (blockIndex 283), mark218, mark283, template511, [
       (EN.Certificate.SharedKeys.v45770, maskMove764), (EN.Certificate.SharedKeys.v46331,
       maskMove1562)]⟩,
     ⟨(blockIndex 218), (blockIndex 284), mark218, mark284, template511, [
       (EN.Certificate.SharedKeys.v45734, maskMove764), (EN.Certificate.SharedKeys.v46304,
       maskMove1562)]⟩,
     ⟨(blockIndex 218), (blockIndex 285), mark218, mark285, template511, [
       (EN.Certificate.SharedKeys.v45761, maskMove764), (EN.Certificate.SharedKeys.v46325,
       maskMove1562)]⟩,
     ⟨(blockIndex 218), (blockIndex 286), mark218, mark286, template511, [
       (EN.Certificate.SharedKeys.v45744, maskMove764), (EN.Certificate.SharedKeys.v46270,
       maskMove1562)]⟩,
     ⟨(blockIndex 218), (blockIndex 289), mark218, mark289, template511, [
       (EN.Certificate.SharedKeys.v45768, maskMove764), (EN.Certificate.SharedKeys.v46297,
       maskMove1562)]⟩,
     ⟨(blockIndex 218), (blockIndex 290), mark218, mark290, template511, [
       (EN.Certificate.SharedKeys.v45765, maskMove764), (EN.Certificate.SharedKeys.v46289,
       maskMove1562)]⟩,
     ⟨(blockIndex 218), (blockIndex 291), mark218, mark291, template512, [
       (EN.Certificate.SharedKeys.v46312, maskMove770), (EN.Certificate.SharedKeys.v46358,
       maskMove1568)]⟩,
     ⟨(blockIndex 218), (blockIndex 293), mark218, mark293, template512, [
       (EN.Certificate.SharedKeys.v46329, maskMove770), (EN.Certificate.SharedKeys.v46361,
       maskMove1568)]⟩,
     ⟨(blockIndex 218), (blockIndex 294), mark218, mark294, template512, [
       (EN.Certificate.SharedKeys.v46279, maskMove770), (EN.Certificate.SharedKeys.v46339,
       maskMove1568)]⟩,
     ⟨(blockIndex 218), (blockIndex 295), mark218, mark295, template512, [
       (EN.Certificate.SharedKeys.v46303, maskMove770), (EN.Certificate.SharedKeys.v46355,
       maskMove1570)]⟩,
     ⟨(blockIndex 218), (blockIndex 296), mark218, mark296, template512, [
       (EN.Certificate.SharedKeys.v46324, maskMove770), (EN.Certificate.SharedKeys.v46363,
       maskMove1570)]⟩,
     ⟨(blockIndex 218), (blockIndex 297), mark218, mark297, template512, [
       (EN.Certificate.SharedKeys.v46269, maskMove770), (EN.Certificate.SharedKeys.v46343,
       maskMove1570)]⟩,
     ⟨(blockIndex 218), (blockIndex 300), mark218, mark300, template512, [
       (EN.Certificate.SharedKeys.v46296, maskMove770), (EN.Certificate.SharedKeys.v46348,
       maskMove1568)]⟩,
     ⟨(blockIndex 218), (blockIndex 301), mark218, mark301, template512, [
       (EN.Certificate.SharedKeys.v46288, maskMove770), (EN.Certificate.SharedKeys.v46350,
       maskMove1570)]⟩,
     ⟨(blockIndex 219), (blockIndex 219), mark219, mark219, template504, [
       (EN.Certificate.SharedKeys.v40620, maskMove676), (EN.Certificate.SharedKeys.v44593,
       maskMove1469)]⟩,
     ⟨(blockIndex 219), (blockIndex 220), mark219, mark220, template504, [
       (EN.Certificate.SharedKeys.v40589, maskMove676), (EN.Certificate.SharedKeys.v44576,
       maskMove1469)]⟩,
     ⟨(blockIndex 219), (blockIndex 221), mark219, mark221, template504, [
       (EN.Certificate.SharedKeys.v40614, maskMove676), (EN.Certificate.SharedKeys.v44590,
       maskMove1469)]⟩,
     ⟨(blockIndex 219), (blockIndex 222), mark219, mark222, template504, [
       (EN.Certificate.SharedKeys.v40608, maskMove677), (EN.Certificate.SharedKeys.v44586,
       maskMove1471)]⟩,
     ⟨(blockIndex 219), (blockIndex 225), mark219, mark225, template504, [
       (EN.Certificate.SharedKeys.v40622, maskMove676), (EN.Certificate.SharedKeys.v44595,
       maskMove1469)]⟩,
     ⟨(blockIndex 219), (blockIndex 226), mark219, mark226, template505, [
       (EN.Certificate.SharedKeys.v44309, maskMove709), (EN.Certificate.SharedKeys.v45629,
       maskMove1512)]⟩,
     ⟨(blockIndex 219), (blockIndex 228), mark219, mark228, template505, [
       (EN.Certificate.SharedKeys.v44302, maskMove713), (EN.Certificate.SharedKeys.v45630,
       maskMove1512)]⟩,
     ⟨(blockIndex 219), (blockIndex 229), mark219, mark229, template505, [
       (EN.Certificate.SharedKeys.v44310, maskMove713), (EN.Certificate.SharedKeys.v45634,
       maskMove1512)]⟩,
     ⟨(blockIndex 219), (blockIndex 230), mark219, mark230, template505, [
       (EN.Certificate.SharedKeys.v44299, maskMove709), (EN.Certificate.SharedKeys.v45633,
       maskMove1512)]⟩] (by checked_rfl)

end Representatives22016

namespace Representatives22048


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0011

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0012

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0015

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 219), (blockIndex 232), mark219, mark232, template505, [
      (EN.Certificate.SharedKeys.v44305, maskMove709), (EN.Certificate.SharedKeys.v45631,
      maskMove1512)]⟩,
     ⟨(blockIndex 219), (blockIndex 233), mark219, mark233, template505, [
       (EN.Certificate.SharedKeys.v44307, maskMove713), (EN.Certificate.SharedKeys.v45632,
       maskMove1512)]⟩,
     ⟨(blockIndex 219), (blockIndex 234), mark219, mark234, template506, [
       (EN.Certificate.SharedKeys.v45627, maskMove719), (EN.Certificate.SharedKeys.v45730,
       maskMove1517)]⟩,
     ⟨(blockIndex 219), (blockIndex 236), mark219, mark236, template506, [
       (EN.Certificate.SharedKeys.v45628, maskMove719), (EN.Certificate.SharedKeys.v45731,
       maskMove1517)]⟩,
     ⟨(blockIndex 219), (blockIndex 237), mark219, mark237, template506, [
       (EN.Certificate.SharedKeys.v45626, maskMove719), (EN.Certificate.SharedKeys.v45729,
       maskMove1517)]⟩,
     ⟨(blockIndex 219), (blockIndex 238), mark219, mark238, template506, [
       (EN.Certificate.SharedKeys.v45634, maskMove719), (EN.Certificate.SharedKeys.v45735,
       maskMove1517)]⟩,
     ⟨(blockIndex 219), (blockIndex 239), mark219, mark239, template506, [
       (EN.Certificate.SharedKeys.v45633, maskMove719), (EN.Certificate.SharedKeys.v45734,
       maskMove1517)]⟩,
     ⟨(blockIndex 219), (blockIndex 241), mark219, mark241, template506, [
       (EN.Certificate.SharedKeys.v45631, maskMove719), (EN.Certificate.SharedKeys.v45732,
       maskMove1517)]⟩,
     ⟨(blockIndex 219), (blockIndex 242), mark219, mark242, template506, [
       (EN.Certificate.SharedKeys.v45632, maskMove719), (EN.Certificate.SharedKeys.v45733,
       maskMove1517)]⟩,
     ⟨(blockIndex 219), (blockIndex 243), mark219, mark243, template507, [
       (EN.Certificate.SharedKeys.v45654, maskMove723), (EN.Certificate.SharedKeys.v46229,
       maskMove1521)]⟩,
     ⟨(blockIndex 219), (blockIndex 244), mark219, mark244, template507, [
       (EN.Certificate.SharedKeys.v45669, maskMove723), (EN.Certificate.SharedKeys.v46230,
       maskMove1521)]⟩,
     ⟨(blockIndex 219), (blockIndex 245), mark219, mark245, template507, [
       (EN.Certificate.SharedKeys.v45684, maskMove723), (EN.Certificate.SharedKeys.v46231,
       maskMove1521)]⟩,
     ⟨(blockIndex 219), (blockIndex 246), mark219, mark246, template507, [
       (EN.Certificate.SharedKeys.v45634, maskMove723), (EN.Certificate.SharedKeys.v46232,
       maskMove1522)]⟩,
     ⟨(blockIndex 219), (blockIndex 247), mark219, mark247, template507, [
       (EN.Certificate.SharedKeys.v45661, maskMove723), (EN.Certificate.SharedKeys.v46233,
       maskMove1521)]⟩,
     ⟨(blockIndex 219), (blockIndex 248), mark219, mark248, template507, [
       (EN.Certificate.SharedKeys.v45643, maskMove723), (EN.Certificate.SharedKeys.v46210,
       maskMove1522)]⟩,
     ⟨(blockIndex 219), (blockIndex 249), mark219, mark249, template507, [
       (EN.Certificate.SharedKeys.v45674, maskMove723), (EN.Certificate.SharedKeys.v46234,
       maskMove1521)]⟩,
     ⟨(blockIndex 219), (blockIndex 250), mark219, mark250, template507, [
       (EN.Certificate.SharedKeys.v45681, maskMove723), (EN.Certificate.SharedKeys.v46215,
       maskMove1521)]⟩,
     ⟨(blockIndex 219), (blockIndex 251), mark219, mark251, template507, [
       (EN.Certificate.SharedKeys.v45678, maskMove723), (EN.Certificate.SharedKeys.v46222,
       maskMove1522)]⟩,
     ⟨(blockIndex 219), (blockIndex 252), mark219, mark252, template508, [
       (EN.Certificate.SharedKeys.v46226, maskMove726), (EN.Certificate.SharedKeys.v46299,
       maskMove1525)]⟩,
     ⟨(blockIndex 219), (blockIndex 253), mark219, mark253, template508, [
       (EN.Certificate.SharedKeys.v46227, maskMove726), (EN.Certificate.SharedKeys.v46300,
       maskMove1525)]⟩,
     ⟨(blockIndex 219), (blockIndex 254), mark219, mark254, template508, [
       (EN.Certificate.SharedKeys.v46228, maskMove726), (EN.Certificate.SharedKeys.v46301,
       maskMove1525)]⟩,
     ⟨(blockIndex 219), (blockIndex 255), mark219, mark255, template508, [
       (EN.Certificate.SharedKeys.v46203, maskMove726), (EN.Certificate.SharedKeys.v46261,
       maskMove1525)]⟩,
     ⟨(blockIndex 219), (blockIndex 256), mark219, mark256, template508, [
       (EN.Certificate.SharedKeys.v46232, maskMove727), (EN.Certificate.SharedKeys.v46302,
       maskMove1525)]⟩,
     ⟨(blockIndex 219), (blockIndex 257), mark219, mark257, template508, [
       (EN.Certificate.SharedKeys.v46233, maskMove726), (EN.Certificate.SharedKeys.v46303,
       maskMove1525)]⟩,
     ⟨(blockIndex 219), (blockIndex 258), mark219, mark258, template508, [
       (EN.Certificate.SharedKeys.v46210, maskMove727), (EN.Certificate.SharedKeys.v46274,
       maskMove1525)]⟩,
     ⟨(blockIndex 219), (blockIndex 259), mark219, mark259, template508, [
       (EN.Certificate.SharedKeys.v46234, maskMove726), (EN.Certificate.SharedKeys.v46304,
       maskMove1525)]⟩,
     ⟨(blockIndex 219), (blockIndex 260), mark219, mark260, template508, [
       (EN.Certificate.SharedKeys.v46215, maskMove726), (EN.Certificate.SharedKeys.v46283,
       maskMove1525)]⟩,
     ⟨(blockIndex 219), (blockIndex 261), mark219, mark261, template508, [
       (EN.Certificate.SharedKeys.v46222, maskMove727), (EN.Certificate.SharedKeys.v46291,
       maskMove1525)]⟩,
     ⟨(blockIndex 219), (blockIndex 281), mark219, mark281, template511, [
       (EN.Certificate.SharedKeys.v45756, maskMove764), (EN.Certificate.SharedKeys.v46318,
       maskMove1562)]⟩,
     ⟨(blockIndex 219), (blockIndex 283), mark219, mark283, template511, [
       (EN.Certificate.SharedKeys.v45772, maskMove764), (EN.Certificate.SharedKeys.v46328,
       maskMove1562)]⟩,
     ⟨(blockIndex 219), (blockIndex 284), mark219, mark284, template511, [
       (EN.Certificate.SharedKeys.v45735, maskMove764), (EN.Certificate.SharedKeys.v46302,
       maskMove1562)]⟩,
     ⟨(blockIndex 219), (blockIndex 285), mark219, mark285, template511, [
       (EN.Certificate.SharedKeys.v45762, maskMove764), (EN.Certificate.SharedKeys.v46323,
       maskMove1562)]⟩] (by checked_rfl)

end Representatives22048

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives22080


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0011

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0012

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0015

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0016

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 219), (blockIndex 286), mark219, mark286, template511, [
      (EN.Certificate.SharedKeys.v45745, maskMove764), (EN.Certificate.SharedKeys.v46268,
      maskMove1562)]⟩,
     ⟨(blockIndex 219), (blockIndex 289), mark219, mark289, template511, [
       (EN.Certificate.SharedKeys.v45769, maskMove764), (EN.Certificate.SharedKeys.v46295,
       maskMove1562)]⟩,
     ⟨(blockIndex 219), (blockIndex 290), mark219, mark290, template511, [
       (EN.Certificate.SharedKeys.v45766, maskMove764), (EN.Certificate.SharedKeys.v46287,
       maskMove1562)]⟩,
     ⟨(blockIndex 219), (blockIndex 291), mark219, mark291, template512, [
       (EN.Certificate.SharedKeys.v46311, maskMove770), (EN.Certificate.SharedKeys.v46352,
       maskMove1568)]⟩,
     ⟨(blockIndex 219), (blockIndex 293), mark219, mark293, template512, [
       (EN.Certificate.SharedKeys.v46327, maskMove770), (EN.Certificate.SharedKeys.v46353,
       maskMove1568)]⟩,
     ⟨(blockIndex 219), (blockIndex 294), mark219, mark294, template512, [
       (EN.Certificate.SharedKeys.v46278, maskMove770), (EN.Certificate.SharedKeys.v46337,
       maskMove1568)]⟩,
     ⟨(blockIndex 219), (blockIndex 295), mark219, mark295, template512, [
       (EN.Certificate.SharedKeys.v46302, maskMove770), (EN.Certificate.SharedKeys.v46354,
       maskMove1570)]⟩,
     ⟨(blockIndex 219), (blockIndex 296), mark219, mark296, template512, [
       (EN.Certificate.SharedKeys.v46323, maskMove770), (EN.Certificate.SharedKeys.v46355,
       maskMove1568)]⟩,
     ⟨(blockIndex 219), (blockIndex 297), mark219, mark297, template512, [
       (EN.Certificate.SharedKeys.v46268, maskMove770), (EN.Certificate.SharedKeys.v46342,
       maskMove1570)]⟩,
     ⟨(blockIndex 219), (blockIndex 300), mark219, mark300, template512, [
       (EN.Certificate.SharedKeys.v46295, maskMove770), (EN.Certificate.SharedKeys.v46346,
       maskMove1568)]⟩,
     ⟨(blockIndex 219), (blockIndex 301), mark219, mark301, template512, [
       (EN.Certificate.SharedKeys.v46287, maskMove770), (EN.Certificate.SharedKeys.v46349,
       maskMove1570)]⟩,
     ⟨(blockIndex 220), (blockIndex 220), mark220, mark220, template504, [
       (EN.Certificate.SharedKeys.v40584, maskMove676), (EN.Certificate.SharedKeys.v44573,
       maskMove1469)]⟩,
     ⟨(blockIndex 220), (blockIndex 221), mark220, mark221, template504, [
       (EN.Certificate.SharedKeys.v40587, maskMove676), (EN.Certificate.SharedKeys.v44575,
       maskMove1469)]⟩,
     ⟨(blockIndex 220), (blockIndex 222), mark220, mark222, template504, [
       (EN.Certificate.SharedKeys.v40586, maskMove677), (EN.Certificate.SharedKeys.v44574,
       maskMove1471)]⟩,
     ⟨(blockIndex 220), (blockIndex 225), mark220, mark225, template504, [
       (EN.Certificate.SharedKeys.v40590, maskMove677), (EN.Certificate.SharedKeys.v44577,
       maskMove1471)]⟩,
     ⟨(blockIndex 220), (blockIndex 226), mark220, mark226, template505, [
       (EN.Certificate.SharedKeys.v44309, maskMove713), (EN.Certificate.SharedKeys.v45669,
       maskMove1512)]⟩,
     ⟨(blockIndex 220), (blockIndex 228), mark220, mark228, template505, [
       (EN.Certificate.SharedKeys.v44299, maskMove713), (EN.Certificate.SharedKeys.v45674,
       maskMove1512)]⟩,
     ⟨(blockIndex 220), (blockIndex 229), mark220, mark229, template505, [
       (EN.Certificate.SharedKeys.v44308, maskMove713), (EN.Certificate.SharedKeys.v45685,
       maskMove1512)]⟩,
     ⟨(blockIndex 220), (blockIndex 230), mark220, mark230, template505, [
       (EN.Certificate.SharedKeys.v44302, maskMove709), (EN.Certificate.SharedKeys.v45684,
       maskMove1512)]⟩,
     ⟨(blockIndex 220), (blockIndex 232), mark220, mark232, template505, [
       (EN.Certificate.SharedKeys.v44307, maskMove709), (EN.Certificate.SharedKeys.v45678,
       maskMove1512)]⟩,
     ⟨(blockIndex 220), (blockIndex 233), mark220, mark233, template505, [
       (EN.Certificate.SharedKeys.v44305, maskMove713), (EN.Certificate.SharedKeys.v45681,
       maskMove1512)]⟩,
     ⟨(blockIndex 220), (blockIndex 234), mark220, mark234, template506, [
       (EN.Certificate.SharedKeys.v45654, maskMove719), (EN.Certificate.SharedKeys.v45756,
       maskMove1517)]⟩,
     ⟨(blockIndex 220), (blockIndex 236), mark220, mark236, template506, [
       (EN.Certificate.SharedKeys.v45661, maskMove719), (EN.Certificate.SharedKeys.v45762,
       maskMove1517)]⟩,
     ⟨(blockIndex 220), (blockIndex 237), mark220, mark237, template506, [
       (EN.Certificate.SharedKeys.v45643, maskMove719), (EN.Certificate.SharedKeys.v45745,
       maskMove1517)]⟩,
     ⟨(blockIndex 220), (blockIndex 238), mark220, mark238, template506, [
       (EN.Certificate.SharedKeys.v45685, maskMove719), (EN.Certificate.SharedKeys.v45773,
       maskMove1517)]⟩,
     ⟨(blockIndex 220), (blockIndex 239), mark220, mark239, template506, [
       (EN.Certificate.SharedKeys.v45684, maskMove719), (EN.Certificate.SharedKeys.v45772,
       maskMove1517)]⟩,
     ⟨(blockIndex 220), (blockIndex 241), mark220, mark241, template506, [
       (EN.Certificate.SharedKeys.v45678, maskMove719), (EN.Certificate.SharedKeys.v45766,
       maskMove1517)]⟩,
     ⟨(blockIndex 220), (blockIndex 242), mark220, mark242, template506, [
       (EN.Certificate.SharedKeys.v45681, maskMove719), (EN.Certificate.SharedKeys.v45769,
       maskMove1517)]⟩,
     ⟨(blockIndex 220), (blockIndex 243), mark220, mark243, template507, [
       (EN.Certificate.SharedKeys.v45627, maskMove723), (EN.Certificate.SharedKeys.v46227,
       maskMove1522)]⟩,
     ⟨(blockIndex 220), (blockIndex 244), mark220, mark244, template507, [
       (EN.Certificate.SharedKeys.v45629, maskMove723), (EN.Certificate.SharedKeys.v46230,
       maskMove1522)]⟩,
     ⟨(blockIndex 220), (blockIndex 245), mark220, mark245, template507, [
       (EN.Certificate.SharedKeys.v45633, maskMove723), (EN.Certificate.SharedKeys.v46234,
       maskMove1522)]⟩,
     ⟨(blockIndex 220), (blockIndex 246), mark220, mark246, template507, [
       (EN.Certificate.SharedKeys.v45625, maskMove723), (EN.Certificate.SharedKeys.v46225,
       maskMove1522)]⟩] (by checked_rfl)

end Representatives22080

namespace Representatives22112


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0011

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0012

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0015

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0016

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 220), (blockIndex 247), mark220, mark247, template507, [
      (EN.Certificate.SharedKeys.v45628, maskMove723), (EN.Certificate.SharedKeys.v46228,
      maskMove1522)]⟩,
     ⟨(blockIndex 220), (blockIndex 248), mark220, mark248, template507, [
       (EN.Certificate.SharedKeys.v45626, maskMove723), (EN.Certificate.SharedKeys.v46203,
       maskMove1522)]⟩,
     ⟨(blockIndex 220), (blockIndex 249), mark220, mark249, template507, [
       (EN.Certificate.SharedKeys.v45630, maskMove723), (EN.Certificate.SharedKeys.v46231,
       maskMove1522)]⟩,
     ⟨(blockIndex 220), (blockIndex 250), mark220, mark250, template507, [
       (EN.Certificate.SharedKeys.v45632, maskMove723), (EN.Certificate.SharedKeys.v46222,
       maskMove1521)]⟩,
     ⟨(blockIndex 220), (blockIndex 251), mark220, mark251, template507, [
       (EN.Certificate.SharedKeys.v45631, maskMove723), (EN.Certificate.SharedKeys.v46215,
       maskMove1522)]⟩,
     ⟨(blockIndex 220), (blockIndex 252), mark220, mark252, template508, [
       (EN.Certificate.SharedKeys.v46226, maskMove727), (EN.Certificate.SharedKeys.v46311,
       maskMove1525)]⟩,
     ⟨(blockIndex 220), (blockIndex 253), mark220, mark253, template508, [
       (EN.Certificate.SharedKeys.v46229, maskMove727), (EN.Certificate.SharedKeys.v46318,
       maskMove1525)]⟩,
     ⟨(blockIndex 220), (blockIndex 254), mark220, mark254, template508, [
       (EN.Certificate.SharedKeys.v46233, maskMove727), (EN.Certificate.SharedKeys.v46323,
       maskMove1525)]⟩,
     ⟨(blockIndex 220), (blockIndex 255), mark220, mark255, template508, [
       (EN.Certificate.SharedKeys.v46210, maskMove726), (EN.Certificate.SharedKeys.v46268,
       maskMove1525)]⟩,
     ⟨(blockIndex 220), (blockIndex 256), mark220, mark256, template508, [
       (EN.Certificate.SharedKeys.v46225, maskMove727), (EN.Certificate.SharedKeys.v46326,
       maskMove1525)]⟩,
     ⟨(blockIndex 220), (blockIndex 257), mark220, mark257, template508, [
       (EN.Certificate.SharedKeys.v46228, maskMove727), (EN.Certificate.SharedKeys.v46327,
       maskMove1525)]⟩,
     ⟨(blockIndex 220), (blockIndex 258), mark220, mark258, template508, [
       (EN.Certificate.SharedKeys.v46203, maskMove727), (EN.Certificate.SharedKeys.v46278,
       maskMove1525)]⟩,
     ⟨(blockIndex 220), (blockIndex 259), mark220, mark259, template508, [
       (EN.Certificate.SharedKeys.v46231, maskMove727), (EN.Certificate.SharedKeys.v46328,
       maskMove1525)]⟩,
     ⟨(blockIndex 220), (blockIndex 260), mark220, mark260, template508, [
       (EN.Certificate.SharedKeys.v46222, maskMove726), (EN.Certificate.SharedKeys.v46287,
       maskMove1525)]⟩,
     ⟨(blockIndex 220), (blockIndex 261), mark220, mark261, template508, [
       (EN.Certificate.SharedKeys.v46215, maskMove727), (EN.Certificate.SharedKeys.v46295,
       maskMove1525)]⟩,
     ⟨(blockIndex 220), (blockIndex 281), mark220, mark281, template511, [
       (EN.Certificate.SharedKeys.v45730, maskMove764), (EN.Certificate.SharedKeys.v46300,
       maskMove1562)]⟩,
     ⟨(blockIndex 220), (blockIndex 283), mark220, mark283, template511, [
       (EN.Certificate.SharedKeys.v45734, maskMove764), (EN.Certificate.SharedKeys.v46304,
       maskMove1562)]⟩,
     ⟨(blockIndex 220), (blockIndex 284), mark220, mark284, template511, [
       (EN.Certificate.SharedKeys.v45728, maskMove764), (EN.Certificate.SharedKeys.v46298,
       maskMove1562)]⟩,
     ⟨(blockIndex 220), (blockIndex 285), mark220, mark285, template511, [
       (EN.Certificate.SharedKeys.v45731, maskMove764), (EN.Certificate.SharedKeys.v46301,
       maskMove1562)]⟩,
     ⟨(blockIndex 220), (blockIndex 286), mark220, mark286, template511, [
       (EN.Certificate.SharedKeys.v45729, maskMove764), (EN.Certificate.SharedKeys.v46261,
       maskMove1562)]⟩,
     ⟨(blockIndex 220), (blockIndex 289), mark220, mark289, template511, [
       (EN.Certificate.SharedKeys.v45733, maskMove764), (EN.Certificate.SharedKeys.v46291,
       maskMove1562)]⟩,
     ⟨(blockIndex 220), (blockIndex 290), mark220, mark290, template511, [
       (EN.Certificate.SharedKeys.v45732, maskMove764), (EN.Certificate.SharedKeys.v46283,
       maskMove1562)]⟩,
     ⟨(blockIndex 220), (blockIndex 291), mark220, mark291, template512, [
       (EN.Certificate.SharedKeys.v46299, maskMove770), (EN.Certificate.SharedKeys.v46352,
       maskMove1570)]⟩,
     ⟨(blockIndex 220), (blockIndex 293), mark220, mark293, template512, [
       (EN.Certificate.SharedKeys.v46303, maskMove770), (EN.Certificate.SharedKeys.v46355,
       maskMove1570)]⟩,
     ⟨(blockIndex 220), (blockIndex 294), mark220, mark294, template512, [
       (EN.Certificate.SharedKeys.v46274, maskMove770), (EN.Certificate.SharedKeys.v46342,
       maskMove1568)]⟩,
     ⟨(blockIndex 220), (blockIndex 295), mark220, mark295, template512, [
       (EN.Certificate.SharedKeys.v46298, maskMove770), (EN.Certificate.SharedKeys.v46351,
       maskMove1570)]⟩,
     ⟨(blockIndex 220), (blockIndex 296), mark220, mark296, template512, [
       (EN.Certificate.SharedKeys.v46301, maskMove770), (EN.Certificate.SharedKeys.v46353,
       maskMove1570)]⟩,
     ⟨(blockIndex 220), (blockIndex 297), mark220, mark297, template512, [
       (EN.Certificate.SharedKeys.v46261, maskMove770), (EN.Certificate.SharedKeys.v46337,
       maskMove1570)]⟩,
     ⟨(blockIndex 220), (blockIndex 300), mark220, mark300, template512, [
       (EN.Certificate.SharedKeys.v46291, maskMove770), (EN.Certificate.SharedKeys.v46349,
       maskMove1568)]⟩,
     ⟨(blockIndex 220), (blockIndex 301), mark220, mark301, template512, [
       (EN.Certificate.SharedKeys.v46283, maskMove770), (EN.Certificate.SharedKeys.v46346,
       maskMove1570)]⟩,
     ⟨(blockIndex 221), (blockIndex 221), mark221, mark221, template504, [
       (EN.Certificate.SharedKeys.v40611, maskMove676), (EN.Certificate.SharedKeys.v44588,
       maskMove1469)]⟩,
     ⟨(blockIndex 221), (blockIndex 222), mark221, mark222, template504, [
       (EN.Certificate.SharedKeys.v40602, maskMove677), (EN.Certificate.SharedKeys.v44580,
       maskMove1471)]⟩] (by checked_rfl)

end Representatives22112

end EN.Certificate.ReplayFlagActions.Block339
end
end
end
end

/- ENReplay.Batches.GroupedProofsBlock339.B0028 -/
section
section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives22144


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0011

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0015

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 221), (blockIndex 223), mark221, mark223, template504, [
      (EN.Certificate.SharedKeys.v40612, maskMove676), (EN.Certificate.SharedKeys.v44589,
      maskMove1469)]⟩,
     ⟨(blockIndex 221), (blockIndex 224), mark221, mark224, template504, [
       (EN.Certificate.SharedKeys.v40605, maskMove678), (EN.Certificate.SharedKeys.v44583,
       maskMove1472)]⟩,
     ⟨(blockIndex 221), (blockIndex 225), mark221, mark225, template504, [
       (EN.Certificate.SharedKeys.v40615, maskMove677), (EN.Certificate.SharedKeys.v44591,
       maskMove1471)]⟩,
     ⟨(blockIndex 221), (blockIndex 226), mark221, mark226, template505, [
       (EN.Certificate.SharedKeys.v44300, maskMove709), (EN.Certificate.SharedKeys.v45667,
       maskMove1512)]⟩,
     ⟨(blockIndex 221), (blockIndex 227), mark221, mark227, template505, [
       (EN.Certificate.SharedKeys.v44301, maskMove709), (EN.Certificate.SharedKeys.v45668,
       maskMove1513)]⟩,
     ⟨(blockIndex 221), (blockIndex 228), mark221, mark228, template505, [
       (EN.Certificate.SharedKeys.v44297, maskMove713), (EN.Certificate.SharedKeys.v45673,
       maskMove1512)]⟩,
     ⟨(blockIndex 221), (blockIndex 229), mark221, mark229, template505, [
       (EN.Certificate.SharedKeys.v44302, maskMove709), (EN.Certificate.SharedKeys.v45684,
       maskMove1512)]⟩,
     ⟨(blockIndex 221), (blockIndex 230), mark221, mark230, template505, [
       (EN.Certificate.SharedKeys.v44294, maskMove709), (EN.Certificate.SharedKeys.v45682,
       maskMove1512)]⟩,
     ⟨(blockIndex 221), (blockIndex 231), mark221, mark231, template505, [
       (EN.Certificate.SharedKeys.v44295, maskMove709), (EN.Certificate.SharedKeys.v45683,
       maskMove1512)]⟩,
     ⟨(blockIndex 221), (blockIndex 232), mark221, mark232, template505, [
       (EN.Certificate.SharedKeys.v44296, maskMove709), (EN.Certificate.SharedKeys.v45677,
       maskMove1512)]⟩,
     ⟨(blockIndex 221), (blockIndex 233), mark221, mark233, template505, [
       (EN.Certificate.SharedKeys.v44298, maskMove709), (EN.Certificate.SharedKeys.v45680,
       maskMove1512)]⟩,
     ⟨(blockIndex 221), (blockIndex 234), mark221, mark234, template506, [
       (EN.Certificate.SharedKeys.v45652, maskMove719), (EN.Certificate.SharedKeys.v45754,
       maskMove1517)]⟩,
     ⟨(blockIndex 221), (blockIndex 235), mark221, mark235, template506, [
       (EN.Certificate.SharedKeys.v45653, maskMove720), (EN.Certificate.SharedKeys.v45755,
       maskMove1518)]⟩,
     ⟨(blockIndex 221), (blockIndex 236), mark221, mark236, template506, [
       (EN.Certificate.SharedKeys.v45660, maskMove719), (EN.Certificate.SharedKeys.v45761,
       maskMove1517)]⟩,
     ⟨(blockIndex 221), (blockIndex 237), mark221, mark237, template506, [
       (EN.Certificate.SharedKeys.v45642, maskMove719), (EN.Certificate.SharedKeys.v45744,
       maskMove1517)]⟩,
     ⟨(blockIndex 221), (blockIndex 238), mark221, mark238, template506, [
       (EN.Certificate.SharedKeys.v45684, maskMove719), (EN.Certificate.SharedKeys.v45772,
       maskMove1517)]⟩,
     ⟨(blockIndex 221), (blockIndex 239), mark221, mark239, template506, [
       (EN.Certificate.SharedKeys.v45682, maskMove719), (EN.Certificate.SharedKeys.v45770,
       maskMove1517)]⟩,
     ⟨(blockIndex 221), (blockIndex 240), mark221, mark240, template506, [
       (EN.Certificate.SharedKeys.v45683, maskMove719), (EN.Certificate.SharedKeys.v45771,
       maskMove1517)]⟩,
     ⟨(blockIndex 221), (blockIndex 241), mark221, mark241, template506, [
       (EN.Certificate.SharedKeys.v45677, maskMove719), (EN.Certificate.SharedKeys.v45765,
       maskMove1517)]⟩,
     ⟨(blockIndex 221), (blockIndex 242), mark221, mark242, template506, [
       (EN.Certificate.SharedKeys.v45680, maskMove719), (EN.Certificate.SharedKeys.v45768,
       maskMove1517)]⟩,
     ⟨(blockIndex 221), (blockIndex 243), mark221, mark243, template507, [
       (EN.Certificate.SharedKeys.v45646, maskMove723), (EN.Certificate.SharedKeys.v46241,
       maskMove1522)]⟩,
     ⟨(blockIndex 221), (blockIndex 244), mark221, mark244, template507, [
       (EN.Certificate.SharedKeys.v45656, maskMove723), (EN.Certificate.SharedKeys.v46248,
       maskMove1522)]⟩,
     ⟨(blockIndex 221), (blockIndex 245), mark221, mark245, template507, [
       (EN.Certificate.SharedKeys.v45660, maskMove723), (EN.Certificate.SharedKeys.v46251,
       maskMove1522)]⟩,
     ⟨(blockIndex 221), (blockIndex 246), mark221, mark246, template507, [
       (EN.Certificate.SharedKeys.v45628, maskMove723), (EN.Certificate.SharedKeys.v46228,
       maskMove1522)]⟩,
     ⟨(blockIndex 221), (blockIndex 247), mark221, mark247, template507, [
       (EN.Certificate.SharedKeys.v45655, maskMove723), (EN.Certificate.SharedKeys.v46247,
       maskMove1522)]⟩,
     ⟨(blockIndex 221), (blockIndex 248), mark221, mark248, template507, [
       (EN.Certificate.SharedKeys.v45637, maskMove723), (EN.Certificate.SharedKeys.v46206,
       maskMove1522)]⟩,
     ⟨(blockIndex 221), (blockIndex 249), mark221, mark249, template507, [
       (EN.Certificate.SharedKeys.v45657, maskMove723), (EN.Certificate.SharedKeys.v46249,
       maskMove1522)]⟩,
     ⟨(blockIndex 221), (blockIndex 250), mark221, mark250, template507, [
       (EN.Certificate.SharedKeys.v45659, maskMove723), (EN.Certificate.SharedKeys.v46223,
       maskMove1521)]⟩,
     ⟨(blockIndex 221), (blockIndex 251), mark221, mark251, template507, [
       (EN.Certificate.SharedKeys.v45658, maskMove723), (EN.Certificate.SharedKeys.v46218,
       maskMove1522)]⟩,
     ⟨(blockIndex 221), (blockIndex 252), mark221, mark252, template508, [
       (EN.Certificate.SharedKeys.v46237, maskMove727), (EN.Certificate.SharedKeys.v46312,
       maskMove1525)]⟩,
     ⟨(blockIndex 221), (blockIndex 253), mark221, mark253, template508, [
       (EN.Certificate.SharedKeys.v46245, maskMove726), (EN.Certificate.SharedKeys.v46319,
       maskMove1525)]⟩,
     ⟨(blockIndex 221), (blockIndex 254), mark221, mark254, template508, [
       (EN.Certificate.SharedKeys.v46250, maskMove727), (EN.Certificate.SharedKeys.v46324,
       maskMove1525)]⟩] (by checked_rfl)

end Representatives22144

namespace Representatives22176


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0011

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0012

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0015

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 221), (blockIndex 255), mark221, mark255, template508, [
      (EN.Certificate.SharedKeys.v46211, maskMove726), (EN.Certificate.SharedKeys.v46269,
      maskMove1525)]⟩,
     ⟨(blockIndex 221), (blockIndex 256), mark221, mark256, template508, [
       (EN.Certificate.SharedKeys.v46228, maskMove727), (EN.Certificate.SharedKeys.v46327,
       maskMove1525)]⟩,
     ⟨(blockIndex 221), (blockIndex 257), mark221, mark257, template508, [
       (EN.Certificate.SharedKeys.v46247, maskMove727), (EN.Certificate.SharedKeys.v46329,
       maskMove1525)]⟩,
     ⟨(blockIndex 221), (blockIndex 258), mark221, mark258, template508, [
       (EN.Certificate.SharedKeys.v46206, maskMove727), (EN.Certificate.SharedKeys.v46279,
       maskMove1525)]⟩,
     ⟨(blockIndex 221), (blockIndex 259), mark221, mark259, template508, [
       (EN.Certificate.SharedKeys.v46249, maskMove727), (EN.Certificate.SharedKeys.v46330,
       maskMove1525)]⟩,
     ⟨(blockIndex 221), (blockIndex 260), mark221, mark260, template508, [
       (EN.Certificate.SharedKeys.v46223, maskMove726), (EN.Certificate.SharedKeys.v46288,
       maskMove1525)]⟩,
     ⟨(blockIndex 221), (blockIndex 261), mark221, mark261, template508, [
       (EN.Certificate.SharedKeys.v46218, maskMove727), (EN.Certificate.SharedKeys.v46296,
       maskMove1525)]⟩,
     ⟨(blockIndex 221), (blockIndex 262), mark221, mark262, template509, [
       (EN.Certificate.SharedKeys.v45664, maskMove755), (EN.Certificate.SharedKeys.v46253,
       maskMove1555)]⟩,
     ⟨(blockIndex 221), (blockIndex 263), mark221, mark263, template509, [
       (EN.Certificate.SharedKeys.v45649, maskMove755), (EN.Certificate.SharedKeys.v46244,
       maskMove1555)]⟩,
     ⟨(blockIndex 221), (blockIndex 264), mark221, mark264, template509, [
       (EN.Certificate.SharedKeys.v45673, maskMove755), (EN.Certificate.SharedKeys.v46255,
       maskMove1555)]⟩,
     ⟨(blockIndex 221), (blockIndex 265), mark221, mark265, template509, [
       (EN.Certificate.SharedKeys.v45630, maskMove755), (EN.Certificate.SharedKeys.v46231,
       maskMove1555)]⟩,
     ⟨(blockIndex 221), (blockIndex 266), mark221, mark266, template509, [
       (EN.Certificate.SharedKeys.v45670, maskMove755), (EN.Certificate.SharedKeys.v46254,
       maskMove1555)]⟩,
     ⟨(blockIndex 221), (blockIndex 267), mark221, mark267, template509, [
       (EN.Certificate.SharedKeys.v45657, maskMove755), (EN.Certificate.SharedKeys.v46249,
       maskMove1555)]⟩,
     ⟨(blockIndex 221), (blockIndex 268), mark221, mark268, template509, [
       (EN.Certificate.SharedKeys.v45639, maskMove755), (EN.Certificate.SharedKeys.v46209,
       maskMove1555)]⟩,
     ⟨(blockIndex 221), (blockIndex 269), mark221, mark269, template509, [
       (EN.Certificate.SharedKeys.v45672, maskMove755), (EN.Certificate.SharedKeys.v46224,
       maskMove1554)]⟩,
     ⟨(blockIndex 221), (blockIndex 270), mark221, mark270, template509, [
       (EN.Certificate.SharedKeys.v45671, maskMove755), (EN.Certificate.SharedKeys.v46221,
       maskMove1555)]⟩,
     ⟨(blockIndex 221), (blockIndex 271), mark221, mark271, template510, [
       (EN.Certificate.SharedKeys.v46246, maskMove758), (EN.Certificate.SharedKeys.v46320,
       maskMove1558)]⟩,
     ⟨(blockIndex 221), (blockIndex 272), mark221, mark272, template510, [
       (EN.Certificate.SharedKeys.v46239, maskMove759), (EN.Certificate.SharedKeys.v46313,
       maskMove1558)]⟩,
     ⟨(blockIndex 221), (blockIndex 273), mark221, mark273, template510, [
       (EN.Certificate.SharedKeys.v46251, maskMove758), (EN.Certificate.SharedKeys.v46325,
       maskMove1558)]⟩,
     ⟨(blockIndex 221), (blockIndex 274), mark221, mark274, template510, [
       (EN.Certificate.SharedKeys.v46212, maskMove758), (EN.Certificate.SharedKeys.v46270,
       maskMove1558)]⟩,
     ⟨(blockIndex 221), (blockIndex 275), mark221, mark275, template510, [
       (EN.Certificate.SharedKeys.v46231, maskMove759), (EN.Certificate.SharedKeys.v46328,
       maskMove1558)]⟩,
     ⟨(blockIndex 221), (blockIndex 276), mark221, mark276, template510, [
       (EN.Certificate.SharedKeys.v46254, maskMove759), (EN.Certificate.SharedKeys.v46331,
       maskMove1558)]⟩,
     ⟨(blockIndex 221), (blockIndex 277), mark221, mark277, template510, [
       (EN.Certificate.SharedKeys.v46249, maskMove759), (EN.Certificate.SharedKeys.v46330,
       maskMove1558)]⟩,
     ⟨(blockIndex 221), (blockIndex 278), mark221, mark278, template510, [
       (EN.Certificate.SharedKeys.v46209, maskMove759), (EN.Certificate.SharedKeys.v46280,
       maskMove1558)]⟩,
     ⟨(blockIndex 221), (blockIndex 279), mark221, mark279, template510, [
       (EN.Certificate.SharedKeys.v46224, maskMove758), (EN.Certificate.SharedKeys.v46289,
       maskMove1558)]⟩,
     ⟨(blockIndex 221), (blockIndex 280), mark221, mark280, template510, [
       (EN.Certificate.SharedKeys.v46221, maskMove759), (EN.Certificate.SharedKeys.v46297,
       maskMove1558)]⟩,
     ⟨(blockIndex 221), (blockIndex 281), mark221, mark281, template511, [
       (EN.Certificate.SharedKeys.v45748, maskMove764), (EN.Certificate.SharedKeys.v46315,
       maskMove1562)]⟩,
     ⟨(blockIndex 221), (blockIndex 282), mark221, mark282, template511, [
       (EN.Certificate.SharedKeys.v45751, maskMove765), (EN.Certificate.SharedKeys.v46317,
       maskMove1563)]⟩,
     ⟨(blockIndex 221), (blockIndex 283), mark221, mark283, template511, [
       (EN.Certificate.SharedKeys.v45761, maskMove764), (EN.Certificate.SharedKeys.v46325,
       maskMove1562)]⟩,
     ⟨(blockIndex 221), (blockIndex 284), mark221, mark284, template511, [
       (EN.Certificate.SharedKeys.v45731, maskMove764), (EN.Certificate.SharedKeys.v46301,
       maskMove1562)]⟩,
     ⟨(blockIndex 221), (blockIndex 285), mark221, mark285, template511, [
       (EN.Certificate.SharedKeys.v45757, maskMove764), (EN.Certificate.SharedKeys.v46321,
       maskMove1562)]⟩,
     ⟨(blockIndex 221), (blockIndex 286), mark221, mark286, template511, [
       (EN.Certificate.SharedKeys.v45738, maskMove764), (EN.Certificate.SharedKeys.v46264,
       maskMove1562)]⟩] (by checked_rfl)

end Representatives22176

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives22208


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0011

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0012

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0015

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0016

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 221), (blockIndex 287), mark221, mark287, template511, [
      (EN.Certificate.SharedKeys.v45758, maskMove764), (EN.Certificate.SharedKeys.v46322,
      maskMove1562)]⟩,
     ⟨(blockIndex 221), (blockIndex 288), mark221, mark288, template511, [
       (EN.Certificate.SharedKeys.v45741, maskMove765), (EN.Certificate.SharedKeys.v46267,
       maskMove1563)]⟩,
     ⟨(blockIndex 221), (blockIndex 289), mark221, mark289, template511, [
       (EN.Certificate.SharedKeys.v45760, maskMove764), (EN.Certificate.SharedKeys.v46294,
       maskMove1562)]⟩,
     ⟨(blockIndex 221), (blockIndex 290), mark221, mark290, template511, [
       (EN.Certificate.SharedKeys.v45759, maskMove764), (EN.Certificate.SharedKeys.v46286,
       maskMove1562)]⟩,
     ⟨(blockIndex 221), (blockIndex 291), mark221, mark291, template512, [
       (EN.Certificate.SharedKeys.v46307, maskMove770), (EN.Certificate.SharedKeys.v46358,
       maskMove1570)]⟩,
     ⟨(blockIndex 221), (blockIndex 292), mark221, mark292, template512, [
       (EN.Certificate.SharedKeys.v46310, maskMove771), (EN.Certificate.SharedKeys.v46360,
       maskMove1571)]⟩,
     ⟨(blockIndex 221), (blockIndex 293), mark221, mark293, template512, [
       (EN.Certificate.SharedKeys.v46324, maskMove770), (EN.Certificate.SharedKeys.v46363,
       maskMove1570)]⟩,
     ⟨(blockIndex 221), (blockIndex 294), mark221, mark294, template512, [
       (EN.Certificate.SharedKeys.v46277, maskMove770), (EN.Certificate.SharedKeys.v46343,
       maskMove1568)]⟩,
     ⟨(blockIndex 221), (blockIndex 295), mark221, mark295, template512, [
       (EN.Certificate.SharedKeys.v46301, maskMove770), (EN.Certificate.SharedKeys.v46353,
       maskMove1570)]⟩,
     ⟨(blockIndex 221), (blockIndex 296), mark221, mark296, template512, [
       (EN.Certificate.SharedKeys.v46321, maskMove770), (EN.Certificate.SharedKeys.v46361,
       maskMove1570)]⟩,
     ⟨(blockIndex 221), (blockIndex 297), mark221, mark297, template512, [
       (EN.Certificate.SharedKeys.v46264, maskMove770), (EN.Certificate.SharedKeys.v46339,
       maskMove1570)]⟩,
     ⟨(blockIndex 221), (blockIndex 298), mark221, mark298, template512, [
       (EN.Certificate.SharedKeys.v46322, maskMove770), (EN.Certificate.SharedKeys.v46362,
       maskMove1570)]⟩,
     ⟨(blockIndex 221), (blockIndex 299), mark221, mark299, template512, [
       (EN.Certificate.SharedKeys.v46267, maskMove771), (EN.Certificate.SharedKeys.v46341,
       maskMove1571)]⟩,
     ⟨(blockIndex 221), (blockIndex 300), mark221, mark300, template512, [
       (EN.Certificate.SharedKeys.v46294, maskMove770), (EN.Certificate.SharedKeys.v46350,
       maskMove1568)]⟩,
     ⟨(blockIndex 221), (blockIndex 301), mark221, mark301, template512, [
       (EN.Certificate.SharedKeys.v46286, maskMove770), (EN.Certificate.SharedKeys.v46348,
       maskMove1570)]⟩,
     ⟨(blockIndex 222), (blockIndex 222), mark222, mark222, template504, [
       (EN.Certificate.SharedKeys.v40601, maskMove676), (EN.Certificate.SharedKeys.v44579,
       maskMove1474)]⟩,
     ⟨(blockIndex 222), (blockIndex 224), mark222, mark224, template504, [
       (EN.Certificate.SharedKeys.v40604, maskMove676), (EN.Certificate.SharedKeys.v44582,
       maskMove1473)]⟩,
     ⟨(blockIndex 222), (blockIndex 225), mark222, mark225, template504, [
       (EN.Certificate.SharedKeys.v40610, maskMove676), (EN.Certificate.SharedKeys.v44587,
       maskMove1473)]⟩,
     ⟨(blockIndex 222), (blockIndex 226), mark222, mark226, template505, [
       (EN.Certificate.SharedKeys.v44312, maskMove713), (EN.Certificate.SharedKeys.v45647,
       maskMove1512)]⟩,
     ⟨(blockIndex 222), (blockIndex 227), mark222, mark227, template505, [
       (EN.Certificate.SharedKeys.v44313, maskMove714), (EN.Certificate.SharedKeys.v45648,
       maskMove1512)]⟩,
     ⟨(blockIndex 222), (blockIndex 228), mark222, mark228, template505, [
       (EN.Certificate.SharedKeys.v44301, maskMove713), (EN.Certificate.SharedKeys.v45649,
       maskMove1512)]⟩,
     ⟨(blockIndex 222), (blockIndex 229), mark222, mark229, template505, [
       (EN.Certificate.SharedKeys.v44309, maskMove714), (EN.Certificate.SharedKeys.v45654,
       maskMove1512)]⟩,
     ⟨(blockIndex 222), (blockIndex 230), mark222, mark230, template505, [
       (EN.Certificate.SharedKeys.v44300, maskMove711), (EN.Certificate.SharedKeys.v45652,
       maskMove1512)]⟩,
     ⟨(blockIndex 222), (blockIndex 231), mark222, mark231, template505, [
       (EN.Certificate.SharedKeys.v44301, maskMove712), (EN.Certificate.SharedKeys.v45653,
       maskMove1512)]⟩,
     ⟨(blockIndex 222), (blockIndex 232), mark222, mark232, template505, [
       (EN.Certificate.SharedKeys.v44306, maskMove711), (EN.Certificate.SharedKeys.v45650,
       maskMove1512)]⟩,
     ⟨(blockIndex 222), (blockIndex 233), mark222, mark233, template505, [
       (EN.Certificate.SharedKeys.v44306, maskMove714), (EN.Certificate.SharedKeys.v45651,
       maskMove1512)]⟩,
     ⟨(blockIndex 222), (blockIndex 234), mark222, mark234, template506, [
       (EN.Certificate.SharedKeys.v45647, maskMove719), (EN.Certificate.SharedKeys.v45749,
       maskMove1517)]⟩,
     ⟨(blockIndex 222), (blockIndex 235), mark222, mark235, template506, [
       (EN.Certificate.SharedKeys.v45648, maskMove720), (EN.Certificate.SharedKeys.v45750,
       maskMove1518)]⟩,
     ⟨(blockIndex 222), (blockIndex 236), mark222, mark236, template506, [
       (EN.Certificate.SharedKeys.v45656, maskMove719), (EN.Certificate.SharedKeys.v45751,
       maskMove1519)]⟩,
     ⟨(blockIndex 222), (blockIndex 237), mark222, mark237, template506, [
       (EN.Certificate.SharedKeys.v45638, maskMove719), (EN.Certificate.SharedKeys.v45740,
       maskMove1517)]⟩,
     ⟨(blockIndex 222), (blockIndex 238), mark222, mark238, template506, [
       (EN.Certificate.SharedKeys.v45669, maskMove719), (EN.Certificate.SharedKeys.v45756,
       maskMove1519)]⟩,
     ⟨(blockIndex 222), (blockIndex 239), mark222, mark239, template506, [
       (EN.Certificate.SharedKeys.v45667, maskMove719), (EN.Certificate.SharedKeys.v45754,
       maskMove1519)]⟩] (by checked_rfl)

end Representatives22208

namespace Representatives22240


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0011

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0012

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0015

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 222), (blockIndex 240), mark222, mark240, template506, [
      (EN.Certificate.SharedKeys.v45668, maskMove719), (EN.Certificate.SharedKeys.v45755,
      maskMove1519)]⟩,
     ⟨(blockIndex 222), (blockIndex 241), mark222, mark241, template506, [
       (EN.Certificate.SharedKeys.v45665, maskMove719), (EN.Certificate.SharedKeys.v45752,
       maskMove1519)]⟩,
     ⟨(blockIndex 222), (blockIndex 242), mark222, mark242, template506, [
       (EN.Certificate.SharedKeys.v45666, maskMove719), (EN.Certificate.SharedKeys.v45753,
       maskMove1519)]⟩,
     ⟨(blockIndex 222), (blockIndex 243), mark222, mark243, template507, [
       (EN.Certificate.SharedKeys.v45645, maskMove723), (EN.Certificate.SharedKeys.v46236,
       maskMove1522)]⟩,
     ⟨(blockIndex 222), (blockIndex 244), mark222, mark244, template507, [
       (EN.Certificate.SharedKeys.v45648, maskMove724), (EN.Certificate.SharedKeys.v46238,
       maskMove1522)]⟩,
     ⟨(blockIndex 222), (blockIndex 245), mark222, mark245, template507, [
       (EN.Certificate.SharedKeys.v45653, maskMove724), (EN.Certificate.SharedKeys.v46239,
       maskMove1521)]⟩,
     ⟨(blockIndex 222), (blockIndex 246), mark222, mark246, template507, [
       (EN.Certificate.SharedKeys.v45627, maskMove724), (EN.Certificate.SharedKeys.v46226,
       maskMove1522)]⟩,
     ⟨(blockIndex 222), (blockIndex 247), mark222, mark247, template507, [
       (EN.Certificate.SharedKeys.v45646, maskMove724), (EN.Certificate.SharedKeys.v46237,
       maskMove1522)]⟩,
     ⟨(blockIndex 222), (blockIndex 248), mark222, mark248, template507, [
       (EN.Certificate.SharedKeys.v45636, maskMove724), (EN.Certificate.SharedKeys.v46204,
       maskMove1522)]⟩,
     ⟨(blockIndex 222), (blockIndex 249), mark222, mark249, template507, [
       (EN.Certificate.SharedKeys.v45649, maskMove724), (EN.Certificate.SharedKeys.v46239,
       maskMove1522)]⟩,
     ⟨(blockIndex 222), (blockIndex 250), mark222, mark250, template507, [
       (EN.Certificate.SharedKeys.v45651, maskMove724), (EN.Certificate.SharedKeys.v46216,
       maskMove1521)]⟩,
     ⟨(blockIndex 222), (blockIndex 251), mark222, mark251, template507, [
       (EN.Certificate.SharedKeys.v45650, maskMove724), (EN.Certificate.SharedKeys.v46216,
       maskMove1522)]⟩,
     ⟨(blockIndex 222), (blockIndex 252), mark222, mark252, template508, [
       (EN.Certificate.SharedKeys.v46236, maskMove727), (EN.Certificate.SharedKeys.v46308,
       maskMove1525)]⟩,
     ⟨(blockIndex 222), (blockIndex 253), mark222, mark253, template508, [
       (EN.Certificate.SharedKeys.v46242, maskMove727), (EN.Certificate.SharedKeys.v46309,
       maskMove1526)]⟩,
     ⟨(blockIndex 222), (blockIndex 254), mark222, mark254, template508, [
       (EN.Certificate.SharedKeys.v46245, maskMove727), (EN.Certificate.SharedKeys.v46310,
       maskMove1526)]⟩,
     ⟨(blockIndex 222), (blockIndex 255), mark222, mark255, template508, [
       (EN.Certificate.SharedKeys.v46207, maskMove726), (EN.Certificate.SharedKeys.v46265,
       maskMove1525)]⟩,
     ⟨(blockIndex 222), (blockIndex 256), mark222, mark256, template508, [
       (EN.Certificate.SharedKeys.v46227, maskMove727), (EN.Certificate.SharedKeys.v46311,
       maskMove1526)]⟩,
     ⟨(blockIndex 222), (blockIndex 257), mark222, mark257, template508, [
       (EN.Certificate.SharedKeys.v46241, maskMove727), (EN.Certificate.SharedKeys.v46312,
       maskMove1526)]⟩,
     ⟨(blockIndex 222), (blockIndex 258), mark222, mark258, template508, [
       (EN.Certificate.SharedKeys.v46205, maskMove727), (EN.Certificate.SharedKeys.v46275,
       maskMove1526)]⟩,
     ⟨(blockIndex 222), (blockIndex 259), mark222, mark259, template508, [
       (EN.Certificate.SharedKeys.v46244, maskMove727), (EN.Certificate.SharedKeys.v46313,
       maskMove1526)]⟩,
     ⟨(blockIndex 222), (blockIndex 260), mark222, mark260, template508, [
       (EN.Certificate.SharedKeys.v46219, maskMove726), (EN.Certificate.SharedKeys.v46284,
       maskMove1526)]⟩,
     ⟨(blockIndex 222), (blockIndex 261), mark222, mark261, template508, [
       (EN.Certificate.SharedKeys.v46217, maskMove727), (EN.Certificate.SharedKeys.v46292,
       maskMove1526)]⟩,
     ⟨(blockIndex 222), (blockIndex 262), mark222, mark262, template509, [
       (EN.Certificate.SharedKeys.v45663, maskMove755), (EN.Certificate.SharedKeys.v46243,
       maskMove1554)]⟩,
     ⟨(blockIndex 222), (blockIndex 263), mark222, mark263, template509, [
       (EN.Certificate.SharedKeys.v45648, maskMove755), (EN.Certificate.SharedKeys.v46242,
       maskMove1555)]⟩,
     ⟨(blockIndex 222), (blockIndex 264), mark222, mark264, template509, [
       (EN.Certificate.SharedKeys.v45668, maskMove756), (EN.Certificate.SharedKeys.v46244,
       maskMove1554)]⟩,
     ⟨(blockIndex 222), (blockIndex 265), mark222, mark265, template509, [
       (EN.Certificate.SharedKeys.v45629, maskMove756), (EN.Certificate.SharedKeys.v46229,
       maskMove1555)]⟩,
     ⟨(blockIndex 222), (blockIndex 266), mark222, mark266, template509, [
       (EN.Certificate.SharedKeys.v45664, maskMove756), (EN.Certificate.SharedKeys.v46246,
       maskMove1554)]⟩,
     ⟨(blockIndex 222), (blockIndex 267), mark222, mark267, template509, [
       (EN.Certificate.SharedKeys.v45656, maskMove756), (EN.Certificate.SharedKeys.v46245,
       maskMove1554)]⟩,
     ⟨(blockIndex 222), (blockIndex 268), mark222, mark268, template509, [
       (EN.Certificate.SharedKeys.v45638, maskMove756), (EN.Certificate.SharedKeys.v46207,
       maskMove1555)]⟩,
     ⟨(blockIndex 222), (blockIndex 269), mark222, mark269, template509, [
       (EN.Certificate.SharedKeys.v45666, maskMove756), (EN.Certificate.SharedKeys.v46217,
       maskMove1554)]⟩,
     ⟨(blockIndex 222), (blockIndex 270), mark222, mark270, template509, [
       (EN.Certificate.SharedKeys.v45665, maskMove756), (EN.Certificate.SharedKeys.v46219,
       maskMove1555)]⟩,
     ⟨(blockIndex 222), (blockIndex 271), mark222, mark271, template510, [
       (EN.Certificate.SharedKeys.v46243, maskMove758), (EN.Certificate.SharedKeys.v46316,
       maskMove1558)]⟩] (by checked_rfl)

end Representatives22240

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives22272


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0011

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0012

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0015

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0016

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 222), (blockIndex 272), mark222, mark272, template510, [
      (EN.Certificate.SharedKeys.v46238, maskMove759), (EN.Certificate.SharedKeys.v46309,
      maskMove1558)]⟩,
     ⟨(blockIndex 222), (blockIndex 273), mark222, mark273, template510, [
       (EN.Certificate.SharedKeys.v46248, maskMove758), (EN.Certificate.SharedKeys.v46317,
       maskMove1559)]⟩,
     ⟨(blockIndex 222), (blockIndex 274), mark222, mark274, template510, [
       (EN.Certificate.SharedKeys.v46208, maskMove758), (EN.Certificate.SharedKeys.v46266,
       maskMove1558)]⟩,
     ⟨(blockIndex 222), (blockIndex 275), mark222, mark275, template510, [
       (EN.Certificate.SharedKeys.v46230, maskMove759), (EN.Certificate.SharedKeys.v46318,
       maskMove1559)]⟩,
     ⟨(blockIndex 222), (blockIndex 276), mark222, mark276, template510, [
       (EN.Certificate.SharedKeys.v46253, maskMove759), (EN.Certificate.SharedKeys.v46320,
       maskMove1559)]⟩,
     ⟨(blockIndex 222), (blockIndex 277), mark222, mark277, template510, [
       (EN.Certificate.SharedKeys.v46248, maskMove759), (EN.Certificate.SharedKeys.v46319,
       maskMove1559)]⟩,
     ⟨(blockIndex 222), (blockIndex 278), mark222, mark278, template510, [
       (EN.Certificate.SharedKeys.v46208, maskMove759), (EN.Certificate.SharedKeys.v46276,
       maskMove1559)]⟩,
     ⟨(blockIndex 222), (blockIndex 279), mark222, mark279, template510, [
       (EN.Certificate.SharedKeys.v46220, maskMove758), (EN.Certificate.SharedKeys.v46285,
       maskMove1559)]⟩,
     ⟨(blockIndex 222), (blockIndex 280), mark222, mark280, template510, [
       (EN.Certificate.SharedKeys.v46220, maskMove759), (EN.Certificate.SharedKeys.v46293,
       maskMove1559)]⟩,
     ⟨(blockIndex 222), (blockIndex 281), mark222, mark281, template511, [
       (EN.Certificate.SharedKeys.v45747, maskMove764), (EN.Certificate.SharedKeys.v46306,
       maskMove1562)]⟩,
     ⟨(blockIndex 222), (blockIndex 282), mark222, mark282, template511, [
       (EN.Certificate.SharedKeys.v45750, maskMove766), (EN.Certificate.SharedKeys.v46309,
       maskMove1562)]⟩,
     ⟨(blockIndex 222), (blockIndex 283), mark222, mark283, template511, [
       (EN.Certificate.SharedKeys.v45755, maskMove766), (EN.Certificate.SharedKeys.v46313,
       maskMove1562)]⟩,
     ⟨(blockIndex 222), (blockIndex 284), mark222, mark284, template511, [
       (EN.Certificate.SharedKeys.v45730, maskMove766), (EN.Certificate.SharedKeys.v46299,
       maskMove1562)]⟩,
     ⟨(blockIndex 222), (blockIndex 285), mark222, mark285, template511, [
       (EN.Certificate.SharedKeys.v45748, maskMove766), (EN.Certificate.SharedKeys.v46307,
       maskMove1562)]⟩,
     ⟨(blockIndex 222), (blockIndex 286), mark222, mark286, template511, [
       (EN.Certificate.SharedKeys.v45737, maskMove766), (EN.Certificate.SharedKeys.v46262,
       maskMove1562)]⟩,
     ⟨(blockIndex 222), (blockIndex 287), mark222, mark287, template511, [
       (EN.Certificate.SharedKeys.v45751, maskMove766), (EN.Certificate.SharedKeys.v46310,
       maskMove1562)]⟩,
     ⟨(blockIndex 222), (blockIndex 288), mark222, mark288, template511, [
       (EN.Certificate.SharedKeys.v45740, maskMove767), (EN.Certificate.SharedKeys.v46265,
       maskMove1563)]⟩,
     ⟨(blockIndex 222), (blockIndex 289), mark222, mark289, template511, [
       (EN.Certificate.SharedKeys.v45753, maskMove766), (EN.Certificate.SharedKeys.v46292,
       maskMove1562)]⟩,
     ⟨(blockIndex 222), (blockIndex 290), mark222, mark290, template511, [
       (EN.Certificate.SharedKeys.v45752, maskMove766), (EN.Certificate.SharedKeys.v46284,
       maskMove1562)]⟩,
     ⟨(blockIndex 222), (blockIndex 291), mark222, mark291, template512, [
       (EN.Certificate.SharedKeys.v46306, maskMove770), (EN.Certificate.SharedKeys.v46357,
       maskMove1570)]⟩,
     ⟨(blockIndex 222), (blockIndex 292), mark222, mark292, template512, [
       (EN.Certificate.SharedKeys.v46309, maskMove771), (EN.Certificate.SharedKeys.v46359,
       maskMove1572)]⟩,
     ⟨(blockIndex 222), (blockIndex 293), mark222, mark293, template512, [
       (EN.Certificate.SharedKeys.v46319, maskMove770), (EN.Certificate.SharedKeys.v46360,
       maskMove1569)]⟩,
     ⟨(blockIndex 222), (blockIndex 294), mark222, mark294, template512, [
       (EN.Certificate.SharedKeys.v46276, maskMove770), (EN.Certificate.SharedKeys.v46340,
       maskMove1568)]⟩,
     ⟨(blockIndex 222), (blockIndex 295), mark222, mark295, template512, [
       (EN.Certificate.SharedKeys.v46300, maskMove770), (EN.Certificate.SharedKeys.v46352,
       maskMove1572)]⟩,
     ⟨(blockIndex 222), (blockIndex 296), mark222, mark296, template512, [
       (EN.Certificate.SharedKeys.v46315, maskMove770), (EN.Certificate.SharedKeys.v46358,
       maskMove1572)]⟩,
     ⟨(blockIndex 222), (blockIndex 297), mark222, mark297, template512, [
       (EN.Certificate.SharedKeys.v46263, maskMove770), (EN.Certificate.SharedKeys.v46338,
       maskMove1572)]⟩,
     ⟨(blockIndex 222), (blockIndex 298), mark222, mark298, template512, [
       (EN.Certificate.SharedKeys.v46317, maskMove770), (EN.Certificate.SharedKeys.v46360,
       maskMove1572)]⟩,
     ⟨(blockIndex 222), (blockIndex 299), mark222, mark299, template512, [
       (EN.Certificate.SharedKeys.v46266, maskMove771), (EN.Certificate.SharedKeys.v46340,
       maskMove1573)]⟩,
     ⟨(blockIndex 222), (blockIndex 300), mark222, mark300, template512, [
       (EN.Certificate.SharedKeys.v46293, maskMove770), (EN.Certificate.SharedKeys.v46347,
       maskMove1569)]⟩,
     ⟨(blockIndex 222), (blockIndex 301), mark222, mark301, template512, [
       (EN.Certificate.SharedKeys.v46285, maskMove770), (EN.Certificate.SharedKeys.v46347,
       maskMove1572)]⟩,
     ⟨(blockIndex 225), (blockIndex 225), mark225, mark225, template504, [
       (EN.Certificate.SharedKeys.v40624, maskMove676), (EN.Certificate.SharedKeys.v44597,
       maskMove1474)]⟩,
     ⟨(blockIndex 225), (blockIndex 226), mark225, mark226, template505, [
       (EN.Certificate.SharedKeys.v44301, maskMove714), (EN.Certificate.SharedKeys.v45656,
       maskMove1512)]⟩] (by checked_rfl)

end Representatives22272

namespace Representatives22304


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0011

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0012

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0015

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 225), (blockIndex 228), mark225, mark228, template505, [
      (EN.Certificate.SharedKeys.v44295, maskMove713), (EN.Certificate.SharedKeys.v45657,
      maskMove1512)]⟩,
     ⟨(blockIndex 225), (blockIndex 229), mark225, mark229, template505, [
       (EN.Certificate.SharedKeys.v44299, maskMove714), (EN.Certificate.SharedKeys.v45661,
       maskMove1512)]⟩,
     ⟨(blockIndex 225), (blockIndex 230), mark225, mark230, template505, [
       (EN.Certificate.SharedKeys.v44297, maskMove714), (EN.Certificate.SharedKeys.v45660,
       maskMove1512)]⟩,
     ⟨(blockIndex 225), (blockIndex 232), mark225, mark232, template505, [
       (EN.Certificate.SharedKeys.v44298, maskMove714), (EN.Certificate.SharedKeys.v45658,
       maskMove1512)]⟩,
     ⟨(blockIndex 225), (blockIndex 233), mark225, mark233, template505, [
       (EN.Certificate.SharedKeys.v44296, maskMove714), (EN.Certificate.SharedKeys.v45659,
       maskMove1512)]⟩,
     ⟨(blockIndex 225), (blockIndex 234), mark225, mark234, template506, [
       (EN.Certificate.SharedKeys.v45649, maskMove719), (EN.Certificate.SharedKeys.v45751,
       maskMove1517)]⟩,
     ⟨(blockIndex 225), (blockIndex 236), mark225, mark236, template506, [
       (EN.Certificate.SharedKeys.v45657, maskMove719), (EN.Certificate.SharedKeys.v45758,
       maskMove1517)]⟩,
     ⟨(blockIndex 225), (blockIndex 237), mark225, mark237, template506, [
       (EN.Certificate.SharedKeys.v45639, maskMove719), (EN.Certificate.SharedKeys.v45741,
       maskMove1517)]⟩,
     ⟨(blockIndex 225), (blockIndex 238), mark225, mark238, template506, [
       (EN.Certificate.SharedKeys.v45674, maskMove719), (EN.Certificate.SharedKeys.v45762,
       maskMove1519)]⟩,
     ⟨(blockIndex 225), (blockIndex 239), mark225, mark239, template506, [
       (EN.Certificate.SharedKeys.v45673, maskMove719), (EN.Certificate.SharedKeys.v45761,
       maskMove1519)]⟩,
     ⟨(blockIndex 225), (blockIndex 241), mark225, mark241, template506, [
       (EN.Certificate.SharedKeys.v45671, maskMove719), (EN.Certificate.SharedKeys.v45759,
       maskMove1519)]⟩,
     ⟨(blockIndex 225), (blockIndex 242), mark225, mark242, template506, [
       (EN.Certificate.SharedKeys.v45672, maskMove719), (EN.Certificate.SharedKeys.v45760,
       maskMove1519)]⟩,
     ⟨(blockIndex 225), (blockIndex 243), mark225, mark243, template507, [
       (EN.Certificate.SharedKeys.v45653, maskMove723), (EN.Certificate.SharedKeys.v46245,
       maskMove1522)]⟩,
     ⟨(blockIndex 225), (blockIndex 244), mark225, mark244, template507, [
       (EN.Certificate.SharedKeys.v45668, maskMove723), (EN.Certificate.SharedKeys.v46248,
       maskMove1521)]⟩,
     ⟨(blockIndex 225), (blockIndex 245), mark225, mark245, template507, [
       (EN.Certificate.SharedKeys.v45683, maskMove723), (EN.Certificate.SharedKeys.v46249,
       maskMove1521)]⟩,
     ⟨(blockIndex 225), (blockIndex 246), mark225, mark246, template507, [
       (EN.Certificate.SharedKeys.v45633, maskMove724), (EN.Certificate.SharedKeys.v46233,
       maskMove1522)]⟩,
     ⟨(blockIndex 225), (blockIndex 247), mark225, mark247, template507, [
       (EN.Certificate.SharedKeys.v45660, maskMove724), (EN.Certificate.SharedKeys.v46250,
       maskMove1522)]⟩,
     ⟨(blockIndex 225), (blockIndex 248), mark225, mark248, template507, [
       (EN.Certificate.SharedKeys.v45642, maskMove724), (EN.Certificate.SharedKeys.v46211,
       maskMove1522)]⟩,
     ⟨(blockIndex 225), (blockIndex 249), mark225, mark249, template507, [
       (EN.Certificate.SharedKeys.v45673, maskMove724), (EN.Certificate.SharedKeys.v46251,
       maskMove1521)]⟩,
     ⟨(blockIndex 225), (blockIndex 250), mark225, mark250, template507, [
       (EN.Certificate.SharedKeys.v45680, maskMove724), (EN.Certificate.SharedKeys.v46218,
       maskMove1521)]⟩,
     ⟨(blockIndex 225), (blockIndex 251), mark225, mark251, template507, [
       (EN.Certificate.SharedKeys.v45677, maskMove724), (EN.Certificate.SharedKeys.v46223,
       maskMove1522)]⟩,
     ⟨(blockIndex 225), (blockIndex 252), mark225, mark252, template508, [
       (EN.Certificate.SharedKeys.v46239, maskMove726), (EN.Certificate.SharedKeys.v46310,
       maskMove1525)]⟩,
     ⟨(blockIndex 225), (blockIndex 253), mark225, mark253, template508, [
       (EN.Certificate.SharedKeys.v46244, maskMove726), (EN.Certificate.SharedKeys.v46317,
       maskMove1525)]⟩,
     ⟨(blockIndex 225), (blockIndex 254), mark225, mark254, template508, [
       (EN.Certificate.SharedKeys.v46249, maskMove726), (EN.Certificate.SharedKeys.v46322,
       maskMove1525)]⟩,
     ⟨(blockIndex 225), (blockIndex 255), mark225, mark255, template508, [
       (EN.Certificate.SharedKeys.v46209, maskMove726), (EN.Certificate.SharedKeys.v46267,
       maskMove1525)]⟩,
     ⟨(blockIndex 225), (blockIndex 256), mark225, mark256, template508, [
       (EN.Certificate.SharedKeys.v46234, maskMove727), (EN.Certificate.SharedKeys.v46323,
       maskMove1526)]⟩,
     ⟨(blockIndex 225), (blockIndex 257), mark225, mark257, template508, [
       (EN.Certificate.SharedKeys.v46251, maskMove727), (EN.Certificate.SharedKeys.v46324,
       maskMove1526)]⟩,
     ⟨(blockIndex 225), (blockIndex 258), mark225, mark258, template508, [
       (EN.Certificate.SharedKeys.v46212, maskMove727), (EN.Certificate.SharedKeys.v46277,
       maskMove1526)]⟩,
     ⟨(blockIndex 225), (blockIndex 259), mark225, mark259, template508, [
       (EN.Certificate.SharedKeys.v46255, maskMove727), (EN.Certificate.SharedKeys.v46325,
       maskMove1526)]⟩,
     ⟨(blockIndex 225), (blockIndex 260), mark225, mark260, template508, [
       (EN.Certificate.SharedKeys.v46221, maskMove726), (EN.Certificate.SharedKeys.v46286,
       maskMove1526)]⟩,
     ⟨(blockIndex 225), (blockIndex 261), mark225, mark261, template508, [
       (EN.Certificate.SharedKeys.v46224, maskMove727), (EN.Certificate.SharedKeys.v46294,
       maskMove1526)]⟩,
     ⟨(blockIndex 225), (blockIndex 281), mark225, mark281, template511, [
       (EN.Certificate.SharedKeys.v45755, maskMove764), (EN.Certificate.SharedKeys.v46319,
       maskMove1562)]⟩] (by checked_rfl)

end Representatives22304

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives22336


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0012

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0015

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0016

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 225), (blockIndex 283), mark225, mark283, template511, [
      (EN.Certificate.SharedKeys.v45771, maskMove764), (EN.Certificate.SharedKeys.v46330,
      maskMove1562)]⟩,
     ⟨(blockIndex 225), (blockIndex 284), mark225, mark284, template511, [
       (EN.Certificate.SharedKeys.v45734, maskMove766), (EN.Certificate.SharedKeys.v46303,
       maskMove1562)]⟩,
     ⟨(blockIndex 225), (blockIndex 285), mark225, mark285, template511, [
       (EN.Certificate.SharedKeys.v45761, maskMove766), (EN.Certificate.SharedKeys.v46324,
       maskMove1562)]⟩,
     ⟨(blockIndex 225), (blockIndex 286), mark225, mark286, template511, [
       (EN.Certificate.SharedKeys.v45744, maskMove766), (EN.Certificate.SharedKeys.v46269,
       maskMove1562)]⟩,
     ⟨(blockIndex 225), (blockIndex 289), mark225, mark289, template511, [
       (EN.Certificate.SharedKeys.v45768, maskMove766), (EN.Certificate.SharedKeys.v46296,
       maskMove1562)]⟩,
     ⟨(blockIndex 225), (blockIndex 290), mark225, mark290, template511, [
       (EN.Certificate.SharedKeys.v45765, maskMove766), (EN.Certificate.SharedKeys.v46288,
       maskMove1562)]⟩,
     ⟨(blockIndex 225), (blockIndex 291), mark225, mark291, template512, [
       (EN.Certificate.SharedKeys.v46313, maskMove770), (EN.Certificate.SharedKeys.v46360,
       maskMove1568)]⟩,
     ⟨(blockIndex 225), (blockIndex 293), mark225, mark293, template512, [
       (EN.Certificate.SharedKeys.v46330, maskMove770), (EN.Certificate.SharedKeys.v46362,
       maskMove1568)]⟩,
     ⟨(blockIndex 225), (blockIndex 294), mark225, mark294, template512, [
       (EN.Certificate.SharedKeys.v46280, maskMove770), (EN.Certificate.SharedKeys.v46341,
       maskMove1568)]⟩,
     ⟨(blockIndex 225), (blockIndex 295), mark225, mark295, template512, [
       (EN.Certificate.SharedKeys.v46304, maskMove770), (EN.Certificate.SharedKeys.v46355,
       maskMove1572)]⟩,
     ⟨(blockIndex 225), (blockIndex 296), mark225, mark296, template512, [
       (EN.Certificate.SharedKeys.v46325, maskMove770), (EN.Certificate.SharedKeys.v46363,
       maskMove1572)]⟩,
     ⟨(blockIndex 225), (blockIndex 297), mark225, mark297, template512, [
       (EN.Certificate.SharedKeys.v46270, maskMove770), (EN.Certificate.SharedKeys.v46343,
       maskMove1572)]⟩,
     ⟨(blockIndex 225), (blockIndex 300), mark225, mark300, template512, [
       (EN.Certificate.SharedKeys.v46297, maskMove770), (EN.Certificate.SharedKeys.v46348,
       maskMove1569)]⟩,
     ⟨(blockIndex 225), (blockIndex 301), mark225, mark301, template512, [
       (EN.Certificate.SharedKeys.v46289, maskMove770), (EN.Certificate.SharedKeys.v46350,
       maskMove1572)]⟩,
     ⟨(blockIndex 226), (blockIndex 226), mark226, mark226, template513, [
       (EN.Certificate.SharedKeys.v23799, maskMove772), (EN.Certificate.SharedKeys.v44813,
       maskMove1574)]⟩,
     ⟨(blockIndex 226), (blockIndex 227), mark226, mark227, template513, [
       (EN.Certificate.SharedKeys.v23800, maskMove772), (EN.Certificate.SharedKeys.v44815,
       maskMove1574)]⟩,
     ⟨(blockIndex 226), (blockIndex 228), mark226, mark228, template513, [
       (EN.Certificate.SharedKeys.v23793, maskMove772), (EN.Certificate.SharedKeys.v44814,
       maskMove1574)]⟩,
     ⟨(blockIndex 226), (blockIndex 229), mark226, mark229, template513, [
       (EN.Certificate.SharedKeys.v23801, maskMove772), (EN.Certificate.SharedKeys.v44816,
       maskMove1574)]⟩,
     ⟨(blockIndex 226), (blockIndex 230), mark226, mark230, template513, [
       (EN.Certificate.SharedKeys.v23781, maskMove772), (EN.Certificate.SharedKeys.v44807,
       maskMove1574)]⟩,
     ⟨(blockIndex 226), (blockIndex 231), mark226, mark231, template513, [
       (EN.Certificate.SharedKeys.v23782, maskMove774), (EN.Certificate.SharedKeys.v44809,
       maskMove1576)]⟩,
     ⟨(blockIndex 226), (blockIndex 232), mark226, mark232, template513, [
       (EN.Certificate.SharedKeys.v23789, maskMove773), (EN.Certificate.SharedKeys.v44811,
       maskMove1578)]⟩,
     ⟨(blockIndex 226), (blockIndex 233), mark226, mark233, template513, [
       (EN.Certificate.SharedKeys.v23797, maskMove773), (EN.Certificate.SharedKeys.v44817,
       maskMove1578)]⟩,
     ⟨(blockIndex 226), (blockIndex 234), mark226, mark234, template514, [
       (EN.Certificate.SharedKeys.v32893, maskMove775), (EN.Certificate.SharedKeys.v44893,
       maskMove1579)]⟩,
     ⟨(blockIndex 226), (blockIndex 235), mark226, mark235, template514, [
       (EN.Certificate.SharedKeys.v32894, maskMove775), (EN.Certificate.SharedKeys.v44896,
       maskMove1579)]⟩,
     ⟨(blockIndex 226), (blockIndex 236), mark226, mark236, template514, [
       (EN.Certificate.SharedKeys.v32881, maskMove775), (EN.Certificate.SharedKeys.v44895,
       maskMove1579)]⟩,
     ⟨(blockIndex 226), (blockIndex 237), mark226, mark237, template514, [
       (EN.Certificate.SharedKeys.v32895, maskMove775), (EN.Certificate.SharedKeys.v44894,
       maskMove1579)]⟩,
     ⟨(blockIndex 226), (blockIndex 238), mark226, mark238, template514, [
       (EN.Certificate.SharedKeys.v32896, maskMove775), (EN.Certificate.SharedKeys.v44901,
       maskMove1579)]⟩,
     ⟨(blockIndex 226), (blockIndex 239), mark226, mark239, template514, [
       (EN.Certificate.SharedKeys.v32859, maskMove775), (EN.Certificate.SharedKeys.v44897,
       maskMove1580)]⟩,
     ⟨(blockIndex 226), (blockIndex 240), mark226, mark240, template514, [
       (EN.Certificate.SharedKeys.v32860, maskMove776), (EN.Certificate.SharedKeys.v44900,
       maskMove1581)]⟩,
     ⟨(blockIndex 226), (blockIndex 241), mark226, mark241, template514, [
       (EN.Certificate.SharedKeys.v32868, maskMove775), (EN.Certificate.SharedKeys.v44898,
       maskMove1579)]⟩,
     ⟨(blockIndex 226), (blockIndex 242), mark226, mark242, template514, [
       (EN.Certificate.SharedKeys.v32886, maskMove775), (EN.Certificate.SharedKeys.v44903,
       maskMove1579)]⟩,
     ⟨(blockIndex 226), (blockIndex 243), mark226, mark243, template515, [
       (EN.Certificate.SharedKeys.v33430, maskMove779), (EN.Certificate.SharedKeys.v45150,
       maskMove1584)]⟩] (by checked_rfl)

end Representatives22336

namespace Representatives22368


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0012

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0016

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 226), (blockIndex 244), mark226, mark244, template515, [
      (EN.Certificate.SharedKeys.v33433, maskMove779), (EN.Certificate.SharedKeys.v45152,
      maskMove1584)]⟩,
     ⟨(blockIndex 226), (blockIndex 245), mark226, mark245, template515, [
       (EN.Certificate.SharedKeys.v33415, maskMove779), (EN.Certificate.SharedKeys.v45151,
       maskMove1584)]⟩,
     ⟨(blockIndex 226), (blockIndex 246), mark226, mark246, template515, [
       (EN.Certificate.SharedKeys.v33431, maskMove779), (EN.Certificate.SharedKeys.v45154,
       maskMove1584)]⟩,
     ⟨(blockIndex 226), (blockIndex 247), mark226, mark247, template515, [
       (EN.Certificate.SharedKeys.v33381, maskMove779), (EN.Certificate.SharedKeys.v45132,
       maskMove1584)]⟩,
     ⟨(blockIndex 226), (blockIndex 248), mark226, mark248, template515, [
       (EN.Certificate.SharedKeys.v33432, maskMove779), (EN.Certificate.SharedKeys.v45153,
       maskMove1584)]⟩,
     ⟨(blockIndex 226), (blockIndex 249), mark226, mark249, template515, [
       (EN.Certificate.SharedKeys.v33391, maskMove779), (EN.Certificate.SharedKeys.v45147,
       maskMove1585)]⟩,
     ⟨(blockIndex 226), (blockIndex 250), mark226, mark250, template515, [
       (EN.Certificate.SharedKeys.v33400, maskMove779), (EN.Certificate.SharedKeys.v45137,
       maskMove1585)]⟩,
     ⟨(blockIndex 226), (blockIndex 251), mark226, mark251, template515, [
       (EN.Certificate.SharedKeys.v33421, maskMove779), (EN.Certificate.SharedKeys.v45155,
       maskMove1585)]⟩,
     ⟨(blockIndex 226), (blockIndex 252), mark226, mark252, template516, [
       (EN.Certificate.SharedKeys.v39499, maskMove781), (EN.Certificate.SharedKeys.v45296,
       maskMove1588)]⟩,
     ⟨(blockIndex 226), (blockIndex 253), mark226, mark253, template516, [
       (EN.Certificate.SharedKeys.v39501, maskMove781), (EN.Certificate.SharedKeys.v45299,
       maskMove1588)]⟩,
     ⟨(blockIndex 226), (blockIndex 254), mark226, mark254, template516, [
       (EN.Certificate.SharedKeys.v39481, maskMove781), (EN.Certificate.SharedKeys.v45298,
       maskMove1588)]⟩,
     ⟨(blockIndex 226), (blockIndex 255), mark226, mark255, template516, [
       (EN.Certificate.SharedKeys.v39500, maskMove781), (EN.Certificate.SharedKeys.v45297,
       maskMove1588)]⟩,
     ⟨(blockIndex 226), (blockIndex 256), mark226, mark256, template516, [
       (EN.Certificate.SharedKeys.v39503, maskMove781), (EN.Certificate.SharedKeys.v45305,
       maskMove1588)]⟩,
     ⟨(blockIndex 226), (blockIndex 257), mark226, mark257, template516, [
       (EN.Certificate.SharedKeys.v39443, maskMove781), (EN.Certificate.SharedKeys.v45300,
       maskMove1589)]⟩,
     ⟨(blockIndex 226), (blockIndex 258), mark226, mark258, template516, [
       (EN.Certificate.SharedKeys.v39502, maskMove781), (EN.Certificate.SharedKeys.v45304,
       maskMove1588)]⟩,
     ⟨(blockIndex 226), (blockIndex 259), mark226, mark259, template516, [
       (EN.Certificate.SharedKeys.v39464, maskMove781), (EN.Certificate.SharedKeys.v45303,
       maskMove1588)]⟩,
     ⟨(blockIndex 226), (blockIndex 260), mark226, mark260, template516, [
       (EN.Certificate.SharedKeys.v39454, maskMove781), (EN.Certificate.SharedKeys.v45301,
       maskMove1588)]⟩,
     ⟨(blockIndex 226), (blockIndex 261), mark226, mark261, template516, [
       (EN.Certificate.SharedKeys.v39488, maskMove781), (EN.Certificate.SharedKeys.v45307,
       maskMove1588)]⟩,
     ⟨(blockIndex 226), (blockIndex 262), mark226, mark262, template517, [
       (EN.Certificate.SharedKeys.v33439, maskMove788), (EN.Certificate.SharedKeys.v45162,
       maskMove1597)]⟩,
     ⟨(blockIndex 226), (blockIndex 263), mark226, mark263, template517, [
       (EN.Certificate.SharedKeys.v33433, maskMove788), (EN.Certificate.SharedKeys.v45152,
       maskMove1597)]⟩,
     ⟨(blockIndex 226), (blockIndex 264), mark226, mark264, template517, [
       (EN.Certificate.SharedKeys.v33418, maskMove788), (EN.Certificate.SharedKeys.v45159,
       maskMove1597)]⟩,
     ⟨(blockIndex 226), (blockIndex 265), mark226, mark265, template517, [
       (EN.Certificate.SharedKeys.v33436, maskMove788), (EN.Certificate.SharedKeys.v45164,
       maskMove1597)]⟩,
     ⟨(blockIndex 226), (blockIndex 266), mark226, mark266, template517, [
       (EN.Certificate.SharedKeys.v33394, maskMove788), (EN.Certificate.SharedKeys.v45149,
       maskMove1598)]⟩,
     ⟨(blockIndex 226), (blockIndex 267), mark226, mark267, template517, [
       (EN.Certificate.SharedKeys.v33384, maskMove788), (EN.Certificate.SharedKeys.v45134,
       maskMove1597)]⟩,
     ⟨(blockIndex 226), (blockIndex 268), mark226, mark268, template517, [
       (EN.Certificate.SharedKeys.v33438, maskMove788), (EN.Certificate.SharedKeys.v45163,
       maskMove1597)]⟩,
     ⟨(blockIndex 226), (blockIndex 269), mark226, mark269, template517, [
       (EN.Certificate.SharedKeys.v33403, maskMove788), (EN.Certificate.SharedKeys.v45139,
       maskMove1598)]⟩,
     ⟨(blockIndex 226), (blockIndex 270), mark226, mark270, template517, [
       (EN.Certificate.SharedKeys.v33424, maskMove788), (EN.Certificate.SharedKeys.v45157,
       maskMove1598)]⟩,
     ⟨(blockIndex 226), (blockIndex 271), mark226, mark271, template518, [
       (EN.Certificate.SharedKeys.v39508, maskMove790), (EN.Certificate.SharedKeys.v45329,
       maskMove1601)]⟩,
     ⟨(blockIndex 226), (blockIndex 272), mark226, mark272, template518, [
       (EN.Certificate.SharedKeys.v39501, maskMove790), (EN.Certificate.SharedKeys.v45299,
       maskMove1601)]⟩,
     ⟨(blockIndex 226), (blockIndex 273), mark226, mark273, template518, [
       (EN.Certificate.SharedKeys.v39483, maskMove790), (EN.Certificate.SharedKeys.v45321,
       maskMove1601)]⟩,
     ⟨(blockIndex 226), (blockIndex 274), mark226, mark274, template518, [
       (EN.Certificate.SharedKeys.v39505, maskMove790), (EN.Certificate.SharedKeys.v45311,
       maskMove1601)]⟩,
     ⟨(blockIndex 226), (blockIndex 275), mark226, mark275, template518, [
       (EN.Certificate.SharedKeys.v39510, maskMove790), (EN.Certificate.SharedKeys.v45332,
       maskMove1601)]⟩] (by checked_rfl)

end Representatives22368

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives2240


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0002

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 13), (blockIndex 290), mark13, mark290, template71, [
      (EN.Certificate.SharedKeys.v13956, maskMove76)]⟩,
     ⟨(blockIndex 13), (blockIndex 291), mark13, mark291, template72, [
       (EN.Certificate.SharedKeys.v14266, maskMove78)]⟩,
     ⟨(blockIndex 13), (blockIndex 293), mark13, mark293, template72, [
       (EN.Certificate.SharedKeys.v14292, maskMove78)]⟩,
     ⟨(blockIndex 13), (blockIndex 294), mark13, mark294, template72, [
       (EN.Certificate.SharedKeys.v14093, maskMove78)]⟩,
     ⟨(blockIndex 13), (blockIndex 295), mark13, mark295, template72, [
       (EN.Certificate.SharedKeys.v14305, maskMove78)]⟩,
     ⟨(blockIndex 13), (blockIndex 296), mark13, mark296, template72, [
       (EN.Certificate.SharedKeys.v14312, maskMove78)]⟩,
     ⟨(blockIndex 13), (blockIndex 297), mark13, mark297, template72, [
       (EN.Certificate.SharedKeys.v14155, maskMove78)]⟩,
     ⟨(blockIndex 13), (blockIndex 300), mark13, mark300, template72, [
       (EN.Certificate.SharedKeys.v14200, maskMove78)]⟩,
     ⟨(blockIndex 13), (blockIndex 301), mark13, mark301, template72, [
       (EN.Certificate.SharedKeys.v14232, maskMove78)]⟩,
     ⟨(blockIndex 14), (blockIndex 14), mark14, mark14, template73, [
       (EN.Certificate.SharedKeys.v16162, maskMove80), (EN.Certificate.SharedKeys.v21729,
       maskMove830)]⟩,
     ⟨(blockIndex 14), (blockIndex 15), mark14, mark15, template74, [
       (EN.Certificate.SharedKeys.v04630, maskMove2)]⟩,
     ⟨(blockIndex 14), (blockIndex 16), mark14, mark16, template73, [
       (EN.Certificate.SharedKeys.v16163, maskMove80), (EN.Certificate.SharedKeys.v21730,
       maskMove830)]⟩,
     ⟨(blockIndex 14), (blockIndex 19), mark14, mark19, template75, [
       (EN.Certificate.SharedKeys.v04582, maskMove2)]⟩,
     ⟨(blockIndex 14), (blockIndex 20), mark14, mark20, template76, [
       (EN.Certificate.SharedKeys.v16440, maskMove85), (EN.Certificate.SharedKeys.v22232,
       maskMove832)]⟩,
     ⟨(blockIndex 14), (blockIndex 21), mark14, mark21, template75, [
       (EN.Certificate.SharedKeys.v04581, maskMove4)]⟩,
     ⟨(blockIndex 14), (blockIndex 22), mark14, mark22, template76, [
       (EN.Certificate.SharedKeys.v16446, maskMove85), (EN.Certificate.SharedKeys.v22240,
       maskMove832)]⟩,
     ⟨(blockIndex 14), (blockIndex 23), mark14, mark23, template75, [
       (EN.Certificate.SharedKeys.v04611, maskMove4)]⟩,
     ⟨(blockIndex 14), (blockIndex 24), mark14, mark24, template76, [
       (EN.Certificate.SharedKeys.v16452, maskMove85), (EN.Certificate.SharedKeys.v22253,
       maskMove832)]⟩,
     ⟨(blockIndex 14), (blockIndex 25), mark14, mark25, template75, [
       (EN.Certificate.SharedKeys.v04623, maskMove4)]⟩,
     ⟨(blockIndex 14), (blockIndex 26), mark14, mark26, template76, [
       (EN.Certificate.SharedKeys.v16456, maskMove85), (EN.Certificate.SharedKeys.v22265,
       maskMove832)]⟩,
     ⟨(blockIndex 14), (blockIndex 27), mark14, mark27, template75, [
       (EN.Certificate.SharedKeys.v04629, maskMove2)]⟩,
     ⟨(blockIndex 14), (blockIndex 28), mark14, mark28, template76, [
       (EN.Certificate.SharedKeys.v16457, maskMove85), (EN.Certificate.SharedKeys.v22266,
       maskMove832)]⟩,
     ⟨(blockIndex 14), (blockIndex 29), mark14, mark29, template76, [
       (EN.Certificate.SharedKeys.v16458, maskMove85), (EN.Certificate.SharedKeys.v22258,
       maskMove832)]⟩,
     ⟨(blockIndex 14), (blockIndex 30), mark14, mark30, template75, [
       (EN.Certificate.SharedKeys.v04628, maskMove4)]⟩,
     ⟨(blockIndex 14), (blockIndex 31), mark14, mark31, template76, [
       (EN.Certificate.SharedKeys.v16459, maskMove85), (EN.Certificate.SharedKeys.v22267,
       maskMove832)]⟩,
     ⟨(blockIndex 14), (blockIndex 32), mark14, mark32, template77, [
       (EN.Certificate.SharedKeys.v16583, maskMove87), (EN.Certificate.SharedKeys.v22287,
       maskMove833)]⟩,
     ⟨(blockIndex 14), (blockIndex 33), mark14, mark33, template77, [
       (EN.Certificate.SharedKeys.v16590, maskMove87), (EN.Certificate.SharedKeys.v22295,
       maskMove833)]⟩,
     ⟨(blockIndex 14), (blockIndex 34), mark14, mark34, template77, [
       (EN.Certificate.SharedKeys.v16602, maskMove87), (EN.Certificate.SharedKeys.v22308,
       maskMove833)]⟩,
     ⟨(blockIndex 14), (blockIndex 35), mark14, mark35, template77, [
       (EN.Certificate.SharedKeys.v16596, maskMove87), (EN.Certificate.SharedKeys.v22278,
       maskMove833)]⟩,
     ⟨(blockIndex 14), (blockIndex 36), mark14, mark36, template77, [
       (EN.Certificate.SharedKeys.v16606, maskMove87), (EN.Certificate.SharedKeys.v22320,
       maskMove833)]⟩,
     ⟨(blockIndex 14), (blockIndex 37), mark14, mark37, template77, [
       (EN.Certificate.SharedKeys.v16607, maskMove87), (EN.Certificate.SharedKeys.v22321,
       maskMove833)]⟩,
     ⟨(blockIndex 14), (blockIndex 38), mark14, mark38, template77, [
       (EN.Certificate.SharedKeys.v16608, maskMove87), (EN.Certificate.SharedKeys.v22313,
       maskMove833)]⟩] (by checked_rfl)

end Representatives2240

namespace Representatives2272


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0002

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 14), (blockIndex 39), mark14, mark39, template77, [
      (EN.Certificate.SharedKeys.v16609, maskMove87), (EN.Certificate.SharedKeys.v22322,
      maskMove833)]⟩,
     ⟨(blockIndex 14), (blockIndex 61), mark14, mark61, template81, [
       (EN.Certificate.SharedKeys.v17754, maskMove102), (EN.Certificate.SharedKeys.v22816,
       maskMove847)]⟩,
     ⟨(blockIndex 14), (blockIndex 63), mark14, mark63, template81, [
       (EN.Certificate.SharedKeys.v17759, maskMove102), (EN.Certificate.SharedKeys.v22828,
       maskMove847)]⟩,
     ⟨(blockIndex 14), (blockIndex 64), mark14, mark64, template81, [
       (EN.Certificate.SharedKeys.v17761, maskMove102), (EN.Certificate.SharedKeys.v22839,
       maskMove847)]⟩,
     ⟨(blockIndex 14), (blockIndex 65), mark14, mark65, template81, [
       (EN.Certificate.SharedKeys.v17762, maskMove102), (EN.Certificate.SharedKeys.v22840,
       maskMove847)]⟩,
     ⟨(blockIndex 14), (blockIndex 66), mark14, mark66, template81, [
       (EN.Certificate.SharedKeys.v17762, maskMove104), (EN.Certificate.SharedKeys.v22833,
       maskMove847)]⟩,
     ⟨(blockIndex 14), (blockIndex 69), mark14, mark69, template82, [
       (EN.Certificate.SharedKeys.v17827, maskMove107), (EN.Certificate.SharedKeys.v22858,
       maskMove849)]⟩,
     ⟨(blockIndex 14), (blockIndex 71), mark14, mark71, template82, [
       (EN.Certificate.SharedKeys.v17839, maskMove107), (EN.Certificate.SharedKeys.v22870,
       maskMove849)]⟩,
     ⟨(blockIndex 14), (blockIndex 72), mark14, mark72, template82, [
       (EN.Certificate.SharedKeys.v17834, maskMove107), (EN.Certificate.SharedKeys.v22849,
       maskMove849)]⟩,
     ⟨(blockIndex 14), (blockIndex 73), mark14, mark73, template82, [
       (EN.Certificate.SharedKeys.v17842, maskMove107), (EN.Certificate.SharedKeys.v22881,
       maskMove849)]⟩,
     ⟨(blockIndex 14), (blockIndex 74), mark14, mark74, template82, [
       (EN.Certificate.SharedKeys.v17844, maskMove107), (EN.Certificate.SharedKeys.v22882,
       maskMove849)]⟩,
     ⟨(blockIndex 14), (blockIndex 75), mark14, mark75, template82, [
       (EN.Certificate.SharedKeys.v17843, maskMove107), (EN.Certificate.SharedKeys.v22875,
       maskMove849)]⟩,
     ⟨(blockIndex 14), (blockIndex 78), mark14, mark78, template83, [
       (EN.Certificate.SharedKeys.v04580, maskMove2)]⟩,
     ⟨(blockIndex 14), (blockIndex 79), mark14, mark79, template84, [
       (EN.Certificate.SharedKeys.v16472, maskMove128), (EN.Certificate.SharedKeys.v22334,
       maskMove864)]⟩,
     ⟨(blockIndex 14), (blockIndex 82), mark14, mark82, template83, [
       (EN.Certificate.SharedKeys.v04610, maskMove2)]⟩,
     ⟨(blockIndex 14), (blockIndex 83), mark14, mark83, template84, [
       (EN.Certificate.SharedKeys.v16477, maskMove128), (EN.Certificate.SharedKeys.v22345,
       maskMove864)]⟩,
     ⟨(blockIndex 14), (blockIndex 84), mark14, mark84, template83, [
       (EN.Certificate.SharedKeys.v04622, maskMove2)]⟩,
     ⟨(blockIndex 14), (blockIndex 85), mark14, mark85, template84, [
       (EN.Certificate.SharedKeys.v16484, maskMove128), (EN.Certificate.SharedKeys.v22356,
       maskMove864)]⟩,
     ⟨(blockIndex 14), (blockIndex 86), mark14, mark86, template83, [
       (EN.Certificate.SharedKeys.v04627, maskMove2)]⟩,
     ⟨(blockIndex 14), (blockIndex 87), mark14, mark87, template84, [
       (EN.Certificate.SharedKeys.v16481, maskMove128), (EN.Certificate.SharedKeys.v22355,
       maskMove864)]⟩,
     ⟨(blockIndex 14), (blockIndex 90), mark14, mark90, template84, [
       (EN.Certificate.SharedKeys.v16483, maskMove128), (EN.Certificate.SharedKeys.v22349,
       maskMove864)]⟩,
     ⟨(blockIndex 14), (blockIndex 91), mark14, mark91, template85, [
       (EN.Certificate.SharedKeys.v16623, maskMove131), (EN.Certificate.SharedKeys.v22373,
       maskMove866)]⟩,
     ⟨(blockIndex 14), (blockIndex 93), mark14, mark93, template85, [
       (EN.Certificate.SharedKeys.v16633, maskMove131), (EN.Certificate.SharedKeys.v22384,
       maskMove866)]⟩,
     ⟨(blockIndex 14), (blockIndex 94), mark14, mark94, template85, [
       (EN.Certificate.SharedKeys.v16628, maskMove131), (EN.Certificate.SharedKeys.v22364,
       maskMove866)]⟩,
     ⟨(blockIndex 14), (blockIndex 95), mark14, mark95, template85, [
       (EN.Certificate.SharedKeys.v16640, maskMove131), (EN.Certificate.SharedKeys.v22395,
       maskMove866)]⟩,
     ⟨(blockIndex 14), (blockIndex 96), mark14, mark96, template85, [
       (EN.Certificate.SharedKeys.v16637, maskMove131), (EN.Certificate.SharedKeys.v22394,
       maskMove866)]⟩,
     ⟨(blockIndex 14), (blockIndex 98), mark14, mark98, template85, [
       (EN.Certificate.SharedKeys.v16639, maskMove131), (EN.Certificate.SharedKeys.v22388,
       maskMove866)]⟩,
     ⟨(blockIndex 14), (blockIndex 99), mark14, mark99, template86, [
       (EN.Certificate.SharedKeys.v17790, maskMove139), (EN.Certificate.SharedKeys.v22963,
       maskMove872)]⟩,
     ⟨(blockIndex 14), (blockIndex 100), mark14, mark100, template86, [
       (EN.Certificate.SharedKeys.v17797, maskMove139), (EN.Certificate.SharedKeys.v22972,
       maskMove872)]⟩,
     ⟨(blockIndex 14), (blockIndex 101), mark14, mark101, template86, [
       (EN.Certificate.SharedKeys.v17804, maskMove139), (EN.Certificate.SharedKeys.v22987,
       maskMove872)]⟩,
     ⟨(blockIndex 14), (blockIndex 102), mark14, mark102, template86, [
       (EN.Certificate.SharedKeys.v17813, maskMove139), (EN.Certificate.SharedKeys.v23007,
       maskMove872)]⟩,
     ⟨(blockIndex 14), (blockIndex 103), mark14, mark103, template86, [
       (EN.Certificate.SharedKeys.v17809, maskMove139), (EN.Certificate.SharedKeys.v23005,
       maskMove872)]⟩] (by checked_rfl)

end Representatives2272

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives22400


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0012

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0016

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 226), (blockIndex 276), mark226, mark276, template518, [
      (EN.Certificate.SharedKeys.v39466, maskMove790), (EN.Certificate.SharedKeys.v45330,
      maskMove1602)]⟩,
     ⟨(blockIndex 226), (blockIndex 277), mark226, mark277, template518, [
       (EN.Certificate.SharedKeys.v39445, maskMove790), (EN.Certificate.SharedKeys.v45303,
       maskMove1602)]⟩,
     ⟨(blockIndex 226), (blockIndex 278), mark226, mark278, template518, [
       (EN.Certificate.SharedKeys.v39509, maskMove790), (EN.Certificate.SharedKeys.v45331,
       maskMove1601)]⟩,
     ⟨(blockIndex 226), (blockIndex 279), mark226, mark279, template518, [
       (EN.Certificate.SharedKeys.v39456, maskMove790), (EN.Certificate.SharedKeys.v45314,
       maskMove1602)]⟩,
     ⟨(blockIndex 226), (blockIndex 280), mark226, mark280, template518, [
       (EN.Certificate.SharedKeys.v39490, maskMove790), (EN.Certificate.SharedKeys.v45334,
       maskMove1601)]⟩,
     ⟨(blockIndex 226), (blockIndex 281), mark226, mark281, template519, [
       (EN.Certificate.SharedKeys.v39941, maskMove804), (EN.Certificate.SharedKeys.v45682,
       maskMove1616)]⟩,
     ⟨(blockIndex 226), (blockIndex 282), mark226, mark282, template519, [
       (EN.Certificate.SharedKeys.v39942, maskMove804), (EN.Certificate.SharedKeys.v45683,
       maskMove1616)]⟩,
     ⟨(blockIndex 226), (blockIndex 283), mark226, mark283, template519, [
       (EN.Certificate.SharedKeys.v39908, maskMove804), (EN.Certificate.SharedKeys.v45677,
       maskMove1616)]⟩,
     ⟨(blockIndex 226), (blockIndex 284), mark226, mark284, template519, [
       (EN.Certificate.SharedKeys.v39936, maskMove804), (EN.Certificate.SharedKeys.v45684,
       maskMove1616)]⟩,
     ⟨(blockIndex 226), (blockIndex 285), mark226, mark285, template519, [
       (EN.Certificate.SharedKeys.v39922, maskMove804), (EN.Certificate.SharedKeys.v45667,
       maskMove1616)]⟩,
     ⟨(blockIndex 226), (blockIndex 286), mark226, mark286, template519, [
       (EN.Certificate.SharedKeys.v39938, maskMove804), (EN.Certificate.SharedKeys.v45652,
       maskMove1616)]⟩,
     ⟨(blockIndex 226), (blockIndex 287), mark226, mark287, template519, [
       (EN.Certificate.SharedKeys.v39924, maskMove805), (EN.Certificate.SharedKeys.v45668,
       maskMove1617)]⟩,
     ⟨(blockIndex 226), (blockIndex 288), mark226, mark288, template519, [
       (EN.Certificate.SharedKeys.v39940, maskMove805), (EN.Certificate.SharedKeys.v45653,
       maskMove1617)]⟩,
     ⟨(blockIndex 226), (blockIndex 289), mark226, mark289, template519, [
       (EN.Certificate.SharedKeys.v39929, maskMove804), (EN.Certificate.SharedKeys.v45633,
       maskMove1616)]⟩,
     ⟨(blockIndex 226), (blockIndex 290), mark226, mark290, template519, [
       (EN.Certificate.SharedKeys.v39900, maskMove804), (EN.Certificate.SharedKeys.v45642,
       maskMove1616)]⟩,
     ⟨(blockIndex 226), (blockIndex 291), mark226, mark291, template520, [
       (EN.Certificate.SharedKeys.v44396, maskMove810), (EN.Certificate.SharedKeys.v45713,
       maskMove1620)]⟩,
     ⟨(blockIndex 226), (blockIndex 292), mark226, mark292, template520, [
       (EN.Certificate.SharedKeys.v44397, maskMove810), (EN.Certificate.SharedKeys.v45714,
       maskMove1620)]⟩,
     ⟨(blockIndex 226), (blockIndex 293), mark226, mark293, template520, [
       (EN.Certificate.SharedKeys.v44380, maskMove810), (EN.Certificate.SharedKeys.v45715,
       maskMove1620)]⟩,
     ⟨(blockIndex 226), (blockIndex 294), mark226, mark294, template520, [
       (EN.Certificate.SharedKeys.v44389, maskMove810), (EN.Certificate.SharedKeys.v45691,
       maskMove1620)]⟩,
     ⟨(blockIndex 226), (blockIndex 295), mark226, mark295, template520, [
       (EN.Certificate.SharedKeys.v44398, maskMove810), (EN.Certificate.SharedKeys.v45720,
       maskMove1620)]⟩,
     ⟨(blockIndex 226), (blockIndex 296), mark226, mark296, template520, [
       (EN.Certificate.SharedKeys.v44358, maskMove810), (EN.Certificate.SharedKeys.v45718,
       maskMove1622)]⟩,
     ⟨(blockIndex 226), (blockIndex 297), mark226, mark297, template520, [
       (EN.Certificate.SharedKeys.v44393, maskMove810), (EN.Certificate.SharedKeys.v45708,
       maskMove1620)]⟩,
     ⟨(blockIndex 226), (blockIndex 298), mark226, mark298, template520, [
       (EN.Certificate.SharedKeys.v44359, maskMove811), (EN.Certificate.SharedKeys.v45719,
       maskMove1623)]⟩,
     ⟨(blockIndex 226), (blockIndex 299), mark226, mark299, template520, [
       (EN.Certificate.SharedKeys.v44394, maskMove811), (EN.Certificate.SharedKeys.v45709,
       maskMove1621)]⟩,
     ⟨(blockIndex 226), (blockIndex 300), mark226, mark300, template520, [
       (EN.Certificate.SharedKeys.v44347, maskMove810), (EN.Certificate.SharedKeys.v45695,
       maskMove1622)]⟩,
     ⟨(blockIndex 226), (blockIndex 301), mark226, mark301, template520, [
       (EN.Certificate.SharedKeys.v44374, maskMove810), (EN.Certificate.SharedKeys.v45704,
       maskMove1622)]⟩,
     ⟨(blockIndex 228), (blockIndex 228), mark228, mark228, template513, [
       (EN.Certificate.SharedKeys.v23791, maskMove772), (EN.Certificate.SharedKeys.v44819,
       maskMove1577)]⟩,
     ⟨(blockIndex 228), (blockIndex 229), mark228, mark229, template513, [
       (EN.Certificate.SharedKeys.v23794, maskMove772), (EN.Certificate.SharedKeys.v44820,
       maskMove1574)]⟩,
     ⟨(blockIndex 228), (blockIndex 230), mark228, mark230, template513, [
       (EN.Certificate.SharedKeys.v23779, maskMove772), (EN.Certificate.SharedKeys.v44808,
       maskMove1574)]⟩,
     ⟨(blockIndex 228), (blockIndex 232), mark228, mark232, template513, [
       (EN.Certificate.SharedKeys.v23786, maskMove773), (EN.Certificate.SharedKeys.v44808,
       maskMove1578)]⟩,
     ⟨(blockIndex 228), (blockIndex 233), mark228, mark233, template513, [
       (EN.Certificate.SharedKeys.v23792, maskMove773), (EN.Certificate.SharedKeys.v44814,
       maskMove1578)]⟩,
     ⟨(blockIndex 228), (blockIndex 234), mark228, mark234, template514, [
       (EN.Certificate.SharedKeys.v32881, maskMove775), (EN.Certificate.SharedKeys.v44895,
       maskMove1579)]⟩] (by checked_rfl)

end Representatives22400

namespace Representatives22432


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0012

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0016

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 228), (blockIndex 236), mark228, mark236, template514, [
      (EN.Certificate.SharedKeys.v32878, maskMove775), (EN.Certificate.SharedKeys.v44913,
      maskMove1579)]⟩,
     ⟨(blockIndex 228), (blockIndex 237), mark228, mark237, template514, [
       (EN.Certificate.SharedKeys.v32882, maskMove775), (EN.Certificate.SharedKeys.v44906,
       maskMove1579)]⟩,
     ⟨(blockIndex 228), (blockIndex 238), mark228, mark238, template514, [
       (EN.Certificate.SharedKeys.v32883, maskMove775), (EN.Certificate.SharedKeys.v44915,
       maskMove1579)]⟩,
     ⟨(blockIndex 228), (blockIndex 239), mark228, mark239, template514, [
       (EN.Certificate.SharedKeys.v32856, maskMove775), (EN.Certificate.SharedKeys.v44899,
       maskMove1580)]⟩,
     ⟨(blockIndex 228), (blockIndex 241), mark228, mark241, template514, [
       (EN.Certificate.SharedKeys.v32865, maskMove775), (EN.Certificate.SharedKeys.v44908,
       maskMove1580)]⟩,
     ⟨(blockIndex 228), (blockIndex 242), mark228, mark242, template514, [
       (EN.Certificate.SharedKeys.v32879, maskMove775), (EN.Certificate.SharedKeys.v44917,
       maskMove1579)]⟩,
     ⟨(blockIndex 228), (blockIndex 243), mark228, mark243, template515, [
       (EN.Certificate.SharedKeys.v33415, maskMove779), (EN.Certificate.SharedKeys.v45151,
       maskMove1584)]⟩,
     ⟨(blockIndex 228), (blockIndex 244), mark228, mark244, template515, [
       (EN.Certificate.SharedKeys.v33418, maskMove779), (EN.Certificate.SharedKeys.v45159,
       maskMove1584)]⟩,
     ⟨(blockIndex 228), (blockIndex 245), mark228, mark245, template515, [
       (EN.Certificate.SharedKeys.v33412, maskMove779), (EN.Certificate.SharedKeys.v45158,
       maskMove1585)]⟩,
     ⟨(blockIndex 228), (blockIndex 246), mark228, mark246, template515, [
       (EN.Certificate.SharedKeys.v33416, maskMove779), (EN.Certificate.SharedKeys.v45161,
       maskMove1584)]⟩,
     ⟨(blockIndex 228), (blockIndex 247), mark228, mark247, template515, [
       (EN.Certificate.SharedKeys.v33378, maskMove779), (EN.Certificate.SharedKeys.v45133,
       maskMove1584)]⟩,
     ⟨(blockIndex 228), (blockIndex 248), mark228, mark248, template515, [
       (EN.Certificate.SharedKeys.v33417, maskMove779), (EN.Certificate.SharedKeys.v45160,
       maskMove1585)]⟩,
     ⟨(blockIndex 228), (blockIndex 249), mark228, mark249, template515, [
       (EN.Certificate.SharedKeys.v33388, maskMove779), (EN.Certificate.SharedKeys.v45143,
       maskMove1585)]⟩,
     ⟨(blockIndex 228), (blockIndex 250), mark228, mark250, template515, [
       (EN.Certificate.SharedKeys.v33397, maskMove779), (EN.Certificate.SharedKeys.v45133,
       maskMove1585)]⟩,
     ⟨(blockIndex 228), (blockIndex 251), mark228, mark251, template515, [
       (EN.Certificate.SharedKeys.v33413, maskMove779), (EN.Certificate.SharedKeys.v45151,
       maskMove1585)]⟩,
     ⟨(blockIndex 228), (blockIndex 252), mark228, mark252, template516, [
       (EN.Certificate.SharedKeys.v39481, maskMove781), (EN.Certificate.SharedKeys.v45298,
       maskMove1588)]⟩,
     ⟨(blockIndex 228), (blockIndex 253), mark228, mark253, template516, [
       (EN.Certificate.SharedKeys.v39483, maskMove781), (EN.Certificate.SharedKeys.v45321,
       maskMove1588)]⟩,
     ⟨(blockIndex 228), (blockIndex 254), mark228, mark254, template516, [
       (EN.Certificate.SharedKeys.v39478, maskMove781), (EN.Certificate.SharedKeys.v45320,
       maskMove1588)]⟩,
     ⟨(blockIndex 228), (blockIndex 255), mark228, mark255, template516, [
       (EN.Certificate.SharedKeys.v39482, maskMove781), (EN.Certificate.SharedKeys.v45310,
       maskMove1588)]⟩,
     ⟨(blockIndex 228), (blockIndex 256), mark228, mark256, template516, [
       (EN.Certificate.SharedKeys.v39485, maskMove781), (EN.Certificate.SharedKeys.v45325,
       maskMove1588)]⟩,
     ⟨(blockIndex 228), (blockIndex 257), mark228, mark257, template516, [
       (EN.Certificate.SharedKeys.v39440, maskMove781), (EN.Certificate.SharedKeys.v45302,
       maskMove1589)]⟩,
     ⟨(blockIndex 228), (blockIndex 258), mark228, mark258, template516, [
       (EN.Certificate.SharedKeys.v39484, maskMove781), (EN.Certificate.SharedKeys.v45324,
       maskMove1588)]⟩,
     ⟨(blockIndex 228), (blockIndex 259), mark228, mark259, template516, [
       (EN.Certificate.SharedKeys.v39461, maskMove781), (EN.Certificate.SharedKeys.v45323,
       maskMove1588)]⟩,
     ⟨(blockIndex 228), (blockIndex 260), mark228, mark260, template516, [
       (EN.Certificate.SharedKeys.v39451, maskMove781), (EN.Certificate.SharedKeys.v45313,
       maskMove1589)]⟩,
     ⟨(blockIndex 228), (blockIndex 261), mark228, mark261, template516, [
       (EN.Certificate.SharedKeys.v39479, maskMove781), (EN.Certificate.SharedKeys.v45327,
       maskMove1588)]⟩,
     ⟨(blockIndex 228), (blockIndex 281), mark228, mark281, template519, [
       (EN.Certificate.SharedKeys.v39908, maskMove804), (EN.Certificate.SharedKeys.v45677,
       maskMove1616)]⟩,
     ⟨(blockIndex 228), (blockIndex 283), mark228, mark283, template519, [
       (EN.Certificate.SharedKeys.v39901, maskMove804), (EN.Certificate.SharedKeys.v45675,
       maskMove1616)]⟩,
     ⟨(blockIndex 228), (blockIndex 284), mark228, mark284, template519, [
       (EN.Certificate.SharedKeys.v39906, maskMove804), (EN.Certificate.SharedKeys.v45678,
       maskMove1616)]⟩,
     ⟨(blockIndex 228), (blockIndex 285), mark228, mark285, template519, [
       (EN.Certificate.SharedKeys.v39903, maskMove804), (EN.Certificate.SharedKeys.v45665,
       maskMove1616)]⟩,
     ⟨(blockIndex 228), (blockIndex 286), mark228, mark286, template519, [
       (EN.Certificate.SharedKeys.v39907, maskMove804), (EN.Certificate.SharedKeys.v45650,
       maskMove1616)]⟩,
     ⟨(blockIndex 228), (blockIndex 289), mark228, mark289, template519, [
       (EN.Certificate.SharedKeys.v39904, maskMove804), (EN.Certificate.SharedKeys.v45631,
       maskMove1616)]⟩,
     ⟨(blockIndex 228), (blockIndex 290), mark228, mark290, template519, [
       (EN.Certificate.SharedKeys.v39893, maskMove804), (EN.Certificate.SharedKeys.v45640,
       maskMove1616)]⟩] (by checked_rfl)

end Representatives22432

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives22464


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0012

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0016

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 228), (blockIndex 291), mark228, mark291, template520, [
      (EN.Certificate.SharedKeys.v44380, maskMove810), (EN.Certificate.SharedKeys.v45715,
      maskMove1620)]⟩,
     ⟨(blockIndex 228), (blockIndex 293), mark228, mark293, template520, [
       (EN.Certificate.SharedKeys.v44376, maskMove810), (EN.Certificate.SharedKeys.v45721,
       maskMove1620)]⟩,
     ⟨(blockIndex 228), (blockIndex 294), mark228, mark294, template520, [
       (EN.Certificate.SharedKeys.v44378, maskMove810), (EN.Certificate.SharedKeys.v45692,
       maskMove1620)]⟩,
     ⟨(blockIndex 228), (blockIndex 295), mark228, mark295, template520, [
       (EN.Certificate.SharedKeys.v44381, maskMove810), (EN.Certificate.SharedKeys.v45724,
       maskMove1620)]⟩,
     ⟨(blockIndex 228), (blockIndex 296), mark228, mark296, template520, [
       (EN.Certificate.SharedKeys.v44353, maskMove810), (EN.Certificate.SharedKeys.v45716,
       maskMove1622)]⟩,
     ⟨(blockIndex 228), (blockIndex 297), mark228, mark297, template520, [
       (EN.Certificate.SharedKeys.v44379, maskMove810), (EN.Certificate.SharedKeys.v45710,
       maskMove1620)]⟩,
     ⟨(blockIndex 228), (blockIndex 300), mark228, mark300, template520, [
       (EN.Certificate.SharedKeys.v44343, maskMove810), (EN.Certificate.SharedKeys.v45693,
       maskMove1622)]⟩,
     ⟨(blockIndex 228), (blockIndex 301), mark228, mark301, template520, [
       (EN.Certificate.SharedKeys.v44370, maskMove810), (EN.Certificate.SharedKeys.v45702,
       maskMove1622)]⟩,
     ⟨(blockIndex 229), (blockIndex 229), mark229, mark229, template513, [
       (EN.Certificate.SharedKeys.v23802, maskMove772), (EN.Certificate.SharedKeys.v44821,
       maskMove1574)]⟩,
     ⟨(blockIndex 229), (blockIndex 230), mark229, mark230, template513, [
       (EN.Certificate.SharedKeys.v23783, maskMove772), (EN.Certificate.SharedKeys.v44810,
       maskMove1574)]⟩,
     ⟨(blockIndex 229), (blockIndex 232), mark229, mark232, template513, [
       (EN.Certificate.SharedKeys.v23790, maskMove773), (EN.Certificate.SharedKeys.v44812,
       maskMove1578)]⟩,
     ⟨(blockIndex 229), (blockIndex 233), mark229, mark233, template513, [
       (EN.Certificate.SharedKeys.v23798, maskMove773), (EN.Certificate.SharedKeys.v44818,
       maskMove1578)]⟩,
     ⟨(blockIndex 229), (blockIndex 234), mark229, mark234, template514, [
       (EN.Certificate.SharedKeys.v32896, maskMove775), (EN.Certificate.SharedKeys.v44901,
       maskMove1579)]⟩,
     ⟨(blockIndex 229), (blockIndex 236), mark229, mark236, template514, [
       (EN.Certificate.SharedKeys.v32883, maskMove775), (EN.Certificate.SharedKeys.v44915,
       maskMove1579)]⟩,
     ⟨(blockIndex 229), (blockIndex 237), mark229, mark237, template514, [
       (EN.Certificate.SharedKeys.v32898, maskMove775), (EN.Certificate.SharedKeys.v44909,
       maskMove1579)]⟩,
     ⟨(blockIndex 229), (blockIndex 238), mark229, mark238, template514, [
       (EN.Certificate.SharedKeys.v32899, maskMove775), (EN.Certificate.SharedKeys.v44919,
       maskMove1580)]⟩,
     ⟨(blockIndex 229), (blockIndex 239), mark229, mark239, template514, [
       (EN.Certificate.SharedKeys.v32862, maskMove775), (EN.Certificate.SharedKeys.v44901,
       maskMove1580)]⟩,
     ⟨(blockIndex 229), (blockIndex 241), mark229, mark241, template514, [
       (EN.Certificate.SharedKeys.v32870, maskMove775), (EN.Certificate.SharedKeys.v44909,
       maskMove1580)]⟩,
     ⟨(blockIndex 229), (blockIndex 242), mark229, mark242, template514, [
       (EN.Certificate.SharedKeys.v32888, maskMove775), (EN.Certificate.SharedKeys.v44920,
       maskMove1580)]⟩,
     ⟨(blockIndex 229), (blockIndex 243), mark229, mark243, template515, [
       (EN.Certificate.SharedKeys.v33431, maskMove779), (EN.Certificate.SharedKeys.v45154,
       maskMove1584)]⟩,
     ⟨(blockIndex 229), (blockIndex 244), mark229, mark244, template515, [
       (EN.Certificate.SharedKeys.v33436, maskMove779), (EN.Certificate.SharedKeys.v45164,
       maskMove1584)]⟩,
     ⟨(blockIndex 229), (blockIndex 245), mark229, mark245, template515, [
       (EN.Certificate.SharedKeys.v33416, maskMove779), (EN.Certificate.SharedKeys.v45161,
       maskMove1584)]⟩,
     ⟨(blockIndex 229), (blockIndex 246), mark229, mark246, template515, [
       (EN.Certificate.SharedKeys.v33434, maskMove779), (EN.Certificate.SharedKeys.v45169,
       maskMove1584)]⟩,
     ⟨(blockIndex 229), (blockIndex 247), mark229, mark247, template515, [
       (EN.Certificate.SharedKeys.v33382, maskMove779), (EN.Certificate.SharedKeys.v45136,
       maskMove1584)]⟩,
     ⟨(blockIndex 229), (blockIndex 248), mark229, mark248, template515, [
       (EN.Certificate.SharedKeys.v33435, maskMove779), (EN.Certificate.SharedKeys.v45168,
       maskMove1584)]⟩,
     ⟨(blockIndex 229), (blockIndex 249), mark229, mark249, template515, [
       (EN.Certificate.SharedKeys.v33392, maskMove779), (EN.Certificate.SharedKeys.v45148,
       maskMove1585)]⟩,
     ⟨(blockIndex 229), (blockIndex 250), mark229, mark250, template515, [
       (EN.Certificate.SharedKeys.v33401, maskMove779), (EN.Certificate.SharedKeys.v45138,
       maskMove1585)]⟩,
     ⟨(blockIndex 229), (blockIndex 251), mark229, mark251, template515, [
       (EN.Certificate.SharedKeys.v33422, maskMove779), (EN.Certificate.SharedKeys.v45156,
       maskMove1585)]⟩,
     ⟨(blockIndex 229), (blockIndex 252), mark229, mark252, template516, [
       (EN.Certificate.SharedKeys.v39503, maskMove781), (EN.Certificate.SharedKeys.v45305,
       maskMove1588)]⟩,
     ⟨(blockIndex 229), (blockIndex 253), mark229, mark253, template516, [
       (EN.Certificate.SharedKeys.v39510, maskMove781), (EN.Certificate.SharedKeys.v45332,
       maskMove1588)]⟩,
     ⟨(blockIndex 229), (blockIndex 254), mark229, mark254, template516, [
       (EN.Certificate.SharedKeys.v39485, maskMove781), (EN.Certificate.SharedKeys.v45325,
       maskMove1588)]⟩,
     ⟨(blockIndex 229), (blockIndex 255), mark229, mark255, template516, [
       (EN.Certificate.SharedKeys.v39507, maskMove781), (EN.Certificate.SharedKeys.v45316,
       maskMove1588)]⟩] (by checked_rfl)

end Representatives22464

namespace Representatives22496


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0012

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0016

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 229), (blockIndex 256), mark229, mark256, template516, [
      (EN.Certificate.SharedKeys.v39513, maskMove781), (EN.Certificate.SharedKeys.v45340,
      maskMove1589)]⟩,
     ⟨(blockIndex 229), (blockIndex 257), mark229, mark257, template516, [
       (EN.Certificate.SharedKeys.v39447, maskMove781), (EN.Certificate.SharedKeys.v45305,
       maskMove1589)]⟩,
     ⟨(blockIndex 229), (blockIndex 258), mark229, mark258, template516, [
       (EN.Certificate.SharedKeys.v39512, maskMove781), (EN.Certificate.SharedKeys.v45337,
       maskMove1589)]⟩,
     ⟨(blockIndex 229), (blockIndex 259), mark229, mark259, template516, [
       (EN.Certificate.SharedKeys.v39468, maskMove781), (EN.Certificate.SharedKeys.v45332,
       maskMove1589)]⟩,
     ⟨(blockIndex 229), (blockIndex 260), mark229, mark260, template516, [
       (EN.Certificate.SharedKeys.v39458, maskMove781), (EN.Certificate.SharedKeys.v45316,
       maskMove1589)]⟩,
     ⟨(blockIndex 229), (blockIndex 261), mark229, mark261, template516, [
       (EN.Certificate.SharedKeys.v39492, maskMove781), (EN.Certificate.SharedKeys.v45341,
       maskMove1589)]⟩,
     ⟨(blockIndex 229), (blockIndex 281), mark229, mark281, template519, [
       (EN.Certificate.SharedKeys.v39936, maskMove804), (EN.Certificate.SharedKeys.v45684,
       maskMove1616)]⟩,
     ⟨(blockIndex 229), (blockIndex 283), mark229, mark283, template519, [
       (EN.Certificate.SharedKeys.v39906, maskMove804), (EN.Certificate.SharedKeys.v45678,
       maskMove1616)]⟩,
     ⟨(blockIndex 229), (blockIndex 284), mark229, mark284, template519, [
       (EN.Certificate.SharedKeys.v39934, maskMove804), (EN.Certificate.SharedKeys.v45685,
       maskMove1616)]⟩,
     ⟨(blockIndex 229), (blockIndex 285), mark229, mark285, template519, [
       (EN.Certificate.SharedKeys.v39920, maskMove804), (EN.Certificate.SharedKeys.v45669,
       maskMove1616)]⟩,
     ⟨(blockIndex 229), (blockIndex 286), mark229, mark286, template519, [
       (EN.Certificate.SharedKeys.v39935, maskMove804), (EN.Certificate.SharedKeys.v45654,
       maskMove1616)]⟩,
     ⟨(blockIndex 229), (blockIndex 289), mark229, mark289, template519, [
       (EN.Certificate.SharedKeys.v39927, maskMove804), (EN.Certificate.SharedKeys.v45634,
       maskMove1616)]⟩,
     ⟨(blockIndex 229), (blockIndex 290), mark229, mark290, template519, [
       (EN.Certificate.SharedKeys.v39898, maskMove804), (EN.Certificate.SharedKeys.v45643,
       maskMove1616)]⟩,
     ⟨(blockIndex 229), (blockIndex 291), mark229, mark291, template520, [
       (EN.Certificate.SharedKeys.v44398, maskMove810), (EN.Certificate.SharedKeys.v45720,
       maskMove1620)]⟩,
     ⟨(blockIndex 229), (blockIndex 293), mark229, mark293, template520, [
       (EN.Certificate.SharedKeys.v44381, maskMove810), (EN.Certificate.SharedKeys.v45724,
       maskMove1620)]⟩,
     ⟨(blockIndex 229), (blockIndex 294), mark229, mark294, template520, [
       (EN.Certificate.SharedKeys.v44390, maskMove810), (EN.Certificate.SharedKeys.v45696,
       maskMove1620)]⟩,
     ⟨(blockIndex 229), (blockIndex 295), mark229, mark295, template520, [
       (EN.Certificate.SharedKeys.v44399, maskMove810), (EN.Certificate.SharedKeys.v45727,
       maskMove1622)]⟩,
     ⟨(blockIndex 229), (blockIndex 296), mark229, mark296, template520, [
       (EN.Certificate.SharedKeys.v44360, maskMove810), (EN.Certificate.SharedKeys.v45720,
       maskMove1622)]⟩,
     ⟨(blockIndex 229), (blockIndex 297), mark229, mark297, template520, [
       (EN.Certificate.SharedKeys.v44395, maskMove810), (EN.Certificate.SharedKeys.v45712,
       maskMove1622)]⟩,
     ⟨(blockIndex 229), (blockIndex 300), mark229, mark300, template520, [
       (EN.Certificate.SharedKeys.v44348, maskMove810), (EN.Certificate.SharedKeys.v45696,
       maskMove1622)]⟩,
     ⟨(blockIndex 229), (blockIndex 301), mark229, mark301, template520, [
       (EN.Certificate.SharedKeys.v44375, maskMove810), (EN.Certificate.SharedKeys.v45705,
       maskMove1622)]⟩,
     ⟨(blockIndex 230), (blockIndex 230), mark230, mark230, template513, [
       (EN.Certificate.SharedKeys.v23776, maskMove772), (EN.Certificate.SharedKeys.v44804,
       maskMove1574)]⟩,
     ⟨(blockIndex 230), (blockIndex 231), mark230, mark231, template513, [
       (EN.Certificate.SharedKeys.v23777, maskMove772), (EN.Certificate.SharedKeys.v44806,
       maskMove1574)]⟩,
     ⟨(blockIndex 230), (blockIndex 232), mark230, mark232, template513, [
       (EN.Certificate.SharedKeys.v23778, maskMove773), (EN.Certificate.SharedKeys.v44805,
       maskMove1578)]⟩,
     ⟨(blockIndex 230), (blockIndex 233), mark230, mark233, template513, [
       (EN.Certificate.SharedKeys.v23780, maskMove773), (EN.Certificate.SharedKeys.v44811,
       maskMove1575)]⟩,
     ⟨(blockIndex 230), (blockIndex 234), mark230, mark234, template514, [
       (EN.Certificate.SharedKeys.v32859, maskMove775), (EN.Certificate.SharedKeys.v44897,
       maskMove1580)]⟩,
     ⟨(blockIndex 230), (blockIndex 235), mark230, mark235, template514, [
       (EN.Certificate.SharedKeys.v32860, maskMove775), (EN.Certificate.SharedKeys.v44900,
       maskMove1580)]⟩,
     ⟨(blockIndex 230), (blockIndex 236), mark230, mark236, template514, [
       (EN.Certificate.SharedKeys.v32856, maskMove775), (EN.Certificate.SharedKeys.v44899,
       maskMove1580)]⟩,
     ⟨(blockIndex 230), (blockIndex 237), mark230, mark237, template514, [
       (EN.Certificate.SharedKeys.v32861, maskMove775), (EN.Certificate.SharedKeys.v44898,
       maskMove1580)]⟩,
     ⟨(blockIndex 230), (blockIndex 238), mark230, mark238, template514, [
       (EN.Certificate.SharedKeys.v32862, maskMove775), (EN.Certificate.SharedKeys.v44901,
       maskMove1580)]⟩,
     ⟨(blockIndex 230), (blockIndex 239), mark230, mark239, template514, [
       (EN.Certificate.SharedKeys.v32852, maskMove775), (EN.Certificate.SharedKeys.v44893,
       maskMove1580)]⟩,
     ⟨(blockIndex 230), (blockIndex 240), mark230, mark240, template514, [
       (EN.Certificate.SharedKeys.v32853, maskMove775), (EN.Certificate.SharedKeys.v44896,
       maskMove1580)]⟩] (by checked_rfl)

end Representatives22496

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives22528


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0012

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0016

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 230), (blockIndex 241), mark230, mark241, template514, [
      (EN.Certificate.SharedKeys.v32854, maskMove775), (EN.Certificate.SharedKeys.v44894,
      maskMove1580)]⟩,
     ⟨(blockIndex 230), (blockIndex 242), mark230, mark242, template514, [
       (EN.Certificate.SharedKeys.v32857, maskMove775), (EN.Certificate.SharedKeys.v44902,
       maskMove1580)]⟩,
     ⟨(blockIndex 230), (blockIndex 243), mark230, mark243, template515, [
       (EN.Certificate.SharedKeys.v33381, maskMove779), (EN.Certificate.SharedKeys.v45132,
       maskMove1584)]⟩,
     ⟨(blockIndex 230), (blockIndex 244), mark230, mark244, template515, [
       (EN.Certificate.SharedKeys.v33384, maskMove779), (EN.Certificate.SharedKeys.v45134,
       maskMove1584)]⟩,
     ⟨(blockIndex 230), (blockIndex 245), mark230, mark245, template515, [
       (EN.Certificate.SharedKeys.v33378, maskMove779), (EN.Certificate.SharedKeys.v45133,
       maskMove1584)]⟩,
     ⟨(blockIndex 230), (blockIndex 246), mark230, mark246, template515, [
       (EN.Certificate.SharedKeys.v33382, maskMove779), (EN.Certificate.SharedKeys.v45136,
       maskMove1584)]⟩,
     ⟨(blockIndex 230), (blockIndex 247), mark230, mark247, template515, [
       (EN.Certificate.SharedKeys.v33374, maskMove779), (EN.Certificate.SharedKeys.v45128,
       maskMove1584)]⟩,
     ⟨(blockIndex 230), (blockIndex 248), mark230, mark248, template515, [
       (EN.Certificate.SharedKeys.v33383, maskMove779), (EN.Certificate.SharedKeys.v45135,
       maskMove1584)]⟩,
     ⟨(blockIndex 230), (blockIndex 249), mark230, mark249, template515, [
       (EN.Certificate.SharedKeys.v33375, maskMove779), (EN.Certificate.SharedKeys.v45131,
       maskMove1584)]⟩,
     ⟨(blockIndex 230), (blockIndex 250), mark230, mark250, template515, [
       (EN.Certificate.SharedKeys.v33376, maskMove779), (EN.Certificate.SharedKeys.v45129,
       maskMove1585)]⟩,
     ⟨(blockIndex 230), (blockIndex 251), mark230, mark251, template515, [
       (EN.Certificate.SharedKeys.v33379, maskMove779), (EN.Certificate.SharedKeys.v45137,
       maskMove1584)]⟩,
     ⟨(blockIndex 230), (blockIndex 252), mark230, mark252, template516, [
       (EN.Certificate.SharedKeys.v39443, maskMove781), (EN.Certificate.SharedKeys.v45300,
       maskMove1589)]⟩,
     ⟨(blockIndex 230), (blockIndex 253), mark230, mark253, template516, [
       (EN.Certificate.SharedKeys.v39445, maskMove781), (EN.Certificate.SharedKeys.v45303,
       maskMove1589)]⟩,
     ⟨(blockIndex 230), (blockIndex 254), mark230, mark254, template516, [
       (EN.Certificate.SharedKeys.v39440, maskMove781), (EN.Certificate.SharedKeys.v45302,
       maskMove1589)]⟩,
     ⟨(blockIndex 230), (blockIndex 255), mark230, mark255, template516, [
       (EN.Certificate.SharedKeys.v39444, maskMove781), (EN.Certificate.SharedKeys.v45301,
       maskMove1589)]⟩,
     ⟨(blockIndex 230), (blockIndex 256), mark230, mark256, template516, [
       (EN.Certificate.SharedKeys.v39447, maskMove781), (EN.Certificate.SharedKeys.v45305,
       maskMove1589)]⟩,
     ⟨(blockIndex 230), (blockIndex 257), mark230, mark257, template516, [
       (EN.Certificate.SharedKeys.v39436, maskMove781), (EN.Certificate.SharedKeys.v45296,
       maskMove1589)]⟩,
     ⟨(blockIndex 230), (blockIndex 258), mark230, mark258, template516, [
       (EN.Certificate.SharedKeys.v39446, maskMove781), (EN.Certificate.SharedKeys.v45304,
       maskMove1589)]⟩,
     ⟨(blockIndex 230), (blockIndex 259), mark230, mark259, template516, [
       (EN.Certificate.SharedKeys.v39438, maskMove781), (EN.Certificate.SharedKeys.v45299,
       maskMove1589)]⟩,
     ⟨(blockIndex 230), (blockIndex 260), mark230, mark260, template516, [
       (EN.Certificate.SharedKeys.v39437, maskMove781), (EN.Certificate.SharedKeys.v45297,
       maskMove1589)]⟩,
     ⟨(blockIndex 230), (blockIndex 261), mark230, mark261, template516, [
       (EN.Certificate.SharedKeys.v39441, maskMove781), (EN.Certificate.SharedKeys.v45306,
       maskMove1589)]⟩,
     ⟨(blockIndex 230), (blockIndex 262), mark230, mark262, template517, [
       (EN.Certificate.SharedKeys.v33394, maskMove788), (EN.Certificate.SharedKeys.v45149,
       maskMove1598)]⟩,
     ⟨(blockIndex 230), (blockIndex 263), mark230, mark263, template517, [
       (EN.Certificate.SharedKeys.v33391, maskMove788), (EN.Certificate.SharedKeys.v45147,
       maskMove1598)]⟩,
     ⟨(blockIndex 230), (blockIndex 264), mark230, mark264, template517, [
       (EN.Certificate.SharedKeys.v33388, maskMove788), (EN.Certificate.SharedKeys.v45143,
       maskMove1598)]⟩,
     ⟨(blockIndex 230), (blockIndex 265), mark230, mark265, template517, [
       (EN.Certificate.SharedKeys.v33392, maskMove788), (EN.Certificate.SharedKeys.v45148,
       maskMove1598)]⟩,
     ⟨(blockIndex 230), (blockIndex 266), mark230, mark266, template517, [
       (EN.Certificate.SharedKeys.v33385, maskMove788), (EN.Certificate.SharedKeys.v45140,
       maskMove1598)]⟩,
     ⟨(blockIndex 230), (blockIndex 267), mark230, mark267, template517, [
       (EN.Certificate.SharedKeys.v33375, maskMove788), (EN.Certificate.SharedKeys.v45131,
       maskMove1597)]⟩,
     ⟨(blockIndex 230), (blockIndex 268), mark230, mark268, template517, [
       (EN.Certificate.SharedKeys.v33393, maskMove788), (EN.Certificate.SharedKeys.v45145,
       maskMove1598)]⟩,
     ⟨(blockIndex 230), (blockIndex 269), mark230, mark269, template517, [
       (EN.Certificate.SharedKeys.v33386, maskMove788), (EN.Certificate.SharedKeys.v45130,
       maskMove1598)]⟩,
     ⟨(blockIndex 230), (blockIndex 270), mark230, mark270, template517, [
       (EN.Certificate.SharedKeys.v33389, maskMove788), (EN.Certificate.SharedKeys.v45142,
       maskMove1598)]⟩,
     ⟨(blockIndex 230), (blockIndex 271), mark230, mark271, template518, [
       (EN.Certificate.SharedKeys.v39466, maskMove790), (EN.Certificate.SharedKeys.v45330,
       maskMove1602)]⟩,
     ⟨(blockIndex 230), (blockIndex 272), mark230, mark272, template518, [
       (EN.Certificate.SharedKeys.v39464, maskMove790), (EN.Certificate.SharedKeys.v45303,
       maskMove1601)]⟩] (by checked_rfl)

end Representatives22528

namespace Representatives22560


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0012

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0016

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 230), (blockIndex 273), mark230, mark273, template518, [
      (EN.Certificate.SharedKeys.v39461, maskMove790), (EN.Certificate.SharedKeys.v45323,
      maskMove1601)]⟩,
     ⟨(blockIndex 230), (blockIndex 274), mark230, mark274, template518, [
       (EN.Certificate.SharedKeys.v39465, maskMove790), (EN.Certificate.SharedKeys.v45314,
       maskMove1601)]⟩,
     ⟨(blockIndex 230), (blockIndex 275), mark230, mark275, template518, [
       (EN.Certificate.SharedKeys.v39468, maskMove790), (EN.Certificate.SharedKeys.v45332,
       maskMove1602)]⟩,
     ⟨(blockIndex 230), (blockIndex 276), mark230, mark276, template518, [
       (EN.Certificate.SharedKeys.v39459, maskMove790), (EN.Certificate.SharedKeys.v45329,
       maskMove1602)]⟩,
     ⟨(blockIndex 230), (blockIndex 277), mark230, mark277, template518, [
       (EN.Certificate.SharedKeys.v39438, maskMove790), (EN.Certificate.SharedKeys.v45299,
       maskMove1602)]⟩,
     ⟨(blockIndex 230), (blockIndex 278), mark230, mark278, template518, [
       (EN.Certificate.SharedKeys.v39467, maskMove790), (EN.Certificate.SharedKeys.v45331,
       maskMove1602)]⟩,
     ⟨(blockIndex 230), (blockIndex 279), mark230, mark279, template518, [
       (EN.Certificate.SharedKeys.v39449, maskMove790), (EN.Certificate.SharedKeys.v45311,
       maskMove1602)]⟩,
     ⟨(blockIndex 230), (blockIndex 280), mark230, mark280, template518, [
       (EN.Certificate.SharedKeys.v39462, maskMove790), (EN.Certificate.SharedKeys.v45333,
       maskMove1602)]⟩,
     ⟨(blockIndex 230), (blockIndex 281), mark230, mark281, template519, [
       (EN.Certificate.SharedKeys.v39922, maskMove804), (EN.Certificate.SharedKeys.v45667,
       maskMove1616)]⟩,
     ⟨(blockIndex 230), (blockIndex 282), mark230, mark282, template519, [
       (EN.Certificate.SharedKeys.v39924, maskMove804), (EN.Certificate.SharedKeys.v45668,
       maskMove1616)]⟩,
     ⟨(blockIndex 230), (blockIndex 283), mark230, mark283, template519, [
       (EN.Certificate.SharedKeys.v39903, maskMove804), (EN.Certificate.SharedKeys.v45665,
       maskMove1616)]⟩,
     ⟨(blockIndex 230), (blockIndex 284), mark230, mark284, template519, [
       (EN.Certificate.SharedKeys.v39920, maskMove804), (EN.Certificate.SharedKeys.v45669,
       maskMove1616)]⟩,
     ⟨(blockIndex 230), (blockIndex 285), mark230, mark285, template519, [
       (EN.Certificate.SharedKeys.v39916, maskMove804), (EN.Certificate.SharedKeys.v45662,
       maskMove1616)]⟩,
     ⟨(blockIndex 230), (blockIndex 286), mark230, mark286, template519, [
       (EN.Certificate.SharedKeys.v39921, maskMove804), (EN.Certificate.SharedKeys.v45647,
       maskMove1616)]⟩,
     ⟨(blockIndex 230), (blockIndex 287), mark230, mark287, template519, [
       (EN.Certificate.SharedKeys.v39917, maskMove804), (EN.Certificate.SharedKeys.v45663,
       maskMove1616)]⟩,
     ⟨(blockIndex 230), (blockIndex 288), mark230, mark288, template519, [
       (EN.Certificate.SharedKeys.v39923, maskMove804), (EN.Certificate.SharedKeys.v45648,
       maskMove1617)]⟩,
     ⟨(blockIndex 230), (blockIndex 289), mark230, mark289, template519, [
       (EN.Certificate.SharedKeys.v39918, maskMove804), (EN.Certificate.SharedKeys.v45629,
       maskMove1616)]⟩,
     ⟨(blockIndex 230), (blockIndex 290), mark230, mark290, template519, [
       (EN.Certificate.SharedKeys.v39895, maskMove804), (EN.Certificate.SharedKeys.v45638,
       maskMove1616)]⟩,
     ⟨(blockIndex 230), (blockIndex 291), mark230, mark291, template520, [
       (EN.Certificate.SharedKeys.v44358, maskMove810), (EN.Certificate.SharedKeys.v45718,
       maskMove1622)]⟩,
     ⟨(blockIndex 230), (blockIndex 292), mark230, mark292, template520, [
       (EN.Certificate.SharedKeys.v44359, maskMove810), (EN.Certificate.SharedKeys.v45719,
       maskMove1622)]⟩,
     ⟨(blockIndex 230), (blockIndex 293), mark230, mark293, template520, [
       (EN.Certificate.SharedKeys.v44353, maskMove810), (EN.Certificate.SharedKeys.v45716,
       maskMove1622)]⟩,
     ⟨(blockIndex 230), (blockIndex 294), mark230, mark294, template520, [
       (EN.Certificate.SharedKeys.v44355, maskMove810), (EN.Certificate.SharedKeys.v45695,
       maskMove1620)]⟩,
     ⟨(blockIndex 230), (blockIndex 295), mark230, mark295, template520, [
       (EN.Certificate.SharedKeys.v44360, maskMove810), (EN.Certificate.SharedKeys.v45720,
       maskMove1622)]⟩,
     ⟨(blockIndex 230), (blockIndex 296), mark230, mark296, template520, [
       (EN.Certificate.SharedKeys.v44349, maskMove810), (EN.Certificate.SharedKeys.v45713,
       maskMove1622)]⟩,
     ⟨(blockIndex 230), (blockIndex 297), mark230, mark297, template520, [
       (EN.Certificate.SharedKeys.v44356, maskMove810), (EN.Certificate.SharedKeys.v45708,
       maskMove1622)]⟩,
     ⟨(blockIndex 230), (blockIndex 298), mark230, mark298, template520, [
       (EN.Certificate.SharedKeys.v44350, maskMove810), (EN.Certificate.SharedKeys.v45714,
       maskMove1622)]⟩,
     ⟨(blockIndex 230), (blockIndex 299), mark230, mark299, template520, [
       (EN.Certificate.SharedKeys.v44357, maskMove810), (EN.Certificate.SharedKeys.v45709,
       maskMove1623)]⟩,
     ⟨(blockIndex 230), (blockIndex 300), mark230, mark300, template520, [
       (EN.Certificate.SharedKeys.v44340, maskMove810), (EN.Certificate.SharedKeys.v45691,
       maskMove1622)]⟩,
     ⟨(blockIndex 230), (blockIndex 301), mark230, mark301, template520, [
       (EN.Certificate.SharedKeys.v44352, maskMove810), (EN.Certificate.SharedKeys.v45700,
       maskMove1622)]⟩,
     ⟨(blockIndex 232), (blockIndex 232), mark232, mark232, template513, [
       (EN.Certificate.SharedKeys.v23785, maskMove772), (EN.Certificate.SharedKeys.v44806,
       maskMove1577)]⟩,
     ⟨(blockIndex 232), (blockIndex 233), mark232, mark233, template513, [
       (EN.Certificate.SharedKeys.v23788, maskMove772), (EN.Certificate.SharedKeys.v44809,
       maskMove1577)]⟩,
     ⟨(blockIndex 232), (blockIndex 234), mark232, mark234, template514, [
       (EN.Certificate.SharedKeys.v32875, maskMove775), (EN.Certificate.SharedKeys.v44899,
       maskMove1579)]⟩] (by checked_rfl)

end Representatives22560

end EN.Certificate.ReplayFlagActions.Block339
end
end
end

section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives22592


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0012

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0016

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 232), (blockIndex 236), mark232, mark236, template514, [
      (EN.Certificate.SharedKeys.v32872, maskMove775), (EN.Certificate.SharedKeys.v44914,
      maskMove1580)]⟩,
     ⟨(blockIndex 232), (blockIndex 237), mark232, mark237, template514, [
       (EN.Certificate.SharedKeys.v32876, maskMove775), (EN.Certificate.SharedKeys.v44908,
       maskMove1579)]⟩,
     ⟨(blockIndex 232), (blockIndex 238), mark232, mark238, template514, [
       (EN.Certificate.SharedKeys.v32877, maskMove775), (EN.Certificate.SharedKeys.v44915,
       maskMove1580)]⟩,
     ⟨(blockIndex 232), (blockIndex 239), mark232, mark239, template514, [
       (EN.Certificate.SharedKeys.v32855, maskMove775), (EN.Certificate.SharedKeys.v44895,
       maskMove1580)]⟩,
     ⟨(blockIndex 232), (blockIndex 241), mark232, mark241, template514, [
       (EN.Certificate.SharedKeys.v32864, maskMove775), (EN.Certificate.SharedKeys.v44906,
       maskMove1580)]⟩,
     ⟨(blockIndex 232), (blockIndex 242), mark232, mark242, template514, [
       (EN.Certificate.SharedKeys.v32873, maskMove775), (EN.Certificate.SharedKeys.v44916,
       maskMove1580)]⟩,
     ⟨(blockIndex 232), (blockIndex 243), mark232, mark243, template515, [
       (EN.Certificate.SharedKeys.v33408, maskMove779), (EN.Certificate.SharedKeys.v45142,
       maskMove1584)]⟩,
     ⟨(blockIndex 232), (blockIndex 244), mark232, mark244, template515, [
       (EN.Certificate.SharedKeys.v33411, maskMove779), (EN.Certificate.SharedKeys.v45144,
       maskMove1584)]⟩,
     ⟨(blockIndex 232), (blockIndex 245), mark232, mark245, template515, [
       (EN.Certificate.SharedKeys.v33405, maskMove779), (EN.Certificate.SharedKeys.v45143,
       maskMove1584)]⟩,
     ⟨(blockIndex 232), (blockIndex 246), mark232, mark246, template515, [
       (EN.Certificate.SharedKeys.v33409, maskMove779), (EN.Certificate.SharedKeys.v45146,
       maskMove1584)]⟩,
     ⟨(blockIndex 232), (blockIndex 247), mark232, mark247, template515, [
       (EN.Certificate.SharedKeys.v33377, maskMove779), (EN.Certificate.SharedKeys.v45130,
       maskMove1584)]⟩,
     ⟨(blockIndex 232), (blockIndex 248), mark232, mark248, template515, [
       (EN.Certificate.SharedKeys.v33410, maskMove779), (EN.Certificate.SharedKeys.v45145,
       maskMove1584)]⟩,
     ⟨(blockIndex 232), (blockIndex 249), mark232, mark249, template515, [
       (EN.Certificate.SharedKeys.v33387, maskMove779), (EN.Certificate.SharedKeys.v45141,
       maskMove1585)]⟩,
     ⟨(blockIndex 232), (blockIndex 250), mark232, mark250, template515, [
       (EN.Certificate.SharedKeys.v33396, maskMove779), (EN.Certificate.SharedKeys.v45131,
       maskMove1585)]⟩,
     ⟨(blockIndex 232), (blockIndex 251), mark232, mark251, template515, [
       (EN.Certificate.SharedKeys.v33406, maskMove779), (EN.Certificate.SharedKeys.v45147,
       maskMove1584)]⟩,
     ⟨(blockIndex 232), (blockIndex 252), mark232, mark252, template516, [
       (EN.Certificate.SharedKeys.v39473, maskMove781), (EN.Certificate.SharedKeys.v45302,
       maskMove1588)]⟩,
     ⟨(blockIndex 232), (blockIndex 253), mark232, mark253, template516, [
       (EN.Certificate.SharedKeys.v39475, maskMove781), (EN.Certificate.SharedKeys.v45323,
       maskMove1589)]⟩,
     ⟨(blockIndex 232), (blockIndex 254), mark232, mark254, template516, [
       (EN.Certificate.SharedKeys.v39470, maskMove781), (EN.Certificate.SharedKeys.v45322,
       maskMove1589)]⟩,
     ⟨(blockIndex 232), (blockIndex 255), mark232, mark255, template516, [
       (EN.Certificate.SharedKeys.v39474, maskMove781), (EN.Certificate.SharedKeys.v45313,
       maskMove1588)]⟩,
     ⟨(blockIndex 232), (blockIndex 256), mark232, mark256, template516, [
       (EN.Certificate.SharedKeys.v39477, maskMove781), (EN.Certificate.SharedKeys.v45325,
       maskMove1589)]⟩,
     ⟨(blockIndex 232), (blockIndex 257), mark232, mark257, template516, [
       (EN.Certificate.SharedKeys.v39439, maskMove781), (EN.Certificate.SharedKeys.v45298,
       maskMove1589)]⟩,
     ⟨(blockIndex 232), (blockIndex 258), mark232, mark258, template516, [
       (EN.Certificate.SharedKeys.v39476, maskMove781), (EN.Certificate.SharedKeys.v45324,
       maskMove1589)]⟩,
     ⟨(blockIndex 232), (blockIndex 259), mark232, mark259, template516, [
       (EN.Certificate.SharedKeys.v39460, maskMove781), (EN.Certificate.SharedKeys.v45321,
       maskMove1589)]⟩,
     ⟨(blockIndex 232), (blockIndex 260), mark232, mark260, template516, [
       (EN.Certificate.SharedKeys.v39450, maskMove781), (EN.Certificate.SharedKeys.v45310,
       maskMove1589)]⟩,
     ⟨(blockIndex 232), (blockIndex 261), mark232, mark261, template516, [
       (EN.Certificate.SharedKeys.v39471, maskMove781), (EN.Certificate.SharedKeys.v45326,
       maskMove1589)]⟩,
     ⟨(blockIndex 232), (blockIndex 281), mark232, mark281, template519, [
       (EN.Certificate.SharedKeys.v39933, maskMove804), (EN.Certificate.SharedKeys.v45673,
       maskMove1616)]⟩,
     ⟨(blockIndex 232), (blockIndex 283), mark232, mark283, template519, [
       (EN.Certificate.SharedKeys.v39905, maskMove804), (EN.Certificate.SharedKeys.v45671,
       maskMove1616)]⟩,
     ⟨(blockIndex 232), (blockIndex 284), mark232, mark284, template519, [
       (EN.Certificate.SharedKeys.v39931, maskMove804), (EN.Certificate.SharedKeys.v45674,
       maskMove1616)]⟩,
     ⟨(blockIndex 232), (blockIndex 285), mark232, mark285, template519, [
       (EN.Certificate.SharedKeys.v39919, maskMove804), (EN.Certificate.SharedKeys.v45664,
       maskMove1616)]⟩,
     ⟨(blockIndex 232), (blockIndex 286), mark232, mark286, template519, [
       (EN.Certificate.SharedKeys.v39932, maskMove804), (EN.Certificate.SharedKeys.v45649,
       maskMove1616)]⟩,
     ⟨(blockIndex 232), (blockIndex 289), mark232, mark289, template519, [
       (EN.Certificate.SharedKeys.v39926, maskMove804), (EN.Certificate.SharedKeys.v45630,
       maskMove1616)]⟩,
     ⟨(blockIndex 232), (blockIndex 290), mark232, mark290, template519, [
       (EN.Certificate.SharedKeys.v39897, maskMove804), (EN.Certificate.SharedKeys.v45639,
       maskMove1616)]⟩] (by checked_rfl)

end Representatives22592

namespace Representatives22624


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0012

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0016

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 232), (blockIndex 291), mark232, mark291, template520, [
      (EN.Certificate.SharedKeys.v44367, maskMove810), (EN.Certificate.SharedKeys.v45716,
      maskMove1620)]⟩,
     ⟨(blockIndex 232), (blockIndex 293), mark232, mark293, template520, [
       (EN.Certificate.SharedKeys.v44363, maskMove810), (EN.Certificate.SharedKeys.v45722,
       maskMove1622)]⟩,
     ⟨(blockIndex 232), (blockIndex 294), mark232, mark294, template520, [
       (EN.Certificate.SharedKeys.v44365, maskMove810), (EN.Certificate.SharedKeys.v45693,
       maskMove1620)]⟩,
     ⟨(blockIndex 232), (blockIndex 295), mark232, mark295, template520, [
       (EN.Certificate.SharedKeys.v44368, maskMove810), (EN.Certificate.SharedKeys.v45724,
       maskMove1622)]⟩,
     ⟨(blockIndex 232), (blockIndex 296), mark232, mark296, template520, [
       (EN.Certificate.SharedKeys.v44351, maskMove810), (EN.Certificate.SharedKeys.v45715,
       maskMove1622)]⟩,
     ⟨(blockIndex 232), (blockIndex 297), mark232, mark297, template520, [
       (EN.Certificate.SharedKeys.v44366, maskMove810), (EN.Certificate.SharedKeys.v45710,
       maskMove1622)]⟩,
     ⟨(blockIndex 232), (blockIndex 300), mark232, mark300, template520, [
       (EN.Certificate.SharedKeys.v44341, maskMove810), (EN.Certificate.SharedKeys.v45692,
       maskMove1622)]⟩,
     ⟨(blockIndex 232), (blockIndex 301), mark232, mark301, template520, [
       (EN.Certificate.SharedKeys.v44362, maskMove810), (EN.Certificate.SharedKeys.v45701,
       maskMove1622)]⟩,
     ⟨(blockIndex 233), (blockIndex 233), mark233, mark233, template513, [
       (EN.Certificate.SharedKeys.v23796, maskMove772), (EN.Certificate.SharedKeys.v44815,
       maskMove1577)]⟩,
     ⟨(blockIndex 233), (blockIndex 234), mark233, mark234, template514, [
       (EN.Certificate.SharedKeys.v32890, maskMove775), (EN.Certificate.SharedKeys.v44904,
       maskMove1579)]⟩,
     ⟨(blockIndex 233), (blockIndex 236), mark233, mark236, template514, [
       (EN.Certificate.SharedKeys.v32880, maskMove775), (EN.Certificate.SharedKeys.v44918,
       maskMove1579)]⟩,
     ⟨(blockIndex 233), (blockIndex 237), mark233, mark237, template514, [
       (EN.Certificate.SharedKeys.v32891, maskMove775), (EN.Certificate.SharedKeys.v44912,
       maskMove1579)]⟩,
     ⟨(blockIndex 233), (blockIndex 238), mark233, mark238, template514, [
       (EN.Certificate.SharedKeys.v32892, maskMove775), (EN.Certificate.SharedKeys.v44921,
       maskMove1580)]⟩,
     ⟨(blockIndex 233), (blockIndex 239), mark233, mark239, template514, [
       (EN.Certificate.SharedKeys.v32858, maskMove775), (EN.Certificate.SharedKeys.v44904,
       maskMove1580)]⟩,
     ⟨(blockIndex 233), (blockIndex 241), mark233, mark241, template514, [
       (EN.Certificate.SharedKeys.v32867, maskMove775), (EN.Certificate.SharedKeys.v44912,
       maskMove1580)]⟩,
     ⟨(blockIndex 233), (blockIndex 242), mark233, mark242, template514, [
       (EN.Certificate.SharedKeys.v32885, maskMove775), (EN.Certificate.SharedKeys.v44924,
       maskMove1580)]⟩,
     ⟨(blockIndex 233), (blockIndex 243), mark233, mark243, template515, [
       (EN.Certificate.SharedKeys.v33426, maskMove779), (EN.Certificate.SharedKeys.v45157,
       maskMove1584)]⟩,
     ⟨(blockIndex 233), (blockIndex 244), mark233, mark244, template515, [
       (EN.Certificate.SharedKeys.v33429, maskMove779), (EN.Certificate.SharedKeys.v45166,
       maskMove1585)]⟩,
     ⟨(blockIndex 233), (blockIndex 245), mark233, mark245, template515, [
       (EN.Certificate.SharedKeys.v33414, maskMove779), (EN.Certificate.SharedKeys.v45159,
       maskMove1585)]⟩,
     ⟨(blockIndex 233), (blockIndex 246), mark233, mark246, template515, [
       (EN.Certificate.SharedKeys.v33427, maskMove779), (EN.Certificate.SharedKeys.v45165,
       maskMove1585)]⟩,
     ⟨(blockIndex 233), (blockIndex 247), mark233, mark247, template515, [
       (EN.Certificate.SharedKeys.v33380, maskMove779), (EN.Certificate.SharedKeys.v45139,
       maskMove1584)]⟩,
     ⟨(blockIndex 233), (blockIndex 248), mark233, mark248, template515, [
       (EN.Certificate.SharedKeys.v33428, maskMove779), (EN.Certificate.SharedKeys.v45163,
       maskMove1585)]⟩,
     ⟨(blockIndex 233), (blockIndex 249), mark233, mark249, template515, [
       (EN.Certificate.SharedKeys.v33390, maskMove779), (EN.Certificate.SharedKeys.v45144,
       maskMove1585)]⟩,
     ⟨(blockIndex 233), (blockIndex 250), mark233, mark250, template515, [
       (EN.Certificate.SharedKeys.v33399, maskMove779), (EN.Certificate.SharedKeys.v45134,
       maskMove1585)]⟩,
     ⟨(blockIndex 233), (blockIndex 251), mark233, mark251, template515, [
       (EN.Certificate.SharedKeys.v33420, maskMove779), (EN.Certificate.SharedKeys.v45152,
       maskMove1585)]⟩,
     ⟨(blockIndex 233), (blockIndex 252), mark233, mark252, template516, [
       (EN.Certificate.SharedKeys.v39494, maskMove781), (EN.Certificate.SharedKeys.v45308,
       maskMove1588)]⟩,
     ⟨(blockIndex 233), (blockIndex 253), mark233, mark253, template516, [
       (EN.Certificate.SharedKeys.v39496, maskMove781), (EN.Certificate.SharedKeys.v45335,
       maskMove1588)]⟩,
     ⟨(blockIndex 233), (blockIndex 254), mark233, mark254, template516, [
       (EN.Certificate.SharedKeys.v39480, maskMove781), (EN.Certificate.SharedKeys.v45328,
       maskMove1588)]⟩,
     ⟨(blockIndex 233), (blockIndex 255), mark233, mark255, template516, [
       (EN.Certificate.SharedKeys.v39495, maskMove781), (EN.Certificate.SharedKeys.v45319,
       maskMove1588)]⟩,
     ⟨(blockIndex 233), (blockIndex 256), mark233, mark256, template516, [
       (EN.Certificate.SharedKeys.v39498, maskMove781), (EN.Certificate.SharedKeys.v45342,
       maskMove1589)]⟩,
     ⟨(blockIndex 233), (blockIndex 257), mark233, mark257, template516, [
       (EN.Certificate.SharedKeys.v39442, maskMove781), (EN.Certificate.SharedKeys.v45308,
       maskMove1589)]⟩,
     ⟨(blockIndex 233), (blockIndex 258), mark233, mark258, template516, [
       (EN.Certificate.SharedKeys.v39497, maskMove781), (EN.Certificate.SharedKeys.v45339,
       maskMove1589)]⟩] (by checked_rfl)

end Representatives22624

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives22656


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0012

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0016

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 233), (blockIndex 259), mark233, mark259, template516, [
      (EN.Certificate.SharedKeys.v39463, maskMove781), (EN.Certificate.SharedKeys.v45335,
      maskMove1589)]⟩,
     ⟨(blockIndex 233), (blockIndex 260), mark233, mark260, template516, [
       (EN.Certificate.SharedKeys.v39453, maskMove781), (EN.Certificate.SharedKeys.v45319,
       maskMove1589)]⟩,
     ⟨(blockIndex 233), (blockIndex 261), mark233, mark261, template516, [
       (EN.Certificate.SharedKeys.v39487, maskMove781), (EN.Certificate.SharedKeys.v45345,
       maskMove1589)]⟩,
     ⟨(blockIndex 233), (blockIndex 281), mark233, mark281, template519, [
       (EN.Certificate.SharedKeys.v39915, maskMove804), (EN.Certificate.SharedKeys.v45680,
       maskMove1616)]⟩,
     ⟨(blockIndex 233), (blockIndex 283), mark233, mark283, template519, [
       (EN.Certificate.SharedKeys.v39902, maskMove804), (EN.Certificate.SharedKeys.v45676,
       maskMove1616)]⟩,
     ⟨(blockIndex 233), (blockIndex 284), mark233, mark284, template519, [
       (EN.Certificate.SharedKeys.v39913, maskMove804), (EN.Certificate.SharedKeys.v45681,
       maskMove1616)]⟩,
     ⟨(blockIndex 233), (blockIndex 285), mark233, mark285, template519, [
       (EN.Certificate.SharedKeys.v39910, maskMove804), (EN.Certificate.SharedKeys.v45666,
       maskMove1616)]⟩,
     ⟨(blockIndex 233), (blockIndex 286), mark233, mark286, template519, [
       (EN.Certificate.SharedKeys.v39914, maskMove804), (EN.Certificate.SharedKeys.v45651,
       maskMove1616)]⟩,
     ⟨(blockIndex 233), (blockIndex 289), mark233, mark289, template519, [
       (EN.Certificate.SharedKeys.v39911, maskMove804), (EN.Certificate.SharedKeys.v45632,
       maskMove1616)]⟩,
     ⟨(blockIndex 233), (blockIndex 290), mark233, mark290, template519, [
       (EN.Certificate.SharedKeys.v39894, maskMove804), (EN.Certificate.SharedKeys.v45641,
       maskMove1616)]⟩,
     ⟨(blockIndex 233), (blockIndex 291), mark233, mark291, template520, [
       (EN.Certificate.SharedKeys.v44385, maskMove810), (EN.Certificate.SharedKeys.v45717,
       maskMove1620)]⟩,
     ⟨(blockIndex 233), (blockIndex 293), mark233, mark293, template520, [
       (EN.Certificate.SharedKeys.v44377, maskMove810), (EN.Certificate.SharedKeys.v45723,
       maskMove1620)]⟩,
     ⟨(blockIndex 233), (blockIndex 294), mark233, mark294, template520, [
       (EN.Certificate.SharedKeys.v44383, maskMove810), (EN.Certificate.SharedKeys.v45694,
       maskMove1620)]⟩,
     ⟨(blockIndex 233), (blockIndex 295), mark233, mark295, template520, [
       (EN.Certificate.SharedKeys.v44386, maskMove810), (EN.Certificate.SharedKeys.v45726,
       maskMove1622)]⟩,
     ⟨(blockIndex 233), (blockIndex 296), mark233, mark296, template520, [
       (EN.Certificate.SharedKeys.v44354, maskMove810), (EN.Certificate.SharedKeys.v45717,
       maskMove1622)]⟩,
     ⟨(blockIndex 233), (blockIndex 297), mark233, mark297, template520, [
       (EN.Certificate.SharedKeys.v44384, maskMove810), (EN.Certificate.SharedKeys.v45711,
       maskMove1622)]⟩,
     ⟨(blockIndex 233), (blockIndex 300), mark233, mark300, template520, [
       (EN.Certificate.SharedKeys.v44344, maskMove810), (EN.Certificate.SharedKeys.v45694,
       maskMove1622)]⟩,
     ⟨(blockIndex 233), (blockIndex 301), mark233, mark301, template520, [
       (EN.Certificate.SharedKeys.v44371, maskMove810), (EN.Certificate.SharedKeys.v45703,
       maskMove1622)]⟩,
     ⟨(blockIndex 234), (blockIndex 234), mark234, mark234, template521, [
       (EN.Certificate.SharedKeys.v35505, maskMove777), (EN.Certificate.SharedKeys.v44966,
       maskMove1582)]⟩,
     ⟨(blockIndex 234), (blockIndex 235), mark234, mark235, template521, [
       (EN.Certificate.SharedKeys.v35506, maskMove777), (EN.Certificate.SharedKeys.v44969,
       maskMove1582)]⟩,
     ⟨(blockIndex 234), (blockIndex 236), mark234, mark236, template521, [
       (EN.Certificate.SharedKeys.v35499, maskMove777), (EN.Certificate.SharedKeys.v44968,
       maskMove1582)]⟩,
     ⟨(blockIndex 234), (blockIndex 237), mark234, mark237, template521, [
       (EN.Certificate.SharedKeys.v35507, maskMove778), (EN.Certificate.SharedKeys.v44967,
       maskMove1583)]⟩,
     ⟨(blockIndex 234), (blockIndex 238), mark234, mark238, template521, [
       (EN.Certificate.SharedKeys.v35512, maskMove777), (EN.Certificate.SharedKeys.v44973,
       maskMove1582)]⟩,
     ⟨(blockIndex 234), (blockIndex 239), mark234, mark239, template521, [
       (EN.Certificate.SharedKeys.v35508, maskMove777), (EN.Certificate.SharedKeys.v44970,
       maskMove1582)]⟩,
     ⟨(blockIndex 234), (blockIndex 240), mark234, mark240, template521, [
       (EN.Certificate.SharedKeys.v35509, maskMove777), (EN.Certificate.SharedKeys.v44972,
       maskMove1582)]⟩,
     ⟨(blockIndex 234), (blockIndex 241), mark234, mark241, template521, [
       (EN.Certificate.SharedKeys.v35510, maskMove778), (EN.Certificate.SharedKeys.v44971,
       maskMove1583)]⟩,
     ⟨(blockIndex 234), (blockIndex 242), mark234, mark242, template521, [
       (EN.Certificate.SharedKeys.v35511, maskMove778), (EN.Certificate.SharedKeys.v44975,
       maskMove1583)]⟩,
     ⟨(blockIndex 234), (blockIndex 243), mark234, mark243, template522, [
       (EN.Certificate.SharedKeys.v41228, maskMove780), (EN.Certificate.SharedKeys.v45407,
       maskMove1586)]⟩,
     ⟨(blockIndex 234), (blockIndex 244), mark234, mark244, template522, [
       (EN.Certificate.SharedKeys.v41231, maskMove780), (EN.Certificate.SharedKeys.v45410,
       maskMove1586)]⟩,
     ⟨(blockIndex 234), (blockIndex 245), mark234, mark245, template522, [
       (EN.Certificate.SharedKeys.v41229, maskMove780), (EN.Certificate.SharedKeys.v45409,
       maskMove1586)]⟩,
     ⟨(blockIndex 234), (blockIndex 246), mark234, mark246, template522, [
       (EN.Certificate.SharedKeys.v41233, maskMove780), (EN.Certificate.SharedKeys.v45416,
       maskMove1586)]⟩,
     ⟨(blockIndex 234), (blockIndex 247), mark234, mark247, template522, [
       (EN.Certificate.SharedKeys.v41190, maskMove780), (EN.Certificate.SharedKeys.v45411,
       maskMove1586)]⟩] (by checked_rfl)

end Representatives22656

namespace Representatives22688


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0012

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0016

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 234), (blockIndex 248), mark234, mark248, template522, [
      (EN.Certificate.SharedKeys.v41232, maskMove780), (EN.Certificate.SharedKeys.v45415,
      maskMove1586)]⟩,
     ⟨(blockIndex 234), (blockIndex 249), mark234, mark249, template522, [
       (EN.Certificate.SharedKeys.v41220, maskMove780), (EN.Certificate.SharedKeys.v45414,
       maskMove1586)]⟩,
     ⟨(blockIndex 234), (blockIndex 250), mark234, mark250, template522, [
       (EN.Certificate.SharedKeys.v41201, maskMove780), (EN.Certificate.SharedKeys.v45412,
       maskMove1586)]⟩,
     ⟨(blockIndex 234), (blockIndex 251), mark234, mark251, template522, [
       (EN.Certificate.SharedKeys.v41234, maskMove780), (EN.Certificate.SharedKeys.v45418,
       maskMove1586)]⟩,
     ⟨(blockIndex 234), (blockIndex 252), mark234, mark252, template523, [
       (EN.Certificate.SharedKeys.v41637, maskMove782), (EN.Certificate.SharedKeys.v45483,
       maskMove1590)]⟩,
     ⟨(blockIndex 234), (blockIndex 253), mark234, mark253, template523, [
       (EN.Certificate.SharedKeys.v41641, maskMove782), (EN.Certificate.SharedKeys.v45484,
       maskMove1590)]⟩,
     ⟨(blockIndex 234), (blockIndex 254), mark234, mark254, template523, [
       (EN.Certificate.SharedKeys.v41638, maskMove782), (EN.Certificate.SharedKeys.v45485,
       maskMove1590)]⟩,
     ⟨(blockIndex 234), (blockIndex 255), mark234, mark255, template523, [
       (EN.Certificate.SharedKeys.v41639, maskMove782), (EN.Certificate.SharedKeys.v45458,
       maskMove1590)]⟩,
     ⟨(blockIndex 234), (blockIndex 256), mark234, mark256, template523, [
       (EN.Certificate.SharedKeys.v41647, maskMove782), (EN.Certificate.SharedKeys.v45494,
       maskMove1590)]⟩,
     ⟨(blockIndex 234), (blockIndex 257), mark234, mark257, template523, [
       (EN.Certificate.SharedKeys.v41642, maskMove782), (EN.Certificate.SharedKeys.v45492,
       maskMove1590)]⟩,
     ⟨(blockIndex 234), (blockIndex 258), mark234, mark258, template523, [
       (EN.Certificate.SharedKeys.v41646, maskMove782), (EN.Certificate.SharedKeys.v45488,
       maskMove1590)]⟩,
     ⟨(blockIndex 234), (blockIndex 259), mark234, mark259, template523, [
       (EN.Certificate.SharedKeys.v41645, maskMove782), (EN.Certificate.SharedKeys.v45493,
       maskMove1590)]⟩,
     ⟨(blockIndex 234), (blockIndex 260), mark234, mark260, template523, [
       (EN.Certificate.SharedKeys.v41643, maskMove782), (EN.Certificate.SharedKeys.v45487,
       maskMove1590)]⟩,
     ⟨(blockIndex 234), (blockIndex 261), mark234, mark261, template523, [
       (EN.Certificate.SharedKeys.v41648, maskMove782), (EN.Certificate.SharedKeys.v45489,
       maskMove1590)]⟩,
     ⟨(blockIndex 234), (blockIndex 262), mark234, mark262, template524, [
       (EN.Certificate.SharedKeys.v41249, maskMove789), (EN.Certificate.SharedKeys.v45420,
       maskMove1599)]⟩,
     ⟨(blockIndex 234), (blockIndex 263), mark234, mark263, template524, [
       (EN.Certificate.SharedKeys.v41231, maskMove789), (EN.Certificate.SharedKeys.v45410,
       maskMove1600)]⟩,
     ⟨(blockIndex 234), (blockIndex 264), mark234, mark264, template524, [
       (EN.Certificate.SharedKeys.v41238, maskMove789), (EN.Certificate.SharedKeys.v45421,
       maskMove1600)]⟩,
     ⟨(blockIndex 234), (blockIndex 265), mark234, mark265, template524, [
       (EN.Certificate.SharedKeys.v41251, maskMove789), (EN.Certificate.SharedKeys.v45430,
       maskMove1599)]⟩,
     ⟨(blockIndex 234), (blockIndex 266), mark234, mark266, template524, [
       (EN.Certificate.SharedKeys.v41223, maskMove789), (EN.Certificate.SharedKeys.v45429,
       maskMove1599)]⟩,
     ⟨(blockIndex 234), (blockIndex 267), mark234, mark267, template524, [
       (EN.Certificate.SharedKeys.v41193, maskMove789), (EN.Certificate.SharedKeys.v45428,
       maskMove1599)]⟩,
     ⟨(blockIndex 234), (blockIndex 268), mark234, mark268, template524, [
       (EN.Certificate.SharedKeys.v41250, maskMove789), (EN.Certificate.SharedKeys.v45424,
       maskMove1599)]⟩,
     ⟨(blockIndex 234), (blockIndex 269), mark234, mark269, template524, [
       (EN.Certificate.SharedKeys.v41204, maskMove789), (EN.Certificate.SharedKeys.v45423,
       maskMove1599)]⟩,
     ⟨(blockIndex 234), (blockIndex 270), mark234, mark270, template524, [
       (EN.Certificate.SharedKeys.v41252, maskMove789), (EN.Certificate.SharedKeys.v45425,
       maskMove1599)]⟩,
     ⟨(blockIndex 234), (blockIndex 271), mark234, mark271, template525, [
       (EN.Certificate.SharedKeys.v41683, maskMove791), (EN.Certificate.SharedKeys.v45495,
       maskMove1603)]⟩,
     ⟨(blockIndex 234), (blockIndex 272), mark234, mark272, template525, [
       (EN.Certificate.SharedKeys.v41641, maskMove791), (EN.Certificate.SharedKeys.v45484,
       maskMove1603)]⟩,
     ⟨(blockIndex 234), (blockIndex 273), mark234, mark273, template525, [
       (EN.Certificate.SharedKeys.v41653, maskMove791), (EN.Certificate.SharedKeys.v45496,
       maskMove1603)]⟩,
     ⟨(blockIndex 234), (blockIndex 274), mark234, mark274, template525, [
       (EN.Certificate.SharedKeys.v41664, maskMove791), (EN.Certificate.SharedKeys.v45459,
       maskMove1603)]⟩,
     ⟨(blockIndex 234), (blockIndex 275), mark234, mark275, template525, [
       (EN.Certificate.SharedKeys.v41689, maskMove791), (EN.Certificate.SharedKeys.v45505,
       maskMove1603)]⟩,
     ⟨(blockIndex 234), (blockIndex 276), mark234, mark276, template525, [
       (EN.Certificate.SharedKeys.v41687, maskMove791), (EN.Certificate.SharedKeys.v45504,
       maskMove1603)]⟩,
     ⟨(blockIndex 234), (blockIndex 277), mark234, mark277, template525, [
       (EN.Certificate.SharedKeys.v41684, maskMove791), (EN.Certificate.SharedKeys.v45503,
       maskMove1603)]⟩,
     ⟨(blockIndex 234), (blockIndex 278), mark234, mark278, template525, [
       (EN.Certificate.SharedKeys.v41688, maskMove791), (EN.Certificate.SharedKeys.v45499,
       maskMove1603)]⟩,
     ⟨(blockIndex 234), (blockIndex 279), mark234, mark279, template525, [
       (EN.Certificate.SharedKeys.v41685, maskMove791), (EN.Certificate.SharedKeys.v45498,
       maskMove1603)]⟩] (by checked_rfl)

end Representatives22688

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives22720


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0012

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0016

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 234), (blockIndex 280), mark234, mark280, template525, [
      (EN.Certificate.SharedKeys.v41690, maskMove791), (EN.Certificate.SharedKeys.v45500,
      maskMove1603)]⟩,
     ⟨(blockIndex 234), (blockIndex 281), mark234, mark281, template526, [
       (EN.Certificate.SharedKeys.v45805, maskMove807), (EN.Certificate.SharedKeys.v45932,
       maskMove1618)]⟩,
     ⟨(blockIndex 234), (blockIndex 282), mark234, mark282, template526, [
       (EN.Certificate.SharedKeys.v45806, maskMove807), (EN.Certificate.SharedKeys.v45933,
       maskMove1618)]⟩,
     ⟨(blockIndex 234), (blockIndex 283), mark234, mark283, template526, [
       (EN.Certificate.SharedKeys.v45801, maskMove806), (EN.Certificate.SharedKeys.v45934,
       maskMove1618)]⟩,
     ⟨(blockIndex 234), (blockIndex 284), mark234, mark284, template526, [
       (EN.Certificate.SharedKeys.v45808, maskMove807), (EN.Certificate.SharedKeys.v45939,
       maskMove1618)]⟩,
     ⟨(blockIndex 234), (blockIndex 285), mark234, mark285, template526, [
       (EN.Certificate.SharedKeys.v45785, maskMove806), (EN.Certificate.SharedKeys.v45937,
       maskMove1618)]⟩,
     ⟨(blockIndex 234), (blockIndex 286), mark234, mark286, template526, [
       (EN.Certificate.SharedKeys.v45785, maskMove807), (EN.Certificate.SharedKeys.v45909,
       maskMove1618)]⟩,
     ⟨(blockIndex 234), (blockIndex 287), mark234, mark287, template526, [
       (EN.Certificate.SharedKeys.v45786, maskMove808), (EN.Certificate.SharedKeys.v45938,
       maskMove1618)]⟩,
     ⟨(blockIndex 234), (blockIndex 288), mark234, mark288, template526, [
       (EN.Certificate.SharedKeys.v45786, maskMove809), (EN.Certificate.SharedKeys.v45910,
       maskMove1619)]⟩,
     ⟨(blockIndex 234), (blockIndex 289), mark234, mark289, template526, [
       (EN.Certificate.SharedKeys.v45778, maskMove807), (EN.Certificate.SharedKeys.v45899,
       maskMove1618)]⟩,
     ⟨(blockIndex 234), (blockIndex 290), mark234, mark290, template526, [
       (EN.Certificate.SharedKeys.v45795, maskMove807), (EN.Certificate.SharedKeys.v45919,
       maskMove1618)]⟩,
     ⟨(blockIndex 234), (blockIndex 291), mark234, mark291, template527, [
       (EN.Certificate.SharedKeys.v45860, maskMove812), (EN.Certificate.SharedKeys.v46016,
       maskMove1624)]⟩,
     ⟨(blockIndex 234), (blockIndex 292), mark234, mark292, template527, [
       (EN.Certificate.SharedKeys.v45861, maskMove812), (EN.Certificate.SharedKeys.v46017,
       maskMove1624)]⟩,
     ⟨(blockIndex 234), (blockIndex 293), mark234, mark293, template527, [
       (EN.Certificate.SharedKeys.v45862, maskMove812), (EN.Certificate.SharedKeys.v46018,
       maskMove1624)]⟩,
     ⟨(blockIndex 234), (blockIndex 294), mark234, mark294, template527, [
       (EN.Certificate.SharedKeys.v45817, maskMove812), (EN.Certificate.SharedKeys.v45962,
       maskMove1624)]⟩,
     ⟨(blockIndex 234), (blockIndex 295), mark234, mark295, template527, [
       (EN.Certificate.SharedKeys.v45867, maskMove812), (EN.Certificate.SharedKeys.v46023,
       maskMove1624)]⟩,
     ⟨(blockIndex 234), (blockIndex 296), mark234, mark296, template527, [
       (EN.Certificate.SharedKeys.v45865, maskMove812), (EN.Certificate.SharedKeys.v46021,
       maskMove1624)]⟩,
     ⟨(blockIndex 234), (blockIndex 297), mark234, mark297, template527, [
       (EN.Certificate.SharedKeys.v45837, maskMove812), (EN.Certificate.SharedKeys.v45993,
       maskMove1624)]⟩,
     ⟨(blockIndex 234), (blockIndex 298), mark234, mark298, template527, [
       (EN.Certificate.SharedKeys.v45866, maskMove812), (EN.Certificate.SharedKeys.v46022,
       maskMove1624)]⟩,
     ⟨(blockIndex 234), (blockIndex 299), mark234, mark299, template527, [
       (EN.Certificate.SharedKeys.v45838, maskMove813), (EN.Certificate.SharedKeys.v45994,
       maskMove1625)]⟩,
     ⟨(blockIndex 234), (blockIndex 300), mark234, mark300, template527, [
       (EN.Certificate.SharedKeys.v45827, maskMove812), (EN.Certificate.SharedKeys.v45983,
       maskMove1624)]⟩,
     ⟨(blockIndex 234), (blockIndex 301), mark234, mark301, template527, [
       (EN.Certificate.SharedKeys.v45847, maskMove812), (EN.Certificate.SharedKeys.v46003,
       maskMove1624)]⟩,
     ⟨(blockIndex 236), (blockIndex 236), mark236, mark236, template521, [
       (EN.Certificate.SharedKeys.v35498, maskMove777), (EN.Certificate.SharedKeys.v44986,
       maskMove1582)]⟩,
     ⟨(blockIndex 236), (blockIndex 237), mark236, mark237, template521, [
       (EN.Certificate.SharedKeys.v35500, maskMove778), (EN.Certificate.SharedKeys.v44978,
       maskMove1583)]⟩,
     ⟨(blockIndex 236), (blockIndex 238), mark236, mark238, template521, [
       (EN.Certificate.SharedKeys.v35504, maskMove777), (EN.Certificate.SharedKeys.v44989,
       maskMove1582)]⟩,
     ⟨(blockIndex 236), (blockIndex 239), mark236, mark239, template521, [
       (EN.Certificate.SharedKeys.v35501, maskMove777), (EN.Certificate.SharedKeys.v44987,
       maskMove1582)]⟩,
     ⟨(blockIndex 236), (blockIndex 241), mark236, mark241, template521, [
       (EN.Certificate.SharedKeys.v35502, maskMove778), (EN.Certificate.SharedKeys.v44988,
       maskMove1583)]⟩,
     ⟨(blockIndex 236), (blockIndex 242), mark236, mark242, template521, [
       (EN.Certificate.SharedKeys.v35503, maskMove778), (EN.Certificate.SharedKeys.v44991,
       maskMove1583)]⟩,
     ⟨(blockIndex 236), (blockIndex 243), mark236, mark243, template522, [
       (EN.Certificate.SharedKeys.v41229, maskMove780), (EN.Certificate.SharedKeys.v45409,
       maskMove1586)]⟩,
     ⟨(blockIndex 236), (blockIndex 244), mark236, mark244, template522, [
       (EN.Certificate.SharedKeys.v41238, maskMove780), (EN.Certificate.SharedKeys.v45421,
       maskMove1586)]⟩,
     ⟨(blockIndex 236), (blockIndex 245), mark236, mark245, template522, [
       (EN.Certificate.SharedKeys.v41236, maskMove780), (EN.Certificate.SharedKeys.v45420,
       maskMove1586)]⟩,
     ⟨(blockIndex 236), (blockIndex 246), mark236, mark246, template522, [
       (EN.Certificate.SharedKeys.v41240, maskMove780), (EN.Certificate.SharedKeys.v45427,
       maskMove1586)]⟩] (by checked_rfl)

end Representatives22720

namespace Representatives22752


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0012

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0016

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 236), (blockIndex 247), mark236, mark247, template522, [
      (EN.Certificate.SharedKeys.v41191, maskMove780), (EN.Certificate.SharedKeys.v45422,
      maskMove1586)]⟩,
     ⟨(blockIndex 236), (blockIndex 248), mark236, mark248, template522, [
       (EN.Certificate.SharedKeys.v41239, maskMove780), (EN.Certificate.SharedKeys.v45426,
       maskMove1586)]⟩,
     ⟨(blockIndex 236), (blockIndex 249), mark236, mark249, template522, [
       (EN.Certificate.SharedKeys.v41221, maskMove780), (EN.Certificate.SharedKeys.v45425,
       maskMove1586)]⟩,
     ⟨(blockIndex 236), (blockIndex 250), mark236, mark250, template522, [
       (EN.Certificate.SharedKeys.v41202, maskMove780), (EN.Certificate.SharedKeys.v45423,
       maskMove1586)]⟩,
     ⟨(blockIndex 236), (blockIndex 251), mark236, mark251, template522, [
       (EN.Certificate.SharedKeys.v41241, maskMove780), (EN.Certificate.SharedKeys.v45429,
       maskMove1586)]⟩,
     ⟨(blockIndex 236), (blockIndex 252), mark236, mark252, template523, [
       (EN.Certificate.SharedKeys.v41638, maskMove782), (EN.Certificate.SharedKeys.v45485,
       maskMove1590)]⟩,
     ⟨(blockIndex 236), (blockIndex 253), mark236, mark253, template523, [
       (EN.Certificate.SharedKeys.v41653, maskMove782), (EN.Certificate.SharedKeys.v45496,
       maskMove1590)]⟩,
     ⟨(blockIndex 236), (blockIndex 254), mark236, mark254, template523, [
       (EN.Certificate.SharedKeys.v41650, maskMove782), (EN.Certificate.SharedKeys.v45506,
       maskMove1590)]⟩,
     ⟨(blockIndex 236), (blockIndex 255), mark236, mark255, template523, [
       (EN.Certificate.SharedKeys.v41651, maskMove782), (EN.Certificate.SharedKeys.v45460,
       maskMove1590)]⟩,
     ⟨(blockIndex 236), (blockIndex 256), mark236, mark256, template523, [
       (EN.Certificate.SharedKeys.v41659, maskMove782), (EN.Certificate.SharedKeys.v45515,
       maskMove1590)]⟩,
     ⟨(blockIndex 236), (blockIndex 257), mark236, mark257, template523, [
       (EN.Certificate.SharedKeys.v41654, maskMove782), (EN.Certificate.SharedKeys.v45513,
       maskMove1590)]⟩,
     ⟨(blockIndex 236), (blockIndex 258), mark236, mark258, template523, [
       (EN.Certificate.SharedKeys.v41658, maskMove782), (EN.Certificate.SharedKeys.v45509,
       maskMove1590)]⟩,
     ⟨(blockIndex 236), (blockIndex 259), mark236, mark259, template523, [
       (EN.Certificate.SharedKeys.v41657, maskMove782), (EN.Certificate.SharedKeys.v45514,
       maskMove1590)]⟩,
     ⟨(blockIndex 236), (blockIndex 260), mark236, mark260, template523, [
       (EN.Certificate.SharedKeys.v41655, maskMove782), (EN.Certificate.SharedKeys.v45508,
       maskMove1590)]⟩,
     ⟨(blockIndex 236), (blockIndex 261), mark236, mark261, template523, [
       (EN.Certificate.SharedKeys.v41660, maskMove782), (EN.Certificate.SharedKeys.v45510,
       maskMove1590)]⟩,
     ⟨(blockIndex 236), (blockIndex 281), mark236, mark281, template526, [
       (EN.Certificate.SharedKeys.v45801, maskMove806), (EN.Certificate.SharedKeys.v45934,
       maskMove1618)]⟩,
     ⟨(blockIndex 236), (blockIndex 283), mark236, mark283, template526, [
       (EN.Certificate.SharedKeys.v45800, maskMove806), (EN.Certificate.SharedKeys.v45940,
       maskMove1618)]⟩,
     ⟨(blockIndex 236), (blockIndex 284), mark236, mark284, template526, [
       (EN.Certificate.SharedKeys.v45804, maskMove806), (EN.Certificate.SharedKeys.v45944,
       maskMove1618)]⟩,
     ⟨(blockIndex 236), (blockIndex 285), mark236, mark285, template526, [
       (EN.Certificate.SharedKeys.v45784, maskMove806), (EN.Certificate.SharedKeys.v45943,
       maskMove1618)]⟩,
     ⟨(blockIndex 236), (blockIndex 286), mark236, mark286, template526, [
       (EN.Certificate.SharedKeys.v45787, maskMove807), (EN.Certificate.SharedKeys.v45911,
       maskMove1618)]⟩,
     ⟨(blockIndex 236), (blockIndex 289), mark236, mark289, template526, [
       (EN.Certificate.SharedKeys.v45777, maskMove806), (EN.Certificate.SharedKeys.v45900,
       maskMove1618)]⟩,
     ⟨(blockIndex 236), (blockIndex 290), mark236, mark290, template526, [
       (EN.Certificate.SharedKeys.v45796, maskMove807), (EN.Certificate.SharedKeys.v45920,
       maskMove1618)]⟩,
     ⟨(blockIndex 236), (blockIndex 291), mark236, mark291, template527, [
       (EN.Certificate.SharedKeys.v45862, maskMove812), (EN.Certificate.SharedKeys.v46018,
       maskMove1624)]⟩,
     ⟨(blockIndex 236), (blockIndex 293), mark236, mark293, template527, [
       (EN.Certificate.SharedKeys.v45868, maskMove812), (EN.Certificate.SharedKeys.v46024,
       maskMove1624)]⟩,
     ⟨(blockIndex 236), (blockIndex 294), mark236, mark294, template527, [
       (EN.Certificate.SharedKeys.v45818, maskMove812), (EN.Certificate.SharedKeys.v45963,
       maskMove1624)]⟩,
     ⟨(blockIndex 236), (blockIndex 295), mark236, mark295, template527, [
       (EN.Certificate.SharedKeys.v45872, maskMove812), (EN.Certificate.SharedKeys.v46028,
       maskMove1624)]⟩,
     ⟨(blockIndex 236), (blockIndex 296), mark236, mark296, template527, [
       (EN.Certificate.SharedKeys.v45871, maskMove812), (EN.Certificate.SharedKeys.v46027,
       maskMove1624)]⟩,
     ⟨(blockIndex 236), (blockIndex 297), mark236, mark297, template527, [
       (EN.Certificate.SharedKeys.v45839, maskMove812), (EN.Certificate.SharedKeys.v45995,
       maskMove1624)]⟩,
     ⟨(blockIndex 236), (blockIndex 300), mark236, mark300, template527, [
       (EN.Certificate.SharedKeys.v45828, maskMove812), (EN.Certificate.SharedKeys.v45984,
       maskMove1624)]⟩,
     ⟨(blockIndex 236), (blockIndex 301), mark236, mark301, template527, [
       (EN.Certificate.SharedKeys.v45848, maskMove812), (EN.Certificate.SharedKeys.v46004,
       maskMove1624)]⟩,
     ⟨(blockIndex 237), (blockIndex 237), mark237, mark237, template521, [
       (EN.Certificate.SharedKeys.v35514, maskMove777), (EN.Certificate.SharedKeys.v44977,
       maskMove1582)]⟩,
     ⟨(blockIndex 237), (blockIndex 238), mark237, mark238, template521, [
       (EN.Certificate.SharedKeys.v35520, maskMove777), (EN.Certificate.SharedKeys.v44982,
       maskMove1582)]⟩] (by checked_rfl)

end Representatives22752

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives22784


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0012

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0016

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 237), (blockIndex 239), mark237, mark239, template521, [
      (EN.Certificate.SharedKeys.v35515, maskMove777), (EN.Certificate.SharedKeys.v44979,
      maskMove1582)]⟩,
     ⟨(blockIndex 237), (blockIndex 241), mark237, mark241, template521, [
       (EN.Certificate.SharedKeys.v35517, maskMove777), (EN.Certificate.SharedKeys.v44981,
       maskMove1582)]⟩,
     ⟨(blockIndex 237), (blockIndex 242), mark237, mark242, template521, [
       (EN.Certificate.SharedKeys.v35519, maskMove777), (EN.Certificate.SharedKeys.v44985,
       maskMove1582)]⟩,
     ⟨(blockIndex 237), (blockIndex 243), mark237, mark243, template522, [
       (EN.Certificate.SharedKeys.v41230, maskMove780), (EN.Certificate.SharedKeys.v45408,
       maskMove1586)]⟩,
     ⟨(blockIndex 237), (blockIndex 244), mark237, mark244, template522, [
       (EN.Certificate.SharedKeys.v41244, maskMove780), (EN.Certificate.SharedKeys.v45409,
       maskMove1587)]⟩,
     ⟨(blockIndex 237), (blockIndex 245), mark237, mark245, template522, [
       (EN.Certificate.SharedKeys.v41237, maskMove780), (EN.Certificate.SharedKeys.v45410,
       maskMove1587)]⟩,
     ⟨(blockIndex 237), (blockIndex 246), mark237, mark246, template522, [
       (EN.Certificate.SharedKeys.v41246, maskMove780), (EN.Certificate.SharedKeys.v45419,
       maskMove1587)]⟩,
     ⟨(blockIndex 237), (blockIndex 247), mark237, mark247, template522, [
       (EN.Certificate.SharedKeys.v41192, maskMove780), (EN.Certificate.SharedKeys.v45417,
       maskMove1587)]⟩,
     ⟨(blockIndex 237), (blockIndex 248), mark237, mark248, template522, [
       (EN.Certificate.SharedKeys.v41245, maskMove780), (EN.Certificate.SharedKeys.v45413,
       maskMove1587)]⟩,
     ⟨(blockIndex 237), (blockIndex 249), mark237, mark249, template522, [
       (EN.Certificate.SharedKeys.v41222, maskMove780), (EN.Certificate.SharedKeys.v45418,
       maskMove1587)]⟩,
     ⟨(blockIndex 237), (blockIndex 250), mark237, mark250, template522, [
       (EN.Certificate.SharedKeys.v41203, maskMove780), (EN.Certificate.SharedKeys.v45412,
       maskMove1587)]⟩,
     ⟨(blockIndex 237), (blockIndex 251), mark237, mark251, template522, [
       (EN.Certificate.SharedKeys.v41247, maskMove780), (EN.Certificate.SharedKeys.v45414,
       maskMove1587)]⟩,
     ⟨(blockIndex 237), (blockIndex 252), mark237, mark252, template523, [
       (EN.Certificate.SharedKeys.v41640, maskMove782), (EN.Certificate.SharedKeys.v45471,
       maskMove1590)]⟩,
     ⟨(blockIndex 237), (blockIndex 253), mark237, mark253, template523, [
       (EN.Certificate.SharedKeys.v41674, maskMove782), (EN.Certificate.SharedKeys.v45472,
       maskMove1590)]⟩,
     ⟨(blockIndex 237), (blockIndex 254), mark237, mark254, template523, [
       (EN.Certificate.SharedKeys.v41652, maskMove782), (EN.Certificate.SharedKeys.v45473,
       maskMove1590)]⟩,
     ⟨(blockIndex 237), (blockIndex 255), mark237, mark255, template523, [
       (EN.Certificate.SharedKeys.v41663, maskMove782), (EN.Certificate.SharedKeys.v45457,
       maskMove1590)]⟩,
     ⟨(blockIndex 237), (blockIndex 256), mark237, mark256, template523, [
       (EN.Certificate.SharedKeys.v41680, maskMove782), (EN.Certificate.SharedKeys.v45482,
       maskMove1590)]⟩,
     ⟨(blockIndex 237), (blockIndex 257), mark237, mark257, template523, [
       (EN.Certificate.SharedKeys.v41675, maskMove782), (EN.Certificate.SharedKeys.v45480,
       maskMove1590)]⟩,
     ⟨(blockIndex 237), (blockIndex 258), mark237, mark258, template523, [
       (EN.Certificate.SharedKeys.v41679, maskMove782), (EN.Certificate.SharedKeys.v45476,
       maskMove1590)]⟩,
     ⟨(blockIndex 237), (blockIndex 259), mark237, mark259, template523, [
       (EN.Certificate.SharedKeys.v41678, maskMove782), (EN.Certificate.SharedKeys.v45481,
       maskMove1590)]⟩,
     ⟨(blockIndex 237), (blockIndex 260), mark237, mark260, template523, [
       (EN.Certificate.SharedKeys.v41676, maskMove782), (EN.Certificate.SharedKeys.v45475,
       maskMove1590)]⟩,
     ⟨(blockIndex 237), (blockIndex 261), mark237, mark261, template523, [
       (EN.Certificate.SharedKeys.v41681, maskMove782), (EN.Certificate.SharedKeys.v45477,
       maskMove1590)]⟩,
     ⟨(blockIndex 237), (blockIndex 281), mark237, mark281, template526, [
       (EN.Certificate.SharedKeys.v45801, maskMove807), (EN.Certificate.SharedKeys.v45926,
       maskMove1618)]⟩,
     ⟨(blockIndex 237), (blockIndex 283), mark237, mark283, template526, [
       (EN.Certificate.SharedKeys.v45802, maskMove807), (EN.Certificate.SharedKeys.v45927,
       maskMove1618)]⟩,
     ⟨(blockIndex 237), (blockIndex 284), mark237, mark284, template526, [
       (EN.Certificate.SharedKeys.v45804, maskMove807), (EN.Certificate.SharedKeys.v45931,
       maskMove1618)]⟩,
     ⟨(blockIndex 237), (blockIndex 285), mark237, mark285, template526, [
       (EN.Certificate.SharedKeys.v45787, maskMove806), (EN.Certificate.SharedKeys.v45930,
       maskMove1618)]⟩,
     ⟨(blockIndex 237), (blockIndex 286), mark237, mark286, template526, [
       (EN.Certificate.SharedKeys.v45784, maskMove807), (EN.Certificate.SharedKeys.v45908,
       maskMove1618)]⟩,
     ⟨(blockIndex 237), (blockIndex 289), mark237, mark289, template526, [
       (EN.Certificate.SharedKeys.v45777, maskMove807), (EN.Certificate.SharedKeys.v45898,
       maskMove1618)]⟩,
     ⟨(blockIndex 237), (blockIndex 290), mark237, mark290, template526, [
       (EN.Certificate.SharedKeys.v45794, maskMove807), (EN.Certificate.SharedKeys.v45918,
       maskMove1618)]⟩,
     ⟨(blockIndex 237), (blockIndex 291), mark237, mark291, template527, [
       (EN.Certificate.SharedKeys.v45854, maskMove812), (EN.Certificate.SharedKeys.v46010,
       maskMove1624)]⟩,
     ⟨(blockIndex 237), (blockIndex 293), mark237, mark293, template527, [
       (EN.Certificate.SharedKeys.v45855, maskMove812), (EN.Certificate.SharedKeys.v46011,
       maskMove1624)]⟩,
     ⟨(blockIndex 237), (blockIndex 294), mark237, mark294, template527, [
       (EN.Certificate.SharedKeys.v45816, maskMove812), (EN.Certificate.SharedKeys.v45961,
       maskMove1624)]⟩] (by checked_rfl)

end Representatives22784

namespace Representatives22816


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0012

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0016

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 237), (blockIndex 295), mark237, mark295, template527, [
      (EN.Certificate.SharedKeys.v45859, maskMove812), (EN.Certificate.SharedKeys.v46015,
      maskMove1624)]⟩,
     ⟨(blockIndex 237), (blockIndex 296), mark237, mark296, template527, [
       (EN.Certificate.SharedKeys.v45858, maskMove812), (EN.Certificate.SharedKeys.v46014,
       maskMove1624)]⟩,
     ⟨(blockIndex 237), (blockIndex 297), mark237, mark297, template527, [
       (EN.Certificate.SharedKeys.v45836, maskMove812), (EN.Certificate.SharedKeys.v45992,
       maskMove1624)]⟩,
     ⟨(blockIndex 237), (blockIndex 300), mark237, mark300, template527, [
       (EN.Certificate.SharedKeys.v45826, maskMove812), (EN.Certificate.SharedKeys.v45982,
       maskMove1624)]⟩,
     ⟨(blockIndex 237), (blockIndex 301), mark237, mark301, template527, [
       (EN.Certificate.SharedKeys.v45846, maskMove812), (EN.Certificate.SharedKeys.v46002,
       maskMove1624)]⟩,
     ⟨(blockIndex 238), (blockIndex 238), mark238, mark238, template521, [
       (EN.Certificate.SharedKeys.v35534, maskMove777), (EN.Certificate.SharedKeys.v45004,
       maskMove1582)]⟩,
     ⟨(blockIndex 238), (blockIndex 239), mark238, mark239, template521, [
       (EN.Certificate.SharedKeys.v35525, maskMove777), (EN.Certificate.SharedKeys.v44995,
       maskMove1582)]⟩,
     ⟨(blockIndex 238), (blockIndex 241), mark238, mark241, template521, [
       (EN.Certificate.SharedKeys.v35530, maskMove778), (EN.Certificate.SharedKeys.v45000,
       maskMove1583)]⟩,
     ⟨(blockIndex 238), (blockIndex 242), mark238, mark242, template521, [
       (EN.Certificate.SharedKeys.v35533, maskMove778), (EN.Certificate.SharedKeys.v45006,
       maskMove1583)]⟩,
     ⟨(blockIndex 238), (blockIndex 243), mark238, mark243, template522, [
       (EN.Certificate.SharedKeys.v41233, maskMove780), (EN.Certificate.SharedKeys.v45416,
       maskMove1586)]⟩,
     ⟨(blockIndex 238), (blockIndex 244), mark238, mark244, template522, [
       (EN.Certificate.SharedKeys.v41251, maskMove780), (EN.Certificate.SharedKeys.v45430,
       maskMove1587)]⟩,
     ⟨(blockIndex 238), (blockIndex 245), mark238, mark245, template522, [
       (EN.Certificate.SharedKeys.v41240, maskMove780), (EN.Certificate.SharedKeys.v45427,
       maskMove1586)]⟩,
     ⟨(blockIndex 238), (blockIndex 246), mark238, mark246, template522, [
       (EN.Certificate.SharedKeys.v41258, maskMove780), (EN.Certificate.SharedKeys.v45454,
       maskMove1586)]⟩,
     ⟨(blockIndex 238), (blockIndex 247), mark238, mark247, template522, [
       (EN.Certificate.SharedKeys.v41195, maskMove780), (EN.Certificate.SharedKeys.v45436,
       maskMove1586)]⟩,
     ⟨(blockIndex 238), (blockIndex 248), mark238, mark248, template522, [
       (EN.Certificate.SharedKeys.v41255, maskMove780), (EN.Certificate.SharedKeys.v45449,
       maskMove1587)]⟩,
     ⟨(blockIndex 238), (blockIndex 249), mark238, mark249, template522, [
       (EN.Certificate.SharedKeys.v41225, maskMove780), (EN.Certificate.SharedKeys.v45451,
       maskMove1586)]⟩,
     ⟨(blockIndex 238), (blockIndex 250), mark238, mark250, template522, [
       (EN.Certificate.SharedKeys.v41206, maskMove780), (EN.Certificate.SharedKeys.v45443,
       maskMove1586)]⟩,
     ⟨(blockIndex 238), (blockIndex 251), mark238, mark251, template522, [
       (EN.Certificate.SharedKeys.v41259, maskMove780), (EN.Certificate.SharedKeys.v45453,
       maskMove1587)]⟩,
     ⟨(blockIndex 238), (blockIndex 252), mark238, mark252, template523, [
       (EN.Certificate.SharedKeys.v41647, maskMove782), (EN.Certificate.SharedKeys.v45494,
       maskMove1590)]⟩,
     ⟨(blockIndex 238), (blockIndex 253), mark238, mark253, template523, [
       (EN.Certificate.SharedKeys.v41689, maskMove782), (EN.Certificate.SharedKeys.v45505,
       maskMove1590)]⟩,
     ⟨(blockIndex 238), (blockIndex 254), mark238, mark254, template523, [
       (EN.Certificate.SharedKeys.v41659, maskMove782), (EN.Certificate.SharedKeys.v45515,
       maskMove1590)]⟩,
     ⟨(blockIndex 238), (blockIndex 255), mark238, mark255, template523, [
       (EN.Certificate.SharedKeys.v41670, maskMove782), (EN.Certificate.SharedKeys.v45469,
       maskMove1590)]⟩,
     ⟨(blockIndex 238), (blockIndex 256), mark238, mark256, template523, [
       (EN.Certificate.SharedKeys.v41722, maskMove782), (EN.Certificate.SharedKeys.v45560,
       maskMove1590)]⟩,
     ⟨(blockIndex 238), (blockIndex 257), mark238, mark257, template523, [
       (EN.Certificate.SharedKeys.v41697, maskMove782), (EN.Certificate.SharedKeys.v45557,
       maskMove1590)]⟩,
     ⟨(blockIndex 238), (blockIndex 258), mark238, mark258, template523, [
       (EN.Certificate.SharedKeys.v41719, maskMove782), (EN.Certificate.SharedKeys.v45539,
       maskMove1590)]⟩,
     ⟨(blockIndex 238), (blockIndex 259), mark238, mark259, template523, [
       (EN.Certificate.SharedKeys.v41715, maskMove782), (EN.Certificate.SharedKeys.v45559,
       maskMove1590)]⟩,
     ⟨(blockIndex 238), (blockIndex 260), mark238, mark260, template523, [
       (EN.Certificate.SharedKeys.v41704, maskMove782), (EN.Certificate.SharedKeys.v45532,
       maskMove1590)]⟩,
     ⟨(blockIndex 238), (blockIndex 261), mark238, mark261, template523, [
       (EN.Certificate.SharedKeys.v41723, maskMove782), (EN.Certificate.SharedKeys.v45545,
       maskMove1590)]⟩,
     ⟨(blockIndex 238), (blockIndex 281), mark238, mark281, template526, [
       (EN.Certificate.SharedKeys.v45808, maskMove807), (EN.Certificate.SharedKeys.v45939,
       maskMove1618)]⟩,
     ⟨(blockIndex 238), (blockIndex 283), mark238, mark283, template526, [
       (EN.Certificate.SharedKeys.v45804, maskMove806), (EN.Certificate.SharedKeys.v45944,
       maskMove1618)]⟩,
     ⟨(blockIndex 238), (blockIndex 284), mark238, mark284, template526, [
       (EN.Certificate.SharedKeys.v45811, maskMove807), (EN.Certificate.SharedKeys.v45955,
       maskMove1618)]⟩,
     ⟨(blockIndex 238), (blockIndex 285), mark238, mark285, template526, [
       (EN.Certificate.SharedKeys.v45792, maskMove806), (EN.Certificate.SharedKeys.v45954,
       maskMove1618)]⟩] (by checked_rfl)

end Representatives22816

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives22848


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0012

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0016

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 238), (blockIndex 286), mark238, mark286, template526, [
      (EN.Certificate.SharedKeys.v45792, maskMove807), (EN.Certificate.SharedKeys.v45916,
      maskMove1618)]⟩,
     ⟨(blockIndex 238), (blockIndex 289), mark238, mark289, template526, [
       (EN.Certificate.SharedKeys.v45780, maskMove807), (EN.Certificate.SharedKeys.v45904,
       maskMove1618)]⟩,
     ⟨(blockIndex 238), (blockIndex 290), mark238, mark290, template526, [
       (EN.Certificate.SharedKeys.v45799, maskMove807), (EN.Certificate.SharedKeys.v45924,
       maskMove1618)]⟩,
     ⟨(blockIndex 238), (blockIndex 291), mark238, mark291, template527, [
       (EN.Certificate.SharedKeys.v45867, maskMove812), (EN.Certificate.SharedKeys.v46023,
       maskMove1624)]⟩,
     ⟨(blockIndex 238), (blockIndex 293), mark238, mark293, template527, [
       (EN.Certificate.SharedKeys.v45872, maskMove812), (EN.Certificate.SharedKeys.v46028,
       maskMove1624)]⟩,
     ⟨(blockIndex 238), (blockIndex 294), mark238, mark294, template527, [
       (EN.Certificate.SharedKeys.v45822, maskMove812), (EN.Certificate.SharedKeys.v45967,
       maskMove1624)]⟩,
     ⟨(blockIndex 238), (blockIndex 295), mark238, mark295, template527, [
       (EN.Certificate.SharedKeys.v45883, maskMove812), (EN.Certificate.SharedKeys.v46039,
       maskMove1624)]⟩,
     ⟨(blockIndex 238), (blockIndex 296), mark238, mark296, template527, [
       (EN.Certificate.SharedKeys.v45882, maskMove812), (EN.Certificate.SharedKeys.v46038,
       maskMove1624)]⟩,
     ⟨(blockIndex 238), (blockIndex 297), mark238, mark297, template527, [
       (EN.Certificate.SharedKeys.v45844, maskMove812), (EN.Certificate.SharedKeys.v46000,
       maskMove1624)]⟩,
     ⟨(blockIndex 238), (blockIndex 300), mark238, mark300, template527, [
       (EN.Certificate.SharedKeys.v45832, maskMove812), (EN.Certificate.SharedKeys.v45988,
       maskMove1624)]⟩,
     ⟨(blockIndex 238), (blockIndex 301), mark238, mark301, template527, [
       (EN.Certificate.SharedKeys.v45852, maskMove812), (EN.Certificate.SharedKeys.v46008,
       maskMove1624)]⟩,
     ⟨(blockIndex 239), (blockIndex 239), mark239, mark239, template521, [
       (EN.Certificate.SharedKeys.v35521, maskMove777), (EN.Certificate.SharedKeys.v44992,
       maskMove1582)]⟩,
     ⟨(blockIndex 239), (blockIndex 240), mark239, mark240, template521, [
       (EN.Certificate.SharedKeys.v35522, maskMove777), (EN.Certificate.SharedKeys.v44994,
       maskMove1582)]⟩,
     ⟨(blockIndex 239), (blockIndex 241), mark239, mark241, template521, [
       (EN.Certificate.SharedKeys.v35523, maskMove778), (EN.Certificate.SharedKeys.v44993,
       maskMove1583)]⟩,
     ⟨(blockIndex 239), (blockIndex 242), mark239, mark242, template521, [
       (EN.Certificate.SharedKeys.v35524, maskMove778), (EN.Certificate.SharedKeys.v44997,
       maskMove1583)]⟩,
     ⟨(blockIndex 239), (blockIndex 243), mark239, mark243, template522, [
       (EN.Certificate.SharedKeys.v41190, maskMove780), (EN.Certificate.SharedKeys.v45411,
       maskMove1586)]⟩,
     ⟨(blockIndex 239), (blockIndex 244), mark239, mark244, template522, [
       (EN.Certificate.SharedKeys.v41193, maskMove780), (EN.Certificate.SharedKeys.v45428,
       maskMove1587)]⟩,
     ⟨(blockIndex 239), (blockIndex 245), mark239, mark245, template522, [
       (EN.Certificate.SharedKeys.v41191, maskMove780), (EN.Certificate.SharedKeys.v45422,
       maskMove1586)]⟩,
     ⟨(blockIndex 239), (blockIndex 246), mark239, mark246, template522, [
       (EN.Certificate.SharedKeys.v41195, maskMove780), (EN.Certificate.SharedKeys.v45436,
       maskMove1586)]⟩,
     ⟨(blockIndex 239), (blockIndex 247), mark239, mark247, template522, [
       (EN.Certificate.SharedKeys.v41186, maskMove780), (EN.Certificate.SharedKeys.v45431,
       maskMove1586)]⟩,
     ⟨(blockIndex 239), (blockIndex 248), mark239, mark248, template522, [
       (EN.Certificate.SharedKeys.v41194, maskMove780), (EN.Certificate.SharedKeys.v45435,
       maskMove1586)]⟩,
     ⟨(blockIndex 239), (blockIndex 249), mark239, mark249, template522, [
       (EN.Certificate.SharedKeys.v41189, maskMove780), (EN.Certificate.SharedKeys.v45434,
       maskMove1586)]⟩,
     ⟨(blockIndex 239), (blockIndex 250), mark239, mark250, template522, [
       (EN.Certificate.SharedKeys.v41187, maskMove780), (EN.Certificate.SharedKeys.v45432,
       maskMove1586)]⟩,
     ⟨(blockIndex 239), (blockIndex 251), mark239, mark251, template522, [
       (EN.Certificate.SharedKeys.v41196, maskMove780), (EN.Certificate.SharedKeys.v45438,
       maskMove1586)]⟩,
     ⟨(blockIndex 239), (blockIndex 252), mark239, mark252, template523, [
       (EN.Certificate.SharedKeys.v41642, maskMove782), (EN.Certificate.SharedKeys.v45492,
       maskMove1590)]⟩,
     ⟨(blockIndex 239), (blockIndex 253), mark239, mark253, template523, [
       (EN.Certificate.SharedKeys.v41684, maskMove782), (EN.Certificate.SharedKeys.v45503,
       maskMove1590)]⟩,
     ⟨(blockIndex 239), (blockIndex 254), mark239, mark254, template523, [
       (EN.Certificate.SharedKeys.v41654, maskMove782), (EN.Certificate.SharedKeys.v45513,
       maskMove1590)]⟩,
     ⟨(blockIndex 239), (blockIndex 255), mark239, mark255, template523, [
       (EN.Certificate.SharedKeys.v41665, maskMove782), (EN.Certificate.SharedKeys.v45467,
       maskMove1590)]⟩,
     ⟨(blockIndex 239), (blockIndex 256), mark239, mark256, template523, [
       (EN.Certificate.SharedKeys.v41697, maskMove782), (EN.Certificate.SharedKeys.v45557,
       maskMove1590)]⟩,
     ⟨(blockIndex 239), (blockIndex 257), mark239, mark257, template523, [
       (EN.Certificate.SharedKeys.v41692, maskMove782), (EN.Certificate.SharedKeys.v45555,
       maskMove1590)]⟩,
     ⟨(blockIndex 239), (blockIndex 258), mark239, mark258, template523, [
       (EN.Certificate.SharedKeys.v41696, maskMove782), (EN.Certificate.SharedKeys.v45537,
       maskMove1590)]⟩,
     ⟨(blockIndex 239), (blockIndex 259), mark239, mark259, template523, [
       (EN.Certificate.SharedKeys.v41695, maskMove782), (EN.Certificate.SharedKeys.v45556,
       maskMove1590)]⟩] (by checked_rfl)

end Representatives22848

namespace Representatives22880


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0012

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0016

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 239), (blockIndex 260), mark239, mark260, template523, [
      (EN.Certificate.SharedKeys.v41693, maskMove782), (EN.Certificate.SharedKeys.v45530,
      maskMove1590)]⟩,
     ⟨(blockIndex 239), (blockIndex 261), mark239, mark261, template523, [
       (EN.Certificate.SharedKeys.v41698, maskMove782), (EN.Certificate.SharedKeys.v45543,
       maskMove1590)]⟩,
     ⟨(blockIndex 239), (blockIndex 262), mark239, mark262, template524, [
       (EN.Certificate.SharedKeys.v41223, maskMove789), (EN.Certificate.SharedKeys.v45429,
       maskMove1599)]⟩,
     ⟨(blockIndex 239), (blockIndex 263), mark239, mark263, template524, [
       (EN.Certificate.SharedKeys.v41220, maskMove789), (EN.Certificate.SharedKeys.v45414,
       maskMove1600)]⟩,
     ⟨(blockIndex 239), (blockIndex 264), mark239, mark264, template524, [
       (EN.Certificate.SharedKeys.v41221, maskMove789), (EN.Certificate.SharedKeys.v45425,
       maskMove1600)]⟩,
     ⟨(blockIndex 239), (blockIndex 265), mark239, mark265, template524, [
       (EN.Certificate.SharedKeys.v41225, maskMove789), (EN.Certificate.SharedKeys.v45451,
       maskMove1600)]⟩,
     ⟨(blockIndex 239), (blockIndex 266), mark239, mark266, template524, [
       (EN.Certificate.SharedKeys.v41219, maskMove789), (EN.Certificate.SharedKeys.v45450,
       maskMove1600)]⟩,
     ⟨(blockIndex 239), (blockIndex 267), mark239, mark267, template524, [
       (EN.Certificate.SharedKeys.v41189, maskMove789), (EN.Certificate.SharedKeys.v45434,
       maskMove1600)]⟩,
     ⟨(blockIndex 239), (blockIndex 268), mark239, mark268, template524, [
       (EN.Certificate.SharedKeys.v41224, maskMove789), (EN.Certificate.SharedKeys.v45448,
       maskMove1599)]⟩,
     ⟨(blockIndex 239), (blockIndex 269), mark239, mark269, template524, [
       (EN.Certificate.SharedKeys.v41200, maskMove789), (EN.Certificate.SharedKeys.v45442,
       maskMove1600)]⟩,
     ⟨(blockIndex 239), (blockIndex 270), mark239, mark270, template524, [
       (EN.Certificate.SharedKeys.v41226, maskMove789), (EN.Certificate.SharedKeys.v45452,
       maskMove1600)]⟩,
     ⟨(blockIndex 239), (blockIndex 271), mark239, mark271, template525, [
       (EN.Certificate.SharedKeys.v41687, maskMove791), (EN.Certificate.SharedKeys.v45504,
       maskMove1603)]⟩,
     ⟨(blockIndex 239), (blockIndex 272), mark239, mark272, template525, [
       (EN.Certificate.SharedKeys.v41645, maskMove791), (EN.Certificate.SharedKeys.v45493,
       maskMove1603)]⟩,
     ⟨(blockIndex 239), (blockIndex 273), mark239, mark273, template525, [
       (EN.Certificate.SharedKeys.v41657, maskMove791), (EN.Certificate.SharedKeys.v45514,
       maskMove1603)]⟩,
     ⟨(blockIndex 239), (blockIndex 274), mark239, mark274, template525, [
       (EN.Certificate.SharedKeys.v41668, maskMove791), (EN.Certificate.SharedKeys.v45468,
       maskMove1603)]⟩,
     ⟨(blockIndex 239), (blockIndex 275), mark239, mark275, template525, [
       (EN.Certificate.SharedKeys.v41715, maskMove791), (EN.Certificate.SharedKeys.v45559,
       maskMove1603)]⟩,
     ⟨(blockIndex 239), (blockIndex 276), mark239, mark276, template525, [
       (EN.Certificate.SharedKeys.v41713, maskMove791), (EN.Certificate.SharedKeys.v45558,
       maskMove1603)]⟩,
     ⟨(blockIndex 239), (blockIndex 277), mark239, mark277, template525, [
       (EN.Certificate.SharedKeys.v41695, maskMove791), (EN.Certificate.SharedKeys.v45556,
       maskMove1603)]⟩,
     ⟨(blockIndex 239), (blockIndex 278), mark239, mark278, template525, [
       (EN.Certificate.SharedKeys.v41714, maskMove791), (EN.Certificate.SharedKeys.v45538,
       maskMove1603)]⟩,
     ⟨(blockIndex 239), (blockIndex 279), mark239, mark279, template525, [
       (EN.Certificate.SharedKeys.v41702, maskMove791), (EN.Certificate.SharedKeys.v45531,
       maskMove1603)]⟩,
     ⟨(blockIndex 239), (blockIndex 280), mark239, mark280, template525, [
       (EN.Certificate.SharedKeys.v41716, maskMove791), (EN.Certificate.SharedKeys.v45544,
       maskMove1603)]⟩,
     ⟨(blockIndex 239), (blockIndex 281), mark239, mark281, template526, [
       (EN.Certificate.SharedKeys.v45785, maskMove806), (EN.Certificate.SharedKeys.v45937,
       maskMove1618)]⟩,
     ⟨(blockIndex 239), (blockIndex 282), mark239, mark282, template526, [
       (EN.Certificate.SharedKeys.v45786, maskMove806), (EN.Certificate.SharedKeys.v45938,
       maskMove1619)]⟩,
     ⟨(blockIndex 239), (blockIndex 283), mark239, mark283, template526, [
       (EN.Certificate.SharedKeys.v45784, maskMove806), (EN.Certificate.SharedKeys.v45943,
       maskMove1618)]⟩,
     ⟨(blockIndex 239), (blockIndex 284), mark239, mark284, template526, [
       (EN.Certificate.SharedKeys.v45792, maskMove806), (EN.Certificate.SharedKeys.v45954,
       maskMove1618)]⟩,
     ⟨(blockIndex 239), (blockIndex 285), mark239, mark285, template526, [
       (EN.Certificate.SharedKeys.v45781, maskMove806), (EN.Certificate.SharedKeys.v45952,
       maskMove1618)]⟩,
     ⟨(blockIndex 239), (blockIndex 286), mark239, mark286, template526, [
       (EN.Certificate.SharedKeys.v45790, maskMove807), (EN.Certificate.SharedKeys.v45914,
       maskMove1618)]⟩,
     ⟨(blockIndex 239), (blockIndex 287), mark239, mark287, template526, [
       (EN.Certificate.SharedKeys.v45782, maskMove806), (EN.Certificate.SharedKeys.v45953,
       maskMove1618)]⟩,
     ⟨(blockIndex 239), (blockIndex 288), mark239, mark288, template526, [
       (EN.Certificate.SharedKeys.v45791, maskMove809), (EN.Certificate.SharedKeys.v45915,
       maskMove1619)]⟩,
     ⟨(blockIndex 239), (blockIndex 289), mark239, mark289, template526, [
       (EN.Certificate.SharedKeys.v45775, maskMove806), (EN.Certificate.SharedKeys.v45903,
       maskMove1618)]⟩,
     ⟨(blockIndex 239), (blockIndex 290), mark239, mark290, template526, [
       (EN.Certificate.SharedKeys.v45788, maskMove806), (EN.Certificate.SharedKeys.v45923,
       maskMove1618)]⟩,
     ⟨(blockIndex 239), (blockIndex 291), mark239, mark291, template527, [
       (EN.Certificate.SharedKeys.v45865, maskMove812), (EN.Certificate.SharedKeys.v46021,
       maskMove1624)]⟩] (by checked_rfl)

end Representatives22880

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives22912


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0012

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0016

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 239), (blockIndex 292), mark239, mark292, template527, [
      (EN.Certificate.SharedKeys.v45866, maskMove813), (EN.Certificate.SharedKeys.v46022,
      maskMove1625)]⟩,
     ⟨(blockIndex 239), (blockIndex 293), mark239, mark293, template527, [
       (EN.Certificate.SharedKeys.v45871, maskMove812), (EN.Certificate.SharedKeys.v46027,
       maskMove1624)]⟩,
     ⟨(blockIndex 239), (blockIndex 294), mark239, mark294, template527, [
       (EN.Certificate.SharedKeys.v45821, maskMove812), (EN.Certificate.SharedKeys.v45966,
       maskMove1624)]⟩,
     ⟨(blockIndex 239), (blockIndex 295), mark239, mark295, template527, [
       (EN.Certificate.SharedKeys.v45882, maskMove812), (EN.Certificate.SharedKeys.v46038,
       maskMove1624)]⟩,
     ⟨(blockIndex 239), (blockIndex 296), mark239, mark296, template527, [
       (EN.Certificate.SharedKeys.v45880, maskMove812), (EN.Certificate.SharedKeys.v46036,
       maskMove1624)]⟩,
     ⟨(blockIndex 239), (blockIndex 297), mark239, mark297, template527, [
       (EN.Certificate.SharedKeys.v45842, maskMove812), (EN.Certificate.SharedKeys.v45998,
       maskMove1624)]⟩,
     ⟨(blockIndex 239), (blockIndex 298), mark239, mark298, template527, [
       (EN.Certificate.SharedKeys.v45881, maskMove812), (EN.Certificate.SharedKeys.v46037,
       maskMove1624)]⟩,
     ⟨(blockIndex 239), (blockIndex 299), mark239, mark299, template527, [
       (EN.Certificate.SharedKeys.v45843, maskMove813), (EN.Certificate.SharedKeys.v45999,
       maskMove1625)]⟩,
     ⟨(blockIndex 239), (blockIndex 300), mark239, mark300, template527, [
       (EN.Certificate.SharedKeys.v45831, maskMove812), (EN.Certificate.SharedKeys.v45987,
       maskMove1624)]⟩,
     ⟨(blockIndex 239), (blockIndex 301), mark239, mark301, template527, [
       (EN.Certificate.SharedKeys.v45851, maskMove812), (EN.Certificate.SharedKeys.v46007,
       maskMove1624)]⟩,
     ⟨(blockIndex 241), (blockIndex 241), mark241, mark241, template521, [
       (EN.Certificate.SharedKeys.v35527, maskMove777), (EN.Certificate.SharedKeys.v44999,
       maskMove1582)]⟩,
     ⟨(blockIndex 241), (blockIndex 242), mark241, mark242, template521, [
       (EN.Certificate.SharedKeys.v35529, maskMove777), (EN.Certificate.SharedKeys.v45003,
       maskMove1582)]⟩,
     ⟨(blockIndex 241), (blockIndex 243), mark241, mark243, template522, [
       (EN.Certificate.SharedKeys.v41211, maskMove780), (EN.Certificate.SharedKeys.v45413,
       maskMove1586)]⟩,
     ⟨(blockIndex 241), (blockIndex 244), mark241, mark244, template522, [
       (EN.Certificate.SharedKeys.v41214, maskMove780), (EN.Certificate.SharedKeys.v45426,
       maskMove1587)]⟩,
     ⟨(blockIndex 241), (blockIndex 245), mark241, mark245, template522, [
       (EN.Certificate.SharedKeys.v41212, maskMove780), (EN.Certificate.SharedKeys.v45424,
       maskMove1586)]⟩,
     ⟨(blockIndex 241), (blockIndex 246), mark241, mark246, template522, [
       (EN.Certificate.SharedKeys.v41216, maskMove780), (EN.Certificate.SharedKeys.v45447,
       maskMove1586)]⟩,
     ⟨(blockIndex 241), (blockIndex 247), mark241, mark247, template522, [
       (EN.Certificate.SharedKeys.v41188, maskMove780), (EN.Certificate.SharedKeys.v45433,
       maskMove1586)]⟩,
     ⟨(blockIndex 241), (blockIndex 248), mark241, mark248, template522, [
       (EN.Certificate.SharedKeys.v41215, maskMove780), (EN.Certificate.SharedKeys.v45446,
       maskMove1586)]⟩,
     ⟨(blockIndex 241), (blockIndex 249), mark241, mark249, template522, [
       (EN.Certificate.SharedKeys.v41210, maskMove780), (EN.Certificate.SharedKeys.v45445,
       maskMove1586)]⟩,
     ⟨(blockIndex 241), (blockIndex 250), mark241, mark250, template522, [
       (EN.Certificate.SharedKeys.v41199, maskMove780), (EN.Certificate.SharedKeys.v45441,
       maskMove1586)]⟩,
     ⟨(blockIndex 241), (blockIndex 251), mark241, mark251, template522, [
       (EN.Certificate.SharedKeys.v41217, maskMove780), (EN.Certificate.SharedKeys.v45448,
       maskMove1586)]⟩,
     ⟨(blockIndex 241), (blockIndex 252), mark241, mark252, template523, [
       (EN.Certificate.SharedKeys.v41644, maskMove782), (EN.Certificate.SharedKeys.v45490,
       maskMove1590)]⟩,
     ⟨(blockIndex 241), (blockIndex 253), mark241, mark253, template523, [
       (EN.Certificate.SharedKeys.v41686, maskMove782), (EN.Certificate.SharedKeys.v45501,
       maskMove1590)]⟩,
     ⟨(blockIndex 241), (blockIndex 254), mark241, mark254, template523, [
       (EN.Certificate.SharedKeys.v41656, maskMove782), (EN.Certificate.SharedKeys.v45511,
       maskMove1590)]⟩,
     ⟨(blockIndex 241), (blockIndex 255), mark241, mark255, template523, [
       (EN.Certificate.SharedKeys.v41667, maskMove782), (EN.Certificate.SharedKeys.v45465,
       maskMove1590)]⟩,
     ⟨(blockIndex 241), (blockIndex 256), mark241, mark256, template523, [
       (EN.Certificate.SharedKeys.v41710, maskMove782), (EN.Certificate.SharedKeys.v45550,
       maskMove1590)]⟩,
     ⟨(blockIndex 241), (blockIndex 257), mark241, mark257, template523, [
       (EN.Certificate.SharedKeys.v41694, maskMove782), (EN.Certificate.SharedKeys.v45548,
       maskMove1590)]⟩,
     ⟨(blockIndex 241), (blockIndex 258), mark241, mark258, template523, [
       (EN.Certificate.SharedKeys.v41709, maskMove782), (EN.Certificate.SharedKeys.v45535,
       maskMove1590)]⟩,
     ⟨(blockIndex 241), (blockIndex 259), mark241, mark259, template523, [
       (EN.Certificate.SharedKeys.v41708, maskMove782), (EN.Certificate.SharedKeys.v45549,
       maskMove1590)]⟩,
     ⟨(blockIndex 241), (blockIndex 260), mark241, mark260, template523, [
       (EN.Certificate.SharedKeys.v41701, maskMove782), (EN.Certificate.SharedKeys.v45528,
       maskMove1590)]⟩,
     ⟨(blockIndex 241), (blockIndex 261), mark241, mark261, template523, [
       (EN.Certificate.SharedKeys.v41711, maskMove782), (EN.Certificate.SharedKeys.v45541,
       maskMove1590)]⟩,
     ⟨(blockIndex 241), (blockIndex 281), mark241, mark281, template526, [
       (EN.Certificate.SharedKeys.v45795, maskMove806), (EN.Certificate.SharedKeys.v45935,
       maskMove1618)]⟩] (by checked_rfl)

end Representatives22912

namespace Representatives22944


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0012

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0016

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 241), (blockIndex 283), mark241, mark283, template526, [
      (EN.Certificate.SharedKeys.v45794, maskMove806), (EN.Certificate.SharedKeys.v45941,
      maskMove1618)]⟩,
     ⟨(blockIndex 241), (blockIndex 284), mark241, mark284, template526, [
       (EN.Certificate.SharedKeys.v45799, maskMove806), (EN.Certificate.SharedKeys.v45948,
       maskMove1618)]⟩,
     ⟨(blockIndex 241), (blockIndex 285), mark241, mark285, template526, [
       (EN.Certificate.SharedKeys.v45783, maskMove806), (EN.Certificate.SharedKeys.v45947,
       maskMove1618)]⟩,
     ⟨(blockIndex 241), (blockIndex 286), mark241, mark286, template526, [
       (EN.Certificate.SharedKeys.v45788, maskMove807), (EN.Certificate.SharedKeys.v45912,
       maskMove1618)]⟩,
     ⟨(blockIndex 241), (blockIndex 289), mark241, mark289, template526, [
       (EN.Certificate.SharedKeys.v45776, maskMove806), (EN.Certificate.SharedKeys.v45901,
       maskMove1618)]⟩,
     ⟨(blockIndex 241), (blockIndex 290), mark241, mark290, template526, [
       (EN.Certificate.SharedKeys.v45797, maskMove807), (EN.Certificate.SharedKeys.v45921,
       maskMove1618)]⟩,
     ⟨(blockIndex 241), (blockIndex 291), mark241, mark291, template527, [
       (EN.Certificate.SharedKeys.v45863, maskMove812), (EN.Certificate.SharedKeys.v46019,
       maskMove1624)]⟩,
     ⟨(blockIndex 241), (blockIndex 293), mark241, mark293, template527, [
       (EN.Certificate.SharedKeys.v45869, maskMove812), (EN.Certificate.SharedKeys.v46025,
       maskMove1624)]⟩,
     ⟨(blockIndex 241), (blockIndex 294), mark241, mark294, template527, [
       (EN.Certificate.SharedKeys.v45819, maskMove812), (EN.Certificate.SharedKeys.v45964,
       maskMove1624)]⟩,
     ⟨(blockIndex 241), (blockIndex 295), mark241, mark295, template527, [
       (EN.Certificate.SharedKeys.v45876, maskMove812), (EN.Certificate.SharedKeys.v46032,
       maskMove1624)]⟩,
     ⟨(blockIndex 241), (blockIndex 296), mark241, mark296, template527, [
       (EN.Certificate.SharedKeys.v45875, maskMove812), (EN.Certificate.SharedKeys.v46031,
       maskMove1624)]⟩,
     ⟨(blockIndex 241), (blockIndex 297), mark241, mark297, template527, [
       (EN.Certificate.SharedKeys.v45840, maskMove812), (EN.Certificate.SharedKeys.v45996,
       maskMove1624)]⟩,
     ⟨(blockIndex 241), (blockIndex 300), mark241, mark300, template527, [
       (EN.Certificate.SharedKeys.v45829, maskMove812), (EN.Certificate.SharedKeys.v45985,
       maskMove1624)]⟩,
     ⟨(blockIndex 241), (blockIndex 301), mark241, mark301, template527, [
       (EN.Certificate.SharedKeys.v45849, maskMove812), (EN.Certificate.SharedKeys.v46005,
       maskMove1624)]⟩,
     ⟨(blockIndex 242), (blockIndex 242), mark242, mark242, template521, [
       (EN.Certificate.SharedKeys.v35532, maskMove777), (EN.Certificate.SharedKeys.v45010,
       maskMove1582)]⟩,
     ⟨(blockIndex 242), (blockIndex 243), mark242, mark243, template522, [
       (EN.Certificate.SharedKeys.v41235, maskMove780), (EN.Certificate.SharedKeys.v45419,
       maskMove1586)]⟩,
     ⟨(blockIndex 242), (blockIndex 244), mark242, mark244, template522, [
       (EN.Certificate.SharedKeys.v41253, maskMove780), (EN.Certificate.SharedKeys.v45427,
       maskMove1587)]⟩,
     ⟨(blockIndex 242), (blockIndex 245), mark242, mark245, template522, [
       (EN.Certificate.SharedKeys.v41242, maskMove780), (EN.Certificate.SharedKeys.v45430,
       maskMove1586)]⟩,
     ⟨(blockIndex 242), (blockIndex 246), mark242, mark246, template522, [
       (EN.Certificate.SharedKeys.v41260, maskMove780), (EN.Certificate.SharedKeys.v45455,
       maskMove1586)]⟩,
     ⟨(blockIndex 242), (blockIndex 247), mark242, mark247, template522, [
       (EN.Certificate.SharedKeys.v41197, maskMove780), (EN.Certificate.SharedKeys.v45439,
       maskMove1586)]⟩,
     ⟨(blockIndex 242), (blockIndex 248), mark242, mark248, template522, [
       (EN.Certificate.SharedKeys.v41257, maskMove780), (EN.Certificate.SharedKeys.v45447,
       maskMove1587)]⟩,
     ⟨(blockIndex 242), (blockIndex 249), mark242, mark249, template522, [
       (EN.Certificate.SharedKeys.v41227, maskMove780), (EN.Certificate.SharedKeys.v45453,
       maskMove1586)]⟩,
     ⟨(blockIndex 242), (blockIndex 250), mark242, mark250, template522, [
       (EN.Certificate.SharedKeys.v41208, maskMove780), (EN.Certificate.SharedKeys.v45443,
       maskMove1587)]⟩,
     ⟨(blockIndex 242), (blockIndex 251), mark242, mark251, template522, [
       (EN.Certificate.SharedKeys.v41262, maskMove780), (EN.Certificate.SharedKeys.v45451,
       maskMove1587)]⟩,
     ⟨(blockIndex 242), (blockIndex 252), mark242, mark252, template523, [
       (EN.Certificate.SharedKeys.v41649, maskMove782), (EN.Certificate.SharedKeys.v45491,
       maskMove1590)]⟩,
     ⟨(blockIndex 242), (blockIndex 253), mark242, mark253, template523, [
       (EN.Certificate.SharedKeys.v41691, maskMove782), (EN.Certificate.SharedKeys.v45502,
       maskMove1590)]⟩,
     ⟨(blockIndex 242), (blockIndex 254), mark242, mark254, template523, [
       (EN.Certificate.SharedKeys.v41661, maskMove782), (EN.Certificate.SharedKeys.v45512,
       maskMove1590)]⟩,
     ⟨(blockIndex 242), (blockIndex 255), mark242, mark255, template523, [
       (EN.Certificate.SharedKeys.v41672, maskMove782), (EN.Certificate.SharedKeys.v45466,
       maskMove1590)]⟩,
     ⟨(blockIndex 242), (blockIndex 256), mark242, mark256, template523, [
       (EN.Certificate.SharedKeys.v41724, maskMove782), (EN.Certificate.SharedKeys.v45554,
       maskMove1590)]⟩,
     ⟨(blockIndex 242), (blockIndex 257), mark242, mark257, template523, [
       (EN.Certificate.SharedKeys.v41699, maskMove782), (EN.Certificate.SharedKeys.v45552,
       maskMove1590)]⟩,
     ⟨(blockIndex 242), (blockIndex 258), mark242, mark258, template523, [
       (EN.Certificate.SharedKeys.v41721, maskMove782), (EN.Certificate.SharedKeys.v45536,
       maskMove1590)]⟩,
     ⟨(blockIndex 242), (blockIndex 259), mark242, mark259, template523, [
       (EN.Certificate.SharedKeys.v41717, maskMove782), (EN.Certificate.SharedKeys.v45553,
       maskMove1590)]⟩] (by checked_rfl)

end Representatives22944

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives22976


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0012

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0016

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 242), (blockIndex 260), mark242, mark260, template523, [
      (EN.Certificate.SharedKeys.v41706, maskMove782), (EN.Certificate.SharedKeys.v45529,
      maskMove1590)]⟩,
     ⟨(blockIndex 242), (blockIndex 261), mark242, mark261, template523, [
       (EN.Certificate.SharedKeys.v41726, maskMove782), (EN.Certificate.SharedKeys.v45542,
       maskMove1590)]⟩,
     ⟨(blockIndex 242), (blockIndex 281), mark242, mark281, template526, [
       (EN.Certificate.SharedKeys.v45807, maskMove807), (EN.Certificate.SharedKeys.v45936,
       maskMove1618)]⟩,
     ⟨(blockIndex 242), (blockIndex 283), mark242, mark283, template526, [
       (EN.Certificate.SharedKeys.v45803, maskMove806), (EN.Certificate.SharedKeys.v45942,
       maskMove1618)]⟩,
     ⟨(blockIndex 242), (blockIndex 284), mark242, mark284, template526, [
       (EN.Certificate.SharedKeys.v45810, maskMove807), (EN.Certificate.SharedKeys.v45951,
       maskMove1618)]⟩,
     ⟨(blockIndex 242), (blockIndex 285), mark242, mark285, template526, [
       (EN.Certificate.SharedKeys.v45789, maskMove806), (EN.Certificate.SharedKeys.v45950,
       maskMove1618)]⟩,
     ⟨(blockIndex 242), (blockIndex 286), mark242, mark286, template526, [
       (EN.Certificate.SharedKeys.v45789, maskMove807), (EN.Certificate.SharedKeys.v45913,
       maskMove1618)]⟩,
     ⟨(blockIndex 242), (blockIndex 289), mark242, mark289, template526, [
       (EN.Certificate.SharedKeys.v45779, maskMove807), (EN.Certificate.SharedKeys.v45902,
       maskMove1618)]⟩,
     ⟨(blockIndex 242), (blockIndex 290), mark242, mark290, template526, [
       (EN.Certificate.SharedKeys.v45798, maskMove807), (EN.Certificate.SharedKeys.v45922,
       maskMove1618)]⟩,
     ⟨(blockIndex 242), (blockIndex 291), mark242, mark291, template527, [
       (EN.Certificate.SharedKeys.v45864, maskMove812), (EN.Certificate.SharedKeys.v46020,
       maskMove1624)]⟩,
     ⟨(blockIndex 242), (blockIndex 293), mark242, mark293, template527, [
       (EN.Certificate.SharedKeys.v45870, maskMove812), (EN.Certificate.SharedKeys.v46026,
       maskMove1624)]⟩,
     ⟨(blockIndex 242), (blockIndex 294), mark242, mark294, template527, [
       (EN.Certificate.SharedKeys.v45820, maskMove812), (EN.Certificate.SharedKeys.v45965,
       maskMove1624)]⟩,
     ⟨(blockIndex 242), (blockIndex 295), mark242, mark295, template527, [
       (EN.Certificate.SharedKeys.v45879, maskMove812), (EN.Certificate.SharedKeys.v46035,
       maskMove1624)]⟩,
     ⟨(blockIndex 242), (blockIndex 296), mark242, mark296, template527, [
       (EN.Certificate.SharedKeys.v45878, maskMove812), (EN.Certificate.SharedKeys.v46034,
       maskMove1624)]⟩,
     ⟨(blockIndex 242), (blockIndex 297), mark242, mark297, template527, [
       (EN.Certificate.SharedKeys.v45841, maskMove812), (EN.Certificate.SharedKeys.v45997,
       maskMove1624)]⟩,
     ⟨(blockIndex 242), (blockIndex 300), mark242, mark300, template527, [
       (EN.Certificate.SharedKeys.v45830, maskMove812), (EN.Certificate.SharedKeys.v45986,
       maskMove1624)]⟩,
     ⟨(blockIndex 242), (blockIndex 301), mark242, mark301, template527, [
       (EN.Certificate.SharedKeys.v45850, maskMove812), (EN.Certificate.SharedKeys.v46006,
       maskMove1624)]⟩,
     ⟨(blockIndex 243), (blockIndex 243), mark243, mark243, template528, [
       (EN.Certificate.SharedKeys.v36174, maskMove783), (EN.Certificate.SharedKeys.v45635,
       maskMove1591)]⟩,
     ⟨(blockIndex 243), (blockIndex 244), mark243, mark244, template528, [
       (EN.Certificate.SharedKeys.v36181, maskMove783), (EN.Certificate.SharedKeys.v45641,
       maskMove1591)]⟩,
     ⟨(blockIndex 243), (blockIndex 245), mark243, mark245, template528, [
       (EN.Certificate.SharedKeys.v36179, maskMove783), (EN.Certificate.SharedKeys.v45640,
       maskMove1591)]⟩,
     ⟨(blockIndex 243), (blockIndex 246), mark243, mark246, template528, [
       (EN.Certificate.SharedKeys.v36175, maskMove783), (EN.Certificate.SharedKeys.v45637,
       maskMove1591)]⟩,
     ⟨(blockIndex 243), (blockIndex 247), mark243, mark247, template528, [
       (EN.Certificate.SharedKeys.v36166, maskMove783), (EN.Certificate.SharedKeys.v45626,
       maskMove1591)]⟩,
     ⟨(blockIndex 243), (blockIndex 248), mark243, mark248, template528, [
       (EN.Certificate.SharedKeys.v36176, maskMove784), (EN.Certificate.SharedKeys.v45636,
       maskMove1592)]⟩,
     ⟨(blockIndex 243), (blockIndex 249), mark243, mark249, template528, [
       (EN.Certificate.SharedKeys.v36177, maskMove783), (EN.Certificate.SharedKeys.v45639,
       maskMove1591)]⟩,
     ⟨(blockIndex 243), (blockIndex 250), mark243, mark250, template528, [
       (EN.Certificate.SharedKeys.v36178, maskMove784), (EN.Certificate.SharedKeys.v45638,
       maskMove1592)]⟩,
     ⟨(blockIndex 243), (blockIndex 251), mark243, mark251, template528, [
       (EN.Certificate.SharedKeys.v36180, maskMove784), (EN.Certificate.SharedKeys.v45642,
       maskMove1592)]⟩,
     ⟨(blockIndex 243), (blockIndex 252), mark243, mark252, template529, [
       (EN.Certificate.SharedKeys.v42145, maskMove785), (EN.Certificate.SharedKeys.v46199,
       maskMove1593)]⟩,
     ⟨(blockIndex 243), (blockIndex 253), mark243, mark253, template529, [
       (EN.Certificate.SharedKeys.v42154, maskMove785), (EN.Certificate.SharedKeys.v46202,
       maskMove1593)]⟩,
     ⟨(blockIndex 243), (blockIndex 254), mark243, mark254, template529, [
       (EN.Certificate.SharedKeys.v42152, maskMove785), (EN.Certificate.SharedKeys.v46201,
       maskMove1593)]⟩,
     ⟨(blockIndex 243), (blockIndex 255), mark243, mark255, template529, [
       (EN.Certificate.SharedKeys.v42153, maskMove785), (EN.Certificate.SharedKeys.v46200,
       maskMove1593)]⟩,
     ⟨(blockIndex 243), (blockIndex 256), mark243, mark256, template529, [
       (EN.Certificate.SharedKeys.v42148, maskMove785), (EN.Certificate.SharedKeys.v46206,
       maskMove1593)]⟩,
     ⟨(blockIndex 243), (blockIndex 257), mark243, mark257, template529, [
       (EN.Certificate.SharedKeys.v42133, maskMove785), (EN.Certificate.SharedKeys.v46203,
       maskMove1593)]⟩] (by checked_rfl)

end Representatives22976

namespace Representatives23008


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0012

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0016

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 243), (blockIndex 258), mark243, mark258, template529, [
      (EN.Certificate.SharedKeys.v42146, maskMove785), (EN.Certificate.SharedKeys.v46204,
      maskMove1593)]⟩,
     ⟨(blockIndex 243), (blockIndex 259), mark243, mark259, template529, [
       (EN.Certificate.SharedKeys.v42151, maskMove785), (EN.Certificate.SharedKeys.v46209,
       maskMove1593)]⟩,
     ⟨(blockIndex 243), (blockIndex 260), mark243, mark260, template529, [
       (EN.Certificate.SharedKeys.v42149, maskMove785), (EN.Certificate.SharedKeys.v46207,
       maskMove1593)]⟩,
     ⟨(blockIndex 243), (blockIndex 261), mark243, mark261, template529, [
       (EN.Certificate.SharedKeys.v42155, maskMove785), (EN.Certificate.SharedKeys.v46211,
       maskMove1593)]⟩,
     ⟨(blockIndex 243), (blockIndex 262), mark243, mark262, template530, [
       (EN.Certificate.SharedKeys.v41919, maskMove794), (EN.Certificate.SharedKeys.v46388,
       maskMove1606)]⟩,
     ⟨(blockIndex 243), (blockIndex 263), mark243, mark263, template530, [
       (EN.Certificate.SharedKeys.v41923, maskMove794), (EN.Certificate.SharedKeys.v46389,
       maskMove1607)]⟩,
     ⟨(blockIndex 243), (blockIndex 264), mark243, mark264, template530, [
       (EN.Certificate.SharedKeys.v41912, maskMove792), (EN.Certificate.SharedKeys.v46392,
       maskMove1606)]⟩,
     ⟨(blockIndex 243), (blockIndex 265), mark243, mark265, template530, [
       (EN.Certificate.SharedKeys.v41917, maskMove796), (EN.Certificate.SharedKeys.v46367,
       maskMove1606)]⟩,
     ⟨(blockIndex 243), (blockIndex 266), mark243, mark266, template530, [
       (EN.Certificate.SharedKeys.v41916, maskMove794), (EN.Certificate.SharedKeys.v46380,
       maskMove1606)]⟩,
     ⟨(blockIndex 243), (blockIndex 267), mark243, mark267, template530, [
       (EN.Certificate.SharedKeys.v41918, maskMove793), (EN.Certificate.SharedKeys.v46382,
       maskMove1607)]⟩,
     ⟨(blockIndex 243), (blockIndex 268), mark243, mark268, template530, [
       (EN.Certificate.SharedKeys.v41922, maskMove797), (EN.Certificate.SharedKeys.v46377,
       maskMove1607)]⟩,
     ⟨(blockIndex 243), (blockIndex 269), mark243, mark269, template530, [
       (EN.Certificate.SharedKeys.v41921, maskMove794), (EN.Certificate.SharedKeys.v46383,
       maskMove1604)]⟩,
     ⟨(blockIndex 243), (blockIndex 270), mark243, mark270, template530, [
       (EN.Certificate.SharedKeys.v41910, maskMove794), (EN.Certificate.SharedKeys.v46390,
       maskMove1606)]⟩,
     ⟨(blockIndex 243), (blockIndex 271), mark243, mark271, template531, [
       (EN.Certificate.SharedKeys.v46372, maskMove801), (EN.Certificate.SharedKeys.v46426,
       maskMove1608)]⟩,
     ⟨(blockIndex 243), (blockIndex 272), mark243, mark272, template531, [
       (EN.Certificate.SharedKeys.v46373, maskMove798), (EN.Certificate.SharedKeys.v46427,
       maskMove1608)]⟩,
     ⟨(blockIndex 243), (blockIndex 273), mark243, mark273, template531, [
       (EN.Certificate.SharedKeys.v46374, maskMove798), (EN.Certificate.SharedKeys.v46428,
       maskMove1608)]⟩,
     ⟨(blockIndex 243), (blockIndex 274), mark243, mark274, template531, [
       (EN.Certificate.SharedKeys.v46365, maskMove798), (EN.Certificate.SharedKeys.v46399,
       maskMove1608)]⟩,
     ⟨(blockIndex 243), (blockIndex 275), mark243, mark275, template531, [
       (EN.Certificate.SharedKeys.v46373, maskMove801), (EN.Certificate.SharedKeys.v46433,
       maskMove1608)]⟩,
     ⟨(blockIndex 243), (blockIndex 276), mark243, mark276, template531, [
       (EN.Certificate.SharedKeys.v46365, maskMove801), (EN.Certificate.SharedKeys.v46432,
       maskMove1608)]⟩,
     ⟨(blockIndex 243), (blockIndex 277), mark243, mark277, template531, [
       (EN.Certificate.SharedKeys.v46376, maskMove801), (EN.Certificate.SharedKeys.v46434,
       maskMove1608)]⟩,
     ⟨(blockIndex 243), (blockIndex 278), mark243, mark278, template531, [
       (EN.Certificate.SharedKeys.v46376, maskMove798), (EN.Certificate.SharedKeys.v46414,
       maskMove1609)]⟩,
     ⟨(blockIndex 243), (blockIndex 279), mark243, mark279, template531, [
       (EN.Certificate.SharedKeys.v46375, maskMove800), (EN.Certificate.SharedKeys.v46411,
       maskMove1608)]⟩,
     ⟨(blockIndex 243), (blockIndex 280), mark243, mark280, template531, [
       (EN.Certificate.SharedKeys.v46377, maskMove798), (EN.Certificate.SharedKeys.v46421,
       maskMove1608)]⟩,
     ⟨(blockIndex 243), (blockIndex 281), mark243, mark281, template532, [
       (EN.Certificate.SharedKeys.v42243, maskMove814), (EN.Certificate.SharedKeys.v46492,
       maskMove1627)]⟩,
     ⟨(blockIndex 243), (blockIndex 282), mark243, mark282, template532, [
       (EN.Certificate.SharedKeys.v42252, maskMove814), (EN.Certificate.SharedKeys.v46494,
       maskMove1627)]⟩,
     ⟨(blockIndex 243), (blockIndex 283), mark243, mark283, template532, [
       (EN.Certificate.SharedKeys.v42246, maskMove814), (EN.Certificate.SharedKeys.v46497,
       maskMove1627)]⟩,
     ⟨(blockIndex 243), (blockIndex 284), mark243, mark284, template532, [
       (EN.Certificate.SharedKeys.v42227, maskMove815), (EN.Certificate.SharedKeys.v46455,
       maskMove1627)]⟩,
     ⟨(blockIndex 243), (blockIndex 285), mark243, mark285, template532, [
       (EN.Certificate.SharedKeys.v42226, maskMove814), (EN.Certificate.SharedKeys.v46484,
       maskMove1627)]⟩,
     ⟨(blockIndex 243), (blockIndex 286), mark243, mark286, template532, [
       (EN.Certificate.SharedKeys.v42237, maskMove814), (EN.Certificate.SharedKeys.v46468,
       maskMove1627)]⟩,
     ⟨(blockIndex 243), (blockIndex 287), mark243, mark287, template532, [
       (EN.Certificate.SharedKeys.v42248, maskMove814), (EN.Certificate.SharedKeys.v46493,
       maskMove1627)]⟩,
     ⟨(blockIndex 243), (blockIndex 288), mark243, mark288, template532, [
       (EN.Certificate.SharedKeys.v42251, maskMove814), (EN.Certificate.SharedKeys.v46478,
       maskMove1626)]⟩,
     ⟨(blockIndex 243), (blockIndex 289), mark243, mark289, template532, [
       (EN.Certificate.SharedKeys.v42249, maskMove814), (EN.Certificate.SharedKeys.v46487,
       maskMove1626)]⟩] (by checked_rfl)

end Representatives23008

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives2304


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0002

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 14), (blockIndex 104), mark14, mark104, template86, [
      (EN.Certificate.SharedKeys.v17814, maskMove139), (EN.Certificate.SharedKeys.v22993,
      maskMove872)]⟩,
     ⟨(blockIndex 14), (blockIndex 105), mark14, mark105, template86, [
       (EN.Certificate.SharedKeys.v17815, maskMove139), (EN.Certificate.SharedKeys.v23008,
       maskMove872)]⟩,
     ⟨(blockIndex 14), (blockIndex 106), mark14, mark106, template86, [
       (EN.Certificate.SharedKeys.v17816, maskMove139), (EN.Certificate.SharedKeys.v22998,
       maskMove872)]⟩,
     ⟨(blockIndex 14), (blockIndex 107), mark14, mark107, template87, [
       (EN.Certificate.SharedKeys.v17871, maskMove141), (EN.Certificate.SharedKeys.v23029,
       maskMove873)]⟩,
     ⟨(blockIndex 14), (blockIndex 108), mark14, mark108, template87, [
       (EN.Certificate.SharedKeys.v17877, maskMove141), (EN.Certificate.SharedKeys.v23038,
       maskMove873)]⟩,
     ⟨(blockIndex 14), (blockIndex 109), mark14, mark109, template87, [
       (EN.Certificate.SharedKeys.v17884, maskMove141), (EN.Certificate.SharedKeys.v23053,
       maskMove873)]⟩,
     ⟨(blockIndex 14), (blockIndex 110), mark14, mark110, template87, [
       (EN.Certificate.SharedKeys.v17878, maskMove143), (EN.Certificate.SharedKeys.v23019,
       maskMove873)]⟩,
     ⟨(blockIndex 14), (blockIndex 111), mark14, mark111, template87, [
       (EN.Certificate.SharedKeys.v17889, maskMove141), (EN.Certificate.SharedKeys.v23073,
       maskMove873)]⟩,
     ⟨(blockIndex 14), (blockIndex 112), mark14, mark112, template87, [
       (EN.Certificate.SharedKeys.v17887, maskMove141), (EN.Certificate.SharedKeys.v23071,
       maskMove873)]⟩,
     ⟨(blockIndex 14), (blockIndex 113), mark14, mark113, template87, [
       (EN.Certificate.SharedKeys.v17890, maskMove141), (EN.Certificate.SharedKeys.v23059,
       maskMove873)]⟩,
     ⟨(blockIndex 14), (blockIndex 114), mark14, mark114, template87, [
       (EN.Certificate.SharedKeys.v17891, maskMove141), (EN.Certificate.SharedKeys.v23074,
       maskMove873)]⟩,
     ⟨(blockIndex 14), (blockIndex 115), mark14, mark115, template87, [
       (EN.Certificate.SharedKeys.v17892, maskMove141), (EN.Certificate.SharedKeys.v23064,
       maskMove873)]⟩,
     ⟨(blockIndex 14), (blockIndex 133), mark14, mark133, template90, [
       (EN.Certificate.SharedKeys.v21575, maskMove173), (EN.Certificate.SharedKeys.v23336,
       maskMove909)]⟩,
     ⟨(blockIndex 14), (blockIndex 135), mark14, mark135, template90, [
       (EN.Certificate.SharedKeys.v21581, maskMove173), (EN.Certificate.SharedKeys.v23350,
       maskMove909)]⟩,
     ⟨(blockIndex 14), (blockIndex 136), mark14, mark136, template90, [
       (EN.Certificate.SharedKeys.v21584, maskMove173), (EN.Certificate.SharedKeys.v23366,
       maskMove909)]⟩,
     ⟨(blockIndex 14), (blockIndex 137), mark14, mark137, template90, [
       (EN.Certificate.SharedKeys.v21585, maskMove173), (EN.Certificate.SharedKeys.v23367,
       maskMove909)]⟩,
     ⟨(blockIndex 14), (blockIndex 138), mark14, mark138, template90, [
       (EN.Certificate.SharedKeys.v21585, maskMove175), (EN.Certificate.SharedKeys.v23356,
       maskMove909)]⟩,
     ⟨(blockIndex 14), (blockIndex 141), mark14, mark141, template90, [
       (EN.Certificate.SharedKeys.v21586, maskMove173), (EN.Certificate.SharedKeys.v23361,
       maskMove909)]⟩,
     ⟨(blockIndex 14), (blockIndex 142), mark14, mark142, template91, [
       (EN.Certificate.SharedKeys.v21596, maskMove178), (EN.Certificate.SharedKeys.v23387,
       maskMove911)]⟩,
     ⟨(blockIndex 14), (blockIndex 144), mark14, mark144, template91, [
       (EN.Certificate.SharedKeys.v21602, maskMove178), (EN.Certificate.SharedKeys.v23401,
       maskMove911)]⟩,
     ⟨(blockIndex 14), (blockIndex 145), mark14, mark145, template91, [
       (EN.Certificate.SharedKeys.v21598, maskMove183), (EN.Certificate.SharedKeys.v23377,
       maskMove911)]⟩,
     ⟨(blockIndex 14), (blockIndex 146), mark14, mark146, template91, [
       (EN.Certificate.SharedKeys.v21604, maskMove178), (EN.Certificate.SharedKeys.v23417,
       maskMove911)]⟩,
     ⟨(blockIndex 14), (blockIndex 147), mark14, mark147, template91, [
       (EN.Certificate.SharedKeys.v21606, maskMove178), (EN.Certificate.SharedKeys.v23418,
       maskMove911)]⟩,
     ⟨(blockIndex 14), (blockIndex 148), mark14, mark148, template91, [
       (EN.Certificate.SharedKeys.v21605, maskMove178), (EN.Certificate.SharedKeys.v23407,
       maskMove911)]⟩,
     ⟨(blockIndex 14), (blockIndex 151), mark14, mark151, template91, [
       (EN.Certificate.SharedKeys.v21607, maskMove178), (EN.Certificate.SharedKeys.v23412,
       maskMove911)]⟩,
     ⟨(blockIndex 14), (blockIndex 152), mark14, mark152, template92, [
       (EN.Certificate.SharedKeys.v04579, maskMove3)]⟩,
     ⟨(blockIndex 14), (blockIndex 153), mark14, mark153, template93, [
       (EN.Certificate.SharedKeys.v21653, maskMove276), (EN.Certificate.SharedKeys.v23530,
       maskMove1034)]⟩,
     ⟨(blockIndex 14), (blockIndex 156), mark14, mark156, template92, [
       (EN.Certificate.SharedKeys.v04609, maskMove2)]⟩,
     ⟨(blockIndex 14), (blockIndex 157), mark14, mark157, template93, [
       (EN.Certificate.SharedKeys.v21647, maskMove276), (EN.Certificate.SharedKeys.v23537,
       maskMove1034)]⟩,
     ⟨(blockIndex 14), (blockIndex 158), mark14, mark158, template92, [
       (EN.Certificate.SharedKeys.v04621, maskMove3)]⟩,
     ⟨(blockIndex 14), (blockIndex 159), mark14, mark159, template93, [
       (EN.Certificate.SharedKeys.v21663, maskMove276), (EN.Certificate.SharedKeys.v23543,
       maskMove1034)]⟩,
     ⟨(blockIndex 14), (blockIndex 160), mark14, mark160, template92, [
       (EN.Certificate.SharedKeys.v04626, maskMove3)]⟩] (by checked_rfl)

end Representatives2304

namespace Representatives2336


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0002

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0003

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 14), (blockIndex 161), mark14, mark161, template93, [
      (EN.Certificate.SharedKeys.v21664, maskMove276), (EN.Certificate.SharedKeys.v23544,
      maskMove1034)]⟩,
     ⟨(blockIndex 14), (blockIndex 164), mark14, mark164, template93, [
       (EN.Certificate.SharedKeys.v21661, maskMove276), (EN.Certificate.SharedKeys.v23541,
       maskMove1034)]⟩,
     ⟨(blockIndex 14), (blockIndex 165), mark14, mark165, template94, [
       (EN.Certificate.SharedKeys.v21719, maskMove278), (EN.Certificate.SharedKeys.v23557,
       maskMove1037)]⟩,
     ⟨(blockIndex 14), (blockIndex 167), mark14, mark167, template94, [
       (EN.Certificate.SharedKeys.v21713, maskMove278), (EN.Certificate.SharedKeys.v23564,
       maskMove1037)]⟩,
     ⟨(blockIndex 14), (blockIndex 168), mark14, mark168, template94, [
       (EN.Certificate.SharedKeys.v21713, maskMove279), (EN.Certificate.SharedKeys.v23551,
       maskMove1037)]⟩,
     ⟨(blockIndex 14), (blockIndex 169), mark14, mark169, template94, [
       (EN.Certificate.SharedKeys.v21729, maskMove278), (EN.Certificate.SharedKeys.v23570,
       maskMove1037)]⟩,
     ⟨(blockIndex 14), (blockIndex 170), mark14, mark170, template94, [
       (EN.Certificate.SharedKeys.v21730, maskMove278), (EN.Certificate.SharedKeys.v23571,
       maskMove1037)]⟩,
     ⟨(blockIndex 14), (blockIndex 172), mark14, mark172, template94, [
       (EN.Certificate.SharedKeys.v21727, maskMove278), (EN.Certificate.SharedKeys.v23568,
       maskMove1037)]⟩,
     ⟨(blockIndex 14), (blockIndex 173), mark14, mark173, template95, [
       (EN.Certificate.SharedKeys.v22232, maskMove287), (EN.Certificate.SharedKeys.v23694,
       maskMove1044)]⟩,
     ⟨(blockIndex 14), (blockIndex 174), mark14, mark174, template95, [
       (EN.Certificate.SharedKeys.v22240, maskMove287), (EN.Certificate.SharedKeys.v23701,
       maskMove1044)]⟩,
     ⟨(blockIndex 14), (blockIndex 175), mark14, mark175, template95, [
       (EN.Certificate.SharedKeys.v22247, maskMove287), (EN.Certificate.SharedKeys.v23709,
       maskMove1044)]⟩,
     ⟨(blockIndex 14), (blockIndex 176), mark14, mark176, template95, [
       (EN.Certificate.SharedKeys.v22265, maskMove287), (EN.Certificate.SharedKeys.v23722,
       maskMove1044)]⟩,
     ⟨(blockIndex 14), (blockIndex 177), mark14, mark177, template95, [
       (EN.Certificate.SharedKeys.v22266, maskMove287), (EN.Certificate.SharedKeys.v23723,
       maskMove1044)]⟩,
     ⟨(blockIndex 14), (blockIndex 178), mark14, mark178, template95, [
       (EN.Certificate.SharedKeys.v22258, maskMove287), (EN.Certificate.SharedKeys.v23714,
       maskMove1044)]⟩,
     ⟨(blockIndex 14), (blockIndex 179), mark14, mark179, template95, [
       (EN.Certificate.SharedKeys.v22267, maskMove287), (EN.Certificate.SharedKeys.v23724,
       maskMove1044)]⟩,
     ⟨(blockIndex 14), (blockIndex 180), mark14, mark180, template95, [
       (EN.Certificate.SharedKeys.v22262, maskMove287), (EN.Certificate.SharedKeys.v23719,
       maskMove1044)]⟩,
     ⟨(blockIndex 14), (blockIndex 181), mark14, mark181, template96, [
       (EN.Certificate.SharedKeys.v22287, maskMove288), (EN.Certificate.SharedKeys.v23742,
       maskMove1046)]⟩,
     ⟨(blockIndex 14), (blockIndex 182), mark14, mark182, template96, [
       (EN.Certificate.SharedKeys.v22295, maskMove288), (EN.Certificate.SharedKeys.v23749,
       maskMove1046)]⟩,
     ⟨(blockIndex 14), (blockIndex 183), mark14, mark183, template96, [
       (EN.Certificate.SharedKeys.v22302, maskMove288), (EN.Certificate.SharedKeys.v23757,
       maskMove1046)]⟩,
     ⟨(blockIndex 14), (blockIndex 184), mark14, mark184, template96, [
       (EN.Certificate.SharedKeys.v22278, maskMove288), (EN.Certificate.SharedKeys.v23734,
       maskMove1046)]⟩,
     ⟨(blockIndex 14), (blockIndex 185), mark14, mark185, template96, [
       (EN.Certificate.SharedKeys.v22320, maskMove288), (EN.Certificate.SharedKeys.v23770,
       maskMove1046)]⟩,
     ⟨(blockIndex 14), (blockIndex 186), mark14, mark186, template96, [
       (EN.Certificate.SharedKeys.v22321, maskMove288), (EN.Certificate.SharedKeys.v23771,
       maskMove1046)]⟩,
     ⟨(blockIndex 14), (blockIndex 187), mark14, mark187, template96, [
       (EN.Certificate.SharedKeys.v22313, maskMove288), (EN.Certificate.SharedKeys.v23762,
       maskMove1046)]⟩,
     ⟨(blockIndex 14), (blockIndex 188), mark14, mark188, template96, [
       (EN.Certificate.SharedKeys.v22322, maskMove288), (EN.Certificate.SharedKeys.v23772,
       maskMove1046)]⟩,
     ⟨(blockIndex 14), (blockIndex 189), mark14, mark189, template96, [
       (EN.Certificate.SharedKeys.v22317, maskMove288), (EN.Certificate.SharedKeys.v23767,
       maskMove1046)]⟩,
     ⟨(blockIndex 14), (blockIndex 207), mark14, mark207, template99, [
       (EN.Certificate.SharedKeys.v22816, maskMove322), (EN.Certificate.SharedKeys.v23919,
       maskMove1074)]⟩,
     ⟨(blockIndex 14), (blockIndex 209), mark14, mark209, template99, [
       (EN.Certificate.SharedKeys.v22823, maskMove322), (EN.Certificate.SharedKeys.v23926,
       maskMove1074)]⟩,
     ⟨(blockIndex 14), (blockIndex 210), mark14, mark210, template99, [
       (EN.Certificate.SharedKeys.v22839, maskMove322), (EN.Certificate.SharedKeys.v23928,
       maskMove1074)]⟩,
     ⟨(blockIndex 14), (blockIndex 211), mark14, mark211, template99, [
       (EN.Certificate.SharedKeys.v22840, maskMove322), (EN.Certificate.SharedKeys.v23929,
       maskMove1074)]⟩,
     ⟨(blockIndex 14), (blockIndex 212), mark14, mark212, template99, [
       (EN.Certificate.SharedKeys.v22833, maskMove322), (EN.Certificate.SharedKeys.v23919,
       maskMove1077)]⟩,
     ⟨(blockIndex 14), (blockIndex 215), mark14, mark215, template99, [
       (EN.Certificate.SharedKeys.v22837, maskMove322), (EN.Certificate.SharedKeys.v23926,
       maskMove1077)]⟩,
     ⟨(blockIndex 14), (blockIndex 216), mark14, mark216, template100, [
       (EN.Certificate.SharedKeys.v22858, maskMove324), (EN.Certificate.SharedKeys.v23943,
       maskMove1080)]⟩] (by checked_rfl)

end Representatives2336

end EN.Certificate.ReplayFlagActions.Block339
end
end
end
end
