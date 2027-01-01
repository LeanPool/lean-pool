/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Replay.FlagShapes.ShapePage338345
meta import LeanPool.ErdosNesetril.Replay.KernelRfl
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block341.Flags
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions
public import LeanPool.ErdosNesetril.Certificate.ReplayObjectiveWitness
public import LeanPool.ErdosNesetril.Certificate.ReplayDirectWitness
public import LeanPool.ErdosNesetril.Certificate.ReplayCompactTargets
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum7
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0058935
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0059132
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0061176
public import LeanPool.ErdosNesetril.Certificate.ReplayFastTargetImages
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0113657
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0114034
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0114169
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0120383
public import LeanPool.ErdosNesetril.Certificate.ReplayRepresentativeBuilders
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock341FlagMarksPart.B0000
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock341MaskMovesPart.B0000
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock341TemplatesPart.B0000
public import LeanPool.ErdosNesetril.Replay.Keys.P058
public import LeanPool.ErdosNesetril.Replay.Keys.P059
public import LeanPool.ErdosNesetril.Replay.Keys.P063
public import LeanPool.ErdosNesetril.Replay.Keys.P064
public import LeanPool.ErdosNesetril.Replay.Keys.P065
public import LeanPool.ErdosNesetril.Replay.Keys.P066
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part025
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part032
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part039
public import LeanPool.ErdosNesetril.Certificate.ReplayPreparedTargets
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part067
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0044287
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0044539
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0048115
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0065468
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0111991
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock341MaskMovesPart.B0001
public import LeanPool.ErdosNesetril.Replay.Keys.P036
public import LeanPool.ErdosNesetril.Replay.Keys.P046
public import LeanPool.ErdosNesetril.Replay.Keys.P051
public import LeanPool.ErdosNesetril.Replay.Keys.P052
public import LeanPool.ErdosNesetril.Replay.Keys.P060
public import LeanPool.ErdosNesetril.Replay.Keys.P062
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum5
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum6
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part003
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part005
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part008
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part009
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part011
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part012
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part008
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0048828
public import LeanPool.ErdosNesetril.Replay.Keys.P018
public import LeanPool.ErdosNesetril.Replay.Keys.P057
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0259965
public import LeanPool.ErdosNesetril.Replay.Keys.P071
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0375919
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0120831
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0128831
public import LeanPool.ErdosNesetril.Replay.Keys.P022
public import LeanPool.ErdosNesetril.Replay.Keys.P067
public import LeanPool.ErdosNesetril.Replay.Keys.P072
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0376319
public import LeanPool.ErdosNesetril.Replay.Keys.P069
public import LeanPool.ErdosNesetril.Replay.Keys.P005
public import LeanPool.ErdosNesetril.Replay.Keys.P023
public import LeanPool.ErdosNesetril.Replay.Keys.P024
public import LeanPool.ErdosNesetril.Replay.Keys.P025
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part046
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part053
public import LeanPool.ErdosNesetril.Replay.Keys.P026
public import LeanPool.ErdosNesetril.Replay.Keys.P037
public import LeanPool.ErdosNesetril.Replay.Keys.P039
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0045055
public import LeanPool.ErdosNesetril.Replay.Keys.P040
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0048627
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0048754
public import LeanPool.ErdosNesetril.Replay.Keys.P053
public import LeanPool.ErdosNesetril.Replay.Keys.P073
public import LeanPool.ErdosNesetril.Replay.Keys.P054
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0380407
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0384699
public import LeanPool.ErdosNesetril.Replay.Keys.P055
public import LeanPool.ErdosNesetril.Replay.Keys.P074

/-! Check a batch of rooted flag data and its contribution to the gluing sum. -/

@[expose] public section

/- ENReplay.Batches.GroupedProofsBlock341.B0017 -/
section
section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives7360


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0007

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 85), (blockIndex 224), mark85, mark224, template241, [
      (EN.Certificate.SharedKeys.v35411, maskMove354), (EN.Certificate.SharedKeys.v39734,
      maskMove878)]⟩,
     ⟨(blockIndex 85), (blockIndex 225), mark85, mark225, template241, [
       (EN.Certificate.SharedKeys.v35402, maskMove354), (EN.Certificate.SharedKeys.v39722,
       maskMove878)]⟩,
     ⟨(blockIndex 85), (blockIndex 226), mark85, mark226, template241, [
       (EN.Certificate.SharedKeys.v35434, maskMove354), (EN.Certificate.SharedKeys.v39755,
       maskMove878)]⟩,
     ⟨(blockIndex 85), (blockIndex 227), mark85, mark227, template241, [
       (EN.Certificate.SharedKeys.v35426, maskMove354), (EN.Certificate.SharedKeys.v39764,
       maskMove878)]⟩,
     ⟨(blockIndex 85), (blockIndex 228), mark85, mark228, template241, [
       (EN.Certificate.SharedKeys.v35419, maskMove354), (EN.Certificate.SharedKeys.v39709,
       maskMove878)]⟩,
     ⟨(blockIndex 85), (blockIndex 229), mark85, mark229, template241, [
       (EN.Certificate.SharedKeys.v35440, maskMove354), (EN.Certificate.SharedKeys.v39790,
       maskMove878)]⟩,
     ⟨(blockIndex 85), (blockIndex 230), mark85, mark230, template241, [
       (EN.Certificate.SharedKeys.v35451, maskMove354), (EN.Certificate.SharedKeys.v39800,
       maskMove878)]⟩,
     ⟨(blockIndex 85), (blockIndex 231), mark85, mark231, template241, [
       (EN.Certificate.SharedKeys.v35448, maskMove354), (EN.Certificate.SharedKeys.v39797,
       maskMove878)]⟩,
     ⟨(blockIndex 85), (blockIndex 232), mark85, mark232, template241, [
       (EN.Certificate.SharedKeys.v35444, maskMove354), (EN.Certificate.SharedKeys.v39772,
       maskMove878)]⟩,
     ⟨(blockIndex 85), (blockIndex 233), mark85, mark233, template241, [
       (EN.Certificate.SharedKeys.v35453, maskMove354), (EN.Certificate.SharedKeys.v39785,
       maskMove878)]⟩,
     ⟨(blockIndex 85), (blockIndex 234), mark85, mark234, template242, [
       (EN.Certificate.SharedKeys.v35966, maskMove358), (EN.Certificate.SharedKeys.v40211,
       maskMove883)]⟩,
     ⟨(blockIndex 85), (blockIndex 235), mark85, mark235, template242, [
       (EN.Certificate.SharedKeys.v35968, maskMove360), (EN.Certificate.SharedKeys.v40213,
       maskMove884)]⟩,
     ⟨(blockIndex 85), (blockIndex 236), mark85, mark236, template242, [
       (EN.Certificate.SharedKeys.v35980, maskMove358), (EN.Certificate.SharedKeys.v40230,
       maskMove883)]⟩,
     ⟨(blockIndex 85), (blockIndex 237), mark85, mark237, template242, [
       (EN.Certificate.SharedKeys.v35974, maskMove358), (EN.Certificate.SharedKeys.v40237,
       maskMove883)]⟩,
     ⟨(blockIndex 85), (blockIndex 238), mark85, mark238, template242, [
       (EN.Certificate.SharedKeys.v35985, maskMove358), (EN.Certificate.SharedKeys.v40258,
       maskMove883)]⟩,
     ⟨(blockIndex 85), (blockIndex 239), mark85, mark239, template242, [
       (EN.Certificate.SharedKeys.v35992, maskMove358), (EN.Certificate.SharedKeys.v40263,
       maskMove883)]⟩,
     ⟨(blockIndex 85), (blockIndex 240), mark85, mark240, template242, [
       (EN.Certificate.SharedKeys.v35988, maskMove358), (EN.Certificate.SharedKeys.v40244,
       maskMove883)]⟩,
     ⟨(blockIndex 85), (blockIndex 241), mark85, mark241, template242, [
       (EN.Certificate.SharedKeys.v35994, maskMove358), (EN.Certificate.SharedKeys.v40264,
       maskMove883)]⟩,
     ⟨(blockIndex 85), (blockIndex 242), mark85, mark242, template242, [
       (EN.Certificate.SharedKeys.v35990, maskMove360), (EN.Certificate.SharedKeys.v40246,
       maskMove884)]⟩,
     ⟨(blockIndex 85), (blockIndex 243), mark85, mark243, template242, [
       (EN.Certificate.SharedKeys.v35996, maskMove358), (EN.Certificate.SharedKeys.v40255,
       maskMove883)]⟩,
     ⟨(blockIndex 85), (blockIndex 244), mark85, mark244, template243, [
       (EN.Certificate.SharedKeys.v36101, maskMove364), (EN.Certificate.SharedKeys.v40287,
       maskMove889)]⟩,
     ⟨(blockIndex 85), (blockIndex 245), mark85, mark245, template243, [
       (EN.Certificate.SharedKeys.v36103, maskMove366), (EN.Certificate.SharedKeys.v40289,
       maskMove890)]⟩,
     ⟨(blockIndex 85), (blockIndex 246), mark85, mark246, template243, [
       (EN.Certificate.SharedKeys.v36122, maskMove364), (EN.Certificate.SharedKeys.v40306,
       maskMove889)]⟩,
     ⟨(blockIndex 85), (blockIndex 247), mark85, mark247, template243, [
       (EN.Certificate.SharedKeys.v36116, maskMove364), (EN.Certificate.SharedKeys.v40313,
       maskMove889)]⟩,
     ⟨(blockIndex 85), (blockIndex 248), mark85, mark248, template243, [
       (EN.Certificate.SharedKeys.v36110, maskMove364), (EN.Certificate.SharedKeys.v40275,
       maskMove889)]⟩,
     ⟨(blockIndex 85), (blockIndex 249), mark85, mark249, template243, [
       (EN.Certificate.SharedKeys.v36127, maskMove364), (EN.Certificate.SharedKeys.v40334,
       maskMove889)]⟩,
     ⟨(blockIndex 85), (blockIndex 250), mark85, mark250, template243, [
       (EN.Certificate.SharedKeys.v36134, maskMove364), (EN.Certificate.SharedKeys.v40339,
       maskMove889)]⟩,
     ⟨(blockIndex 85), (blockIndex 251), mark85, mark251, template243, [
       (EN.Certificate.SharedKeys.v36130, maskMove364), (EN.Certificate.SharedKeys.v40320,
       maskMove889)]⟩,
     ⟨(blockIndex 85), (blockIndex 252), mark85, mark252, template243, [
       (EN.Certificate.SharedKeys.v36136, maskMove364), (EN.Certificate.SharedKeys.v40340,
       maskMove889)]⟩,
     ⟨(blockIndex 85), (blockIndex 253), mark85, mark253, template243, [
       (EN.Certificate.SharedKeys.v36132, maskMove366), (EN.Certificate.SharedKeys.v40322,
       maskMove890)]⟩,
     ⟨(blockIndex 85), (blockIndex 254), mark85, mark254, template243, [
       (EN.Certificate.SharedKeys.v36138, maskMove364), (EN.Certificate.SharedKeys.v40331,
       maskMove889)]⟩,
     ⟨(blockIndex 85), (blockIndex 255), mark85, mark255, template244, [
       (EN.Certificate.SharedKeys.v38618, maskMove446), (EN.Certificate.SharedKeys.v40473,
       maskMove959)]⟩] (by checked_rfl)

end Representatives7360

namespace Representatives7392


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0007

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 85), (blockIndex 256), mark85, mark256, template244, [
      (EN.Certificate.SharedKeys.v38620, maskMove447), (EN.Certificate.SharedKeys.v40474,
      maskMove961)]⟩,
     ⟨(blockIndex 85), (blockIndex 257), mark85, mark257, template244, [
       (EN.Certificate.SharedKeys.v38628, maskMove446), (EN.Certificate.SharedKeys.v40482,
       maskMove959)]⟩,
     ⟨(blockIndex 85), (blockIndex 258), mark85, mark258, template244, [
       (EN.Certificate.SharedKeys.v38641, maskMove446), (EN.Certificate.SharedKeys.v40488,
       maskMove959)]⟩,
     ⟨(blockIndex 85), (blockIndex 259), mark85, mark259, template244, [
       (EN.Certificate.SharedKeys.v38653, maskMove446), (EN.Certificate.SharedKeys.v40499,
       maskMove959)]⟩,
     ⟨(blockIndex 85), (blockIndex 260), mark85, mark260, template244, [
       (EN.Certificate.SharedKeys.v38655, maskMove446), (EN.Certificate.SharedKeys.v40500,
       maskMove959)]⟩,
     ⟨(blockIndex 85), (blockIndex 261), mark85, mark261, template244, [
       (EN.Certificate.SharedKeys.v38657, maskMove446), (EN.Certificate.SharedKeys.v40502,
       maskMove959)]⟩,
     ⟨(blockIndex 85), (blockIndex 262), mark85, mark262, template244, [
       (EN.Certificate.SharedKeys.v38646, maskMove446), (EN.Certificate.SharedKeys.v40493,
       maskMove959)]⟩,
     ⟨(blockIndex 85), (blockIndex 263), mark85, mark263, template244, [
       (EN.Certificate.SharedKeys.v38650, maskMove446), (EN.Certificate.SharedKeys.v40497,
       maskMove959)]⟩,
     ⟨(blockIndex 85), (blockIndex 264), mark85, mark264, template245, [
       (EN.Certificate.SharedKeys.v38679, maskMove450), (EN.Certificate.SharedKeys.v40519,
       maskMove965)]⟩,
     ⟨(blockIndex 85), (blockIndex 265), mark85, mark265, template245, [
       (EN.Certificate.SharedKeys.v38681, maskMove451), (EN.Certificate.SharedKeys.v40520,
       maskMove967)]⟩,
     ⟨(blockIndex 85), (blockIndex 266), mark85, mark266, template245, [
       (EN.Certificate.SharedKeys.v38689, maskMove450), (EN.Certificate.SharedKeys.v40528,
       maskMove965)]⟩,
     ⟨(blockIndex 85), (blockIndex 267), mark85, mark267, template245, [
       (EN.Certificate.SharedKeys.v38702, maskMove450), (EN.Certificate.SharedKeys.v40534,
       maskMove965)]⟩,
     ⟨(blockIndex 85), (blockIndex 268), mark85, mark268, template245, [
       (EN.Certificate.SharedKeys.v38669, maskMove450), (EN.Certificate.SharedKeys.v40511,
       maskMove965)]⟩,
     ⟨(blockIndex 85), (blockIndex 269), mark85, mark269, template245, [
       (EN.Certificate.SharedKeys.v38714, maskMove450), (EN.Certificate.SharedKeys.v40545,
       maskMove965)]⟩,
     ⟨(blockIndex 85), (blockIndex 270), mark85, mark270, template245, [
       (EN.Certificate.SharedKeys.v38716, maskMove450), (EN.Certificate.SharedKeys.v40546,
       maskMove965)]⟩,
     ⟨(blockIndex 85), (blockIndex 271), mark85, mark271, template245, [
       (EN.Certificate.SharedKeys.v38718, maskMove450), (EN.Certificate.SharedKeys.v40548,
       maskMove965)]⟩,
     ⟨(blockIndex 85), (blockIndex 272), mark85, mark272, template245, [
       (EN.Certificate.SharedKeys.v38707, maskMove450), (EN.Certificate.SharedKeys.v40539,
       maskMove965)]⟩,
     ⟨(blockIndex 85), (blockIndex 273), mark85, mark273, template245, [
       (EN.Certificate.SharedKeys.v38711, maskMove450), (EN.Certificate.SharedKeys.v40543,
       maskMove965)]⟩,
     ⟨(blockIndex 85), (blockIndex 274), mark85, mark274, template246, [
       (EN.Certificate.SharedKeys.v39614, maskMove453), (EN.Certificate.SharedKeys.v40701,
       maskMove970)]⟩,
     ⟨(blockIndex 85), (blockIndex 275), mark85, mark275, template246, [
       (EN.Certificate.SharedKeys.v39626, maskMove453), (EN.Certificate.SharedKeys.v40710,
       maskMove970)]⟩,
     ⟨(blockIndex 85), (blockIndex 276), mark85, mark276, template246, [
       (EN.Certificate.SharedKeys.v39637, maskMove453), (EN.Certificate.SharedKeys.v40720,
       maskMove970)]⟩,
     ⟨(blockIndex 85), (blockIndex 277), mark85, mark277, template246, [
       (EN.Certificate.SharedKeys.v39656, maskMove453), (EN.Certificate.SharedKeys.v40729,
       maskMove970)]⟩,
     ⟨(blockIndex 85), (blockIndex 278), mark85, mark278, template246, [
       (EN.Certificate.SharedKeys.v39682, maskMove453), (EN.Certificate.SharedKeys.v40750,
       maskMove970)]⟩,
     ⟨(blockIndex 85), (blockIndex 279), mark85, mark279, template246, [
       (EN.Certificate.SharedKeys.v39686, maskMove453), (EN.Certificate.SharedKeys.v40752,
       maskMove970)]⟩,
     ⟨(blockIndex 85), (blockIndex 280), mark85, mark280, template246, [
       (EN.Certificate.SharedKeys.v39664, maskMove453), (EN.Certificate.SharedKeys.v40735,
       maskMove970)]⟩,
     ⟨(blockIndex 85), (blockIndex 281), mark85, mark281, template246, [
       (EN.Certificate.SharedKeys.v39688, maskMove453), (EN.Certificate.SharedKeys.v40754,
       maskMove970)]⟩,
     ⟨(blockIndex 85), (blockIndex 282), mark85, mark282, template246, [
       (EN.Certificate.SharedKeys.v39671, maskMove453), (EN.Certificate.SharedKeys.v40741,
       maskMove970)]⟩,
     ⟨(blockIndex 85), (blockIndex 283), mark85, mark283, template246, [
       (EN.Certificate.SharedKeys.v39677, maskMove453), (EN.Certificate.SharedKeys.v40747,
       maskMove970)]⟩,
     ⟨(blockIndex 85), (blockIndex 284), mark85, mark284, template247, [
       (EN.Certificate.SharedKeys.v39719, maskMove456), (EN.Certificate.SharedKeys.v40777,
       maskMove973)]⟩,
     ⟨(blockIndex 85), (blockIndex 285), mark85, mark285, template247, [
       (EN.Certificate.SharedKeys.v39731, maskMove456), (EN.Certificate.SharedKeys.v40786,
       maskMove973)]⟩,
     ⟨(blockIndex 85), (blockIndex 286), mark85, mark286, template247, [
       (EN.Certificate.SharedKeys.v39742, maskMove456), (EN.Certificate.SharedKeys.v40796,
       maskMove973)]⟩,
     ⟨(blockIndex 85), (blockIndex 287), mark85, mark287, template247, [
       (EN.Certificate.SharedKeys.v39761, maskMove456), (EN.Certificate.SharedKeys.v40805,
       maskMove973)]⟩] (by checked_rfl)

end Representatives7392

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives7424


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0007

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 85), (blockIndex 288), mark85, mark288, template247, [
      (EN.Certificate.SharedKeys.v39706, maskMove456), (EN.Certificate.SharedKeys.v40767,
      maskMove973)]⟩,
     ⟨(blockIndex 85), (blockIndex 289), mark85, mark289, template247, [
       (EN.Certificate.SharedKeys.v39787, maskMove456), (EN.Certificate.SharedKeys.v40826,
       maskMove973)]⟩,
     ⟨(blockIndex 85), (blockIndex 290), mark85, mark290, template247, [
       (EN.Certificate.SharedKeys.v39791, maskMove456), (EN.Certificate.SharedKeys.v40828,
       maskMove973)]⟩,
     ⟨(blockIndex 85), (blockIndex 291), mark85, mark291, template247, [
       (EN.Certificate.SharedKeys.v39769, maskMove456), (EN.Certificate.SharedKeys.v40811,
       maskMove973)]⟩,
     ⟨(blockIndex 85), (blockIndex 292), mark85, mark292, template247, [
       (EN.Certificate.SharedKeys.v39793, maskMove456), (EN.Certificate.SharedKeys.v40830,
       maskMove973)]⟩,
     ⟨(blockIndex 85), (blockIndex 293), mark85, mark293, template247, [
       (EN.Certificate.SharedKeys.v39776, maskMove456), (EN.Certificate.SharedKeys.v40817,
       maskMove973)]⟩,
     ⟨(blockIndex 85), (blockIndex 294), mark85, mark294, template247, [
       (EN.Certificate.SharedKeys.v39782, maskMove456), (EN.Certificate.SharedKeys.v40823,
       maskMove973)]⟩,
     ⟨(blockIndex 85), (blockIndex 295), mark85, mark295, template248, [
       (EN.Certificate.SharedKeys.v39628, maskMove484), (EN.Certificate.SharedKeys.v40711,
       maskMove1014)]⟩,
     ⟨(blockIndex 85), (blockIndex 296), mark85, mark296, template248, [
       (EN.Certificate.SharedKeys.v39616, maskMove484), (EN.Certificate.SharedKeys.v40702,
       maskMove1014)]⟩,
     ⟨(blockIndex 85), (blockIndex 297), mark85, mark297, template248, [
       (EN.Certificate.SharedKeys.v39639, maskMove484), (EN.Certificate.SharedKeys.v40722,
       maskMove1014)]⟩,
     ⟨(blockIndex 85), (blockIndex 298), mark85, mark298, template248, [
       (EN.Certificate.SharedKeys.v39658, maskMove484), (EN.Certificate.SharedKeys.v40730,
       maskMove1014)]⟩,
     ⟨(blockIndex 85), (blockIndex 299), mark85, mark299, template248, [
       (EN.Certificate.SharedKeys.v39684, maskMove484), (EN.Certificate.SharedKeys.v40751,
       maskMove1014)]⟩,
     ⟨(blockIndex 85), (blockIndex 300), mark85, mark300, template248, [
       (EN.Certificate.SharedKeys.v39693, maskMove484), (EN.Certificate.SharedKeys.v40756,
       maskMove1014)]⟩,
     ⟨(blockIndex 85), (blockIndex 301), mark85, mark301, template248, [
       (EN.Certificate.SharedKeys.v39688, maskMove484), (EN.Certificate.SharedKeys.v40754,
       maskMove1014)]⟩,
     ⟨(blockIndex 85), (blockIndex 302), mark85, mark302, template248, [
       (EN.Certificate.SharedKeys.v39666, maskMove484), (EN.Certificate.SharedKeys.v40736,
       maskMove1014)]⟩,
     ⟨(blockIndex 85), (blockIndex 303), mark85, mark303, template248, [
       (EN.Certificate.SharedKeys.v39673, maskMove484), (EN.Certificate.SharedKeys.v40743,
       maskMove1014)]⟩,
     ⟨(blockIndex 85), (blockIndex 304), mark85, mark304, template248, [
       (EN.Certificate.SharedKeys.v39679, maskMove484), (EN.Certificate.SharedKeys.v40748,
       maskMove1014)]⟩,
     ⟨(blockIndex 85), (blockIndex 305), mark85, mark305, template249, [
       (EN.Certificate.SharedKeys.v39733, maskMove487), (EN.Certificate.SharedKeys.v40787,
       maskMove1017)]⟩,
     ⟨(blockIndex 85), (blockIndex 306), mark85, mark306, template249, [
       (EN.Certificate.SharedKeys.v39721, maskMove487), (EN.Certificate.SharedKeys.v40778,
       maskMove1017)]⟩,
     ⟨(blockIndex 85), (blockIndex 307), mark85, mark307, template249, [
       (EN.Certificate.SharedKeys.v39744, maskMove487), (EN.Certificate.SharedKeys.v40798,
       maskMove1017)]⟩,
     ⟨(blockIndex 85), (blockIndex 308), mark85, mark308, template249, [
       (EN.Certificate.SharedKeys.v39763, maskMove487), (EN.Certificate.SharedKeys.v40806,
       maskMove1017)]⟩,
     ⟨(blockIndex 85), (blockIndex 309), mark85, mark309, template249, [
       (EN.Certificate.SharedKeys.v39708, maskMove487), (EN.Certificate.SharedKeys.v40768,
       maskMove1017)]⟩,
     ⟨(blockIndex 85), (blockIndex 310), mark85, mark310, template249, [
       (EN.Certificate.SharedKeys.v39789, maskMove487), (EN.Certificate.SharedKeys.v40827,
       maskMove1017)]⟩,
     ⟨(blockIndex 85), (blockIndex 311), mark85, mark311, template249, [
       (EN.Certificate.SharedKeys.v39798, maskMove487), (EN.Certificate.SharedKeys.v40832,
       maskMove1017)]⟩,
     ⟨(blockIndex 85), (blockIndex 312), mark85, mark312, template249, [
       (EN.Certificate.SharedKeys.v39793, maskMove487), (EN.Certificate.SharedKeys.v40830,
       maskMove1017)]⟩,
     ⟨(blockIndex 85), (blockIndex 313), mark85, mark313, template249, [
       (EN.Certificate.SharedKeys.v39771, maskMove487), (EN.Certificate.SharedKeys.v40812,
       maskMove1017)]⟩,
     ⟨(blockIndex 85), (blockIndex 314), mark85, mark314, template249, [
       (EN.Certificate.SharedKeys.v39778, maskMove487), (EN.Certificate.SharedKeys.v40819,
       maskMove1017)]⟩,
     ⟨(blockIndex 85), (blockIndex 315), mark85, mark315, template249, [
       (EN.Certificate.SharedKeys.v39784, maskMove487), (EN.Certificate.SharedKeys.v40824,
       maskMove1017)]⟩,
     ⟨(blockIndex 85), (blockIndex 316), mark85, mark316, template250, [
       (EN.Certificate.SharedKeys.v40210, maskMove492), (EN.Certificate.SharedKeys.v40843,
       maskMove1021)]⟩,
     ⟨(blockIndex 85), (blockIndex 317), mark85, mark317, template250, [
       (EN.Certificate.SharedKeys.v40212, maskMove493), (EN.Certificate.SharedKeys.v40844,
       maskMove1023)]⟩,
     ⟨(blockIndex 85), (blockIndex 318), mark85, mark318, template250, [
       (EN.Certificate.SharedKeys.v40221, maskMove492), (EN.Certificate.SharedKeys.v40852,
       maskMove1021)]⟩,
     ⟨(blockIndex 85), (blockIndex 319), mark85, mark319, template250, [
       (EN.Certificate.SharedKeys.v40236, maskMove492), (EN.Certificate.SharedKeys.v40857,
       maskMove1021)]⟩] (by checked_rfl)

end Representatives7424

namespace Representatives7456


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part014

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0007

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 85), (blockIndex 320), mark85, mark320, template250, [
      (EN.Certificate.SharedKeys.v40257, maskMove492), (EN.Certificate.SharedKeys.v40859,
      maskMove1021)]⟩,
     ⟨(blockIndex 85), (blockIndex 321), mark85, mark321, template250, [
       (EN.Certificate.SharedKeys.v40259, maskMove492), (EN.Certificate.SharedKeys.v40860,
       maskMove1021)]⟩,
     ⟨(blockIndex 85), (blockIndex 322), mark85, mark322, template250, [
       (EN.Certificate.SharedKeys.v40243, maskMove492), (EN.Certificate.SharedKeys.v40843,
       maskMove1025)]⟩,
     ⟨(blockIndex 85), (blockIndex 323), mark85, mark323, template250, [
       (EN.Certificate.SharedKeys.v40261, maskMove492), (EN.Certificate.SharedKeys.v40862,
       maskMove1021)]⟩,
     ⟨(blockIndex 85), (blockIndex 324), mark85, mark324, template250, [
       (EN.Certificate.SharedKeys.v40245, maskMove493), (EN.Certificate.SharedKeys.v40844,
       maskMove1027)]⟩,
     ⟨(blockIndex 85), (blockIndex 325), mark85, mark325, template250, [
       (EN.Certificate.SharedKeys.v40250, maskMove492), (EN.Certificate.SharedKeys.v40852,
       maskMove1025)]⟩,
     ⟨(blockIndex 85), (blockIndex 326), mark85, mark326, template250, [
       (EN.Certificate.SharedKeys.v40254, maskMove492), (EN.Certificate.SharedKeys.v40857,
       maskMove1025)]⟩,
     ⟨(blockIndex 85), (blockIndex 327), mark85, mark327, template251, [
       (EN.Certificate.SharedKeys.v40286, maskMove500), (EN.Certificate.SharedKeys.v40879,
       maskMove1031)]⟩,
     ⟨(blockIndex 85), (blockIndex 328), mark85, mark328, template251, [
       (EN.Certificate.SharedKeys.v40288, maskMove501), (EN.Certificate.SharedKeys.v40880,
       maskMove1033)]⟩,
     ⟨(blockIndex 85), (blockIndex 329), mark85, mark329, template251, [
       (EN.Certificate.SharedKeys.v40297, maskMove500), (EN.Certificate.SharedKeys.v40888,
       maskMove1031)]⟩,
     ⟨(blockIndex 85), (blockIndex 330), mark85, mark330, template251, [
       (EN.Certificate.SharedKeys.v40312, maskMove500), (EN.Certificate.SharedKeys.v40893,
       maskMove1031)]⟩,
     ⟨(blockIndex 85), (blockIndex 331), mark85, mark331, template251, [
       (EN.Certificate.SharedKeys.v40274, maskMove500), (EN.Certificate.SharedKeys.v40869,
       maskMove1031)]⟩,
     ⟨(blockIndex 85), (blockIndex 332), mark85, mark332, template251, [
       (EN.Certificate.SharedKeys.v40333, maskMove500), (EN.Certificate.SharedKeys.v40895,
       maskMove1031)]⟩,
     ⟨(blockIndex 85), (blockIndex 333), mark85, mark333, template251, [
       (EN.Certificate.SharedKeys.v40335, maskMove500), (EN.Certificate.SharedKeys.v40896,
       maskMove1031)]⟩,
     ⟨(blockIndex 85), (blockIndex 334), mark85, mark334, template251, [
       (EN.Certificate.SharedKeys.v40319, maskMove500), (EN.Certificate.SharedKeys.v40879,
       maskMove1035)]⟩,
     ⟨(blockIndex 85), (blockIndex 335), mark85, mark335, template251, [
       (EN.Certificate.SharedKeys.v40337, maskMove500), (EN.Certificate.SharedKeys.v40898,
       maskMove1031)]⟩,
     ⟨(blockIndex 85), (blockIndex 336), mark85, mark336, template251, [
       (EN.Certificate.SharedKeys.v40321, maskMove501), (EN.Certificate.SharedKeys.v40880,
       maskMove1037)]⟩,
     ⟨(blockIndex 85), (blockIndex 337), mark85, mark337, template251, [
       (EN.Certificate.SharedKeys.v40326, maskMove500), (EN.Certificate.SharedKeys.v40888,
       maskMove1035)]⟩,
     ⟨(blockIndex 85), (blockIndex 338), mark85, mark338, template251, [
       (EN.Certificate.SharedKeys.v40330, maskMove500), (EN.Certificate.SharedKeys.v40893,
       maskMove1035)]⟩,
     ⟨(blockIndex 86), (blockIndex 86), mark86, mark86, template230, [
       (EN.Certificate.SharedKeys.v21087, maskMove193), (EN.Certificate.SharedKeys.v31282,
       maskMove713)]⟩,
     ⟨(blockIndex 86), (blockIndex 88), mark86, mark88, template230, [
       (EN.Certificate.SharedKeys.v21089, maskMove192), (EN.Certificate.SharedKeys.v31285,
       maskMove713)]⟩,
     ⟨(blockIndex 86), (blockIndex 129), mark86, mark129, template231, [
       (EN.Certificate.SharedKeys.v27282, maskMove219), (EN.Certificate.SharedKeys.v37003,
       maskMove741)]⟩,
     ⟨(blockIndex 86), (blockIndex 131), mark86, mark131, template231, [
       (EN.Certificate.SharedKeys.v27284, maskMove220), (EN.Certificate.SharedKeys.v37005,
       maskMove741)]⟩,
     ⟨(blockIndex 86), (blockIndex 150), mark86, mark150, template232, [
       (EN.Certificate.SharedKeys.v27289, maskMove261), (EN.Certificate.SharedKeys.v37008,
       maskMove775)]⟩,
     ⟨(blockIndex 86), (blockIndex 151), mark86, mark151, template233, [
       (EN.Certificate.SharedKeys.v31103, maskMove265), (EN.Certificate.SharedKeys.v38071,
       maskMove779)]⟩,
     ⟨(blockIndex 86), (blockIndex 152), mark86, mark152, template233, [
       (EN.Certificate.SharedKeys.v31106, maskMove266), (EN.Certificate.SharedKeys.v38073,
       maskMove781)]⟩,
     ⟨(blockIndex 86), (blockIndex 153), mark86, mark153, template233, [
       (EN.Certificate.SharedKeys.v31114, maskMove265), (EN.Certificate.SharedKeys.v38081,
       maskMove778)]⟩,
     ⟨(blockIndex 86), (blockIndex 154), mark86, mark154, template233, [
       (EN.Certificate.SharedKeys.v31127, maskMove265), (EN.Certificate.SharedKeys.v38087,
       maskMove779)]⟩,
     ⟨(blockIndex 86), (blockIndex 155), mark86, mark155, template233, [
       (EN.Certificate.SharedKeys.v31132, maskMove265), (EN.Certificate.SharedKeys.v38091,
       maskMove779)]⟩,
     ⟨(blockIndex 86), (blockIndex 156), mark86, mark156, template233, [
       (EN.Certificate.SharedKeys.v31136, maskMove265), (EN.Certificate.SharedKeys.v38099,
       maskMove778)]⟩,
     ⟨(blockIndex 86), (blockIndex 157), mark86, mark157, template233, [
       (EN.Certificate.SharedKeys.v31142, maskMove265), (EN.Certificate.SharedKeys.v38094,
       maskMove779)]⟩,
     ⟨(blockIndex 86), (blockIndex 158), mark86, mark158, template233, [
       (EN.Certificate.SharedKeys.v31139, maskMove266), (EN.Certificate.SharedKeys.v38101,
       maskMove779)]⟩] (by checked_rfl)

end Representatives7456

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives7488


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0007

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 86), (blockIndex 159), mark86, mark159, template233, [
      (EN.Certificate.SharedKeys.v31144, maskMove266), (EN.Certificate.SharedKeys.v38096,
      maskMove781)]⟩,
     ⟨(blockIndex 86), (blockIndex 160), mark86, mark160, template233, [
       (EN.Certificate.SharedKeys.v31148, maskMove265), (EN.Certificate.SharedKeys.v38103,
       maskMove779)]⟩,
     ⟨(blockIndex 86), (blockIndex 161), mark86, mark161, template234, [
       (EN.Certificate.SharedKeys.v31253, maskMove271), (EN.Certificate.SharedKeys.v38111,
       maskMove788)]⟩,
     ⟨(blockIndex 86), (blockIndex 162), mark86, mark162, template234, [
       (EN.Certificate.SharedKeys.v31255, maskMove273), (EN.Certificate.SharedKeys.v38113,
       maskMove792)]⟩,
     ⟨(blockIndex 86), (blockIndex 163), mark86, mark163, template234, [
       (EN.Certificate.SharedKeys.v31264, maskMove271), (EN.Certificate.SharedKeys.v38119,
       maskMove787)]⟩,
     ⟨(blockIndex 86), (blockIndex 164), mark86, mark164, template234, [
       (EN.Certificate.SharedKeys.v31275, maskMove271), (EN.Certificate.SharedKeys.v38122,
       maskMove788)]⟩,
     ⟨(blockIndex 86), (blockIndex 165), mark86, mark165, template234, [
       (EN.Certificate.SharedKeys.v31264, maskMove272), (EN.Certificate.SharedKeys.v38113,
       maskMove794)]⟩,
     ⟨(blockIndex 86), (blockIndex 166), mark86, mark166, template234, [
       (EN.Certificate.SharedKeys.v31279, maskMove271), (EN.Certificate.SharedKeys.v38125,
       maskMove788)]⟩,
     ⟨(blockIndex 86), (blockIndex 167), mark86, mark167, template234, [
       (EN.Certificate.SharedKeys.v31283, maskMove271), (EN.Certificate.SharedKeys.v38128,
       maskMove787)]⟩,
     ⟨(blockIndex 86), (blockIndex 168), mark86, mark168, template234, [
       (EN.Certificate.SharedKeys.v31283, maskMove272), (EN.Certificate.SharedKeys.v38125,
       maskMove790)]⟩,
     ⟨(blockIndex 86), (blockIndex 169), mark86, mark169, template234, [
       (EN.Certificate.SharedKeys.v31286, maskMove273), (EN.Certificate.SharedKeys.v38130,
       maskMove788)]⟩,
     ⟨(blockIndex 86), (blockIndex 170), mark86, mark170, template234, [
       (EN.Certificate.SharedKeys.v31286, maskMove274), (EN.Certificate.SharedKeys.v38126,
       maskMove796)]⟩,
     ⟨(blockIndex 86), (blockIndex 171), mark86, mark171, template234, [
       (EN.Certificate.SharedKeys.v31290, maskMove271), (EN.Certificate.SharedKeys.v38130,
       maskMove790)]⟩,
     ⟨(blockIndex 86), (blockIndex 172), mark86, mark172, template235, [
       (EN.Certificate.SharedKeys.v09389, maskMove32)]⟩,
     ⟨(blockIndex 86), (blockIndex 173), mark86, mark173, template236, [
       (EN.Certificate.SharedKeys.v34755, maskMove315), (EN.Certificate.SharedKeys.v38618,
       maskMove849)]⟩,
     ⟨(blockIndex 86), (blockIndex 174), mark86, mark174, template235, [
       (EN.Certificate.SharedKeys.v09396, maskMove34)]⟩,
     ⟨(blockIndex 86), (blockIndex 175), mark86, mark175, template236, [
       (EN.Certificate.SharedKeys.v34756, maskMove317), (EN.Certificate.SharedKeys.v38620,
       maskMove850)]⟩,
     ⟨(blockIndex 86), (blockIndex 176), mark86, mark176, template235, [
       (EN.Certificate.SharedKeys.v09433, maskMove31)]⟩,
     ⟨(blockIndex 86), (blockIndex 177), mark86, mark177, template236, [
       (EN.Certificate.SharedKeys.v34767, maskMove314), (EN.Certificate.SharedKeys.v38635,
       maskMove849)]⟩,
     ⟨(blockIndex 86), (blockIndex 178), mark86, mark178, template235, [
       (EN.Certificate.SharedKeys.v09450, maskMove32)]⟩,
     ⟨(blockIndex 86), (blockIndex 179), mark86, mark179, template236, [
       (EN.Certificate.SharedKeys.v34761, maskMove315), (EN.Certificate.SharedKeys.v38641,
       maskMove849)]⟩,
     ⟨(blockIndex 86), (blockIndex 180), mark86, mark180, template235, [
       (EN.Certificate.SharedKeys.v09462, maskMove32)]⟩,
     ⟨(blockIndex 86), (blockIndex 181), mark86, mark181, template236, [
       (EN.Certificate.SharedKeys.v34770, maskMove315), (EN.Certificate.SharedKeys.v38653,
       maskMove849)]⟩,
     ⟨(blockIndex 86), (blockIndex 182), mark86, mark182, template235, [
       (EN.Certificate.SharedKeys.v09476, maskMove31)]⟩,
     ⟨(blockIndex 86), (blockIndex 183), mark86, mark183, template236, [
       (EN.Certificate.SharedKeys.v34773, maskMove314), (EN.Certificate.SharedKeys.v38656,
       maskMove849)]⟩,
     ⟨(blockIndex 86), (blockIndex 184), mark86, mark184, template235, [
       (EN.Certificate.SharedKeys.v09488, maskMove32)]⟩,
     ⟨(blockIndex 86), (blockIndex 185), mark86, mark185, template236, [
       (EN.Certificate.SharedKeys.v34775, maskMove315), (EN.Certificate.SharedKeys.v38658,
       maskMove849)]⟩,
     ⟨(blockIndex 86), (blockIndex 186), mark86, mark186, template236, [
       (EN.Certificate.SharedKeys.v34776, maskMove315), (EN.Certificate.SharedKeys.v38650,
       maskMove849)]⟩,
     ⟨(blockIndex 86), (blockIndex 187), mark86, mark187, template237, [
       (EN.Certificate.SharedKeys.v34839, maskMove323), (EN.Certificate.SharedKeys.v38679,
       maskMove853)]⟩,
     ⟨(blockIndex 86), (blockIndex 188), mark86, mark188, template237, [
       (EN.Certificate.SharedKeys.v34840, maskMove326), (EN.Certificate.SharedKeys.v38681,
       maskMove854)]⟩,
     ⟨(blockIndex 86), (blockIndex 189), mark86, mark189, template237, [
       (EN.Certificate.SharedKeys.v34852, maskMove321), (EN.Certificate.SharedKeys.v38696,
       maskMove853)]⟩,
     ⟨(blockIndex 86), (blockIndex 190), mark86, mark190, template237, [
       (EN.Certificate.SharedKeys.v34846, maskMove323), (EN.Certificate.SharedKeys.v38702,
       maskMove853)]⟩] (by checked_rfl)

end Representatives7488

namespace Representatives7520


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0007

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 86), (blockIndex 191), mark86, mark191, template237, [
      (EN.Certificate.SharedKeys.v34846, maskMove324), (EN.Certificate.SharedKeys.v38669,
      maskMove853)]⟩,
     ⟨(blockIndex 86), (blockIndex 192), mark86, mark192, template237, [
       (EN.Certificate.SharedKeys.v34855, maskMove323), (EN.Certificate.SharedKeys.v38714,
       maskMove853)]⟩,
     ⟨(blockIndex 86), (blockIndex 193), mark86, mark193, template237, [
       (EN.Certificate.SharedKeys.v34858, maskMove321), (EN.Certificate.SharedKeys.v38717,
       maskMove853)]⟩,
     ⟨(blockIndex 86), (blockIndex 194), mark86, mark194, template237, [
       (EN.Certificate.SharedKeys.v34860, maskMove323), (EN.Certificate.SharedKeys.v38719,
       maskMove853)]⟩,
     ⟨(blockIndex 86), (blockIndex 195), mark86, mark195, template237, [
       (EN.Certificate.SharedKeys.v34861, maskMove323), (EN.Certificate.SharedKeys.v38711,
       maskMove853)]⟩,
     ⟨(blockIndex 86), (blockIndex 196), mark86, mark196, template238, [
       (EN.Certificate.SharedKeys.v35222, maskMove331), (EN.Certificate.SharedKeys.v39614,
       maskMove856)]⟩,
     ⟨(blockIndex 86), (blockIndex 197), mark86, mark197, template238, [
       (EN.Certificate.SharedKeys.v35230, maskMove329), (EN.Certificate.SharedKeys.v39626,
       maskMove856)]⟩,
     ⟨(blockIndex 86), (blockIndex 198), mark86, mark198, template238, [
       (EN.Certificate.SharedKeys.v35242, maskMove328), (EN.Certificate.SharedKeys.v39647,
       maskMove856)]⟩,
     ⟨(blockIndex 86), (blockIndex 199), mark86, mark199, template238, [
       (EN.Certificate.SharedKeys.v35236, maskMove329), (EN.Certificate.SharedKeys.v39656,
       maskMove856)]⟩,
     ⟨(blockIndex 86), (blockIndex 200), mark86, mark200, template238, [
       (EN.Certificate.SharedKeys.v35227, maskMove331), (EN.Certificate.SharedKeys.v39682,
       maskMove856)]⟩,
     ⟨(blockIndex 86), (blockIndex 201), mark86, mark201, template238, [
       (EN.Certificate.SharedKeys.v35240, maskMove330), (EN.Certificate.SharedKeys.v39687,
       maskMove856)]⟩,
     ⟨(blockIndex 86), (blockIndex 202), mark86, mark202, template238, [
       (EN.Certificate.SharedKeys.v35234, maskMove331), (EN.Certificate.SharedKeys.v39664,
       maskMove856)]⟩,
     ⟨(blockIndex 86), (blockIndex 203), mark86, mark203, template238, [
       (EN.Certificate.SharedKeys.v35244, maskMove331), (EN.Certificate.SharedKeys.v39689,
       maskMove856)]⟩,
     ⟨(blockIndex 86), (blockIndex 204), mark86, mark204, template238, [
       (EN.Certificate.SharedKeys.v35245, maskMove331), (EN.Certificate.SharedKeys.v39677,
       maskMove856)]⟩,
     ⟨(blockIndex 86), (blockIndex 205), mark86, mark205, template239, [
       (EN.Certificate.SharedKeys.v35401, maskMove334), (EN.Certificate.SharedKeys.v39719,
       maskMove858)]⟩,
     ⟨(blockIndex 86), (blockIndex 206), mark86, mark206, template239, [
       (EN.Certificate.SharedKeys.v35410, maskMove334), (EN.Certificate.SharedKeys.v39731,
       maskMove858)]⟩,
     ⟨(blockIndex 86), (blockIndex 207), mark86, mark207, template239, [
       (EN.Certificate.SharedKeys.v35433, maskMove333), (EN.Certificate.SharedKeys.v39752,
       maskMove858)]⟩,
     ⟨(blockIndex 86), (blockIndex 208), mark86, mark208, template239, [
       (EN.Certificate.SharedKeys.v35425, maskMove334), (EN.Certificate.SharedKeys.v39761,
       maskMove858)]⟩,
     ⟨(blockIndex 86), (blockIndex 209), mark86, mark209, template239, [
       (EN.Certificate.SharedKeys.v35418, maskMove334), (EN.Certificate.SharedKeys.v39706,
       maskMove858)]⟩,
     ⟨(blockIndex 86), (blockIndex 210), mark86, mark210, template239, [
       (EN.Certificate.SharedKeys.v35439, maskMove334), (EN.Certificate.SharedKeys.v39787,
       maskMove858)]⟩,
     ⟨(blockIndex 86), (blockIndex 211), mark86, mark211, template239, [
       (EN.Certificate.SharedKeys.v35447, maskMove333), (EN.Certificate.SharedKeys.v39792,
       maskMove858)]⟩,
     ⟨(blockIndex 86), (blockIndex 212), mark86, mark212, template239, [
       (EN.Certificate.SharedKeys.v35443, maskMove334), (EN.Certificate.SharedKeys.v39769,
       maskMove858)]⟩,
     ⟨(blockIndex 86), (blockIndex 213), mark86, mark213, template239, [
       (EN.Certificate.SharedKeys.v35449, maskMove334), (EN.Certificate.SharedKeys.v39794,
       maskMove858)]⟩,
     ⟨(blockIndex 86), (blockIndex 214), mark86, mark214, template239, [
       (EN.Certificate.SharedKeys.v35450, maskMove334), (EN.Certificate.SharedKeys.v39782,
       maskMove858)]⟩,
     ⟨(blockIndex 86), (blockIndex 215), mark86, mark215, template240, [
       (EN.Certificate.SharedKeys.v35231, maskMove350), (EN.Certificate.SharedKeys.v39628,
       maskMove876)]⟩,
     ⟨(blockIndex 86), (blockIndex 216), mark86, mark216, template240, [
       (EN.Certificate.SharedKeys.v35223, maskMove350), (EN.Certificate.SharedKeys.v39616,
       maskMove876)]⟩,
     ⟨(blockIndex 86), (blockIndex 217), mark86, mark217, template240, [
       (EN.Certificate.SharedKeys.v35244, maskMove349), (EN.Certificate.SharedKeys.v39649,
       maskMove876)]⟩,
     ⟨(blockIndex 86), (blockIndex 218), mark86, mark218, template240, [
       (EN.Certificate.SharedKeys.v35237, maskMove350), (EN.Certificate.SharedKeys.v39658,
       maskMove876)]⟩,
     ⟨(blockIndex 86), (blockIndex 219), mark86, mark219, template240, [
       (EN.Certificate.SharedKeys.v35231, maskMove352), (EN.Certificate.SharedKeys.v39684,
       maskMove876)]⟩,
     ⟨(blockIndex 86), (blockIndex 220), mark86, mark220, template240, [
       (EN.Certificate.SharedKeys.v35247, maskMove349), (EN.Certificate.SharedKeys.v39694,
       maskMove876)]⟩,
     ⟨(blockIndex 86), (blockIndex 221), mark86, mark221, template240, [
       (EN.Certificate.SharedKeys.v35244, maskMove351), (EN.Certificate.SharedKeys.v39691,
       maskMove876)]⟩,
     ⟨(blockIndex 86), (blockIndex 222), mark86, mark222, template240, [
       (EN.Certificate.SharedKeys.v35237, maskMove352), (EN.Certificate.SharedKeys.v39666,
       maskMove876)]⟩] (by checked_rfl)

end Representatives7520

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives7552


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0007

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 86), (blockIndex 223), mark86, mark223, template240, [
      (EN.Certificate.SharedKeys.v35248, maskMove350), (EN.Certificate.SharedKeys.v39679,
      maskMove876)]⟩,
     ⟨(blockIndex 86), (blockIndex 224), mark86, mark224, template241, [
       (EN.Certificate.SharedKeys.v35411, maskMove355), (EN.Certificate.SharedKeys.v39733,
       maskMove878)]⟩,
     ⟨(blockIndex 86), (blockIndex 225), mark86, mark225, template241, [
       (EN.Certificate.SharedKeys.v35402, maskMove355), (EN.Certificate.SharedKeys.v39721,
       maskMove878)]⟩,
     ⟨(blockIndex 86), (blockIndex 226), mark86, mark226, template241, [
       (EN.Certificate.SharedKeys.v35435, maskMove354), (EN.Certificate.SharedKeys.v39754,
       maskMove878)]⟩,
     ⟨(blockIndex 86), (blockIndex 227), mark86, mark227, template241, [
       (EN.Certificate.SharedKeys.v35426, maskMove355), (EN.Certificate.SharedKeys.v39763,
       maskMove878)]⟩,
     ⟨(blockIndex 86), (blockIndex 228), mark86, mark228, template241, [
       (EN.Certificate.SharedKeys.v35419, maskMove355), (EN.Certificate.SharedKeys.v39708,
       maskMove878)]⟩,
     ⟨(blockIndex 86), (blockIndex 229), mark86, mark229, template241, [
       (EN.Certificate.SharedKeys.v35440, maskMove355), (EN.Certificate.SharedKeys.v39789,
       maskMove878)]⟩,
     ⟨(blockIndex 86), (blockIndex 230), mark86, mark230, template241, [
       (EN.Certificate.SharedKeys.v35452, maskMove354), (EN.Certificate.SharedKeys.v39799,
       maskMove878)]⟩,
     ⟨(blockIndex 86), (blockIndex 231), mark86, mark231, template241, [
       (EN.Certificate.SharedKeys.v35449, maskMove354), (EN.Certificate.SharedKeys.v39796,
       maskMove878)]⟩,
     ⟨(blockIndex 86), (blockIndex 232), mark86, mark232, template241, [
       (EN.Certificate.SharedKeys.v35444, maskMove355), (EN.Certificate.SharedKeys.v39771,
       maskMove878)]⟩,
     ⟨(blockIndex 86), (blockIndex 233), mark86, mark233, template241, [
       (EN.Certificate.SharedKeys.v35453, maskMove355), (EN.Certificate.SharedKeys.v39784,
       maskMove878)]⟩,
     ⟨(blockIndex 86), (blockIndex 234), mark86, mark234, template242, [
       (EN.Certificate.SharedKeys.v35966, maskMove359), (EN.Certificate.SharedKeys.v40210,
       maskMove883)]⟩,
     ⟨(blockIndex 86), (blockIndex 235), mark86, mark235, template242, [
       (EN.Certificate.SharedKeys.v35968, maskMove361), (EN.Certificate.SharedKeys.v40212,
       maskMove884)]⟩,
     ⟨(blockIndex 86), (blockIndex 236), mark86, mark236, template242, [
       (EN.Certificate.SharedKeys.v35981, maskMove358), (EN.Certificate.SharedKeys.v40229,
       maskMove883)]⟩,
     ⟨(blockIndex 86), (blockIndex 237), mark86, mark237, template242, [
       (EN.Certificate.SharedKeys.v35974, maskMove359), (EN.Certificate.SharedKeys.v40236,
       maskMove883)]⟩,
     ⟨(blockIndex 86), (blockIndex 238), mark86, mark238, template242, [
       (EN.Certificate.SharedKeys.v35985, maskMove359), (EN.Certificate.SharedKeys.v40257,
       maskMove883)]⟩,
     ⟨(blockIndex 86), (blockIndex 239), mark86, mark239, template242, [
       (EN.Certificate.SharedKeys.v35993, maskMove358), (EN.Certificate.SharedKeys.v40260,
       maskMove883)]⟩,
     ⟨(blockIndex 86), (blockIndex 240), mark86, mark240, template242, [
       (EN.Certificate.SharedKeys.v35988, maskMove359), (EN.Certificate.SharedKeys.v40243,
       maskMove883)]⟩,
     ⟨(blockIndex 86), (blockIndex 241), mark86, mark241, template242, [
       (EN.Certificate.SharedKeys.v35995, maskMove359), (EN.Certificate.SharedKeys.v40262,
       maskMove883)]⟩,
     ⟨(blockIndex 86), (blockIndex 242), mark86, mark242, template242, [
       (EN.Certificate.SharedKeys.v35990, maskMove361), (EN.Certificate.SharedKeys.v40245,
       maskMove884)]⟩,
     ⟨(blockIndex 86), (blockIndex 243), mark86, mark243, template242, [
       (EN.Certificate.SharedKeys.v35996, maskMove359), (EN.Certificate.SharedKeys.v40254,
       maskMove883)]⟩,
     ⟨(blockIndex 86), (blockIndex 244), mark86, mark244, template243, [
       (EN.Certificate.SharedKeys.v36101, maskMove365), (EN.Certificate.SharedKeys.v40286,
       maskMove889)]⟩,
     ⟨(blockIndex 86), (blockIndex 245), mark86, mark245, template243, [
       (EN.Certificate.SharedKeys.v36103, maskMove367), (EN.Certificate.SharedKeys.v40288,
       maskMove890)]⟩,
     ⟨(blockIndex 86), (blockIndex 246), mark86, mark246, template243, [
       (EN.Certificate.SharedKeys.v36123, maskMove364), (EN.Certificate.SharedKeys.v40305,
       maskMove889)]⟩,
     ⟨(blockIndex 86), (blockIndex 247), mark86, mark247, template243, [
       (EN.Certificate.SharedKeys.v36116, maskMove365), (EN.Certificate.SharedKeys.v40312,
       maskMove889)]⟩,
     ⟨(blockIndex 86), (blockIndex 248), mark86, mark248, template243, [
       (EN.Certificate.SharedKeys.v36110, maskMove365), (EN.Certificate.SharedKeys.v40274,
       maskMove889)]⟩,
     ⟨(blockIndex 86), (blockIndex 249), mark86, mark249, template243, [
       (EN.Certificate.SharedKeys.v36127, maskMove365), (EN.Certificate.SharedKeys.v40333,
       maskMove889)]⟩,
     ⟨(blockIndex 86), (blockIndex 250), mark86, mark250, template243, [
       (EN.Certificate.SharedKeys.v36135, maskMove364), (EN.Certificate.SharedKeys.v40336,
       maskMove889)]⟩,
     ⟨(blockIndex 86), (blockIndex 251), mark86, mark251, template243, [
       (EN.Certificate.SharedKeys.v36130, maskMove365), (EN.Certificate.SharedKeys.v40319,
       maskMove889)]⟩,
     ⟨(blockIndex 86), (blockIndex 252), mark86, mark252, template243, [
       (EN.Certificate.SharedKeys.v36137, maskMove365), (EN.Certificate.SharedKeys.v40338,
       maskMove889)]⟩,
     ⟨(blockIndex 86), (blockIndex 253), mark86, mark253, template243, [
       (EN.Certificate.SharedKeys.v36132, maskMove367), (EN.Certificate.SharedKeys.v40321,
       maskMove890)]⟩,
     ⟨(blockIndex 86), (blockIndex 254), mark86, mark254, template243, [
       (EN.Certificate.SharedKeys.v36138, maskMove365), (EN.Certificate.SharedKeys.v40330,
       maskMove889)]⟩] (by checked_rfl)

end Representatives7552

namespace Representatives7584


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0007

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 86), (blockIndex 255), mark86, mark255, template244, [
      (EN.Certificate.SharedKeys.v38619, maskMove446), (EN.Certificate.SharedKeys.v40473,
      maskMove960)]⟩,
     ⟨(blockIndex 86), (blockIndex 256), mark86, mark256, template244, [
       (EN.Certificate.SharedKeys.v38621, maskMove447), (EN.Certificate.SharedKeys.v40474,
       maskMove962)]⟩,
     ⟨(blockIndex 86), (blockIndex 257), mark86, mark257, template244, [
       (EN.Certificate.SharedKeys.v38629, maskMove446), (EN.Certificate.SharedKeys.v40483,
       maskMove959)]⟩,
     ⟨(blockIndex 86), (blockIndex 258), mark86, mark258, template244, [
       (EN.Certificate.SharedKeys.v38642, maskMove446), (EN.Certificate.SharedKeys.v40488,
       maskMove960)]⟩,
     ⟨(blockIndex 86), (blockIndex 259), mark86, mark259, template244, [
       (EN.Certificate.SharedKeys.v38654, maskMove446), (EN.Certificate.SharedKeys.v40499,
       maskMove960)]⟩,
     ⟨(blockIndex 86), (blockIndex 260), mark86, mark260, template244, [
       (EN.Certificate.SharedKeys.v38656, maskMove446), (EN.Certificate.SharedKeys.v40501,
       maskMove959)]⟩,
     ⟨(blockIndex 86), (blockIndex 261), mark86, mark261, template244, [
       (EN.Certificate.SharedKeys.v38658, maskMove447), (EN.Certificate.SharedKeys.v40503,
       maskMove960)]⟩,
     ⟨(blockIndex 86), (blockIndex 262), mark86, mark262, template244, [
       (EN.Certificate.SharedKeys.v38647, maskMove446), (EN.Certificate.SharedKeys.v40494,
       maskMove959)]⟩,
     ⟨(blockIndex 86), (blockIndex 263), mark86, mark263, template244, [
       (EN.Certificate.SharedKeys.v38651, maskMove446), (EN.Certificate.SharedKeys.v40497,
       maskMove960)]⟩,
     ⟨(blockIndex 86), (blockIndex 264), mark86, mark264, template245, [
       (EN.Certificate.SharedKeys.v38680, maskMove450), (EN.Certificate.SharedKeys.v40519,
       maskMove966)]⟩,
     ⟨(blockIndex 86), (blockIndex 265), mark86, mark265, template245, [
       (EN.Certificate.SharedKeys.v38682, maskMove451), (EN.Certificate.SharedKeys.v40520,
       maskMove968)]⟩,
     ⟨(blockIndex 86), (blockIndex 266), mark86, mark266, template245, [
       (EN.Certificate.SharedKeys.v38690, maskMove450), (EN.Certificate.SharedKeys.v40529,
       maskMove965)]⟩,
     ⟨(blockIndex 86), (blockIndex 267), mark86, mark267, template245, [
       (EN.Certificate.SharedKeys.v38703, maskMove450), (EN.Certificate.SharedKeys.v40534,
       maskMove966)]⟩,
     ⟨(blockIndex 86), (blockIndex 268), mark86, mark268, template245, [
       (EN.Certificate.SharedKeys.v38670, maskMove450), (EN.Certificate.SharedKeys.v40511,
       maskMove966)]⟩,
     ⟨(blockIndex 86), (blockIndex 269), mark86, mark269, template245, [
       (EN.Certificate.SharedKeys.v38715, maskMove450), (EN.Certificate.SharedKeys.v40545,
       maskMove966)]⟩,
     ⟨(blockIndex 86), (blockIndex 270), mark86, mark270, template245, [
       (EN.Certificate.SharedKeys.v38717, maskMove450), (EN.Certificate.SharedKeys.v40547,
       maskMove965)]⟩,
     ⟨(blockIndex 86), (blockIndex 271), mark86, mark271, template245, [
       (EN.Certificate.SharedKeys.v38719, maskMove451), (EN.Certificate.SharedKeys.v40549,
       maskMove966)]⟩,
     ⟨(blockIndex 86), (blockIndex 272), mark86, mark272, template245, [
       (EN.Certificate.SharedKeys.v38708, maskMove450), (EN.Certificate.SharedKeys.v40540,
       maskMove965)]⟩,
     ⟨(blockIndex 86), (blockIndex 273), mark86, mark273, template245, [
       (EN.Certificate.SharedKeys.v38712, maskMove450), (EN.Certificate.SharedKeys.v40543,
       maskMove966)]⟩,
     ⟨(blockIndex 86), (blockIndex 274), mark86, mark274, template246, [
       (EN.Certificate.SharedKeys.v39615, maskMove453), (EN.Certificate.SharedKeys.v40701,
       maskMove971)]⟩,
     ⟨(blockIndex 86), (blockIndex 275), mark86, mark275, template246, [
       (EN.Certificate.SharedKeys.v39627, maskMove453), (EN.Certificate.SharedKeys.v40710,
       maskMove971)]⟩,
     ⟨(blockIndex 86), (blockIndex 276), mark86, mark276, template246, [
       (EN.Certificate.SharedKeys.v39638, maskMove453), (EN.Certificate.SharedKeys.v40721,
       maskMove970)]⟩,
     ⟨(blockIndex 86), (blockIndex 277), mark86, mark277, template246, [
       (EN.Certificate.SharedKeys.v39657, maskMove453), (EN.Certificate.SharedKeys.v40729,
       maskMove971)]⟩,
     ⟨(blockIndex 86), (blockIndex 278), mark86, mark278, template246, [
       (EN.Certificate.SharedKeys.v39683, maskMove453), (EN.Certificate.SharedKeys.v40750,
       maskMove971)]⟩,
     ⟨(blockIndex 86), (blockIndex 279), mark86, mark279, template246, [
       (EN.Certificate.SharedKeys.v39687, maskMove453), (EN.Certificate.SharedKeys.v40753,
       maskMove970)]⟩,
     ⟨(blockIndex 86), (blockIndex 280), mark86, mark280, template246, [
       (EN.Certificate.SharedKeys.v39665, maskMove453), (EN.Certificate.SharedKeys.v40735,
       maskMove971)]⟩,
     ⟨(blockIndex 86), (blockIndex 281), mark86, mark281, template246, [
       (EN.Certificate.SharedKeys.v39691, maskMove453), (EN.Certificate.SharedKeys.v40755,
       maskMove971)]⟩,
     ⟨(blockIndex 86), (blockIndex 282), mark86, mark282, template246, [
       (EN.Certificate.SharedKeys.v39672, maskMove453), (EN.Certificate.SharedKeys.v40742,
       maskMove970)]⟩,
     ⟨(blockIndex 86), (blockIndex 283), mark86, mark283, template246, [
       (EN.Certificate.SharedKeys.v39678, maskMove453), (EN.Certificate.SharedKeys.v40747,
       maskMove971)]⟩,
     ⟨(blockIndex 86), (blockIndex 284), mark86, mark284, template247, [
       (EN.Certificate.SharedKeys.v39720, maskMove456), (EN.Certificate.SharedKeys.v40777,
       maskMove974)]⟩,
     ⟨(blockIndex 86), (blockIndex 285), mark86, mark285, template247, [
       (EN.Certificate.SharedKeys.v39732, maskMove456), (EN.Certificate.SharedKeys.v40786,
       maskMove974)]⟩,
     ⟨(blockIndex 86), (blockIndex 286), mark86, mark286, template247, [
       (EN.Certificate.SharedKeys.v39743, maskMove456), (EN.Certificate.SharedKeys.v40797,
       maskMove973)]⟩] (by checked_rfl)

end Representatives7584

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives7616


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0007

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 86), (blockIndex 287), mark86, mark287, template247, [
      (EN.Certificate.SharedKeys.v39762, maskMove456), (EN.Certificate.SharedKeys.v40805,
      maskMove974)]⟩,
     ⟨(blockIndex 86), (blockIndex 288), mark86, mark288, template247, [
       (EN.Certificate.SharedKeys.v39707, maskMove456), (EN.Certificate.SharedKeys.v40767,
       maskMove974)]⟩,
     ⟨(blockIndex 86), (blockIndex 289), mark86, mark289, template247, [
       (EN.Certificate.SharedKeys.v39788, maskMove456), (EN.Certificate.SharedKeys.v40826,
       maskMove974)]⟩,
     ⟨(blockIndex 86), (blockIndex 290), mark86, mark290, template247, [
       (EN.Certificate.SharedKeys.v39792, maskMove456), (EN.Certificate.SharedKeys.v40829,
       maskMove973)]⟩,
     ⟨(blockIndex 86), (blockIndex 291), mark86, mark291, template247, [
       (EN.Certificate.SharedKeys.v39770, maskMove456), (EN.Certificate.SharedKeys.v40811,
       maskMove974)]⟩,
     ⟨(blockIndex 86), (blockIndex 292), mark86, mark292, template247, [
       (EN.Certificate.SharedKeys.v39796, maskMove456), (EN.Certificate.SharedKeys.v40831,
       maskMove974)]⟩,
     ⟨(blockIndex 86), (blockIndex 293), mark86, mark293, template247, [
       (EN.Certificate.SharedKeys.v39777, maskMove456), (EN.Certificate.SharedKeys.v40818,
       maskMove973)]⟩,
     ⟨(blockIndex 86), (blockIndex 294), mark86, mark294, template247, [
       (EN.Certificate.SharedKeys.v39783, maskMove456), (EN.Certificate.SharedKeys.v40823,
       maskMove974)]⟩,
     ⟨(blockIndex 86), (blockIndex 295), mark86, mark295, template248, [
       (EN.Certificate.SharedKeys.v39629, maskMove484), (EN.Certificate.SharedKeys.v40711,
       maskMove1015)]⟩,
     ⟨(blockIndex 86), (blockIndex 296), mark86, mark296, template248, [
       (EN.Certificate.SharedKeys.v39617, maskMove484), (EN.Certificate.SharedKeys.v40702,
       maskMove1015)]⟩,
     ⟨(blockIndex 86), (blockIndex 297), mark86, mark297, template248, [
       (EN.Certificate.SharedKeys.v39640, maskMove484), (EN.Certificate.SharedKeys.v40723,
       maskMove1014)]⟩,
     ⟨(blockIndex 86), (blockIndex 298), mark86, mark298, template248, [
       (EN.Certificate.SharedKeys.v39659, maskMove484), (EN.Certificate.SharedKeys.v40730,
       maskMove1015)]⟩,
     ⟨(blockIndex 86), (blockIndex 299), mark86, mark299, template248, [
       (EN.Certificate.SharedKeys.v39685, maskMove484), (EN.Certificate.SharedKeys.v40751,
       maskMove1015)]⟩,
     ⟨(blockIndex 86), (blockIndex 300), mark86, mark300, template248, [
       (EN.Certificate.SharedKeys.v39694, maskMove484), (EN.Certificate.SharedKeys.v40757,
       maskMove1014)]⟩,
     ⟨(blockIndex 86), (blockIndex 301), mark86, mark301, template248, [
       (EN.Certificate.SharedKeys.v39689, maskMove484), (EN.Certificate.SharedKeys.v40755,
       maskMove1014)]⟩,
     ⟨(blockIndex 86), (blockIndex 302), mark86, mark302, template248, [
       (EN.Certificate.SharedKeys.v39667, maskMove484), (EN.Certificate.SharedKeys.v40736,
       maskMove1015)]⟩,
     ⟨(blockIndex 86), (blockIndex 303), mark86, mark303, template248, [
       (EN.Certificate.SharedKeys.v39674, maskMove484), (EN.Certificate.SharedKeys.v40744,
       maskMove1014)]⟩,
     ⟨(blockIndex 86), (blockIndex 304), mark86, mark304, template248, [
       (EN.Certificate.SharedKeys.v39680, maskMove484), (EN.Certificate.SharedKeys.v40748,
       maskMove1015)]⟩,
     ⟨(blockIndex 86), (blockIndex 305), mark86, mark305, template249, [
       (EN.Certificate.SharedKeys.v39734, maskMove487), (EN.Certificate.SharedKeys.v40787,
       maskMove1018)]⟩,
     ⟨(blockIndex 86), (blockIndex 306), mark86, mark306, template249, [
       (EN.Certificate.SharedKeys.v39722, maskMove487), (EN.Certificate.SharedKeys.v40778,
       maskMove1018)]⟩,
     ⟨(blockIndex 86), (blockIndex 307), mark86, mark307, template249, [
       (EN.Certificate.SharedKeys.v39745, maskMove487), (EN.Certificate.SharedKeys.v40799,
       maskMove1017)]⟩,
     ⟨(blockIndex 86), (blockIndex 308), mark86, mark308, template249, [
       (EN.Certificate.SharedKeys.v39764, maskMove487), (EN.Certificate.SharedKeys.v40806,
       maskMove1018)]⟩,
     ⟨(blockIndex 86), (blockIndex 309), mark86, mark309, template249, [
       (EN.Certificate.SharedKeys.v39709, maskMove487), (EN.Certificate.SharedKeys.v40768,
       maskMove1018)]⟩,
     ⟨(blockIndex 86), (blockIndex 310), mark86, mark310, template249, [
       (EN.Certificate.SharedKeys.v39790, maskMove487), (EN.Certificate.SharedKeys.v40827,
       maskMove1018)]⟩,
     ⟨(blockIndex 86), (blockIndex 311), mark86, mark311, template249, [
       (EN.Certificate.SharedKeys.v39799, maskMove487), (EN.Certificate.SharedKeys.v40833,
       maskMove1017)]⟩,
     ⟨(blockIndex 86), (blockIndex 312), mark86, mark312, template249, [
       (EN.Certificate.SharedKeys.v39794, maskMove487), (EN.Certificate.SharedKeys.v40831,
       maskMove1017)]⟩,
     ⟨(blockIndex 86), (blockIndex 313), mark86, mark313, template249, [
       (EN.Certificate.SharedKeys.v39772, maskMove487), (EN.Certificate.SharedKeys.v40812,
       maskMove1018)]⟩,
     ⟨(blockIndex 86), (blockIndex 314), mark86, mark314, template249, [
       (EN.Certificate.SharedKeys.v39779, maskMove487), (EN.Certificate.SharedKeys.v40820,
       maskMove1017)]⟩,
     ⟨(blockIndex 86), (blockIndex 315), mark86, mark315, template249, [
       (EN.Certificate.SharedKeys.v39785, maskMove487), (EN.Certificate.SharedKeys.v40824,
       maskMove1018)]⟩,
     ⟨(blockIndex 86), (blockIndex 316), mark86, mark316, template250, [
       (EN.Certificate.SharedKeys.v40211, maskMove492), (EN.Certificate.SharedKeys.v40843,
       maskMove1022)]⟩,
     ⟨(blockIndex 86), (blockIndex 317), mark86, mark317, template250, [
       (EN.Certificate.SharedKeys.v40213, maskMove493), (EN.Certificate.SharedKeys.v40844,
       maskMove1024)]⟩,
     ⟨(blockIndex 86), (blockIndex 318), mark86, mark318, template250, [
       (EN.Certificate.SharedKeys.v40222, maskMove492), (EN.Certificate.SharedKeys.v40853,
       maskMove1021)]⟩] (by checked_rfl)

end Representatives7616

namespace Representatives7648


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part014

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0007

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 86), (blockIndex 319), mark86, mark319, template250, [
      (EN.Certificate.SharedKeys.v40237, maskMove492), (EN.Certificate.SharedKeys.v40857,
      maskMove1022)]⟩,
     ⟨(blockIndex 86), (blockIndex 320), mark86, mark320, template250, [
       (EN.Certificate.SharedKeys.v40258, maskMove492), (EN.Certificate.SharedKeys.v40859,
       maskMove1022)]⟩,
     ⟨(blockIndex 86), (blockIndex 321), mark86, mark321, template250, [
       (EN.Certificate.SharedKeys.v40260, maskMove492), (EN.Certificate.SharedKeys.v40861,
       maskMove1021)]⟩,
     ⟨(blockIndex 86), (blockIndex 322), mark86, mark322, template250, [
       (EN.Certificate.SharedKeys.v40244, maskMove492), (EN.Certificate.SharedKeys.v40843,
       maskMove1026)]⟩,
     ⟨(blockIndex 86), (blockIndex 323), mark86, mark323, template250, [
       (EN.Certificate.SharedKeys.v40262, maskMove493), (EN.Certificate.SharedKeys.v40863,
       maskMove1022)]⟩,
     ⟨(blockIndex 86), (blockIndex 324), mark86, mark324, template250, [
       (EN.Certificate.SharedKeys.v40246, maskMove493), (EN.Certificate.SharedKeys.v40844,
       maskMove1028)]⟩,
     ⟨(blockIndex 86), (blockIndex 325), mark86, mark325, template250, [
       (EN.Certificate.SharedKeys.v40251, maskMove492), (EN.Certificate.SharedKeys.v40853,
       maskMove1025)]⟩,
     ⟨(blockIndex 86), (blockIndex 326), mark86, mark326, template250, [
       (EN.Certificate.SharedKeys.v40255, maskMove492), (EN.Certificate.SharedKeys.v40857,
       maskMove1026)]⟩,
     ⟨(blockIndex 86), (blockIndex 327), mark86, mark327, template251, [
       (EN.Certificate.SharedKeys.v40287, maskMove500), (EN.Certificate.SharedKeys.v40879,
       maskMove1032)]⟩,
     ⟨(blockIndex 86), (blockIndex 328), mark86, mark328, template251, [
       (EN.Certificate.SharedKeys.v40289, maskMove501), (EN.Certificate.SharedKeys.v40880,
       maskMove1034)]⟩,
     ⟨(blockIndex 86), (blockIndex 329), mark86, mark329, template251, [
       (EN.Certificate.SharedKeys.v40298, maskMove500), (EN.Certificate.SharedKeys.v40889,
       maskMove1031)]⟩,
     ⟨(blockIndex 86), (blockIndex 330), mark86, mark330, template251, [
       (EN.Certificate.SharedKeys.v40313, maskMove500), (EN.Certificate.SharedKeys.v40893,
       maskMove1032)]⟩,
     ⟨(blockIndex 86), (blockIndex 331), mark86, mark331, template251, [
       (EN.Certificate.SharedKeys.v40275, maskMove500), (EN.Certificate.SharedKeys.v40869,
       maskMove1032)]⟩,
     ⟨(blockIndex 86), (blockIndex 332), mark86, mark332, template251, [
       (EN.Certificate.SharedKeys.v40334, maskMove500), (EN.Certificate.SharedKeys.v40895,
       maskMove1032)]⟩,
     ⟨(blockIndex 86), (blockIndex 333), mark86, mark333, template251, [
       (EN.Certificate.SharedKeys.v40336, maskMove500), (EN.Certificate.SharedKeys.v40897,
       maskMove1031)]⟩,
     ⟨(blockIndex 86), (blockIndex 334), mark86, mark334, template251, [
       (EN.Certificate.SharedKeys.v40320, maskMove500), (EN.Certificate.SharedKeys.v40879,
       maskMove1036)]⟩,
     ⟨(blockIndex 86), (blockIndex 335), mark86, mark335, template251, [
       (EN.Certificate.SharedKeys.v40338, maskMove501), (EN.Certificate.SharedKeys.v40899,
       maskMove1032)]⟩,
     ⟨(blockIndex 86), (blockIndex 336), mark86, mark336, template251, [
       (EN.Certificate.SharedKeys.v40322, maskMove501), (EN.Certificate.SharedKeys.v40880,
       maskMove1038)]⟩,
     ⟨(blockIndex 86), (blockIndex 337), mark86, mark337, template251, [
       (EN.Certificate.SharedKeys.v40327, maskMove500), (EN.Certificate.SharedKeys.v40889,
       maskMove1035)]⟩,
     ⟨(blockIndex 86), (blockIndex 338), mark86, mark338, template251, [
       (EN.Certificate.SharedKeys.v40331, maskMove500), (EN.Certificate.SharedKeys.v40893,
       maskMove1036)]⟩,
     ⟨(blockIndex 151), (blockIndex 151), mark151, mark151, template252, [
       (EN.Certificate.SharedKeys.v35870, maskMove275), (EN.Certificate.SharedKeys.v43680,
       maskMove797)]⟩,
     ⟨(blockIndex 151), (blockIndex 152), mark151, mark152, template252, [
       (EN.Certificate.SharedKeys.v35872, maskMove275), (EN.Certificate.SharedKeys.v43681,
       maskMove797)]⟩,
     ⟨(blockIndex 151), (blockIndex 154), mark151, mark154, template252, [
       (EN.Certificate.SharedKeys.v35874, maskMove275), (EN.Certificate.SharedKeys.v43682,
       maskMove797)]⟩,
     ⟨(blockIndex 151), (blockIndex 155), mark151, mark155, template252, [
       (EN.Certificate.SharedKeys.v35865, maskMove275), (EN.Certificate.SharedKeys.v43683,
       maskMove797)]⟩,
     ⟨(blockIndex 151), (blockIndex 157), mark151, mark157, template252, [
       (EN.Certificate.SharedKeys.v35871, maskMove276), (EN.Certificate.SharedKeys.v43684,
       maskMove798)]⟩,
     ⟨(blockIndex 151), (blockIndex 158), mark151, mark158, template252, [
       (EN.Certificate.SharedKeys.v35867, maskMove277), (EN.Certificate.SharedKeys.v43685,
       maskMove797)]⟩,
     ⟨(blockIndex 151), (blockIndex 159), mark151, mark159, template252, [
       (EN.Certificate.SharedKeys.v35873, maskMove276), (EN.Certificate.SharedKeys.v43686,
       maskMove798)]⟩,
     ⟨(blockIndex 151), (blockIndex 161), mark151, mark161, template253, [
       (EN.Certificate.SharedKeys.v37979, maskMove278), (EN.Certificate.SharedKeys.v43703,
       maskMove799)]⟩,
     ⟨(blockIndex 151), (blockIndex 162), mark151, mark162, template253, [
       (EN.Certificate.SharedKeys.v37980, maskMove278), (EN.Certificate.SharedKeys.v43704,
       maskMove799)]⟩,
     ⟨(blockIndex 151), (blockIndex 164), mark151, mark164, template253, [
       (EN.Certificate.SharedKeys.v37982, maskMove278), (EN.Certificate.SharedKeys.v43705,
       maskMove799)]⟩,
     ⟨(blockIndex 151), (blockIndex 165), mark151, mark165, template253, [
       (EN.Certificate.SharedKeys.v37981, maskMove278), (EN.Certificate.SharedKeys.v43704,
       maskMove801)]⟩,
     ⟨(blockIndex 151), (blockIndex 166), mark151, mark166, template253, [
       (EN.Certificate.SharedKeys.v37983, maskMove278), (EN.Certificate.SharedKeys.v43706,
       maskMove799)]⟩] (by checked_rfl)

end Representatives7648

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives7680


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0007

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0008

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 151), (blockIndex 168), mark151, mark168, template253, [
      (EN.Certificate.SharedKeys.v37984, maskMove278), (EN.Certificate.SharedKeys.v43706,
      maskMove801)]⟩,
     ⟨(blockIndex 151), (blockIndex 169), mark151, mark169, template253, [
       (EN.Certificate.SharedKeys.v37986, maskMove278), (EN.Certificate.SharedKeys.v43708,
       maskMove799)]⟩,
     ⟨(blockIndex 151), (blockIndex 170), mark151, mark170, template253, [
       (EN.Certificate.SharedKeys.v37987, maskMove278), (EN.Certificate.SharedKeys.v43708,
       maskMove800)]⟩,
     ⟨(blockIndex 151), (blockIndex 172), mark151, mark172, template254, [
       (EN.Certificate.SharedKeys.v12138, maskMove53)]⟩,
     ⟨(blockIndex 151), (blockIndex 173), mark151, mark173, template255, [
       (EN.Certificate.SharedKeys.v37867, maskMove368), (EN.Certificate.SharedKeys.v44033,
       maskMove891)]⟩,
     ⟨(blockIndex 151), (blockIndex 174), mark151, mark174, template254, [
       (EN.Certificate.SharedKeys.v12144, maskMove53)]⟩,
     ⟨(blockIndex 151), (blockIndex 175), mark151, mark175, template255, [
       (EN.Certificate.SharedKeys.v37869, maskMove368), (EN.Certificate.SharedKeys.v44034,
       maskMove891)]⟩,
     ⟨(blockIndex 151), (blockIndex 178), mark151, mark178, template254, [
       (EN.Certificate.SharedKeys.v12150, maskMove53)]⟩,
     ⟨(blockIndex 151), (blockIndex 179), mark151, mark179, template255, [
       (EN.Certificate.SharedKeys.v37855, maskMove368), (EN.Certificate.SharedKeys.v44035,
       maskMove891)]⟩,
     ⟨(blockIndex 151), (blockIndex 180), mark151, mark180, template254, [
       (EN.Certificate.SharedKeys.v12156, maskMove53)]⟩,
     ⟨(blockIndex 151), (blockIndex 181), mark151, mark181, template255, [
       (EN.Certificate.SharedKeys.v37863, maskMove368), (EN.Certificate.SharedKeys.v44040,
       maskMove891)]⟩,
     ⟨(blockIndex 151), (blockIndex 184), mark151, mark184, template254, [
       (EN.Certificate.SharedKeys.v12169, maskMove53)]⟩,
     ⟨(blockIndex 151), (blockIndex 185), mark151, mark185, template255, [
       (EN.Certificate.SharedKeys.v37865, maskMove370), (EN.Certificate.SharedKeys.v44041,
       maskMove891)]⟩,
     ⟨(blockIndex 151), (blockIndex 186), mark151, mark186, template255, [
       (EN.Certificate.SharedKeys.v37859, maskMove368), (EN.Certificate.SharedKeys.v44037,
       maskMove891)]⟩,
     ⟨(blockIndex 151), (blockIndex 187), mark151, mark187, template256, [
       (EN.Certificate.SharedKeys.v43782, maskMove377), (EN.Certificate.SharedKeys.v44057,
       maskMove897)]⟩,
     ⟨(blockIndex 151), (blockIndex 188), mark151, mark188, template256, [
       (EN.Certificate.SharedKeys.v43783, maskMove377), (EN.Certificate.SharedKeys.v44058,
       maskMove897)]⟩,
     ⟨(blockIndex 151), (blockIndex 190), mark151, mark190, template256, [
       (EN.Certificate.SharedKeys.v43777, maskMove377), (EN.Certificate.SharedKeys.v44059,
       maskMove897)]⟩,
     ⟨(blockIndex 151), (blockIndex 191), mark151, mark191, template256, [
       (EN.Certificate.SharedKeys.v43777, maskMove378), (EN.Certificate.SharedKeys.v44051,
       maskMove897)]⟩,
     ⟨(blockIndex 151), (blockIndex 192), mark151, mark192, template256, [
       (EN.Certificate.SharedKeys.v43785, maskMove377), (EN.Certificate.SharedKeys.v44064,
       maskMove897)]⟩,
     ⟨(blockIndex 151), (blockIndex 194), mark151, mark194, template256, [
       (EN.Certificate.SharedKeys.v43787, maskMove377), (EN.Certificate.SharedKeys.v44065,
       maskMove897)]⟩,
     ⟨(blockIndex 151), (blockIndex 195), mark151, mark195, template256, [
       (EN.Certificate.SharedKeys.v43784, maskMove377), (EN.Certificate.SharedKeys.v44061,
       maskMove897)]⟩,
     ⟨(blockIndex 151), (blockIndex 196), mark151, mark196, template257, [
       (EN.Certificate.SharedKeys.v38622, maskMove391), (EN.Certificate.SharedKeys.v44339,
       maskMove903)]⟩,
     ⟨(blockIndex 151), (blockIndex 197), mark151, mark197, template257, [
       (EN.Certificate.SharedKeys.v38628, maskMove391), (EN.Certificate.SharedKeys.v44340,
       maskMove903)]⟩,
     ⟨(blockIndex 151), (blockIndex 199), mark151, mark199, template257, [
       (EN.Certificate.SharedKeys.v38625, maskMove391), (EN.Certificate.SharedKeys.v44341,
       maskMove903)]⟩,
     ⟨(blockIndex 151), (blockIndex 200), mark151, mark200, template257, [
       (EN.Certificate.SharedKeys.v38612, maskMove391), (EN.Certificate.SharedKeys.v44346,
       maskMove903)]⟩,
     ⟨(blockIndex 151), (blockIndex 202), mark151, mark202, template257, [
       (EN.Certificate.SharedKeys.v38624, maskMove391), (EN.Certificate.SharedKeys.v44342,
       maskMove903)]⟩,
     ⟨(blockIndex 151), (blockIndex 203), mark151, mark203, template257, [
       (EN.Certificate.SharedKeys.v38627, maskMove391), (EN.Certificate.SharedKeys.v44348,
       maskMove903)]⟩,
     ⟨(blockIndex 151), (blockIndex 204), mark151, mark204, template257, [
       (EN.Certificate.SharedKeys.v38626, maskMove391), (EN.Certificate.SharedKeys.v44344,
       maskMove903)]⟩,
     ⟨(blockIndex 151), (blockIndex 205), mark151, mark205, template258, [
       (EN.Certificate.SharedKeys.v43982, maskMove398), (EN.Certificate.SharedKeys.v44411,
       maskMove908)]⟩,
     ⟨(blockIndex 151), (blockIndex 206), mark151, mark206, template258, [
       (EN.Certificate.SharedKeys.v43983, maskMove398), (EN.Certificate.SharedKeys.v44412,
       maskMove908)]⟩,
     ⟨(blockIndex 151), (blockIndex 208), mark151, mark208, template258, [
       (EN.Certificate.SharedKeys.v43984, maskMove398), (EN.Certificate.SharedKeys.v44413,
       maskMove908)]⟩,
     ⟨(blockIndex 151), (blockIndex 209), mark151, mark209, template258, [
       (EN.Certificate.SharedKeys.v43973, maskMove398), (EN.Certificate.SharedKeys.v44401,
       maskMove908)]⟩] (by checked_rfl)

end Representatives7680

namespace Representatives7712


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0008

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 151), (blockIndex 210), mark151, mark210, template258, [
      (EN.Certificate.SharedKeys.v43987, maskMove398), (EN.Certificate.SharedKeys.v44418,
      maskMove908)]⟩,
     ⟨(blockIndex 151), (blockIndex 212), mark151, mark212, template258, [
       (EN.Certificate.SharedKeys.v43985, maskMove398), (EN.Certificate.SharedKeys.v44414,
       maskMove908)]⟩,
     ⟨(blockIndex 151), (blockIndex 213), mark151, mark213, template258, [
       (EN.Certificate.SharedKeys.v43989, maskMove398), (EN.Certificate.SharedKeys.v44420,
       maskMove908)]⟩,
     ⟨(blockIndex 151), (blockIndex 214), mark151, mark214, template258, [
       (EN.Certificate.SharedKeys.v43986, maskMove398), (EN.Certificate.SharedKeys.v44416,
       maskMove908)]⟩,
     ⟨(blockIndex 151), (blockIndex 215), mark151, mark215, template259, [
       (EN.Certificate.SharedKeys.v38655, maskMove404), (EN.Certificate.SharedKeys.v44349,
       maskMove913)]⟩,
     ⟨(blockIndex 151), (blockIndex 216), mark151, mark216, template259, [
       (EN.Certificate.SharedKeys.v38628, maskMove404), (EN.Certificate.SharedKeys.v44340,
       maskMove913)]⟩,
     ⟨(blockIndex 151), (blockIndex 217), mark151, mark217, template259, [
       (EN.Certificate.SharedKeys.v38657, maskMove404), (EN.Certificate.SharedKeys.v44350,
       maskMove913)]⟩,
     ⟨(blockIndex 151), (blockIndex 218), mark151, mark218, template259, [
       (EN.Certificate.SharedKeys.v38646, maskMove404), (EN.Certificate.SharedKeys.v44351,
       maskMove913)]⟩,
     ⟨(blockIndex 151), (blockIndex 219), mark151, mark219, template259, [
       (EN.Certificate.SharedKeys.v38618, maskMove404), (EN.Certificate.SharedKeys.v44356,
       maskMove913)]⟩,
     ⟨(blockIndex 151), (blockIndex 220), mark151, mark220, template259, [
       (EN.Certificate.SharedKeys.v38653, maskMove404), (EN.Certificate.SharedKeys.v44360,
       maskMove913)]⟩,
     ⟨(blockIndex 151), (blockIndex 221), mark151, mark221, template259, [
       (EN.Certificate.SharedKeys.v38620, maskMove405), (EN.Certificate.SharedKeys.v44357,
       maskMove913)]⟩,
     ⟨(blockIndex 151), (blockIndex 222), mark151, mark222, template259, [
       (EN.Certificate.SharedKeys.v38641, maskMove404), (EN.Certificate.SharedKeys.v44352,
       maskMove913)]⟩,
     ⟨(blockIndex 151), (blockIndex 223), mark151, mark223, template259, [
       (EN.Certificate.SharedKeys.v38650, maskMove404), (EN.Certificate.SharedKeys.v44354,
       maskMove913)]⟩,
     ⟨(blockIndex 151), (blockIndex 224), mark151, mark224, template260, [
       (EN.Certificate.SharedKeys.v43991, maskMove412), (EN.Certificate.SharedKeys.v44421,
       maskMove919)]⟩,
     ⟨(blockIndex 151), (blockIndex 225), mark151, mark225, template260, [
       (EN.Certificate.SharedKeys.v43983, maskMove412), (EN.Certificate.SharedKeys.v44412,
       maskMove919)]⟩,
     ⟨(blockIndex 151), (blockIndex 226), mark151, mark226, template260, [
       (EN.Certificate.SharedKeys.v43992, maskMove412), (EN.Certificate.SharedKeys.v44422,
       maskMove919)]⟩,
     ⟨(blockIndex 151), (blockIndex 227), mark151, mark227, template260, [
       (EN.Certificate.SharedKeys.v43993, maskMove412), (EN.Certificate.SharedKeys.v44423,
       maskMove919)]⟩,
     ⟨(blockIndex 151), (blockIndex 228), mark151, mark228, template260, [
       (EN.Certificate.SharedKeys.v43974, maskMove412), (EN.Certificate.SharedKeys.v44402,
       maskMove919)]⟩,
     ⟨(blockIndex 151), (blockIndex 229), mark151, mark229, template260, [
       (EN.Certificate.SharedKeys.v43996, maskMove412), (EN.Certificate.SharedKeys.v44428,
       maskMove919)]⟩,
     ⟨(blockIndex 151), (blockIndex 230), mark151, mark230, template260, [
       (EN.Certificate.SharedKeys.v43999, maskMove412), (EN.Certificate.SharedKeys.v44432,
       maskMove919)]⟩,
     ⟨(blockIndex 151), (blockIndex 231), mark151, mark231, template260, [
       (EN.Certificate.SharedKeys.v43997, maskMove412), (EN.Certificate.SharedKeys.v44429,
       maskMove919)]⟩,
     ⟨(blockIndex 151), (blockIndex 232), mark151, mark232, template260, [
       (EN.Certificate.SharedKeys.v43994, maskMove412), (EN.Certificate.SharedKeys.v44424,
       maskMove919)]⟩,
     ⟨(blockIndex 151), (blockIndex 233), mark151, mark233, template260, [
       (EN.Certificate.SharedKeys.v43995, maskMove412), (EN.Certificate.SharedKeys.v44426,
       maskMove919)]⟩,
     ⟨(blockIndex 151), (blockIndex 234), mark151, mark234, template261, [
       (EN.Certificate.SharedKeys.v41512, maskMove417), (EN.Certificate.SharedKeys.v44598,
       maskMove925)]⟩,
     ⟨(blockIndex 151), (blockIndex 235), mark151, mark235, template261, [
       (EN.Certificate.SharedKeys.v41515, maskMove417), (EN.Certificate.SharedKeys.v44599,
       maskMove925)]⟩,
     ⟨(blockIndex 151), (blockIndex 236), mark151, mark236, template261, [
       (EN.Certificate.SharedKeys.v41518, maskMove417), (EN.Certificate.SharedKeys.v44600,
       maskMove925)]⟩,
     ⟨(blockIndex 151), (blockIndex 237), mark151, mark237, template261, [
       (EN.Certificate.SharedKeys.v41520, maskMove417), (EN.Certificate.SharedKeys.v44601,
       maskMove925)]⟩,
     ⟨(blockIndex 151), (blockIndex 238), mark151, mark238, template261, [
       (EN.Certificate.SharedKeys.v41493, maskMove417), (EN.Certificate.SharedKeys.v44606,
       maskMove925)]⟩,
     ⟨(blockIndex 151), (blockIndex 239), mark151, mark239, template261, [
       (EN.Certificate.SharedKeys.v41501, maskMove417), (EN.Certificate.SharedKeys.v44608,
       maskMove925)]⟩,
     ⟨(blockIndex 151), (blockIndex 240), mark151, mark240, template261, [
       (EN.Certificate.SharedKeys.v41513, maskMove417), (EN.Certificate.SharedKeys.v44602,
       maskMove925)]⟩,
     ⟨(blockIndex 151), (blockIndex 241), mark151, mark241, template261, [
       (EN.Certificate.SharedKeys.v41505, maskMove418), (EN.Certificate.SharedKeys.v44610,
       maskMove925)]⟩,
     ⟨(blockIndex 151), (blockIndex 242), mark151, mark242, template261, [
       (EN.Certificate.SharedKeys.v41516, maskMove417), (EN.Certificate.SharedKeys.v44603,
       maskMove925)]⟩] (by checked_rfl)

end Representatives7712

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives7744


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0008

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 151), (blockIndex 243), mark151, mark243, template261, [
      (EN.Certificate.SharedKeys.v41521, maskMove417), (EN.Certificate.SharedKeys.v44605,
      maskMove925)]⟩,
     ⟨(blockIndex 151), (blockIndex 244), mark151, mark244, template262, [
       (EN.Certificate.SharedKeys.v44239, maskMove422), (EN.Certificate.SharedKeys.v44642,
       maskMove933)]⟩,
     ⟨(blockIndex 151), (blockIndex 245), mark151, mark245, template262, [
       (EN.Certificate.SharedKeys.v44240, maskMove422), (EN.Certificate.SharedKeys.v44643,
       maskMove933)]⟩,
     ⟨(blockIndex 151), (blockIndex 246), mark151, mark246, template262, [
       (EN.Certificate.SharedKeys.v44241, maskMove422), (EN.Certificate.SharedKeys.v44644,
       maskMove933)]⟩,
     ⟨(blockIndex 151), (blockIndex 247), mark151, mark247, template262, [
       (EN.Certificate.SharedKeys.v44242, maskMove422), (EN.Certificate.SharedKeys.v44645,
       maskMove933)]⟩,
     ⟨(blockIndex 151), (blockIndex 248), mark151, mark248, template262, [
       (EN.Certificate.SharedKeys.v44230, maskMove422), (EN.Certificate.SharedKeys.v44636,
       maskMove933)]⟩,
     ⟨(blockIndex 151), (blockIndex 249), mark151, mark249, template262, [
       (EN.Certificate.SharedKeys.v44246, maskMove422), (EN.Certificate.SharedKeys.v44650,
       maskMove933)]⟩,
     ⟨(blockIndex 151), (blockIndex 250), mark151, mark250, template262, [
       (EN.Certificate.SharedKeys.v44247, maskMove422), (EN.Certificate.SharedKeys.v44652,
       maskMove933)]⟩,
     ⟨(blockIndex 151), (blockIndex 251), mark151, mark251, template262, [
       (EN.Certificate.SharedKeys.v44243, maskMove422), (EN.Certificate.SharedKeys.v44646,
       maskMove933)]⟩,
     ⟨(blockIndex 151), (blockIndex 252), mark151, mark252, template262, [
       (EN.Certificate.SharedKeys.v44249, maskMove422), (EN.Certificate.SharedKeys.v44654,
       maskMove933)]⟩,
     ⟨(blockIndex 151), (blockIndex 253), mark151, mark253, template262, [
       (EN.Certificate.SharedKeys.v44244, maskMove422), (EN.Certificate.SharedKeys.v44647,
       maskMove933)]⟩,
     ⟨(blockIndex 151), (blockIndex 254), mark151, mark254, template262, [
       (EN.Certificate.SharedKeys.v44245, maskMove422), (EN.Certificate.SharedKeys.v44649,
       maskMove933)]⟩,
     ⟨(blockIndex 151), (blockIndex 295), mark151, mark295, template263, [
       (EN.Certificate.SharedKeys.v41536, maskMove514), (EN.Certificate.SharedKeys.v44612,
       maskMove1055)]⟩,
     ⟨(blockIndex 151), (blockIndex 296), mark151, mark296, template263, [
       (EN.Certificate.SharedKeys.v41518, maskMove514), (EN.Certificate.SharedKeys.v44600,
       maskMove1055)]⟩,
     ⟨(blockIndex 151), (blockIndex 298), mark151, mark298, template263, [
       (EN.Certificate.SharedKeys.v41538, maskMove514), (EN.Certificate.SharedKeys.v44613,
       maskMove1055)]⟩,
     ⟨(blockIndex 151), (blockIndex 299), mark151, mark299, template263, [
       (EN.Certificate.SharedKeys.v41508, maskMove514), (EN.Certificate.SharedKeys.v44618,
       maskMove1055)]⟩,
     ⟨(blockIndex 151), (blockIndex 301), mark151, mark301, template263, [
       (EN.Certificate.SharedKeys.v41496, maskMove514), (EN.Certificate.SharedKeys.v44616,
       maskMove1055)]⟩,
     ⟨(blockIndex 151), (blockIndex 302), mark151, mark302, template263, [
       (EN.Certificate.SharedKeys.v41526, maskMove514), (EN.Certificate.SharedKeys.v44604,
       maskMove1056)]⟩,
     ⟨(blockIndex 151), (blockIndex 304), mark151, mark304, template263, [
       (EN.Certificate.SharedKeys.v41539, maskMove514), (EN.Certificate.SharedKeys.v44615,
       maskMove1055)]⟩,
     ⟨(blockIndex 151), (blockIndex 305), mark151, mark305, template264, [
       (EN.Certificate.SharedKeys.v44252, maskMove516), (EN.Certificate.SharedKeys.v44656,
       maskMove1060)]⟩,
     ⟨(blockIndex 151), (blockIndex 306), mark151, mark306, template264, [
       (EN.Certificate.SharedKeys.v44241, maskMove516), (EN.Certificate.SharedKeys.v44644,
       maskMove1060)]⟩,
     ⟨(blockIndex 151), (blockIndex 308), mark151, mark308, template264, [
       (EN.Certificate.SharedKeys.v44253, maskMove516), (EN.Certificate.SharedKeys.v44657,
       maskMove1060)]⟩,
     ⟨(blockIndex 151), (blockIndex 309), mark151, mark309, template264, [
       (EN.Certificate.SharedKeys.v44231, maskMove516), (EN.Certificate.SharedKeys.v44637,
       maskMove1060)]⟩,
     ⟨(blockIndex 151), (blockIndex 310), mark151, mark310, template264, [
       (EN.Certificate.SharedKeys.v44257, maskMove516), (EN.Certificate.SharedKeys.v44662,
       maskMove1060)]⟩,
     ⟨(blockIndex 151), (blockIndex 312), mark151, mark312, template264, [
       (EN.Certificate.SharedKeys.v44256, maskMove516), (EN.Certificate.SharedKeys.v44660,
       maskMove1060)]⟩,
     ⟨(blockIndex 151), (blockIndex 313), mark151, mark313, template264, [
       (EN.Certificate.SharedKeys.v44254, maskMove516), (EN.Certificate.SharedKeys.v44648,
       maskMove1061)]⟩,
     ⟨(blockIndex 151), (blockIndex 315), mark151, mark315, template264, [
       (EN.Certificate.SharedKeys.v44255, maskMove516), (EN.Certificate.SharedKeys.v44659,
       maskMove1060)]⟩,
     ⟨(blockIndex 151), (blockIndex 316), mark151, mark316, template265, [
       (EN.Certificate.SharedKeys.v42902, maskMove518), (EN.Certificate.SharedKeys.v44701,
       maskMove1065)]⟩,
     ⟨(blockIndex 151), (blockIndex 317), mark151, mark317, template265, [
       (EN.Certificate.SharedKeys.v42905, maskMove518), (EN.Certificate.SharedKeys.v44702,
       maskMove1065)]⟩,
     ⟨(blockIndex 151), (blockIndex 319), mark151, mark319, template265, [
       (EN.Certificate.SharedKeys.v42908, maskMove518), (EN.Certificate.SharedKeys.v44703,
       maskMove1065)]⟩,
     ⟨(blockIndex 151), (blockIndex 320), mark151, mark320, template265, [
       (EN.Certificate.SharedKeys.v42897, maskMove518), (EN.Certificate.SharedKeys.v44704,
       maskMove1065)]⟩,
     ⟨(blockIndex 151), (blockIndex 322), mark151, mark322, template265, [
       (EN.Certificate.SharedKeys.v42903, maskMove518), (EN.Certificate.SharedKeys.v44683,
       maskMove1065)]⟩] (by checked_rfl)

end Representatives7744

namespace Representatives7776


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part014

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0007

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0008

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 151), (blockIndex 323), mark151, mark323, template265, [
      (EN.Certificate.SharedKeys.v42899, maskMove520), (EN.Certificate.SharedKeys.v44706,
      maskMove1065)]⟩,
     ⟨(blockIndex 151), (blockIndex 324), mark151, mark324, template265, [
       (EN.Certificate.SharedKeys.v42906, maskMove518), (EN.Certificate.SharedKeys.v44684,
       maskMove1066)]⟩,
     ⟨(blockIndex 151), (blockIndex 326), mark151, mark326, template265, [
       (EN.Certificate.SharedKeys.v42909, maskMove518), (EN.Certificate.SharedKeys.v44697,
       maskMove1065)]⟩,
     ⟨(blockIndex 151), (blockIndex 327), mark151, mark327, template266, [
       (EN.Certificate.SharedKeys.v44578, maskMove527), (EN.Certificate.SharedKeys.v44747,
       maskMove1079)]⟩,
     ⟨(blockIndex 151), (blockIndex 328), mark151, mark328, template266, [
       (EN.Certificate.SharedKeys.v44579, maskMove527), (EN.Certificate.SharedKeys.v44748,
       maskMove1079)]⟩,
     ⟨(blockIndex 151), (blockIndex 330), mark151, mark330, template266, [
       (EN.Certificate.SharedKeys.v44580, maskMove527), (EN.Certificate.SharedKeys.v44749,
       maskMove1079)]⟩,
     ⟨(blockIndex 151), (blockIndex 331), mark151, mark331, template266, [
       (EN.Certificate.SharedKeys.v44574, maskMove527), (EN.Certificate.SharedKeys.v44721,
       maskMove1079)]⟩,
     ⟨(blockIndex 151), (blockIndex 332), mark151, mark332, template266, [
       (EN.Certificate.SharedKeys.v44584, maskMove527), (EN.Certificate.SharedKeys.v44750,
       maskMove1079)]⟩,
     ⟨(blockIndex 151), (blockIndex 334), mark151, mark334, template266, [
       (EN.Certificate.SharedKeys.v44581, maskMove527), (EN.Certificate.SharedKeys.v44729,
       maskMove1079)]⟩,
     ⟨(blockIndex 151), (blockIndex 335), mark151, mark335, template266, [
       (EN.Certificate.SharedKeys.v44586, maskMove527), (EN.Certificate.SharedKeys.v44752,
       maskMove1079)]⟩,
     ⟨(blockIndex 151), (blockIndex 336), mark151, mark336, template266, [
       (EN.Certificate.SharedKeys.v44582, maskMove527), (EN.Certificate.SharedKeys.v44730,
       maskMove1080)]⟩,
     ⟨(blockIndex 151), (blockIndex 338), mark151, mark338, template266, [
       (EN.Certificate.SharedKeys.v44583, maskMove527), (EN.Certificate.SharedKeys.v44743,
       maskMove1079)]⟩,
     ⟨(blockIndex 154), (blockIndex 154), mark154, mark154, template252, [
       (EN.Certificate.SharedKeys.v35880, maskMove275), (EN.Certificate.SharedKeys.v43688,
       maskMove797)]⟩,
     ⟨(blockIndex 154), (blockIndex 155), mark154, mark155, template252, [
       (EN.Certificate.SharedKeys.v35869, maskMove275), (EN.Certificate.SharedKeys.v43689,
       maskMove797)]⟩,
     ⟨(blockIndex 154), (blockIndex 157), mark154, mark157, template252, [
       (EN.Certificate.SharedKeys.v35879, maskMove276), (EN.Certificate.SharedKeys.v43690,
       maskMove798)]⟩,
     ⟨(blockIndex 154), (blockIndex 161), mark154, mark161, template253, [
       (EN.Certificate.SharedKeys.v37982, maskMove278), (EN.Certificate.SharedKeys.v43705,
       maskMove799)]⟩,
     ⟨(blockIndex 154), (blockIndex 164), mark154, mark164, template253, [
       (EN.Certificate.SharedKeys.v37994, maskMove278), (EN.Certificate.SharedKeys.v43710,
       maskMove799)]⟩,
     ⟨(blockIndex 154), (blockIndex 165), mark154, mark165, template253, [
       (EN.Certificate.SharedKeys.v37990, maskMove278), (EN.Certificate.SharedKeys.v43705,
       maskMove804)]⟩,
     ⟨(blockIndex 154), (blockIndex 166), mark154, mark166, template253, [
       (EN.Certificate.SharedKeys.v37995, maskMove278), (EN.Certificate.SharedKeys.v43711,
       maskMove799)]⟩,
     ⟨(blockIndex 154), (blockIndex 168), mark154, mark168, template253, [
       (EN.Certificate.SharedKeys.v37996, maskMove278), (EN.Certificate.SharedKeys.v43711,
       maskMove801)]⟩,
     ⟨(blockIndex 154), (blockIndex 172), mark154, mark172, template254, [
       (EN.Certificate.SharedKeys.v12150, maskMove53)]⟩,
     ⟨(blockIndex 154), (blockIndex 173), mark154, mark173, template255, [
       (EN.Certificate.SharedKeys.v37855, maskMove368), (EN.Certificate.SharedKeys.v44035,
       maskMove891)]⟩,
     ⟨(blockIndex 154), (blockIndex 178), mark154, mark178, template254, [
       (EN.Certificate.SharedKeys.v12182, maskMove53)]⟩,
     ⟨(blockIndex 154), (blockIndex 179), mark154, mark179, template255, [
       (EN.Certificate.SharedKeys.v37852, maskMove368), (EN.Certificate.SharedKeys.v44042,
       maskMove891)]⟩,
     ⟨(blockIndex 154), (blockIndex 180), mark154, mark180, template254, [
       (EN.Certificate.SharedKeys.v12187, maskMove53)]⟩,
     ⟨(blockIndex 154), (blockIndex 181), mark154, mark181, template255, [
       (EN.Certificate.SharedKeys.v37854, maskMove368), (EN.Certificate.SharedKeys.v44045,
       maskMove891)]⟩,
     ⟨(blockIndex 154), (blockIndex 186), mark154, mark186, template255, [
       (EN.Certificate.SharedKeys.v37853, maskMove368), (EN.Certificate.SharedKeys.v44044,
       maskMove891)]⟩,
     ⟨(blockIndex 154), (blockIndex 187), mark154, mark187, template256, [
       (EN.Certificate.SharedKeys.v43777, maskMove377), (EN.Certificate.SharedKeys.v44059,
       maskMove897)]⟩,
     ⟨(blockIndex 154), (blockIndex 190), mark154, mark190, template256, [
       (EN.Certificate.SharedKeys.v43776, maskMove377), (EN.Certificate.SharedKeys.v44066,
       maskMove897)]⟩,
     ⟨(blockIndex 154), (blockIndex 191), mark154, mark191, template256, [
       (EN.Certificate.SharedKeys.v43778, maskMove377), (EN.Certificate.SharedKeys.v44052,
       maskMove897)]⟩,
     ⟨(blockIndex 154), (blockIndex 192), mark154, mark192, template256, [
       (EN.Certificate.SharedKeys.v43780, maskMove377), (EN.Certificate.SharedKeys.v44070,
       maskMove897)]⟩,
     ⟨(blockIndex 154), (blockIndex 195), mark154, mark195, template256, [
       (EN.Certificate.SharedKeys.v43779, maskMove377), (EN.Certificate.SharedKeys.v44068,
       maskMove897)]⟩] (by checked_rfl)

end Representatives7776

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives7808


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0008

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 154), (blockIndex 196), mark154, mark196, template257, [
      (EN.Certificate.SharedKeys.v38625, maskMove391), (EN.Certificate.SharedKeys.v44341,
      maskMove903)]⟩,
     ⟨(blockIndex 154), (blockIndex 197), mark154, mark197, template257, [
       (EN.Certificate.SharedKeys.v38646, maskMove391), (EN.Certificate.SharedKeys.v44351,
       maskMove903)]⟩,
     ⟨(blockIndex 154), (blockIndex 199), mark154, mark199, template257, [
       (EN.Certificate.SharedKeys.v38643, maskMove391), (EN.Certificate.SharedKeys.v44361,
       maskMove903)]⟩,
     ⟨(blockIndex 154), (blockIndex 200), mark154, mark200, template257, [
       (EN.Certificate.SharedKeys.v38615, maskMove391), (EN.Certificate.SharedKeys.v44366,
       maskMove903)]⟩,
     ⟨(blockIndex 154), (blockIndex 202), mark154, mark202, template257, [
       (EN.Certificate.SharedKeys.v38638, maskMove391), (EN.Certificate.SharedKeys.v44362,
       maskMove903)]⟩,
     ⟨(blockIndex 154), (blockIndex 203), mark154, mark203, template257, [
       (EN.Certificate.SharedKeys.v38645, maskMove391), (EN.Certificate.SharedKeys.v44368,
       maskMove903)]⟩,
     ⟨(blockIndex 154), (blockIndex 204), mark154, mark204, template257, [
       (EN.Certificate.SharedKeys.v38644, maskMove391), (EN.Certificate.SharedKeys.v44364,
       maskMove903)]⟩,
     ⟨(blockIndex 154), (blockIndex 205), mark154, mark205, template258, [
       (EN.Certificate.SharedKeys.v43984, maskMove398), (EN.Certificate.SharedKeys.v44413,
       maskMove908)]⟩,
     ⟨(blockIndex 154), (blockIndex 206), mark154, mark206, template258, [
       (EN.Certificate.SharedKeys.v43993, maskMove398), (EN.Certificate.SharedKeys.v44423,
       maskMove908)]⟩,
     ⟨(blockIndex 154), (blockIndex 208), mark154, mark208, template258, [
       (EN.Certificate.SharedKeys.v44002, maskMove398), (EN.Certificate.SharedKeys.v44433,
       maskMove908)]⟩,
     ⟨(blockIndex 154), (blockIndex 209), mark154, mark209, template258, [
       (EN.Certificate.SharedKeys.v43975, maskMove398), (EN.Certificate.SharedKeys.v44403,
       maskMove908)]⟩,
     ⟨(blockIndex 154), (blockIndex 210), mark154, mark210, template258, [
       (EN.Certificate.SharedKeys.v44005, maskMove398), (EN.Certificate.SharedKeys.v44438,
       maskMove908)]⟩,
     ⟨(blockIndex 154), (blockIndex 212), mark154, mark212, template258, [
       (EN.Certificate.SharedKeys.v44003, maskMove398), (EN.Certificate.SharedKeys.v44434,
       maskMove908)]⟩,
     ⟨(blockIndex 154), (blockIndex 213), mark154, mark213, template258, [
       (EN.Certificate.SharedKeys.v44007, maskMove398), (EN.Certificate.SharedKeys.v44440,
       maskMove908)]⟩,
     ⟨(blockIndex 154), (blockIndex 214), mark154, mark214, template258, [
       (EN.Certificate.SharedKeys.v44004, maskMove398), (EN.Certificate.SharedKeys.v44436,
       maskMove908)]⟩,
     ⟨(blockIndex 154), (blockIndex 234), mark154, mark234, template261, [
       (EN.Certificate.SharedKeys.v41520, maskMove417), (EN.Certificate.SharedKeys.v44601,
       maskMove925)]⟩,
     ⟨(blockIndex 154), (blockIndex 236), mark154, mark236, template261, [
       (EN.Certificate.SharedKeys.v41538, maskMove417), (EN.Certificate.SharedKeys.v44613,
       maskMove925)]⟩,
     ⟨(blockIndex 154), (blockIndex 237), mark154, mark237, template261, [
       (EN.Certificate.SharedKeys.v41543, maskMove417), (EN.Certificate.SharedKeys.v44620,
       maskMove925)]⟩,
     ⟨(blockIndex 154), (blockIndex 238), mark154, mark238, template261, [
       (EN.Certificate.SharedKeys.v41498, maskMove417), (EN.Certificate.SharedKeys.v44622,
       maskMove925)]⟩,
     ⟨(blockIndex 154), (blockIndex 239), mark154, mark239, template261, [
       (EN.Certificate.SharedKeys.v41510, maskMove417), (EN.Certificate.SharedKeys.v44624,
       maskMove925)]⟩,
     ⟨(blockIndex 154), (blockIndex 240), mark154, mark240, template261, [
       (EN.Certificate.SharedKeys.v41528, maskMove417), (EN.Certificate.SharedKeys.v44605,
       maskMove927)]⟩,
     ⟨(blockIndex 154), (blockIndex 243), mark154, mark243, template261, [
       (EN.Certificate.SharedKeys.v41544, maskMove417), (EN.Certificate.SharedKeys.v44621,
       maskMove925)]⟩,
     ⟨(blockIndex 154), (blockIndex 244), mark154, mark244, template262, [
       (EN.Certificate.SharedKeys.v44242, maskMove422), (EN.Certificate.SharedKeys.v44645,
       maskMove933)]⟩,
     ⟨(blockIndex 154), (blockIndex 246), mark154, mark246, template262, [
       (EN.Certificate.SharedKeys.v44253, maskMove422), (EN.Certificate.SharedKeys.v44657,
       maskMove933)]⟩,
     ⟨(blockIndex 154), (blockIndex 247), mark154, mark247, template262, [
       (EN.Certificate.SharedKeys.v44260, maskMove422), (EN.Certificate.SharedKeys.v44664,
       maskMove933)]⟩,
     ⟨(blockIndex 154), (blockIndex 248), mark154, mark248, template262, [
       (EN.Certificate.SharedKeys.v44232, maskMove422), (EN.Certificate.SharedKeys.v44638,
       maskMove933)]⟩,
     ⟨(blockIndex 154), (blockIndex 249), mark154, mark249, template262, [
       (EN.Certificate.SharedKeys.v44263, maskMove422), (EN.Certificate.SharedKeys.v44666,
       maskMove933)]⟩,
     ⟨(blockIndex 154), (blockIndex 250), mark154, mark250, template262, [
       (EN.Certificate.SharedKeys.v44264, maskMove422), (EN.Certificate.SharedKeys.v44668,
       maskMove933)]⟩,
     ⟨(blockIndex 154), (blockIndex 251), mark154, mark251, template262, [
       (EN.Certificate.SharedKeys.v44261, maskMove422), (EN.Certificate.SharedKeys.v44649,
       maskMove935)]⟩,
     ⟨(blockIndex 154), (blockIndex 254), mark154, mark254, template262, [
       (EN.Certificate.SharedKeys.v44262, maskMove422), (EN.Certificate.SharedKeys.v44665,
       maskMove933)]⟩,
     ⟨(blockIndex 154), (blockIndex 316), mark154, mark316, template265, [
       (EN.Certificate.SharedKeys.v42908, maskMove518), (EN.Certificate.SharedKeys.v44703,
       maskMove1065)]⟩,
     ⟨(blockIndex 154), (blockIndex 319), mark154, mark319, template265, [
       (EN.Certificate.SharedKeys.v42913, maskMove518), (EN.Certificate.SharedKeys.v44708,
       maskMove1065)]⟩] (by checked_rfl)

end Representatives7808

namespace Representatives7840


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part014

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0007

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0008

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 154), (blockIndex 320), mark154, mark320, template265, [
      (EN.Certificate.SharedKeys.v42901, maskMove518), (EN.Certificate.SharedKeys.v44709,
      maskMove1065)]⟩,
     ⟨(blockIndex 154), (blockIndex 322), mark154, mark322, template265, [
       (EN.Certificate.SharedKeys.v42909, maskMove521), (EN.Certificate.SharedKeys.v44685,
       maskMove1065)]⟩,
     ⟨(blockIndex 154), (blockIndex 326), mark154, mark326, template265, [
       (EN.Certificate.SharedKeys.v42914, maskMove518), (EN.Certificate.SharedKeys.v44698,
       maskMove1065)]⟩,
     ⟨(blockIndex 154), (blockIndex 327), mark154, mark327, template266, [
       (EN.Certificate.SharedKeys.v44580, maskMove527), (EN.Certificate.SharedKeys.v44749,
       maskMove1079)]⟩,
     ⟨(blockIndex 154), (blockIndex 330), mark154, mark330, template266, [
       (EN.Certificate.SharedKeys.v44588, maskMove527), (EN.Certificate.SharedKeys.v44754,
       maskMove1079)]⟩,
     ⟨(blockIndex 154), (blockIndex 331), mark154, mark331, template266, [
       (EN.Certificate.SharedKeys.v44575, maskMove527), (EN.Certificate.SharedKeys.v44722,
       maskMove1079)]⟩,
     ⟨(blockIndex 154), (blockIndex 332), mark154, mark332, template266, [
       (EN.Certificate.SharedKeys.v44590, maskMove527), (EN.Certificate.SharedKeys.v44755,
       maskMove1079)]⟩,
     ⟨(blockIndex 154), (blockIndex 334), mark154, mark334, template266, [
       (EN.Certificate.SharedKeys.v44583, maskMove531), (EN.Certificate.SharedKeys.v44731,
       maskMove1079)]⟩,
     ⟨(blockIndex 154), (blockIndex 338), mark154, mark338, template266, [
       (EN.Certificate.SharedKeys.v44589, maskMove527), (EN.Certificate.SharedKeys.v44744,
       maskMove1079)]⟩,
     ⟨(blockIndex 155), (blockIndex 155), mark155, mark155, template252, [
       (EN.Certificate.SharedKeys.v35863, maskMove275), (EN.Certificate.SharedKeys.v43692,
       maskMove797)]⟩,
     ⟨(blockIndex 155), (blockIndex 156), mark155, mark156, template252, [
       (EN.Certificate.SharedKeys.v35864, maskMove275), (EN.Certificate.SharedKeys.v43693,
       maskMove797)]⟩,
     ⟨(blockIndex 155), (blockIndex 157), mark155, mark157, template252, [
       (EN.Certificate.SharedKeys.v35866, maskMove276), (EN.Certificate.SharedKeys.v43694,
       maskMove798)]⟩,
     ⟨(blockIndex 155), (blockIndex 160), mark155, mark160, template252, [
       (EN.Certificate.SharedKeys.v35868, maskMove276), (EN.Certificate.SharedKeys.v43695,
       maskMove798)]⟩,
     ⟨(blockIndex 155), (blockIndex 161), mark155, mark161, template253, [
       (EN.Certificate.SharedKeys.v37983, maskMove278), (EN.Certificate.SharedKeys.v43706,
       maskMove799)]⟩,
     ⟨(blockIndex 155), (blockIndex 163), mark155, mark163, template253, [
       (EN.Certificate.SharedKeys.v37986, maskMove280), (EN.Certificate.SharedKeys.v43708,
       maskMove803)]⟩,
     ⟨(blockIndex 155), (blockIndex 164), mark155, mark164, template253, [
       (EN.Certificate.SharedKeys.v37995, maskMove278), (EN.Certificate.SharedKeys.v43711,
       maskMove799)]⟩,
     ⟨(blockIndex 155), (blockIndex 165), mark155, mark165, template253, [
       (EN.Certificate.SharedKeys.v37991, maskMove278), (EN.Certificate.SharedKeys.v43708,
       maskMove804)]⟩,
     ⟨(blockIndex 155), (blockIndex 166), mark155, mark166, template253, [
       (EN.Certificate.SharedKeys.v37998, maskMove278), (EN.Certificate.SharedKeys.v43713,
       maskMove799)]⟩,
     ⟨(blockIndex 155), (blockIndex 167), mark155, mark167, template253, [
       (EN.Certificate.SharedKeys.v37999, maskMove278), (EN.Certificate.SharedKeys.v43714,
       maskMove799)]⟩,
     ⟨(blockIndex 155), (blockIndex 168), mark155, mark168, template253, [
       (EN.Certificate.SharedKeys.v38000, maskMove278), (EN.Certificate.SharedKeys.v43714,
       maskMove800)]⟩,
     ⟨(blockIndex 155), (blockIndex 171), mark155, mark171, template253, [
       (EN.Certificate.SharedKeys.v38002, maskMove278), (EN.Certificate.SharedKeys.v43716,
       maskMove799)]⟩,
     ⟨(blockIndex 155), (blockIndex 172), mark155, mark172, template254, [
       (EN.Certificate.SharedKeys.v12156, maskMove53)]⟩,
     ⟨(blockIndex 155), (blockIndex 173), mark155, mark173, template255, [
       (EN.Certificate.SharedKeys.v37863, maskMove368), (EN.Certificate.SharedKeys.v44040,
       maskMove891)]⟩,
     ⟨(blockIndex 155), (blockIndex 176), mark155, mark176, template254, [
       (EN.Certificate.SharedKeys.v12169, maskMove55)]⟩,
     ⟨(blockIndex 155), (blockIndex 177), mark155, mark177, template255, [
       (EN.Certificate.SharedKeys.v37865, maskMove368), (EN.Certificate.SharedKeys.v44041,
       maskMove892)]⟩,
     ⟨(blockIndex 155), (blockIndex 178), mark155, mark178, template254, [
       (EN.Certificate.SharedKeys.v12187, maskMove53)]⟩,
     ⟨(blockIndex 155), (blockIndex 179), mark155, mark179, template255, [
       (EN.Certificate.SharedKeys.v37854, maskMove368), (EN.Certificate.SharedKeys.v44045,
       maskMove891)]⟩,
     ⟨(blockIndex 155), (blockIndex 180), mark155, mark180, template254, [
       (EN.Certificate.SharedKeys.v12199, maskMove53)]⟩,
     ⟨(blockIndex 155), (blockIndex 181), mark155, mark181, template255, [
       (EN.Certificate.SharedKeys.v37861, maskMove368), (EN.Certificate.SharedKeys.v44048,
       maskMove893)]⟩,
     ⟨(blockIndex 155), (blockIndex 182), mark155, mark182, template254, [
       (EN.Certificate.SharedKeys.v12205, maskMove53)]⟩,
     ⟨(blockIndex 155), (blockIndex 183), mark155, mark183, template255, [
       (EN.Certificate.SharedKeys.v37862, maskMove368), (EN.Certificate.SharedKeys.v44049,
       maskMove893)]⟩,
     ⟨(blockIndex 155), (blockIndex 186), mark155, mark186, template255, [
       (EN.Certificate.SharedKeys.v37858, maskMove368), (EN.Certificate.SharedKeys.v44047,
       maskMove893)]⟩] (by checked_rfl)

end Representatives7840

end EN.Certificate.ReplayFlagActions.Block341
end
end
end

section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives7872


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0008

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 155), (blockIndex 187), mark155, mark187, template256, [
      (EN.Certificate.SharedKeys.v43785, maskMove377), (EN.Certificate.SharedKeys.v44064,
      maskMove897)]⟩,
     ⟨(blockIndex 155), (blockIndex 189), mark155, mark189, template256, [
       (EN.Certificate.SharedKeys.v43787, maskMove380), (EN.Certificate.SharedKeys.v44065,
       maskMove899)]⟩,
     ⟨(blockIndex 155), (blockIndex 190), mark155, mark190, template256, [
       (EN.Certificate.SharedKeys.v43780, maskMove377), (EN.Certificate.SharedKeys.v44070,
       maskMove897)]⟩,
     ⟨(blockIndex 155), (blockIndex 191), mark155, mark191, template256, [
       (EN.Certificate.SharedKeys.v43780, maskMove378), (EN.Certificate.SharedKeys.v44056,
       maskMove897)]⟩,
     ⟨(blockIndex 155), (blockIndex 192), mark155, mark192, template256, [
       (EN.Certificate.SharedKeys.v43792, maskMove377), (EN.Certificate.SharedKeys.v44082,
       maskMove897)]⟩,
     ⟨(blockIndex 155), (blockIndex 193), mark155, mark193, template256, [
       (EN.Certificate.SharedKeys.v43793, maskMove377), (EN.Certificate.SharedKeys.v44083,
       maskMove897)]⟩,
     ⟨(blockIndex 155), (blockIndex 195), mark155, mark195, template256, [
       (EN.Certificate.SharedKeys.v43790, maskMove377), (EN.Certificate.SharedKeys.v44077,
       maskMove897)]⟩,
     ⟨(blockIndex 155), (blockIndex 196), mark155, mark196, template257, [
       (EN.Certificate.SharedKeys.v38612, maskMove391), (EN.Certificate.SharedKeys.v44346,
       maskMove903)]⟩,
     ⟨(blockIndex 155), (blockIndex 197), mark155, mark197, template257, [
       (EN.Certificate.SharedKeys.v38618, maskMove391), (EN.Certificate.SharedKeys.v44356,
       maskMove903)]⟩,
     ⟨(blockIndex 155), (blockIndex 198), mark155, mark198, template257, [
       (EN.Certificate.SharedKeys.v38620, maskMove391), (EN.Certificate.SharedKeys.v44357,
       maskMove904)]⟩,
     ⟨(blockIndex 155), (blockIndex 199), mark155, mark199, template257, [
       (EN.Certificate.SharedKeys.v38615, maskMove391), (EN.Certificate.SharedKeys.v44366,
       maskMove903)]⟩,
     ⟨(blockIndex 155), (blockIndex 200), mark155, mark200, template257, [
       (EN.Certificate.SharedKeys.v38610, maskMove391), (EN.Certificate.SharedKeys.v44391,
       maskMove903)]⟩,
     ⟨(blockIndex 155), (blockIndex 201), mark155, mark201, template257, [
       (EN.Certificate.SharedKeys.v38611, maskMove391), (EN.Certificate.SharedKeys.v44392,
       maskMove903)]⟩,
     ⟨(blockIndex 155), (blockIndex 202), mark155, mark202, template257, [
       (EN.Certificate.SharedKeys.v38614, maskMove391), (EN.Certificate.SharedKeys.v44373,
       maskMove903)]⟩,
     ⟨(blockIndex 155), (blockIndex 203), mark155, mark203, template257, [
       (EN.Certificate.SharedKeys.v38617, maskMove391), (EN.Certificate.SharedKeys.v44395,
       maskMove903)]⟩,
     ⟨(blockIndex 155), (blockIndex 204), mark155, mark204, template257, [
       (EN.Certificate.SharedKeys.v38616, maskMove391), (EN.Certificate.SharedKeys.v44384,
       maskMove903)]⟩,
     ⟨(blockIndex 155), (blockIndex 205), mark155, mark205, template258, [
       (EN.Certificate.SharedKeys.v43987, maskMove398), (EN.Certificate.SharedKeys.v44418,
       maskMove908)]⟩,
     ⟨(blockIndex 155), (blockIndex 206), mark155, mark206, template258, [
       (EN.Certificate.SharedKeys.v43996, maskMove398), (EN.Certificate.SharedKeys.v44428,
       maskMove908)]⟩,
     ⟨(blockIndex 155), (blockIndex 207), mark155, mark207, template258, [
       (EN.Certificate.SharedKeys.v43997, maskMove399), (EN.Certificate.SharedKeys.v44429,
       maskMove909)]⟩,
     ⟨(blockIndex 155), (blockIndex 208), mark155, mark208, template258, [
       (EN.Certificate.SharedKeys.v44005, maskMove398), (EN.Certificate.SharedKeys.v44438,
       maskMove908)]⟩,
     ⟨(blockIndex 155), (blockIndex 209), mark155, mark209, template258, [
       (EN.Certificate.SharedKeys.v43978, maskMove398), (EN.Certificate.SharedKeys.v44408,
       maskMove908)]⟩,
     ⟨(blockIndex 155), (blockIndex 210), mark155, mark210, template258, [
       (EN.Certificate.SharedKeys.v44020, maskMove398), (EN.Certificate.SharedKeys.v44463,
       maskMove908)]⟩,
     ⟨(blockIndex 155), (blockIndex 211), mark155, mark211, template258, [
       (EN.Certificate.SharedKeys.v44021, maskMove398), (EN.Certificate.SharedKeys.v44464,
       maskMove908)]⟩,
     ⟨(blockIndex 155), (blockIndex 212), mark155, mark212, template258, [
       (EN.Certificate.SharedKeys.v44011, maskMove398), (EN.Certificate.SharedKeys.v44445,
       maskMove908)]⟩,
     ⟨(blockIndex 155), (blockIndex 213), mark155, mark213, template258, [
       (EN.Certificate.SharedKeys.v44023, maskMove398), (EN.Certificate.SharedKeys.v44467,
       maskMove908)]⟩,
     ⟨(blockIndex 155), (blockIndex 214), mark155, mark214, template258, [
       (EN.Certificate.SharedKeys.v44016, maskMove398), (EN.Certificate.SharedKeys.v44456,
       maskMove908)]⟩,
     ⟨(blockIndex 155), (blockIndex 234), mark155, mark234, template261, [
       (EN.Certificate.SharedKeys.v41493, maskMove417), (EN.Certificate.SharedKeys.v44606,
       maskMove925)]⟩,
     ⟨(blockIndex 155), (blockIndex 236), mark155, mark236, template261, [
       (EN.Certificate.SharedKeys.v41496, maskMove417), (EN.Certificate.SharedKeys.v44616,
       maskMove925)]⟩,
     ⟨(blockIndex 155), (blockIndex 237), mark155, mark237, template261, [
       (EN.Certificate.SharedKeys.v41498, maskMove417), (EN.Certificate.SharedKeys.v44622,
       maskMove925)]⟩,
     ⟨(blockIndex 155), (blockIndex 238), mark155, mark238, template261, [
       (EN.Certificate.SharedKeys.v41491, maskMove417), (EN.Certificate.SharedKeys.v44626,
       maskMove925)]⟩,
     ⟨(blockIndex 155), (blockIndex 239), mark155, mark239, template261, [
       (EN.Certificate.SharedKeys.v41492, maskMove417), (EN.Certificate.SharedKeys.v44627,
       maskMove927)]⟩,
     ⟨(blockIndex 155), (blockIndex 240), mark155, mark240, template261, [
       (EN.Certificate.SharedKeys.v41494, maskMove417), (EN.Certificate.SharedKeys.v44606,
       maskMove927)]⟩] (by checked_rfl)

end Representatives7872

namespace Representatives7904


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0008

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 155), (blockIndex 243), mark155, mark243, template261, [
      (EN.Certificate.SharedKeys.v41499, maskMove417), (EN.Certificate.SharedKeys.v44622,
      maskMove927)]⟩,
     ⟨(blockIndex 155), (blockIndex 244), mark155, mark244, template262, [
       (EN.Certificate.SharedKeys.v44246, maskMove422), (EN.Certificate.SharedKeys.v44650,
       maskMove933)]⟩,
     ⟨(blockIndex 155), (blockIndex 246), mark155, mark246, template262, [
       (EN.Certificate.SharedKeys.v44256, maskMove422), (EN.Certificate.SharedKeys.v44660,
       maskMove933)]⟩,
     ⟨(blockIndex 155), (blockIndex 247), mark155, mark247, template262, [
       (EN.Certificate.SharedKeys.v44263, maskMove422), (EN.Certificate.SharedKeys.v44666,
       maskMove933)]⟩,
     ⟨(blockIndex 155), (blockIndex 248), mark155, mark248, template262, [
       (EN.Certificate.SharedKeys.v44235, maskMove422), (EN.Certificate.SharedKeys.v44639,
       maskMove933)]⟩,
     ⟨(blockIndex 155), (blockIndex 249), mark155, mark249, template262, [
       (EN.Certificate.SharedKeys.v44281, maskMove422), (EN.Certificate.SharedKeys.v44670,
       maskMove933)]⟩,
     ⟨(blockIndex 155), (blockIndex 250), mark155, mark250, template262, [
       (EN.Certificate.SharedKeys.v44282, maskMove422), (EN.Certificate.SharedKeys.v44671,
       maskMove935)]⟩,
     ⟨(blockIndex 155), (blockIndex 251), mark155, mark251, template262, [
       (EN.Certificate.SharedKeys.v44270, maskMove422), (EN.Certificate.SharedKeys.v44650,
       maskMove935)]⟩,
     ⟨(blockIndex 155), (blockIndex 254), mark155, mark254, template262, [
       (EN.Certificate.SharedKeys.v44277, maskMove422), (EN.Certificate.SharedKeys.v44666,
       maskMove935)]⟩,
     ⟨(blockIndex 155), (blockIndex 255), mark155, mark255, template267, [
       (EN.Certificate.SharedKeys.v38653, maskMove502), (EN.Certificate.SharedKeys.v44360,
       maskMove1039)]⟩,
     ⟨(blockIndex 155), (blockIndex 257), mark155, mark257, template267, [
       (EN.Certificate.SharedKeys.v38627, maskMove502), (EN.Certificate.SharedKeys.v44348,
       maskMove1039)]⟩,
     ⟨(blockIndex 155), (blockIndex 258), mark155, mark258, template267, [
       (EN.Certificate.SharedKeys.v38645, maskMove502), (EN.Certificate.SharedKeys.v44368,
       maskMove1039)]⟩,
     ⟨(blockIndex 155), (blockIndex 259), mark155, mark259, template267, [
       (EN.Certificate.SharedKeys.v38652, maskMove502), (EN.Certificate.SharedKeys.v44399,
       maskMove1039)]⟩,
     ⟨(blockIndex 155), (blockIndex 260), mark155, mark260, template267, [
       (EN.Certificate.SharedKeys.v38617, maskMove502), (EN.Certificate.SharedKeys.v44395,
       maskMove1039)]⟩,
     ⟨(blockIndex 155), (blockIndex 262), mark155, mark262, template267, [
       (EN.Certificate.SharedKeys.v38640, maskMove502), (EN.Certificate.SharedKeys.v44375,
       maskMove1039)]⟩,
     ⟨(blockIndex 155), (blockIndex 263), mark155, mark263, template267, [
       (EN.Certificate.SharedKeys.v38649, maskMove502), (EN.Certificate.SharedKeys.v44386,
       maskMove1039)]⟩,
     ⟨(blockIndex 155), (blockIndex 264), mark155, mark264, template268, [
       (EN.Certificate.SharedKeys.v43999, maskMove505), (EN.Certificate.SharedKeys.v44432,
       maskMove1041)]⟩,
     ⟨(blockIndex 155), (blockIndex 266), mark155, mark266, template268, [
       (EN.Certificate.SharedKeys.v43989, maskMove505), (EN.Certificate.SharedKeys.v44420,
       maskMove1041)]⟩,
     ⟨(blockIndex 155), (blockIndex 267), mark155, mark267, template268, [
       (EN.Certificate.SharedKeys.v44007, maskMove505), (EN.Certificate.SharedKeys.v44440,
       maskMove1041)]⟩,
     ⟨(blockIndex 155), (blockIndex 268), mark155, mark268, template268, [
       (EN.Certificate.SharedKeys.v43980, maskMove505), (EN.Certificate.SharedKeys.v44410,
       maskMove1041)]⟩,
     ⟨(blockIndex 155), (blockIndex 269), mark155, mark269, template268, [
       (EN.Certificate.SharedKeys.v44029, maskMove505), (EN.Certificate.SharedKeys.v44471,
       maskMove1041)]⟩,
     ⟨(blockIndex 155), (blockIndex 270), mark155, mark270, template268, [
       (EN.Certificate.SharedKeys.v44023, maskMove505), (EN.Certificate.SharedKeys.v44467,
       maskMove1041)]⟩,
     ⟨(blockIndex 155), (blockIndex 272), mark155, mark272, template268, [
       (EN.Certificate.SharedKeys.v44013, maskMove505), (EN.Certificate.SharedKeys.v44447,
       maskMove1041)]⟩,
     ⟨(blockIndex 155), (blockIndex 273), mark155, mark273, template268, [
       (EN.Certificate.SharedKeys.v44018, maskMove505), (EN.Certificate.SharedKeys.v44458,
       maskMove1041)]⟩,
     ⟨(blockIndex 155), (blockIndex 274), mark155, mark274, template269, [
       (EN.Certificate.SharedKeys.v41501, maskMove507), (EN.Certificate.SharedKeys.v44608,
       maskMove1043)]⟩,
     ⟨(blockIndex 155), (blockIndex 275), mark155, mark275, template269, [
       (EN.Certificate.SharedKeys.v41508, maskMove507), (EN.Certificate.SharedKeys.v44618,
       maskMove1043)]⟩,
     ⟨(blockIndex 155), (blockIndex 276), mark155, mark276, template269, [
       (EN.Certificate.SharedKeys.v41505, maskMove507), (EN.Certificate.SharedKeys.v44610,
       maskMove1044)]⟩,
     ⟨(blockIndex 155), (blockIndex 277), mark155, mark277, template269, [
       (EN.Certificate.SharedKeys.v41510, maskMove507), (EN.Certificate.SharedKeys.v44624,
       maskMove1043)]⟩,
     ⟨(blockIndex 155), (blockIndex 278), mark155, mark278, template269, [
       (EN.Certificate.SharedKeys.v41500, maskMove507), (EN.Certificate.SharedKeys.v44629,
       maskMove1045)]⟩,
     ⟨(blockIndex 155), (blockIndex 279), mark155, mark279, template269, [
       (EN.Certificate.SharedKeys.v41492, maskMove507), (EN.Certificate.SharedKeys.v44627,
       maskMove1045)]⟩,
     ⟨(blockIndex 155), (blockIndex 280), mark155, mark280, template269, [
       (EN.Certificate.SharedKeys.v41502, maskMove507), (EN.Certificate.SharedKeys.v44607,
       maskMove1045)]⟩,
     ⟨(blockIndex 155), (blockIndex 281), mark155, mark281, template269, [
       (EN.Certificate.SharedKeys.v41504, maskMove507), (EN.Certificate.SharedKeys.v44631,
       maskMove1045)]⟩] (by checked_rfl)

end Representatives7904

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives7936


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part014

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0007

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0008

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 155), (blockIndex 282), mark155, mark282, template269, [
      (EN.Certificate.SharedKeys.v41506, maskMove507), (EN.Certificate.SharedKeys.v44609,
      maskMove1046)]⟩,
     ⟨(blockIndex 155), (blockIndex 283), mark155, mark283, template269, [
       (EN.Certificate.SharedKeys.v41511, maskMove507), (EN.Certificate.SharedKeys.v44623,
       maskMove1045)]⟩,
     ⟨(blockIndex 155), (blockIndex 284), mark155, mark284, template270, [
       (EN.Certificate.SharedKeys.v44247, maskMove510), (EN.Certificate.SharedKeys.v44652,
       maskMove1049)]⟩,
     ⟨(blockIndex 155), (blockIndex 285), mark155, mark285, template270, [
       (EN.Certificate.SharedKeys.v44257, maskMove510), (EN.Certificate.SharedKeys.v44662,
       maskMove1049)]⟩,
     ⟨(blockIndex 155), (blockIndex 286), mark155, mark286, template270, [
       (EN.Certificate.SharedKeys.v44249, maskMove511), (EN.Certificate.SharedKeys.v44654,
       maskMove1050)]⟩,
     ⟨(blockIndex 155), (blockIndex 287), mark155, mark287, template270, [
       (EN.Certificate.SharedKeys.v44264, maskMove510), (EN.Certificate.SharedKeys.v44668,
       maskMove1049)]⟩,
     ⟨(blockIndex 155), (blockIndex 288), mark155, mark288, template270, [
       (EN.Certificate.SharedKeys.v44236, maskMove510), (EN.Certificate.SharedKeys.v44640,
       maskMove1051)]⟩,
     ⟨(blockIndex 155), (blockIndex 289), mark155, mark289, template270, [
       (EN.Certificate.SharedKeys.v44285, maskMove510), (EN.Certificate.SharedKeys.v44673,
       maskMove1051)]⟩,
     ⟨(blockIndex 155), (blockIndex 290), mark155, mark290, template270, [
       (EN.Certificate.SharedKeys.v44282, maskMove510), (EN.Certificate.SharedKeys.v44671,
       maskMove1051)]⟩,
     ⟨(blockIndex 155), (blockIndex 291), mark155, mark291, template270, [
       (EN.Certificate.SharedKeys.v44271, maskMove510), (EN.Certificate.SharedKeys.v44651,
       maskMove1051)]⟩,
     ⟨(blockIndex 155), (blockIndex 292), mark155, mark292, template270, [
       (EN.Certificate.SharedKeys.v44287, maskMove510), (EN.Certificate.SharedKeys.v44675,
       maskMove1051)]⟩,
     ⟨(blockIndex 155), (blockIndex 293), mark155, mark293, template270, [
       (EN.Certificate.SharedKeys.v44273, maskMove511), (EN.Certificate.SharedKeys.v44653,
       maskMove1052)]⟩,
     ⟨(blockIndex 155), (blockIndex 294), mark155, mark294, template270, [
       (EN.Certificate.SharedKeys.v44278, maskMove510), (EN.Certificate.SharedKeys.v44667,
       maskMove1051)]⟩,
     ⟨(blockIndex 155), (blockIndex 316), mark155, mark316, template265, [
       (EN.Certificate.SharedKeys.v42897, maskMove518), (EN.Certificate.SharedKeys.v44704,
       maskMove1065)]⟩,
     ⟨(blockIndex 155), (blockIndex 318), mark155, mark318, template265, [
       (EN.Certificate.SharedKeys.v42899, maskMove518), (EN.Certificate.SharedKeys.v44706,
       maskMove1067)]⟩,
     ⟨(blockIndex 155), (blockIndex 319), mark155, mark319, template265, [
       (EN.Certificate.SharedKeys.v42901, maskMove518), (EN.Certificate.SharedKeys.v44709,
       maskMove1065)]⟩,
     ⟨(blockIndex 155), (blockIndex 320), mark155, mark320, template265, [
       (EN.Certificate.SharedKeys.v42895, maskMove518), (EN.Certificate.SharedKeys.v44711,
       maskMove1065)]⟩,
     ⟨(blockIndex 155), (blockIndex 321), mark155, mark321, template265, [
       (EN.Certificate.SharedKeys.v42896, maskMove518), (EN.Certificate.SharedKeys.v44712,
       maskMove1065)]⟩,
     ⟨(blockIndex 155), (blockIndex 322), mark155, mark322, template265, [
       (EN.Certificate.SharedKeys.v42897, maskMove521), (EN.Certificate.SharedKeys.v44686,
       maskMove1065)]⟩,
     ⟨(blockIndex 155), (blockIndex 325), mark155, mark325, template265, [
       (EN.Certificate.SharedKeys.v42899, maskMove521), (EN.Certificate.SharedKeys.v44688,
       maskMove1067)]⟩,
     ⟨(blockIndex 155), (blockIndex 326), mark155, mark326, template265, [
       (EN.Certificate.SharedKeys.v42901, maskMove521), (EN.Certificate.SharedKeys.v44699,
       maskMove1065)]⟩,
     ⟨(blockIndex 155), (blockIndex 327), mark155, mark327, template266, [
       (EN.Certificate.SharedKeys.v44584, maskMove527), (EN.Certificate.SharedKeys.v44750,
       maskMove1079)]⟩,
     ⟨(blockIndex 155), (blockIndex 329), mark155, mark329, template266, [
       (EN.Certificate.SharedKeys.v44586, maskMove529), (EN.Certificate.SharedKeys.v44752,
       maskMove1081)]⟩,
     ⟨(blockIndex 155), (blockIndex 330), mark155, mark330, template266, [
       (EN.Certificate.SharedKeys.v44590, maskMove527), (EN.Certificate.SharedKeys.v44755,
       maskMove1079)]⟩,
     ⟨(blockIndex 155), (blockIndex 331), mark155, mark331, template266, [
       (EN.Certificate.SharedKeys.v44576, maskMove527), (EN.Certificate.SharedKeys.v44723,
       maskMove1079)]⟩,
     ⟨(blockIndex 155), (blockIndex 332), mark155, mark332, template266, [
       (EN.Certificate.SharedKeys.v44592, maskMove527), (EN.Certificate.SharedKeys.v44757,
       maskMove1079)]⟩,
     ⟨(blockIndex 155), (blockIndex 333), mark155, mark333, template266, [
       (EN.Certificate.SharedKeys.v44593, maskMove527), (EN.Certificate.SharedKeys.v44758,
       maskMove1079)]⟩,
     ⟨(blockIndex 155), (blockIndex 334), mark155, mark334, template266, [
       (EN.Certificate.SharedKeys.v44584, maskMove531), (EN.Certificate.SharedKeys.v44732,
       maskMove1079)]⟩,
     ⟨(blockIndex 155), (blockIndex 337), mark155, mark337, template266, [
       (EN.Certificate.SharedKeys.v44586, maskMove533), (EN.Certificate.SharedKeys.v44734,
       maskMove1081)]⟩,
     ⟨(blockIndex 155), (blockIndex 338), mark155, mark338, template266, [
       (EN.Certificate.SharedKeys.v44590, maskMove531), (EN.Certificate.SharedKeys.v44745,
       maskMove1079)]⟩,
     ⟨(blockIndex 157), (blockIndex 157), mark157, mark157, template252, [
       (EN.Certificate.SharedKeys.v35876, maskMove275), (EN.Certificate.SharedKeys.v43698,
       maskMove797)]⟩,
     ⟨(blockIndex 157), (blockIndex 159), mark157, mark159, template252, [
       (EN.Certificate.SharedKeys.v35878, maskMove275), (EN.Certificate.SharedKeys.v43700,
       maskMove797)]⟩] (by checked_rfl)

end Representatives7936

namespace Representatives7968


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0007

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0008

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 157), (blockIndex 161), mark157, mark161, template253, [
      (EN.Certificate.SharedKeys.v37985, maskMove278), (EN.Certificate.SharedKeys.v43707,
      maskMove799)]⟩,
     ⟨(blockIndex 157), (blockIndex 162), mark157, mark162, template253, [
       (EN.Certificate.SharedKeys.v37988, maskMove279), (EN.Certificate.SharedKeys.v43709,
       maskMove802)]⟩,
     ⟨(blockIndex 157), (blockIndex 164), mark157, mark164, template253, [
       (EN.Certificate.SharedKeys.v37997, maskMove278), (EN.Certificate.SharedKeys.v43712,
       maskMove799)]⟩,
     ⟨(blockIndex 157), (blockIndex 165), mark157, mark165, template253, [
       (EN.Certificate.SharedKeys.v37993, maskMove278), (EN.Certificate.SharedKeys.v43709,
       maskMove804)]⟩,
     ⟨(blockIndex 157), (blockIndex 166), mark157, mark166, template253, [
       (EN.Certificate.SharedKeys.v38001, maskMove278), (EN.Certificate.SharedKeys.v43715,
       maskMove799)]⟩,
     ⟨(blockIndex 157), (blockIndex 168), mark157, mark168, template253, [
       (EN.Certificate.SharedKeys.v38005, maskMove278), (EN.Certificate.SharedKeys.v43715,
       maskMove801)]⟩,
     ⟨(blockIndex 157), (blockIndex 169), mark157, mark169, template253, [
       (EN.Certificate.SharedKeys.v38003, maskMove281), (EN.Certificate.SharedKeys.v43717,
       maskMove805)]⟩,
     ⟨(blockIndex 157), (blockIndex 170), mark157, mark170, template253, [
       (EN.Certificate.SharedKeys.v38007, maskMove279), (EN.Certificate.SharedKeys.v43717,
       maskMove806)]⟩,
     ⟨(blockIndex 157), (blockIndex 172), mark157, mark172, template254, [
       (EN.Certificate.SharedKeys.v12163, maskMove53)]⟩,
     ⟨(blockIndex 157), (blockIndex 173), mark157, mark173, template255, [
       (EN.Certificate.SharedKeys.v37868, maskMove368), (EN.Certificate.SharedKeys.v44038,
       maskMove893)]⟩,
     ⟨(blockIndex 157), (blockIndex 174), mark157, mark174, template254, [
       (EN.Certificate.SharedKeys.v12175, maskMove54)]⟩,
     ⟨(blockIndex 157), (blockIndex 175), mark157, mark175, template255, [
       (EN.Certificate.SharedKeys.v37870, maskMove369), (EN.Certificate.SharedKeys.v44039,
       maskMove893)]⟩,
     ⟨(blockIndex 157), (blockIndex 178), mark157, mark178, template254, [
       (EN.Certificate.SharedKeys.v12193, maskMove53)]⟩,
     ⟨(blockIndex 157), (blockIndex 179), mark157, mark179, template255, [
       (EN.Certificate.SharedKeys.v37856, maskMove368), (EN.Certificate.SharedKeys.v44036,
       maskMove893)]⟩,
     ⟨(blockIndex 157), (blockIndex 180), mark157, mark180, template254, [
       (EN.Certificate.SharedKeys.v12211, maskMove53)]⟩,
     ⟨(blockIndex 157), (blockIndex 181), mark157, mark181, template255, [
       (EN.Certificate.SharedKeys.v37864, maskMove368), (EN.Certificate.SharedKeys.v44040,
       maskMove893)]⟩,
     ⟨(blockIndex 157), (blockIndex 184), mark157, mark184, template254, [
       (EN.Certificate.SharedKeys.v12218, maskMove57)]⟩,
     ⟨(blockIndex 157), (blockIndex 185), mark157, mark185, template255, [
       (EN.Certificate.SharedKeys.v37866, maskMove370), (EN.Certificate.SharedKeys.v44041,
       maskMove893)]⟩,
     ⟨(blockIndex 157), (blockIndex 186), mark157, mark186, template255, [
       (EN.Certificate.SharedKeys.v37860, maskMove368), (EN.Certificate.SharedKeys.v44037,
       maskMove893)]⟩,
     ⟨(blockIndex 157), (blockIndex 187), mark157, mark187, template256, [
       (EN.Certificate.SharedKeys.v43786, maskMove377), (EN.Certificate.SharedKeys.v44062,
       maskMove897)]⟩,
     ⟨(blockIndex 157), (blockIndex 188), mark157, mark188, template256, [
       (EN.Certificate.SharedKeys.v43788, maskMove379), (EN.Certificate.SharedKeys.v44063,
       maskMove898)]⟩,
     ⟨(blockIndex 157), (blockIndex 190), mark157, mark190, template256, [
       (EN.Certificate.SharedKeys.v43781, maskMove377), (EN.Certificate.SharedKeys.v44069,
       maskMove897)]⟩,
     ⟨(blockIndex 157), (blockIndex 191), mark157, mark191, template256, [
       (EN.Certificate.SharedKeys.v43781, maskMove378), (EN.Certificate.SharedKeys.v44055,
       maskMove897)]⟩,
     ⟨(blockIndex 157), (blockIndex 192), mark157, mark192, template256, [
       (EN.Certificate.SharedKeys.v43794, maskMove377), (EN.Certificate.SharedKeys.v44080,
       maskMove897)]⟩,
     ⟨(blockIndex 157), (blockIndex 194), mark157, mark194, template256, [
       (EN.Certificate.SharedKeys.v43795, maskMove381), (EN.Certificate.SharedKeys.v44081,
       maskMove897)]⟩,
     ⟨(blockIndex 157), (blockIndex 195), mark157, mark195, template256, [
       (EN.Certificate.SharedKeys.v43791, maskMove377), (EN.Certificate.SharedKeys.v44076,
       maskMove897)]⟩,
     ⟨(blockIndex 157), (blockIndex 196), mark157, mark196, template257, [
       (EN.Certificate.SharedKeys.v38623, maskMove391), (EN.Certificate.SharedKeys.v44345,
       maskMove903)]⟩,
     ⟨(blockIndex 157), (blockIndex 197), mark157, mark197, template257, [
       (EN.Certificate.SharedKeys.v38635, maskMove391), (EN.Certificate.SharedKeys.v44355,
       maskMove903)]⟩,
     ⟨(blockIndex 157), (blockIndex 199), mark157, mark199, template257, [
       (EN.Certificate.SharedKeys.v38632, maskMove391), (EN.Certificate.SharedKeys.v44365,
       maskMove903)]⟩,
     ⟨(blockIndex 157), (blockIndex 200), mark157, mark200, template257, [
       (EN.Certificate.SharedKeys.v38613, maskMove391), (EN.Certificate.SharedKeys.v44388,
       maskMove903)]⟩,
     ⟨(blockIndex 157), (blockIndex 202), mark157, mark202, template257, [
       (EN.Certificate.SharedKeys.v38631, maskMove391), (EN.Certificate.SharedKeys.v44372,
       maskMove903)]⟩,
     ⟨(blockIndex 157), (blockIndex 203), mark157, mark203, template257, [
       (EN.Certificate.SharedKeys.v38634, maskMove391), (EN.Certificate.SharedKeys.v44390,
       maskMove903)]⟩] (by checked_rfl)

end Representatives7968

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives8000


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0008

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 157), (blockIndex 204), mark157, mark204, template257, [
      (EN.Certificate.SharedKeys.v38633, maskMove391), (EN.Certificate.SharedKeys.v44383,
      maskMove903)]⟩,
     ⟨(blockIndex 157), (blockIndex 205), mark157, mark205, template258, [
       (EN.Certificate.SharedKeys.v43988, maskMove398), (EN.Certificate.SharedKeys.v44417,
       maskMove908)]⟩,
     ⟨(blockIndex 157), (blockIndex 206), mark157, mark206, template258, [
       (EN.Certificate.SharedKeys.v43998, maskMove398), (EN.Certificate.SharedKeys.v44427,
       maskMove908)]⟩,
     ⟨(blockIndex 157), (blockIndex 208), mark157, mark208, template258, [
       (EN.Certificate.SharedKeys.v44006, maskMove398), (EN.Certificate.SharedKeys.v44437,
       maskMove908)]⟩,
     ⟨(blockIndex 157), (blockIndex 209), mark157, mark209, template258, [
       (EN.Certificate.SharedKeys.v43979, maskMove398), (EN.Certificate.SharedKeys.v44407,
       maskMove908)]⟩,
     ⟨(blockIndex 157), (blockIndex 210), mark157, mark210, template258, [
       (EN.Certificate.SharedKeys.v44022, maskMove398), (EN.Certificate.SharedKeys.v44460,
       maskMove908)]⟩,
     ⟨(blockIndex 157), (blockIndex 212), mark157, mark212, template258, [
       (EN.Certificate.SharedKeys.v44012, maskMove398), (EN.Certificate.SharedKeys.v44444,
       maskMove908)]⟩,
     ⟨(blockIndex 157), (blockIndex 213), mark157, mark213, template258, [
       (EN.Certificate.SharedKeys.v44027, maskMove398), (EN.Certificate.SharedKeys.v44462,
       maskMove908)]⟩,
     ⟨(blockIndex 157), (blockIndex 214), mark157, mark214, template258, [
       (EN.Certificate.SharedKeys.v44017, maskMove398), (EN.Certificate.SharedKeys.v44455,
       maskMove908)]⟩,
     ⟨(blockIndex 157), (blockIndex 215), mark157, mark215, template259, [
       (EN.Certificate.SharedKeys.v38656, maskMove404), (EN.Certificate.SharedKeys.v44358,
       maskMove913)]⟩,
     ⟨(blockIndex 157), (blockIndex 216), mark157, mark216, template259, [
       (EN.Certificate.SharedKeys.v38629, maskMove404), (EN.Certificate.SharedKeys.v44347,
       maskMove913)]⟩,
     ⟨(blockIndex 157), (blockIndex 217), mark157, mark217, template259, [
       (EN.Certificate.SharedKeys.v38658, maskMove405), (EN.Certificate.SharedKeys.v44359,
       maskMove914)]⟩,
     ⟨(blockIndex 157), (blockIndex 218), mark157, mark218, template259, [
       (EN.Certificate.SharedKeys.v38647, maskMove404), (EN.Certificate.SharedKeys.v44367,
       maskMove913)]⟩,
     ⟨(blockIndex 157), (blockIndex 219), mark157, mark219, template259, [
       (EN.Certificate.SharedKeys.v38619, maskMove404), (EN.Certificate.SharedKeys.v44393,
       maskMove913)]⟩,
     ⟨(blockIndex 157), (blockIndex 220), mark157, mark220, template259, [
       (EN.Certificate.SharedKeys.v38654, maskMove404), (EN.Certificate.SharedKeys.v44398,
       maskMove913)]⟩,
     ⟨(blockIndex 157), (blockIndex 221), mark157, mark221, template259, [
       (EN.Certificate.SharedKeys.v38621, maskMove405), (EN.Certificate.SharedKeys.v44394,
       maskMove914)]⟩,
     ⟨(blockIndex 157), (blockIndex 222), mark157, mark222, template259, [
       (EN.Certificate.SharedKeys.v38642, maskMove404), (EN.Certificate.SharedKeys.v44374,
       maskMove913)]⟩,
     ⟨(blockIndex 157), (blockIndex 223), mark157, mark223, template259, [
       (EN.Certificate.SharedKeys.v38651, maskMove404), (EN.Certificate.SharedKeys.v44385,
       maskMove913)]⟩,
     ⟨(blockIndex 157), (blockIndex 224), mark157, mark224, template260, [
       (EN.Certificate.SharedKeys.v44000, maskMove412), (EN.Certificate.SharedKeys.v44430,
       maskMove919)]⟩,
     ⟨(blockIndex 157), (blockIndex 225), mark157, mark225, template260, [
       (EN.Certificate.SharedKeys.v43990, maskMove412), (EN.Certificate.SharedKeys.v44419,
       maskMove919)]⟩,
     ⟨(blockIndex 157), (blockIndex 226), mark157, mark226, template260, [
       (EN.Certificate.SharedKeys.v44001, maskMove413), (EN.Certificate.SharedKeys.v44431,
       maskMove920)]⟩,
     ⟨(blockIndex 157), (blockIndex 227), mark157, mark227, template260, [
       (EN.Certificate.SharedKeys.v44008, maskMove412), (EN.Certificate.SharedKeys.v44439,
       maskMove919)]⟩,
     ⟨(blockIndex 157), (blockIndex 228), mark157, mark228, template260, [
       (EN.Certificate.SharedKeys.v43981, maskMove412), (EN.Certificate.SharedKeys.v44409,
       maskMove919)]⟩,
     ⟨(blockIndex 157), (blockIndex 229), mark157, mark229, template260, [
       (EN.Certificate.SharedKeys.v44024, maskMove412), (EN.Certificate.SharedKeys.v44465,
       maskMove919)]⟩,
     ⟨(blockIndex 157), (blockIndex 230), mark157, mark230, template260, [
       (EN.Certificate.SharedKeys.v44030, maskMove412), (EN.Certificate.SharedKeys.v44470,
       maskMove919)]⟩,
     ⟨(blockIndex 157), (blockIndex 231), mark157, mark231, template260, [
       (EN.Certificate.SharedKeys.v44025, maskMove413), (EN.Certificate.SharedKeys.v44466,
       maskMove920)]⟩,
     ⟨(blockIndex 157), (blockIndex 232), mark157, mark232, template260, [
       (EN.Certificate.SharedKeys.v44014, maskMove412), (EN.Certificate.SharedKeys.v44446,
       maskMove919)]⟩,
     ⟨(blockIndex 157), (blockIndex 233), mark157, mark233, template260, [
       (EN.Certificate.SharedKeys.v44019, maskMove412), (EN.Certificate.SharedKeys.v44457,
       maskMove919)]⟩,
     ⟨(blockIndex 157), (blockIndex 234), mark157, mark234, template261, [
       (EN.Certificate.SharedKeys.v41514, maskMove417), (EN.Certificate.SharedKeys.v44607,
       maskMove925)]⟩,
     ⟨(blockIndex 157), (blockIndex 235), mark157, mark235, template261, [
       (EN.Certificate.SharedKeys.v41517, maskMove418), (EN.Certificate.SharedKeys.v44609,
       maskMove926)]⟩,
     ⟨(blockIndex 157), (blockIndex 236), mark157, mark236, template261, [
       (EN.Certificate.SharedKeys.v41532, maskMove417), (EN.Certificate.SharedKeys.v44617,
       maskMove925)]⟩,
     ⟨(blockIndex 157), (blockIndex 237), mark157, mark237, template261, [
       (EN.Certificate.SharedKeys.v41534, maskMove417), (EN.Certificate.SharedKeys.v44623,
       maskMove925)]⟩] (by checked_rfl)

end Representatives8000

namespace Representatives8032


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0008

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 157), (blockIndex 238), mark157, mark238, template261, [
      (EN.Certificate.SharedKeys.v41495, maskMove417), (EN.Certificate.SharedKeys.v44627,
      maskMove925)]⟩,
     ⟨(blockIndex 157), (blockIndex 239), mark157, mark239, template261, [
       (EN.Certificate.SharedKeys.v41503, maskMove417), (EN.Certificate.SharedKeys.v44630,
       maskMove925)]⟩,
     ⟨(blockIndex 157), (blockIndex 240), mark157, mark240, template261, [
       (EN.Certificate.SharedKeys.v41523, maskMove417), (EN.Certificate.SharedKeys.v44608,
       maskMove927)]⟩,
     ⟨(blockIndex 157), (blockIndex 241), mark157, mark241, template261, [
       (EN.Certificate.SharedKeys.v41507, maskMove418), (EN.Certificate.SharedKeys.v44632,
       maskMove925)]⟩,
     ⟨(blockIndex 157), (blockIndex 242), mark157, mark242, template261, [
       (EN.Certificate.SharedKeys.v41525, maskMove418), (EN.Certificate.SharedKeys.v44610,
       maskMove928)]⟩,
     ⟨(blockIndex 157), (blockIndex 243), mark157, mark243, template261, [
       (EN.Certificate.SharedKeys.v41535, maskMove417), (EN.Certificate.SharedKeys.v44624,
       maskMove927)]⟩,
     ⟨(blockIndex 157), (blockIndex 244), mark157, mark244, template262, [
       (EN.Certificate.SharedKeys.v44248, maskMove422), (EN.Certificate.SharedKeys.v44651,
       maskMove933)]⟩,
     ⟨(blockIndex 157), (blockIndex 245), mark157, mark245, template262, [
       (EN.Certificate.SharedKeys.v44250, maskMove423), (EN.Certificate.SharedKeys.v44653,
       maskMove934)]⟩,
     ⟨(blockIndex 157), (blockIndex 246), mark157, mark246, template262, [
       (EN.Certificate.SharedKeys.v44258, maskMove422), (EN.Certificate.SharedKeys.v44661,
       maskMove933)]⟩,
     ⟨(blockIndex 157), (blockIndex 247), mark157, mark247, template262, [
       (EN.Certificate.SharedKeys.v44265, maskMove422), (EN.Certificate.SharedKeys.v44667,
       maskMove933)]⟩,
     ⟨(blockIndex 157), (blockIndex 248), mark157, mark248, template262, [
       (EN.Certificate.SharedKeys.v44237, maskMove422), (EN.Certificate.SharedKeys.v44640,
       maskMove933)]⟩,
     ⟨(blockIndex 157), (blockIndex 249), mark157, mark249, template262, [
       (EN.Certificate.SharedKeys.v44283, maskMove422), (EN.Certificate.SharedKeys.v44671,
       maskMove933)]⟩,
     ⟨(blockIndex 157), (blockIndex 250), mark157, mark250, template262, [
       (EN.Certificate.SharedKeys.v44286, maskMove422), (EN.Certificate.SharedKeys.v44674,
       maskMove933)]⟩,
     ⟨(blockIndex 157), (blockIndex 251), mark157, mark251, template262, [
       (EN.Certificate.SharedKeys.v44272, maskMove422), (EN.Certificate.SharedKeys.v44652,
       maskMove935)]⟩,
     ⟨(blockIndex 157), (blockIndex 252), mark157, mark252, template262, [
       (EN.Certificate.SharedKeys.v44288, maskMove423), (EN.Certificate.SharedKeys.v44676,
       maskMove933)]⟩,
     ⟨(blockIndex 157), (blockIndex 253), mark157, mark253, template262, [
       (EN.Certificate.SharedKeys.v44274, maskMove423), (EN.Certificate.SharedKeys.v44654,
       maskMove936)]⟩,
     ⟨(blockIndex 157), (blockIndex 254), mark157, mark254, template262, [
       (EN.Certificate.SharedKeys.v44279, maskMove422), (EN.Certificate.SharedKeys.v44668,
       maskMove935)]⟩,
     ⟨(blockIndex 157), (blockIndex 295), mark157, mark295, template263, [
       (EN.Certificate.SharedKeys.v41537, maskMove514), (EN.Certificate.SharedKeys.v44619,
       maskMove1055)]⟩,
     ⟨(blockIndex 157), (blockIndex 296), mark157, mark296, template263, [
       (EN.Certificate.SharedKeys.v41519, maskMove514), (EN.Certificate.SharedKeys.v44611,
       maskMove1055)]⟩,
     ⟨(blockIndex 157), (blockIndex 298), mark157, mark298, template263, [
       (EN.Certificate.SharedKeys.v41541, maskMove514), (EN.Certificate.SharedKeys.v44625,
       maskMove1055)]⟩,
     ⟨(blockIndex 157), (blockIndex 299), mark157, mark299, template263, [
       (EN.Certificate.SharedKeys.v41509, maskMove514), (EN.Certificate.SharedKeys.v44633,
       maskMove1056)]⟩,
     ⟨(blockIndex 157), (blockIndex 301), mark157, mark301, template263, [
       (EN.Certificate.SharedKeys.v41497, maskMove514), (EN.Certificate.SharedKeys.v44628,
       maskMove1055)]⟩,
     ⟨(blockIndex 157), (blockIndex 302), mark157, mark302, template263, [
       (EN.Certificate.SharedKeys.v41527, maskMove514), (EN.Certificate.SharedKeys.v44611,
       maskMove1056)]⟩,
     ⟨(blockIndex 157), (blockIndex 304), mark157, mark304, template263, [
       (EN.Certificate.SharedKeys.v41542, maskMove514), (EN.Certificate.SharedKeys.v44625,
       maskMove1056)]⟩,
     ⟨(blockIndex 157), (blockIndex 305), mark157, mark305, template264, [
       (EN.Certificate.SharedKeys.v44259, maskMove516), (EN.Certificate.SharedKeys.v44663,
       maskMove1060)]⟩,
     ⟨(blockIndex 157), (blockIndex 306), mark157, mark306, template264, [
       (EN.Certificate.SharedKeys.v44251, maskMove516), (EN.Certificate.SharedKeys.v44655,
       maskMove1060)]⟩,
     ⟨(blockIndex 157), (blockIndex 308), mark157, mark308, template264, [
       (EN.Certificate.SharedKeys.v44266, maskMove516), (EN.Certificate.SharedKeys.v44669,
       maskMove1060)]⟩,
     ⟨(blockIndex 157), (blockIndex 309), mark157, mark309, template264, [
       (EN.Certificate.SharedKeys.v44238, maskMove516), (EN.Certificate.SharedKeys.v44641,
       maskMove1060)]⟩,
     ⟨(blockIndex 157), (blockIndex 310), mark157, mark310, template264, [
       (EN.Certificate.SharedKeys.v44289, maskMove516), (EN.Certificate.SharedKeys.v44677,
       maskMove1061)]⟩,
     ⟨(blockIndex 157), (blockIndex 312), mark157, mark312, template264, [
       (EN.Certificate.SharedKeys.v44284, maskMove516), (EN.Certificate.SharedKeys.v44672,
       maskMove1060)]⟩,
     ⟨(blockIndex 157), (blockIndex 313), mark157, mark313, template264, [
       (EN.Certificate.SharedKeys.v44275, maskMove516), (EN.Certificate.SharedKeys.v44655,
       maskMove1061)]⟩,
     ⟨(blockIndex 157), (blockIndex 315), mark157, mark315, template264, [
       (EN.Certificate.SharedKeys.v44280, maskMove516), (EN.Certificate.SharedKeys.v44669,
       maskMove1061)]⟩] (by checked_rfl)

end Representatives8032

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives8064


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part014

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0008

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 157), (blockIndex 316), mark157, mark316, template265, [
      (EN.Certificate.SharedKeys.v42904, maskMove518), (EN.Certificate.SharedKeys.v44705,
      maskMove1065)]⟩,
     ⟨(blockIndex 157), (blockIndex 317), mark157, mark317, template265, [
       (EN.Certificate.SharedKeys.v42907, maskMove519), (EN.Certificate.SharedKeys.v44707,
       maskMove1066)]⟩,
     ⟨(blockIndex 157), (blockIndex 319), mark157, mark319, template265, [
       (EN.Certificate.SharedKeys.v42912, maskMove518), (EN.Certificate.SharedKeys.v44710,
       maskMove1065)]⟩,
     ⟨(blockIndex 157), (blockIndex 320), mark157, mark320, template265, [
       (EN.Certificate.SharedKeys.v42898, maskMove518), (EN.Certificate.SharedKeys.v44713,
       maskMove1065)]⟩,
     ⟨(blockIndex 157), (blockIndex 322), mark157, mark322, template265, [
       (EN.Certificate.SharedKeys.v42904, maskMove521), (EN.Certificate.SharedKeys.v44687,
       maskMove1065)]⟩,
     ⟨(blockIndex 157), (blockIndex 323), mark157, mark323, template265, [
       (EN.Certificate.SharedKeys.v42900, maskMove520), (EN.Certificate.SharedKeys.v44714,
       maskMove1068)]⟩,
     ⟨(blockIndex 157), (blockIndex 324), mark157, mark324, template265, [
       (EN.Certificate.SharedKeys.v42907, maskMove522), (EN.Certificate.SharedKeys.v44689,
       maskMove1066)]⟩,
     ⟨(blockIndex 157), (blockIndex 326), mark157, mark326, template265, [
       (EN.Certificate.SharedKeys.v42912, maskMove521), (EN.Certificate.SharedKeys.v44700,
       maskMove1065)]⟩,
     ⟨(blockIndex 157), (blockIndex 327), mark157, mark327, template266, [
       (EN.Certificate.SharedKeys.v44585, maskMove527), (EN.Certificate.SharedKeys.v44751,
       maskMove1079)]⟩,
     ⟨(blockIndex 157), (blockIndex 328), mark157, mark328, template266, [
       (EN.Certificate.SharedKeys.v44587, maskMove528), (EN.Certificate.SharedKeys.v44753,
       maskMove1080)]⟩,
     ⟨(blockIndex 157), (blockIndex 330), mark157, mark330, template266, [
       (EN.Certificate.SharedKeys.v44591, maskMove527), (EN.Certificate.SharedKeys.v44756,
       maskMove1079)]⟩,
     ⟨(blockIndex 157), (blockIndex 331), mark157, mark331, template266, [
       (EN.Certificate.SharedKeys.v44577, maskMove527), (EN.Certificate.SharedKeys.v44724,
       maskMove1079)]⟩,
     ⟨(blockIndex 157), (blockIndex 332), mark157, mark332, template266, [
       (EN.Certificate.SharedKeys.v44594, maskMove527), (EN.Certificate.SharedKeys.v44759,
       maskMove1079)]⟩,
     ⟨(blockIndex 157), (blockIndex 334), mark157, mark334, template266, [
       (EN.Certificate.SharedKeys.v44585, maskMove531), (EN.Certificate.SharedKeys.v44733,
       maskMove1079)]⟩,
     ⟨(blockIndex 157), (blockIndex 335), mark157, mark335, template266, [
       (EN.Certificate.SharedKeys.v44595, maskMove530), (EN.Certificate.SharedKeys.v44760,
       maskMove1082)]⟩,
     ⟨(blockIndex 157), (blockIndex 336), mark157, mark336, template266, [
       (EN.Certificate.SharedKeys.v44587, maskMove532), (EN.Certificate.SharedKeys.v44735,
       maskMove1080)]⟩,
     ⟨(blockIndex 157), (blockIndex 338), mark157, mark338, template266, [
       (EN.Certificate.SharedKeys.v44591, maskMove531), (EN.Certificate.SharedKeys.v44746,
       maskMove1079)]⟩,
     ⟨(blockIndex 161), (blockIndex 161), mark161, mark161, template271, [
       (EN.Certificate.SharedKeys.v38106, maskMove282), (EN.Certificate.SharedKeys.v43720,
       maskMove807)]⟩,
     ⟨(blockIndex 161), (blockIndex 162), mark161, mark162, template271, [
       (EN.Certificate.SharedKeys.v38107, maskMove282), (EN.Certificate.SharedKeys.v43721,
       maskMove807)]⟩,
     ⟨(blockIndex 161), (blockIndex 164), mark161, mark164, template271, [
       (EN.Certificate.SharedKeys.v38109, maskMove282), (EN.Certificate.SharedKeys.v43722,
       maskMove807)]⟩,
     ⟨(blockIndex 161), (blockIndex 165), mark161, mark165, template271, [
       (EN.Certificate.SharedKeys.v38108, maskMove283), (EN.Certificate.SharedKeys.v43721,
       maskMove810)]⟩,
     ⟨(blockIndex 161), (blockIndex 166), mark161, mark166, template271, [
       (EN.Certificate.SharedKeys.v38110, maskMove282), (EN.Certificate.SharedKeys.v43723,
       maskMove807)]⟩,
     ⟨(blockIndex 161), (blockIndex 168), mark161, mark168, template271, [
       (EN.Certificate.SharedKeys.v38111, maskMove283), (EN.Certificate.SharedKeys.v43723,
       maskMove810)]⟩,
     ⟨(blockIndex 161), (blockIndex 169), mark161, mark169, template271, [
       (EN.Certificate.SharedKeys.v38112, maskMove282), (EN.Certificate.SharedKeys.v43724,
       maskMove807)]⟩,
     ⟨(blockIndex 161), (blockIndex 170), mark161, mark170, template271, [
       (EN.Certificate.SharedKeys.v38113, maskMove283), (EN.Certificate.SharedKeys.v43724,
       maskMove809)]⟩,
     ⟨(blockIndex 161), (blockIndex 172), mark161, mark172, template272, [
       (EN.Certificate.SharedKeys.v12236, maskMove58)]⟩,
     ⟨(blockIndex 161), (blockIndex 173), mark161, mark173, template273, [
       (EN.Certificate.SharedKeys.v43651, maskMove371), (EN.Certificate.SharedKeys.v44089,
       maskMove894)]⟩,
     ⟨(blockIndex 161), (blockIndex 174), mark161, mark174, template272, [
       (EN.Certificate.SharedKeys.v12241, maskMove58)]⟩,
     ⟨(blockIndex 161), (blockIndex 175), mark161, mark175, template273, [
       (EN.Certificate.SharedKeys.v43652, maskMove371), (EN.Certificate.SharedKeys.v44090,
       maskMove894)]⟩,
     ⟨(blockIndex 161), (blockIndex 178), mark161, mark178, template272, [
       (EN.Certificate.SharedKeys.v12246, maskMove58)]⟩,
     ⟨(blockIndex 161), (blockIndex 179), mark161, mark179, template273, [
       (EN.Certificate.SharedKeys.v43646, maskMove371), (EN.Certificate.SharedKeys.v44091,
       maskMove894)]⟩,
     ⟨(blockIndex 161), (blockIndex 180), mark161, mark180, template272, [
       (EN.Certificate.SharedKeys.v12251, maskMove58)]⟩] (by checked_rfl)

end Representatives8064

namespace Representatives8096


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0008

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 161), (blockIndex 181), mark161, mark181, template273, [
      (EN.Certificate.SharedKeys.v43653, maskMove371), (EN.Certificate.SharedKeys.v44096,
      maskMove894)]⟩,
     ⟨(blockIndex 161), (blockIndex 184), mark161, mark184, template272, [
       (EN.Certificate.SharedKeys.v12257, maskMove58)]⟩,
     ⟨(blockIndex 161), (blockIndex 185), mark161, mark185, template273, [
       (EN.Certificate.SharedKeys.v43654, maskMove371), (EN.Certificate.SharedKeys.v44097,
       maskMove894)]⟩,
     ⟨(blockIndex 161), (blockIndex 186), mark161, mark186, template273, [
       (EN.Certificate.SharedKeys.v43649, maskMove371), (EN.Certificate.SharedKeys.v44093,
       maskMove894)]⟩,
     ⟨(blockIndex 161), (blockIndex 187), mark161, mark187, template274, [
       (EN.Certificate.SharedKeys.v43803, maskMove382), (EN.Certificate.SharedKeys.v44121,
       maskMove900)]⟩,
     ⟨(blockIndex 161), (blockIndex 188), mark161, mark188, template274, [
       (EN.Certificate.SharedKeys.v43804, maskMove382), (EN.Certificate.SharedKeys.v44122,
       maskMove900)]⟩,
     ⟨(blockIndex 161), (blockIndex 190), mark161, mark190, template274, [
       (EN.Certificate.SharedKeys.v43799, maskMove382), (EN.Certificate.SharedKeys.v44123,
       maskMove900)]⟩,
     ⟨(blockIndex 161), (blockIndex 191), mark161, mark191, template274, [
       (EN.Certificate.SharedKeys.v43799, maskMove383), (EN.Certificate.SharedKeys.v44108,
       maskMove900)]⟩,
     ⟨(blockIndex 161), (blockIndex 192), mark161, mark192, template274, [
       (EN.Certificate.SharedKeys.v43806, maskMove382), (EN.Certificate.SharedKeys.v44128,
       maskMove900)]⟩,
     ⟨(blockIndex 161), (blockIndex 194), mark161, mark194, template274, [
       (EN.Certificate.SharedKeys.v43807, maskMove382), (EN.Certificate.SharedKeys.v44129,
       maskMove900)]⟩,
     ⟨(blockIndex 161), (blockIndex 195), mark161, mark195, template274, [
       (EN.Certificate.SharedKeys.v43805, maskMove382), (EN.Certificate.SharedKeys.v44125,
       maskMove900)]⟩,
     ⟨(blockIndex 161), (blockIndex 196), mark161, mark196, template275, [
       (EN.Certificate.SharedKeys.v44084, maskMove395), (EN.Certificate.SharedKeys.v44472,
       maskMove905)]⟩,
     ⟨(blockIndex 161), (blockIndex 197), mark161, mark197, template275, [
       (EN.Certificate.SharedKeys.v44085, maskMove392), (EN.Certificate.SharedKeys.v44474,
       maskMove905)]⟩,
     ⟨(blockIndex 161), (blockIndex 199), mark161, mark199, template275, [
       (EN.Certificate.SharedKeys.v44086, maskMove392), (EN.Certificate.SharedKeys.v44475,
       maskMove905)]⟩,
     ⟨(blockIndex 161), (blockIndex 200), mark161, mark200, template275, [
       (EN.Certificate.SharedKeys.v44085, maskMove395), (EN.Certificate.SharedKeys.v44480,
       maskMove905)]⟩,
     ⟨(blockIndex 161), (blockIndex 202), mark161, mark202, template275, [
       (EN.Certificate.SharedKeys.v44086, maskMove395), (EN.Certificate.SharedKeys.v44476,
       maskMove905)]⟩,
     ⟨(blockIndex 161), (blockIndex 203), mark161, mark203, template275, [
       (EN.Certificate.SharedKeys.v44088, maskMove395), (EN.Certificate.SharedKeys.v44482,
       maskMove905)]⟩,
     ⟨(blockIndex 161), (blockIndex 204), mark161, mark204, template275, [
       (EN.Certificate.SharedKeys.v44087, maskMove395), (EN.Certificate.SharedKeys.v44478,
       maskMove905)]⟩,
     ⟨(blockIndex 161), (blockIndex 205), mark161, mark205, template276, [
       (EN.Certificate.SharedKeys.v44114, maskMove400), (EN.Certificate.SharedKeys.v44527,
       maskMove910)]⟩,
     ⟨(blockIndex 161), (blockIndex 206), mark161, mark206, template276, [
       (EN.Certificate.SharedKeys.v44115, maskMove400), (EN.Certificate.SharedKeys.v44529,
       maskMove910)]⟩,
     ⟨(blockIndex 161), (blockIndex 208), mark161, mark208, template276, [
       (EN.Certificate.SharedKeys.v44116, maskMove400), (EN.Certificate.SharedKeys.v44530,
       maskMove910)]⟩,
     ⟨(blockIndex 161), (blockIndex 209), mark161, mark209, template276, [
       (EN.Certificate.SharedKeys.v44107, maskMove400), (EN.Certificate.SharedKeys.v44519,
       maskMove910)]⟩,
     ⟨(blockIndex 161), (blockIndex 210), mark161, mark210, template276, [
       (EN.Certificate.SharedKeys.v44119, maskMove400), (EN.Certificate.SharedKeys.v44535,
       maskMove910)]⟩,
     ⟨(blockIndex 161), (blockIndex 212), mark161, mark212, template276, [
       (EN.Certificate.SharedKeys.v44117, maskMove400), (EN.Certificate.SharedKeys.v44531,
       maskMove910)]⟩,
     ⟨(blockIndex 161), (blockIndex 213), mark161, mark213, template276, [
       (EN.Certificate.SharedKeys.v44120, maskMove400), (EN.Certificate.SharedKeys.v44537,
       maskMove910)]⟩,
     ⟨(blockIndex 161), (blockIndex 214), mark161, mark214, template276, [
       (EN.Certificate.SharedKeys.v44118, maskMove400), (EN.Certificate.SharedKeys.v44533,
       maskMove910)]⟩,
     ⟨(blockIndex 161), (blockIndex 215), mark161, mark215, template277, [
       (EN.Certificate.SharedKeys.v44089, maskMove406), (EN.Certificate.SharedKeys.v44483,
       maskMove915)]⟩,
     ⟨(blockIndex 161), (blockIndex 216), mark161, mark216, template277, [
       (EN.Certificate.SharedKeys.v44085, maskMove406), (EN.Certificate.SharedKeys.v44474,
       maskMove915)]⟩,
     ⟨(blockIndex 161), (blockIndex 217), mark161, mark217, template277, [
       (EN.Certificate.SharedKeys.v44090, maskMove406), (EN.Certificate.SharedKeys.v44484,
       maskMove915)]⟩,
     ⟨(blockIndex 161), (blockIndex 218), mark161, mark218, template277, [
       (EN.Certificate.SharedKeys.v44091, maskMove406), (EN.Certificate.SharedKeys.v44485,
       maskMove915)]⟩,
     ⟨(blockIndex 161), (blockIndex 219), mark161, mark219, template277, [
       (EN.Certificate.SharedKeys.v44094, maskMove409), (EN.Certificate.SharedKeys.v44489,
       maskMove915)]⟩,
     ⟨(blockIndex 161), (blockIndex 220), mark161, mark220, template277, [
       (EN.Certificate.SharedKeys.v44096, maskMove406), (EN.Certificate.SharedKeys.v44491,
       maskMove915)]⟩] (by checked_rfl)

end Representatives8096

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives8128


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0008

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 161), (blockIndex 221), mark161, mark221, template277, [
      (EN.Certificate.SharedKeys.v44095, maskMove411), (EN.Certificate.SharedKeys.v44490,
      maskMove915)]⟩,
     ⟨(blockIndex 161), (blockIndex 222), mark161, mark222, template277, [
       (EN.Certificate.SharedKeys.v44092, maskMove406), (EN.Certificate.SharedKeys.v44486,
       maskMove915)]⟩,
     ⟨(blockIndex 161), (blockIndex 223), mark161, mark223, template277, [
       (EN.Certificate.SharedKeys.v44093, maskMove406), (EN.Certificate.SharedKeys.v44487,
       maskMove915)]⟩,
     ⟨(blockIndex 161), (blockIndex 224), mark161, mark224, template278, [
       (EN.Certificate.SharedKeys.v44121, maskMove414), (EN.Certificate.SharedKeys.v44538,
       maskMove921)]⟩,
     ⟨(blockIndex 161), (blockIndex 225), mark161, mark225, template278, [
       (EN.Certificate.SharedKeys.v44115, maskMove414), (EN.Certificate.SharedKeys.v44529,
       maskMove921)]⟩,
     ⟨(blockIndex 161), (blockIndex 226), mark161, mark226, template278, [
       (EN.Certificate.SharedKeys.v44122, maskMove414), (EN.Certificate.SharedKeys.v44539,
       maskMove921)]⟩,
     ⟨(blockIndex 161), (blockIndex 227), mark161, mark227, template278, [
       (EN.Certificate.SharedKeys.v44123, maskMove414), (EN.Certificate.SharedKeys.v44540,
       maskMove921)]⟩,
     ⟨(blockIndex 161), (blockIndex 228), mark161, mark228, template278, [
       (EN.Certificate.SharedKeys.v44108, maskMove414), (EN.Certificate.SharedKeys.v44520,
       maskMove921)]⟩,
     ⟨(blockIndex 161), (blockIndex 229), mark161, mark229, template278, [
       (EN.Certificate.SharedKeys.v44126, maskMove414), (EN.Certificate.SharedKeys.v44544,
       maskMove921)]⟩,
     ⟨(blockIndex 161), (blockIndex 230), mark161, mark230, template278, [
       (EN.Certificate.SharedKeys.v44128, maskMove414), (EN.Certificate.SharedKeys.v44546,
       maskMove921)]⟩,
     ⟨(blockIndex 161), (blockIndex 231), mark161, mark231, template278, [
       (EN.Certificate.SharedKeys.v44127, maskMove414), (EN.Certificate.SharedKeys.v44545,
       maskMove921)]⟩,
     ⟨(blockIndex 161), (blockIndex 232), mark161, mark232, template278, [
       (EN.Certificate.SharedKeys.v44124, maskMove414), (EN.Certificate.SharedKeys.v44541,
       maskMove921)]⟩,
     ⟨(blockIndex 161), (blockIndex 233), mark161, mark233, template278, [
       (EN.Certificate.SharedKeys.v44125, maskMove414), (EN.Certificate.SharedKeys.v44542,
       maskMove921)]⟩,
     ⟨(blockIndex 161), (blockIndex 234), mark161, mark234, template279, [
       (EN.Certificate.SharedKeys.v44472, maskMove419), (EN.Certificate.SharedKeys.v44679,
       maskMove929)]⟩,
     ⟨(blockIndex 161), (blockIndex 235), mark161, mark235, template279, [
       (EN.Certificate.SharedKeys.v44473, maskMove419), (EN.Certificate.SharedKeys.v44680,
       maskMove929)]⟩,
     ⟨(blockIndex 161), (blockIndex 236), mark161, mark236, template279, [
       (EN.Certificate.SharedKeys.v44474, maskMove419), (EN.Certificate.SharedKeys.v44681,
       maskMove929)]⟩,
     ⟨(blockIndex 161), (blockIndex 237), mark161, mark237, template279, [
       (EN.Certificate.SharedKeys.v44475, maskMove419), (EN.Certificate.SharedKeys.v44682,
       maskMove929)]⟩,
     ⟨(blockIndex 161), (blockIndex 238), mark161, mark238, template279, [
       (EN.Certificate.SharedKeys.v44479, maskMove419), (EN.Certificate.SharedKeys.v44686,
       maskMove929)]⟩,
     ⟨(blockIndex 161), (blockIndex 239), mark161, mark239, template279, [
       (EN.Certificate.SharedKeys.v44480, maskMove419), (EN.Certificate.SharedKeys.v44687,
       maskMove929)]⟩,
     ⟨(blockIndex 161), (blockIndex 240), mark161, mark240, template279, [
       (EN.Certificate.SharedKeys.v44476, maskMove419), (EN.Certificate.SharedKeys.v44683,
       maskMove929)]⟩,
     ⟨(blockIndex 161), (blockIndex 241), mark161, mark241, template279, [
       (EN.Certificate.SharedKeys.v44481, maskMove419), (EN.Certificate.SharedKeys.v44689,
       maskMove929)]⟩,
     ⟨(blockIndex 161), (blockIndex 242), mark161, mark242, template279, [
       (EN.Certificate.SharedKeys.v44477, maskMove419), (EN.Certificate.SharedKeys.v44684,
       maskMove929)]⟩,
     ⟨(blockIndex 161), (blockIndex 243), mark161, mark243, template279, [
       (EN.Certificate.SharedKeys.v44478, maskMove419), (EN.Certificate.SharedKeys.v44685,
       maskMove929)]⟩,
     ⟨(blockIndex 161), (blockIndex 244), mark161, mark244, template280, [
       (EN.Certificate.SharedKeys.v44527, maskMove424), (EN.Certificate.SharedKeys.v44725,
       maskMove937)]⟩,
     ⟨(blockIndex 161), (blockIndex 245), mark161, mark245, template280, [
       (EN.Certificate.SharedKeys.v44528, maskMove424), (EN.Certificate.SharedKeys.v44726,
       maskMove937)]⟩,
     ⟨(blockIndex 161), (blockIndex 246), mark161, mark246, template280, [
       (EN.Certificate.SharedKeys.v44529, maskMove424), (EN.Certificate.SharedKeys.v44727,
       maskMove937)]⟩,
     ⟨(blockIndex 161), (blockIndex 247), mark161, mark247, template280, [
       (EN.Certificate.SharedKeys.v44530, maskMove424), (EN.Certificate.SharedKeys.v44728,
       maskMove937)]⟩,
     ⟨(blockIndex 161), (blockIndex 248), mark161, mark248, template280, [
       (EN.Certificate.SharedKeys.v44519, maskMove424), (EN.Certificate.SharedKeys.v44718,
       maskMove937)]⟩,
     ⟨(blockIndex 161), (blockIndex 249), mark161, mark249, template280, [
       (EN.Certificate.SharedKeys.v44534, maskMove424), (EN.Certificate.SharedKeys.v44732,
       maskMove937)]⟩,
     ⟨(blockIndex 161), (blockIndex 250), mark161, mark250, template280, [
       (EN.Certificate.SharedKeys.v44535, maskMove424), (EN.Certificate.SharedKeys.v44733,
       maskMove937)]⟩,
     ⟨(blockIndex 161), (blockIndex 251), mark161, mark251, template280, [
       (EN.Certificate.SharedKeys.v44531, maskMove424), (EN.Certificate.SharedKeys.v44729,
       maskMove937)]⟩,
     ⟨(blockIndex 161), (blockIndex 252), mark161, mark252, template280, [
       (EN.Certificate.SharedKeys.v44536, maskMove424), (EN.Certificate.SharedKeys.v44735,
       maskMove937)]⟩] (by checked_rfl)

end Representatives8128

namespace Representatives8160


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0008

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 161), (blockIndex 253), mark161, mark253, template280, [
      (EN.Certificate.SharedKeys.v44532, maskMove424), (EN.Certificate.SharedKeys.v44730,
      maskMove937)]⟩,
     ⟨(blockIndex 161), (blockIndex 254), mark161, mark254, template280, [
       (EN.Certificate.SharedKeys.v44533, maskMove424), (EN.Certificate.SharedKeys.v44731,
       maskMove937)]⟩,
     ⟨(blockIndex 161), (blockIndex 295), mark161, mark295, template281, [
       (EN.Certificate.SharedKeys.v44483, maskMove515), (EN.Certificate.SharedKeys.v44690,
       maskMove1057)]⟩,
     ⟨(blockIndex 161), (blockIndex 296), mark161, mark296, template281, [
       (EN.Certificate.SharedKeys.v44474, maskMove515), (EN.Certificate.SharedKeys.v44681,
       maskMove1057)]⟩,
     ⟨(blockIndex 161), (blockIndex 298), mark161, mark298, template281, [
       (EN.Certificate.SharedKeys.v44485, maskMove515), (EN.Certificate.SharedKeys.v44691,
       maskMove1057)]⟩,
     ⟨(blockIndex 161), (blockIndex 299), mark161, mark299, template281, [
       (EN.Certificate.SharedKeys.v44489, maskMove515), (EN.Certificate.SharedKeys.v44695,
       maskMove1057)]⟩,
     ⟨(blockIndex 161), (blockIndex 301), mark161, mark301, template281, [
       (EN.Certificate.SharedKeys.v44488, maskMove515), (EN.Certificate.SharedKeys.v44694,
       maskMove1057)]⟩,
     ⟨(blockIndex 161), (blockIndex 302), mark161, mark302, template281, [
       (EN.Certificate.SharedKeys.v44486, maskMove515), (EN.Certificate.SharedKeys.v44692,
       maskMove1057)]⟩,
     ⟨(blockIndex 161), (blockIndex 304), mark161, mark304, template281, [
       (EN.Certificate.SharedKeys.v44487, maskMove515), (EN.Certificate.SharedKeys.v44693,
       maskMove1057)]⟩,
     ⟨(blockIndex 161), (blockIndex 305), mark161, mark305, template282, [
       (EN.Certificate.SharedKeys.v44538, maskMove517), (EN.Certificate.SharedKeys.v44736,
       maskMove1062)]⟩,
     ⟨(blockIndex 161), (blockIndex 306), mark161, mark306, template282, [
       (EN.Certificate.SharedKeys.v44529, maskMove517), (EN.Certificate.SharedKeys.v44727,
       maskMove1062)]⟩,
     ⟨(blockIndex 161), (blockIndex 308), mark161, mark308, template282, [
       (EN.Certificate.SharedKeys.v44540, maskMove517), (EN.Certificate.SharedKeys.v44737,
       maskMove1062)]⟩,
     ⟨(blockIndex 161), (blockIndex 309), mark161, mark309, template282, [
       (EN.Certificate.SharedKeys.v44520, maskMove517), (EN.Certificate.SharedKeys.v44719,
       maskMove1062)]⟩,
     ⟨(blockIndex 161), (blockIndex 310), mark161, mark310, template282, [
       (EN.Certificate.SharedKeys.v44544, maskMove517), (EN.Certificate.SharedKeys.v44741,
       maskMove1062)]⟩,
     ⟨(blockIndex 161), (blockIndex 312), mark161, mark312, template282, [
       (EN.Certificate.SharedKeys.v44543, maskMove517), (EN.Certificate.SharedKeys.v44740,
       maskMove1062)]⟩,
     ⟨(blockIndex 161), (blockIndex 313), mark161, mark313, template282, [
       (EN.Certificate.SharedKeys.v44541, maskMove517), (EN.Certificate.SharedKeys.v44738,
       maskMove1062)]⟩,
     ⟨(blockIndex 161), (blockIndex 315), mark161, mark315, template282, [
       (EN.Certificate.SharedKeys.v44542, maskMove517), (EN.Certificate.SharedKeys.v44739,
       maskMove1062)]⟩,
     ⟨(blockIndex 161), (blockIndex 316), mark161, mark316, template283, [
       (EN.Certificate.SharedKeys.v44679, maskMove523), (EN.Certificate.SharedKeys.v44763,
       maskMove1069)]⟩,
     ⟨(blockIndex 161), (blockIndex 317), mark161, mark317, template283, [
       (EN.Certificate.SharedKeys.v44680, maskMove523), (EN.Certificate.SharedKeys.v44764,
       maskMove1069)]⟩,
     ⟨(blockIndex 161), (blockIndex 319), mark161, mark319, template283, [
       (EN.Certificate.SharedKeys.v44682, maskMove523), (EN.Certificate.SharedKeys.v44765,
       maskMove1069)]⟩,
     ⟨(blockIndex 161), (blockIndex 320), mark161, mark320, template283, [
       (EN.Certificate.SharedKeys.v44686, maskMove523), (EN.Certificate.SharedKeys.v44769,
       maskMove1069)]⟩,
     ⟨(blockIndex 161), (blockIndex 322), mark161, mark322, template283, [
       (EN.Certificate.SharedKeys.v44683, maskMove523), (EN.Certificate.SharedKeys.v44766,
       maskMove1069)]⟩,
     ⟨(blockIndex 161), (blockIndex 323), mark161, mark323, template283, [
       (EN.Certificate.SharedKeys.v44688, maskMove523), (EN.Certificate.SharedKeys.v44770,
       maskMove1069)]⟩,
     ⟨(blockIndex 161), (blockIndex 324), mark161, mark324, template283, [
       (EN.Certificate.SharedKeys.v44684, maskMove523), (EN.Certificate.SharedKeys.v44767,
       maskMove1069)]⟩,
     ⟨(blockIndex 161), (blockIndex 326), mark161, mark326, template283, [
       (EN.Certificate.SharedKeys.v44685, maskMove523), (EN.Certificate.SharedKeys.v44768,
       maskMove1069)]⟩,
     ⟨(blockIndex 161), (blockIndex 327), mark161, mark327, template284, [
       (EN.Certificate.SharedKeys.v44725, maskMove534), (EN.Certificate.SharedKeys.v44781,
       maskMove1083)]⟩,
     ⟨(blockIndex 161), (blockIndex 328), mark161, mark328, template284, [
       (EN.Certificate.SharedKeys.v44726, maskMove534), (EN.Certificate.SharedKeys.v44782,
       maskMove1083)]⟩,
     ⟨(blockIndex 161), (blockIndex 330), mark161, mark330, template284, [
       (EN.Certificate.SharedKeys.v44728, maskMove534), (EN.Certificate.SharedKeys.v44783,
       maskMove1083)]⟩,
     ⟨(blockIndex 161), (blockIndex 331), mark161, mark331, template284, [
       (EN.Certificate.SharedKeys.v44718, maskMove534), (EN.Certificate.SharedKeys.v44778,
       maskMove1083)]⟩,
     ⟨(blockIndex 161), (blockIndex 332), mark161, mark332, template284, [
       (EN.Certificate.SharedKeys.v44732, maskMove534), (EN.Certificate.SharedKeys.v44787,
       maskMove1083)]⟩,
     ⟨(blockIndex 161), (blockIndex 334), mark161, mark334, template284, [
       (EN.Certificate.SharedKeys.v44729, maskMove534), (EN.Certificate.SharedKeys.v44784,
       maskMove1083)]⟩,
     ⟨(blockIndex 161), (blockIndex 335), mark161, mark335, template284, [
       (EN.Certificate.SharedKeys.v44734, maskMove534), (EN.Certificate.SharedKeys.v44788,
       maskMove1083)]⟩] (by checked_rfl)

end Representatives8160

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives8192


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part014

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0008

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 161), (blockIndex 336), mark161, mark336, template284, [
      (EN.Certificate.SharedKeys.v44730, maskMove534), (EN.Certificate.SharedKeys.v44785,
      maskMove1083)]⟩,
     ⟨(blockIndex 161), (blockIndex 338), mark161, mark338, template284, [
       (EN.Certificate.SharedKeys.v44731, maskMove534), (EN.Certificate.SharedKeys.v44786,
       maskMove1083)]⟩,
     ⟨(blockIndex 164), (blockIndex 164), mark164, mark164, template271, [
       (EN.Certificate.SharedKeys.v38120, maskMove282), (EN.Certificate.SharedKeys.v43725,
       maskMove807)]⟩,
     ⟨(blockIndex 164), (blockIndex 165), mark164, mark165, template271, [
       (EN.Certificate.SharedKeys.v38116, maskMove283), (EN.Certificate.SharedKeys.v43722,
       maskMove814)]⟩,
     ⟨(blockIndex 164), (blockIndex 166), mark164, mark166, template271, [
       (EN.Certificate.SharedKeys.v38121, maskMove282), (EN.Certificate.SharedKeys.v43726,
       maskMove807)]⟩,
     ⟨(blockIndex 164), (blockIndex 168), mark164, mark168, template271, [
       (EN.Certificate.SharedKeys.v38122, maskMove283), (EN.Certificate.SharedKeys.v43726,
       maskMove810)]⟩,
     ⟨(blockIndex 164), (blockIndex 172), mark164, mark172, template272, [
       (EN.Certificate.SharedKeys.v12246, maskMove58)]⟩,
     ⟨(blockIndex 164), (blockIndex 173), mark164, mark173, template273, [
       (EN.Certificate.SharedKeys.v43646, maskMove371), (EN.Certificate.SharedKeys.v44091,
       maskMove894)]⟩,
     ⟨(blockIndex 164), (blockIndex 178), mark164, mark178, template272, [
       (EN.Certificate.SharedKeys.v12263, maskMove58)]⟩,
     ⟨(blockIndex 164), (blockIndex 179), mark164, mark179, template273, [
       (EN.Certificate.SharedKeys.v43644, maskMove371), (EN.Certificate.SharedKeys.v44098,
       maskMove894)]⟩,
     ⟨(blockIndex 164), (blockIndex 180), mark164, mark180, template272, [
       (EN.Certificate.SharedKeys.v12267, maskMove58)]⟩,
     ⟨(blockIndex 164), (blockIndex 181), mark164, mark181, template273, [
       (EN.Certificate.SharedKeys.v43647, maskMove371), (EN.Certificate.SharedKeys.v44101,
       maskMove894)]⟩,
     ⟨(blockIndex 164), (blockIndex 186), mark164, mark186, template273, [
       (EN.Certificate.SharedKeys.v43645, maskMove371), (EN.Certificate.SharedKeys.v44100,
       maskMove894)]⟩,
     ⟨(blockIndex 164), (blockIndex 187), mark164, mark187, template274, [
       (EN.Certificate.SharedKeys.v43799, maskMove382), (EN.Certificate.SharedKeys.v44123,
       maskMove900)]⟩,
     ⟨(blockIndex 164), (blockIndex 190), mark164, mark190, template274, [
       (EN.Certificate.SharedKeys.v43798, maskMove382), (EN.Certificate.SharedKeys.v44130,
       maskMove900)]⟩,
     ⟨(blockIndex 164), (blockIndex 191), mark164, mark191, template274, [
       (EN.Certificate.SharedKeys.v43800, maskMove382), (EN.Certificate.SharedKeys.v44109,
       maskMove900)]⟩,
     ⟨(blockIndex 164), (blockIndex 192), mark164, mark192, template274, [
       (EN.Certificate.SharedKeys.v43802, maskMove382), (EN.Certificate.SharedKeys.v44134,
       maskMove900)]⟩,
     ⟨(blockIndex 164), (blockIndex 195), mark164, mark195, template274, [
       (EN.Certificate.SharedKeys.v43801, maskMove382), (EN.Certificate.SharedKeys.v44132,
       maskMove900)]⟩,
     ⟨(blockIndex 164), (blockIndex 196), mark164, mark196, template275, [
       (EN.Certificate.SharedKeys.v44086, maskMove392), (EN.Certificate.SharedKeys.v44475,
       maskMove905)]⟩,
     ⟨(blockIndex 164), (blockIndex 197), mark164, mark197, template275, [
       (EN.Certificate.SharedKeys.v44091, maskMove392), (EN.Certificate.SharedKeys.v44485,
       maskMove905)]⟩,
     ⟨(blockIndex 164), (blockIndex 199), mark164, mark199, template275, [
       (EN.Certificate.SharedKeys.v44098, maskMove392), (EN.Certificate.SharedKeys.v44492,
       maskMove905)]⟩,
     ⟨(blockIndex 164), (blockIndex 200), mark164, mark200, template275, [
       (EN.Certificate.SharedKeys.v44092, maskMove395), (EN.Certificate.SharedKeys.v44496,
       maskMove905)]⟩,
     ⟨(blockIndex 164), (blockIndex 202), mark164, mark202, template275, [
       (EN.Certificate.SharedKeys.v44099, maskMove395), (EN.Certificate.SharedKeys.v44493,
       maskMove905)]⟩,
     ⟨(blockIndex 164), (blockIndex 203), mark164, mark203, template275, [
       (EN.Certificate.SharedKeys.v44101, maskMove392), (EN.Certificate.SharedKeys.v44497,
       maskMove905)]⟩,
     ⟨(blockIndex 164), (blockIndex 204), mark164, mark204, template275, [
       (EN.Certificate.SharedKeys.v44100, maskMove392), (EN.Certificate.SharedKeys.v44494,
       maskMove905)]⟩,
     ⟨(blockIndex 164), (blockIndex 205), mark164, mark205, template276, [
       (EN.Certificate.SharedKeys.v44116, maskMove400), (EN.Certificate.SharedKeys.v44530,
       maskMove910)]⟩,
     ⟨(blockIndex 164), (blockIndex 206), mark164, mark206, template276, [
       (EN.Certificate.SharedKeys.v44123, maskMove400), (EN.Certificate.SharedKeys.v44540,
       maskMove910)]⟩,
     ⟨(blockIndex 164), (blockIndex 208), mark164, mark208, template276, [
       (EN.Certificate.SharedKeys.v44130, maskMove400), (EN.Certificate.SharedKeys.v44547,
       maskMove910)]⟩,
     ⟨(blockIndex 164), (blockIndex 209), mark164, mark209, template276, [
       (EN.Certificate.SharedKeys.v44109, maskMove400), (EN.Certificate.SharedKeys.v44521,
       maskMove910)]⟩,
     ⟨(blockIndex 164), (blockIndex 210), mark164, mark210, template276, [
       (EN.Certificate.SharedKeys.v44133, maskMove400), (EN.Certificate.SharedKeys.v44551,
       maskMove910)]⟩,
     ⟨(blockIndex 164), (blockIndex 212), mark164, mark212, template276, [
       (EN.Certificate.SharedKeys.v44131, maskMove400), (EN.Certificate.SharedKeys.v44548,
       maskMove910)]⟩,
     ⟨(blockIndex 164), (blockIndex 213), mark164, mark213, template276, [
       (EN.Certificate.SharedKeys.v44134, maskMove400), (EN.Certificate.SharedKeys.v44552,
       maskMove910)]⟩] (by checked_rfl)

end Representatives8192

namespace Representatives8224


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part014

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0008

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 164), (blockIndex 214), mark164, mark214, template276, [
      (EN.Certificate.SharedKeys.v44132, maskMove400), (EN.Certificate.SharedKeys.v44549,
      maskMove910)]⟩,
     ⟨(blockIndex 164), (blockIndex 234), mark164, mark234, template279, [
       (EN.Certificate.SharedKeys.v44475, maskMove419), (EN.Certificate.SharedKeys.v44682,
       maskMove929)]⟩,
     ⟨(blockIndex 164), (blockIndex 236), mark164, mark236, template279, [
       (EN.Certificate.SharedKeys.v44485, maskMove419), (EN.Certificate.SharedKeys.v44691,
       maskMove929)]⟩,
     ⟨(blockIndex 164), (blockIndex 237), mark164, mark237, template279, [
       (EN.Certificate.SharedKeys.v44492, maskMove419), (EN.Certificate.SharedKeys.v44696,
       maskMove929)]⟩,
     ⟨(blockIndex 164), (blockIndex 238), mark164, mark238, template279, [
       (EN.Certificate.SharedKeys.v44495, maskMove419), (EN.Certificate.SharedKeys.v44699,
       maskMove929)]⟩,
     ⟨(blockIndex 164), (blockIndex 239), mark164, mark239, template279, [
       (EN.Certificate.SharedKeys.v44496, maskMove419), (EN.Certificate.SharedKeys.v44700,
       maskMove929)]⟩,
     ⟨(blockIndex 164), (blockIndex 240), mark164, mark240, template279, [
       (EN.Certificate.SharedKeys.v44493, maskMove419), (EN.Certificate.SharedKeys.v44697,
       maskMove929)]⟩,
     ⟨(blockIndex 164), (blockIndex 243), mark164, mark243, template279, [
       (EN.Certificate.SharedKeys.v44494, maskMove419), (EN.Certificate.SharedKeys.v44698,
       maskMove929)]⟩,
     ⟨(blockIndex 164), (blockIndex 244), mark164, mark244, template280, [
       (EN.Certificate.SharedKeys.v44530, maskMove424), (EN.Certificate.SharedKeys.v44728,
       maskMove937)]⟩,
     ⟨(blockIndex 164), (blockIndex 246), mark164, mark246, template280, [
       (EN.Certificate.SharedKeys.v44540, maskMove424), (EN.Certificate.SharedKeys.v44737,
       maskMove937)]⟩,
     ⟨(blockIndex 164), (blockIndex 247), mark164, mark247, template280, [
       (EN.Certificate.SharedKeys.v44547, maskMove424), (EN.Certificate.SharedKeys.v44742,
       maskMove937)]⟩,
     ⟨(blockIndex 164), (blockIndex 248), mark164, mark248, template280, [
       (EN.Certificate.SharedKeys.v44521, maskMove424), (EN.Certificate.SharedKeys.v44720,
       maskMove937)]⟩,
     ⟨(blockIndex 164), (blockIndex 249), mark164, mark249, template280, [
       (EN.Certificate.SharedKeys.v44550, maskMove424), (EN.Certificate.SharedKeys.v44745,
       maskMove937)]⟩,
     ⟨(blockIndex 164), (blockIndex 250), mark164, mark250, template280, [
       (EN.Certificate.SharedKeys.v44551, maskMove424), (EN.Certificate.SharedKeys.v44746,
       maskMove937)]⟩,
     ⟨(blockIndex 164), (blockIndex 251), mark164, mark251, template280, [
       (EN.Certificate.SharedKeys.v44548, maskMove424), (EN.Certificate.SharedKeys.v44743,
       maskMove937)]⟩,
     ⟨(blockIndex 164), (blockIndex 254), mark164, mark254, template280, [
       (EN.Certificate.SharedKeys.v44549, maskMove424), (EN.Certificate.SharedKeys.v44744,
       maskMove937)]⟩,
     ⟨(blockIndex 164), (blockIndex 316), mark164, mark316, template283, [
       (EN.Certificate.SharedKeys.v44682, maskMove523), (EN.Certificate.SharedKeys.v44765,
       maskMove1069)]⟩,
     ⟨(blockIndex 164), (blockIndex 319), mark164, mark319, template283, [
       (EN.Certificate.SharedKeys.v44696, maskMove523), (EN.Certificate.SharedKeys.v44771,
       maskMove1069)]⟩,
     ⟨(blockIndex 164), (blockIndex 320), mark164, mark320, template283, [
       (EN.Certificate.SharedKeys.v44699, maskMove523), (EN.Certificate.SharedKeys.v44773,
       maskMove1069)]⟩,
     ⟨(blockIndex 164), (blockIndex 322), mark164, mark322, template283, [
       (EN.Certificate.SharedKeys.v44697, maskMove523), (EN.Certificate.SharedKeys.v44768,
       maskMove1075)]⟩,
     ⟨(blockIndex 164), (blockIndex 326), mark164, mark326, template283, [
       (EN.Certificate.SharedKeys.v44698, maskMove523), (EN.Certificate.SharedKeys.v44772,
       maskMove1069)]⟩,
     ⟨(blockIndex 164), (blockIndex 327), mark164, mark327, template284, [
       (EN.Certificate.SharedKeys.v44728, maskMove534), (EN.Certificate.SharedKeys.v44783,
       maskMove1083)]⟩,
     ⟨(blockIndex 164), (blockIndex 330), mark164, mark330, template284, [
       (EN.Certificate.SharedKeys.v44742, maskMove534), (EN.Certificate.SharedKeys.v44789,
       maskMove1083)]⟩,
     ⟨(blockIndex 164), (blockIndex 331), mark164, mark331, template284, [
       (EN.Certificate.SharedKeys.v44720, maskMove534), (EN.Certificate.SharedKeys.v44779,
       maskMove1083)]⟩,
     ⟨(blockIndex 164), (blockIndex 332), mark164, mark332, template284, [
       (EN.Certificate.SharedKeys.v44745, maskMove534), (EN.Certificate.SharedKeys.v44791,
       maskMove1083)]⟩,
     ⟨(blockIndex 164), (blockIndex 334), mark164, mark334, template284, [
       (EN.Certificate.SharedKeys.v44743, maskMove534), (EN.Certificate.SharedKeys.v44786,
       maskMove1089)]⟩,
     ⟨(blockIndex 164), (blockIndex 338), mark164, mark338, template284, [
       (EN.Certificate.SharedKeys.v44744, maskMove534), (EN.Certificate.SharedKeys.v44790,
       maskMove1083)]⟩,
     ⟨(blockIndex 165), (blockIndex 165), mark165, mark165, template271, [
       (EN.Certificate.SharedKeys.v38115, maskMove282), (EN.Certificate.SharedKeys.v43721,
       maskMove816)]⟩,
     ⟨(blockIndex 165), (blockIndex 166), mark165, mark166, template271, [
       (EN.Certificate.SharedKeys.v38117, maskMove282), (EN.Certificate.SharedKeys.v43724,
       maskMove813)]⟩,
     ⟨(blockIndex 165), (blockIndex 168), mark165, mark168, template271, [
       (EN.Certificate.SharedKeys.v38119, maskMove282), (EN.Certificate.SharedKeys.v43724,
       maskMove815)]⟩,
     ⟨(blockIndex 165), (blockIndex 172), mark165, mark172, template272, [
       (EN.Certificate.SharedKeys.v12241, maskMove60)]⟩,
     ⟨(blockIndex 165), (blockIndex 173), mark165, mark173, template273, [
       (EN.Certificate.SharedKeys.v43652, maskMove373), (EN.Certificate.SharedKeys.v44085,
       maskMove894)]⟩] (by checked_rfl)

end Representatives8224

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives8256


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0008

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 165), (blockIndex 178), mark165, mark178, template272, [
      (EN.Certificate.SharedKeys.v12246, maskMove64)]⟩,
     ⟨(blockIndex 165), (blockIndex 179), mark165, mark179, template273, [
       (EN.Certificate.SharedKeys.v43646, maskMove376), (EN.Certificate.SharedKeys.v44086,
       maskMove894)]⟩,
     ⟨(blockIndex 165), (blockIndex 180), mark165, mark180, template272, [
       (EN.Certificate.SharedKeys.v12257, maskMove64)]⟩,
     ⟨(blockIndex 165), (blockIndex 181), mark165, mark181, template273, [
       (EN.Certificate.SharedKeys.v43654, maskMove376), (EN.Certificate.SharedKeys.v44088,
       maskMove896)]⟩,
     ⟨(blockIndex 165), (blockIndex 186), mark165, mark186, template273, [
       (EN.Certificate.SharedKeys.v43649, maskMove376), (EN.Certificate.SharedKeys.v44087,
       maskMove896)]⟩,
     ⟨(blockIndex 165), (blockIndex 187), mark165, mark187, template274, [
       (EN.Certificate.SharedKeys.v43804, maskMove385), (EN.Certificate.SharedKeys.v44115,
       maskMove900)]⟩,
     ⟨(blockIndex 165), (blockIndex 190), mark165, mark190, template274, [
       (EN.Certificate.SharedKeys.v43799, maskMove389), (EN.Certificate.SharedKeys.v44116,
       maskMove900)]⟩,
     ⟨(blockIndex 165), (blockIndex 191), mark165, mark191, template274, [
       (EN.Certificate.SharedKeys.v43799, maskMove390), (EN.Certificate.SharedKeys.v44107,
       maskMove900)]⟩,
     ⟨(blockIndex 165), (blockIndex 192), mark165, mark192, template274, [
       (EN.Certificate.SharedKeys.v43807, maskMove389), (EN.Certificate.SharedKeys.v44120,
       maskMove900)]⟩,
     ⟨(blockIndex 165), (blockIndex 195), mark165, mark195, template274, [
       (EN.Certificate.SharedKeys.v43805, maskMove389), (EN.Certificate.SharedKeys.v44118,
       maskMove900)]⟩,
     ⟨(blockIndex 165), (blockIndex 196), mark165, mark196, template275, [
       (EN.Certificate.SharedKeys.v44085, maskMove394), (EN.Certificate.SharedKeys.v44473,
       maskMove905)]⟩,
     ⟨(blockIndex 165), (blockIndex 197), mark165, mark197, template275, [
       (EN.Certificate.SharedKeys.v44090, maskMove393), (EN.Certificate.SharedKeys.v44474,
       maskMove907)]⟩,
     ⟨(blockIndex 165), (blockIndex 199), mark165, mark199, template275, [
       (EN.Certificate.SharedKeys.v44091, maskMove394), (EN.Certificate.SharedKeys.v44475,
       maskMove907)]⟩,
     ⟨(blockIndex 165), (blockIndex 200), mark165, mark200, template275, [
       (EN.Certificate.SharedKeys.v44095, maskMove396), (EN.Certificate.SharedKeys.v44481,
       maskMove907)]⟩,
     ⟨(blockIndex 165), (blockIndex 202), mark165, mark202, template275, [
       (EN.Certificate.SharedKeys.v44092, maskMove394), (EN.Certificate.SharedKeys.v44477,
       maskMove907)]⟩,
     ⟨(blockIndex 165), (blockIndex 203), mark165, mark203, template275, [
       (EN.Certificate.SharedKeys.v44097, maskMove394), (EN.Certificate.SharedKeys.v44482,
       maskMove907)]⟩,
     ⟨(blockIndex 165), (blockIndex 204), mark165, mark204, template275, [
       (EN.Certificate.SharedKeys.v44093, maskMove394), (EN.Certificate.SharedKeys.v44478,
       maskMove907)]⟩,
     ⟨(blockIndex 165), (blockIndex 205), mark165, mark205, template276, [
       (EN.Certificate.SharedKeys.v44115, maskMove403), (EN.Certificate.SharedKeys.v44528,
       maskMove910)]⟩,
     ⟨(blockIndex 165), (blockIndex 206), mark165, mark206, template276, [
       (EN.Certificate.SharedKeys.v44122, maskMove401), (EN.Certificate.SharedKeys.v44529,
       maskMove912)]⟩,
     ⟨(blockIndex 165), (blockIndex 208), mark165, mark208, template276, [
       (EN.Certificate.SharedKeys.v44123, maskMove403), (EN.Certificate.SharedKeys.v44530,
       maskMove912)]⟩,
     ⟨(blockIndex 165), (blockIndex 209), mark165, mark209, template276, [
       (EN.Certificate.SharedKeys.v44108, maskMove403), (EN.Certificate.SharedKeys.v44519,
       maskMove912)]⟩,
     ⟨(blockIndex 165), (blockIndex 210), mark165, mark210, template276, [
       (EN.Certificate.SharedKeys.v44127, maskMove403), (EN.Certificate.SharedKeys.v44536,
       maskMove912)]⟩,
     ⟨(blockIndex 165), (blockIndex 212), mark165, mark212, template276, [
       (EN.Certificate.SharedKeys.v44124, maskMove403), (EN.Certificate.SharedKeys.v44532,
       maskMove912)]⟩,
     ⟨(blockIndex 165), (blockIndex 213), mark165, mark213, template276, [
       (EN.Certificate.SharedKeys.v44129, maskMove403), (EN.Certificate.SharedKeys.v44537,
       maskMove912)]⟩,
     ⟨(blockIndex 165), (blockIndex 214), mark165, mark214, template276, [
       (EN.Certificate.SharedKeys.v44125, maskMove403), (EN.Certificate.SharedKeys.v44533,
       maskMove912)]⟩,
     ⟨(blockIndex 165), (blockIndex 234), mark165, mark234, template279, [
       (EN.Certificate.SharedKeys.v44474, maskMove420), (EN.Certificate.SharedKeys.v44680,
       maskMove930)]⟩,
     ⟨(blockIndex 165), (blockIndex 236), mark165, mark236, template279, [
       (EN.Certificate.SharedKeys.v44484, maskMove419), (EN.Certificate.SharedKeys.v44681,
       maskMove932)]⟩,
     ⟨(blockIndex 165), (blockIndex 237), mark165, mark237, template279, [
       (EN.Certificate.SharedKeys.v44485, maskMove420), (EN.Certificate.SharedKeys.v44682,
       maskMove932)]⟩,
     ⟨(blockIndex 165), (blockIndex 238), mark165, mark238, template279, [
       (EN.Certificate.SharedKeys.v44488, maskMove420), (EN.Certificate.SharedKeys.v44688,
       maskMove932)]⟩,
     ⟨(blockIndex 165), (blockIndex 239), mark165, mark239, template279, [
       (EN.Certificate.SharedKeys.v44490, maskMove420), (EN.Certificate.SharedKeys.v44689,
       maskMove932)]⟩,
     ⟨(blockIndex 165), (blockIndex 240), mark165, mark240, template279, [
       (EN.Certificate.SharedKeys.v44486, maskMove420), (EN.Certificate.SharedKeys.v44684,
       maskMove932)]⟩,
     ⟨(blockIndex 165), (blockIndex 243), mark165, mark243, template279, [
       (EN.Certificate.SharedKeys.v44487, maskMove420), (EN.Certificate.SharedKeys.v44685,
       maskMove932)]⟩] (by checked_rfl)

end Representatives8256

namespace Representatives8288


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part014

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0008

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 165), (blockIndex 244), mark165, mark244, template280, [
      (EN.Certificate.SharedKeys.v44529, maskMove425), (EN.Certificate.SharedKeys.v44726,
      maskMove938)]⟩,
     ⟨(blockIndex 165), (blockIndex 246), mark165, mark246, template280, [
       (EN.Certificate.SharedKeys.v44539, maskMove424), (EN.Certificate.SharedKeys.v44727,
       maskMove940)]⟩,
     ⟨(blockIndex 165), (blockIndex 247), mark165, mark247, template280, [
       (EN.Certificate.SharedKeys.v44540, maskMove425), (EN.Certificate.SharedKeys.v44728,
       maskMove940)]⟩,
     ⟨(blockIndex 165), (blockIndex 248), mark165, mark248, template280, [
       (EN.Certificate.SharedKeys.v44520, maskMove425), (EN.Certificate.SharedKeys.v44718,
       maskMove940)]⟩,
     ⟨(blockIndex 165), (blockIndex 249), mark165, mark249, template280, [
       (EN.Certificate.SharedKeys.v44543, maskMove425), (EN.Certificate.SharedKeys.v44734,
       maskMove940)]⟩,
     ⟨(blockIndex 165), (blockIndex 250), mark165, mark250, template280, [
       (EN.Certificate.SharedKeys.v44545, maskMove425), (EN.Certificate.SharedKeys.v44735,
       maskMove940)]⟩,
     ⟨(blockIndex 165), (blockIndex 251), mark165, mark251, template280, [
       (EN.Certificate.SharedKeys.v44541, maskMove425), (EN.Certificate.SharedKeys.v44730,
       maskMove940)]⟩,
     ⟨(blockIndex 165), (blockIndex 254), mark165, mark254, template280, [
       (EN.Certificate.SharedKeys.v44542, maskMove425), (EN.Certificate.SharedKeys.v44731,
       maskMove940)]⟩,
     ⟨(blockIndex 165), (blockIndex 316), mark165, mark316, template283, [
       (EN.Certificate.SharedKeys.v44681, maskMove523), (EN.Certificate.SharedKeys.v44764,
       maskMove1071)]⟩,
     ⟨(blockIndex 165), (blockIndex 319), mark165, mark319, template283, [
       (EN.Certificate.SharedKeys.v44691, maskMove523), (EN.Certificate.SharedKeys.v44765,
       maskMove1074)]⟩,
     ⟨(blockIndex 165), (blockIndex 320), mark165, mark320, template283, [
       (EN.Certificate.SharedKeys.v44694, maskMove523), (EN.Certificate.SharedKeys.v44770,
       maskMove1074)]⟩,
     ⟨(blockIndex 165), (blockIndex 322), mark165, mark322, template283, [
       (EN.Certificate.SharedKeys.v44692, maskMove523), (EN.Certificate.SharedKeys.v44767,
       maskMove1074)]⟩,
     ⟨(blockIndex 165), (blockIndex 326), mark165, mark326, template283, [
       (EN.Certificate.SharedKeys.v44693, maskMove523), (EN.Certificate.SharedKeys.v44768,
       maskMove1074)]⟩,
     ⟨(blockIndex 165), (blockIndex 327), mark165, mark327, template284, [
       (EN.Certificate.SharedKeys.v44727, maskMove534), (EN.Certificate.SharedKeys.v44782,
       maskMove1085)]⟩,
     ⟨(blockIndex 165), (blockIndex 330), mark165, mark330, template284, [
       (EN.Certificate.SharedKeys.v44737, maskMove534), (EN.Certificate.SharedKeys.v44783,
       maskMove1088)]⟩,
     ⟨(blockIndex 165), (blockIndex 331), mark165, mark331, template284, [
       (EN.Certificate.SharedKeys.v44719, maskMove534), (EN.Certificate.SharedKeys.v44778,
       maskMove1088)]⟩,
     ⟨(blockIndex 165), (blockIndex 332), mark165, mark332, template284, [
       (EN.Certificate.SharedKeys.v44740, maskMove534), (EN.Certificate.SharedKeys.v44788,
       maskMove1088)]⟩,
     ⟨(blockIndex 165), (blockIndex 334), mark165, mark334, template284, [
       (EN.Certificate.SharedKeys.v44738, maskMove534), (EN.Certificate.SharedKeys.v44785,
       maskMove1088)]⟩,
     ⟨(blockIndex 165), (blockIndex 338), mark165, mark338, template284, [
       (EN.Certificate.SharedKeys.v44739, maskMove534), (EN.Certificate.SharedKeys.v44786,
       maskMove1088)]⟩,
     ⟨(blockIndex 166), (blockIndex 166), mark166, mark166, template271, [
       (EN.Certificate.SharedKeys.v38123, maskMove282), (EN.Certificate.SharedKeys.v43727,
       maskMove807)]⟩,
     ⟨(blockIndex 166), (blockIndex 167), mark166, mark167, template271, [
       (EN.Certificate.SharedKeys.v38124, maskMove282), (EN.Certificate.SharedKeys.v43728,
       maskMove807)]⟩,
     ⟨(blockIndex 166), (blockIndex 168), mark166, mark168, template271, [
       (EN.Certificate.SharedKeys.v38125, maskMove283), (EN.Certificate.SharedKeys.v43728,
       maskMove809)]⟩,
     ⟨(blockIndex 166), (blockIndex 171), mark166, mark171, template271, [
       (EN.Certificate.SharedKeys.v38126, maskMove283), (EN.Certificate.SharedKeys.v43729,
       maskMove808)]⟩,
     ⟨(blockIndex 166), (blockIndex 172), mark166, mark172, template272, [
       (EN.Certificate.SharedKeys.v12251, maskMove58)]⟩,
     ⟨(blockIndex 166), (blockIndex 173), mark166, mark173, template273, [
       (EN.Certificate.SharedKeys.v43653, maskMove371), (EN.Certificate.SharedKeys.v44096,
       maskMove894)]⟩,
     ⟨(blockIndex 166), (blockIndex 176), mark166, mark176, template272, [
       (EN.Certificate.SharedKeys.v12257, maskMove63)]⟩,
     ⟨(blockIndex 166), (blockIndex 177), mark166, mark177, template273, [
       (EN.Certificate.SharedKeys.v43654, maskMove375), (EN.Certificate.SharedKeys.v44097,
       maskMove895)]⟩,
     ⟨(blockIndex 166), (blockIndex 178), mark166, mark178, template272, [
       (EN.Certificate.SharedKeys.v12267, maskMove58)]⟩,
     ⟨(blockIndex 166), (blockIndex 179), mark166, mark179, template273, [
       (EN.Certificate.SharedKeys.v43647, maskMove371), (EN.Certificate.SharedKeys.v44101,
       maskMove894)]⟩,
     ⟨(blockIndex 166), (blockIndex 180), mark166, mark180, template272, [
       (EN.Certificate.SharedKeys.v12272, maskMove58)]⟩,
     ⟨(blockIndex 166), (blockIndex 181), mark166, mark181, template273, [
       (EN.Certificate.SharedKeys.v43655, maskMove371), (EN.Certificate.SharedKeys.v44104,
       maskMove896)]⟩,
     ⟨(blockIndex 166), (blockIndex 182), mark166, mark182, template272, [
       (EN.Certificate.SharedKeys.v12277, maskMove58)]⟩] (by checked_rfl)

end Representatives8288

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives8320


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0008

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 166), (blockIndex 183), mark166, mark183, template273, [
      (EN.Certificate.SharedKeys.v43656, maskMove371), (EN.Certificate.SharedKeys.v44105,
      maskMove896)]⟩,
     ⟨(blockIndex 166), (blockIndex 186), mark166, mark186, template273, [
       (EN.Certificate.SharedKeys.v43650, maskMove371), (EN.Certificate.SharedKeys.v44103,
       maskMove896)]⟩,
     ⟨(blockIndex 166), (blockIndex 187), mark166, mark187, template274, [
       (EN.Certificate.SharedKeys.v43806, maskMove382), (EN.Certificate.SharedKeys.v44128,
       maskMove900)]⟩,
     ⟨(blockIndex 166), (blockIndex 189), mark166, mark189, template274, [
       (EN.Certificate.SharedKeys.v43807, maskMove388), (EN.Certificate.SharedKeys.v44129,
       maskMove902)]⟩,
     ⟨(blockIndex 166), (blockIndex 190), mark166, mark190, template274, [
       (EN.Certificate.SharedKeys.v43802, maskMove382), (EN.Certificate.SharedKeys.v44134,
       maskMove900)]⟩,
     ⟨(blockIndex 166), (blockIndex 191), mark166, mark191, template274, [
       (EN.Certificate.SharedKeys.v43802, maskMove383), (EN.Certificate.SharedKeys.v44113,
       maskMove900)]⟩,
     ⟨(blockIndex 166), (blockIndex 192), mark166, mark192, template274, [
       (EN.Certificate.SharedKeys.v43810, maskMove382), (EN.Certificate.SharedKeys.v44146,
       maskMove900)]⟩,
     ⟨(blockIndex 166), (blockIndex 193), mark166, mark193, template274, [
       (EN.Certificate.SharedKeys.v43811, maskMove382), (EN.Certificate.SharedKeys.v44147,
       maskMove900)]⟩,
     ⟨(blockIndex 166), (blockIndex 195), mark166, mark195, template274, [
       (EN.Certificate.SharedKeys.v43809, maskMove382), (EN.Certificate.SharedKeys.v44141,
       maskMove900)]⟩,
     ⟨(blockIndex 166), (blockIndex 196), mark166, mark196, template275, [
       (EN.Certificate.SharedKeys.v44085, maskMove395), (EN.Certificate.SharedKeys.v44480,
       maskMove905)]⟩,
     ⟨(blockIndex 166), (blockIndex 197), mark166, mark197, template275, [
       (EN.Certificate.SharedKeys.v44094, maskMove395), (EN.Certificate.SharedKeys.v44489,
       maskMove905)]⟩,
     ⟨(blockIndex 166), (blockIndex 198), mark166, mark198, template275, [
       (EN.Certificate.SharedKeys.v44095, maskMove395), (EN.Certificate.SharedKeys.v44490,
       maskMove906)]⟩,
     ⟨(blockIndex 166), (blockIndex 199), mark166, mark199, template275, [
       (EN.Certificate.SharedKeys.v44092, maskMove395), (EN.Certificate.SharedKeys.v44496,
       maskMove905)]⟩,
     ⟨(blockIndex 166), (blockIndex 200), mark166, mark200, template275, [
       (EN.Certificate.SharedKeys.v44089, maskMove395), (EN.Certificate.SharedKeys.v44512,
       maskMove905)]⟩,
     ⟨(blockIndex 166), (blockIndex 201), mark166, mark201, template275, [
       (EN.Certificate.SharedKeys.v44090, maskMove395), (EN.Certificate.SharedKeys.v44513,
       maskMove905)]⟩,
     ⟨(blockIndex 166), (blockIndex 202), mark166, mark202, template275, [
       (EN.Certificate.SharedKeys.v44091, maskMove395), (EN.Certificate.SharedKeys.v44502,
       maskMove905)]⟩,
     ⟨(blockIndex 166), (blockIndex 203), mark166, mark203, template275, [
       (EN.Certificate.SharedKeys.v44096, maskMove395), (EN.Certificate.SharedKeys.v44516,
       maskMove905)]⟩,
     ⟨(blockIndex 166), (blockIndex 204), mark166, mark204, template275, [
       (EN.Certificate.SharedKeys.v44093, maskMove395), (EN.Certificate.SharedKeys.v44507,
       maskMove905)]⟩,
     ⟨(blockIndex 166), (blockIndex 205), mark166, mark205, template276, [
       (EN.Certificate.SharedKeys.v44119, maskMove400), (EN.Certificate.SharedKeys.v44535,
       maskMove910)]⟩,
     ⟨(blockIndex 166), (blockIndex 206), mark166, mark206, template276, [
       (EN.Certificate.SharedKeys.v44126, maskMove400), (EN.Certificate.SharedKeys.v44544,
       maskMove910)]⟩,
     ⟨(blockIndex 166), (blockIndex 207), mark166, mark207, template276, [
       (EN.Certificate.SharedKeys.v44127, maskMove402), (EN.Certificate.SharedKeys.v44545,
       maskMove911)]⟩,
     ⟨(blockIndex 166), (blockIndex 208), mark166, mark208, template276, [
       (EN.Certificate.SharedKeys.v44133, maskMove400), (EN.Certificate.SharedKeys.v44551,
       maskMove910)]⟩,
     ⟨(blockIndex 166), (blockIndex 209), mark166, mark209, template276, [
       (EN.Certificate.SharedKeys.v44112, maskMove400), (EN.Certificate.SharedKeys.v44525,
       maskMove910)]⟩,
     ⟨(blockIndex 166), (blockIndex 210), mark166, mark210, template276, [
       (EN.Certificate.SharedKeys.v44142, maskMove400), (EN.Certificate.SharedKeys.v44567,
       maskMove910)]⟩,
     ⟨(blockIndex 166), (blockIndex 211), mark166, mark211, template276, [
       (EN.Certificate.SharedKeys.v44143, maskMove400), (EN.Certificate.SharedKeys.v44568,
       maskMove910)]⟩,
     ⟨(blockIndex 166), (blockIndex 212), mark166, mark212, template276, [
       (EN.Certificate.SharedKeys.v44137, maskMove400), (EN.Certificate.SharedKeys.v44557,
       maskMove910)]⟩,
     ⟨(blockIndex 166), (blockIndex 213), mark166, mark213, template276, [
       (EN.Certificate.SharedKeys.v44144, maskMove400), (EN.Certificate.SharedKeys.v44571,
       maskMove910)]⟩,
     ⟨(blockIndex 166), (blockIndex 214), mark166, mark214, template276, [
       (EN.Certificate.SharedKeys.v44140, maskMove400), (EN.Certificate.SharedKeys.v44562,
       maskMove910)]⟩,
     ⟨(blockIndex 166), (blockIndex 234), mark166, mark234, template279, [
       (EN.Certificate.SharedKeys.v44479, maskMove419), (EN.Certificate.SharedKeys.v44686,
       maskMove929)]⟩,
     ⟨(blockIndex 166), (blockIndex 236), mark166, mark236, template279, [
       (EN.Certificate.SharedKeys.v44488, maskMove419), (EN.Certificate.SharedKeys.v44694,
       maskMove929)]⟩,
     ⟨(blockIndex 166), (blockIndex 237), mark166, mark237, template279, [
       (EN.Certificate.SharedKeys.v44495, maskMove419), (EN.Certificate.SharedKeys.v44699,
       maskMove929)]⟩,
     ⟨(blockIndex 166), (blockIndex 238), mark166, mark238, template279, [
       (EN.Certificate.SharedKeys.v44509, maskMove419), (EN.Certificate.SharedKeys.v44711,
       maskMove929)]⟩] (by checked_rfl)

end Representatives8320

namespace Representatives8352


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0008

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 166), (blockIndex 239), mark166, mark239, template279, [
      (EN.Certificate.SharedKeys.v44510, maskMove419), (EN.Certificate.SharedKeys.v44713,
      maskMove929)]⟩,
     ⟨(blockIndex 166), (blockIndex 240), mark166, mark240, template279, [
       (EN.Certificate.SharedKeys.v44501, maskMove419), (EN.Certificate.SharedKeys.v44704,
       maskMove929)]⟩,
     ⟨(blockIndex 166), (blockIndex 243), mark166, mark243, template279, [
       (EN.Certificate.SharedKeys.v44506, maskMove419), (EN.Certificate.SharedKeys.v44709,
       maskMove929)]⟩,
     ⟨(blockIndex 166), (blockIndex 244), mark166, mark244, template280, [
       (EN.Certificate.SharedKeys.v44534, maskMove424), (EN.Certificate.SharedKeys.v44732,
       maskMove937)]⟩,
     ⟨(blockIndex 166), (blockIndex 246), mark166, mark246, template280, [
       (EN.Certificate.SharedKeys.v44543, maskMove424), (EN.Certificate.SharedKeys.v44740,
       maskMove937)]⟩,
     ⟨(blockIndex 166), (blockIndex 247), mark166, mark247, template280, [
       (EN.Certificate.SharedKeys.v44550, maskMove424), (EN.Certificate.SharedKeys.v44745,
       maskMove937)]⟩,
     ⟨(blockIndex 166), (blockIndex 248), mark166, mark248, template280, [
       (EN.Certificate.SharedKeys.v44524, maskMove424), (EN.Certificate.SharedKeys.v44723,
       maskMove937)]⟩,
     ⟨(blockIndex 166), (blockIndex 249), mark166, mark249, template280, [
       (EN.Certificate.SharedKeys.v44564, maskMove424), (EN.Certificate.SharedKeys.v44757,
       maskMove937)]⟩,
     ⟨(blockIndex 166), (blockIndex 250), mark166, mark250, template280, [
       (EN.Certificate.SharedKeys.v44565, maskMove424), (EN.Certificate.SharedKeys.v44759,
       maskMove937)]⟩,
     ⟨(blockIndex 166), (blockIndex 251), mark166, mark251, template280, [
       (EN.Certificate.SharedKeys.v44556, maskMove424), (EN.Certificate.SharedKeys.v44750,
       maskMove937)]⟩,
     ⟨(blockIndex 166), (blockIndex 254), mark166, mark254, template280, [
       (EN.Certificate.SharedKeys.v44561, maskMove424), (EN.Certificate.SharedKeys.v44755,
       maskMove937)]⟩,
     ⟨(blockIndex 166), (blockIndex 255), mark166, mark255, template285, [
       (EN.Certificate.SharedKeys.v44096, maskMove503), (EN.Certificate.SharedKeys.v44491,
       maskMove1040)]⟩,
     ⟨(blockIndex 166), (blockIndex 257), mark166, mark257, template285, [
       (EN.Certificate.SharedKeys.v44088, maskMove504), (EN.Certificate.SharedKeys.v44482,
       maskMove1040)]⟩,
     ⟨(blockIndex 166), (blockIndex 258), mark166, mark258, template285, [
       (EN.Certificate.SharedKeys.v44101, maskMove503), (EN.Certificate.SharedKeys.v44497,
       maskMove1040)]⟩,
     ⟨(blockIndex 166), (blockIndex 259), mark166, mark259, template285, [
       (EN.Certificate.SharedKeys.v44104, maskMove504), (EN.Certificate.SharedKeys.v44517,
       maskMove1040)]⟩,
     ⟨(blockIndex 166), (blockIndex 260), mark166, mark260, template285, [
       (EN.Certificate.SharedKeys.v44096, maskMove504), (EN.Certificate.SharedKeys.v44516,
       maskMove1040)]⟩,
     ⟨(blockIndex 166), (blockIndex 262), mark166, mark262, template285, [
       (EN.Certificate.SharedKeys.v44101, maskMove504), (EN.Certificate.SharedKeys.v44504,
       maskMove1040)]⟩,
     ⟨(blockIndex 166), (blockIndex 263), mark166, mark263, template285, [
       (EN.Certificate.SharedKeys.v44103, maskMove504), (EN.Certificate.SharedKeys.v44508,
       maskMove1040)]⟩,
     ⟨(blockIndex 166), (blockIndex 264), mark166, mark264, template286, [
       (EN.Certificate.SharedKeys.v44128, maskMove506), (EN.Certificate.SharedKeys.v44546,
       maskMove1042)]⟩,
     ⟨(blockIndex 166), (blockIndex 266), mark166, mark266, template286, [
       (EN.Certificate.SharedKeys.v44120, maskMove506), (EN.Certificate.SharedKeys.v44537,
       maskMove1042)]⟩,
     ⟨(blockIndex 166), (blockIndex 267), mark166, mark267, template286, [
       (EN.Certificate.SharedKeys.v44134, maskMove506), (EN.Certificate.SharedKeys.v44552,
       maskMove1042)]⟩,
     ⟨(blockIndex 166), (blockIndex 268), mark166, mark268, template286, [
       (EN.Certificate.SharedKeys.v44113, maskMove506), (EN.Certificate.SharedKeys.v44526,
       maskMove1042)]⟩,
     ⟨(blockIndex 166), (blockIndex 269), mark166, mark269, template286, [
       (EN.Certificate.SharedKeys.v44146, maskMove506), (EN.Certificate.SharedKeys.v44572,
       maskMove1042)]⟩,
     ⟨(blockIndex 166), (blockIndex 270), mark166, mark270, template286, [
       (EN.Certificate.SharedKeys.v44144, maskMove506), (EN.Certificate.SharedKeys.v44571,
       maskMove1042)]⟩,
     ⟨(blockIndex 166), (blockIndex 272), mark166, mark272, template286, [
       (EN.Certificate.SharedKeys.v44138, maskMove506), (EN.Certificate.SharedKeys.v44559,
       maskMove1042)]⟩,
     ⟨(blockIndex 166), (blockIndex 273), mark166, mark273, template286, [
       (EN.Certificate.SharedKeys.v44141, maskMove506), (EN.Certificate.SharedKeys.v44563,
       maskMove1042)]⟩,
     ⟨(blockIndex 166), (blockIndex 274), mark166, mark274, template287, [
       (EN.Certificate.SharedKeys.v44480, maskMove508), (EN.Certificate.SharedKeys.v44687,
       maskMove1047)]⟩,
     ⟨(blockIndex 166), (blockIndex 275), mark166, mark275, template287, [
       (EN.Certificate.SharedKeys.v44489, maskMove508), (EN.Certificate.SharedKeys.v44695,
       maskMove1047)]⟩,
     ⟨(blockIndex 166), (blockIndex 276), mark166, mark276, template287, [
       (EN.Certificate.SharedKeys.v44481, maskMove509), (EN.Certificate.SharedKeys.v44689,
       maskMove1048)]⟩,
     ⟨(blockIndex 166), (blockIndex 277), mark166, mark277, template287, [
       (EN.Certificate.SharedKeys.v44496, maskMove508), (EN.Certificate.SharedKeys.v44700,
       maskMove1047)]⟩,
     ⟨(blockIndex 166), (blockIndex 278), mark166, mark278, template287, [
       (EN.Certificate.SharedKeys.v44512, maskMove508), (EN.Certificate.SharedKeys.v44715,
       maskMove1047)]⟩,
     ⟨(blockIndex 166), (blockIndex 279), mark166, mark279, template287, [
       (EN.Certificate.SharedKeys.v44510, maskMove508), (EN.Certificate.SharedKeys.v44713,
       maskMove1047)]⟩] (by checked_rfl)

end Representatives8352

end EN.Certificate.ReplayFlagActions.Block341
end
end
end
end

/- ENReplay.Batches.GroupedProofsBlock341.B0019 -/
section
section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives8384


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part014

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0008

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0009

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 166), (blockIndex 280), mark166, mark280, template287, [
      (EN.Certificate.SharedKeys.v44502, maskMove508), (EN.Certificate.SharedKeys.v44705,
      maskMove1047)]⟩,
     ⟨(blockIndex 166), (blockIndex 281), mark166, mark281, template287, [
       (EN.Certificate.SharedKeys.v44514, maskMove508), (EN.Certificate.SharedKeys.v44716,
       maskMove1047)]⟩,
     ⟨(blockIndex 166), (blockIndex 282), mark166, mark282, template287, [
       (EN.Certificate.SharedKeys.v44503, maskMove509), (EN.Certificate.SharedKeys.v44707,
       maskMove1048)]⟩,
     ⟨(blockIndex 166), (blockIndex 283), mark166, mark283, template287, [
       (EN.Certificate.SharedKeys.v44507, maskMove508), (EN.Certificate.SharedKeys.v44710,
       maskMove1047)]⟩,
     ⟨(blockIndex 166), (blockIndex 284), mark166, mark284, template288, [
       (EN.Certificate.SharedKeys.v44535, maskMove512), (EN.Certificate.SharedKeys.v44733,
       maskMove1053)]⟩,
     ⟨(blockIndex 166), (blockIndex 285), mark166, mark285, template288, [
       (EN.Certificate.SharedKeys.v44544, maskMove512), (EN.Certificate.SharedKeys.v44741,
       maskMove1053)]⟩,
     ⟨(blockIndex 166), (blockIndex 286), mark166, mark286, template288, [
       (EN.Certificate.SharedKeys.v44536, maskMove513), (EN.Certificate.SharedKeys.v44735,
       maskMove1054)]⟩,
     ⟨(blockIndex 166), (blockIndex 287), mark166, mark287, template288, [
       (EN.Certificate.SharedKeys.v44551, maskMove512), (EN.Certificate.SharedKeys.v44746,
       maskMove1053)]⟩,
     ⟨(blockIndex 166), (blockIndex 288), mark166, mark288, template288, [
       (EN.Certificate.SharedKeys.v44525, maskMove512), (EN.Certificate.SharedKeys.v44724,
       maskMove1053)]⟩,
     ⟨(blockIndex 166), (blockIndex 289), mark166, mark289, template288, [
       (EN.Certificate.SharedKeys.v44567, maskMove512), (EN.Certificate.SharedKeys.v44761,
       maskMove1053)]⟩,
     ⟨(blockIndex 166), (blockIndex 290), mark166, mark290, template288, [
       (EN.Certificate.SharedKeys.v44565, maskMove512), (EN.Certificate.SharedKeys.v44759,
       maskMove1053)]⟩,
     ⟨(blockIndex 166), (blockIndex 291), mark166, mark291, template288, [
       (EN.Certificate.SharedKeys.v44557, maskMove512), (EN.Certificate.SharedKeys.v44751,
       maskMove1053)]⟩,
     ⟨(blockIndex 166), (blockIndex 292), mark166, mark292, template288, [
       (EN.Certificate.SharedKeys.v44569, maskMove512), (EN.Certificate.SharedKeys.v44762,
       maskMove1053)]⟩,
     ⟨(blockIndex 166), (blockIndex 293), mark166, mark293, template288, [
       (EN.Certificate.SharedKeys.v44558, maskMove513), (EN.Certificate.SharedKeys.v44753,
       maskMove1054)]⟩,
     ⟨(blockIndex 166), (blockIndex 294), mark166, mark294, template288, [
       (EN.Certificate.SharedKeys.v44562, maskMove512), (EN.Certificate.SharedKeys.v44756,
       maskMove1053)]⟩,
     ⟨(blockIndex 166), (blockIndex 316), mark166, mark316, template283, [
       (EN.Certificate.SharedKeys.v44686, maskMove523), (EN.Certificate.SharedKeys.v44769,
       maskMove1069)]⟩,
     ⟨(blockIndex 166), (blockIndex 318), mark166, mark318, template283, [
       (EN.Certificate.SharedKeys.v44688, maskMove525), (EN.Certificate.SharedKeys.v44770,
       maskMove1073)]⟩,
     ⟨(blockIndex 166), (blockIndex 319), mark166, mark319, template283, [
       (EN.Certificate.SharedKeys.v44699, maskMove523), (EN.Certificate.SharedKeys.v44773,
       maskMove1069)]⟩,
     ⟨(blockIndex 166), (blockIndex 320), mark166, mark320, template283, [
       (EN.Certificate.SharedKeys.v44711, maskMove523), (EN.Certificate.SharedKeys.v44774,
       maskMove1069)]⟩,
     ⟨(blockIndex 166), (blockIndex 321), mark166, mark321, template283, [
       (EN.Certificate.SharedKeys.v44712, maskMove523), (EN.Certificate.SharedKeys.v44775,
       maskMove1069)]⟩,
     ⟨(blockIndex 166), (blockIndex 322), mark166, mark322, template283, [
       (EN.Certificate.SharedKeys.v44704, maskMove523), (EN.Certificate.SharedKeys.v44769,
       maskMove1075)]⟩,
     ⟨(blockIndex 166), (blockIndex 325), mark166, mark325, template283, [
       (EN.Certificate.SharedKeys.v44706, maskMove525), (EN.Certificate.SharedKeys.v44770,
       maskMove1078)]⟩,
     ⟨(blockIndex 166), (blockIndex 326), mark166, mark326, template283, [
       (EN.Certificate.SharedKeys.v44709, maskMove523), (EN.Certificate.SharedKeys.v44773,
       maskMove1075)]⟩,
     ⟨(blockIndex 166), (blockIndex 327), mark166, mark327, template284, [
       (EN.Certificate.SharedKeys.v44732, maskMove534), (EN.Certificate.SharedKeys.v44787,
       maskMove1083)]⟩,
     ⟨(blockIndex 166), (blockIndex 329), mark166, mark329, template284, [
       (EN.Certificate.SharedKeys.v44734, maskMove536), (EN.Certificate.SharedKeys.v44788,
       maskMove1087)]⟩,
     ⟨(blockIndex 166), (blockIndex 330), mark166, mark330, template284, [
       (EN.Certificate.SharedKeys.v44745, maskMove534), (EN.Certificate.SharedKeys.v44791,
       maskMove1083)]⟩,
     ⟨(blockIndex 166), (blockIndex 331), mark166, mark331, template284, [
       (EN.Certificate.SharedKeys.v44723, maskMove534), (EN.Certificate.SharedKeys.v44780,
       maskMove1083)]⟩,
     ⟨(blockIndex 166), (blockIndex 332), mark166, mark332, template284, [
       (EN.Certificate.SharedKeys.v44757, maskMove534), (EN.Certificate.SharedKeys.v44792,
       maskMove1083)]⟩,
     ⟨(blockIndex 166), (blockIndex 333), mark166, mark333, template284, [
       (EN.Certificate.SharedKeys.v44758, maskMove534), (EN.Certificate.SharedKeys.v44793,
       maskMove1083)]⟩,
     ⟨(blockIndex 166), (blockIndex 334), mark166, mark334, template284, [
       (EN.Certificate.SharedKeys.v44750, maskMove534), (EN.Certificate.SharedKeys.v44787,
       maskMove1089)]⟩,
     ⟨(blockIndex 166), (blockIndex 337), mark166, mark337, template284, [
       (EN.Certificate.SharedKeys.v44752, maskMove536), (EN.Certificate.SharedKeys.v44788,
       maskMove1092)]⟩,
     ⟨(blockIndex 166), (blockIndex 338), mark166, mark338, template284, [
       (EN.Certificate.SharedKeys.v44755, maskMove534), (EN.Certificate.SharedKeys.v44791,
       maskMove1089)]⟩] (by checked_rfl)

end Representatives8384

namespace Representatives8416


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0008

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 168), (blockIndex 168), mark168, mark168, template271, [
      (EN.Certificate.SharedKeys.v38128, maskMove282), (EN.Certificate.SharedKeys.v43728,
      maskMove812)]⟩,
     ⟨(blockIndex 168), (blockIndex 170), mark168, mark170, template271, [
       (EN.Certificate.SharedKeys.v38130, maskMove282), (EN.Certificate.SharedKeys.v43729,
       maskMove811)]⟩,
     ⟨(blockIndex 168), (blockIndex 172), mark168, mark172, template272, [
       (EN.Certificate.SharedKeys.v12251, maskMove60)]⟩,
     ⟨(blockIndex 168), (blockIndex 173), mark168, mark173, template273, [
       (EN.Certificate.SharedKeys.v43653, maskMove373), (EN.Certificate.SharedKeys.v44094,
       maskMove896)]⟩,
     ⟨(blockIndex 168), (blockIndex 174), mark168, mark174, template272, [
       (EN.Certificate.SharedKeys.v12257, maskMove62)]⟩,
     ⟨(blockIndex 168), (blockIndex 175), mark168, mark175, template273, [
       (EN.Certificate.SharedKeys.v43654, maskMove374), (EN.Certificate.SharedKeys.v44095,
       maskMove896)]⟩,
     ⟨(blockIndex 168), (blockIndex 178), mark168, mark178, template272, [
       (EN.Certificate.SharedKeys.v12267, maskMove60)]⟩,
     ⟨(blockIndex 168), (blockIndex 179), mark168, mark179, template273, [
       (EN.Certificate.SharedKeys.v43647, maskMove373), (EN.Certificate.SharedKeys.v44092,
       maskMove896)]⟩,
     ⟨(blockIndex 168), (blockIndex 180), mark168, mark180, template272, [
       (EN.Certificate.SharedKeys.v12277, maskMove59)]⟩,
     ⟨(blockIndex 168), (blockIndex 181), mark168, mark181, template273, [
       (EN.Certificate.SharedKeys.v43656, maskMove372), (EN.Certificate.SharedKeys.v44096,
       maskMove896)]⟩,
     ⟨(blockIndex 168), (blockIndex 184), mark168, mark184, template272, [
       (EN.Certificate.SharedKeys.v12283, maskMove60)]⟩,
     ⟨(blockIndex 168), (blockIndex 185), mark168, mark185, template273, [
       (EN.Certificate.SharedKeys.v43657, maskMove373), (EN.Certificate.SharedKeys.v44097,
       maskMove896)]⟩,
     ⟨(blockIndex 168), (blockIndex 186), mark168, mark186, template273, [
       (EN.Certificate.SharedKeys.v43650, maskMove373), (EN.Certificate.SharedKeys.v44093,
       maskMove896)]⟩,
     ⟨(blockIndex 168), (blockIndex 187), mark168, mark187, template274, [
       (EN.Certificate.SharedKeys.v43806, maskMove385), (EN.Certificate.SharedKeys.v44126,
       maskMove900)]⟩,
     ⟨(blockIndex 168), (blockIndex 188), mark168, mark188, template274, [
       (EN.Certificate.SharedKeys.v43807, maskMove387), (EN.Certificate.SharedKeys.v44127,
       maskMove901)]⟩,
     ⟨(blockIndex 168), (blockIndex 190), mark168, mark190, template274, [
       (EN.Certificate.SharedKeys.v43802, maskMove385), (EN.Certificate.SharedKeys.v44133,
       maskMove900)]⟩,
     ⟨(blockIndex 168), (blockIndex 191), mark168, mark191, template274, [
       (EN.Certificate.SharedKeys.v43802, maskMove386), (EN.Certificate.SharedKeys.v44112,
       maskMove900)]⟩,
     ⟨(blockIndex 168), (blockIndex 192), mark168, mark192, template274, [
       (EN.Certificate.SharedKeys.v43811, maskMove384), (EN.Certificate.SharedKeys.v44144,
       maskMove900)]⟩,
     ⟨(blockIndex 168), (blockIndex 194), mark168, mark194, template274, [
       (EN.Certificate.SharedKeys.v43812, maskMove385), (EN.Certificate.SharedKeys.v44145,
       maskMove900)]⟩,
     ⟨(blockIndex 168), (blockIndex 195), mark168, mark195, template274, [
       (EN.Certificate.SharedKeys.v43809, maskMove385), (EN.Certificate.SharedKeys.v44140,
       maskMove900)]⟩,
     ⟨(blockIndex 168), (blockIndex 196), mark168, mark196, template275, [
       (EN.Certificate.SharedKeys.v44085, maskMove397), (EN.Certificate.SharedKeys.v44479,
       maskMove905)]⟩,
     ⟨(blockIndex 168), (blockIndex 197), mark168, mark197, template275, [
       (EN.Certificate.SharedKeys.v44095, maskMove397), (EN.Certificate.SharedKeys.v44488,
       maskMove905)]⟩,
     ⟨(blockIndex 168), (blockIndex 199), mark168, mark199, template275, [
       (EN.Certificate.SharedKeys.v44092, maskMove397), (EN.Certificate.SharedKeys.v44495,
       maskMove905)]⟩,
     ⟨(blockIndex 168), (blockIndex 200), mark168, mark200, template275, [
       (EN.Certificate.SharedKeys.v44090, maskMove396), (EN.Certificate.SharedKeys.v44510,
       maskMove905)]⟩,
     ⟨(blockIndex 168), (blockIndex 202), mark168, mark202, template275, [
       (EN.Certificate.SharedKeys.v44091, maskMove397), (EN.Certificate.SharedKeys.v44501,
       maskMove905)]⟩,
     ⟨(blockIndex 168), (blockIndex 203), mark168, mark203, template275, [
       (EN.Certificate.SharedKeys.v44097, maskMove397), (EN.Certificate.SharedKeys.v44511,
       maskMove905)]⟩,
     ⟨(blockIndex 168), (blockIndex 204), mark168, mark204, template275, [
       (EN.Certificate.SharedKeys.v44093, maskMove397), (EN.Certificate.SharedKeys.v44506,
       maskMove905)]⟩,
     ⟨(blockIndex 168), (blockIndex 205), mark168, mark205, template276, [
       (EN.Certificate.SharedKeys.v44119, maskMove403), (EN.Certificate.SharedKeys.v44534,
       maskMove910)]⟩,
     ⟨(blockIndex 168), (blockIndex 206), mark168, mark206, template276, [
       (EN.Certificate.SharedKeys.v44127, maskMove401), (EN.Certificate.SharedKeys.v44543,
       maskMove910)]⟩,
     ⟨(blockIndex 168), (blockIndex 208), mark168, mark208, template276, [
       (EN.Certificate.SharedKeys.v44133, maskMove403), (EN.Certificate.SharedKeys.v44550,
       maskMove910)]⟩,
     ⟨(blockIndex 168), (blockIndex 209), mark168, mark209, template276, [
       (EN.Certificate.SharedKeys.v44112, maskMove403), (EN.Certificate.SharedKeys.v44524,
       maskMove910)]⟩,
     ⟨(blockIndex 168), (blockIndex 210), mark168, mark210, template276, [
       (EN.Certificate.SharedKeys.v44143, maskMove401), (EN.Certificate.SharedKeys.v44565,
       maskMove910)]⟩] (by checked_rfl)

end Representatives8416

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives8448


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0008

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 168), (blockIndex 212), mark168, mark212, template276, [
      (EN.Certificate.SharedKeys.v44137, maskMove403), (EN.Certificate.SharedKeys.v44556,
      maskMove910)]⟩,
     ⟨(blockIndex 168), (blockIndex 213), mark168, mark213, template276, [
       (EN.Certificate.SharedKeys.v44145, maskMove403), (EN.Certificate.SharedKeys.v44566,
       maskMove910)]⟩,
     ⟨(blockIndex 168), (blockIndex 214), mark168, mark214, template276, [
       (EN.Certificate.SharedKeys.v44140, maskMove403), (EN.Certificate.SharedKeys.v44561,
       maskMove910)]⟩,
     ⟨(blockIndex 168), (blockIndex 215), mark168, mark215, template277, [
       (EN.Certificate.SharedKeys.v44096, maskMove407), (EN.Certificate.SharedKeys.v44489,
       maskMove916)]⟩,
     ⟨(blockIndex 168), (blockIndex 216), mark168, mark216, template277, [
       (EN.Certificate.SharedKeys.v44088, maskMove410), (EN.Certificate.SharedKeys.v44481,
       maskMove915)]⟩,
     ⟨(blockIndex 168), (blockIndex 217), mark168, mark217, template277, [
       (EN.Certificate.SharedKeys.v44097, maskMove408), (EN.Certificate.SharedKeys.v44490,
       maskMove918)]⟩,
     ⟨(blockIndex 168), (blockIndex 218), mark168, mark218, template277, [
       (EN.Certificate.SharedKeys.v44101, maskMove407), (EN.Certificate.SharedKeys.v44496,
       maskMove916)]⟩,
     ⟨(blockIndex 168), (blockIndex 219), mark168, mark219, template277, [
       (EN.Certificate.SharedKeys.v44096, maskMove410), (EN.Certificate.SharedKeys.v44514,
       maskMove915)]⟩,
     ⟨(blockIndex 168), (blockIndex 220), mark168, mark220, template277, [
       (EN.Certificate.SharedKeys.v44105, maskMove409), (EN.Certificate.SharedKeys.v44516,
       maskMove916)]⟩,
     ⟨(blockIndex 168), (blockIndex 221), mark168, mark221, template277, [
       (EN.Certificate.SharedKeys.v44097, maskMove411), (EN.Certificate.SharedKeys.v44515,
       maskMove917)]⟩,
     ⟨(blockIndex 168), (blockIndex 222), mark168, mark222, template277, [
       (EN.Certificate.SharedKeys.v44101, maskMove410), (EN.Certificate.SharedKeys.v44503,
       maskMove915)]⟩,
     ⟨(blockIndex 168), (blockIndex 223), mark168, mark223, template277, [
       (EN.Certificate.SharedKeys.v44103, maskMove410), (EN.Certificate.SharedKeys.v44507,
       maskMove916)]⟩,
     ⟨(blockIndex 168), (blockIndex 224), mark168, mark224, template278, [
       (EN.Certificate.SharedKeys.v44128, maskMove415), (EN.Certificate.SharedKeys.v44544,
       maskMove922)]⟩,
     ⟨(blockIndex 168), (blockIndex 225), mark168, mark225, template278, [
       (EN.Certificate.SharedKeys.v44120, maskMove415), (EN.Certificate.SharedKeys.v44536,
       maskMove921)]⟩,
     ⟨(blockIndex 168), (blockIndex 226), mark168, mark226, template278, [
       (EN.Certificate.SharedKeys.v44129, maskMove416), (EN.Certificate.SharedKeys.v44545,
       maskMove924)]⟩,
     ⟨(blockIndex 168), (blockIndex 227), mark168, mark227, template278, [
       (EN.Certificate.SharedKeys.v44134, maskMove415), (EN.Certificate.SharedKeys.v44551,
       maskMove922)]⟩,
     ⟨(blockIndex 168), (blockIndex 228), mark168, mark228, template278, [
       (EN.Certificate.SharedKeys.v44113, maskMove415), (EN.Certificate.SharedKeys.v44525,
       maskMove922)]⟩,
     ⟨(blockIndex 168), (blockIndex 229), mark168, mark229, template278, [
       (EN.Certificate.SharedKeys.v44144, maskMove415), (EN.Certificate.SharedKeys.v44569,
       maskMove921)]⟩,
     ⟨(blockIndex 168), (blockIndex 230), mark168, mark230, template278, [
       (EN.Certificate.SharedKeys.v44147, maskMove414), (EN.Certificate.SharedKeys.v44571,
       maskMove922)]⟩,
     ⟨(blockIndex 168), (blockIndex 231), mark168, mark231, template278, [
       (EN.Certificate.SharedKeys.v44145, maskMove416), (EN.Certificate.SharedKeys.v44570,
       maskMove923)]⟩,
     ⟨(blockIndex 168), (blockIndex 232), mark168, mark232, template278, [
       (EN.Certificate.SharedKeys.v44138, maskMove415), (EN.Certificate.SharedKeys.v44558,
       maskMove921)]⟩,
     ⟨(blockIndex 168), (blockIndex 233), mark168, mark233, template278, [
       (EN.Certificate.SharedKeys.v44141, maskMove415), (EN.Certificate.SharedKeys.v44562,
       maskMove922)]⟩,
     ⟨(blockIndex 168), (blockIndex 234), mark168, mark234, template279, [
       (EN.Certificate.SharedKeys.v44480, maskMove420), (EN.Certificate.SharedKeys.v44686,
       maskMove930)]⟩,
     ⟨(blockIndex 168), (blockIndex 235), mark168, mark235, template279, [
       (EN.Certificate.SharedKeys.v44481, maskMove421), (EN.Certificate.SharedKeys.v44688,
       maskMove931)]⟩,
     ⟨(blockIndex 168), (blockIndex 236), mark168, mark236, template279, [
       (EN.Certificate.SharedKeys.v44490, maskMove419), (EN.Certificate.SharedKeys.v44694,
       maskMove930)]⟩,
     ⟨(blockIndex 168), (blockIndex 237), mark168, mark237, template279, [
       (EN.Certificate.SharedKeys.v44496, maskMove420), (EN.Certificate.SharedKeys.v44699,
       maskMove930)]⟩,
     ⟨(blockIndex 168), (blockIndex 238), mark168, mark238, template279, [
       (EN.Certificate.SharedKeys.v44510, maskMove420), (EN.Certificate.SharedKeys.v44712,
       maskMove929)]⟩,
     ⟨(blockIndex 168), (blockIndex 239), mark168, mark239, template279, [
       (EN.Certificate.SharedKeys.v44513, maskMove419), (EN.Certificate.SharedKeys.v44713,
       maskMove930)]⟩,
     ⟨(blockIndex 168), (blockIndex 240), mark168, mark240, template279, [
       (EN.Certificate.SharedKeys.v44502, maskMove420), (EN.Certificate.SharedKeys.v44704,
       maskMove930)]⟩,
     ⟨(blockIndex 168), (blockIndex 241), mark168, mark241, template279, [
       (EN.Certificate.SharedKeys.v44515, maskMove420), (EN.Certificate.SharedKeys.v44714,
       maskMove930)]⟩,
     ⟨(blockIndex 168), (blockIndex 242), mark168, mark242, template279, [
       (EN.Certificate.SharedKeys.v44503, maskMove421), (EN.Certificate.SharedKeys.v44706,
       maskMove931)]⟩,
     ⟨(blockIndex 168), (blockIndex 243), mark168, mark243, template279, [
       (EN.Certificate.SharedKeys.v44507, maskMove420), (EN.Certificate.SharedKeys.v44709,
       maskMove930)]⟩] (by checked_rfl)

end Representatives8448

namespace Representatives8480


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0008

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 168), (blockIndex 244), mark168, mark244, template280, [
      (EN.Certificate.SharedKeys.v44535, maskMove425), (EN.Certificate.SharedKeys.v44732,
      maskMove938)]⟩,
     ⟨(blockIndex 168), (blockIndex 245), mark168, mark245, template280, [
       (EN.Certificate.SharedKeys.v44536, maskMove426), (EN.Certificate.SharedKeys.v44734,
       maskMove939)]⟩,
     ⟨(blockIndex 168), (blockIndex 246), mark168, mark246, template280, [
       (EN.Certificate.SharedKeys.v44545, maskMove424), (EN.Certificate.SharedKeys.v44740,
       maskMove938)]⟩,
     ⟨(blockIndex 168), (blockIndex 247), mark168, mark247, template280, [
       (EN.Certificate.SharedKeys.v44551, maskMove425), (EN.Certificate.SharedKeys.v44745,
       maskMove938)]⟩,
     ⟨(blockIndex 168), (blockIndex 248), mark168, mark248, template280, [
       (EN.Certificate.SharedKeys.v44525, maskMove425), (EN.Certificate.SharedKeys.v44723,
       maskMove938)]⟩,
     ⟨(blockIndex 168), (blockIndex 249), mark168, mark249, template280, [
       (EN.Certificate.SharedKeys.v44565, maskMove425), (EN.Certificate.SharedKeys.v44758,
       maskMove937)]⟩,
     ⟨(blockIndex 168), (blockIndex 250), mark168, mark250, template280, [
       (EN.Certificate.SharedKeys.v44568, maskMove424), (EN.Certificate.SharedKeys.v44759,
       maskMove938)]⟩,
     ⟨(blockIndex 168), (blockIndex 251), mark168, mark251, template280, [
       (EN.Certificate.SharedKeys.v44557, maskMove425), (EN.Certificate.SharedKeys.v44750,
       maskMove938)]⟩,
     ⟨(blockIndex 168), (blockIndex 252), mark168, mark252, template280, [
       (EN.Certificate.SharedKeys.v44570, maskMove425), (EN.Certificate.SharedKeys.v44760,
       maskMove938)]⟩,
     ⟨(blockIndex 168), (blockIndex 253), mark168, mark253, template280, [
       (EN.Certificate.SharedKeys.v44558, maskMove426), (EN.Certificate.SharedKeys.v44752,
       maskMove939)]⟩,
     ⟨(blockIndex 168), (blockIndex 254), mark168, mark254, template280, [
       (EN.Certificate.SharedKeys.v44562, maskMove425), (EN.Certificate.SharedKeys.v44755,
       maskMove938)]⟩,
     ⟨(blockIndex 168), (blockIndex 295), mark168, mark295, template281, [
       (EN.Certificate.SharedKeys.v44491, maskMove515), (EN.Certificate.SharedKeys.v44695,
       maskMove1059)]⟩,
     ⟨(blockIndex 168), (blockIndex 296), mark168, mark296, template281, [
       (EN.Certificate.SharedKeys.v44482, maskMove515), (EN.Certificate.SharedKeys.v44689,
       maskMove1058)]⟩,
     ⟨(blockIndex 168), (blockIndex 298), mark168, mark298, template281, [
       (EN.Certificate.SharedKeys.v44497, maskMove515), (EN.Certificate.SharedKeys.v44700,
       maskMove1059)]⟩,
     ⟨(blockIndex 168), (blockIndex 299), mark168, mark299, template281, [
       (EN.Certificate.SharedKeys.v44516, maskMove515), (EN.Certificate.SharedKeys.v44716,
       maskMove1058)]⟩,
     ⟨(blockIndex 168), (blockIndex 301), mark168, mark301, template281, [
       (EN.Certificate.SharedKeys.v44511, maskMove515), (EN.Certificate.SharedKeys.v44714,
       maskMove1057)]⟩,
     ⟨(blockIndex 168), (blockIndex 302), mark168, mark302, template281, [
       (EN.Certificate.SharedKeys.v44504, maskMove515), (EN.Certificate.SharedKeys.v44707,
       maskMove1058)]⟩,
     ⟨(blockIndex 168), (blockIndex 304), mark168, mark304, template281, [
       (EN.Certificate.SharedKeys.v44508, maskMove515), (EN.Certificate.SharedKeys.v44710,
       maskMove1059)]⟩,
     ⟨(blockIndex 168), (blockIndex 305), mark168, mark305, template282, [
       (EN.Certificate.SharedKeys.v44546, maskMove517), (EN.Certificate.SharedKeys.v44741,
       maskMove1064)]⟩,
     ⟨(blockIndex 168), (blockIndex 306), mark168, mark306, template282, [
       (EN.Certificate.SharedKeys.v44537, maskMove517), (EN.Certificate.SharedKeys.v44735,
       maskMove1063)]⟩,
     ⟨(blockIndex 168), (blockIndex 308), mark168, mark308, template282, [
       (EN.Certificate.SharedKeys.v44552, maskMove517), (EN.Certificate.SharedKeys.v44746,
       maskMove1064)]⟩,
     ⟨(blockIndex 168), (blockIndex 309), mark168, mark309, template282, [
       (EN.Certificate.SharedKeys.v44526, maskMove517), (EN.Certificate.SharedKeys.v44724,
       maskMove1064)]⟩,
     ⟨(blockIndex 168), (blockIndex 310), mark168, mark310, template282, [
       (EN.Certificate.SharedKeys.v44571, maskMove517), (EN.Certificate.SharedKeys.v44762,
       maskMove1063)]⟩,
     ⟨(blockIndex 168), (blockIndex 312), mark168, mark312, template282, [
       (EN.Certificate.SharedKeys.v44566, maskMove517), (EN.Certificate.SharedKeys.v44760,
       maskMove1062)]⟩,
     ⟨(blockIndex 168), (blockIndex 313), mark168, mark313, template282, [
       (EN.Certificate.SharedKeys.v44559, maskMove517), (EN.Certificate.SharedKeys.v44753,
       maskMove1063)]⟩,
     ⟨(blockIndex 168), (blockIndex 315), mark168, mark315, template282, [
       (EN.Certificate.SharedKeys.v44563, maskMove517), (EN.Certificate.SharedKeys.v44756,
       maskMove1064)]⟩,
     ⟨(blockIndex 168), (blockIndex 316), mark168, mark316, template283, [
       (EN.Certificate.SharedKeys.v44687, maskMove523), (EN.Certificate.SharedKeys.v44769,
       maskMove1071)]⟩,
     ⟨(blockIndex 168), (blockIndex 317), mark168, mark317, template283, [
       (EN.Certificate.SharedKeys.v44689, maskMove524), (EN.Certificate.SharedKeys.v44770,
       maskMove1072)]⟩,
     ⟨(blockIndex 168), (blockIndex 319), mark168, mark319, template283, [
       (EN.Certificate.SharedKeys.v44700, maskMove523), (EN.Certificate.SharedKeys.v44773,
       maskMove1071)]⟩,
     ⟨(blockIndex 168), (blockIndex 320), mark168, mark320, template283, [
       (EN.Certificate.SharedKeys.v44713, maskMove523), (EN.Certificate.SharedKeys.v44775,
       maskMove1070)]⟩,
     ⟨(blockIndex 168), (blockIndex 322), mark168, mark322, template283, [
       (EN.Certificate.SharedKeys.v44705, maskMove523), (EN.Certificate.SharedKeys.v44769,
       maskMove1076)]⟩,
     ⟨(blockIndex 168), (blockIndex 323), mark168, mark323, template283, [
       (EN.Certificate.SharedKeys.v44714, maskMove526), (EN.Certificate.SharedKeys.v44776,
       maskMove1071)]⟩] (by checked_rfl)

end Representatives8480

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives8512


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part014

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0008

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0009

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 168), (blockIndex 324), mark168, mark324, template283, [
      (EN.Certificate.SharedKeys.v44707, maskMove524), (EN.Certificate.SharedKeys.v44770,
      maskMove1077)]⟩,
     ⟨(blockIndex 168), (blockIndex 326), mark168, mark326, template283, [
       (EN.Certificate.SharedKeys.v44710, maskMove523), (EN.Certificate.SharedKeys.v44773,
       maskMove1076)]⟩,
     ⟨(blockIndex 168), (blockIndex 327), mark168, mark327, template284, [
       (EN.Certificate.SharedKeys.v44733, maskMove534), (EN.Certificate.SharedKeys.v44787,
       maskMove1085)]⟩,
     ⟨(blockIndex 168), (blockIndex 328), mark168, mark328, template284, [
       (EN.Certificate.SharedKeys.v44735, maskMove535), (EN.Certificate.SharedKeys.v44788,
       maskMove1086)]⟩,
     ⟨(blockIndex 168), (blockIndex 330), mark168, mark330, template284, [
       (EN.Certificate.SharedKeys.v44746, maskMove534), (EN.Certificate.SharedKeys.v44791,
       maskMove1085)]⟩,
     ⟨(blockIndex 168), (blockIndex 331), mark168, mark331, template284, [
       (EN.Certificate.SharedKeys.v44724, maskMove534), (EN.Certificate.SharedKeys.v44780,
       maskMove1085)]⟩,
     ⟨(blockIndex 168), (blockIndex 332), mark168, mark332, template284, [
       (EN.Certificate.SharedKeys.v44759, maskMove534), (EN.Certificate.SharedKeys.v44793,
       maskMove1084)]⟩,
     ⟨(blockIndex 168), (blockIndex 334), mark168, mark334, template284, [
       (EN.Certificate.SharedKeys.v44751, maskMove534), (EN.Certificate.SharedKeys.v44787,
       maskMove1090)]⟩,
     ⟨(blockIndex 168), (blockIndex 335), mark168, mark335, template284, [
       (EN.Certificate.SharedKeys.v44760, maskMove537), (EN.Certificate.SharedKeys.v44794,
       maskMove1085)]⟩,
     ⟨(blockIndex 168), (blockIndex 336), mark168, mark336, template284, [
       (EN.Certificate.SharedKeys.v44753, maskMove535), (EN.Certificate.SharedKeys.v44788,
       maskMove1091)]⟩,
     ⟨(blockIndex 168), (blockIndex 338), mark168, mark338, template284, [
       (EN.Certificate.SharedKeys.v44756, maskMove534), (EN.Certificate.SharedKeys.v44791,
       maskMove1090)]⟩,
     ⟨(blockIndex 172), (blockIndex 172), mark172, mark172, template289, [
       (EN.Certificate.SharedKeys.v02278, maskMove0)]⟩,
     ⟨(blockIndex 172), (blockIndex 173), mark172, mark173, template290, [
       (EN.Certificate.SharedKeys.v11987, maskMove74)]⟩,
     ⟨(blockIndex 172), (blockIndex 174), mark172, mark174, template289, [
       (EN.Certificate.SharedKeys.v02294, maskMove0)]⟩,
     ⟨(blockIndex 172), (blockIndex 175), mark172, mark175, template290, [
       (EN.Certificate.SharedKeys.v11993, maskMove74)]⟩,
     ⟨(blockIndex 172), (blockIndex 178), mark172, mark178, template289, [
       (EN.Certificate.SharedKeys.v02310, maskMove0)]⟩,
     ⟨(blockIndex 172), (blockIndex 179), mark172, mark179, template290, [
       (EN.Certificate.SharedKeys.v11958, maskMove74)]⟩,
     ⟨(blockIndex 172), (blockIndex 180), mark172, mark180, template289, [
       (EN.Certificate.SharedKeys.v02326, maskMove0)]⟩,
     ⟨(blockIndex 172), (blockIndex 181), mark172, mark181, template290, [
       (EN.Certificate.SharedKeys.v12000, maskMove74)]⟩,
     ⟨(blockIndex 172), (blockIndex 184), mark172, mark184, template289, [
       (EN.Certificate.SharedKeys.v02347, maskMove0)]⟩,
     ⟨(blockIndex 172), (blockIndex 185), mark172, mark185, template290, [
       (EN.Certificate.SharedKeys.v12006, maskMove74)]⟩,
     ⟨(blockIndex 172), (blockIndex 186), mark172, mark186, template290, [
       (EN.Certificate.SharedKeys.v11975, maskMove74)]⟩,
     ⟨(blockIndex 172), (blockIndex 187), mark172, mark187, template291, [
       (EN.Certificate.SharedKeys.v12472, maskMove80)]⟩,
     ⟨(blockIndex 172), (blockIndex 188), mark172, mark188, template291, [
       (EN.Certificate.SharedKeys.v12477, maskMove80)]⟩,
     ⟨(blockIndex 172), (blockIndex 190), mark172, mark190, template291, [
       (EN.Certificate.SharedKeys.v12454, maskMove79)]⟩,
     ⟨(blockIndex 172), (blockIndex 191), mark172, mark191, template291, [
       (EN.Certificate.SharedKeys.v12451, maskMove80)]⟩,
     ⟨(blockIndex 172), (blockIndex 192), mark172, mark192, template291, [
       (EN.Certificate.SharedKeys.v12487, maskMove80)]⟩,
     ⟨(blockIndex 172), (blockIndex 194), mark172, mark194, template291, [
       (EN.Certificate.SharedKeys.v12493, maskMove80)]⟩,
     ⟨(blockIndex 172), (blockIndex 195), mark172, mark195, template291, [
       (EN.Certificate.SharedKeys.v12482, maskMove80)]⟩,
     ⟨(blockIndex 172), (blockIndex 196), mark172, mark196, template292, [
       (EN.Certificate.SharedKeys.v13031, maskMove89)]⟩,
     ⟨(blockIndex 172), (blockIndex 197), mark172, mark197, template292, [
       (EN.Certificate.SharedKeys.v13035, maskMove89)]⟩,
     ⟨(blockIndex 172), (blockIndex 199), mark172, mark199, template292, [
       (EN.Certificate.SharedKeys.v13042, maskMove89)]⟩] (by checked_rfl)

end Representatives8512

namespace Representatives8544


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0009

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 172), (blockIndex 200), mark172, mark200, template292, [
      (EN.Certificate.SharedKeys.v13039, maskMove91)]⟩,
     ⟨(blockIndex 172), (blockIndex 202), mark172, mark202, template292, [
       (EN.Certificate.SharedKeys.v13045, maskMove91)]⟩,
     ⟨(blockIndex 172), (blockIndex 203), mark172, mark203, template292, [
       (EN.Certificate.SharedKeys.v13052, maskMove89)]⟩,
     ⟨(blockIndex 172), (blockIndex 204), mark172, mark204, template292, [
       (EN.Certificate.SharedKeys.v13048, maskMove89)]⟩,
     ⟨(blockIndex 172), (blockIndex 205), mark172, mark205, template293, [
       (EN.Certificate.SharedKeys.v13190, maskMove92)]⟩,
     ⟨(blockIndex 172), (blockIndex 206), mark172, mark206, template293, [
       (EN.Certificate.SharedKeys.v13196, maskMove92)]⟩,
     ⟨(blockIndex 172), (blockIndex 208), mark172, mark208, template293, [
       (EN.Certificate.SharedKeys.v13203, maskMove92)]⟩,
     ⟨(blockIndex 172), (blockIndex 209), mark172, mark209, template293, [
       (EN.Certificate.SharedKeys.v13146, maskMove92)]⟩,
     ⟨(blockIndex 172), (blockIndex 210), mark172, mark210, template293, [
       (EN.Certificate.SharedKeys.v13221, maskMove92)]⟩,
     ⟨(blockIndex 172), (blockIndex 212), mark172, mark212, template293, [
       (EN.Certificate.SharedKeys.v13209, maskMove92)]⟩,
     ⟨(blockIndex 172), (blockIndex 213), mark172, mark213, template293, [
       (EN.Certificate.SharedKeys.v13228, maskMove92)]⟩,
     ⟨(blockIndex 172), (blockIndex 214), mark172, mark214, template293, [
       (EN.Certificate.SharedKeys.v13215, maskMove92)]⟩,
     ⟨(blockIndex 172), (blockIndex 215), mark172, mark215, template294, [
       (EN.Certificate.SharedKeys.v13056, maskMove94)]⟩,
     ⟨(blockIndex 172), (blockIndex 216), mark172, mark216, template294, [
       (EN.Certificate.SharedKeys.v13035, maskMove94)]⟩,
     ⟨(blockIndex 172), (blockIndex 217), mark172, mark217, template294, [
       (EN.Certificate.SharedKeys.v13063, maskMove94)]⟩,
     ⟨(blockIndex 172), (blockIndex 218), mark172, mark218, template294, [
       (EN.Certificate.SharedKeys.v13069, maskMove94)]⟩,
     ⟨(blockIndex 172), (blockIndex 219), mark172, mark219, template294, [
       (EN.Certificate.SharedKeys.v13090, maskMove94)]⟩,
     ⟨(blockIndex 172), (blockIndex 220), mark172, mark220, template294, [
       (EN.Certificate.SharedKeys.v13099, maskMove94)]⟩,
     ⟨(blockIndex 172), (blockIndex 221), mark172, mark221, template294, [
       (EN.Certificate.SharedKeys.v13095, maskMove94)]⟩,
     ⟨(blockIndex 172), (blockIndex 222), mark172, mark222, template294, [
       (EN.Certificate.SharedKeys.v13076, maskMove94)]⟩,
     ⟨(blockIndex 172), (blockIndex 223), mark172, mark223, template294, [
       (EN.Certificate.SharedKeys.v13083, maskMove94)]⟩,
     ⟨(blockIndex 172), (blockIndex 224), mark172, mark224, template295, [
       (EN.Certificate.SharedKeys.v13234, maskMove98)]⟩,
     ⟨(blockIndex 172), (blockIndex 225), mark172, mark225, template295, [
       (EN.Certificate.SharedKeys.v13196, maskMove98)]⟩,
     ⟨(blockIndex 172), (blockIndex 226), mark172, mark226, template295, [
       (EN.Certificate.SharedKeys.v13241, maskMove98)]⟩,
     ⟨(blockIndex 172), (blockIndex 227), mark172, mark227, template295, [
       (EN.Certificate.SharedKeys.v13247, maskMove98)]⟩,
     ⟨(blockIndex 172), (blockIndex 228), mark172, mark228, template295, [
       (EN.Certificate.SharedKeys.v13152, maskMove98)]⟩,
     ⟨(blockIndex 172), (blockIndex 229), mark172, mark229, template295, [
       (EN.Certificate.SharedKeys.v13268, maskMove98)]⟩,
     ⟨(blockIndex 172), (blockIndex 230), mark172, mark230, template295, [
       (EN.Certificate.SharedKeys.v13282, maskMove98)]⟩,
     ⟨(blockIndex 172), (blockIndex 231), mark172, mark231, template295, [
       (EN.Certificate.SharedKeys.v13275, maskMove98)]⟩,
     ⟨(blockIndex 172), (blockIndex 232), mark172, mark232, template295, [
       (EN.Certificate.SharedKeys.v13254, maskMove98)]⟩,
     ⟨(blockIndex 172), (blockIndex 233), mark172, mark233, template295, [
       (EN.Certificate.SharedKeys.v13261, maskMove98)]⟩,
     ⟨(blockIndex 172), (blockIndex 234), mark172, mark234, template296, [
       (EN.Certificate.SharedKeys.v13827, maskMove100)]⟩] (by checked_rfl)

end Representatives8544

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives8576


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0009

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 172), (blockIndex 235), mark172, mark235, template296, [
      (EN.Certificate.SharedKeys.v13834, maskMove100)]⟩,
     ⟨(blockIndex 172), (blockIndex 236), mark172, mark236, template296, [
       (EN.Certificate.SharedKeys.v13840, maskMove100)]⟩,
     ⟨(blockIndex 172), (blockIndex 237), mark172, mark237, template296, [
       (EN.Certificate.SharedKeys.v13847, maskMove100)]⟩,
     ⟨(blockIndex 172), (blockIndex 238), mark172, mark238, template296, [
       (EN.Certificate.SharedKeys.v13875, maskMove100)]⟩,
     ⟨(blockIndex 172), (blockIndex 239), mark172, mark239, template296, [
       (EN.Certificate.SharedKeys.v13882, maskMove100)]⟩,
     ⟨(blockIndex 172), (blockIndex 240), mark172, mark240, template296, [
       (EN.Certificate.SharedKeys.v13854, maskMove100)]⟩,
     ⟨(blockIndex 172), (blockIndex 241), mark172, mark241, template296, [
       (EN.Certificate.SharedKeys.v13889, maskMove100)]⟩,
     ⟨(blockIndex 172), (blockIndex 242), mark172, mark242, template296, [
       (EN.Certificate.SharedKeys.v13861, maskMove100)]⟩,
     ⟨(blockIndex 172), (blockIndex 243), mark172, mark243, template296, [
       (EN.Certificate.SharedKeys.v13868, maskMove100)]⟩,
     ⟨(blockIndex 172), (blockIndex 244), mark172, mark244, template297, [
       (EN.Certificate.SharedKeys.v14103, maskMove102)]⟩,
     ⟨(blockIndex 172), (blockIndex 245), mark172, mark245, template297, [
       (EN.Certificate.SharedKeys.v14110, maskMove102)]⟩,
     ⟨(blockIndex 172), (blockIndex 246), mark172, mark246, template297, [
       (EN.Certificate.SharedKeys.v14116, maskMove102)]⟩,
     ⟨(blockIndex 172), (blockIndex 247), mark172, mark247, template297, [
       (EN.Certificate.SharedKeys.v14123, maskMove102)]⟩,
     ⟨(blockIndex 172), (blockIndex 248), mark172, mark248, template297, [
       (EN.Certificate.SharedKeys.v14058, maskMove102)]⟩,
     ⟨(blockIndex 172), (blockIndex 249), mark172, mark249, template297, [
       (EN.Certificate.SharedKeys.v14151, maskMove102)]⟩,
     ⟨(blockIndex 172), (blockIndex 250), mark172, mark250, template297, [
       (EN.Certificate.SharedKeys.v14158, maskMove102)]⟩,
     ⟨(blockIndex 172), (blockIndex 251), mark172, mark251, template297, [
       (EN.Certificate.SharedKeys.v14130, maskMove102)]⟩,
     ⟨(blockIndex 172), (blockIndex 252), mark172, mark252, template297, [
       (EN.Certificate.SharedKeys.v14165, maskMove102)]⟩,
     ⟨(blockIndex 172), (blockIndex 253), mark172, mark253, template297, [
       (EN.Certificate.SharedKeys.v14137, maskMove102)]⟩,
     ⟨(blockIndex 172), (blockIndex 254), mark172, mark254, template297, [
       (EN.Certificate.SharedKeys.v14144, maskMove102)]⟩,
     ⟨(blockIndex 172), (blockIndex 295), mark172, mark295, template298, [
       (EN.Certificate.SharedKeys.v13896, maskMove114)]⟩,
     ⟨(blockIndex 172), (blockIndex 296), mark172, mark296, template298, [
       (EN.Certificate.SharedKeys.v13840, maskMove114)]⟩,
     ⟨(blockIndex 172), (blockIndex 298), mark172, mark298, template298, [
       (EN.Certificate.SharedKeys.v13902, maskMove114)]⟩,
     ⟨(blockIndex 172), (blockIndex 299), mark172, mark299, template298, [
       (EN.Certificate.SharedKeys.v13927, maskMove114)]⟩,
     ⟨(blockIndex 172), (blockIndex 301), mark172, mark301, template298, [
       (EN.Certificate.SharedKeys.v13921, maskMove114)]⟩,
     ⟨(blockIndex 172), (blockIndex 302), mark172, mark302, template298, [
       (EN.Certificate.SharedKeys.v13908, maskMove114)]⟩,
     ⟨(blockIndex 172), (blockIndex 304), mark172, mark304, template298, [
       (EN.Certificate.SharedKeys.v13915, maskMove114)]⟩,
     ⟨(blockIndex 172), (blockIndex 305), mark172, mark305, template299, [
       (EN.Certificate.SharedKeys.v14172, maskMove116)]⟩,
     ⟨(blockIndex 172), (blockIndex 306), mark172, mark306, template299, [
       (EN.Certificate.SharedKeys.v14116, maskMove116)]⟩,
     ⟨(blockIndex 172), (blockIndex 308), mark172, mark308, template299, [
       (EN.Certificate.SharedKeys.v14178, maskMove116)]⟩,
     ⟨(blockIndex 172), (blockIndex 309), mark172, mark309, template299, [
       (EN.Certificate.SharedKeys.v14065, maskMove116)]⟩,
     ⟨(blockIndex 172), (blockIndex 310), mark172, mark310, template299, [
       (EN.Certificate.SharedKeys.v14203, maskMove116)]⟩] (by checked_rfl)

end Representatives8576

namespace Representatives8608


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part014

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0009

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 172), (blockIndex 312), mark172, mark312, template299, [
      (EN.Certificate.SharedKeys.v14197, maskMove116)]⟩,
     ⟨(blockIndex 172), (blockIndex 313), mark172, mark313, template299, [
       (EN.Certificate.SharedKeys.v14184, maskMove116)]⟩,
     ⟨(blockIndex 172), (blockIndex 315), mark172, mark315, template299, [
       (EN.Certificate.SharedKeys.v14191, maskMove116)]⟩,
     ⟨(blockIndex 172), (blockIndex 316), mark172, mark316, template300, [
       (EN.Certificate.SharedKeys.v14328, maskMove118)]⟩,
     ⟨(blockIndex 172), (blockIndex 317), mark172, mark317, template300, [
       (EN.Certificate.SharedKeys.v14334, maskMove118)]⟩,
     ⟨(blockIndex 172), (blockIndex 319), mark172, mark319, template300, [
       (EN.Certificate.SharedKeys.v14340, maskMove118)]⟩,
     ⟨(blockIndex 172), (blockIndex 320), mark172, mark320, template300, [
       (EN.Certificate.SharedKeys.v14362, maskMove118)]⟩,
     ⟨(blockIndex 172), (blockIndex 322), mark172, mark322, template300, [
       (EN.Certificate.SharedKeys.v14346, maskMove118)]⟩,
     ⟨(blockIndex 172), (blockIndex 323), mark172, mark323, template300, [
       (EN.Certificate.SharedKeys.v14369, maskMove118)]⟩,
     ⟨(blockIndex 172), (blockIndex 324), mark172, mark324, template300, [
       (EN.Certificate.SharedKeys.v14351, maskMove118)]⟩,
     ⟨(blockIndex 172), (blockIndex 326), mark172, mark326, template300, [
       (EN.Certificate.SharedKeys.v14356, maskMove118)]⟩,
     ⟨(blockIndex 172), (blockIndex 327), mark172, mark327, template301, [
       (EN.Certificate.SharedKeys.v14420, maskMove128)]⟩,
     ⟨(blockIndex 172), (blockIndex 328), mark172, mark328, template301, [
       (EN.Certificate.SharedKeys.v14426, maskMove128)]⟩,
     ⟨(blockIndex 172), (blockIndex 330), mark172, mark330, template301, [
       (EN.Certificate.SharedKeys.v14432, maskMove128)]⟩,
     ⟨(blockIndex 172), (blockIndex 331), mark172, mark331, template301, [
       (EN.Certificate.SharedKeys.v14404, maskMove128)]⟩,
     ⟨(blockIndex 172), (blockIndex 332), mark172, mark332, template301, [
       (EN.Certificate.SharedKeys.v14454, maskMove128)]⟩,
     ⟨(blockIndex 172), (blockIndex 334), mark172, mark334, template301, [
       (EN.Certificate.SharedKeys.v14438, maskMove128)]⟩,
     ⟨(blockIndex 172), (blockIndex 335), mark172, mark335, template301, [
       (EN.Certificate.SharedKeys.v14461, maskMove128)]⟩,
     ⟨(blockIndex 172), (blockIndex 336), mark172, mark336, template301, [
       (EN.Certificate.SharedKeys.v14443, maskMove128)]⟩,
     ⟨(blockIndex 172), (blockIndex 338), mark172, mark338, template301, [
       (EN.Certificate.SharedKeys.v14448, maskMove128)]⟩,
     ⟨(blockIndex 173), (blockIndex 173), mark173, mark173, template302, [
       (EN.Certificate.SharedKeys.v21566, maskMove538), (EN.Certificate.SharedKeys.v43743,
       maskMove1093)]⟩,
     ⟨(blockIndex 173), (blockIndex 175), mark173, mark175, template302, [
       (EN.Certificate.SharedKeys.v21567, maskMove538), (EN.Certificate.SharedKeys.v43744,
       maskMove1093)]⟩,
     ⟨(blockIndex 173), (blockIndex 178), mark173, mark178, template303, [
       (EN.Certificate.SharedKeys.v11958, maskMove74)]⟩,
     ⟨(blockIndex 173), (blockIndex 179), mark173, mark179, template302, [
       (EN.Certificate.SharedKeys.v21560, maskMove538), (EN.Certificate.SharedKeys.v43738,
       maskMove1093)]⟩,
     ⟨(blockIndex 173), (blockIndex 180), mark173, mark180, template303, [
       (EN.Certificate.SharedKeys.v12000, maskMove74)]⟩,
     ⟨(blockIndex 173), (blockIndex 181), mark173, mark181, template302, [
       (EN.Certificate.SharedKeys.v21568, maskMove538), (EN.Certificate.SharedKeys.v43745,
       maskMove1093)]⟩,
     ⟨(blockIndex 173), (blockIndex 184), mark173, mark184, template303, [
       (EN.Certificate.SharedKeys.v12006, maskMove74)]⟩,
     ⟨(blockIndex 173), (blockIndex 185), mark173, mark185, template302, [
       (EN.Certificate.SharedKeys.v21569, maskMove538), (EN.Certificate.SharedKeys.v43746,
       maskMove1093)]⟩,
     ⟨(blockIndex 173), (blockIndex 186), mark173, mark186, template302, [
       (EN.Certificate.SharedKeys.v21564, maskMove539), (EN.Certificate.SharedKeys.v43734,
       maskMove1094)]⟩,
     ⟨(blockIndex 173), (blockIndex 187), mark173, mark187, template304, [
       (EN.Certificate.SharedKeys.v23232, maskMove540), (EN.Certificate.SharedKeys.v43828,
       maskMove1095)]⟩,
     ⟨(blockIndex 173), (blockIndex 188), mark173, mark188, template304, [
       (EN.Certificate.SharedKeys.v23233, maskMove540), (EN.Certificate.SharedKeys.v43829,
       maskMove1095)]⟩,
     ⟨(blockIndex 173), (blockIndex 190), mark173, mark190, template304, [
       (EN.Certificate.SharedKeys.v23220, maskMove540), (EN.Certificate.SharedKeys.v43822,
       maskMove1095)]⟩] (by checked_rfl)

end Representatives8608

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives8640


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0009

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 173), (blockIndex 191), mark173, mark191, template304, [
      (EN.Certificate.SharedKeys.v23234, maskMove540), (EN.Certificate.SharedKeys.v43822,
      maskMove1096)]⟩,
     ⟨(blockIndex 173), (blockIndex 192), mark173, mark192, template304, [
       (EN.Certificate.SharedKeys.v23235, maskMove540), (EN.Certificate.SharedKeys.v43830,
       maskMove1095)]⟩,
     ⟨(blockIndex 173), (blockIndex 194), mark173, mark194, template304, [
       (EN.Certificate.SharedKeys.v23236, maskMove540), (EN.Certificate.SharedKeys.v43831,
       maskMove1095)]⟩,
     ⟨(blockIndex 173), (blockIndex 195), mark173, mark195, template304, [
       (EN.Certificate.SharedKeys.v23225, maskMove540), (EN.Certificate.SharedKeys.v43816,
       maskMove1095)]⟩,
     ⟨(blockIndex 173), (blockIndex 196), mark173, mark196, template305, [
       (EN.Certificate.SharedKeys.v23262, maskMove544), (EN.Certificate.SharedKeys.v43854,
       maskMove1106)]⟩,
     ⟨(blockIndex 173), (blockIndex 197), mark173, mark197, template305, [
       (EN.Certificate.SharedKeys.v23265, maskMove544), (EN.Certificate.SharedKeys.v43855,
       maskMove1105)]⟩,
     ⟨(blockIndex 173), (blockIndex 199), mark173, mark199, template305, [
       (EN.Certificate.SharedKeys.v23244, maskMove544), (EN.Certificate.SharedKeys.v43844,
       maskMove1106)]⟩,
     ⟨(blockIndex 173), (blockIndex 200), mark173, mark200, template305, [
       (EN.Certificate.SharedKeys.v23263, maskMove544), (EN.Certificate.SharedKeys.v43855,
       maskMove1106)]⟩,
     ⟨(blockIndex 173), (blockIndex 202), mark173, mark202, template305, [
       (EN.Certificate.SharedKeys.v23264, maskMove544), (EN.Certificate.SharedKeys.v43844,
       maskMove1105)]⟩,
     ⟨(blockIndex 173), (blockIndex 203), mark173, mark203, template305, [
       (EN.Certificate.SharedKeys.v23266, maskMove544), (EN.Certificate.SharedKeys.v43856,
       maskMove1106)]⟩,
     ⟨(blockIndex 173), (blockIndex 204), mark173, mark204, template305, [
       (EN.Certificate.SharedKeys.v23251, maskMove544), (EN.Certificate.SharedKeys.v43837,
       maskMove1106)]⟩,
     ⟨(blockIndex 173), (blockIndex 205), mark173, mark205, template306, [
       (EN.Certificate.SharedKeys.v30915, maskMove547), (EN.Certificate.SharedKeys.v43908,
       maskMove1110)]⟩,
     ⟨(blockIndex 173), (blockIndex 206), mark173, mark206, template306, [
       (EN.Certificate.SharedKeys.v30916, maskMove547), (EN.Certificate.SharedKeys.v43909,
       maskMove1110)]⟩,
     ⟨(blockIndex 173), (blockIndex 208), mark173, mark208, template306, [
       (EN.Certificate.SharedKeys.v30894, maskMove547), (EN.Certificate.SharedKeys.v43899,
       maskMove1110)]⟩,
     ⟨(blockIndex 173), (blockIndex 209), mark173, mark209, template306, [
       (EN.Certificate.SharedKeys.v30917, maskMove547), (EN.Certificate.SharedKeys.v43878,
       maskMove1110)]⟩,
     ⟨(blockIndex 173), (blockIndex 210), mark173, mark210, template306, [
       (EN.Certificate.SharedKeys.v30918, maskMove547), (EN.Certificate.SharedKeys.v43910,
       maskMove1110)]⟩,
     ⟨(blockIndex 173), (blockIndex 212), mark173, mark212, template306, [
       (EN.Certificate.SharedKeys.v30919, maskMove547), (EN.Certificate.SharedKeys.v43886,
       maskMove1110)]⟩,
     ⟨(blockIndex 173), (blockIndex 213), mark173, mark213, template306, [
       (EN.Certificate.SharedKeys.v30920, maskMove547), (EN.Certificate.SharedKeys.v43911,
       maskMove1110)]⟩,
     ⟨(blockIndex 173), (blockIndex 214), mark173, mark214, template306, [
       (EN.Certificate.SharedKeys.v30902, maskMove547), (EN.Certificate.SharedKeys.v43869,
       maskMove1110)]⟩,
     ⟨(blockIndex 173), (blockIndex 215), mark173, mark215, template307, [
       (EN.Certificate.SharedKeys.v23276, maskMove558), (EN.Certificate.SharedKeys.v43857,
       maskMove1125)]⟩,
     ⟨(blockIndex 173), (blockIndex 216), mark173, mark216, template307, [
       (EN.Certificate.SharedKeys.v23265, maskMove558), (EN.Certificate.SharedKeys.v43855,
       maskMove1125)]⟩,
     ⟨(blockIndex 173), (blockIndex 217), mark173, mark217, template307, [
       (EN.Certificate.SharedKeys.v23277, maskMove558), (EN.Certificate.SharedKeys.v43858,
       maskMove1125)]⟩,
     ⟨(blockIndex 173), (blockIndex 218), mark173, mark218, template307, [
       (EN.Certificate.SharedKeys.v23247, maskMove558), (EN.Certificate.SharedKeys.v43846,
       maskMove1126)]⟩,
     ⟨(blockIndex 173), (blockIndex 219), mark173, mark219, template307, [
       (EN.Certificate.SharedKeys.v23270, maskMove558), (EN.Certificate.SharedKeys.v43859,
       maskMove1126)]⟩,
     ⟨(blockIndex 173), (blockIndex 220), mark173, mark220, template307, [
       (EN.Certificate.SharedKeys.v23278, maskMove558), (EN.Certificate.SharedKeys.v43861,
       maskMove1125)]⟩,
     ⟨(blockIndex 173), (blockIndex 221), mark173, mark221, template307, [
       (EN.Certificate.SharedKeys.v23271, maskMove559), (EN.Certificate.SharedKeys.v43860,
       maskMove1127)]⟩,
     ⟨(blockIndex 173), (blockIndex 222), mark173, mark222, template307, [
       (EN.Certificate.SharedKeys.v23274, maskMove558), (EN.Certificate.SharedKeys.v43845,
       maskMove1125)]⟩,
     ⟨(blockIndex 173), (blockIndex 223), mark173, mark223, template307, [
       (EN.Certificate.SharedKeys.v23254, maskMove558), (EN.Certificate.SharedKeys.v43838,
       maskMove1125)]⟩,
     ⟨(blockIndex 173), (blockIndex 224), mark173, mark224, template308, [
       (EN.Certificate.SharedKeys.v30921, maskMove561), (EN.Certificate.SharedKeys.v43912,
       maskMove1129)]⟩,
     ⟨(blockIndex 173), (blockIndex 225), mark173, mark225, template308, [
       (EN.Certificate.SharedKeys.v30916, maskMove561), (EN.Certificate.SharedKeys.v43909,
       maskMove1129)]⟩,
     ⟨(blockIndex 173), (blockIndex 226), mark173, mark226, template308, [
       (EN.Certificate.SharedKeys.v30922, maskMove561), (EN.Certificate.SharedKeys.v43913,
       maskMove1129)]⟩,
     ⟨(blockIndex 173), (blockIndex 227), mark173, mark227, template308, [
       (EN.Certificate.SharedKeys.v30895, maskMove561), (EN.Certificate.SharedKeys.v43900,
       maskMove1129)]⟩] (by checked_rfl)

end Representatives8640

namespace Representatives8672


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0009

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 173), (blockIndex 228), mark173, mark228, template308, [
      (EN.Certificate.SharedKeys.v30923, maskMove561), (EN.Certificate.SharedKeys.v43879,
      maskMove1129)]⟩,
     ⟨(blockIndex 173), (blockIndex 229), mark173, mark229, template308, [
       (EN.Certificate.SharedKeys.v30924, maskMove561), (EN.Certificate.SharedKeys.v43914,
       maskMove1129)]⟩,
     ⟨(blockIndex 173), (blockIndex 230), mark173, mark230, template308, [
       (EN.Certificate.SharedKeys.v30927, maskMove561), (EN.Certificate.SharedKeys.v43916,
       maskMove1129)]⟩,
     ⟨(blockIndex 173), (blockIndex 231), mark173, mark231, template308, [
       (EN.Certificate.SharedKeys.v30925, maskMove561), (EN.Certificate.SharedKeys.v43915,
       maskMove1129)]⟩,
     ⟨(blockIndex 173), (blockIndex 232), mark173, mark232, template308, [
       (EN.Certificate.SharedKeys.v30926, maskMove561), (EN.Certificate.SharedKeys.v43887,
       maskMove1129)]⟩,
     ⟨(blockIndex 173), (blockIndex 233), mark173, mark233, template308, [
       (EN.Certificate.SharedKeys.v30903, maskMove561), (EN.Certificate.SharedKeys.v43870,
       maskMove1129)]⟩,
     ⟨(blockIndex 173), (blockIndex 234), mark173, mark234, template309, [
       (EN.Certificate.SharedKeys.v31001, maskMove568), (EN.Certificate.SharedKeys.v43959,
       maskMove1143)]⟩,
     ⟨(blockIndex 173), (blockIndex 235), mark173, mark235, template309, [
       (EN.Certificate.SharedKeys.v31004, maskMove568), (EN.Certificate.SharedKeys.v43960,
       maskMove1143)]⟩,
     ⟨(blockIndex 173), (blockIndex 236), mark173, mark236, template309, [
       (EN.Certificate.SharedKeys.v31007, maskMove568), (EN.Certificate.SharedKeys.v43961,
       maskMove1143)]⟩,
     ⟨(blockIndex 173), (blockIndex 237), mark173, mark237, template309, [
       (EN.Certificate.SharedKeys.v30979, maskMove568), (EN.Certificate.SharedKeys.v43950,
       maskMove1143)]⟩,
     ⟨(blockIndex 173), (blockIndex 238), mark173, mark238, template309, [
       (EN.Certificate.SharedKeys.v30997, maskMove568), (EN.Certificate.SharedKeys.v43962,
       maskMove1143)]⟩,
     ⟨(blockIndex 173), (blockIndex 239), mark173, mark239, template309, [
       (EN.Certificate.SharedKeys.v31002, maskMove568), (EN.Certificate.SharedKeys.v43963,
       maskMove1143)]⟩,
     ⟨(blockIndex 173), (blockIndex 240), mark173, mark240, template309, [
       (EN.Certificate.SharedKeys.v31003, maskMove568), (EN.Certificate.SharedKeys.v43935,
       maskMove1143)]⟩,
     ⟨(blockIndex 173), (blockIndex 241), mark173, mark241, template309, [
       (EN.Certificate.SharedKeys.v31005, maskMove568), (EN.Certificate.SharedKeys.v43964,
       maskMove1143)]⟩,
     ⟨(blockIndex 173), (blockIndex 242), mark173, mark242, template309, [
       (EN.Certificate.SharedKeys.v31006, maskMove568), (EN.Certificate.SharedKeys.v43936,
       maskMove1144)]⟩,
     ⟨(blockIndex 173), (blockIndex 243), mark173, mark243, template309, [
       (EN.Certificate.SharedKeys.v30986, maskMove568), (EN.Certificate.SharedKeys.v43926,
       maskMove1143)]⟩,
     ⟨(blockIndex 173), (blockIndex 244), mark173, mark244, template310, [
       (EN.Certificate.SharedKeys.v37897, maskMove570), (EN.Certificate.SharedKeys.v44020,
       maskMove1147)]⟩,
     ⟨(blockIndex 173), (blockIndex 245), mark173, mark245, template310, [
       (EN.Certificate.SharedKeys.v37898, maskMove570), (EN.Certificate.SharedKeys.v44021,
       maskMove1147)]⟩,
     ⟨(blockIndex 173), (blockIndex 246), mark173, mark246, template310, [
       (EN.Certificate.SharedKeys.v37900, maskMove570), (EN.Certificate.SharedKeys.v44022,
       maskMove1147)]⟩,
     ⟨(blockIndex 173), (blockIndex 247), mark173, mark247, template310, [
       (EN.Certificate.SharedKeys.v37876, maskMove570), (EN.Certificate.SharedKeys.v44011,
       maskMove1147)]⟩,
     ⟨(blockIndex 173), (blockIndex 248), mark173, mark248, template310, [
       (EN.Certificate.SharedKeys.v37899, maskMove570), (EN.Certificate.SharedKeys.v43987,
       maskMove1147)]⟩,
     ⟨(blockIndex 173), (blockIndex 249), mark173, mark249, template310, [
       (EN.Certificate.SharedKeys.v37901, maskMove570), (EN.Certificate.SharedKeys.v44023,
       maskMove1147)]⟩,
     ⟨(blockIndex 173), (blockIndex 250), mark173, mark250, template310, [
       (EN.Certificate.SharedKeys.v37903, maskMove570), (EN.Certificate.SharedKeys.v44024,
       maskMove1147)]⟩,
     ⟨(blockIndex 173), (blockIndex 251), mark173, mark251, template310, [
       (EN.Certificate.SharedKeys.v37902, maskMove570), (EN.Certificate.SharedKeys.v43996,
       maskMove1147)]⟩,
     ⟨(blockIndex 173), (blockIndex 252), mark173, mark252, template310, [
       (EN.Certificate.SharedKeys.v37905, maskMove570), (EN.Certificate.SharedKeys.v44025,
       maskMove1147)]⟩,
     ⟨(blockIndex 173), (blockIndex 253), mark173, mark253, template310, [
       (EN.Certificate.SharedKeys.v37904, maskMove570), (EN.Certificate.SharedKeys.v43997,
       maskMove1148)]⟩,
     ⟨(blockIndex 173), (blockIndex 254), mark173, mark254, template310, [
       (EN.Certificate.SharedKeys.v37884, maskMove570), (EN.Certificate.SharedKeys.v43978,
       maskMove1147)]⟩,
     ⟨(blockIndex 173), (blockIndex 295), mark173, mark295, template311, [
       (EN.Certificate.SharedKeys.v31016, maskMove610), (EN.Certificate.SharedKeys.v43965,
       maskMove1202)]⟩,
     ⟨(blockIndex 173), (blockIndex 296), mark173, mark296, template311, [
       (EN.Certificate.SharedKeys.v31007, maskMove610), (EN.Certificate.SharedKeys.v43961,
       maskMove1202)]⟩,
     ⟨(blockIndex 173), (blockIndex 298), mark173, mark298, template311, [
       (EN.Certificate.SharedKeys.v30982, maskMove610), (EN.Certificate.SharedKeys.v43951,
       maskMove1202)]⟩,
     ⟨(blockIndex 173), (blockIndex 299), mark173, mark299, template311, [
       (EN.Certificate.SharedKeys.v31012, maskMove610), (EN.Certificate.SharedKeys.v43967,
       maskMove1202)]⟩,
     ⟨(blockIndex 173), (blockIndex 301), mark173, mark301, template311, [
       (EN.Certificate.SharedKeys.v31000, maskMove610), (EN.Certificate.SharedKeys.v43966,
       maskMove1202)]⟩] (by checked_rfl)

end Representatives8672

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives8704


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part014

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0009

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 173), (blockIndex 302), mark173, mark302, template311, [
      (EN.Certificate.SharedKeys.v31015, maskMove610), (EN.Certificate.SharedKeys.v43937,
      maskMove1202)]⟩,
     ⟨(blockIndex 173), (blockIndex 304), mark173, mark304, template311, [
       (EN.Certificate.SharedKeys.v30989, maskMove610), (EN.Certificate.SharedKeys.v43927,
       maskMove1202)]⟩,
     ⟨(blockIndex 173), (blockIndex 305), mark173, mark305, template312, [
       (EN.Certificate.SharedKeys.v37911, maskMove612), (EN.Certificate.SharedKeys.v44026,
       maskMove1204)]⟩,
     ⟨(blockIndex 173), (blockIndex 306), mark173, mark306, template312, [
       (EN.Certificate.SharedKeys.v37900, maskMove612), (EN.Certificate.SharedKeys.v44022,
       maskMove1204)]⟩,
     ⟨(blockIndex 173), (blockIndex 308), mark173, mark308, template312, [
       (EN.Certificate.SharedKeys.v37878, maskMove612), (EN.Certificate.SharedKeys.v44012,
       maskMove1204)]⟩,
     ⟨(blockIndex 173), (blockIndex 309), mark173, mark309, template312, [
       (EN.Certificate.SharedKeys.v37907, maskMove612), (EN.Certificate.SharedKeys.v43988,
       maskMove1204)]⟩,
     ⟨(blockIndex 173), (blockIndex 310), mark173, mark310, template312, [
       (EN.Certificate.SharedKeys.v37914, maskMove612), (EN.Certificate.SharedKeys.v44028,
       maskMove1204)]⟩,
     ⟨(blockIndex 173), (blockIndex 312), mark173, mark312, template312, [
       (EN.Certificate.SharedKeys.v37912, maskMove612), (EN.Certificate.SharedKeys.v44027,
       maskMove1204)]⟩,
     ⟨(blockIndex 173), (blockIndex 313), mark173, mark313, template312, [
       (EN.Certificate.SharedKeys.v37913, maskMove612), (EN.Certificate.SharedKeys.v43998,
       maskMove1204)]⟩,
     ⟨(blockIndex 173), (blockIndex 315), mark173, mark315, template312, [
       (EN.Certificate.SharedKeys.v37886, maskMove612), (EN.Certificate.SharedKeys.v43979,
       maskMove1204)]⟩,
     ⟨(blockIndex 173), (blockIndex 316), mark173, mark316, template313, [
       (EN.Certificate.SharedKeys.v38023, maskMove623), (EN.Certificate.SharedKeys.v44078,
       maskMove1215)]⟩,
     ⟨(blockIndex 173), (blockIndex 317), mark173, mark317, template313, [
       (EN.Certificate.SharedKeys.v38025, maskMove623), (EN.Certificate.SharedKeys.v44079,
       maskMove1215)]⟩,
     ⟨(blockIndex 173), (blockIndex 319), mark173, mark319, template313, [
       (EN.Certificate.SharedKeys.v38014, maskMove623), (EN.Certificate.SharedKeys.v44073,
       maskMove1215)]⟩,
     ⟨(blockIndex 173), (blockIndex 320), mark173, mark320, template313, [
       (EN.Certificate.SharedKeys.v38021, maskMove623), (EN.Certificate.SharedKeys.v44080,
       maskMove1215)]⟩,
     ⟨(blockIndex 173), (blockIndex 322), mark173, mark322, template313, [
       (EN.Certificate.SharedKeys.v38024, maskMove623), (EN.Certificate.SharedKeys.v44062,
       maskMove1215)]⟩,
     ⟨(blockIndex 173), (blockIndex 323), mark173, mark323, template313, [
       (EN.Certificate.SharedKeys.v38022, maskMove624), (EN.Certificate.SharedKeys.v44081,
       maskMove1215)]⟩,
     ⟨(blockIndex 173), (blockIndex 324), mark173, mark324, template313, [
       (EN.Certificate.SharedKeys.v38026, maskMove623), (EN.Certificate.SharedKeys.v44063,
       maskMove1216)]⟩,
     ⟨(blockIndex 173), (blockIndex 326), mark173, mark326, template313, [
       (EN.Certificate.SharedKeys.v38015, maskMove625), (EN.Certificate.SharedKeys.v44055,
       maskMove1215)]⟩,
     ⟨(blockIndex 173), (blockIndex 327), mark173, mark327, template314, [
       (EN.Certificate.SharedKeys.v43672, maskMove628), (EN.Certificate.SharedKeys.v44142,
       maskMove1223)]⟩,
     ⟨(blockIndex 173), (blockIndex 328), mark173, mark328, template314, [
       (EN.Certificate.SharedKeys.v43673, maskMove628), (EN.Certificate.SharedKeys.v44143,
       maskMove1223)]⟩,
     ⟨(blockIndex 173), (blockIndex 330), mark173, mark330, template314, [
       (EN.Certificate.SharedKeys.v43662, maskMove628), (EN.Certificate.SharedKeys.v44137,
       maskMove1223)]⟩,
     ⟨(blockIndex 173), (blockIndex 331), mark173, mark331, template314, [
       (EN.Certificate.SharedKeys.v43670, maskMove628), (EN.Certificate.SharedKeys.v44119,
       maskMove1223)]⟩,
     ⟨(blockIndex 173), (blockIndex 332), mark173, mark332, template314, [
       (EN.Certificate.SharedKeys.v43676, maskMove628), (EN.Certificate.SharedKeys.v44144,
       maskMove1223)]⟩,
     ⟨(blockIndex 173), (blockIndex 334), mark173, mark334, template314, [
       (EN.Certificate.SharedKeys.v43674, maskMove628), (EN.Certificate.SharedKeys.v44126,
       maskMove1223)]⟩,
     ⟨(blockIndex 173), (blockIndex 335), mark173, mark335, template314, [
       (EN.Certificate.SharedKeys.v43677, maskMove628), (EN.Certificate.SharedKeys.v44145,
       maskMove1223)]⟩,
     ⟨(blockIndex 173), (blockIndex 336), mark173, mark336, template314, [
       (EN.Certificate.SharedKeys.v43675, maskMove628), (EN.Certificate.SharedKeys.v44127,
       maskMove1224)]⟩,
     ⟨(blockIndex 173), (blockIndex 338), mark173, mark338, template314, [
       (EN.Certificate.SharedKeys.v43663, maskMove630), (EN.Certificate.SharedKeys.v44112,
       maskMove1223)]⟩,
     ⟨(blockIndex 178), (blockIndex 178), mark178, mark178, template289, [
       (EN.Certificate.SharedKeys.v02363, maskMove0)]⟩,
     ⟨(blockIndex 178), (blockIndex 179), mark178, mark179, template290, [
       (EN.Certificate.SharedKeys.v11947, maskMove74)]⟩,
     ⟨(blockIndex 178), (blockIndex 180), mark178, mark180, template289, [
       (EN.Certificate.SharedKeys.v02374, maskMove0)]⟩,
     ⟨(blockIndex 178), (blockIndex 181), mark178, mark181, template290, [
       (EN.Certificate.SharedKeys.v11964, maskMove74)]⟩,
     ⟨(blockIndex 178), (blockIndex 186), mark178, mark186, template290, [
       (EN.Certificate.SharedKeys.v11952, maskMove74)]⟩] (by checked_rfl)

end Representatives8704

namespace Representatives8736


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0009

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 178), (blockIndex 187), mark178, mark187, template291, [
      (EN.Certificate.SharedKeys.v12454, maskMove79)]⟩,
     ⟨(blockIndex 178), (blockIndex 190), mark178, mark190, template291, [
       (EN.Certificate.SharedKeys.v12448, maskMove79)]⟩,
     ⟨(blockIndex 178), (blockIndex 191), mark178, mark191, template291, [
       (EN.Certificate.SharedKeys.v12457, maskMove80)]⟩,
     ⟨(blockIndex 178), (blockIndex 192), mark178, mark192, template291, [
       (EN.Certificate.SharedKeys.v12469, maskMove79)]⟩,
     ⟨(blockIndex 178), (blockIndex 195), mark178, mark195, template291, [
       (EN.Certificate.SharedKeys.v12463, maskMove79)]⟩,
     ⟨(blockIndex 178), (blockIndex 196), mark178, mark196, template292, [
       (EN.Certificate.SharedKeys.v13042, maskMove89)]⟩,
     ⟨(blockIndex 178), (blockIndex 197), mark178, mark197, template292, [
       (EN.Certificate.SharedKeys.v13069, maskMove89)]⟩,
     ⟨(blockIndex 178), (blockIndex 199), mark178, mark199, template292, [
       (EN.Certificate.SharedKeys.v13106, maskMove89)]⟩,
     ⟨(blockIndex 178), (blockIndex 200), mark178, mark200, template292, [
       (EN.Certificate.SharedKeys.v13080, maskMove91)]⟩,
     ⟨(blockIndex 178), (blockIndex 202), mark178, mark202, template292, [
       (EN.Certificate.SharedKeys.v13112, maskMove89)]⟩,
     ⟨(blockIndex 178), (blockIndex 203), mark178, mark203, template292, [
       (EN.Certificate.SharedKeys.v13122, maskMove89)]⟩,
     ⟨(blockIndex 178), (blockIndex 204), mark178, mark204, template292, [
       (EN.Certificate.SharedKeys.v13116, maskMove89)]⟩,
     ⟨(blockIndex 178), (blockIndex 205), mark178, mark205, template293, [
       (EN.Certificate.SharedKeys.v13203, maskMove92)]⟩,
     ⟨(blockIndex 178), (blockIndex 206), mark178, mark206, template293, [
       (EN.Certificate.SharedKeys.v13247, maskMove92)]⟩,
     ⟨(blockIndex 178), (blockIndex 208), mark178, mark208, template293, [
       (EN.Certificate.SharedKeys.v13289, maskMove92)]⟩,
     ⟨(blockIndex 178), (blockIndex 209), mark178, mark209, template293, [
       (EN.Certificate.SharedKeys.v13159, maskMove92)]⟩,
     ⟨(blockIndex 178), (blockIndex 210), mark178, mark210, template293, [
       (EN.Certificate.SharedKeys.v13307, maskMove92)]⟩,
     ⟨(blockIndex 178), (blockIndex 212), mark178, mark212, template293, [
       (EN.Certificate.SharedKeys.v13295, maskMove92)]⟩,
     ⟨(blockIndex 178), (blockIndex 213), mark178, mark213, template293, [
       (EN.Certificate.SharedKeys.v13314, maskMove92)]⟩,
     ⟨(blockIndex 178), (blockIndex 214), mark178, mark214, template293, [
       (EN.Certificate.SharedKeys.v13301, maskMove92)]⟩,
     ⟨(blockIndex 178), (blockIndex 234), mark178, mark234, template296, [
       (EN.Certificate.SharedKeys.v13847, maskMove100)]⟩,
     ⟨(blockIndex 178), (blockIndex 236), mark178, mark236, template296, [
       (EN.Certificate.SharedKeys.v13902, maskMove100)]⟩,
     ⟨(blockIndex 178), (blockIndex 237), mark178, mark237, template296, [
       (EN.Certificate.SharedKeys.v13934, maskMove100)]⟩,
     ⟨(blockIndex 178), (blockIndex 238), mark178, mark238, template296, [
       (EN.Certificate.SharedKeys.v13953, maskMove100)]⟩,
     ⟨(blockIndex 178), (blockIndex 239), mark178, mark239, template296, [
       (EN.Certificate.SharedKeys.v13959, maskMove100)]⟩,
     ⟨(blockIndex 178), (blockIndex 240), mark178, mark240, template296, [
       (EN.Certificate.SharedKeys.v13940, maskMove100)]⟩,
     ⟨(blockIndex 178), (blockIndex 243), mark178, mark243, template296, [
       (EN.Certificate.SharedKeys.v13947, maskMove100)]⟩,
     ⟨(blockIndex 178), (blockIndex 244), mark178, mark244, template297, [
       (EN.Certificate.SharedKeys.v14123, maskMove102)]⟩,
     ⟨(blockIndex 178), (blockIndex 246), mark178, mark246, template297, [
       (EN.Certificate.SharedKeys.v14178, maskMove102)]⟩,
     ⟨(blockIndex 178), (blockIndex 247), mark178, mark247, template297, [
       (EN.Certificate.SharedKeys.v14210, maskMove102)]⟩,
     ⟨(blockIndex 178), (blockIndex 248), mark178, mark248, template297, [
       (EN.Certificate.SharedKeys.v14071, maskMove102)]⟩,
     ⟨(blockIndex 178), (blockIndex 249), mark178, mark249, template297, [
       (EN.Certificate.SharedKeys.v14229, maskMove102)]⟩] (by checked_rfl)

end Representatives8736

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives8768


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part014

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0009

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 178), (blockIndex 250), mark178, mark250, template297, [
      (EN.Certificate.SharedKeys.v14235, maskMove102)]⟩,
     ⟨(blockIndex 178), (blockIndex 251), mark178, mark251, template297, [
       (EN.Certificate.SharedKeys.v14216, maskMove102)]⟩,
     ⟨(blockIndex 178), (blockIndex 254), mark178, mark254, template297, [
       (EN.Certificate.SharedKeys.v14223, maskMove102)]⟩,
     ⟨(blockIndex 178), (blockIndex 316), mark178, mark316, template300, [
       (EN.Certificate.SharedKeys.v14340, maskMove118)]⟩,
     ⟨(blockIndex 178), (blockIndex 319), mark178, mark319, template300, [
       (EN.Certificate.SharedKeys.v14375, maskMove118)]⟩,
     ⟨(blockIndex 178), (blockIndex 320), mark178, mark320, template300, [
       (EN.Certificate.SharedKeys.v14384, maskMove118)]⟩,
     ⟨(blockIndex 178), (blockIndex 322), mark178, mark322, template300, [
       (EN.Certificate.SharedKeys.v14356, maskMove123)]⟩,
     ⟨(blockIndex 178), (blockIndex 326), mark178, mark326, template300, [
       (EN.Certificate.SharedKeys.v14380, maskMove118)]⟩,
     ⟨(blockIndex 178), (blockIndex 327), mark178, mark327, template301, [
       (EN.Certificate.SharedKeys.v14432, maskMove128)]⟩,
     ⟨(blockIndex 178), (blockIndex 330), mark178, mark330, template301, [
       (EN.Certificate.SharedKeys.v14467, maskMove128)]⟩,
     ⟨(blockIndex 178), (blockIndex 331), mark178, mark331, template301, [
       (EN.Certificate.SharedKeys.v14410, maskMove128)]⟩,
     ⟨(blockIndex 178), (blockIndex 332), mark178, mark332, template301, [
       (EN.Certificate.SharedKeys.v14476, maskMove128)]⟩,
     ⟨(blockIndex 178), (blockIndex 334), mark178, mark334, template301, [
       (EN.Certificate.SharedKeys.v14448, maskMove133)]⟩,
     ⟨(blockIndex 178), (blockIndex 338), mark178, mark338, template301, [
       (EN.Certificate.SharedKeys.v14472, maskMove128)]⟩,
     ⟨(blockIndex 179), (blockIndex 179), mark179, mark179, template302, [
       (EN.Certificate.SharedKeys.v21558, maskMove538), (EN.Certificate.SharedKeys.v43736,
       maskMove1093)]⟩,
     ⟨(blockIndex 179), (blockIndex 180), mark179, mark180, template303, [
       (EN.Certificate.SharedKeys.v11964, maskMove74)]⟩,
     ⟨(blockIndex 179), (blockIndex 181), mark179, mark181, template302, [
       (EN.Certificate.SharedKeys.v21561, maskMove538), (EN.Certificate.SharedKeys.v43739,
       maskMove1093)]⟩,
     ⟨(blockIndex 179), (blockIndex 186), mark179, mark186, template302, [
       (EN.Certificate.SharedKeys.v21559, maskMove539), (EN.Certificate.SharedKeys.v43731,
       maskMove1094)]⟩,
     ⟨(blockIndex 179), (blockIndex 187), mark179, mark187, template304, [
       (EN.Certificate.SharedKeys.v23220, maskMove540), (EN.Certificate.SharedKeys.v43822,
       maskMove1095)]⟩,
     ⟨(blockIndex 179), (blockIndex 190), mark179, mark190, template304, [
       (EN.Certificate.SharedKeys.v23217, maskMove540), (EN.Certificate.SharedKeys.v43818,
       maskMove1095)]⟩,
     ⟨(blockIndex 179), (blockIndex 191), mark179, mark191, template304, [
       (EN.Certificate.SharedKeys.v23221, maskMove540), (EN.Certificate.SharedKeys.v43820,
       maskMove1095)]⟩,
     ⟨(blockIndex 179), (blockIndex 192), mark179, mark192, template304, [
       (EN.Certificate.SharedKeys.v23222, maskMove540), (EN.Certificate.SharedKeys.v43823,
       maskMove1095)]⟩,
     ⟨(blockIndex 179), (blockIndex 195), mark179, mark195, template304, [
       (EN.Certificate.SharedKeys.v23218, maskMove540), (EN.Certificate.SharedKeys.v43814,
       maskMove1095)]⟩,
     ⟨(blockIndex 179), (blockIndex 196), mark179, mark196, template305, [
       (EN.Certificate.SharedKeys.v23244, maskMove544), (EN.Certificate.SharedKeys.v43844,
       maskMove1106)]⟩,
     ⟨(blockIndex 179), (blockIndex 197), mark179, mark197, template305, [
       (EN.Certificate.SharedKeys.v23247, maskMove544), (EN.Certificate.SharedKeys.v43846,
       maskMove1106)]⟩,
     ⟨(blockIndex 179), (blockIndex 199), mark179, mark199, template305, [
       (EN.Certificate.SharedKeys.v23241, maskMove544), (EN.Certificate.SharedKeys.v43840,
       maskMove1106)]⟩,
     ⟨(blockIndex 179), (blockIndex 200), mark179, mark200, template305, [
       (EN.Certificate.SharedKeys.v23245, maskMove544), (EN.Certificate.SharedKeys.v43845,
       maskMove1106)]⟩,
     ⟨(blockIndex 179), (blockIndex 202), mark179, mark202, template305, [
       (EN.Certificate.SharedKeys.v23246, maskMove544), (EN.Certificate.SharedKeys.v43842,
       maskMove1106)]⟩,
     ⟨(blockIndex 179), (blockIndex 203), mark179, mark203, template305, [
       (EN.Certificate.SharedKeys.v23248, maskMove544), (EN.Certificate.SharedKeys.v43847,
       maskMove1106)]⟩,
     ⟨(blockIndex 179), (blockIndex 204), mark179, mark204, template305, [
       (EN.Certificate.SharedKeys.v23242, maskMove544), (EN.Certificate.SharedKeys.v43835,
       maskMove1106)]⟩,
     ⟨(blockIndex 179), (blockIndex 205), mark179, mark205, template306, [
       (EN.Certificate.SharedKeys.v30894, maskMove547), (EN.Certificate.SharedKeys.v43899,
       maskMove1110)]⟩,
     ⟨(blockIndex 179), (blockIndex 206), mark179, mark206, template306, [
       (EN.Certificate.SharedKeys.v30895, maskMove547), (EN.Certificate.SharedKeys.v43900,
       maskMove1110)]⟩] (by checked_rfl)

end Representatives8768

namespace Representatives8800


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part014

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0009

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 179), (blockIndex 208), mark179, mark208, template306, [
      (EN.Certificate.SharedKeys.v30891, maskMove547), (EN.Certificate.SharedKeys.v43897,
      maskMove1110)]⟩,
     ⟨(blockIndex 179), (blockIndex 209), mark179, mark209, template306, [
       (EN.Certificate.SharedKeys.v30896, maskMove547), (EN.Certificate.SharedKeys.v43876,
       maskMove1110)]⟩,
     ⟨(blockIndex 179), (blockIndex 210), mark179, mark210, template306, [
       (EN.Certificate.SharedKeys.v30897, maskMove547), (EN.Certificate.SharedKeys.v43901,
       maskMove1110)]⟩,
     ⟨(blockIndex 179), (blockIndex 212), mark179, mark212, template306, [
       (EN.Certificate.SharedKeys.v30898, maskMove547), (EN.Certificate.SharedKeys.v43884,
       maskMove1110)]⟩,
     ⟨(blockIndex 179), (blockIndex 213), mark179, mark213, template306, [
       (EN.Certificate.SharedKeys.v30899, maskMove547), (EN.Certificate.SharedKeys.v43902,
       maskMove1110)]⟩,
     ⟨(blockIndex 179), (blockIndex 214), mark179, mark214, template306, [
       (EN.Certificate.SharedKeys.v30892, maskMove547), (EN.Certificate.SharedKeys.v43867,
       maskMove1110)]⟩,
     ⟨(blockIndex 179), (blockIndex 234), mark179, mark234, template309, [
       (EN.Certificate.SharedKeys.v30979, maskMove568), (EN.Certificate.SharedKeys.v43950,
       maskMove1143)]⟩,
     ⟨(blockIndex 179), (blockIndex 236), mark179, mark236, template309, [
       (EN.Certificate.SharedKeys.v30982, maskMove568), (EN.Certificate.SharedKeys.v43951,
       maskMove1143)]⟩,
     ⟨(blockIndex 179), (blockIndex 237), mark179, mark237, template309, [
       (EN.Certificate.SharedKeys.v30975, maskMove568), (EN.Certificate.SharedKeys.v43948,
       maskMove1143)]⟩,
     ⟨(blockIndex 179), (blockIndex 238), mark179, mark238, template309, [
       (EN.Certificate.SharedKeys.v30978, maskMove568), (EN.Certificate.SharedKeys.v43952,
       maskMove1143)]⟩,
     ⟨(blockIndex 179), (blockIndex 239), mark179, mark239, template309, [
       (EN.Certificate.SharedKeys.v30980, maskMove568), (EN.Certificate.SharedKeys.v43953,
       maskMove1143)]⟩,
     ⟨(blockIndex 179), (blockIndex 240), mark179, mark240, template309, [
       (EN.Certificate.SharedKeys.v30981, maskMove568), (EN.Certificate.SharedKeys.v43933,
       maskMove1143)]⟩,
     ⟨(blockIndex 179), (blockIndex 243), mark179, mark243, template309, [
       (EN.Certificate.SharedKeys.v30976, maskMove568), (EN.Certificate.SharedKeys.v43924,
       maskMove1143)]⟩,
     ⟨(blockIndex 179), (blockIndex 244), mark179, mark244, template310, [
       (EN.Certificate.SharedKeys.v37876, maskMove570), (EN.Certificate.SharedKeys.v44011,
       maskMove1147)]⟩,
     ⟨(blockIndex 179), (blockIndex 246), mark179, mark246, template310, [
       (EN.Certificate.SharedKeys.v37878, maskMove570), (EN.Certificate.SharedKeys.v44012,
       maskMove1147)]⟩,
     ⟨(blockIndex 179), (blockIndex 247), mark179, mark247, template310, [
       (EN.Certificate.SharedKeys.v37873, maskMove570), (EN.Certificate.SharedKeys.v44009,
       maskMove1147)]⟩,
     ⟨(blockIndex 179), (blockIndex 248), mark179, mark248, template310, [
       (EN.Certificate.SharedKeys.v37877, maskMove570), (EN.Certificate.SharedKeys.v43985,
       maskMove1147)]⟩,
     ⟨(blockIndex 179), (blockIndex 249), mark179, mark249, template310, [
       (EN.Certificate.SharedKeys.v37879, maskMove570), (EN.Certificate.SharedKeys.v44013,
       maskMove1147)]⟩,
     ⟨(blockIndex 179), (blockIndex 250), mark179, mark250, template310, [
       (EN.Certificate.SharedKeys.v37881, maskMove570), (EN.Certificate.SharedKeys.v44014,
       maskMove1147)]⟩,
     ⟨(blockIndex 179), (blockIndex 251), mark179, mark251, template310, [
       (EN.Certificate.SharedKeys.v37880, maskMove570), (EN.Certificate.SharedKeys.v43994,
       maskMove1147)]⟩,
     ⟨(blockIndex 179), (blockIndex 254), mark179, mark254, template310, [
       (EN.Certificate.SharedKeys.v37874, maskMove570), (EN.Certificate.SharedKeys.v43976,
       maskMove1147)]⟩,
     ⟨(blockIndex 179), (blockIndex 316), mark179, mark316, template313, [
       (EN.Certificate.SharedKeys.v38014, maskMove623), (EN.Certificate.SharedKeys.v44073,
       maskMove1215)]⟩,
     ⟨(blockIndex 179), (blockIndex 319), mark179, mark319, template313, [
       (EN.Certificate.SharedKeys.v38010, maskMove623), (EN.Certificate.SharedKeys.v44071,
       maskMove1215)]⟩,
     ⟨(blockIndex 179), (blockIndex 320), mark179, mark320, template313, [
       (EN.Certificate.SharedKeys.v38013, maskMove623), (EN.Certificate.SharedKeys.v44074,
       maskMove1215)]⟩,
     ⟨(blockIndex 179), (blockIndex 322), mark179, mark322, template313, [
       (EN.Certificate.SharedKeys.v38015, maskMove623), (EN.Certificate.SharedKeys.v44060,
       maskMove1215)]⟩,
     ⟨(blockIndex 179), (blockIndex 326), mark179, mark326, template313, [
       (EN.Certificate.SharedKeys.v38011, maskMove623), (EN.Certificate.SharedKeys.v44053,
       maskMove1215)]⟩,
     ⟨(blockIndex 179), (blockIndex 327), mark179, mark327, template314, [
       (EN.Certificate.SharedKeys.v43662, maskMove628), (EN.Certificate.SharedKeys.v44137,
       maskMove1223)]⟩,
     ⟨(blockIndex 179), (blockIndex 330), mark179, mark330, template314, [
       (EN.Certificate.SharedKeys.v43658, maskMove628), (EN.Certificate.SharedKeys.v44135,
       maskMove1223)]⟩,
     ⟨(blockIndex 179), (blockIndex 331), mark179, mark331, template314, [
       (EN.Certificate.SharedKeys.v43661, maskMove628), (EN.Certificate.SharedKeys.v44117,
       maskMove1223)]⟩,
     ⟨(blockIndex 179), (blockIndex 332), mark179, mark332, template314, [
       (EN.Certificate.SharedKeys.v43664, maskMove628), (EN.Certificate.SharedKeys.v44138,
       maskMove1223)]⟩,
     ⟨(blockIndex 179), (blockIndex 334), mark179, mark334, template314, [
       (EN.Certificate.SharedKeys.v43663, maskMove628), (EN.Certificate.SharedKeys.v44124,
       maskMove1223)]⟩,
     ⟨(blockIndex 179), (blockIndex 338), mark179, mark338, template314, [
       (EN.Certificate.SharedKeys.v43659, maskMove628), (EN.Certificate.SharedKeys.v44110,
       maskMove1223)]⟩] (by checked_rfl)

end Representatives8800

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives8832


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0009

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 180), (blockIndex 180), mark180, mark180, template289, [
      (EN.Certificate.SharedKeys.v02390, maskMove0)]⟩,
     ⟨(blockIndex 180), (blockIndex 181), mark180, mark181, template290, [
       (EN.Certificate.SharedKeys.v12012, maskMove74)]⟩,
     ⟨(blockIndex 180), (blockIndex 182), mark180, mark182, template289, [
       (EN.Certificate.SharedKeys.v02406, maskMove0)]⟩,
     ⟨(blockIndex 180), (blockIndex 183), mark180, mark183, template290, [
       (EN.Certificate.SharedKeys.v12018, maskMove74)]⟩,
     ⟨(blockIndex 180), (blockIndex 186), mark180, mark186, template290, [
       (EN.Certificate.SharedKeys.v11981, maskMove74)]⟩,
     ⟨(blockIndex 180), (blockIndex 187), mark180, mark187, template291, [
       (EN.Certificate.SharedKeys.v12487, maskMove80)]⟩,
     ⟨(blockIndex 180), (blockIndex 189), mark180, mark189, template291, [
       (EN.Certificate.SharedKeys.v12493, maskMove84)]⟩,
     ⟨(blockIndex 180), (blockIndex 190), mark180, mark190, template291, [
       (EN.Certificate.SharedKeys.v12469, maskMove79)]⟩,
     ⟨(blockIndex 180), (blockIndex 191), mark180, mark191, template291, [
       (EN.Certificate.SharedKeys.v12466, maskMove80)]⟩,
     ⟨(blockIndex 180), (blockIndex 192), mark180, mark192, template291, [
       (EN.Certificate.SharedKeys.v12507, maskMove80)]⟩,
     ⟨(blockIndex 180), (blockIndex 193), mark180, mark193, template291, [
       (EN.Certificate.SharedKeys.v12512, maskMove80)]⟩,
     ⟨(blockIndex 180), (blockIndex 195), mark180, mark195, template291, [
       (EN.Certificate.SharedKeys.v12502, maskMove80)]⟩,
     ⟨(blockIndex 180), (blockIndex 196), mark180, mark196, template292, [
       (EN.Certificate.SharedKeys.v13039, maskMove91)]⟩,
     ⟨(blockIndex 180), (blockIndex 197), mark180, mark197, template292, [
       (EN.Certificate.SharedKeys.v13090, maskMove89)]⟩,
     ⟨(blockIndex 180), (blockIndex 198), mark180, mark198, template292, [
       (EN.Certificate.SharedKeys.v13095, maskMove90)]⟩,
     ⟨(blockIndex 180), (blockIndex 199), mark180, mark199, template292, [
       (EN.Certificate.SharedKeys.v13080, maskMove91)]⟩,
     ⟨(blockIndex 180), (blockIndex 200), mark180, mark200, template292, [
       (EN.Certificate.SharedKeys.v13060, maskMove91)]⟩,
     ⟨(blockIndex 180), (blockIndex 201), mark180, mark201, template292, [
       (EN.Certificate.SharedKeys.v13066, maskMove91)]⟩,
     ⟨(blockIndex 180), (blockIndex 202), mark180, mark202, template292, [
       (EN.Certificate.SharedKeys.v13073, maskMove91)]⟩,
     ⟨(blockIndex 180), (blockIndex 203), mark180, mark203, template292, [
       (EN.Certificate.SharedKeys.v13103, maskMove91)]⟩,
     ⟨(blockIndex 180), (blockIndex 204), mark180, mark204, template292, [
       (EN.Certificate.SharedKeys.v13087, maskMove91)]⟩,
     ⟨(blockIndex 180), (blockIndex 205), mark180, mark205, template293, [
       (EN.Certificate.SharedKeys.v13221, maskMove92)]⟩,
     ⟨(blockIndex 180), (blockIndex 206), mark180, mark206, template293, [
       (EN.Certificate.SharedKeys.v13268, maskMove92)]⟩,
     ⟨(blockIndex 180), (blockIndex 207), mark180, mark207, template293, [
       (EN.Certificate.SharedKeys.v13275, maskMove93)]⟩,
     ⟨(blockIndex 180), (blockIndex 208), mark180, mark208, template293, [
       (EN.Certificate.SharedKeys.v13307, maskMove92)]⟩,
     ⟨(blockIndex 180), (blockIndex 209), mark180, mark209, template293, [
       (EN.Certificate.SharedKeys.v13177, maskMove92)]⟩,
     ⟨(blockIndex 180), (blockIndex 210), mark180, mark210, template293, [
       (EN.Certificate.SharedKeys.v13364, maskMove92)]⟩,
     ⟨(blockIndex 180), (blockIndex 211), mark180, mark211, template293, [
       (EN.Certificate.SharedKeys.v13371, maskMove92)]⟩,
     ⟨(blockIndex 180), (blockIndex 212), mark180, mark212, template293, [
       (EN.Certificate.SharedKeys.v13332, maskMove92)]⟩,
     ⟨(blockIndex 180), (blockIndex 213), mark180, mark213, template293, [
       (EN.Certificate.SharedKeys.v13377, maskMove92)]⟩,
     ⟨(blockIndex 180), (blockIndex 214), mark180, mark214, template293, [
       (EN.Certificate.SharedKeys.v13351, maskMove92)]⟩,
     ⟨(blockIndex 180), (blockIndex 234), mark180, mark234, template296, [
       (EN.Certificate.SharedKeys.v13875, maskMove100)]⟩] (by checked_rfl)

end Representatives8832

namespace Representatives8864


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0009

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 180), (blockIndex 236), mark180, mark236, template296, [
      (EN.Certificate.SharedKeys.v13921, maskMove100)]⟩,
     ⟨(blockIndex 180), (blockIndex 237), mark180, mark237, template296, [
       (EN.Certificate.SharedKeys.v13953, maskMove100)]⟩,
     ⟨(blockIndex 180), (blockIndex 238), mark180, mark238, template296, [
       (EN.Certificate.SharedKeys.v14026, maskMove100)]⟩,
     ⟨(blockIndex 180), (blockIndex 239), mark180, mark239, template296, [
       (EN.Certificate.SharedKeys.v14032, maskMove100)]⟩,
     ⟨(blockIndex 180), (blockIndex 240), mark180, mark240, template296, [
       (EN.Certificate.SharedKeys.v13986, maskMove100)]⟩,
     ⟨(blockIndex 180), (blockIndex 243), mark180, mark243, template296, [
       (EN.Certificate.SharedKeys.v14013, maskMove100)]⟩,
     ⟨(blockIndex 180), (blockIndex 244), mark180, mark244, template297, [
       (EN.Certificate.SharedKeys.v14151, maskMove102)]⟩,
     ⟨(blockIndex 180), (blockIndex 246), mark180, mark246, template297, [
       (EN.Certificate.SharedKeys.v14197, maskMove102)]⟩,
     ⟨(blockIndex 180), (blockIndex 247), mark180, mark247, template297, [
       (EN.Certificate.SharedKeys.v14229, maskMove102)]⟩,
     ⟨(blockIndex 180), (blockIndex 248), mark180, mark248, template297, [
       (EN.Certificate.SharedKeys.v14090, maskMove102)]⟩,
     ⟨(blockIndex 180), (blockIndex 249), mark180, mark249, template297, [
       (EN.Certificate.SharedKeys.v14302, maskMove102)]⟩,
     ⟨(blockIndex 180), (blockIndex 250), mark180, mark250, template297, [
       (EN.Certificate.SharedKeys.v14308, maskMove102)]⟩,
     ⟨(blockIndex 180), (blockIndex 251), mark180, mark251, template297, [
       (EN.Certificate.SharedKeys.v14262, maskMove102)]⟩,
     ⟨(blockIndex 180), (blockIndex 254), mark180, mark254, template297, [
       (EN.Certificate.SharedKeys.v14289, maskMove102)]⟩,
     ⟨(blockIndex 180), (blockIndex 255), mark180, mark255, template315, [
       (EN.Certificate.SharedKeys.v13099, maskMove104)]⟩,
     ⟨(blockIndex 180), (blockIndex 257), mark180, mark257, template315, [
       (EN.Certificate.SharedKeys.v13052, maskMove104)]⟩,
     ⟨(blockIndex 180), (blockIndex 258), mark180, mark258, template315, [
       (EN.Certificate.SharedKeys.v13122, maskMove104)]⟩,
     ⟨(blockIndex 180), (blockIndex 259), mark180, mark259, template315, [
       (EN.Certificate.SharedKeys.v13136, maskMove104)]⟩,
     ⟨(blockIndex 180), (blockIndex 260), mark180, mark260, template315, [
       (EN.Certificate.SharedKeys.v13103, maskMove106)]⟩,
     ⟨(blockIndex 180), (blockIndex 262), mark180, mark262, template315, [
       (EN.Certificate.SharedKeys.v13125, maskMove106)]⟩,
     ⟨(blockIndex 180), (blockIndex 263), mark180, mark263, template315, [
       (EN.Certificate.SharedKeys.v13132, maskMove104)]⟩,
     ⟨(blockIndex 180), (blockIndex 264), mark180, mark264, template316, [
       (EN.Certificate.SharedKeys.v13282, maskMove108)]⟩,
     ⟨(blockIndex 180), (blockIndex 266), mark180, mark266, template316, [
       (EN.Certificate.SharedKeys.v13228, maskMove108)]⟩,
     ⟨(blockIndex 180), (blockIndex 267), mark180, mark267, template316, [
       (EN.Certificate.SharedKeys.v13314, maskMove108)]⟩,
     ⟨(blockIndex 180), (blockIndex 268), mark180, mark268, template316, [
       (EN.Certificate.SharedKeys.v13184, maskMove108)]⟩,
     ⟨(blockIndex 180), (blockIndex 269), mark180, mark269, template316, [
       (EN.Certificate.SharedKeys.v13384, maskMove108)]⟩,
     ⟨(blockIndex 180), (blockIndex 270), mark180, mark270, template316, [
       (EN.Certificate.SharedKeys.v13377, maskMove108)]⟩,
     ⟨(blockIndex 180), (blockIndex 272), mark180, mark272, template316, [
       (EN.Certificate.SharedKeys.v13339, maskMove108)]⟩,
     ⟨(blockIndex 180), (blockIndex 273), mark180, mark273, template316, [
       (EN.Certificate.SharedKeys.v13358, maskMove108)]⟩,
     ⟨(blockIndex 180), (blockIndex 274), mark180, mark274, template317, [
       (EN.Certificate.SharedKeys.v13882, maskMove110)]⟩,
     ⟨(blockIndex 180), (blockIndex 275), mark180, mark275, template317, [
       (EN.Certificate.SharedKeys.v13927, maskMove110)]⟩,
     ⟨(blockIndex 180), (blockIndex 276), mark180, mark276, template317, [
       (EN.Certificate.SharedKeys.v13889, maskMove111)]⟩] (by checked_rfl)

end Representatives8864

end EN.Certificate.ReplayFlagActions.Block341
end
end
end

section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives8896


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0009

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 180), (blockIndex 277), mark180, mark277, template317, [
      (EN.Certificate.SharedKeys.v13959, maskMove110)]⟩,
     ⟨(blockIndex 180), (blockIndex 278), mark180, mark278, template317, [
       (EN.Certificate.SharedKeys.v14039, maskMove110)]⟩,
     ⟨(blockIndex 180), (blockIndex 279), mark180, mark279, template317, [
       (EN.Certificate.SharedKeys.v14032, maskMove110)]⟩,
     ⟨(blockIndex 180), (blockIndex 280), mark180, mark280, template317, [
       (EN.Certificate.SharedKeys.v13993, maskMove110)]⟩,
     ⟨(blockIndex 180), (blockIndex 281), mark180, mark281, template317, [
       (EN.Certificate.SharedKeys.v14046, maskMove110)]⟩,
     ⟨(blockIndex 180), (blockIndex 282), mark180, mark282, template317, [
       (EN.Certificate.SharedKeys.v14000, maskMove111)]⟩,
     ⟨(blockIndex 180), (blockIndex 283), mark180, mark283, template317, [
       (EN.Certificate.SharedKeys.v14019, maskMove110)]⟩,
     ⟨(blockIndex 180), (blockIndex 284), mark180, mark284, template318, [
       (EN.Certificate.SharedKeys.v14158, maskMove112)]⟩,
     ⟨(blockIndex 180), (blockIndex 285), mark180, mark285, template318, [
       (EN.Certificate.SharedKeys.v14203, maskMove112)]⟩,
     ⟨(blockIndex 180), (blockIndex 286), mark180, mark286, template318, [
       (EN.Certificate.SharedKeys.v14165, maskMove113)]⟩,
     ⟨(blockIndex 180), (blockIndex 287), mark180, mark287, template318, [
       (EN.Certificate.SharedKeys.v14235, maskMove112)]⟩,
     ⟨(blockIndex 180), (blockIndex 288), mark180, mark288, template318, [
       (EN.Certificate.SharedKeys.v14096, maskMove112)]⟩,
     ⟨(blockIndex 180), (blockIndex 289), mark180, mark289, template318, [
       (EN.Certificate.SharedKeys.v14315, maskMove112)]⟩,
     ⟨(blockIndex 180), (blockIndex 290), mark180, mark290, template318, [
       (EN.Certificate.SharedKeys.v14308, maskMove112)]⟩,
     ⟨(blockIndex 180), (blockIndex 291), mark180, mark291, template318, [
       (EN.Certificate.SharedKeys.v14269, maskMove112)]⟩,
     ⟨(blockIndex 180), (blockIndex 292), mark180, mark292, template318, [
       (EN.Certificate.SharedKeys.v14322, maskMove112)]⟩,
     ⟨(blockIndex 180), (blockIndex 293), mark180, mark293, template318, [
       (EN.Certificate.SharedKeys.v14276, maskMove113)]⟩,
     ⟨(blockIndex 180), (blockIndex 294), mark180, mark294, template318, [
       (EN.Certificate.SharedKeys.v14295, maskMove112)]⟩,
     ⟨(blockIndex 180), (blockIndex 316), mark180, mark316, template300, [
       (EN.Certificate.SharedKeys.v14362, maskMove118)]⟩,
     ⟨(blockIndex 180), (blockIndex 318), mark180, mark318, template300, [
       (EN.Certificate.SharedKeys.v14369, maskMove120)]⟩,
     ⟨(blockIndex 180), (blockIndex 319), mark180, mark319, template300, [
       (EN.Certificate.SharedKeys.v14384, maskMove118)]⟩,
     ⟨(blockIndex 180), (blockIndex 320), mark180, mark320, template300, [
       (EN.Certificate.SharedKeys.v14390, maskMove118)]⟩,
     ⟨(blockIndex 180), (blockIndex 321), mark180, mark321, template300, [
       (EN.Certificate.SharedKeys.v14395, maskMove118)]⟩,
     ⟨(blockIndex 180), (blockIndex 322), mark180, mark322, template300, [
       (EN.Certificate.SharedKeys.v14362, maskMove123)]⟩,
     ⟨(blockIndex 180), (blockIndex 325), mark180, mark325, template300, [
       (EN.Certificate.SharedKeys.v14369, maskMove125)]⟩,
     ⟨(blockIndex 180), (blockIndex 326), mark180, mark326, template300, [
       (EN.Certificate.SharedKeys.v14384, maskMove123)]⟩,
     ⟨(blockIndex 180), (blockIndex 327), mark180, mark327, template301, [
       (EN.Certificate.SharedKeys.v14454, maskMove128)]⟩,
     ⟨(blockIndex 180), (blockIndex 329), mark180, mark329, template301, [
       (EN.Certificate.SharedKeys.v14461, maskMove130)]⟩,
     ⟨(blockIndex 180), (blockIndex 330), mark180, mark330, template301, [
       (EN.Certificate.SharedKeys.v14476, maskMove128)]⟩,
     ⟨(blockIndex 180), (blockIndex 331), mark180, mark331, template301, [
       (EN.Certificate.SharedKeys.v14415, maskMove128)]⟩,
     ⟨(blockIndex 180), (blockIndex 332), mark180, mark332, template301, [
       (EN.Certificate.SharedKeys.v14482, maskMove128)]⟩,
     ⟨(blockIndex 180), (blockIndex 333), mark180, mark333, template301, [
       (EN.Certificate.SharedKeys.v14487, maskMove128)]⟩] (by checked_rfl)

end Representatives8896

namespace Representatives8928


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part014

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0009

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 180), (blockIndex 334), mark180, mark334, template301, [
      (EN.Certificate.SharedKeys.v14454, maskMove133)]⟩,
     ⟨(blockIndex 180), (blockIndex 337), mark180, mark337, template301, [
       (EN.Certificate.SharedKeys.v14461, maskMove135)]⟩,
     ⟨(blockIndex 180), (blockIndex 338), mark180, mark338, template301, [
       (EN.Certificate.SharedKeys.v14476, maskMove133)]⟩,
     ⟨(blockIndex 181), (blockIndex 181), mark181, mark181, template302, [
       (EN.Certificate.SharedKeys.v21570, maskMove538), (EN.Certificate.SharedKeys.v43747,
       maskMove1093)]⟩,
     ⟨(blockIndex 181), (blockIndex 183), mark181, mark183, template302, [
       (EN.Certificate.SharedKeys.v21571, maskMove538), (EN.Certificate.SharedKeys.v43748,
       maskMove1093)]⟩,
     ⟨(blockIndex 181), (blockIndex 186), mark181, mark186, template302, [
       (EN.Certificate.SharedKeys.v21565, maskMove539), (EN.Certificate.SharedKeys.v43735,
       maskMove1094)]⟩,
     ⟨(blockIndex 181), (blockIndex 187), mark181, mark187, template304, [
       (EN.Certificate.SharedKeys.v23235, maskMove540), (EN.Certificate.SharedKeys.v43830,
       maskMove1095)]⟩,
     ⟨(blockIndex 181), (blockIndex 189), mark181, mark189, template304, [
       (EN.Certificate.SharedKeys.v23236, maskMove541), (EN.Certificate.SharedKeys.v43831,
       maskMove1097)]⟩,
     ⟨(blockIndex 181), (blockIndex 190), mark181, mark190, template304, [
       (EN.Certificate.SharedKeys.v23222, maskMove540), (EN.Certificate.SharedKeys.v43823,
       maskMove1095)]⟩,
     ⟨(blockIndex 181), (blockIndex 191), mark181, mark191, template304, [
       (EN.Certificate.SharedKeys.v23238, maskMove540), (EN.Certificate.SharedKeys.v43823,
       maskMove1096)]⟩,
     ⟨(blockIndex 181), (blockIndex 192), mark181, mark192, template304, [
       (EN.Certificate.SharedKeys.v23239, maskMove540), (EN.Certificate.SharedKeys.v43832,
       maskMove1095)]⟩,
     ⟨(blockIndex 181), (blockIndex 193), mark181, mark193, template304, [
       (EN.Certificate.SharedKeys.v23240, maskMove540), (EN.Certificate.SharedKeys.v43833,
       maskMove1095)]⟩,
     ⟨(blockIndex 181), (blockIndex 195), mark181, mark195, template304, [
       (EN.Certificate.SharedKeys.v23227, maskMove540), (EN.Certificate.SharedKeys.v43817,
       maskMove1095)]⟩,
     ⟨(blockIndex 181), (blockIndex 196), mark181, mark196, template305, [
       (EN.Certificate.SharedKeys.v23263, maskMove544), (EN.Certificate.SharedKeys.v43855,
       maskMove1106)]⟩,
     ⟨(blockIndex 181), (blockIndex 197), mark181, mark197, template305, [
       (EN.Certificate.SharedKeys.v23270, maskMove544), (EN.Certificate.SharedKeys.v43859,
       maskMove1106)]⟩,
     ⟨(blockIndex 181), (blockIndex 198), mark181, mark198, template305, [
       (EN.Certificate.SharedKeys.v23271, maskMove544), (EN.Certificate.SharedKeys.v43860,
       maskMove1106)]⟩,
     ⟨(blockIndex 181), (blockIndex 199), mark181, mark199, template305, [
       (EN.Certificate.SharedKeys.v23245, maskMove544), (EN.Certificate.SharedKeys.v43845,
       maskMove1106)]⟩,
     ⟨(blockIndex 181), (blockIndex 200), mark181, mark200, template305, [
       (EN.Certificate.SharedKeys.v23267, maskMove544), (EN.Certificate.SharedKeys.v43857,
       maskMove1106)]⟩,
     ⟨(blockIndex 181), (blockIndex 201), mark181, mark201, template305, [
       (EN.Certificate.SharedKeys.v23268, maskMove544), (EN.Certificate.SharedKeys.v43858,
       maskMove1106)]⟩,
     ⟨(blockIndex 181), (blockIndex 202), mark181, mark202, template305, [
       (EN.Certificate.SharedKeys.v23269, maskMove544), (EN.Certificate.SharedKeys.v43846,
       maskMove1105)]⟩,
     ⟨(blockIndex 181), (blockIndex 203), mark181, mark203, template305, [
       (EN.Certificate.SharedKeys.v23272, maskMove544), (EN.Certificate.SharedKeys.v43861,
       maskMove1106)]⟩,
     ⟨(blockIndex 181), (blockIndex 204), mark181, mark204, template305, [
       (EN.Certificate.SharedKeys.v23252, maskMove544), (EN.Certificate.SharedKeys.v43838,
       maskMove1106)]⟩,
     ⟨(blockIndex 181), (blockIndex 205), mark181, mark205, template306, [
       (EN.Certificate.SharedKeys.v30918, maskMove547), (EN.Certificate.SharedKeys.v43910,
       maskMove1110)]⟩,
     ⟨(blockIndex 181), (blockIndex 206), mark181, mark206, template306, [
       (EN.Certificate.SharedKeys.v30924, maskMove547), (EN.Certificate.SharedKeys.v43914,
       maskMove1110)]⟩,
     ⟨(blockIndex 181), (blockIndex 207), mark181, mark207, template306, [
       (EN.Certificate.SharedKeys.v30925, maskMove548), (EN.Certificate.SharedKeys.v43915,
       maskMove1111)]⟩,
     ⟨(blockIndex 181), (blockIndex 208), mark181, mark208, template306, [
       (EN.Certificate.SharedKeys.v30897, maskMove547), (EN.Certificate.SharedKeys.v43901,
       maskMove1110)]⟩,
     ⟨(blockIndex 181), (blockIndex 209), mark181, mark209, template306, [
       (EN.Certificate.SharedKeys.v30929, maskMove547), (EN.Certificate.SharedKeys.v43880,
       maskMove1110)]⟩,
     ⟨(blockIndex 181), (blockIndex 210), mark181, mark210, template306, [
       (EN.Certificate.SharedKeys.v30932, maskMove547), (EN.Certificate.SharedKeys.v43917,
       maskMove1110)]⟩,
     ⟨(blockIndex 181), (blockIndex 211), mark181, mark211, template306, [
       (EN.Certificate.SharedKeys.v30933, maskMove547), (EN.Certificate.SharedKeys.v43918,
       maskMove1110)]⟩,
     ⟨(blockIndex 181), (blockIndex 212), mark181, mark212, template306, [
       (EN.Certificate.SharedKeys.v30934, maskMove547), (EN.Certificate.SharedKeys.v43888,
       maskMove1110)]⟩,
     ⟨(blockIndex 181), (blockIndex 213), mark181, mark213, template306, [
       (EN.Certificate.SharedKeys.v30935, maskMove547), (EN.Certificate.SharedKeys.v43919,
       maskMove1110)]⟩,
     ⟨(blockIndex 181), (blockIndex 214), mark181, mark214, template306, [
       (EN.Certificate.SharedKeys.v30905, maskMove547), (EN.Certificate.SharedKeys.v43871,
       maskMove1110)]⟩] (by checked_rfl)

end Representatives8928

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives8960


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0009

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0010

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 181), (blockIndex 234), mark181, mark234, template309, [
      (EN.Certificate.SharedKeys.v30997, maskMove568), (EN.Certificate.SharedKeys.v43962,
      maskMove1143)]⟩,
     ⟨(blockIndex 181), (blockIndex 236), mark181, mark236, template309, [
       (EN.Certificate.SharedKeys.v31000, maskMove568), (EN.Certificate.SharedKeys.v43966,
       maskMove1143)]⟩,
     ⟨(blockIndex 181), (blockIndex 237), mark181, mark237, template309, [
       (EN.Certificate.SharedKeys.v30978, maskMove568), (EN.Certificate.SharedKeys.v43952,
       maskMove1143)]⟩,
     ⟨(blockIndex 181), (blockIndex 238), mark181, mark238, template309, [
       (EN.Certificate.SharedKeys.v30996, maskMove568), (EN.Certificate.SharedKeys.v43968,
       maskMove1143)]⟩,
     ⟨(blockIndex 181), (blockIndex 239), mark181, mark239, template309, [
       (EN.Certificate.SharedKeys.v30998, maskMove568), (EN.Certificate.SharedKeys.v43969,
       maskMove1143)]⟩,
     ⟨(blockIndex 181), (blockIndex 240), mark181, mark240, template309, [
       (EN.Certificate.SharedKeys.v30999, maskMove568), (EN.Certificate.SharedKeys.v43938,
       maskMove1143)]⟩,
     ⟨(blockIndex 181), (blockIndex 243), mark181, mark243, template309, [
       (EN.Certificate.SharedKeys.v30985, maskMove568), (EN.Certificate.SharedKeys.v43928,
       maskMove1143)]⟩,
     ⟨(blockIndex 181), (blockIndex 244), mark181, mark244, template310, [
       (EN.Certificate.SharedKeys.v37901, maskMove570), (EN.Certificate.SharedKeys.v44023,
       maskMove1147)]⟩,
     ⟨(blockIndex 181), (blockIndex 246), mark181, mark246, template310, [
       (EN.Certificate.SharedKeys.v37912, maskMove570), (EN.Certificate.SharedKeys.v44027,
       maskMove1147)]⟩,
     ⟨(blockIndex 181), (blockIndex 247), mark181, mark247, template310, [
       (EN.Certificate.SharedKeys.v37879, maskMove570), (EN.Certificate.SharedKeys.v44013,
       maskMove1147)]⟩,
     ⟨(blockIndex 181), (blockIndex 248), mark181, mark248, template310, [
       (EN.Certificate.SharedKeys.v37908, maskMove570), (EN.Certificate.SharedKeys.v43989,
       maskMove1147)]⟩,
     ⟨(blockIndex 181), (blockIndex 249), mark181, mark249, template310, [
       (EN.Certificate.SharedKeys.v37915, maskMove570), (EN.Certificate.SharedKeys.v44029,
       maskMove1147)]⟩,
     ⟨(blockIndex 181), (blockIndex 250), mark181, mark250, template310, [
       (EN.Certificate.SharedKeys.v37917, maskMove570), (EN.Certificate.SharedKeys.v44030,
       maskMove1147)]⟩,
     ⟨(blockIndex 181), (blockIndex 251), mark181, mark251, template310, [
       (EN.Certificate.SharedKeys.v37916, maskMove570), (EN.Certificate.SharedKeys.v43999,
       maskMove1147)]⟩,
     ⟨(blockIndex 181), (blockIndex 254), mark181, mark254, template310, [
       (EN.Certificate.SharedKeys.v37887, maskMove570), (EN.Certificate.SharedKeys.v43980,
       maskMove1147)]⟩,
     ⟨(blockIndex 181), (blockIndex 255), mark181, mark255, template319, [
       (EN.Certificate.SharedKeys.v23278, maskMove583), (EN.Certificate.SharedKeys.v43861,
       maskMove1167)]⟩,
     ⟨(blockIndex 181), (blockIndex 257), mark181, mark257, template319, [
       (EN.Certificate.SharedKeys.v23266, maskMove583), (EN.Certificate.SharedKeys.v43856,
       maskMove1168)]⟩,
     ⟨(blockIndex 181), (blockIndex 258), mark181, mark258, template319, [
       (EN.Certificate.SharedKeys.v23248, maskMove583), (EN.Certificate.SharedKeys.v43847,
       maskMove1168)]⟩,
     ⟨(blockIndex 181), (blockIndex 259), mark181, mark259, template319, [
       (EN.Certificate.SharedKeys.v23279, maskMove583), (EN.Certificate.SharedKeys.v43862,
       maskMove1168)]⟩,
     ⟨(blockIndex 181), (blockIndex 260), mark181, mark260, template319, [
       (EN.Certificate.SharedKeys.v23272, maskMove583), (EN.Certificate.SharedKeys.v43861,
       maskMove1168)]⟩,
     ⟨(blockIndex 181), (blockIndex 262), mark181, mark262, template319, [
       (EN.Certificate.SharedKeys.v23275, maskMove583), (EN.Certificate.SharedKeys.v43847,
       maskMove1167)]⟩,
     ⟨(blockIndex 181), (blockIndex 263), mark181, mark263, template319, [
       (EN.Certificate.SharedKeys.v23255, maskMove583), (EN.Certificate.SharedKeys.v43839,
       maskMove1168)]⟩,
     ⟨(blockIndex 181), (blockIndex 264), mark181, mark264, template320, [
       (EN.Certificate.SharedKeys.v30927, maskMove585), (EN.Certificate.SharedKeys.v43916,
       maskMove1170)]⟩,
     ⟨(blockIndex 181), (blockIndex 266), mark181, mark266, template320, [
       (EN.Certificate.SharedKeys.v30920, maskMove585), (EN.Certificate.SharedKeys.v43911,
       maskMove1170)]⟩,
     ⟨(blockIndex 181), (blockIndex 267), mark181, mark267, template320, [
       (EN.Certificate.SharedKeys.v30899, maskMove585), (EN.Certificate.SharedKeys.v43902,
       maskMove1170)]⟩,
     ⟨(blockIndex 181), (blockIndex 268), mark181, mark268, template320, [
       (EN.Certificate.SharedKeys.v30931, maskMove585), (EN.Certificate.SharedKeys.v43881,
       maskMove1170)]⟩,
     ⟨(blockIndex 181), (blockIndex 269), mark181, mark269, template320, [
       (EN.Certificate.SharedKeys.v30938, maskMove585), (EN.Certificate.SharedKeys.v43920,
       maskMove1170)]⟩,
     ⟨(blockIndex 181), (blockIndex 270), mark181, mark270, template320, [
       (EN.Certificate.SharedKeys.v30935, maskMove585), (EN.Certificate.SharedKeys.v43919,
       maskMove1170)]⟩,
     ⟨(blockIndex 181), (blockIndex 272), mark181, mark272, template320, [
       (EN.Certificate.SharedKeys.v30937, maskMove585), (EN.Certificate.SharedKeys.v43889,
       maskMove1170)]⟩,
     ⟨(blockIndex 181), (blockIndex 273), mark181, mark273, template320, [
       (EN.Certificate.SharedKeys.v30907, maskMove585), (EN.Certificate.SharedKeys.v43872,
       maskMove1170)]⟩,
     ⟨(blockIndex 181), (blockIndex 274), mark181, mark274, template321, [
       (EN.Certificate.SharedKeys.v31002, maskMove592), (EN.Certificate.SharedKeys.v43963,
       maskMove1183)]⟩,
     ⟨(blockIndex 181), (blockIndex 275), mark181, mark275, template321, [
       (EN.Certificate.SharedKeys.v31012, maskMove592), (EN.Certificate.SharedKeys.v43967,
       maskMove1183)]⟩] (by checked_rfl)

end Representatives8960

namespace Representatives8992


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0009

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0010

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 181), (blockIndex 276), mark181, mark276, template321, [
      (EN.Certificate.SharedKeys.v31005, maskMove593), (EN.Certificate.SharedKeys.v43964,
      maskMove1184)]⟩,
     ⟨(blockIndex 181), (blockIndex 277), mark181, mark277, template321, [
       (EN.Certificate.SharedKeys.v30980, maskMove592), (EN.Certificate.SharedKeys.v43953,
       maskMove1183)]⟩,
     ⟨(blockIndex 181), (blockIndex 278), mark181, mark278, template321, [
       (EN.Certificate.SharedKeys.v31008, maskMove592), (EN.Certificate.SharedKeys.v43970,
       maskMove1183)]⟩,
     ⟨(blockIndex 181), (blockIndex 279), mark181, mark279, template321, [
       (EN.Certificate.SharedKeys.v30998, maskMove592), (EN.Certificate.SharedKeys.v43969,
       maskMove1183)]⟩,
     ⟨(blockIndex 181), (blockIndex 280), mark181, mark280, template321, [
       (EN.Certificate.SharedKeys.v31009, maskMove592), (EN.Certificate.SharedKeys.v43939,
       maskMove1183)]⟩,
     ⟨(blockIndex 181), (blockIndex 281), mark181, mark281, template321, [
       (EN.Certificate.SharedKeys.v31010, maskMove592), (EN.Certificate.SharedKeys.v43971,
       maskMove1183)]⟩,
     ⟨(blockIndex 181), (blockIndex 282), mark181, mark282, template321, [
       (EN.Certificate.SharedKeys.v31011, maskMove592), (EN.Certificate.SharedKeys.v43940,
       maskMove1184)]⟩,
     ⟨(blockIndex 181), (blockIndex 283), mark181, mark283, template321, [
       (EN.Certificate.SharedKeys.v30987, maskMove592), (EN.Certificate.SharedKeys.v43929,
       maskMove1183)]⟩,
     ⟨(blockIndex 181), (blockIndex 284), mark181, mark284, template322, [
       (EN.Certificate.SharedKeys.v37903, maskMove596), (EN.Certificate.SharedKeys.v44024,
       maskMove1187)]⟩,
     ⟨(blockIndex 181), (blockIndex 285), mark181, mark285, template322, [
       (EN.Certificate.SharedKeys.v37914, maskMove596), (EN.Certificate.SharedKeys.v44028,
       maskMove1187)]⟩,
     ⟨(blockIndex 181), (blockIndex 286), mark181, mark286, template322, [
       (EN.Certificate.SharedKeys.v37905, maskMove597), (EN.Certificate.SharedKeys.v44025,
       maskMove1188)]⟩,
     ⟨(blockIndex 181), (blockIndex 287), mark181, mark287, template322, [
       (EN.Certificate.SharedKeys.v37881, maskMove596), (EN.Certificate.SharedKeys.v44014,
       maskMove1187)]⟩,
     ⟨(blockIndex 181), (blockIndex 288), mark181, mark288, template322, [
       (EN.Certificate.SharedKeys.v37910, maskMove596), (EN.Certificate.SharedKeys.v43990,
       maskMove1187)]⟩,
     ⟨(blockIndex 181), (blockIndex 289), mark181, mark289, template322, [
       (EN.Certificate.SharedKeys.v37922, maskMove596), (EN.Certificate.SharedKeys.v44031,
       maskMove1187)]⟩,
     ⟨(blockIndex 181), (blockIndex 290), mark181, mark290, template322, [
       (EN.Certificate.SharedKeys.v37917, maskMove596), (EN.Certificate.SharedKeys.v44030,
       maskMove1187)]⟩,
     ⟨(blockIndex 181), (blockIndex 291), mark181, mark291, template322, [
       (EN.Certificate.SharedKeys.v37919, maskMove596), (EN.Certificate.SharedKeys.v44000,
       maskMove1187)]⟩,
     ⟨(blockIndex 181), (blockIndex 292), mark181, mark292, template322, [
       (EN.Certificate.SharedKeys.v37923, maskMove596), (EN.Certificate.SharedKeys.v44032,
       maskMove1187)]⟩,
     ⟨(blockIndex 181), (blockIndex 293), mark181, mark293, template322, [
       (EN.Certificate.SharedKeys.v37921, maskMove597), (EN.Certificate.SharedKeys.v44001,
       maskMove1188)]⟩,
     ⟨(blockIndex 181), (blockIndex 294), mark181, mark294, template322, [
       (EN.Certificate.SharedKeys.v37889, maskMove596), (EN.Certificate.SharedKeys.v43981,
       maskMove1187)]⟩,
     ⟨(blockIndex 181), (blockIndex 316), mark181, mark316, template313, [
       (EN.Certificate.SharedKeys.v38021, maskMove623), (EN.Certificate.SharedKeys.v44080,
       maskMove1215)]⟩,
     ⟨(blockIndex 181), (blockIndex 318), mark181, mark318, template313, [
       (EN.Certificate.SharedKeys.v38022, maskMove623), (EN.Certificate.SharedKeys.v44081,
       maskMove1217)]⟩,
     ⟨(blockIndex 181), (blockIndex 319), mark181, mark319, template313, [
       (EN.Certificate.SharedKeys.v38013, maskMove623), (EN.Certificate.SharedKeys.v44074,
       maskMove1215)]⟩,
     ⟨(blockIndex 181), (blockIndex 320), mark181, mark320, template313, [
       (EN.Certificate.SharedKeys.v38019, maskMove623), (EN.Certificate.SharedKeys.v44082,
       maskMove1215)]⟩,
     ⟨(blockIndex 181), (blockIndex 321), mark181, mark321, template313, [
       (EN.Certificate.SharedKeys.v38020, maskMove623), (EN.Certificate.SharedKeys.v44083,
       maskMove1215)]⟩,
     ⟨(blockIndex 181), (blockIndex 322), mark181, mark322, template313, [
       (EN.Certificate.SharedKeys.v38021, maskMove625), (EN.Certificate.SharedKeys.v44064,
       maskMove1215)]⟩,
     ⟨(blockIndex 181), (blockIndex 325), mark181, mark325, template313, [
       (EN.Certificate.SharedKeys.v38022, maskMove625), (EN.Certificate.SharedKeys.v44065,
       maskMove1217)]⟩,
     ⟨(blockIndex 181), (blockIndex 326), mark181, mark326, template313, [
       (EN.Certificate.SharedKeys.v38013, maskMove625), (EN.Certificate.SharedKeys.v44056,
       maskMove1215)]⟩,
     ⟨(blockIndex 181), (blockIndex 327), mark181, mark327, template314, [
       (EN.Certificate.SharedKeys.v43676, maskMove628), (EN.Certificate.SharedKeys.v44144,
       maskMove1223)]⟩,
     ⟨(blockIndex 181), (blockIndex 329), mark181, mark329, template314, [
       (EN.Certificate.SharedKeys.v43677, maskMove629), (EN.Certificate.SharedKeys.v44145,
       maskMove1225)]⟩,
     ⟨(blockIndex 181), (blockIndex 330), mark181, mark330, template314, [
       (EN.Certificate.SharedKeys.v43664, maskMove628), (EN.Certificate.SharedKeys.v44138,
       maskMove1223)]⟩,
     ⟨(blockIndex 181), (blockIndex 331), mark181, mark331, template314, [
       (EN.Certificate.SharedKeys.v43671, maskMove628), (EN.Certificate.SharedKeys.v44120,
       maskMove1223)]⟩,
     ⟨(blockIndex 181), (blockIndex 332), mark181, mark332, template314, [
       (EN.Certificate.SharedKeys.v43678, maskMove628), (EN.Certificate.SharedKeys.v44146,
       maskMove1223)]⟩] (by checked_rfl)

end Representatives8992

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives9024


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part014

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0009

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 181), (blockIndex 333), mark181, mark333, template314, [
      (EN.Certificate.SharedKeys.v43679, maskMove628), (EN.Certificate.SharedKeys.v44147,
      maskMove1223)]⟩,
     ⟨(blockIndex 181), (blockIndex 334), mark181, mark334, template314, [
       (EN.Certificate.SharedKeys.v43676, maskMove630), (EN.Certificate.SharedKeys.v44128,
       maskMove1223)]⟩,
     ⟨(blockIndex 181), (blockIndex 337), mark181, mark337, template314, [
       (EN.Certificate.SharedKeys.v43677, maskMove631), (EN.Certificate.SharedKeys.v44129,
       maskMove1225)]⟩,
     ⟨(blockIndex 181), (blockIndex 338), mark181, mark338, template314, [
       (EN.Certificate.SharedKeys.v43664, maskMove630), (EN.Certificate.SharedKeys.v44113,
       maskMove1223)]⟩,
     ⟨(blockIndex 186), (blockIndex 186), mark186, mark186, template302, [
       (EN.Certificate.SharedKeys.v21563, maskMove538), (EN.Certificate.SharedKeys.v43732,
       maskMove1093)]⟩,
     ⟨(blockIndex 186), (blockIndex 187), mark186, mark187, template304, [
       (EN.Certificate.SharedKeys.v23229, maskMove540), (EN.Certificate.SharedKeys.v43826,
       maskMove1095)]⟩,
     ⟨(blockIndex 186), (blockIndex 190), mark186, mark190, template304, [
       (EN.Certificate.SharedKeys.v23219, maskMove540), (EN.Certificate.SharedKeys.v43819,
       maskMove1095)]⟩,
     ⟨(blockIndex 186), (blockIndex 191), mark186, mark191, template304, [
       (EN.Certificate.SharedKeys.v23230, maskMove540), (EN.Certificate.SharedKeys.v43821,
       maskMove1096)]⟩,
     ⟨(blockIndex 186), (blockIndex 192), mark186, mark192, template304, [
       (EN.Certificate.SharedKeys.v23231, maskMove540), (EN.Certificate.SharedKeys.v43827,
       maskMove1095)]⟩,
     ⟨(blockIndex 186), (blockIndex 195), mark186, mark195, template304, [
       (EN.Certificate.SharedKeys.v23224, maskMove540), (EN.Certificate.SharedKeys.v43815,
       maskMove1095)]⟩,
     ⟨(blockIndex 186), (blockIndex 196), mark186, mark196, template305, [
       (EN.Certificate.SharedKeys.v23257, maskMove544), (EN.Certificate.SharedKeys.v43850,
       maskMove1106)]⟩,
     ⟨(blockIndex 186), (blockIndex 197), mark186, mark197, template305, [
       (EN.Certificate.SharedKeys.v23260, maskMove544), (EN.Certificate.SharedKeys.v43852,
       maskMove1106)]⟩,
     ⟨(blockIndex 186), (blockIndex 199), mark186, mark199, template305, [
       (EN.Certificate.SharedKeys.v23243, maskMove544), (EN.Certificate.SharedKeys.v43841,
       maskMove1106)]⟩,
     ⟨(blockIndex 186), (blockIndex 200), mark186, mark200, template305, [
       (EN.Certificate.SharedKeys.v23258, maskMove544), (EN.Certificate.SharedKeys.v43851,
       maskMove1106)]⟩,
     ⟨(blockIndex 186), (blockIndex 202), mark186, mark202, template305, [
       (EN.Certificate.SharedKeys.v23259, maskMove544), (EN.Certificate.SharedKeys.v43843,
       maskMove1105)]⟩,
     ⟨(blockIndex 186), (blockIndex 203), mark186, mark203, template305, [
       (EN.Certificate.SharedKeys.v23261, maskMove544), (EN.Certificate.SharedKeys.v43853,
       maskMove1106)]⟩,
     ⟨(blockIndex 186), (blockIndex 204), mark186, mark204, template305, [
       (EN.Certificate.SharedKeys.v23250, maskMove544), (EN.Certificate.SharedKeys.v43836,
       maskMove1106)]⟩,
     ⟨(blockIndex 186), (blockIndex 205), mark186, mark205, template306, [
       (EN.Certificate.SharedKeys.v30909, maskMove547), (EN.Certificate.SharedKeys.v43904,
       maskMove1110)]⟩,
     ⟨(blockIndex 186), (blockIndex 206), mark186, mark206, template306, [
       (EN.Certificate.SharedKeys.v30910, maskMove547), (EN.Certificate.SharedKeys.v43905,
       maskMove1110)]⟩,
     ⟨(blockIndex 186), (blockIndex 208), mark186, mark208, template306, [
       (EN.Certificate.SharedKeys.v30893, maskMove547), (EN.Certificate.SharedKeys.v43898,
       maskMove1110)]⟩,
     ⟨(blockIndex 186), (blockIndex 209), mark186, mark209, template306, [
       (EN.Certificate.SharedKeys.v30911, maskMove547), (EN.Certificate.SharedKeys.v43877,
       maskMove1110)]⟩,
     ⟨(blockIndex 186), (blockIndex 210), mark186, mark210, template306, [
       (EN.Certificate.SharedKeys.v30912, maskMove547), (EN.Certificate.SharedKeys.v43906,
       maskMove1110)]⟩,
     ⟨(blockIndex 186), (blockIndex 212), mark186, mark212, template306, [
       (EN.Certificate.SharedKeys.v30913, maskMove547), (EN.Certificate.SharedKeys.v43885,
       maskMove1110)]⟩,
     ⟨(blockIndex 186), (blockIndex 213), mark186, mark213, template306, [
       (EN.Certificate.SharedKeys.v30914, maskMove547), (EN.Certificate.SharedKeys.v43907,
       maskMove1110)]⟩,
     ⟨(blockIndex 186), (blockIndex 214), mark186, mark214, template306, [
       (EN.Certificate.SharedKeys.v30901, maskMove547), (EN.Certificate.SharedKeys.v43868,
       maskMove1110)]⟩,
     ⟨(blockIndex 186), (blockIndex 234), mark186, mark234, template309, [
       (EN.Certificate.SharedKeys.v30992, maskMove568), (EN.Certificate.SharedKeys.v43955,
       maskMove1143)]⟩,
     ⟨(blockIndex 186), (blockIndex 236), mark186, mark236, template309, [
       (EN.Certificate.SharedKeys.v30995, maskMove568), (EN.Certificate.SharedKeys.v43956,
       maskMove1143)]⟩,
     ⟨(blockIndex 186), (blockIndex 237), mark186, mark237, template309, [
       (EN.Certificate.SharedKeys.v30977, maskMove568), (EN.Certificate.SharedKeys.v43949,
       maskMove1143)]⟩,
     ⟨(blockIndex 186), (blockIndex 238), mark186, mark238, template309, [
       (EN.Certificate.SharedKeys.v30991, maskMove568), (EN.Certificate.SharedKeys.v43957,
       maskMove1143)]⟩,
     ⟨(blockIndex 186), (blockIndex 239), mark186, mark239, template309, [
       (EN.Certificate.SharedKeys.v30993, maskMove568), (EN.Certificate.SharedKeys.v43958,
       maskMove1143)]⟩,
     ⟨(blockIndex 186), (blockIndex 240), mark186, mark240, template309, [
       (EN.Certificate.SharedKeys.v30994, maskMove568), (EN.Certificate.SharedKeys.v43934,
       maskMove1143)]⟩,
     ⟨(blockIndex 186), (blockIndex 243), mark186, mark243, template309, [
       (EN.Certificate.SharedKeys.v30984, maskMove568), (EN.Certificate.SharedKeys.v43925,
       maskMove1143)]⟩] (by checked_rfl)

end Representatives9024

namespace Representatives9056


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part014

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0009

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0010

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 186), (blockIndex 244), mark186, mark244, template310, [
      (EN.Certificate.SharedKeys.v37891, maskMove570), (EN.Certificate.SharedKeys.v44016,
      maskMove1147)]⟩,
     ⟨(blockIndex 186), (blockIndex 246), mark186, mark246, template310, [
       (EN.Certificate.SharedKeys.v37893, maskMove570), (EN.Certificate.SharedKeys.v44017,
       maskMove1147)]⟩,
     ⟨(blockIndex 186), (blockIndex 247), mark186, mark247, template310, [
       (EN.Certificate.SharedKeys.v37875, maskMove570), (EN.Certificate.SharedKeys.v44010,
       maskMove1147)]⟩,
     ⟨(blockIndex 186), (blockIndex 248), mark186, mark248, template310, [
       (EN.Certificate.SharedKeys.v37892, maskMove570), (EN.Certificate.SharedKeys.v43986,
       maskMove1147)]⟩,
     ⟨(blockIndex 186), (blockIndex 249), mark186, mark249, template310, [
       (EN.Certificate.SharedKeys.v37894, maskMove570), (EN.Certificate.SharedKeys.v44018,
       maskMove1147)]⟩,
     ⟨(blockIndex 186), (blockIndex 250), mark186, mark250, template310, [
       (EN.Certificate.SharedKeys.v37896, maskMove570), (EN.Certificate.SharedKeys.v44019,
       maskMove1147)]⟩,
     ⟨(blockIndex 186), (blockIndex 251), mark186, mark251, template310, [
       (EN.Certificate.SharedKeys.v37895, maskMove570), (EN.Certificate.SharedKeys.v43995,
       maskMove1147)]⟩,
     ⟨(blockIndex 186), (blockIndex 254), mark186, mark254, template310, [
       (EN.Certificate.SharedKeys.v37883, maskMove570), (EN.Certificate.SharedKeys.v43977,
       maskMove1147)]⟩,
     ⟨(blockIndex 186), (blockIndex 316), mark186, mark316, template313, [
       (EN.Certificate.SharedKeys.v38018, maskMove623), (EN.Certificate.SharedKeys.v44076,
       maskMove1215)]⟩,
     ⟨(blockIndex 186), (blockIndex 319), mark186, mark319, template313, [
       (EN.Certificate.SharedKeys.v38012, maskMove623), (EN.Certificate.SharedKeys.v44072,
       maskMove1215)]⟩,
     ⟨(blockIndex 186), (blockIndex 320), mark186, mark320, template313, [
       (EN.Certificate.SharedKeys.v38017, maskMove623), (EN.Certificate.SharedKeys.v44077,
       maskMove1215)]⟩,
     ⟨(blockIndex 186), (blockIndex 322), mark186, mark322, template313, [
       (EN.Certificate.SharedKeys.v38018, maskMove625), (EN.Certificate.SharedKeys.v44061,
       maskMove1215)]⟩,
     ⟨(blockIndex 186), (blockIndex 326), mark186, mark326, template313, [
       (EN.Certificate.SharedKeys.v38012, maskMove625), (EN.Certificate.SharedKeys.v44054,
       maskMove1215)]⟩,
     ⟨(blockIndex 186), (blockIndex 327), mark186, mark327, template314, [
       (EN.Certificate.SharedKeys.v43667, maskMove628), (EN.Certificate.SharedKeys.v44140,
       maskMove1223)]⟩,
     ⟨(blockIndex 186), (blockIndex 330), mark186, mark330, template314, [
       (EN.Certificate.SharedKeys.v43660, maskMove628), (EN.Certificate.SharedKeys.v44136,
       maskMove1223)]⟩,
     ⟨(blockIndex 186), (blockIndex 331), mark186, mark331, template314, [
       (EN.Certificate.SharedKeys.v43666, maskMove628), (EN.Certificate.SharedKeys.v44118,
       maskMove1223)]⟩,
     ⟨(blockIndex 186), (blockIndex 332), mark186, mark332, template314, [
       (EN.Certificate.SharedKeys.v43668, maskMove628), (EN.Certificate.SharedKeys.v44141,
       maskMove1223)]⟩,
     ⟨(blockIndex 186), (blockIndex 334), mark186, mark334, template314, [
       (EN.Certificate.SharedKeys.v43667, maskMove630), (EN.Certificate.SharedKeys.v44125,
       maskMove1223)]⟩,
     ⟨(blockIndex 186), (blockIndex 338), mark186, mark338, template314, [
       (EN.Certificate.SharedKeys.v43660, maskMove630), (EN.Certificate.SharedKeys.v44111,
       maskMove1223)]⟩,
     ⟨(blockIndex 187), (blockIndex 187), mark187, mark187, template323, [
       (EN.Certificate.SharedKeys.v23595, maskMove542), (EN.Certificate.SharedKeys.v44795,
       maskMove1098)]⟩,
     ⟨(blockIndex 187), (blockIndex 188), mark187, mark188, template323, [
       (EN.Certificate.SharedKeys.v23596, maskMove542), (EN.Certificate.SharedKeys.v44796,
       maskMove1098)]⟩,
     ⟨(blockIndex 187), (blockIndex 190), mark187, mark190, template323, [
       (EN.Certificate.SharedKeys.v23591, maskMove542), (EN.Certificate.SharedKeys.v44797,
       maskMove1100)]⟩,
     ⟨(blockIndex 187), (blockIndex 191), mark187, mark191, template323, [
       (EN.Certificate.SharedKeys.v23597, maskMove543), (EN.Certificate.SharedKeys.v44797,
       maskMove1103)]⟩,
     ⟨(blockIndex 187), (blockIndex 192), mark187, mark192, template323, [
       (EN.Certificate.SharedKeys.v23599, maskMove542), (EN.Certificate.SharedKeys.v44798,
       maskMove1098)]⟩,
     ⟨(blockIndex 187), (blockIndex 194), mark187, mark194, template323, [
       (EN.Certificate.SharedKeys.v23600, maskMove542), (EN.Certificate.SharedKeys.v44799,
       maskMove1098)]⟩,
     ⟨(blockIndex 187), (blockIndex 195), mark187, mark195, template323, [
       (EN.Certificate.SharedKeys.v23598, maskMove543), (EN.Certificate.SharedKeys.v44800,
       maskMove1099)]⟩,
     ⟨(blockIndex 187), (blockIndex 196), mark187, mark196, template324, [
       (EN.Certificate.SharedKeys.v31674, maskMove545), (EN.Certificate.SharedKeys.v44823,
       maskMove1107)]⟩,
     ⟨(blockIndex 187), (blockIndex 197), mark187, mark197, template324, [
       (EN.Certificate.SharedKeys.v31675, maskMove545), (EN.Certificate.SharedKeys.v44824,
       maskMove1107)]⟩,
     ⟨(blockIndex 187), (blockIndex 199), mark187, mark199, template324, [
       (EN.Certificate.SharedKeys.v31653, maskMove545), (EN.Certificate.SharedKeys.v44825,
       maskMove1107)]⟩,
     ⟨(blockIndex 187), (blockIndex 200), mark187, mark200, template324, [
       (EN.Certificate.SharedKeys.v31677, maskMove545), (EN.Certificate.SharedKeys.v44826,
       maskMove1107)]⟩,
     ⟨(blockIndex 187), (blockIndex 202), mark187, mark202, template324, [
       (EN.Certificate.SharedKeys.v31678, maskMove545), (EN.Certificate.SharedKeys.v44827,
       maskMove1107)]⟩,
     ⟨(blockIndex 187), (blockIndex 203), mark187, mark203, template324, [
       (EN.Certificate.SharedKeys.v31679, maskMove545), (EN.Certificate.SharedKeys.v44828,
       maskMove1107)]⟩] (by checked_rfl)

end Representatives9056

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives9088


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0010

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 187), (blockIndex 204), mark187, mark204, template324, [
      (EN.Certificate.SharedKeys.v31661, maskMove545), (EN.Certificate.SharedKeys.v44829,
      maskMove1107)]⟩,
     ⟨(blockIndex 187), (blockIndex 205), mark187, mark205, template325, [
       (EN.Certificate.SharedKeys.v32476, maskMove549), (EN.Certificate.SharedKeys.v44865,
       maskMove1112)]⟩,
     ⟨(blockIndex 187), (blockIndex 206), mark187, mark206, template325, [
       (EN.Certificate.SharedKeys.v32477, maskMove549), (EN.Certificate.SharedKeys.v44866,
       maskMove1112)]⟩,
     ⟨(blockIndex 187), (blockIndex 208), mark187, mark208, template325, [
       (EN.Certificate.SharedKeys.v32467, maskMove549), (EN.Certificate.SharedKeys.v44868,
       maskMove1112)]⟩,
     ⟨(blockIndex 187), (blockIndex 209), mark187, mark209, template325, [
       (EN.Certificate.SharedKeys.v32478, maskMove549), (EN.Certificate.SharedKeys.v44867,
       maskMove1112)]⟩,
     ⟨(blockIndex 187), (blockIndex 210), mark187, mark210, template325, [
       (EN.Certificate.SharedKeys.v32482, maskMove549), (EN.Certificate.SharedKeys.v44869,
       maskMove1112)]⟩,
     ⟨(blockIndex 187), (blockIndex 212), mark187, mark212, template325, [
       (EN.Certificate.SharedKeys.v32483, maskMove549), (EN.Certificate.SharedKeys.v44870,
       maskMove1112)]⟩,
     ⟨(blockIndex 187), (blockIndex 213), mark187, mark213, template325, [
       (EN.Certificate.SharedKeys.v32484, maskMove549), (EN.Certificate.SharedKeys.v44871,
       maskMove1112)]⟩,
     ⟨(blockIndex 187), (blockIndex 214), mark187, mark214, template325, [
       (EN.Certificate.SharedKeys.v32480, maskMove549), (EN.Certificate.SharedKeys.v44872,
       maskMove1112)]⟩,
     ⟨(blockIndex 187), (blockIndex 215), mark187, mark215, template326, [
       (EN.Certificate.SharedKeys.v31680, maskMove560), (EN.Certificate.SharedKeys.v44831,
       maskMove1128)]⟩,
     ⟨(blockIndex 187), (blockIndex 216), mark187, mark216, template326, [
       (EN.Certificate.SharedKeys.v31675, maskMove560), (EN.Certificate.SharedKeys.v44824,
       maskMove1128)]⟩,
     ⟨(blockIndex 187), (blockIndex 217), mark187, mark217, template326, [
       (EN.Certificate.SharedKeys.v31681, maskMove560), (EN.Certificate.SharedKeys.v44833,
       maskMove1128)]⟩,
     ⟨(blockIndex 187), (blockIndex 218), mark187, mark218, template326, [
       (EN.Certificate.SharedKeys.v31654, maskMove560), (EN.Certificate.SharedKeys.v44832,
       maskMove1128)]⟩,
     ⟨(blockIndex 187), (blockIndex 219), mark187, mark219, template326, [
       (EN.Certificate.SharedKeys.v31683, maskMove560), (EN.Certificate.SharedKeys.v44834,
       maskMove1128)]⟩,
     ⟨(blockIndex 187), (blockIndex 220), mark187, mark220, template326, [
       (EN.Certificate.SharedKeys.v31686, maskMove560), (EN.Certificate.SharedKeys.v44837,
       maskMove1128)]⟩,
     ⟨(blockIndex 187), (blockIndex 221), mark187, mark221, template326, [
       (EN.Certificate.SharedKeys.v31684, maskMove560), (EN.Certificate.SharedKeys.v44836,
       maskMove1128)]⟩,
     ⟨(blockIndex 187), (blockIndex 222), mark187, mark222, template326, [
       (EN.Certificate.SharedKeys.v31685, maskMove560), (EN.Certificate.SharedKeys.v44835,
       maskMove1128)]⟩,
     ⟨(blockIndex 187), (blockIndex 223), mark187, mark223, template326, [
       (EN.Certificate.SharedKeys.v31662, maskMove560), (EN.Certificate.SharedKeys.v44838,
       maskMove1128)]⟩,
     ⟨(blockIndex 187), (blockIndex 224), mark187, mark224, template327, [
       (EN.Certificate.SharedKeys.v32485, maskMove562), (EN.Certificate.SharedKeys.v44874,
       maskMove1130)]⟩,
     ⟨(blockIndex 187), (blockIndex 225), mark187, mark225, template327, [
       (EN.Certificate.SharedKeys.v32477, maskMove562), (EN.Certificate.SharedKeys.v44866,
       maskMove1130)]⟩,
     ⟨(blockIndex 187), (blockIndex 226), mark187, mark226, template327, [
       (EN.Certificate.SharedKeys.v32486, maskMove562), (EN.Certificate.SharedKeys.v44876,
       maskMove1130)]⟩,
     ⟨(blockIndex 187), (blockIndex 227), mark187, mark227, template327, [
       (EN.Certificate.SharedKeys.v32468, maskMove562), (EN.Certificate.SharedKeys.v44875,
       maskMove1130)]⟩,
     ⟨(blockIndex 187), (blockIndex 228), mark187, mark228, template327, [
       (EN.Certificate.SharedKeys.v32487, maskMove562), (EN.Certificate.SharedKeys.v44868,
       maskMove1131)]⟩,
     ⟨(blockIndex 187), (blockIndex 229), mark187, mark229, template327, [
       (EN.Certificate.SharedKeys.v32491, maskMove562), (EN.Certificate.SharedKeys.v44877,
       maskMove1130)]⟩,
     ⟨(blockIndex 187), (blockIndex 230), mark187, mark230, template327, [
       (EN.Certificate.SharedKeys.v32494, maskMove562), (EN.Certificate.SharedKeys.v44880,
       maskMove1130)]⟩,
     ⟨(blockIndex 187), (blockIndex 231), mark187, mark231, template327, [
       (EN.Certificate.SharedKeys.v32492, maskMove562), (EN.Certificate.SharedKeys.v44879,
       maskMove1130)]⟩,
     ⟨(blockIndex 187), (blockIndex 232), mark187, mark232, template327, [
       (EN.Certificate.SharedKeys.v32493, maskMove562), (EN.Certificate.SharedKeys.v44878,
       maskMove1130)]⟩,
     ⟨(blockIndex 187), (blockIndex 233), mark187, mark233, template327, [
       (EN.Certificate.SharedKeys.v32489, maskMove562), (EN.Certificate.SharedKeys.v44881,
       maskMove1130)]⟩,
     ⟨(blockIndex 187), (blockIndex 234), mark187, mark234, template328, [
       (EN.Certificate.SharedKeys.v38404, maskMove569), (EN.Certificate.SharedKeys.v44976,
       maskMove1145)]⟩,
     ⟨(blockIndex 187), (blockIndex 235), mark187, mark235, template328, [
       (EN.Certificate.SharedKeys.v38405, maskMove569), (EN.Certificate.SharedKeys.v44977,
       maskMove1145)]⟩,
     ⟨(blockIndex 187), (blockIndex 236), mark187, mark236, template328, [
       (EN.Certificate.SharedKeys.v38406, maskMove569), (EN.Certificate.SharedKeys.v44978,
       maskMove1145)]⟩,
     ⟨(blockIndex 187), (blockIndex 237), mark187, mark237, template328, [
       (EN.Certificate.SharedKeys.v38396, maskMove569), (EN.Certificate.SharedKeys.v44967,
       maskMove1145)]⟩] (by checked_rfl)

end Representatives9088

namespace Representatives9120


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0010

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 187), (blockIndex 238), mark187, mark238, template328, [
      (EN.Certificate.SharedKeys.v38410, maskMove569), (EN.Certificate.SharedKeys.v44983,
      maskMove1145)]⟩,
     ⟨(blockIndex 187), (blockIndex 239), mark187, mark239, template328, [
       (EN.Certificate.SharedKeys.v38412, maskMove569), (EN.Certificate.SharedKeys.v44984,
       maskMove1145)]⟩,
     ⟨(blockIndex 187), (blockIndex 240), mark187, mark240, template328, [
       (EN.Certificate.SharedKeys.v38411, maskMove569), (EN.Certificate.SharedKeys.v44980,
       maskMove1145)]⟩,
     ⟨(blockIndex 187), (blockIndex 241), mark187, mark241, template328, [
       (EN.Certificate.SharedKeys.v38414, maskMove569), (EN.Certificate.SharedKeys.v44985,
       maskMove1145)]⟩,
     ⟨(blockIndex 187), (blockIndex 242), mark187, mark242, template328, [
       (EN.Certificate.SharedKeys.v38413, maskMove569), (EN.Certificate.SharedKeys.v44981,
       maskMove1145)]⟩,
     ⟨(blockIndex 187), (blockIndex 243), mark187, mark243, template328, [
       (EN.Certificate.SharedKeys.v38408, maskMove569), (EN.Certificate.SharedKeys.v44979,
       maskMove1145)]⟩,
     ⟨(blockIndex 187), (blockIndex 244), mark187, mark244, template329, [
       (EN.Certificate.SharedKeys.v38671, maskMove571), (EN.Certificate.SharedKeys.v45030,
       maskMove1149)]⟩,
     ⟨(blockIndex 187), (blockIndex 245), mark187, mark245, template329, [
       (EN.Certificate.SharedKeys.v38672, maskMove571), (EN.Certificate.SharedKeys.v45031,
       maskMove1149)]⟩,
     ⟨(blockIndex 187), (blockIndex 246), mark187, mark246, template329, [
       (EN.Certificate.SharedKeys.v38674, maskMove571), (EN.Certificate.SharedKeys.v45032,
       maskMove1149)]⟩,
     ⟨(blockIndex 187), (blockIndex 247), mark187, mark247, template329, [
       (EN.Certificate.SharedKeys.v38662, maskMove571), (EN.Certificate.SharedKeys.v45021,
       maskMove1149)]⟩,
     ⟨(blockIndex 187), (blockIndex 248), mark187, mark248, template329, [
       (EN.Certificate.SharedKeys.v38673, maskMove571), (EN.Certificate.SharedKeys.v45013,
       maskMove1149)]⟩,
     ⟨(blockIndex 187), (blockIndex 249), mark187, mark249, template329, [
       (EN.Certificate.SharedKeys.v38678, maskMove571), (EN.Certificate.SharedKeys.v45037,
       maskMove1149)]⟩,
     ⟨(blockIndex 187), (blockIndex 250), mark187, mark250, template329, [
       (EN.Certificate.SharedKeys.v38680, maskMove571), (EN.Certificate.SharedKeys.v45038,
       maskMove1149)]⟩,
     ⟨(blockIndex 187), (blockIndex 251), mark187, mark251, template329, [
       (EN.Certificate.SharedKeys.v38679, maskMove571), (EN.Certificate.SharedKeys.v45034,
       maskMove1149)]⟩,
     ⟨(blockIndex 187), (blockIndex 252), mark187, mark252, template329, [
       (EN.Certificate.SharedKeys.v38682, maskMove571), (EN.Certificate.SharedKeys.v45039,
       maskMove1149)]⟩,
     ⟨(blockIndex 187), (blockIndex 253), mark187, mark253, template329, [
       (EN.Certificate.SharedKeys.v38681, maskMove571), (EN.Certificate.SharedKeys.v45035,
       maskMove1149)]⟩,
     ⟨(blockIndex 187), (blockIndex 254), mark187, mark254, template329, [
       (EN.Certificate.SharedKeys.v38676, maskMove571), (EN.Certificate.SharedKeys.v45033,
       maskMove1149)]⟩,
     ⟨(blockIndex 187), (blockIndex 295), mark187, mark295, template330, [
       (EN.Certificate.SharedKeys.v38415, maskMove611), (EN.Certificate.SharedKeys.v44986,
       maskMove1203)]⟩,
     ⟨(blockIndex 187), (blockIndex 296), mark187, mark296, template330, [
       (EN.Certificate.SharedKeys.v38406, maskMove611), (EN.Certificate.SharedKeys.v44978,
       maskMove1203)]⟩,
     ⟨(blockIndex 187), (blockIndex 298), mark187, mark298, template330, [
       (EN.Certificate.SharedKeys.v38397, maskMove611), (EN.Certificate.SharedKeys.v44968,
       maskMove1203)]⟩,
     ⟨(blockIndex 187), (blockIndex 299), mark187, mark299, template330, [
       (EN.Certificate.SharedKeys.v38421, maskMove611), (EN.Certificate.SharedKeys.v44991,
       maskMove1203)]⟩,
     ⟨(blockIndex 187), (blockIndex 301), mark187, mark301, template330, [
       (EN.Certificate.SharedKeys.v38419, maskMove611), (EN.Certificate.SharedKeys.v44990,
       maskMove1203)]⟩,
     ⟨(blockIndex 187), (blockIndex 302), mark187, mark302, template330, [
       (EN.Certificate.SharedKeys.v38420, maskMove611), (EN.Certificate.SharedKeys.v44988,
       maskMove1203)]⟩,
     ⟨(blockIndex 187), (blockIndex 304), mark187, mark304, template330, [
       (EN.Certificate.SharedKeys.v38417, maskMove611), (EN.Certificate.SharedKeys.v44987,
       maskMove1203)]⟩,
     ⟨(blockIndex 187), (blockIndex 305), mark187, mark305, template331, [
       (EN.Certificate.SharedKeys.v38691, maskMove613), (EN.Certificate.SharedKeys.v45040,
       maskMove1205)]⟩,
     ⟨(blockIndex 187), (blockIndex 306), mark187, mark306, template331, [
       (EN.Certificate.SharedKeys.v38674, maskMove613), (EN.Certificate.SharedKeys.v45032,
       maskMove1205)]⟩,
     ⟨(blockIndex 187), (blockIndex 308), mark187, mark308, template331, [
       (EN.Certificate.SharedKeys.v38664, maskMove613), (EN.Certificate.SharedKeys.v45022,
       maskMove1205)]⟩,
     ⟨(blockIndex 187), (blockIndex 309), mark187, mark309, template331, [
       (EN.Certificate.SharedKeys.v38684, maskMove613), (EN.Certificate.SharedKeys.v45014,
       maskMove1205)]⟩,
     ⟨(blockIndex 187), (blockIndex 310), mark187, mark310, template331, [
       (EN.Certificate.SharedKeys.v38697, maskMove613), (EN.Certificate.SharedKeys.v45045,
       maskMove1205)]⟩,
     ⟨(blockIndex 187), (blockIndex 312), mark187, mark312, template331, [
       (EN.Certificate.SharedKeys.v38695, maskMove613), (EN.Certificate.SharedKeys.v45044,
       maskMove1205)]⟩,
     ⟨(blockIndex 187), (blockIndex 313), mark187, mark313, template331, [
       (EN.Certificate.SharedKeys.v38696, maskMove613), (EN.Certificate.SharedKeys.v45042,
       maskMove1205)]⟩,
     ⟨(blockIndex 187), (blockIndex 315), mark187, mark315, template331, [
       (EN.Certificate.SharedKeys.v38693, maskMove613), (EN.Certificate.SharedKeys.v45041,
       maskMove1205)]⟩] (by checked_rfl)

end Representatives9120

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives9152


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part014

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0010

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 187), (blockIndex 316), mark187, mark316, template332, [
      (EN.Certificate.SharedKeys.v44057, maskMove626), (EN.Certificate.SharedKeys.v45073,
      maskMove1218)]⟩,
     ⟨(blockIndex 187), (blockIndex 317), mark187, mark317, template332, [
       (EN.Certificate.SharedKeys.v44058, maskMove626), (EN.Certificate.SharedKeys.v45074,
       maskMove1218)]⟩,
     ⟨(blockIndex 187), (blockIndex 319), mark187, mark319, template332, [
       (EN.Certificate.SharedKeys.v44051, maskMove626), (EN.Certificate.SharedKeys.v45066,
       maskMove1218)]⟩,
     ⟨(blockIndex 187), (blockIndex 320), mark187, mark320, template332, [
       (EN.Certificate.SharedKeys.v44064, maskMove626), (EN.Certificate.SharedKeys.v45078,
       maskMove1218)]⟩,
     ⟨(blockIndex 187), (blockIndex 322), mark187, mark322, template332, [
       (EN.Certificate.SharedKeys.v44062, maskMove626), (EN.Certificate.SharedKeys.v45075,
       maskMove1218)]⟩,
     ⟨(blockIndex 187), (blockIndex 323), mark187, mark323, template332, [
       (EN.Certificate.SharedKeys.v44065, maskMove626), (EN.Certificate.SharedKeys.v45079,
       maskMove1218)]⟩,
     ⟨(blockIndex 187), (blockIndex 324), mark187, mark324, template332, [
       (EN.Certificate.SharedKeys.v44063, maskMove626), (EN.Certificate.SharedKeys.v45076,
       maskMove1218)]⟩,
     ⟨(blockIndex 187), (blockIndex 326), mark187, mark326, template332, [
       (EN.Certificate.SharedKeys.v44060, maskMove626), (EN.Certificate.SharedKeys.v45069,
       maskMove1221)]⟩,
     ⟨(blockIndex 187), (blockIndex 327), mark187, mark327, template333, [
       (EN.Certificate.SharedKeys.v44121, maskMove632), (EN.Certificate.SharedKeys.v45097,
       maskMove1226)]⟩,
     ⟨(blockIndex 187), (blockIndex 328), mark187, mark328, template333, [
       (EN.Certificate.SharedKeys.v44122, maskMove632), (EN.Certificate.SharedKeys.v45098,
       maskMove1226)]⟩,
     ⟨(blockIndex 187), (blockIndex 330), mark187, mark330, template333, [
       (EN.Certificate.SharedKeys.v44108, maskMove632), (EN.Certificate.SharedKeys.v45090,
       maskMove1226)]⟩,
     ⟨(blockIndex 187), (blockIndex 331), mark187, mark331, template333, [
       (EN.Certificate.SharedKeys.v44115, maskMove632), (EN.Certificate.SharedKeys.v45086,
       maskMove1226)]⟩,
     ⟨(blockIndex 187), (blockIndex 332), mark187, mark332, template333, [
       (EN.Certificate.SharedKeys.v44128, maskMove632), (EN.Certificate.SharedKeys.v45102,
       maskMove1226)]⟩,
     ⟨(blockIndex 187), (blockIndex 334), mark187, mark334, template333, [
       (EN.Certificate.SharedKeys.v44126, maskMove632), (EN.Certificate.SharedKeys.v45099,
       maskMove1226)]⟩,
     ⟨(blockIndex 187), (blockIndex 335), mark187, mark335, template333, [
       (EN.Certificate.SharedKeys.v44129, maskMove632), (EN.Certificate.SharedKeys.v45103,
       maskMove1226)]⟩,
     ⟨(blockIndex 187), (blockIndex 336), mark187, mark336, template333, [
       (EN.Certificate.SharedKeys.v44127, maskMove632), (EN.Certificate.SharedKeys.v45100,
       maskMove1226)]⟩,
     ⟨(blockIndex 187), (blockIndex 338), mark187, mark338, template333, [
       (EN.Certificate.SharedKeys.v44124, maskMove632), (EN.Certificate.SharedKeys.v45093,
       maskMove1229)]⟩,
     ⟨(blockIndex 190), (blockIndex 190), mark190, mark190, template323, [
       (EN.Certificate.SharedKeys.v23590, maskMove542), (EN.Certificate.SharedKeys.v44795,
       maskMove1100)]⟩,
     ⟨(blockIndex 190), (blockIndex 191), mark190, mark191, template323, [
       (EN.Certificate.SharedKeys.v23592, maskMove543), (EN.Certificate.SharedKeys.v44796,
       maskMove1101)]⟩,
     ⟨(blockIndex 190), (blockIndex 192), mark190, mark192, template323, [
       (EN.Certificate.SharedKeys.v23594, maskMove542), (EN.Certificate.SharedKeys.v44800,
       maskMove1100)]⟩,
     ⟨(blockIndex 190), (blockIndex 195), mark190, mark195, template323, [
       (EN.Certificate.SharedKeys.v23593, maskMove543), (EN.Certificate.SharedKeys.v44798,
       maskMove1101)]⟩,
     ⟨(blockIndex 190), (blockIndex 196), mark190, mark196, template324, [
       (EN.Certificate.SharedKeys.v31653, maskMove545), (EN.Certificate.SharedKeys.v44825,
       maskMove1107)]⟩,
     ⟨(blockIndex 190), (blockIndex 197), mark190, mark197, template324, [
       (EN.Certificate.SharedKeys.v31654, maskMove545), (EN.Certificate.SharedKeys.v44832,
       maskMove1107)]⟩,
     ⟨(blockIndex 190), (blockIndex 199), mark190, mark199, template324, [
       (EN.Certificate.SharedKeys.v31650, maskMove545), (EN.Certificate.SharedKeys.v44840,
       maskMove1107)]⟩,
     ⟨(blockIndex 190), (blockIndex 200), mark190, mark200, template324, [
       (EN.Certificate.SharedKeys.v31656, maskMove545), (EN.Certificate.SharedKeys.v44842,
       maskMove1107)]⟩,
     ⟨(blockIndex 190), (blockIndex 202), mark190, mark202, template324, [
       (EN.Certificate.SharedKeys.v31657, maskMove545), (EN.Certificate.SharedKeys.v44843,
       maskMove1107)]⟩,
     ⟨(blockIndex 190), (blockIndex 203), mark190, mark203, template324, [
       (EN.Certificate.SharedKeys.v31658, maskMove545), (EN.Certificate.SharedKeys.v44844,
       maskMove1107)]⟩,
     ⟨(blockIndex 190), (blockIndex 204), mark190, mark204, template324, [
       (EN.Certificate.SharedKeys.v31651, maskMove545), (EN.Certificate.SharedKeys.v44845,
       maskMove1107)]⟩,
     ⟨(blockIndex 190), (blockIndex 205), mark190, mark205, template325, [
       (EN.Certificate.SharedKeys.v32467, maskMove549), (EN.Certificate.SharedKeys.v44868,
       maskMove1112)]⟩,
     ⟨(blockIndex 190), (blockIndex 206), mark190, mark206, template325, [
       (EN.Certificate.SharedKeys.v32468, maskMove549), (EN.Certificate.SharedKeys.v44875,
       maskMove1112)]⟩,
     ⟨(blockIndex 190), (blockIndex 208), mark190, mark208, template325, [
       (EN.Certificate.SharedKeys.v32466, maskMove549), (EN.Certificate.SharedKeys.v44874,
       maskMove1115)]⟩,
     ⟨(blockIndex 190), (blockIndex 209), mark190, mark209, template325, [
       (EN.Certificate.SharedKeys.v32469, maskMove549), (EN.Certificate.SharedKeys.v44866,
       maskMove1115)]⟩] (by checked_rfl)

end Representatives9152

namespace Representatives9184


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part014

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0010

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 190), (blockIndex 210), mark190, mark210, template325, [
      (EN.Certificate.SharedKeys.v32473, maskMove549), (EN.Certificate.SharedKeys.v44881,
      maskMove1115)]⟩,
     ⟨(blockIndex 190), (blockIndex 212), mark190, mark212, template325, [
       (EN.Certificate.SharedKeys.v32474, maskMove549), (EN.Certificate.SharedKeys.v44878,
       maskMove1115)]⟩,
     ⟨(blockIndex 190), (blockIndex 213), mark190, mark213, template325, [
       (EN.Certificate.SharedKeys.v32475, maskMove549), (EN.Certificate.SharedKeys.v44882,
       maskMove1115)]⟩,
     ⟨(blockIndex 190), (blockIndex 214), mark190, mark214, template325, [
       (EN.Certificate.SharedKeys.v32471, maskMove549), (EN.Certificate.SharedKeys.v44877,
       maskMove1115)]⟩,
     ⟨(blockIndex 190), (blockIndex 234), mark190, mark234, template328, [
       (EN.Certificate.SharedKeys.v38396, maskMove569), (EN.Certificate.SharedKeys.v44967,
       maskMove1145)]⟩,
     ⟨(blockIndex 190), (blockIndex 236), mark190, mark236, template328, [
       (EN.Certificate.SharedKeys.v38397, maskMove569), (EN.Certificate.SharedKeys.v44968,
       maskMove1145)]⟩,
     ⟨(blockIndex 190), (blockIndex 237), mark190, mark237, template328, [
       (EN.Certificate.SharedKeys.v38395, maskMove569), (EN.Certificate.SharedKeys.v44966,
       maskMove1145)]⟩,
     ⟨(blockIndex 190), (blockIndex 238), mark190, mark238, template328, [
       (EN.Certificate.SharedKeys.v38401, maskMove569), (EN.Certificate.SharedKeys.v44974,
       maskMove1145)]⟩,
     ⟨(blockIndex 190), (blockIndex 239), mark190, mark239, template328, [
       (EN.Certificate.SharedKeys.v38403, maskMove569), (EN.Certificate.SharedKeys.v44975,
       maskMove1145)]⟩,
     ⟨(blockIndex 190), (blockIndex 240), mark190, mark240, template328, [
       (EN.Certificate.SharedKeys.v38402, maskMove569), (EN.Certificate.SharedKeys.v44971,
       maskMove1145)]⟩,
     ⟨(blockIndex 190), (blockIndex 243), mark190, mark243, template328, [
       (EN.Certificate.SharedKeys.v38399, maskMove569), (EN.Certificate.SharedKeys.v44970,
       maskMove1145)]⟩,
     ⟨(blockIndex 190), (blockIndex 244), mark190, mark244, template329, [
       (EN.Certificate.SharedKeys.v38662, maskMove571), (EN.Certificate.SharedKeys.v45021,
       maskMove1149)]⟩,
     ⟨(blockIndex 190), (blockIndex 246), mark190, mark246, template329, [
       (EN.Certificate.SharedKeys.v38664, maskMove571), (EN.Certificate.SharedKeys.v45022,
       maskMove1149)]⟩,
     ⟨(blockIndex 190), (blockIndex 247), mark190, mark247, template329, [
       (EN.Certificate.SharedKeys.v38661, maskMove571), (EN.Certificate.SharedKeys.v45020,
       maskMove1149)]⟩,
     ⟨(blockIndex 190), (blockIndex 248), mark190, mark248, template329, [
       (EN.Certificate.SharedKeys.v38663, maskMove571), (EN.Certificate.SharedKeys.v45012,
       maskMove1149)]⟩,
     ⟨(blockIndex 190), (blockIndex 249), mark190, mark249, template329, [
       (EN.Certificate.SharedKeys.v38668, maskMove571), (EN.Certificate.SharedKeys.v45028,
       maskMove1149)]⟩,
     ⟨(blockIndex 190), (blockIndex 250), mark190, mark250, template329, [
       (EN.Certificate.SharedKeys.v38670, maskMove571), (EN.Certificate.SharedKeys.v45029,
       maskMove1149)]⟩,
     ⟨(blockIndex 190), (blockIndex 251), mark190, mark251, template329, [
       (EN.Certificate.SharedKeys.v38669, maskMove571), (EN.Certificate.SharedKeys.v45025,
       maskMove1149)]⟩,
     ⟨(blockIndex 190), (blockIndex 254), mark190, mark254, template329, [
       (EN.Certificate.SharedKeys.v38666, maskMove571), (EN.Certificate.SharedKeys.v45024,
       maskMove1149)]⟩,
     ⟨(blockIndex 190), (blockIndex 316), mark190, mark316, template332, [
       (EN.Certificate.SharedKeys.v44051, maskMove626), (EN.Certificate.SharedKeys.v45066,
       maskMove1218)]⟩,
     ⟨(blockIndex 190), (blockIndex 319), mark190, mark319, template332, [
       (EN.Certificate.SharedKeys.v44050, maskMove626), (EN.Certificate.SharedKeys.v45065,
       maskMove1218)]⟩,
     ⟨(blockIndex 190), (blockIndex 320), mark190, mark320, template332, [
       (EN.Certificate.SharedKeys.v44056, maskMove626), (EN.Certificate.SharedKeys.v45072,
       maskMove1218)]⟩,
     ⟨(blockIndex 190), (blockIndex 322), mark190, mark322, template332, [
       (EN.Certificate.SharedKeys.v44055, maskMove626), (EN.Certificate.SharedKeys.v45069,
       maskMove1218)]⟩,
     ⟨(blockIndex 190), (blockIndex 326), mark190, mark326, template332, [
       (EN.Certificate.SharedKeys.v44053, maskMove626), (EN.Certificate.SharedKeys.v45068,
       maskMove1218)]⟩,
     ⟨(blockIndex 190), (blockIndex 327), mark190, mark327, template333, [
       (EN.Certificate.SharedKeys.v44108, maskMove632), (EN.Certificate.SharedKeys.v45090,
       maskMove1226)]⟩,
     ⟨(blockIndex 190), (blockIndex 330), mark190, mark330, template333, [
       (EN.Certificate.SharedKeys.v44106, maskMove632), (EN.Certificate.SharedKeys.v45089,
       maskMove1226)]⟩,
     ⟨(blockIndex 190), (blockIndex 331), mark190, mark331, template333, [
       (EN.Certificate.SharedKeys.v44107, maskMove632), (EN.Certificate.SharedKeys.v45085,
       maskMove1226)]⟩,
     ⟨(blockIndex 190), (blockIndex 332), mark190, mark332, template333, [
       (EN.Certificate.SharedKeys.v44113, maskMove632), (EN.Certificate.SharedKeys.v45096,
       maskMove1226)]⟩,
     ⟨(blockIndex 190), (blockIndex 334), mark190, mark334, template333, [
       (EN.Certificate.SharedKeys.v44112, maskMove632), (EN.Certificate.SharedKeys.v45093,
       maskMove1226)]⟩,
     ⟨(blockIndex 190), (blockIndex 338), mark190, mark338, template333, [
       (EN.Certificate.SharedKeys.v44110, maskMove632), (EN.Certificate.SharedKeys.v45092,
       maskMove1226)]⟩,
     ⟨(blockIndex 191), (blockIndex 191), mark191, mark191, template323, [
       (EN.Certificate.SharedKeys.v23602, maskMove542), (EN.Certificate.SharedKeys.v44796,
       maskMove1104)]⟩,
     ⟨(blockIndex 191), (blockIndex 192), mark191, mark192, template323, [
       (EN.Certificate.SharedKeys.v23605, maskMove542), (EN.Certificate.SharedKeys.v44800,
       maskMove1102)]⟩] (by checked_rfl)

end Representatives9184

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives9216


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0010

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 191), (blockIndex 195), mark191, mark195, template323, [
      (EN.Certificate.SharedKeys.v23604, maskMove542), (EN.Certificate.SharedKeys.v44799,
      maskMove1102)]⟩,
     ⟨(blockIndex 191), (blockIndex 196), mark191, mark196, template324, [
       (EN.Certificate.SharedKeys.v31676, maskMove545), (EN.Certificate.SharedKeys.v44825,
       maskMove1108)]⟩,
     ⟨(blockIndex 191), (blockIndex 197), mark191, mark197, template324, [
       (EN.Certificate.SharedKeys.v31682, maskMove545), (EN.Certificate.SharedKeys.v44832,
       maskMove1108)]⟩,
     ⟨(blockIndex 191), (blockIndex 199), mark191, mark199, template324, [
       (EN.Certificate.SharedKeys.v31655, maskMove545), (EN.Certificate.SharedKeys.v44841,
       maskMove1107)]⟩,
     ⟨(blockIndex 191), (blockIndex 200), mark191, mark200, template324, [
       (EN.Certificate.SharedKeys.v31688, maskMove545), (EN.Certificate.SharedKeys.v44842,
       maskMove1108)]⟩,
     ⟨(blockIndex 191), (blockIndex 202), mark191, mark202, template324, [
       (EN.Certificate.SharedKeys.v31689, maskMove545), (EN.Certificate.SharedKeys.v44843,
       maskMove1108)]⟩,
     ⟨(blockIndex 191), (blockIndex 203), mark191, mark203, template324, [
       (EN.Certificate.SharedKeys.v31690, maskMove545), (EN.Certificate.SharedKeys.v44844,
       maskMove1108)]⟩,
     ⟨(blockIndex 191), (blockIndex 204), mark191, mark204, template324, [
       (EN.Certificate.SharedKeys.v31663, maskMove545), (EN.Certificate.SharedKeys.v44846,
       maskMove1108)]⟩,
     ⟨(blockIndex 191), (blockIndex 205), mark191, mark205, template325, [
       (EN.Certificate.SharedKeys.v32479, maskMove549), (EN.Certificate.SharedKeys.v44868,
       maskMove1113)]⟩,
     ⟨(blockIndex 191), (blockIndex 206), mark191, mark206, template325, [
       (EN.Certificate.SharedKeys.v32488, maskMove549), (EN.Certificate.SharedKeys.v44875,
       maskMove1113)]⟩,
     ⟨(blockIndex 191), (blockIndex 208), mark191, mark208, template325, [
       (EN.Certificate.SharedKeys.v32470, maskMove549), (EN.Certificate.SharedKeys.v44876,
       maskMove1115)]⟩,
     ⟨(blockIndex 191), (blockIndex 209), mark191, mark209, template325, [
       (EN.Certificate.SharedKeys.v32496, maskMove549), (EN.Certificate.SharedKeys.v44866,
       maskMove1116)]⟩,
     ⟨(blockIndex 191), (blockIndex 210), mark191, mark210, template325, [
       (EN.Certificate.SharedKeys.v32505, maskMove549), (EN.Certificate.SharedKeys.v44881,
       maskMove1116)]⟩,
     ⟨(blockIndex 191), (blockIndex 212), mark191, mark212, template325, [
       (EN.Certificate.SharedKeys.v32506, maskMove549), (EN.Certificate.SharedKeys.v44878,
       maskMove1116)]⟩,
     ⟨(blockIndex 191), (blockIndex 213), mark191, mark213, template325, [
       (EN.Certificate.SharedKeys.v32507, maskMove549), (EN.Certificate.SharedKeys.v44882,
       maskMove1116)]⟩,
     ⟨(blockIndex 191), (blockIndex 214), mark191, mark214, template325, [
       (EN.Certificate.SharedKeys.v32503, maskMove549), (EN.Certificate.SharedKeys.v44879,
       maskMove1116)]⟩,
     ⟨(blockIndex 191), (blockIndex 234), mark191, mark234, template328, [
       (EN.Certificate.SharedKeys.v38407, maskMove569), (EN.Certificate.SharedKeys.v44967,
       maskMove1146)]⟩,
     ⟨(blockIndex 191), (blockIndex 236), mark191, mark236, template328, [
       (EN.Certificate.SharedKeys.v38416, maskMove569), (EN.Certificate.SharedKeys.v44968,
       maskMove1146)]⟩,
     ⟨(blockIndex 191), (blockIndex 237), mark191, mark237, template328, [
       (EN.Certificate.SharedKeys.v38398, maskMove569), (EN.Certificate.SharedKeys.v44969,
       maskMove1145)]⟩,
     ⟨(blockIndex 191), (blockIndex 238), mark191, mark238, template328, [
       (EN.Certificate.SharedKeys.v38425, maskMove569), (EN.Certificate.SharedKeys.v44974,
       maskMove1146)]⟩,
     ⟨(blockIndex 191), (blockIndex 239), mark191, mark239, template328, [
       (EN.Certificate.SharedKeys.v38427, maskMove569), (EN.Certificate.SharedKeys.v44975,
       maskMove1146)]⟩,
     ⟨(blockIndex 191), (blockIndex 240), mark191, mark240, template328, [
       (EN.Certificate.SharedKeys.v38426, maskMove569), (EN.Certificate.SharedKeys.v44971,
       maskMove1146)]⟩,
     ⟨(blockIndex 191), (blockIndex 243), mark191, mark243, template328, [
       (EN.Certificate.SharedKeys.v38423, maskMove569), (EN.Certificate.SharedKeys.v44972,
       maskMove1146)]⟩,
     ⟨(blockIndex 191), (blockIndex 244), mark191, mark244, template329, [
       (EN.Certificate.SharedKeys.v38675, maskMove571), (EN.Certificate.SharedKeys.v45021,
       maskMove1150)]⟩,
     ⟨(blockIndex 191), (blockIndex 246), mark191, mark246, template329, [
       (EN.Certificate.SharedKeys.v38692, maskMove571), (EN.Certificate.SharedKeys.v45022,
       maskMove1150)]⟩,
     ⟨(blockIndex 191), (blockIndex 247), mark191, mark247, template329, [
       (EN.Certificate.SharedKeys.v38665, maskMove571), (EN.Certificate.SharedKeys.v45023,
       maskMove1149)]⟩,
     ⟨(blockIndex 191), (blockIndex 248), mark191, mark248, template329, [
       (EN.Certificate.SharedKeys.v38685, maskMove571), (EN.Certificate.SharedKeys.v45012,
       maskMove1150)]⟩,
     ⟨(blockIndex 191), (blockIndex 249), mark191, mark249, template329, [
       (EN.Certificate.SharedKeys.v38701, maskMove571), (EN.Certificate.SharedKeys.v45028,
       maskMove1150)]⟩,
     ⟨(blockIndex 191), (blockIndex 250), mark191, mark250, template329, [
       (EN.Certificate.SharedKeys.v38703, maskMove571), (EN.Certificate.SharedKeys.v45029,
       maskMove1150)]⟩,
     ⟨(blockIndex 191), (blockIndex 251), mark191, mark251, template329, [
       (EN.Certificate.SharedKeys.v38702, maskMove571), (EN.Certificate.SharedKeys.v45025,
       maskMove1150)]⟩,
     ⟨(blockIndex 191), (blockIndex 254), mark191, mark254, template329, [
       (EN.Certificate.SharedKeys.v38699, maskMove571), (EN.Certificate.SharedKeys.v45026,
       maskMove1150)]⟩,
     ⟨(blockIndex 191), (blockIndex 316), mark191, mark316, template332, [
       (EN.Certificate.SharedKeys.v44059, maskMove626), (EN.Certificate.SharedKeys.v45066,
       maskMove1219)]⟩] (by checked_rfl)

end Representatives9216

namespace Representatives9248


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part014

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0010

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 191), (blockIndex 319), mark191, mark319, template332, [
      (EN.Certificate.SharedKeys.v44052, maskMove626), (EN.Certificate.SharedKeys.v45067,
      maskMove1218)]⟩,
     ⟨(blockIndex 191), (blockIndex 320), mark191, mark320, template332, [
       (EN.Certificate.SharedKeys.v44070, maskMove626), (EN.Certificate.SharedKeys.v45072,
       maskMove1219)]⟩,
     ⟨(blockIndex 191), (blockIndex 322), mark191, mark322, template332, [
       (EN.Certificate.SharedKeys.v44069, maskMove626), (EN.Certificate.SharedKeys.v45069,
       maskMove1219)]⟩,
     ⟨(blockIndex 191), (blockIndex 326), mark191, mark326, template332, [
       (EN.Certificate.SharedKeys.v44067, maskMove626), (EN.Certificate.SharedKeys.v45070,
       maskMove1219)]⟩,
     ⟨(blockIndex 191), (blockIndex 327), mark191, mark327, template333, [
       (EN.Certificate.SharedKeys.v44123, maskMove632), (EN.Certificate.SharedKeys.v45090,
       maskMove1227)]⟩,
     ⟨(blockIndex 191), (blockIndex 330), mark191, mark330, template333, [
       (EN.Certificate.SharedKeys.v44109, maskMove632), (EN.Certificate.SharedKeys.v45091,
       maskMove1226)]⟩,
     ⟨(blockIndex 191), (blockIndex 331), mark191, mark331, template333, [
       (EN.Certificate.SharedKeys.v44116, maskMove632), (EN.Certificate.SharedKeys.v45085,
       maskMove1227)]⟩,
     ⟨(blockIndex 191), (blockIndex 332), mark191, mark332, template333, [
       (EN.Certificate.SharedKeys.v44134, maskMove632), (EN.Certificate.SharedKeys.v45096,
       maskMove1227)]⟩,
     ⟨(blockIndex 191), (blockIndex 334), mark191, mark334, template333, [
       (EN.Certificate.SharedKeys.v44133, maskMove632), (EN.Certificate.SharedKeys.v45093,
       maskMove1227)]⟩,
     ⟨(blockIndex 191), (blockIndex 338), mark191, mark338, template333, [
       (EN.Certificate.SharedKeys.v44131, maskMove632), (EN.Certificate.SharedKeys.v45094,
       maskMove1227)]⟩,
     ⟨(blockIndex 192), (blockIndex 192), mark192, mark192, template323, [
       (EN.Certificate.SharedKeys.v23609, maskMove542), (EN.Certificate.SharedKeys.v44801,
       maskMove1098)]⟩,
     ⟨(blockIndex 192), (blockIndex 193), mark192, mark193, template323, [
       (EN.Certificate.SharedKeys.v23610, maskMove542), (EN.Certificate.SharedKeys.v44802,
       maskMove1098)]⟩,
     ⟨(blockIndex 192), (blockIndex 195), mark192, mark195, template323, [
       (EN.Certificate.SharedKeys.v23608, maskMove543), (EN.Certificate.SharedKeys.v44803,
       maskMove1101)]⟩,
     ⟨(blockIndex 192), (blockIndex 196), mark192, mark196, template324, [
       (EN.Certificate.SharedKeys.v31677, maskMove545), (EN.Certificate.SharedKeys.v44826,
       maskMove1107)]⟩,
     ⟨(blockIndex 192), (blockIndex 197), mark192, mark197, template324, [
       (EN.Certificate.SharedKeys.v31683, maskMove545), (EN.Certificate.SharedKeys.v44834,
       maskMove1107)]⟩,
     ⟨(blockIndex 192), (blockIndex 198), mark192, mark198, template324, [
       (EN.Certificate.SharedKeys.v31684, maskMove546), (EN.Certificate.SharedKeys.v44836,
       maskMove1109)]⟩,
     ⟨(blockIndex 192), (blockIndex 199), mark192, mark199, template324, [
       (EN.Certificate.SharedKeys.v31656, maskMove545), (EN.Certificate.SharedKeys.v44842,
       maskMove1107)]⟩,
     ⟨(blockIndex 192), (blockIndex 200), mark192, mark200, template324, [
       (EN.Certificate.SharedKeys.v31691, maskMove545), (EN.Certificate.SharedKeys.v44848,
       maskMove1107)]⟩,
     ⟨(blockIndex 192), (blockIndex 201), mark192, mark201, template324, [
       (EN.Certificate.SharedKeys.v31692, maskMove545), (EN.Certificate.SharedKeys.v44850,
       maskMove1107)]⟩,
     ⟨(blockIndex 192), (blockIndex 202), mark192, mark202, template324, [
       (EN.Certificate.SharedKeys.v31693, maskMove545), (EN.Certificate.SharedKeys.v44849,
       maskMove1107)]⟩,
     ⟨(blockIndex 192), (blockIndex 203), mark192, mark203, template324, [
       (EN.Certificate.SharedKeys.v31694, maskMove545), (EN.Certificate.SharedKeys.v44851,
       maskMove1107)]⟩,
     ⟨(blockIndex 192), (blockIndex 204), mark192, mark204, template324, [
       (EN.Certificate.SharedKeys.v31664, maskMove545), (EN.Certificate.SharedKeys.v44852,
       maskMove1107)]⟩,
     ⟨(blockIndex 192), (blockIndex 205), mark192, mark205, template325, [
       (EN.Certificate.SharedKeys.v32482, maskMove549), (EN.Certificate.SharedKeys.v44869,
       maskMove1112)]⟩,
     ⟨(blockIndex 192), (blockIndex 206), mark192, mark206, template325, [
       (EN.Certificate.SharedKeys.v32491, maskMove549), (EN.Certificate.SharedKeys.v44877,
       maskMove1112)]⟩,
     ⟨(blockIndex 192), (blockIndex 207), mark192, mark207, template325, [
       (EN.Certificate.SharedKeys.v32492, maskMove550), (EN.Certificate.SharedKeys.v44879,
       maskMove1114)]⟩,
     ⟨(blockIndex 192), (blockIndex 208), mark192, mark208, template325, [
       (EN.Certificate.SharedKeys.v32473, maskMove549), (EN.Certificate.SharedKeys.v44881,
       maskMove1115)]⟩,
     ⟨(blockIndex 192), (blockIndex 209), mark192, mark209, template325, [
       (EN.Certificate.SharedKeys.v32499, maskMove549), (EN.Certificate.SharedKeys.v44872,
       maskMove1115)]⟩,
     ⟨(blockIndex 192), (blockIndex 210), mark192, mark210, template325, [
       (EN.Certificate.SharedKeys.v32517, maskMove549), (EN.Certificate.SharedKeys.v44883,
       maskMove1112)]⟩,
     ⟨(blockIndex 192), (blockIndex 211), mark192, mark211, template325, [
       (EN.Certificate.SharedKeys.v32518, maskMove549), (EN.Certificate.SharedKeys.v44885,
       maskMove1112)]⟩,
     ⟨(blockIndex 192), (blockIndex 212), mark192, mark212, template325, [
       (EN.Certificate.SharedKeys.v32519, maskMove549), (EN.Certificate.SharedKeys.v44884,
       maskMove1112)]⟩,
     ⟨(blockIndex 192), (blockIndex 213), mark192, mark213, template325, [
       (EN.Certificate.SharedKeys.v32520, maskMove549), (EN.Certificate.SharedKeys.v44886,
       maskMove1112)]⟩,
     ⟨(blockIndex 192), (blockIndex 214), mark192, mark214, template325, [
       (EN.Certificate.SharedKeys.v32510, maskMove549), (EN.Certificate.SharedKeys.v44887,
       maskMove1112)]⟩] (by checked_rfl)

end Representatives9248

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives9280


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0010

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 192), (blockIndex 234), mark192, mark234, template328, [
      (EN.Certificate.SharedKeys.v38410, maskMove569), (EN.Certificate.SharedKeys.v44983,
      maskMove1145)]⟩,
     ⟨(blockIndex 192), (blockIndex 236), mark192, mark236, template328, [
       (EN.Certificate.SharedKeys.v38419, maskMove569), (EN.Certificate.SharedKeys.v44990,
       maskMove1145)]⟩,
     ⟨(blockIndex 192), (blockIndex 237), mark192, mark237, template328, [
       (EN.Certificate.SharedKeys.v38401, maskMove569), (EN.Certificate.SharedKeys.v44974,
       maskMove1145)]⟩,
     ⟨(blockIndex 192), (blockIndex 238), mark192, mark238, template328, [
       (EN.Certificate.SharedKeys.v38437, maskMove569), (EN.Certificate.SharedKeys.v45007,
       maskMove1145)]⟩,
     ⟨(blockIndex 192), (blockIndex 239), mark192, mark239, template328, [
       (EN.Certificate.SharedKeys.v38439, maskMove569), (EN.Certificate.SharedKeys.v45008,
       maskMove1145)]⟩,
     ⟨(blockIndex 192), (blockIndex 240), mark192, mark240, template328, [
       (EN.Certificate.SharedKeys.v38438, maskMove569), (EN.Certificate.SharedKeys.v45001,
       maskMove1145)]⟩,
     ⟨(blockIndex 192), (blockIndex 243), mark192, mark243, template328, [
       (EN.Certificate.SharedKeys.v38430, maskMove569), (EN.Certificate.SharedKeys.v44996,
       maskMove1145)]⟩,
     ⟨(blockIndex 192), (blockIndex 244), mark192, mark244, template329, [
       (EN.Certificate.SharedKeys.v38678, maskMove571), (EN.Certificate.SharedKeys.v45037,
       maskMove1149)]⟩,
     ⟨(blockIndex 192), (blockIndex 246), mark192, mark246, template329, [
       (EN.Certificate.SharedKeys.v38695, maskMove571), (EN.Certificate.SharedKeys.v45044,
       maskMove1149)]⟩,
     ⟨(blockIndex 192), (blockIndex 247), mark192, mark247, template329, [
       (EN.Certificate.SharedKeys.v38668, maskMove571), (EN.Certificate.SharedKeys.v45028,
       maskMove1149)]⟩,
     ⟨(blockIndex 192), (blockIndex 248), mark192, mark248, template329, [
       (EN.Certificate.SharedKeys.v38688, maskMove571), (EN.Certificate.SharedKeys.v45018,
       maskMove1149)]⟩,
     ⟨(blockIndex 192), (blockIndex 249), mark192, mark249, template329, [
       (EN.Certificate.SharedKeys.v38713, maskMove571), (EN.Certificate.SharedKeys.v45061,
       maskMove1149)]⟩,
     ⟨(blockIndex 192), (blockIndex 250), mark192, mark250, template329, [
       (EN.Certificate.SharedKeys.v38715, maskMove571), (EN.Certificate.SharedKeys.v45062,
       maskMove1149)]⟩,
     ⟨(blockIndex 192), (blockIndex 251), mark192, mark251, template329, [
       (EN.Certificate.SharedKeys.v38714, maskMove571), (EN.Certificate.SharedKeys.v45055,
       maskMove1149)]⟩,
     ⟨(blockIndex 192), (blockIndex 254), mark192, mark254, template329, [
       (EN.Certificate.SharedKeys.v38706, maskMove571), (EN.Certificate.SharedKeys.v45050,
       maskMove1149)]⟩,
     ⟨(blockIndex 192), (blockIndex 255), mark192, mark255, template334, [
       (EN.Certificate.SharedKeys.v31686, maskMove584), (EN.Certificate.SharedKeys.v44837,
       maskMove1169)]⟩,
     ⟨(blockIndex 192), (blockIndex 257), mark192, mark257, template334, [
       (EN.Certificate.SharedKeys.v31679, maskMove584), (EN.Certificate.SharedKeys.v44828,
       maskMove1169)]⟩,
     ⟨(blockIndex 192), (blockIndex 258), mark192, mark258, template334, [
       (EN.Certificate.SharedKeys.v31658, maskMove584), (EN.Certificate.SharedKeys.v44844,
       maskMove1169)]⟩,
     ⟨(blockIndex 192), (blockIndex 259), mark192, mark259, template334, [
       (EN.Certificate.SharedKeys.v31697, maskMove584), (EN.Certificate.SharedKeys.v44858,
       maskMove1169)]⟩,
     ⟨(blockIndex 192), (blockIndex 260), mark192, mark260, template334, [
       (EN.Certificate.SharedKeys.v31694, maskMove584), (EN.Certificate.SharedKeys.v44851,
       maskMove1169)]⟩,
     ⟨(blockIndex 192), (blockIndex 262), mark192, mark262, template334, [
       (EN.Certificate.SharedKeys.v31696, maskMove584), (EN.Certificate.SharedKeys.v44855,
       maskMove1169)]⟩,
     ⟨(blockIndex 192), (blockIndex 263), mark192, mark263, template334, [
       (EN.Certificate.SharedKeys.v31666, maskMove584), (EN.Certificate.SharedKeys.v44859,
       maskMove1169)]⟩,
     ⟨(blockIndex 192), (blockIndex 264), mark192, mark264, template335, [
       (EN.Certificate.SharedKeys.v32494, maskMove586), (EN.Certificate.SharedKeys.v44880,
       maskMove1171)]⟩,
     ⟨(blockIndex 192), (blockIndex 266), mark192, mark266, template335, [
       (EN.Certificate.SharedKeys.v32484, maskMove586), (EN.Certificate.SharedKeys.v44871,
       maskMove1171)]⟩,
     ⟨(blockIndex 192), (blockIndex 267), mark192, mark267, template335, [
       (EN.Certificate.SharedKeys.v32475, maskMove586), (EN.Certificate.SharedKeys.v44882,
       maskMove1172)]⟩,
     ⟨(blockIndex 192), (blockIndex 268), mark192, mark268, template335, [
       (EN.Certificate.SharedKeys.v32501, maskMove586), (EN.Certificate.SharedKeys.v44873,
       maskMove1172)]⟩,
     ⟨(blockIndex 192), (blockIndex 269), mark192, mark269, template335, [
       (EN.Certificate.SharedKeys.v32523, maskMove586), (EN.Certificate.SharedKeys.v44891,
       maskMove1171)]⟩,
     ⟨(blockIndex 192), (blockIndex 270), mark192, mark270, template335, [
       (EN.Certificate.SharedKeys.v32520, maskMove586), (EN.Certificate.SharedKeys.v44886,
       maskMove1171)]⟩,
     ⟨(blockIndex 192), (blockIndex 272), mark192, mark272, template335, [
       (EN.Certificate.SharedKeys.v32522, maskMove586), (EN.Certificate.SharedKeys.v44890,
       maskMove1171)]⟩,
     ⟨(blockIndex 192), (blockIndex 273), mark192, mark273, template335, [
       (EN.Certificate.SharedKeys.v32512, maskMove586), (EN.Certificate.SharedKeys.v44888,
       maskMove1172)]⟩,
     ⟨(blockIndex 192), (blockIndex 274), mark192, mark274, template336, [
       (EN.Certificate.SharedKeys.v38412, maskMove594), (EN.Certificate.SharedKeys.v44984,
       maskMove1185)]⟩,
     ⟨(blockIndex 192), (blockIndex 275), mark192, mark275, template336, [
       (EN.Certificate.SharedKeys.v38421, maskMove594), (EN.Certificate.SharedKeys.v44991,
       maskMove1185)]⟩] (by checked_rfl)

end Representatives9280

namespace Representatives9312


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0010

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 192), (blockIndex 276), mark192, mark276, template336, [
      (EN.Certificate.SharedKeys.v38414, maskMove595), (EN.Certificate.SharedKeys.v44985,
      maskMove1186)]⟩,
     ⟨(blockIndex 192), (blockIndex 277), mark192, mark277, template336, [
       (EN.Certificate.SharedKeys.v38403, maskMove594), (EN.Certificate.SharedKeys.v44975,
       maskMove1185)]⟩,
     ⟨(blockIndex 192), (blockIndex 278), mark192, mark278, template336, [
       (EN.Certificate.SharedKeys.v38444, maskMove594), (EN.Certificate.SharedKeys.v45009,
       maskMove1185)]⟩,
     ⟨(blockIndex 192), (blockIndex 279), mark192, mark279, template336, [
       (EN.Certificate.SharedKeys.v38439, maskMove594), (EN.Certificate.SharedKeys.v45008,
       maskMove1185)]⟩,
     ⟨(blockIndex 192), (blockIndex 280), mark192, mark280, template336, [
       (EN.Certificate.SharedKeys.v38441, maskMove594), (EN.Certificate.SharedKeys.v45002,
       maskMove1185)]⟩,
     ⟨(blockIndex 192), (blockIndex 281), mark192, mark281, template336, [
       (EN.Certificate.SharedKeys.v38445, maskMove594), (EN.Certificate.SharedKeys.v45010,
       maskMove1185)]⟩,
     ⟨(blockIndex 192), (blockIndex 282), mark192, mark282, template336, [
       (EN.Certificate.SharedKeys.v38443, maskMove595), (EN.Certificate.SharedKeys.v45003,
       maskMove1186)]⟩,
     ⟨(blockIndex 192), (blockIndex 283), mark192, mark283, template336, [
       (EN.Certificate.SharedKeys.v38432, maskMove594), (EN.Certificate.SharedKeys.v44997,
       maskMove1185)]⟩,
     ⟨(blockIndex 192), (blockIndex 284), mark192, mark284, template337, [
       (EN.Certificate.SharedKeys.v38680, maskMove598), (EN.Certificate.SharedKeys.v45038,
       maskMove1189)]⟩,
     ⟨(blockIndex 192), (blockIndex 285), mark192, mark285, template337, [
       (EN.Certificate.SharedKeys.v38697, maskMove598), (EN.Certificate.SharedKeys.v45045,
       maskMove1189)]⟩,
     ⟨(blockIndex 192), (blockIndex 286), mark192, mark286, template337, [
       (EN.Certificate.SharedKeys.v38682, maskMove599), (EN.Certificate.SharedKeys.v45039,
       maskMove1190)]⟩,
     ⟨(blockIndex 192), (blockIndex 287), mark192, mark287, template337, [
       (EN.Certificate.SharedKeys.v38670, maskMove598), (EN.Certificate.SharedKeys.v45029,
       maskMove1189)]⟩,
     ⟨(blockIndex 192), (blockIndex 288), mark192, mark288, template337, [
       (EN.Certificate.SharedKeys.v38690, maskMove598), (EN.Certificate.SharedKeys.v45019,
       maskMove1189)]⟩,
     ⟨(blockIndex 192), (blockIndex 289), mark192, mark289, template337, [
       (EN.Certificate.SharedKeys.v38720, maskMove598), (EN.Certificate.SharedKeys.v45063,
       maskMove1189)]⟩,
     ⟨(blockIndex 192), (blockIndex 290), mark192, mark290, template337, [
       (EN.Certificate.SharedKeys.v38715, maskMove598), (EN.Certificate.SharedKeys.v45062,
       maskMove1189)]⟩,
     ⟨(blockIndex 192), (blockIndex 291), mark192, mark291, template337, [
       (EN.Certificate.SharedKeys.v38717, maskMove598), (EN.Certificate.SharedKeys.v45056,
       maskMove1189)]⟩,
     ⟨(blockIndex 192), (blockIndex 292), mark192, mark292, template337, [
       (EN.Certificate.SharedKeys.v38721, maskMove598), (EN.Certificate.SharedKeys.v45064,
       maskMove1189)]⟩,
     ⟨(blockIndex 192), (blockIndex 293), mark192, mark293, template337, [
       (EN.Certificate.SharedKeys.v38719, maskMove599), (EN.Certificate.SharedKeys.v45057,
       maskMove1190)]⟩,
     ⟨(blockIndex 192), (blockIndex 294), mark192, mark294, template337, [
       (EN.Certificate.SharedKeys.v38708, maskMove598), (EN.Certificate.SharedKeys.v45051,
       maskMove1189)]⟩,
     ⟨(blockIndex 192), (blockIndex 316), mark192, mark316, template332, [
       (EN.Certificate.SharedKeys.v44064, maskMove626), (EN.Certificate.SharedKeys.v45078,
       maskMove1218)]⟩,
     ⟨(blockIndex 192), (blockIndex 318), mark192, mark318, template332, [
       (EN.Certificate.SharedKeys.v44065, maskMove627), (EN.Certificate.SharedKeys.v45079,
       maskMove1220)]⟩,
     ⟨(blockIndex 192), (blockIndex 319), mark192, mark319, template332, [
       (EN.Certificate.SharedKeys.v44056, maskMove626), (EN.Certificate.SharedKeys.v45072,
       maskMove1218)]⟩,
     ⟨(blockIndex 192), (blockIndex 320), mark192, mark320, template332, [
       (EN.Certificate.SharedKeys.v44082, maskMove626), (EN.Certificate.SharedKeys.v45082,
       maskMove1218)]⟩,
     ⟨(blockIndex 192), (blockIndex 321), mark192, mark321, template332, [
       (EN.Certificate.SharedKeys.v44083, maskMove626), (EN.Certificate.SharedKeys.v45083,
       maskMove1218)]⟩,
     ⟨(blockIndex 192), (blockIndex 322), mark192, mark322, template332, [
       (EN.Certificate.SharedKeys.v44080, maskMove626), (EN.Certificate.SharedKeys.v45078,
       maskMove1221)]⟩,
     ⟨(blockIndex 192), (blockIndex 325), mark192, mark325, template332, [
       (EN.Certificate.SharedKeys.v44081, maskMove627), (EN.Certificate.SharedKeys.v45079,
       maskMove1222)]⟩,
     ⟨(blockIndex 192), (blockIndex 326), mark192, mark326, template332, [
       (EN.Certificate.SharedKeys.v44074, maskMove626), (EN.Certificate.SharedKeys.v45072,
       maskMove1221)]⟩,
     ⟨(blockIndex 192), (blockIndex 327), mark192, mark327, template333, [
       (EN.Certificate.SharedKeys.v44128, maskMove632), (EN.Certificate.SharedKeys.v45102,
       maskMove1226)]⟩,
     ⟨(blockIndex 192), (blockIndex 329), mark192, mark329, template333, [
       (EN.Certificate.SharedKeys.v44129, maskMove633), (EN.Certificate.SharedKeys.v45103,
       maskMove1228)]⟩,
     ⟨(blockIndex 192), (blockIndex 330), mark192, mark330, template333, [
       (EN.Certificate.SharedKeys.v44113, maskMove632), (EN.Certificate.SharedKeys.v45096,
       maskMove1226)]⟩,
     ⟨(blockIndex 192), (blockIndex 331), mark192, mark331, template333, [
       (EN.Certificate.SharedKeys.v44120, maskMove632), (EN.Certificate.SharedKeys.v45088,
       maskMove1226)]⟩,
     ⟨(blockIndex 192), (blockIndex 332), mark192, mark332, template333, [
       (EN.Certificate.SharedKeys.v44146, maskMove632), (EN.Certificate.SharedKeys.v45106,
       maskMove1226)]⟩] (by checked_rfl)

end Representatives9312

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives9344


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part014

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0010

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 192), (blockIndex 333), mark192, mark333, template333, [
      (EN.Certificate.SharedKeys.v44147, maskMove632), (EN.Certificate.SharedKeys.v45107,
      maskMove1226)]⟩,
     ⟨(blockIndex 192), (blockIndex 334), mark192, mark334, template333, [
       (EN.Certificate.SharedKeys.v44144, maskMove632), (EN.Certificate.SharedKeys.v45102,
       maskMove1229)]⟩,
     ⟨(blockIndex 192), (blockIndex 337), mark192, mark337, template333, [
       (EN.Certificate.SharedKeys.v44145, maskMove633), (EN.Certificate.SharedKeys.v45103,
       maskMove1230)]⟩,
     ⟨(blockIndex 192), (blockIndex 338), mark192, mark338, template333, [
       (EN.Certificate.SharedKeys.v44138, maskMove632), (EN.Certificate.SharedKeys.v45096,
       maskMove1229)]⟩,
     ⟨(blockIndex 195), (blockIndex 195), mark195, mark195, template323, [
       (EN.Certificate.SharedKeys.v23607, maskMove542), (EN.Certificate.SharedKeys.v44802,
       maskMove1100)]⟩,
     ⟨(blockIndex 195), (blockIndex 196), mark195, mark196, template324, [
       (EN.Certificate.SharedKeys.v31668, maskMove545), (EN.Certificate.SharedKeys.v44830,
       maskMove1107)]⟩,
     ⟨(blockIndex 195), (blockIndex 197), mark195, mark197, template324, [
       (EN.Certificate.SharedKeys.v31669, maskMove545), (EN.Certificate.SharedKeys.v44839,
       maskMove1107)]⟩,
     ⟨(blockIndex 195), (blockIndex 199), mark195, mark199, template324, [
       (EN.Certificate.SharedKeys.v31652, maskMove545), (EN.Certificate.SharedKeys.v44847,
       maskMove1107)]⟩,
     ⟨(blockIndex 195), (blockIndex 200), mark195, mark200, template324, [
       (EN.Certificate.SharedKeys.v31671, maskMove545), (EN.Certificate.SharedKeys.v44853,
       maskMove1107)]⟩,
     ⟨(blockIndex 195), (blockIndex 202), mark195, mark202, template324, [
       (EN.Certificate.SharedKeys.v31672, maskMove545), (EN.Certificate.SharedKeys.v44857,
       maskMove1107)]⟩,
     ⟨(blockIndex 195), (blockIndex 203), mark195, mark203, template324, [
       (EN.Certificate.SharedKeys.v31673, maskMove545), (EN.Certificate.SharedKeys.v44860,
       maskMove1107)]⟩,
     ⟨(blockIndex 195), (blockIndex 204), mark195, mark204, template324, [
       (EN.Certificate.SharedKeys.v31660, maskMove545), (EN.Certificate.SharedKeys.v44863,
       maskMove1107)]⟩,
     ⟨(blockIndex 195), (blockIndex 205), mark195, mark205, template325, [
       (EN.Certificate.SharedKeys.v32481, maskMove549), (EN.Certificate.SharedKeys.v44873,
       maskMove1112)]⟩,
     ⟨(blockIndex 195), (blockIndex 206), mark195, mark206, template325, [
       (EN.Certificate.SharedKeys.v32490, maskMove549), (EN.Certificate.SharedKeys.v44882,
       maskMove1112)]⟩,
     ⟨(blockIndex 195), (blockIndex 208), mark195, mark208, template325, [
       (EN.Certificate.SharedKeys.v32472, maskMove549), (EN.Certificate.SharedKeys.v44880,
       maskMove1115)]⟩,
     ⟨(blockIndex 195), (blockIndex 209), mark195, mark209, template325, [
       (EN.Certificate.SharedKeys.v32498, maskMove549), (EN.Certificate.SharedKeys.v44871,
       maskMove1115)]⟩,
     ⟨(blockIndex 195), (blockIndex 210), mark195, mark210, template325, [
       (EN.Certificate.SharedKeys.v32514, maskMove549), (EN.Certificate.SharedKeys.v44888,
       maskMove1112)]⟩,
     ⟨(blockIndex 195), (blockIndex 212), mark195, mark212, template325, [
       (EN.Certificate.SharedKeys.v32515, maskMove549), (EN.Certificate.SharedKeys.v44890,
       maskMove1115)]⟩,
     ⟨(blockIndex 195), (blockIndex 213), mark195, mark213, template325, [
       (EN.Certificate.SharedKeys.v32516, maskMove549), (EN.Certificate.SharedKeys.v44892,
       maskMove1112)]⟩,
     ⟨(blockIndex 195), (blockIndex 214), mark195, mark214, template325, [
       (EN.Certificate.SharedKeys.v32509, maskMove549), (EN.Certificate.SharedKeys.v44886,
       maskMove1115)]⟩,
     ⟨(blockIndex 195), (blockIndex 234), mark195, mark234, template328, [
       (EN.Certificate.SharedKeys.v38409, maskMove569), (EN.Certificate.SharedKeys.v44982,
       maskMove1145)]⟩,
     ⟨(blockIndex 195), (blockIndex 236), mark195, mark236, template328, [
       (EN.Certificate.SharedKeys.v38418, maskMove569), (EN.Certificate.SharedKeys.v44989,
       maskMove1145)]⟩,
     ⟨(blockIndex 195), (blockIndex 237), mark195, mark237, template328, [
       (EN.Certificate.SharedKeys.v38400, maskMove569), (EN.Certificate.SharedKeys.v44973,
       maskMove1145)]⟩,
     ⟨(blockIndex 195), (blockIndex 238), mark195, mark238, template328, [
       (EN.Certificate.SharedKeys.v38434, maskMove569), (EN.Certificate.SharedKeys.v45005,
       maskMove1145)]⟩,
     ⟨(blockIndex 195), (blockIndex 239), mark195, mark239, template328, [
       (EN.Certificate.SharedKeys.v38436, maskMove569), (EN.Certificate.SharedKeys.v45006,
       maskMove1145)]⟩,
     ⟨(blockIndex 195), (blockIndex 240), mark195, mark240, template328, [
       (EN.Certificate.SharedKeys.v38435, maskMove569), (EN.Certificate.SharedKeys.v45000,
       maskMove1145)]⟩,
     ⟨(blockIndex 195), (blockIndex 243), mark195, mark243, template328, [
       (EN.Certificate.SharedKeys.v38429, maskMove569), (EN.Certificate.SharedKeys.v44995,
       maskMove1145)]⟩,
     ⟨(blockIndex 195), (blockIndex 244), mark195, mark244, template329, [
       (EN.Certificate.SharedKeys.v38677, maskMove571), (EN.Certificate.SharedKeys.v45036,
       maskMove1149)]⟩,
     ⟨(blockIndex 195), (blockIndex 246), mark195, mark246, template329, [
       (EN.Certificate.SharedKeys.v38694, maskMove571), (EN.Certificate.SharedKeys.v45043,
       maskMove1149)]⟩,
     ⟨(blockIndex 195), (blockIndex 247), mark195, mark247, template329, [
       (EN.Certificate.SharedKeys.v38667, maskMove571), (EN.Certificate.SharedKeys.v45027,
       maskMove1149)]⟩,
     ⟨(blockIndex 195), (blockIndex 248), mark195, mark248, template329, [
       (EN.Certificate.SharedKeys.v38687, maskMove571), (EN.Certificate.SharedKeys.v45017,
       maskMove1149)]⟩,
     ⟨(blockIndex 195), (blockIndex 249), mark195, mark249, template329, [
       (EN.Certificate.SharedKeys.v38710, maskMove571), (EN.Certificate.SharedKeys.v45059,
       maskMove1149)]⟩] (by checked_rfl)

end Representatives9344

namespace Representatives9376


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part014

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0010

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 195), (blockIndex 250), mark195, mark250, template329, [
      (EN.Certificate.SharedKeys.v38712, maskMove571), (EN.Certificate.SharedKeys.v45060,
      maskMove1149)]⟩,
     ⟨(blockIndex 195), (blockIndex 251), mark195, mark251, template329, [
       (EN.Certificate.SharedKeys.v38711, maskMove571), (EN.Certificate.SharedKeys.v45054,
       maskMove1149)]⟩,
     ⟨(blockIndex 195), (blockIndex 254), mark195, mark254, template329, [
       (EN.Certificate.SharedKeys.v38705, maskMove571), (EN.Certificate.SharedKeys.v45049,
       maskMove1149)]⟩,
     ⟨(blockIndex 195), (blockIndex 316), mark195, mark316, template332, [
       (EN.Certificate.SharedKeys.v44061, maskMove626), (EN.Certificate.SharedKeys.v45077,
       maskMove1218)]⟩,
     ⟨(blockIndex 195), (blockIndex 319), mark195, mark319, template332, [
       (EN.Certificate.SharedKeys.v44054, maskMove626), (EN.Certificate.SharedKeys.v45071,
       maskMove1218)]⟩,
     ⟨(blockIndex 195), (blockIndex 320), mark195, mark320, template332, [
       (EN.Certificate.SharedKeys.v44077, maskMove626), (EN.Certificate.SharedKeys.v45081,
       maskMove1218)]⟩,
     ⟨(blockIndex 195), (blockIndex 322), mark195, mark322, template332, [
       (EN.Certificate.SharedKeys.v44076, maskMove626), (EN.Certificate.SharedKeys.v45077,
       maskMove1221)]⟩,
     ⟨(blockIndex 195), (blockIndex 326), mark195, mark326, template332, [
       (EN.Certificate.SharedKeys.v44072, maskMove626), (EN.Certificate.SharedKeys.v45071,
       maskMove1221)]⟩,
     ⟨(blockIndex 195), (blockIndex 327), mark195, mark327, template333, [
       (EN.Certificate.SharedKeys.v44125, maskMove632), (EN.Certificate.SharedKeys.v45101,
       maskMove1226)]⟩,
     ⟨(blockIndex 195), (blockIndex 330), mark195, mark330, template333, [
       (EN.Certificate.SharedKeys.v44111, maskMove632), (EN.Certificate.SharedKeys.v45095,
       maskMove1226)]⟩,
     ⟨(blockIndex 195), (blockIndex 331), mark195, mark331, template333, [
       (EN.Certificate.SharedKeys.v44118, maskMove632), (EN.Certificate.SharedKeys.v45087,
       maskMove1226)]⟩,
     ⟨(blockIndex 195), (blockIndex 332), mark195, mark332, template333, [
       (EN.Certificate.SharedKeys.v44141, maskMove632), (EN.Certificate.SharedKeys.v45105,
       maskMove1226)]⟩,
     ⟨(blockIndex 195), (blockIndex 334), mark195, mark334, template333, [
       (EN.Certificate.SharedKeys.v44140, maskMove632), (EN.Certificate.SharedKeys.v45101,
       maskMove1229)]⟩,
     ⟨(blockIndex 195), (blockIndex 338), mark195, mark338, template333, [
       (EN.Certificate.SharedKeys.v44136, maskMove632), (EN.Certificate.SharedKeys.v45095,
       maskMove1229)]⟩,
     ⟨(blockIndex 196), (blockIndex 196), mark196, mark196, template338, [
       (EN.Certificate.SharedKeys.v23837, maskMove551), (EN.Certificate.SharedKeys.v44823,
       maskMove1117)]⟩,
     ⟨(blockIndex 196), (blockIndex 197), mark196, mark197, template338, [
       (EN.Certificate.SharedKeys.v23842, maskMove551), (EN.Certificate.SharedKeys.v44826,
       maskMove1117)]⟩,
     ⟨(blockIndex 196), (blockIndex 199), mark196, mark199, template338, [
       (EN.Certificate.SharedKeys.v23840, maskMove551), (EN.Certificate.SharedKeys.v44827,
       maskMove1117)]⟩,
     ⟨(blockIndex 196), (blockIndex 200), mark196, mark200, template338, [
       (EN.Certificate.SharedKeys.v23838, maskMove551), (EN.Certificate.SharedKeys.v44824,
       maskMove1117)]⟩,
     ⟨(blockIndex 196), (blockIndex 202), mark196, mark202, template338, [
       (EN.Certificate.SharedKeys.v23839, maskMove552), (EN.Certificate.SharedKeys.v44825,
       maskMove1118)]⟩,
     ⟨(blockIndex 196), (blockIndex 203), mark196, mark203, template338, [
       (EN.Certificate.SharedKeys.v23843, maskMove551), (EN.Certificate.SharedKeys.v44828,
       maskMove1117)]⟩,
     ⟨(blockIndex 196), (blockIndex 204), mark196, mark204, template338, [
       (EN.Certificate.SharedKeys.v23841, maskMove552), (EN.Certificate.SharedKeys.v44829,
       maskMove1118)]⟩,
     ⟨(blockIndex 196), (blockIndex 205), mark196, mark205, template339, [
       (EN.Certificate.SharedKeys.v32958, maskMove554), (EN.Certificate.SharedKeys.v44926,
       maskMove1121)]⟩,
     ⟨(blockIndex 196), (blockIndex 206), mark196, mark206, template339, [
       (EN.Certificate.SharedKeys.v32965, maskMove554), (EN.Certificate.SharedKeys.v44927,
       maskMove1120)]⟩,
     ⟨(blockIndex 196), (blockIndex 208), mark196, mark208, template339, [
       (EN.Certificate.SharedKeys.v32962, maskMove554), (EN.Certificate.SharedKeys.v44929,
       maskMove1120)]⟩,
     ⟨(blockIndex 196), (blockIndex 209), mark196, mark209, template339, [
       (EN.Certificate.SharedKeys.v32966, maskMove554), (EN.Certificate.SharedKeys.v44928,
       maskMove1120)]⟩,
     ⟨(blockIndex 196), (blockIndex 210), mark196, mark210, template339, [
       (EN.Certificate.SharedKeys.v32959, maskMove554), (EN.Certificate.SharedKeys.v44927,
       maskMove1121)]⟩,
     ⟨(blockIndex 196), (blockIndex 212), mark196, mark212, template339, [
       (EN.Certificate.SharedKeys.v32960, maskMove554), (EN.Certificate.SharedKeys.v44928,
       maskMove1121)]⟩,
     ⟨(blockIndex 196), (blockIndex 213), mark196, mark213, template339, [
       (EN.Certificate.SharedKeys.v32967, maskMove554), (EN.Certificate.SharedKeys.v44930,
       maskMove1121)]⟩,
     ⟨(blockIndex 196), (blockIndex 214), mark196, mark214, template339, [
       (EN.Certificate.SharedKeys.v32963, maskMove554), (EN.Certificate.SharedKeys.v44931,
       maskMove1121)]⟩,
     ⟨(blockIndex 196), (blockIndex 215), mark196, mark215, template340, [
       (EN.Certificate.SharedKeys.v31753, maskMove563), (EN.Certificate.SharedKeys.v45108,
       maskMove1134)]⟩,
     ⟨(blockIndex 196), (blockIndex 216), mark196, mark216, template340, [
       (EN.Certificate.SharedKeys.v31756, maskMove563), (EN.Certificate.SharedKeys.v45109,
       maskMove1132)]⟩,
     ⟨(blockIndex 196), (blockIndex 217), mark196, mark217, template340, [
       (EN.Certificate.SharedKeys.v31759, maskMove563), (EN.Certificate.SharedKeys.v45111,
       maskMove1132)]⟩] (by checked_rfl)

end Representatives9376

end EN.Certificate.ReplayFlagActions.Block341
end
end
end
end

/- ENReplay.Batches.GroupedProofsBlock341.B0021 -/
section
section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives9408


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0010

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 196), (blockIndex 218), mark196, mark218, template340, [
      (EN.Certificate.SharedKeys.v31734, maskMove563), (EN.Certificate.SharedKeys.v45110,
      maskMove1132)]⟩,
     ⟨(blockIndex 196), (blockIndex 219), mark196, mark219, template340, [
       (EN.Certificate.SharedKeys.v31749, maskMove563), (EN.Certificate.SharedKeys.v45109,
       maskMove1134)]⟩,
     ⟨(blockIndex 196), (blockIndex 220), mark196, mark220, template340, [
       (EN.Certificate.SharedKeys.v31754, maskMove563), (EN.Certificate.SharedKeys.v45111,
       maskMove1134)]⟩,
     ⟨(blockIndex 196), (blockIndex 221), mark196, mark221, template340, [
       (EN.Certificate.SharedKeys.v31757, maskMove563), (EN.Certificate.SharedKeys.v45113,
       maskMove1134)]⟩,
     ⟨(blockIndex 196), (blockIndex 222), mark196, mark222, template340, [
       (EN.Certificate.SharedKeys.v31758, maskMove563), (EN.Certificate.SharedKeys.v45112,
       maskMove1134)]⟩,
     ⟨(blockIndex 196), (blockIndex 223), mark196, mark223, template340, [
       (EN.Certificate.SharedKeys.v31741, maskMove563), (EN.Certificate.SharedKeys.v45114,
       maskMove1134)]⟩,
     ⟨(blockIndex 196), (blockIndex 224), mark196, mark224, template341, [
       (EN.Certificate.SharedKeys.v38954, maskMove565), (EN.Certificate.SharedKeys.v45171,
       maskMove1138)]⟩,
     ⟨(blockIndex 196), (blockIndex 225), mark196, mark225, template341, [
       (EN.Certificate.SharedKeys.v38961, maskMove565), (EN.Certificate.SharedKeys.v45172,
       maskMove1138)]⟩,
     ⟨(blockIndex 196), (blockIndex 226), mark196, mark226, template341, [
       (EN.Certificate.SharedKeys.v38963, maskMove565), (EN.Certificate.SharedKeys.v45175,
       maskMove1138)]⟩,
     ⟨(blockIndex 196), (blockIndex 227), mark196, mark227, template341, [
       (EN.Certificate.SharedKeys.v38958, maskMove565), (EN.Certificate.SharedKeys.v45174,
       maskMove1138)]⟩,
     ⟨(blockIndex 196), (blockIndex 228), mark196, mark228, template341, [
       (EN.Certificate.SharedKeys.v38962, maskMove565), (EN.Certificate.SharedKeys.v45173,
       maskMove1138)]⟩,
     ⟨(blockIndex 196), (blockIndex 229), mark196, mark229, template341, [
       (EN.Certificate.SharedKeys.v38955, maskMove565), (EN.Certificate.SharedKeys.v45176,
       maskMove1138)]⟩,
     ⟨(blockIndex 196), (blockIndex 230), mark196, mark230, template341, [
       (EN.Certificate.SharedKeys.v38956, maskMove565), (EN.Certificate.SharedKeys.v45178,
       maskMove1138)]⟩,
     ⟨(blockIndex 196), (blockIndex 231), mark196, mark231, template341, [
       (EN.Certificate.SharedKeys.v38965, maskMove565), (EN.Certificate.SharedKeys.v45180,
       maskMove1138)]⟩,
     ⟨(blockIndex 196), (blockIndex 232), mark196, mark232, template341, [
       (EN.Certificate.SharedKeys.v38964, maskMove565), (EN.Certificate.SharedKeys.v45179,
       maskMove1138)]⟩,
     ⟨(blockIndex 196), (blockIndex 233), mark196, mark233, template341, [
       (EN.Certificate.SharedKeys.v38959, maskMove565), (EN.Certificate.SharedKeys.v45182,
       maskMove1138)]⟩,
     ⟨(blockIndex 196), (blockIndex 234), mark196, mark234, template342, [
       (EN.Certificate.SharedKeys.v33674, maskMove572), (EN.Certificate.SharedKeys.v45171,
       maskMove1151)]⟩,
     ⟨(blockIndex 196), (blockIndex 235), mark196, mark235, template342, [
       (EN.Certificate.SharedKeys.v33681, maskMove572), (EN.Certificate.SharedKeys.v45176,
       maskMove1151)]⟩,
     ⟨(blockIndex 196), (blockIndex 236), mark196, mark236, template342, [
       (EN.Certificate.SharedKeys.v33684, maskMove572), (EN.Certificate.SharedKeys.v45178,
       maskMove1151)]⟩,
     ⟨(blockIndex 196), (blockIndex 237), mark196, mark237, template342, [
       (EN.Certificate.SharedKeys.v33678, maskMove572), (EN.Certificate.SharedKeys.v45177,
       maskMove1151)]⟩,
     ⟨(blockIndex 196), (blockIndex 238), mark196, mark238, template342, [
       (EN.Certificate.SharedKeys.v33663, maskMove572), (EN.Certificate.SharedKeys.v45172,
       maskMove1151)]⟩,
     ⟨(blockIndex 196), (blockIndex 239), mark196, mark239, template342, [
       (EN.Certificate.SharedKeys.v33675, maskMove572), (EN.Certificate.SharedKeys.v45175,
       maskMove1151)]⟩,
     ⟨(blockIndex 196), (blockIndex 240), mark196, mark240, template342, [
       (EN.Certificate.SharedKeys.v33676, maskMove572), (EN.Certificate.SharedKeys.v45173,
       maskMove1151)]⟩,
     ⟨(blockIndex 196), (blockIndex 241), mark196, mark241, template342, [
       (EN.Certificate.SharedKeys.v33682, maskMove572), (EN.Certificate.SharedKeys.v45180,
       maskMove1151)]⟩,
     ⟨(blockIndex 196), (blockIndex 242), mark196, mark242, template342, [
       (EN.Certificate.SharedKeys.v33683, maskMove572), (EN.Certificate.SharedKeys.v45179,
       maskMove1151)]⟩,
     ⟨(blockIndex 196), (blockIndex 243), mark196, mark243, template342, [
       (EN.Certificate.SharedKeys.v33679, maskMove572), (EN.Certificate.SharedKeys.v45181,
       maskMove1151)]⟩,
     ⟨(blockIndex 196), (blockIndex 244), mark196, mark244, template343, [
       (EN.Certificate.SharedKeys.v39605, maskMove574), (EN.Certificate.SharedKeys.v45347,
       maskMove1154)]⟩,
     ⟨(blockIndex 196), (blockIndex 245), mark196, mark245, template343, [
       (EN.Certificate.SharedKeys.v39613, maskMove574), (EN.Certificate.SharedKeys.v45348,
       maskMove1153)]⟩,
     ⟨(blockIndex 196), (blockIndex 246), mark196, mark246, template343, [
       (EN.Certificate.SharedKeys.v39615, maskMove574), (EN.Certificate.SharedKeys.v45351,
       maskMove1153)]⟩,
     ⟨(blockIndex 196), (blockIndex 247), mark196, mark247, template343, [
       (EN.Certificate.SharedKeys.v39610, maskMove574), (EN.Certificate.SharedKeys.v45350,
       maskMove1153)]⟩,
     ⟨(blockIndex 196), (blockIndex 248), mark196, mark248, template343, [
       (EN.Certificate.SharedKeys.v39614, maskMove574), (EN.Certificate.SharedKeys.v45349,
       maskMove1153)]⟩,
     ⟨(blockIndex 196), (blockIndex 249), mark196, mark249, template343, [
       (EN.Certificate.SharedKeys.v39606, maskMove574), (EN.Certificate.SharedKeys.v45348,
       maskMove1154)]⟩] (by checked_rfl)

end Representatives9408

namespace Representatives9440


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0010

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 196), (blockIndex 250), mark196, mark250, template343, [
      (EN.Certificate.SharedKeys.v39608, maskMove574), (EN.Certificate.SharedKeys.v45351,
      maskMove1154)]⟩,
     ⟨(blockIndex 196), (blockIndex 251), mark196, mark251, template343, [
       (EN.Certificate.SharedKeys.v39607, maskMove574), (EN.Certificate.SharedKeys.v45349,
       maskMove1154)]⟩,
     ⟨(blockIndex 196), (blockIndex 252), mark196, mark252, template343, [
       (EN.Certificate.SharedKeys.v39617, maskMove574), (EN.Certificate.SharedKeys.v45353,
       maskMove1154)]⟩,
     ⟨(blockIndex 196), (blockIndex 253), mark196, mark253, template343, [
       (EN.Certificate.SharedKeys.v39616, maskMove574), (EN.Certificate.SharedKeys.v45352,
       maskMove1154)]⟩,
     ⟨(blockIndex 196), (blockIndex 254), mark196, mark254, template343, [
       (EN.Certificate.SharedKeys.v39611, maskMove574), (EN.Certificate.SharedKeys.v45354,
       maskMove1154)]⟩,
     ⟨(blockIndex 196), (blockIndex 295), mark196, mark295, template344, [
       (EN.Certificate.SharedKeys.v39925, maskMove614), (EN.Certificate.SharedKeys.v45774,
       maskMove1207)]⟩,
     ⟨(blockIndex 196), (blockIndex 296), mark196, mark296, template344, [
       (EN.Certificate.SharedKeys.v39928, maskMove614), (EN.Certificate.SharedKeys.v45775,
       maskMove1206)]⟩,
     ⟨(blockIndex 196), (blockIndex 298), mark196, mark298, template344, [
       (EN.Certificate.SharedKeys.v39896, maskMove614), (EN.Certificate.SharedKeys.v45776,
       maskMove1206)]⟩,
     ⟨(blockIndex 196), (blockIndex 299), mark196, mark299, template344, [
       (EN.Certificate.SharedKeys.v39918, maskMove614), (EN.Certificate.SharedKeys.v45775,
       maskMove1207)]⟩,
     ⟨(blockIndex 196), (blockIndex 301), mark196, mark301, template344, [
       (EN.Certificate.SharedKeys.v39927, maskMove614), (EN.Certificate.SharedKeys.v45780,
       maskMove1207)]⟩,
     ⟨(blockIndex 196), (blockIndex 302), mark196, mark302, template344, [
       (EN.Certificate.SharedKeys.v39929, maskMove614), (EN.Certificate.SharedKeys.v45778,
       maskMove1207)]⟩,
     ⟨(blockIndex 196), (blockIndex 304), mark196, mark304, template344, [
       (EN.Certificate.SharedKeys.v39904, maskMove614), (EN.Certificate.SharedKeys.v45777,
       maskMove1207)]⟩,
     ⟨(blockIndex 196), (blockIndex 305), mark196, mark305, template345, [
       (EN.Certificate.SharedKeys.v44339, maskMove618), (EN.Certificate.SharedKeys.v45823,
       maskMove1211)]⟩,
     ⟨(blockIndex 196), (blockIndex 306), mark196, mark306, template345, [
       (EN.Certificate.SharedKeys.v44346, maskMove618), (EN.Certificate.SharedKeys.v45824,
       maskMove1211)]⟩,
     ⟨(blockIndex 196), (blockIndex 308), mark196, mark308, template345, [
       (EN.Certificate.SharedKeys.v44342, maskMove618), (EN.Certificate.SharedKeys.v45825,
       maskMove1211)]⟩,
     ⟨(blockIndex 196), (blockIndex 309), mark196, mark309, template345, [
       (EN.Certificate.SharedKeys.v44345, maskMove618), (EN.Certificate.SharedKeys.v45813,
       maskMove1211)]⟩,
     ⟨(blockIndex 196), (blockIndex 310), mark196, mark310, template345, [
       (EN.Certificate.SharedKeys.v44340, maskMove618), (EN.Certificate.SharedKeys.v45831,
       maskMove1211)]⟩,
     ⟨(blockIndex 196), (blockIndex 312), mark196, mark312, template345, [
       (EN.Certificate.SharedKeys.v44348, maskMove618), (EN.Certificate.SharedKeys.v45832,
       maskMove1211)]⟩,
     ⟨(blockIndex 196), (blockIndex 313), mark196, mark313, template345, [
       (EN.Certificate.SharedKeys.v44347, maskMove618), (EN.Certificate.SharedKeys.v45827,
       maskMove1211)]⟩,
     ⟨(blockIndex 196), (blockIndex 315), mark196, mark315, template345, [
       (EN.Certificate.SharedKeys.v44343, maskMove618), (EN.Certificate.SharedKeys.v45828,
       maskMove1211)]⟩,
     ⟨(blockIndex 196), (blockIndex 316), mark196, mark316, template346, [
       (EN.Certificate.SharedKeys.v40475, maskMove634), (EN.Certificate.SharedKeys.v45823,
       maskMove1231)]⟩,
     ⟨(blockIndex 196), (blockIndex 317), mark196, mark317, template346, [
       (EN.Certificate.SharedKeys.v40482, maskMove634), (EN.Certificate.SharedKeys.v45831,
       maskMove1231)]⟩,
     ⟨(blockIndex 196), (blockIndex 319), mark196, mark319, template346, [
       (EN.Certificate.SharedKeys.v40478, maskMove634), (EN.Certificate.SharedKeys.v45829,
       maskMove1231)]⟩,
     ⟨(blockIndex 196), (blockIndex 320), mark196, mark320, template346, [
       (EN.Certificate.SharedKeys.v40468, maskMove634), (EN.Certificate.SharedKeys.v45824,
       maskMove1231)]⟩,
     ⟨(blockIndex 196), (blockIndex 322), mark196, mark322, template346, [
       (EN.Certificate.SharedKeys.v40476, maskMove634), (EN.Certificate.SharedKeys.v45813,
       maskMove1231)]⟩,
     ⟨(blockIndex 196), (blockIndex 323), mark196, mark323, template346, [
       (EN.Certificate.SharedKeys.v40481, maskMove634), (EN.Certificate.SharedKeys.v45832,
       maskMove1231)]⟩,
     ⟨(blockIndex 196), (blockIndex 324), mark196, mark324, template346, [
       (EN.Certificate.SharedKeys.v40483, maskMove634), (EN.Certificate.SharedKeys.v45827,
       maskMove1231)]⟩,
     ⟨(blockIndex 196), (blockIndex 326), mark196, mark326, template346, [
       (EN.Certificate.SharedKeys.v40479, maskMove634), (EN.Certificate.SharedKeys.v45826,
       maskMove1231)]⟩,
     ⟨(blockIndex 196), (blockIndex 327), mark196, mark327, template347, [
       (EN.Certificate.SharedKeys.v44472, maskMove639), (EN.Certificate.SharedKeys.v46070,
       maskMove1239)]⟩,
     ⟨(blockIndex 196), (blockIndex 328), mark196, mark328, template347, [
       (EN.Certificate.SharedKeys.v44480, maskMove639), (EN.Certificate.SharedKeys.v46071,
       maskMove1237)]⟩,
     ⟨(blockIndex 196), (blockIndex 330), mark196, mark330, template347, [
       (EN.Certificate.SharedKeys.v44476, maskMove639), (EN.Certificate.SharedKeys.v46072,
       maskMove1237)]⟩,
     ⟨(blockIndex 196), (blockIndex 331), mark196, mark331, template347, [
       (EN.Certificate.SharedKeys.v44479, maskMove639), (EN.Certificate.SharedKeys.v46045,
       maskMove1237)]⟩] (by checked_rfl)

end Representatives9440

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives9472


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part014

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0010

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 196), (blockIndex 332), mark196, mark332, template347, [
      (EN.Certificate.SharedKeys.v44474, maskMove639), (EN.Certificate.SharedKeys.v46071,
      maskMove1239)]⟩,
     ⟨(blockIndex 196), (blockIndex 334), mark196, mark334, template347, [
       (EN.Certificate.SharedKeys.v44473, maskMove639), (EN.Certificate.SharedKeys.v46045,
       maskMove1239)]⟩,
     ⟨(blockIndex 196), (blockIndex 335), mark196, mark335, template347, [
       (EN.Certificate.SharedKeys.v44482, maskMove639), (EN.Certificate.SharedKeys.v46074,
       maskMove1239)]⟩,
     ⟨(blockIndex 196), (blockIndex 336), mark196, mark336, template347, [
       (EN.Certificate.SharedKeys.v44481, maskMove639), (EN.Certificate.SharedKeys.v46064,
       maskMove1239)]⟩,
     ⟨(blockIndex 196), (blockIndex 338), mark196, mark338, template347, [
       (EN.Certificate.SharedKeys.v44477, maskMove639), (EN.Certificate.SharedKeys.v46055,
       maskMove1239)]⟩,
     ⟨(blockIndex 197), (blockIndex 197), mark197, mark197, template338, [
       (EN.Certificate.SharedKeys.v23867, maskMove551), (EN.Certificate.SharedKeys.v44848,
       maskMove1117)]⟩,
     ⟨(blockIndex 197), (blockIndex 198), mark197, mark198, template338, [
       (EN.Certificate.SharedKeys.v23868, maskMove551), (EN.Certificate.SharedKeys.v44850,
       maskMove1117)]⟩,
     ⟨(blockIndex 197), (blockIndex 199), mark197, mark199, template338, [
       (EN.Certificate.SharedKeys.v23861, maskMove551), (EN.Certificate.SharedKeys.v44849,
       maskMove1117)]⟩,
     ⟨(blockIndex 197), (blockIndex 200), mark197, mark200, template338, [
       (EN.Certificate.SharedKeys.v23849, maskMove551), (EN.Certificate.SharedKeys.v44834,
       maskMove1117)]⟩,
     ⟨(blockIndex 197), (blockIndex 201), mark197, mark201, template338, [
       (EN.Certificate.SharedKeys.v23850, maskMove553), (EN.Certificate.SharedKeys.v44836,
       maskMove1119)]⟩,
     ⟨(blockIndex 197), (blockIndex 202), mark197, mark202, template338, [
       (EN.Certificate.SharedKeys.v23857, maskMove552), (EN.Certificate.SharedKeys.v44842,
       maskMove1118)]⟩,
     ⟨(blockIndex 197), (blockIndex 203), mark197, mark203, template338, [
       (EN.Certificate.SharedKeys.v23869, maskMove551), (EN.Certificate.SharedKeys.v44851,
       maskMove1117)]⟩,
     ⟨(blockIndex 197), (blockIndex 204), mark197, mark204, template338, [
       (EN.Certificate.SharedKeys.v23865, maskMove552), (EN.Certificate.SharedKeys.v44852,
       maskMove1118)]⟩,
     ⟨(blockIndex 197), (blockIndex 205), mark197, mark205, template339, [
       (EN.Certificate.SharedKeys.v32965, maskMove554), (EN.Certificate.SharedKeys.v44927,
       maskMove1120)]⟩,
     ⟨(blockIndex 197), (blockIndex 206), mark197, mark206, template339, [
       (EN.Certificate.SharedKeys.v33009, maskMove554), (EN.Certificate.SharedKeys.v44933,
       maskMove1120)]⟩,
     ⟨(blockIndex 197), (blockIndex 207), mark197, mark207, template339, [
       (EN.Certificate.SharedKeys.v33010, maskMove554), (EN.Certificate.SharedKeys.v44936,
       maskMove1120)]⟩,
     ⟨(blockIndex 197), (blockIndex 208), mark197, mark208, template339, [
       (EN.Certificate.SharedKeys.v32997, maskMove554), (EN.Certificate.SharedKeys.v44935,
       maskMove1120)]⟩,
     ⟨(blockIndex 197), (blockIndex 209), mark197, mark209, template339, [
       (EN.Certificate.SharedKeys.v33011, maskMove554), (EN.Certificate.SharedKeys.v44934,
       maskMove1120)]⟩,
     ⟨(blockIndex 197), (blockIndex 210), mark197, mark210, template339, [
       (EN.Certificate.SharedKeys.v32975, maskMove554), (EN.Certificate.SharedKeys.v44937,
       maskMove1121)]⟩,
     ⟨(blockIndex 197), (blockIndex 211), mark197, mark211, template339, [
       (EN.Certificate.SharedKeys.v32976, maskMove555), (EN.Certificate.SharedKeys.v44940,
       maskMove1122)]⟩,
     ⟨(blockIndex 197), (blockIndex 212), mark197, mark212, template339, [
       (EN.Certificate.SharedKeys.v32984, maskMove554), (EN.Certificate.SharedKeys.v44938,
       maskMove1120)]⟩,
     ⟨(blockIndex 197), (blockIndex 213), mark197, mark213, template339, [
       (EN.Certificate.SharedKeys.v33012, maskMove554), (EN.Certificate.SharedKeys.v44941,
       maskMove1120)]⟩,
     ⟨(blockIndex 197), (blockIndex 214), mark197, mark214, template339, [
       (EN.Certificate.SharedKeys.v33002, maskMove554), (EN.Certificate.SharedKeys.v44943,
       maskMove1120)]⟩,
     ⟨(blockIndex 197), (blockIndex 215), mark197, mark215, template340, [
       (EN.Certificate.SharedKeys.v31756, maskMove563), (EN.Certificate.SharedKeys.v45109,
       maskMove1132)]⟩,
     ⟨(blockIndex 197), (blockIndex 217), mark197, mark217, template340, [
       (EN.Certificate.SharedKeys.v31759, maskMove564), (EN.Certificate.SharedKeys.v45111,
       maskMove1133)]⟩,
     ⟨(blockIndex 197), (blockIndex 218), mark197, mark218, template340, [
       (EN.Certificate.SharedKeys.v31734, maskMove564), (EN.Certificate.SharedKeys.v45110,
       maskMove1133)]⟩,
     ⟨(blockIndex 197), (blockIndex 219), mark197, mark219, template340, [
       (EN.Certificate.SharedKeys.v31749, maskMove564), (EN.Certificate.SharedKeys.v45109,
       maskMove1137)]⟩,
     ⟨(blockIndex 197), (blockIndex 220), mark197, mark220, template340, [
       (EN.Certificate.SharedKeys.v31757, maskMove564), (EN.Certificate.SharedKeys.v45113,
       maskMove1135)]⟩,
     ⟨(blockIndex 197), (blockIndex 221), mark197, mark221, template340, [
       (EN.Certificate.SharedKeys.v31754, maskMove564), (EN.Certificate.SharedKeys.v45111,
       maskMove1135)]⟩,
     ⟨(blockIndex 197), (blockIndex 222), mark197, mark222, template340, [
       (EN.Certificate.SharedKeys.v31755, maskMove564), (EN.Certificate.SharedKeys.v45110,
       maskMove1135)]⟩,
     ⟨(blockIndex 197), (blockIndex 223), mark197, mark223, template340, [
       (EN.Certificate.SharedKeys.v31744, maskMove563), (EN.Certificate.SharedKeys.v45115,
       maskMove1135)]⟩,
     ⟨(blockIndex 197), (blockIndex 224), mark197, mark224, template341, [
       (EN.Certificate.SharedKeys.v38961, maskMove565), (EN.Certificate.SharedKeys.v45172,
       maskMove1138)]⟩] (by checked_rfl)

end Representatives9472

namespace Representatives9504


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0010

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 197), (blockIndex 225), mark197, mark225, template341, [
      (EN.Certificate.SharedKeys.v39017, maskMove565), (EN.Certificate.SharedKeys.v45184,
      maskMove1138)]⟩,
     ⟨(blockIndex 197), (blockIndex 226), mark197, mark226, template341, [
       (EN.Certificate.SharedKeys.v39019, maskMove565), (EN.Certificate.SharedKeys.v45187,
       maskMove1138)]⟩,
     ⟨(blockIndex 197), (blockIndex 227), mark197, mark227, template341, [
       (EN.Certificate.SharedKeys.v38999, maskMove565), (EN.Certificate.SharedKeys.v45186,
       maskMove1138)]⟩,
     ⟨(blockIndex 197), (blockIndex 228), mark197, mark228, template341, [
       (EN.Certificate.SharedKeys.v39018, maskMove565), (EN.Certificate.SharedKeys.v45185,
       maskMove1138)]⟩,
     ⟨(blockIndex 197), (blockIndex 229), mark197, mark229, template341, [
       (EN.Certificate.SharedKeys.v38972, maskMove565), (EN.Certificate.SharedKeys.v45188,
       maskMove1138)]⟩,
     ⟨(blockIndex 197), (blockIndex 230), mark197, mark230, template341, [
       (EN.Certificate.SharedKeys.v38982, maskMove565), (EN.Certificate.SharedKeys.v45190,
       maskMove1138)]⟩,
     ⟨(blockIndex 197), (blockIndex 231), mark197, mark231, template341, [
       (EN.Certificate.SharedKeys.v39021, maskMove565), (EN.Certificate.SharedKeys.v45192,
       maskMove1138)]⟩,
     ⟨(blockIndex 197), (blockIndex 232), mark197, mark232, template341, [
       (EN.Certificate.SharedKeys.v39020, maskMove565), (EN.Certificate.SharedKeys.v45191,
       maskMove1138)]⟩,
     ⟨(blockIndex 197), (blockIndex 233), mark197, mark233, template341, [
       (EN.Certificate.SharedKeys.v39006, maskMove565), (EN.Certificate.SharedKeys.v45194,
       maskMove1138)]⟩,
     ⟨(blockIndex 197), (blockIndex 234), mark197, mark234, template342, [
       (EN.Certificate.SharedKeys.v33681, maskMove572), (EN.Certificate.SharedKeys.v45176,
       maskMove1151)]⟩,
     ⟨(blockIndex 197), (blockIndex 235), mark197, mark235, template342, [
       (EN.Certificate.SharedKeys.v33730, maskMove572), (EN.Certificate.SharedKeys.v45226,
       maskMove1151)]⟩,
     ⟨(blockIndex 197), (blockIndex 236), mark197, mark236, template342, [
       (EN.Certificate.SharedKeys.v33733, maskMove572), (EN.Certificate.SharedKeys.v45228,
       maskMove1151)]⟩,
     ⟨(blockIndex 197), (blockIndex 237), mark197, mark237, template342, [
       (EN.Certificate.SharedKeys.v33715, maskMove572), (EN.Certificate.SharedKeys.v45227,
       maskMove1151)]⟩,
     ⟨(blockIndex 197), (blockIndex 238), mark197, mark238, template342, [
       (EN.Certificate.SharedKeys.v33670, maskMove572), (EN.Certificate.SharedKeys.v45188,
       maskMove1151)]⟩,
     ⟨(blockIndex 197), (blockIndex 239), mark197, mark239, template342, [
       (EN.Certificate.SharedKeys.v33691, maskMove572), (EN.Certificate.SharedKeys.v45218,
       maskMove1151)]⟩,
     ⟨(blockIndex 197), (blockIndex 240), mark197, mark240, template342, [
       (EN.Certificate.SharedKeys.v33700, maskMove572), (EN.Certificate.SharedKeys.v45199,
       maskMove1151)]⟩,
     ⟨(blockIndex 197), (blockIndex 241), mark197, mark241, template342, [
       (EN.Certificate.SharedKeys.v33731, maskMove572), (EN.Certificate.SharedKeys.v45230,
       maskMove1151)]⟩,
     ⟨(blockIndex 197), (blockIndex 242), mark197, mark242, template342, [
       (EN.Certificate.SharedKeys.v33732, maskMove572), (EN.Certificate.SharedKeys.v45229,
       maskMove1151)]⟩,
     ⟨(blockIndex 197), (blockIndex 243), mark197, mark243, template342, [
       (EN.Certificate.SharedKeys.v33721, maskMove572), (EN.Certificate.SharedKeys.v45231,
       maskMove1151)]⟩,
     ⟨(blockIndex 197), (blockIndex 244), mark197, mark244, template343, [
       (EN.Certificate.SharedKeys.v39613, maskMove574), (EN.Certificate.SharedKeys.v45348,
       maskMove1153)]⟩,
     ⟨(blockIndex 197), (blockIndex 245), mark197, mark245, template343, [
       (EN.Certificate.SharedKeys.v39681, maskMove574), (EN.Certificate.SharedKeys.v45356,
       maskMove1153)]⟩,
     ⟨(blockIndex 197), (blockIndex 246), mark197, mark246, template343, [
       (EN.Certificate.SharedKeys.v39683, maskMove574), (EN.Certificate.SharedKeys.v45359,
       maskMove1153)]⟩,
     ⟨(blockIndex 197), (blockIndex 247), mark197, mark247, template343, [
       (EN.Certificate.SharedKeys.v39663, maskMove574), (EN.Certificate.SharedKeys.v45358,
       maskMove1153)]⟩,
     ⟨(blockIndex 197), (blockIndex 248), mark197, mark248, template343, [
       (EN.Certificate.SharedKeys.v39682, maskMove574), (EN.Certificate.SharedKeys.v45357,
       maskMove1153)]⟩,
     ⟨(blockIndex 197), (blockIndex 249), mark197, mark249, template343, [
       (EN.Certificate.SharedKeys.v39625, maskMove574), (EN.Certificate.SharedKeys.v45360,
       maskMove1154)]⟩,
     ⟨(blockIndex 197), (blockIndex 250), mark197, mark250, template343, [
       (EN.Certificate.SharedKeys.v39646, maskMove574), (EN.Certificate.SharedKeys.v45363,
       maskMove1153)]⟩,
     ⟨(blockIndex 197), (blockIndex 251), mark197, mark251, template343, [
       (EN.Certificate.SharedKeys.v39636, maskMove574), (EN.Certificate.SharedKeys.v45361,
       maskMove1153)]⟩,
     ⟨(blockIndex 197), (blockIndex 252), mark197, mark252, template343, [
       (EN.Certificate.SharedKeys.v39685, maskMove574), (EN.Certificate.SharedKeys.v45365,
       maskMove1153)]⟩,
     ⟨(blockIndex 197), (blockIndex 253), mark197, mark253, template343, [
       (EN.Certificate.SharedKeys.v39684, maskMove574), (EN.Certificate.SharedKeys.v45364,
       maskMove1153)]⟩,
     ⟨(blockIndex 197), (blockIndex 254), mark197, mark254, template343, [
       (EN.Certificate.SharedKeys.v39670, maskMove574), (EN.Certificate.SharedKeys.v45367,
       maskMove1153)]⟩,
     ⟨(blockIndex 197), (blockIndex 256), mark197, mark256, template348, [
       (EN.Certificate.SharedKeys.v31768, maskMove587), (EN.Certificate.SharedKeys.v45122,
       maskMove1173)]⟩,
     ⟨(blockIndex 197), (blockIndex 258), mark197, mark258, template348, [
       (EN.Certificate.SharedKeys.v31737, maskMove587), (EN.Certificate.SharedKeys.v45117,
       maskMove1173)]⟩] (by checked_rfl)

end Representatives9504

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives9536


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0010

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 197), (blockIndex 259), mark197, mark259, template348, [
      (EN.Certificate.SharedKeys.v31764, maskMove587), (EN.Certificate.SharedKeys.v45123,
      maskMove1174)]⟩,
     ⟨(blockIndex 197), (blockIndex 260), mark197, mark260, template348, [
       (EN.Certificate.SharedKeys.v31752, maskMove587), (EN.Certificate.SharedKeys.v45113,
       maskMove1176)]⟩,
     ⟨(blockIndex 197), (blockIndex 261), mark197, mark261, template348, [
       (EN.Certificate.SharedKeys.v31764, maskMove588), (EN.Certificate.SharedKeys.v45123,
       maskMove1175)]⟩,
     ⟨(blockIndex 197), (blockIndex 262), mark197, mark262, template348, [
       (EN.Certificate.SharedKeys.v31767, maskMove588), (EN.Certificate.SharedKeys.v45119,
       maskMove1175)]⟩,
     ⟨(blockIndex 197), (blockIndex 263), mark197, mark263, template348, [
       (EN.Certificate.SharedKeys.v31747, maskMove587), (EN.Certificate.SharedKeys.v45125,
       maskMove1173)]⟩,
     ⟨(blockIndex 197), (blockIndex 264), mark197, mark264, template349, [
       (EN.Certificate.SharedKeys.v38963, maskMove589), (EN.Certificate.SharedKeys.v45175,
       maskMove1178)]⟩,
     ⟨(blockIndex 197), (blockIndex 265), mark197, mark265, template349, [
       (EN.Certificate.SharedKeys.v39026, maskMove589), (EN.Certificate.SharedKeys.v45217,
       maskMove1178)]⟩,
     ⟨(blockIndex 197), (blockIndex 266), mark197, mark266, template349, [
       (EN.Certificate.SharedKeys.v39019, maskMove589), (EN.Certificate.SharedKeys.v45187,
       maskMove1178)]⟩,
     ⟨(blockIndex 197), (blockIndex 267), mark197, mark267, template349, [
       (EN.Certificate.SharedKeys.v39001, maskMove589), (EN.Certificate.SharedKeys.v45208,
       maskMove1178)]⟩,
     ⟨(blockIndex 197), (blockIndex 268), mark197, mark268, template349, [
       (EN.Certificate.SharedKeys.v39023, maskMove589), (EN.Certificate.SharedKeys.v45198,
       maskMove1178)]⟩,
     ⟨(blockIndex 197), (blockIndex 269), mark197, mark269, template349, [
       (EN.Certificate.SharedKeys.v38984, maskMove589), (EN.Certificate.SharedKeys.v45220,
       maskMove1178)]⟩,
     ⟨(blockIndex 197), (blockIndex 270), mark197, mark270, template349, [
       (EN.Certificate.SharedKeys.v38974, maskMove589), (EN.Certificate.SharedKeys.v45218,
       maskMove1178)]⟩,
     ⟨(blockIndex 197), (blockIndex 271), mark197, mark271, template349, [
       (EN.Certificate.SharedKeys.v39028, maskMove589), (EN.Certificate.SharedKeys.v45222,
       maskMove1178)]⟩,
     ⟨(blockIndex 197), (blockIndex 272), mark197, mark272, template349, [
       (EN.Certificate.SharedKeys.v39027, maskMove589), (EN.Certificate.SharedKeys.v45221,
       maskMove1178)]⟩,
     ⟨(blockIndex 197), (blockIndex 273), mark197, mark273, template349, [
       (EN.Certificate.SharedKeys.v39008, maskMove589), (EN.Certificate.SharedKeys.v45224,
       maskMove1178)]⟩,
     ⟨(blockIndex 197), (blockIndex 274), mark197, mark274, template350, [
       (EN.Certificate.SharedKeys.v33684, maskMove600), (EN.Certificate.SharedKeys.v45178,
       maskMove1191)]⟩,
     ⟨(blockIndex 197), (blockIndex 275), mark197, mark275, template350, [
       (EN.Certificate.SharedKeys.v33739, maskMove600), (EN.Certificate.SharedKeys.v45241,
       maskMove1191)]⟩,
     ⟨(blockIndex 197), (blockIndex 276), mark197, mark276, template350, [
       (EN.Certificate.SharedKeys.v33733, maskMove600), (EN.Certificate.SharedKeys.v45228,
       maskMove1191)]⟩,
     ⟨(blockIndex 197), (blockIndex 277), mark197, mark277, template350, [
       (EN.Certificate.SharedKeys.v33718, maskMove600), (EN.Certificate.SharedKeys.v45235,
       maskMove1191)]⟩,
     ⟨(blockIndex 197), (blockIndex 278), mark197, mark278, template350, [
       (EN.Certificate.SharedKeys.v33694, maskMove600), (EN.Certificate.SharedKeys.v45220,
       maskMove1191)]⟩,
     ⟨(blockIndex 197), (blockIndex 279), mark197, mark279, template350, [
       (EN.Certificate.SharedKeys.v33673, maskMove600), (EN.Certificate.SharedKeys.v45190,
       maskMove1191)]⟩,
     ⟨(blockIndex 197), (blockIndex 280), mark197, mark280, template350, [
       (EN.Certificate.SharedKeys.v33703, maskMove600), (EN.Certificate.SharedKeys.v45201,
       maskMove1191)]⟩,
     ⟨(blockIndex 197), (blockIndex 281), mark197, mark281, template350, [
       (EN.Certificate.SharedKeys.v33736, maskMove600), (EN.Certificate.SharedKeys.v45243,
       maskMove1191)]⟩,
     ⟨(blockIndex 197), (blockIndex 282), mark197, mark282, template350, [
       (EN.Certificate.SharedKeys.v33738, maskMove600), (EN.Certificate.SharedKeys.v45242,
       maskMove1191)]⟩,
     ⟨(blockIndex 197), (blockIndex 283), mark197, mark283, template350, [
       (EN.Certificate.SharedKeys.v33724, maskMove600), (EN.Certificate.SharedKeys.v45244,
       maskMove1191)]⟩,
     ⟨(blockIndex 197), (blockIndex 284), mark197, mark284, template351, [
       (EN.Certificate.SharedKeys.v39615, maskMove602), (EN.Certificate.SharedKeys.v45351,
       maskMove1193)]⟩,
     ⟨(blockIndex 197), (blockIndex 285), mark197, mark285, template351, [
       (EN.Certificate.SharedKeys.v39690, maskMove602), (EN.Certificate.SharedKeys.v45389,
       maskMove1193)]⟩,
     ⟨(blockIndex 197), (blockIndex 286), mark197, mark286, template351, [
       (EN.Certificate.SharedKeys.v39683, maskMove602), (EN.Certificate.SharedKeys.v45359,
       maskMove1193)]⟩,
     ⟨(blockIndex 197), (blockIndex 287), mark197, mark287, template351, [
       (EN.Certificate.SharedKeys.v39665, maskMove602), (EN.Certificate.SharedKeys.v45381,
       maskMove1193)]⟩,
     ⟨(blockIndex 197), (blockIndex 288), mark197, mark288, template351, [
       (EN.Certificate.SharedKeys.v39687, maskMove602), (EN.Certificate.SharedKeys.v45371,
       maskMove1193)]⟩,
     ⟨(blockIndex 197), (blockIndex 289), mark197, mark289, template351, [
       (EN.Certificate.SharedKeys.v39648, maskMove602), (EN.Certificate.SharedKeys.v45390,
       maskMove1194)]⟩,
     ⟨(blockIndex 197), (blockIndex 290), mark197, mark290, template351, [
       (EN.Certificate.SharedKeys.v39627, maskMove602), (EN.Certificate.SharedKeys.v45363,
       maskMove1194)]⟩] (by checked_rfl)

end Representatives9536

namespace Representatives9568


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0010

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 197), (blockIndex 291), mark197, mark291, template351, [
      (EN.Certificate.SharedKeys.v39638, maskMove602), (EN.Certificate.SharedKeys.v45374,
      maskMove1194)]⟩,
     ⟨(blockIndex 197), (blockIndex 292), mark197, mark292, template351, [
       (EN.Certificate.SharedKeys.v39692, maskMove602), (EN.Certificate.SharedKeys.v45392,
       maskMove1193)]⟩,
     ⟨(blockIndex 197), (blockIndex 293), mark197, mark293, template351, [
       (EN.Certificate.SharedKeys.v39691, maskMove602), (EN.Certificate.SharedKeys.v45391,
       maskMove1193)]⟩,
     ⟨(blockIndex 197), (blockIndex 294), mark197, mark294, template351, [
       (EN.Certificate.SharedKeys.v39672, maskMove602), (EN.Certificate.SharedKeys.v45394,
       maskMove1193)]⟩,
     ⟨(blockIndex 197), (blockIndex 295), mark197, mark295, template344, [
       (EN.Certificate.SharedKeys.v39928, maskMove614), (EN.Certificate.SharedKeys.v45775,
       maskMove1206)]⟩,
     ⟨(blockIndex 197), (blockIndex 296), mark197, mark296, template344, [
       (EN.Certificate.SharedKeys.v39937, maskMove614), (EN.Certificate.SharedKeys.v45781,
       maskMove1206)]⟩,
     ⟨(blockIndex 197), (blockIndex 297), mark197, mark297, template344, [
       (EN.Certificate.SharedKeys.v39939, maskMove614), (EN.Certificate.SharedKeys.v45782,
       maskMove1206)]⟩,
     ⟨(blockIndex 197), (blockIndex 298), mark197, mark298, template344, [
       (EN.Certificate.SharedKeys.v39899, maskMove614), (EN.Certificate.SharedKeys.v45783,
       maskMove1206)]⟩,
     ⟨(blockIndex 197), (blockIndex 299), mark197, mark299, template344, [
       (EN.Certificate.SharedKeys.v39921, maskMove614), (EN.Certificate.SharedKeys.v45790,
       maskMove1207)]⟩,
     ⟨(blockIndex 197), (blockIndex 300), mark197, mark300, template344, [
       (EN.Certificate.SharedKeys.v39923, maskMove615), (EN.Certificate.SharedKeys.v45791,
       maskMove1208)]⟩,
     ⟨(blockIndex 197), (blockIndex 301), mark197, mark301, template344, [
       (EN.Certificate.SharedKeys.v39935, maskMove614), (EN.Certificate.SharedKeys.v45792,
       maskMove1206)]⟩,
     ⟨(blockIndex 197), (blockIndex 302), mark197, mark302, template344, [
       (EN.Certificate.SharedKeys.v39938, maskMove614), (EN.Certificate.SharedKeys.v45785,
       maskMove1206)]⟩,
     ⟨(blockIndex 197), (blockIndex 303), mark197, mark303, template344, [
       (EN.Certificate.SharedKeys.v39940, maskMove614), (EN.Certificate.SharedKeys.v45786,
       maskMove1206)]⟩,
     ⟨(blockIndex 197), (blockIndex 304), mark197, mark304, template344, [
       (EN.Certificate.SharedKeys.v39907, maskMove614), (EN.Certificate.SharedKeys.v45787,
       maskMove1206)]⟩,
     ⟨(blockIndex 197), (blockIndex 305), mark197, mark305, template345, [
       (EN.Certificate.SharedKeys.v44346, maskMove618), (EN.Certificate.SharedKeys.v45824,
       maskMove1211)]⟩,
     ⟨(blockIndex 197), (blockIndex 306), mark197, mark306, template345, [
       (EN.Certificate.SharedKeys.v44391, maskMove618), (EN.Certificate.SharedKeys.v45833,
       maskMove1211)]⟩,
     ⟨(blockIndex 197), (blockIndex 307), mark197, mark307, template345, [
       (EN.Certificate.SharedKeys.v44392, maskMove618), (EN.Certificate.SharedKeys.v45834,
       maskMove1211)]⟩,
     ⟨(blockIndex 197), (blockIndex 308), mark197, mark308, template345, [
       (EN.Certificate.SharedKeys.v44373, maskMove618), (EN.Certificate.SharedKeys.v45835,
       maskMove1211)]⟩,
     ⟨(blockIndex 197), (blockIndex 309), mark197, mark309, template345, [
       (EN.Certificate.SharedKeys.v44388, maskMove618), (EN.Certificate.SharedKeys.v45814,
       maskMove1211)]⟩,
     ⟨(blockIndex 197), (blockIndex 310), mark197, mark310, template345, [
       (EN.Certificate.SharedKeys.v44356, maskMove618), (EN.Certificate.SharedKeys.v45842,
       maskMove1211)]⟩,
     ⟨(blockIndex 197), (blockIndex 311), mark197, mark311, template345, [
       (EN.Certificate.SharedKeys.v44357, maskMove619), (EN.Certificate.SharedKeys.v45843,
       maskMove1211)]⟩,
     ⟨(blockIndex 197), (blockIndex 312), mark197, mark312, template345, [
       (EN.Certificate.SharedKeys.v44395, maskMove618), (EN.Certificate.SharedKeys.v45844,
       maskMove1211)]⟩,
     ⟨(blockIndex 197), (blockIndex 313), mark197, mark313, template345, [
       (EN.Certificate.SharedKeys.v44393, maskMove618), (EN.Certificate.SharedKeys.v45837,
       maskMove1211)]⟩,
     ⟨(blockIndex 197), (blockIndex 314), mark197, mark314, template345, [
       (EN.Certificate.SharedKeys.v44394, maskMove618), (EN.Certificate.SharedKeys.v45838,
       maskMove1211)]⟩,
     ⟨(blockIndex 197), (blockIndex 315), mark197, mark315, template345, [
       (EN.Certificate.SharedKeys.v44379, maskMove618), (EN.Certificate.SharedKeys.v45839,
       maskMove1211)]⟩,
     ⟨(blockIndex 197), (blockIndex 316), mark197, mark316, template346, [
       (EN.Certificate.SharedKeys.v40482, maskMove634), (EN.Certificate.SharedKeys.v45831,
       maskMove1231)]⟩,
     ⟨(blockIndex 197), (blockIndex 317), mark197, mark317, template346, [
       (EN.Certificate.SharedKeys.v40500, maskMove634), (EN.Certificate.SharedKeys.v45880,
       maskMove1231)]⟩,
     ⟨(blockIndex 197), (blockIndex 318), mark197, mark318, template346, [
       (EN.Certificate.SharedKeys.v40502, maskMove634), (EN.Certificate.SharedKeys.v45881,
       maskMove1231)]⟩,
     ⟨(blockIndex 197), (blockIndex 319), mark197, mark319, template346, [
       (EN.Certificate.SharedKeys.v40493, maskMove634), (EN.Certificate.SharedKeys.v45875,
       maskMove1231)]⟩,
     ⟨(blockIndex 197), (blockIndex 320), mark197, mark320, template346, [
       (EN.Certificate.SharedKeys.v40473, maskMove634), (EN.Certificate.SharedKeys.v45842,
       maskMove1231)]⟩,
     ⟨(blockIndex 197), (blockIndex 321), mark197, mark321, template346, [
       (EN.Certificate.SharedKeys.v40474, maskMove635), (EN.Certificate.SharedKeys.v45843,
       maskMove1232)]⟩,
     ⟨(blockIndex 197), (blockIndex 322), mark197, mark322, template346, [
       (EN.Certificate.SharedKeys.v40483, maskMove636), (EN.Certificate.SharedKeys.v45821,
       maskMove1231)]⟩] (by checked_rfl)

end Representatives9568

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives9600


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part014

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0010

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 197), (blockIndex 323), mark197, mark323, template346, [
      (EN.Certificate.SharedKeys.v40499, maskMove634), (EN.Certificate.SharedKeys.v45882,
      maskMove1231)]⟩,
     ⟨(blockIndex 197), (blockIndex 324), mark197, mark324, template346, [
       (EN.Certificate.SharedKeys.v40501, maskMove634), (EN.Certificate.SharedKeys.v45865,
       maskMove1231)]⟩,
     ⟨(blockIndex 197), (blockIndex 325), mark197, mark325, template346, [
       (EN.Certificate.SharedKeys.v40503, maskMove634), (EN.Certificate.SharedKeys.v45866,
       maskMove1232)]⟩,
     ⟨(blockIndex 197), (blockIndex 326), mark197, mark326, template346, [
       (EN.Certificate.SharedKeys.v40494, maskMove636), (EN.Certificate.SharedKeys.v45858,
       maskMove1231)]⟩,
     ⟨(blockIndex 197), (blockIndex 327), mark197, mark327, template347, [
       (EN.Certificate.SharedKeys.v44480, maskMove639), (EN.Certificate.SharedKeys.v46071,
       maskMove1237)]⟩,
     ⟨(blockIndex 197), (blockIndex 328), mark197, mark328, template347, [
       (EN.Certificate.SharedKeys.v44512, maskMove639), (EN.Certificate.SharedKeys.v46075,
       maskMove1237)]⟩,
     ⟨(blockIndex 197), (blockIndex 329), mark197, mark329, template347, [
       (EN.Certificate.SharedKeys.v44513, maskMove639), (EN.Certificate.SharedKeys.v46076,
       maskMove1237)]⟩,
     ⟨(blockIndex 197), (blockIndex 330), mark197, mark330, template347, [
       (EN.Certificate.SharedKeys.v44502, maskMove639), (EN.Certificate.SharedKeys.v46077,
       maskMove1237)]⟩,
     ⟨(blockIndex 197), (blockIndex 331), mark197, mark331, template347, [
       (EN.Certificate.SharedKeys.v44510, maskMove639), (EN.Certificate.SharedKeys.v46046,
       maskMove1237)]⟩,
     ⟨(blockIndex 197), (blockIndex 332), mark197, mark332, template347, [
       (EN.Certificate.SharedKeys.v44489, maskMove639), (EN.Certificate.SharedKeys.v46080,
       maskMove1239)]⟩,
     ⟨(blockIndex 197), (blockIndex 333), mark197, mark333, template347, [
       (EN.Certificate.SharedKeys.v44490, maskMove640), (EN.Certificate.SharedKeys.v46081,
       maskMove1240)]⟩,
     ⟨(blockIndex 197), (blockIndex 334), mark197, mark334, template347, [
       (EN.Certificate.SharedKeys.v44481, maskMove641), (EN.Certificate.SharedKeys.v46050,
       maskMove1239)]⟩,
     ⟨(blockIndex 197), (blockIndex 335), mark197, mark335, template347, [
       (EN.Certificate.SharedKeys.v44516, maskMove639), (EN.Certificate.SharedKeys.v46082,
       maskMove1237)]⟩,
     ⟨(blockIndex 197), (blockIndex 336), mark197, mark336, template347, [
       (EN.Certificate.SharedKeys.v44514, maskMove639), (EN.Certificate.SharedKeys.v46065,
       maskMove1237)]⟩,
     ⟨(blockIndex 197), (blockIndex 337), mark197, mark337, template347, [
       (EN.Certificate.SharedKeys.v44515, maskMove639), (EN.Certificate.SharedKeys.v46066,
       maskMove1238)]⟩,
     ⟨(blockIndex 197), (blockIndex 338), mark197, mark338, template347, [
       (EN.Certificate.SharedKeys.v44503, maskMove641), (EN.Certificate.SharedKeys.v46060,
       maskMove1239)]⟩,
     ⟨(blockIndex 199), (blockIndex 199), mark199, mark199, template338, [
       (EN.Certificate.SharedKeys.v23859, maskMove551), (EN.Certificate.SharedKeys.v44854,
       maskMove1117)]⟩,
     ⟨(blockIndex 199), (blockIndex 200), mark199, mark200, template338, [
       (EN.Certificate.SharedKeys.v23847, maskMove551), (EN.Certificate.SharedKeys.v44835,
       maskMove1117)]⟩,
     ⟨(blockIndex 199), (blockIndex 202), mark199, mark202, template338, [
       (EN.Certificate.SharedKeys.v23854, maskMove552), (EN.Certificate.SharedKeys.v44843,
       maskMove1118)]⟩,
     ⟨(blockIndex 199), (blockIndex 203), mark199, mark203, template338, [
       (EN.Certificate.SharedKeys.v23862, maskMove551), (EN.Certificate.SharedKeys.v44855,
       maskMove1117)]⟩,
     ⟨(blockIndex 199), (blockIndex 204), mark199, mark204, template338, [
       (EN.Certificate.SharedKeys.v23860, maskMove552), (EN.Certificate.SharedKeys.v44856,
       maskMove1118)]⟩,
     ⟨(blockIndex 199), (blockIndex 205), mark199, mark205, template339, [
       (EN.Certificate.SharedKeys.v32962, maskMove554), (EN.Certificate.SharedKeys.v44929,
       maskMove1120)]⟩,
     ⟨(blockIndex 199), (blockIndex 206), mark199, mark206, template339, [
       (EN.Certificate.SharedKeys.v32997, maskMove554), (EN.Certificate.SharedKeys.v44935,
       maskMove1120)]⟩,
     ⟨(blockIndex 199), (blockIndex 208), mark199, mark208, template339, [
       (EN.Certificate.SharedKeys.v32994, maskMove554), (EN.Certificate.SharedKeys.v44953,
       maskMove1120)]⟩,
     ⟨(blockIndex 199), (blockIndex 209), mark199, mark209, template339, [
       (EN.Certificate.SharedKeys.v32998, maskMove554), (EN.Certificate.SharedKeys.v44946,
       maskMove1120)]⟩,
     ⟨(blockIndex 199), (blockIndex 210), mark199, mark210, template339, [
       (EN.Certificate.SharedKeys.v32972, maskMove554), (EN.Certificate.SharedKeys.v44939,
       maskMove1121)]⟩,
     ⟨(blockIndex 199), (blockIndex 212), mark199, mark212, template339, [
       (EN.Certificate.SharedKeys.v32981, maskMove554), (EN.Certificate.SharedKeys.v44948,
       maskMove1121)]⟩,
     ⟨(blockIndex 199), (blockIndex 213), mark199, mark213, template339, [
       (EN.Certificate.SharedKeys.v32999, maskMove554), (EN.Certificate.SharedKeys.v44955,
       maskMove1120)]⟩,
     ⟨(blockIndex 199), (blockIndex 214), mark199, mark214, template339, [
       (EN.Certificate.SharedKeys.v32995, maskMove554), (EN.Certificate.SharedKeys.v44957,
       maskMove1120)]⟩,
     ⟨(blockIndex 199), (blockIndex 218), mark199, mark218, template340, [
       (EN.Certificate.SharedKeys.v31731, maskMove563), (EN.Certificate.SharedKeys.v45116,
       maskMove1132)]⟩,
     ⟨(blockIndex 199), (blockIndex 219), mark199, mark219, template340, [
       (EN.Certificate.SharedKeys.v31733, maskMove563), (EN.Certificate.SharedKeys.v45112,
       maskMove1136)]⟩,
     ⟨(blockIndex 199), (blockIndex 220), mark199, mark220, template340, [
       (EN.Certificate.SharedKeys.v31735, maskMove563), (EN.Certificate.SharedKeys.v45119,
       maskMove1132)]⟩] (by checked_rfl)

end Representatives9600

namespace Representatives9632


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0010

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 199), (blockIndex 221), mark199, mark221, template340, [
      (EN.Certificate.SharedKeys.v31735, maskMove564), (EN.Certificate.SharedKeys.v45119,
      maskMove1133)]⟩,
     ⟨(blockIndex 199), (blockIndex 222), mark199, mark222, template340, [
       (EN.Certificate.SharedKeys.v31736, maskMove564), (EN.Certificate.SharedKeys.v45118,
       maskMove1135)]⟩,
     ⟨(blockIndex 199), (blockIndex 223), mark199, mark223, template340, [
       (EN.Certificate.SharedKeys.v31732, maskMove563), (EN.Certificate.SharedKeys.v45121,
       maskMove1132)]⟩,
     ⟨(blockIndex 199), (blockIndex 224), mark199, mark224, template341, [
       (EN.Certificate.SharedKeys.v38958, maskMove565), (EN.Certificate.SharedKeys.v45174,
       maskMove1138)]⟩,
     ⟨(blockIndex 199), (blockIndex 225), mark199, mark225, template341, [
       (EN.Certificate.SharedKeys.v38999, maskMove565), (EN.Certificate.SharedKeys.v45186,
       maskMove1138)]⟩,
     ⟨(blockIndex 199), (blockIndex 226), mark199, mark226, template341, [
       (EN.Certificate.SharedKeys.v39001, maskMove565), (EN.Certificate.SharedKeys.v45208,
       maskMove1138)]⟩,
     ⟨(blockIndex 199), (blockIndex 227), mark199, mark227, template341, [
       (EN.Certificate.SharedKeys.v38996, maskMove565), (EN.Certificate.SharedKeys.v45207,
       maskMove1138)]⟩,
     ⟨(blockIndex 199), (blockIndex 228), mark199, mark228, template341, [
       (EN.Certificate.SharedKeys.v39000, maskMove565), (EN.Certificate.SharedKeys.v45197,
       maskMove1138)]⟩,
     ⟨(blockIndex 199), (blockIndex 229), mark199, mark229, template341, [
       (EN.Certificate.SharedKeys.v38969, maskMove565), (EN.Certificate.SharedKeys.v45209,
       maskMove1138)]⟩,
     ⟨(blockIndex 199), (blockIndex 230), mark199, mark230, template341, [
       (EN.Certificate.SharedKeys.v38979, maskMove565), (EN.Certificate.SharedKeys.v45211,
       maskMove1138)]⟩,
     ⟨(blockIndex 199), (blockIndex 231), mark199, mark231, template341, [
       (EN.Certificate.SharedKeys.v39003, maskMove565), (EN.Certificate.SharedKeys.v45213,
       maskMove1138)]⟩,
     ⟨(blockIndex 199), (blockIndex 232), mark199, mark232, template341, [
       (EN.Certificate.SharedKeys.v39002, maskMove565), (EN.Certificate.SharedKeys.v45212,
       maskMove1138)]⟩,
     ⟨(blockIndex 199), (blockIndex 233), mark199, mark233, template341, [
       (EN.Certificate.SharedKeys.v38997, maskMove565), (EN.Certificate.SharedKeys.v45215,
       maskMove1138)]⟩,
     ⟨(blockIndex 199), (blockIndex 234), mark199, mark234, template342, [
       (EN.Certificate.SharedKeys.v33678, maskMove572), (EN.Certificate.SharedKeys.v45177,
       maskMove1151)]⟩,
     ⟨(blockIndex 199), (blockIndex 235), mark199, mark235, template342, [
       (EN.Certificate.SharedKeys.v33715, maskMove572), (EN.Certificate.SharedKeys.v45227,
       maskMove1151)]⟩,
     ⟨(blockIndex 199), (blockIndex 236), mark199, mark236, template342, [
       (EN.Certificate.SharedKeys.v33718, maskMove572), (EN.Certificate.SharedKeys.v45235,
       maskMove1151)]⟩,
     ⟨(blockIndex 199), (blockIndex 237), mark199, mark237, template342, [
       (EN.Certificate.SharedKeys.v33712, maskMove572), (EN.Certificate.SharedKeys.v45234,
       maskMove1151)]⟩,
     ⟨(blockIndex 199), (blockIndex 238), mark199, mark238, template342, [
       (EN.Certificate.SharedKeys.v33667, maskMove572), (EN.Certificate.SharedKeys.v45189,
       maskMove1151)]⟩,
     ⟨(blockIndex 199), (blockIndex 239), mark199, mark239, template342, [
       (EN.Certificate.SharedKeys.v33688, maskMove572), (EN.Certificate.SharedKeys.v45219,
       maskMove1151)]⟩,
     ⟨(blockIndex 199), (blockIndex 240), mark199, mark240, template342, [
       (EN.Certificate.SharedKeys.v33697, maskMove572), (EN.Certificate.SharedKeys.v45200,
       maskMove1151)]⟩,
     ⟨(blockIndex 199), (blockIndex 241), mark199, mark241, template342, [
       (EN.Certificate.SharedKeys.v33716, maskMove572), (EN.Certificate.SharedKeys.v45237,
       maskMove1151)]⟩,
     ⟨(blockIndex 199), (blockIndex 242), mark199, mark242, template342, [
       (EN.Certificate.SharedKeys.v33717, maskMove572), (EN.Certificate.SharedKeys.v45236,
       maskMove1151)]⟩,
     ⟨(blockIndex 199), (blockIndex 243), mark199, mark243, template342, [
       (EN.Certificate.SharedKeys.v33713, maskMove572), (EN.Certificate.SharedKeys.v45238,
       maskMove1151)]⟩,
     ⟨(blockIndex 199), (blockIndex 244), mark199, mark244, template343, [
       (EN.Certificate.SharedKeys.v39610, maskMove574), (EN.Certificate.SharedKeys.v45350,
       maskMove1153)]⟩,
     ⟨(blockIndex 199), (blockIndex 245), mark199, mark245, template343, [
       (EN.Certificate.SharedKeys.v39663, maskMove574), (EN.Certificate.SharedKeys.v45358,
       maskMove1153)]⟩,
     ⟨(blockIndex 199), (blockIndex 246), mark199, mark246, template343, [
       (EN.Certificate.SharedKeys.v39665, maskMove574), (EN.Certificate.SharedKeys.v45381,
       maskMove1153)]⟩,
     ⟨(blockIndex 199), (blockIndex 247), mark199, mark247, template343, [
       (EN.Certificate.SharedKeys.v39660, maskMove574), (EN.Certificate.SharedKeys.v45380,
       maskMove1153)]⟩,
     ⟨(blockIndex 199), (blockIndex 248), mark199, mark248, template343, [
       (EN.Certificate.SharedKeys.v39664, maskMove574), (EN.Certificate.SharedKeys.v45370,
       maskMove1153)]⟩,
     ⟨(blockIndex 199), (blockIndex 249), mark199, mark249, template343, [
       (EN.Certificate.SharedKeys.v39622, maskMove574), (EN.Certificate.SharedKeys.v45362,
       maskMove1154)]⟩,
     ⟨(blockIndex 199), (blockIndex 250), mark199, mark250, template343, [
       (EN.Certificate.SharedKeys.v39643, maskMove574), (EN.Certificate.SharedKeys.v45383,
       maskMove1153)]⟩,
     ⟨(blockIndex 199), (blockIndex 251), mark199, mark251, template343, [
       (EN.Certificate.SharedKeys.v39633, maskMove574), (EN.Certificate.SharedKeys.v45373,
       maskMove1154)]⟩,
     ⟨(blockIndex 199), (blockIndex 252), mark199, mark252, template343, [
       (EN.Certificate.SharedKeys.v39667, maskMove574), (EN.Certificate.SharedKeys.v45385,
       maskMove1153)]⟩] (by checked_rfl)

end Representatives9632

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives9664


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0010

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 199), (blockIndex 253), mark199, mark253, template343, [
      (EN.Certificate.SharedKeys.v39666, maskMove574), (EN.Certificate.SharedKeys.v45384,
      maskMove1153)]⟩,
     ⟨(blockIndex 199), (blockIndex 254), mark199, mark254, template343, [
       (EN.Certificate.SharedKeys.v39661, maskMove574), (EN.Certificate.SharedKeys.v45387,
       maskMove1153)]⟩,
     ⟨(blockIndex 199), (blockIndex 295), mark199, mark295, template344, [
       (EN.Certificate.SharedKeys.v39896, maskMove614), (EN.Certificate.SharedKeys.v45776,
       maskMove1206)]⟩,
     ⟨(blockIndex 199), (blockIndex 296), mark199, mark296, template344, [
       (EN.Certificate.SharedKeys.v39899, maskMove614), (EN.Certificate.SharedKeys.v45783,
       maskMove1206)]⟩,
     ⟨(blockIndex 199), (blockIndex 298), mark199, mark298, template344, [
       (EN.Certificate.SharedKeys.v39892, maskMove614), (EN.Certificate.SharedKeys.v45793,
       maskMove1206)]⟩,
     ⟨(blockIndex 199), (blockIndex 299), mark199, mark299, template344, [
       (EN.Certificate.SharedKeys.v39895, maskMove614), (EN.Certificate.SharedKeys.v45788,
       maskMove1207)]⟩,
     ⟨(blockIndex 199), (blockIndex 301), mark199, mark301, template344, [
       (EN.Certificate.SharedKeys.v39898, maskMove614), (EN.Certificate.SharedKeys.v45799,
       maskMove1206)]⟩,
     ⟨(blockIndex 199), (blockIndex 302), mark199, mark302, template344, [
       (EN.Certificate.SharedKeys.v39900, maskMove614), (EN.Certificate.SharedKeys.v45795,
       maskMove1206)]⟩,
     ⟨(blockIndex 199), (blockIndex 304), mark199, mark304, template344, [
       (EN.Certificate.SharedKeys.v39893, maskMove614), (EN.Certificate.SharedKeys.v45796,
       maskMove1206)]⟩,
     ⟨(blockIndex 199), (blockIndex 305), mark199, mark305, template345, [
       (EN.Certificate.SharedKeys.v44342, maskMove618), (EN.Certificate.SharedKeys.v45825,
       maskMove1211)]⟩,
     ⟨(blockIndex 199), (blockIndex 306), mark199, mark306, template345, [
       (EN.Certificate.SharedKeys.v44373, maskMove618), (EN.Certificate.SharedKeys.v45835,
       maskMove1211)]⟩,
     ⟨(blockIndex 199), (blockIndex 308), mark199, mark308, template345, [
       (EN.Certificate.SharedKeys.v44369, maskMove618), (EN.Certificate.SharedKeys.v45845,
       maskMove1211)]⟩,
     ⟨(blockIndex 199), (blockIndex 309), mark199, mark309, template345, [
       (EN.Certificate.SharedKeys.v44372, maskMove618), (EN.Certificate.SharedKeys.v45815,
       maskMove1211)]⟩,
     ⟨(blockIndex 199), (blockIndex 310), mark199, mark310, template345, [
       (EN.Certificate.SharedKeys.v44352, maskMove618), (EN.Certificate.SharedKeys.v45851,
       maskMove1211)]⟩,
     ⟨(blockIndex 199), (blockIndex 312), mark199, mark312, template345, [
       (EN.Certificate.SharedKeys.v44375, maskMove618), (EN.Certificate.SharedKeys.v45852,
       maskMove1211)]⟩,
     ⟨(blockIndex 199), (blockIndex 313), mark199, mark313, template345, [
       (EN.Certificate.SharedKeys.v44374, maskMove618), (EN.Certificate.SharedKeys.v45847,
       maskMove1211)]⟩,
     ⟨(blockIndex 199), (blockIndex 315), mark199, mark315, template345, [
       (EN.Certificate.SharedKeys.v44370, maskMove618), (EN.Certificate.SharedKeys.v45848,
       maskMove1211)]⟩,
     ⟨(blockIndex 199), (blockIndex 316), mark199, mark316, template346, [
       (EN.Certificate.SharedKeys.v40478, maskMove634), (EN.Certificate.SharedKeys.v45829,
       maskMove1231)]⟩,
     ⟨(blockIndex 199), (blockIndex 317), mark199, mark317, template346, [
       (EN.Certificate.SharedKeys.v40493, maskMove634), (EN.Certificate.SharedKeys.v45875,
       maskMove1231)]⟩,
     ⟨(blockIndex 199), (blockIndex 319), mark199, mark319, template346, [
       (EN.Certificate.SharedKeys.v40489, maskMove634), (EN.Certificate.SharedKeys.v45873,
       maskMove1231)]⟩,
     ⟨(blockIndex 199), (blockIndex 320), mark199, mark320, template346, [
       (EN.Certificate.SharedKeys.v40470, maskMove634), (EN.Certificate.SharedKeys.v45840,
       maskMove1231)]⟩,
     ⟨(blockIndex 199), (blockIndex 322), mark199, mark322, template346, [
       (EN.Certificate.SharedKeys.v40479, maskMove636), (EN.Certificate.SharedKeys.v45819,
       maskMove1231)]⟩,
     ⟨(blockIndex 199), (blockIndex 323), mark199, mark323, template346, [
       (EN.Certificate.SharedKeys.v40492, maskMove634), (EN.Certificate.SharedKeys.v45876,
       maskMove1231)]⟩,
     ⟨(blockIndex 199), (blockIndex 324), mark199, mark324, template346, [
       (EN.Certificate.SharedKeys.v40494, maskMove634), (EN.Certificate.SharedKeys.v45863,
       maskMove1231)]⟩,
     ⟨(blockIndex 199), (blockIndex 326), mark199, mark326, template346, [
       (EN.Certificate.SharedKeys.v40490, maskMove634), (EN.Certificate.SharedKeys.v45856,
       maskMove1231)]⟩,
     ⟨(blockIndex 199), (blockIndex 327), mark199, mark327, template347, [
       (EN.Certificate.SharedKeys.v44476, maskMove639), (EN.Certificate.SharedKeys.v46072,
       maskMove1237)]⟩,
     ⟨(blockIndex 199), (blockIndex 328), mark199, mark328, template347, [
       (EN.Certificate.SharedKeys.v44502, maskMove639), (EN.Certificate.SharedKeys.v46077,
       maskMove1237)]⟩,
     ⟨(blockIndex 199), (blockIndex 330), mark199, mark330, template347, [
       (EN.Certificate.SharedKeys.v44498, maskMove639), (EN.Certificate.SharedKeys.v46083,
       maskMove1237)]⟩,
     ⟨(blockIndex 199), (blockIndex 331), mark199, mark331, template347, [
       (EN.Certificate.SharedKeys.v44501, maskMove639), (EN.Certificate.SharedKeys.v46047,
       maskMove1237)]⟩,
     ⟨(blockIndex 199), (blockIndex 332), mark199, mark332, template347, [
       (EN.Certificate.SharedKeys.v44486, maskMove639), (EN.Certificate.SharedKeys.v46078,
       maskMove1239)]⟩,
     ⟨(blockIndex 199), (blockIndex 334), mark199, mark334, template347, [
       (EN.Certificate.SharedKeys.v44477, maskMove641), (EN.Certificate.SharedKeys.v46048,
       maskMove1239)]⟩,
     ⟨(blockIndex 199), (blockIndex 335), mark199, mark335, template347, [
       (EN.Certificate.SharedKeys.v44504, maskMove639), (EN.Certificate.SharedKeys.v46086,
       maskMove1237)]⟩] (by checked_rfl)

end Representatives9664

namespace Representatives9696


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part014

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0010

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 199), (blockIndex 336), mark199, mark336, template347, [
      (EN.Certificate.SharedKeys.v44503, maskMove639), (EN.Certificate.SharedKeys.v46067,
      maskMove1237)]⟩,
     ⟨(blockIndex 199), (blockIndex 338), mark199, mark338, template347, [
       (EN.Certificate.SharedKeys.v44499, maskMove639), (EN.Certificate.SharedKeys.v46058,
       maskMove1239)]⟩,
     ⟨(blockIndex 200), (blockIndex 200), mark200, mark200, template338, [
       (EN.Certificate.SharedKeys.v23844, maskMove551), (EN.Certificate.SharedKeys.v44831,
       maskMove1117)]⟩,
     ⟨(blockIndex 200), (blockIndex 201), mark200, mark201, template338, [
       (EN.Certificate.SharedKeys.v23845, maskMove551), (EN.Certificate.SharedKeys.v44833,
       maskMove1117)]⟩,
     ⟨(blockIndex 200), (blockIndex 202), mark200, mark202, template338, [
       (EN.Certificate.SharedKeys.v23846, maskMove552), (EN.Certificate.SharedKeys.v44832,
       maskMove1118)]⟩,
     ⟨(blockIndex 200), (blockIndex 203), mark200, mark203, template338, [
       (EN.Certificate.SharedKeys.v23851, maskMove551), (EN.Certificate.SharedKeys.v44837,
       maskMove1117)]⟩,
     ⟨(blockIndex 200), (blockIndex 204), mark200, mark204, template338, [
       (EN.Certificate.SharedKeys.v23848, maskMove552), (EN.Certificate.SharedKeys.v44838,
       maskMove1118)]⟩,
     ⟨(blockIndex 200), (blockIndex 205), mark200, mark205, template339, [
       (EN.Certificate.SharedKeys.v32959, maskMove554), (EN.Certificate.SharedKeys.v44927,
       maskMove1121)]⟩,
     ⟨(blockIndex 200), (blockIndex 206), mark200, mark206, template339, [
       (EN.Certificate.SharedKeys.v32975, maskMove554), (EN.Certificate.SharedKeys.v44937,
       maskMove1121)]⟩,
     ⟨(blockIndex 200), (blockIndex 207), mark200, mark207, template339, [
       (EN.Certificate.SharedKeys.v32976, maskMove554), (EN.Certificate.SharedKeys.v44940,
       maskMove1121)]⟩,
     ⟨(blockIndex 200), (blockIndex 208), mark200, mark208, template339, [
       (EN.Certificate.SharedKeys.v32972, maskMove554), (EN.Certificate.SharedKeys.v44939,
       maskMove1121)]⟩,
     ⟨(blockIndex 200), (blockIndex 209), mark200, mark209, template339, [
       (EN.Certificate.SharedKeys.v32977, maskMove554), (EN.Certificate.SharedKeys.v44938,
       maskMove1121)]⟩,
     ⟨(blockIndex 200), (blockIndex 210), mark200, mark210, template339, [
       (EN.Certificate.SharedKeys.v32968, maskMove554), (EN.Certificate.SharedKeys.v44933,
       maskMove1121)]⟩,
     ⟨(blockIndex 200), (blockIndex 211), mark200, mark211, template339, [
       (EN.Certificate.SharedKeys.v32969, maskMove554), (EN.Certificate.SharedKeys.v44936,
       maskMove1121)]⟩,
     ⟨(blockIndex 200), (blockIndex 212), mark200, mark212, template339, [
       (EN.Certificate.SharedKeys.v32970, maskMove554), (EN.Certificate.SharedKeys.v44934,
       maskMove1121)]⟩,
     ⟨(blockIndex 200), (blockIndex 213), mark200, mark213, template339, [
       (EN.Certificate.SharedKeys.v32978, maskMove554), (EN.Certificate.SharedKeys.v44941,
       maskMove1121)]⟩,
     ⟨(blockIndex 200), (blockIndex 214), mark200, mark214, template339, [
       (EN.Certificate.SharedKeys.v32973, maskMove554), (EN.Certificate.SharedKeys.v44942,
       maskMove1121)]⟩,
     ⟨(blockIndex 200), (blockIndex 219), mark200, mark219, template340, [
       (EN.Certificate.SharedKeys.v31748, maskMove563), (EN.Certificate.SharedKeys.v45108,
       maskMove1136)]⟩,
     ⟨(blockIndex 200), (blockIndex 220), mark200, mark220, template340, [
       (EN.Certificate.SharedKeys.v31750, maskMove563), (EN.Certificate.SharedKeys.v45111,
       maskMove1136)]⟩,
     ⟨(blockIndex 200), (blockIndex 221), mark200, mark221, template340, [
       (EN.Certificate.SharedKeys.v31750, maskMove564), (EN.Certificate.SharedKeys.v45111,
       maskMove1137)]⟩,
     ⟨(blockIndex 200), (blockIndex 222), mark200, mark222, template340, [
       (EN.Certificate.SharedKeys.v31751, maskMove564), (EN.Certificate.SharedKeys.v45110,
       maskMove1137)]⟩,
     ⟨(blockIndex 200), (blockIndex 223), mark200, mark223, template340, [
       (EN.Certificate.SharedKeys.v31740, maskMove563), (EN.Certificate.SharedKeys.v45114,
       maskMove1136)]⟩,
     ⟨(blockIndex 200), (blockIndex 224), mark200, mark224, template341, [
       (EN.Certificate.SharedKeys.v38955, maskMove565), (EN.Certificate.SharedKeys.v45176,
       maskMove1138)]⟩,
     ⟨(blockIndex 200), (blockIndex 225), mark200, mark225, template341, [
       (EN.Certificate.SharedKeys.v38972, maskMove565), (EN.Certificate.SharedKeys.v45188,
       maskMove1138)]⟩,
     ⟨(blockIndex 200), (blockIndex 226), mark200, mark226, template341, [
       (EN.Certificate.SharedKeys.v38974, maskMove565), (EN.Certificate.SharedKeys.v45218,
       maskMove1138)]⟩,
     ⟨(blockIndex 200), (blockIndex 227), mark200, mark227, template341, [
       (EN.Certificate.SharedKeys.v38969, maskMove565), (EN.Certificate.SharedKeys.v45209,
       maskMove1138)]⟩,
     ⟨(blockIndex 200), (blockIndex 228), mark200, mark228, template341, [
       (EN.Certificate.SharedKeys.v38973, maskMove565), (EN.Certificate.SharedKeys.v45199,
       maskMove1138)]⟩,
     ⟨(blockIndex 200), (blockIndex 229), mark200, mark229, template341, [
       (EN.Certificate.SharedKeys.v38966, maskMove565), (EN.Certificate.SharedKeys.v45226,
       maskMove1138)]⟩,
     ⟨(blockIndex 200), (blockIndex 230), mark200, mark230, template341, [
       (EN.Certificate.SharedKeys.v38967, maskMove565), (EN.Certificate.SharedKeys.v45228,
       maskMove1138)]⟩,
     ⟨(blockIndex 200), (blockIndex 231), mark200, mark231, template341, [
       (EN.Certificate.SharedKeys.v38976, maskMove565), (EN.Certificate.SharedKeys.v45230,
       maskMove1138)]⟩,
     ⟨(blockIndex 200), (blockIndex 232), mark200, mark232, template341, [
       (EN.Certificate.SharedKeys.v38975, maskMove565), (EN.Certificate.SharedKeys.v45229,
       maskMove1138)]⟩,
     ⟨(blockIndex 200), (blockIndex 233), mark200, mark233, template341, [
       (EN.Certificate.SharedKeys.v38970, maskMove565), (EN.Certificate.SharedKeys.v45232,
       maskMove1138)]⟩] (by checked_rfl)

end Representatives9696

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives9728


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0010

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 200), (blockIndex 234), mark200, mark234, template342, [
      (EN.Certificate.SharedKeys.v33663, maskMove572), (EN.Certificate.SharedKeys.v45172,
      maskMove1151)]⟩,
     ⟨(blockIndex 200), (blockIndex 235), mark200, mark235, template342, [
       (EN.Certificate.SharedKeys.v33670, maskMove572), (EN.Certificate.SharedKeys.v45188,
       maskMove1151)]⟩,
     ⟨(blockIndex 200), (blockIndex 236), mark200, mark236, template342, [
       (EN.Certificate.SharedKeys.v33673, maskMove572), (EN.Certificate.SharedKeys.v45190,
       maskMove1151)]⟩,
     ⟨(blockIndex 200), (blockIndex 237), mark200, mark237, template342, [
       (EN.Certificate.SharedKeys.v33667, maskMove572), (EN.Certificate.SharedKeys.v45189,
       maskMove1151)]⟩,
     ⟨(blockIndex 200), (blockIndex 238), mark200, mark238, template342, [
       (EN.Certificate.SharedKeys.v33662, maskMove572), (EN.Certificate.SharedKeys.v45184,
       maskMove1151)]⟩,
     ⟨(blockIndex 200), (blockIndex 239), mark200, mark239, template342, [
       (EN.Certificate.SharedKeys.v33664, maskMove572), (EN.Certificate.SharedKeys.v45187,
       maskMove1151)]⟩,
     ⟨(blockIndex 200), (blockIndex 240), mark200, mark240, template342, [
       (EN.Certificate.SharedKeys.v33665, maskMove572), (EN.Certificate.SharedKeys.v45185,
       maskMove1151)]⟩,
     ⟨(blockIndex 200), (blockIndex 241), mark200, mark241, template342, [
       (EN.Certificate.SharedKeys.v33671, maskMove572), (EN.Certificate.SharedKeys.v45192,
       maskMove1151)]⟩,
     ⟨(blockIndex 200), (blockIndex 242), mark200, mark242, template342, [
       (EN.Certificate.SharedKeys.v33672, maskMove572), (EN.Certificate.SharedKeys.v45191,
       maskMove1151)]⟩,
     ⟨(blockIndex 200), (blockIndex 243), mark200, mark243, template342, [
       (EN.Certificate.SharedKeys.v33668, maskMove572), (EN.Certificate.SharedKeys.v45193,
       maskMove1151)]⟩,
     ⟨(blockIndex 200), (blockIndex 244), mark200, mark244, template343, [
       (EN.Certificate.SharedKeys.v39606, maskMove574), (EN.Certificate.SharedKeys.v45348,
       maskMove1154)]⟩,
     ⟨(blockIndex 200), (blockIndex 245), mark200, mark245, template343, [
       (EN.Certificate.SharedKeys.v39625, maskMove574), (EN.Certificate.SharedKeys.v45360,
       maskMove1154)]⟩,
     ⟨(blockIndex 200), (blockIndex 246), mark200, mark246, template343, [
       (EN.Certificate.SharedKeys.v39627, maskMove574), (EN.Certificate.SharedKeys.v45363,
       maskMove1154)]⟩,
     ⟨(blockIndex 200), (blockIndex 247), mark200, mark247, template343, [
       (EN.Certificate.SharedKeys.v39622, maskMove574), (EN.Certificate.SharedKeys.v45362,
       maskMove1154)]⟩,
     ⟨(blockIndex 200), (blockIndex 248), mark200, mark248, template343, [
       (EN.Certificate.SharedKeys.v39626, maskMove574), (EN.Certificate.SharedKeys.v45361,
       maskMove1154)]⟩,
     ⟨(blockIndex 200), (blockIndex 249), mark200, mark249, template343, [
       (EN.Certificate.SharedKeys.v39618, maskMove574), (EN.Certificate.SharedKeys.v45356,
       maskMove1154)]⟩,
     ⟨(blockIndex 200), (blockIndex 250), mark200, mark250, template343, [
       (EN.Certificate.SharedKeys.v39620, maskMove574), (EN.Certificate.SharedKeys.v45359,
       maskMove1154)]⟩,
     ⟨(blockIndex 200), (blockIndex 251), mark200, mark251, template343, [
       (EN.Certificate.SharedKeys.v39619, maskMove574), (EN.Certificate.SharedKeys.v45357,
       maskMove1154)]⟩,
     ⟨(blockIndex 200), (blockIndex 252), mark200, mark252, template343, [
       (EN.Certificate.SharedKeys.v39629, maskMove574), (EN.Certificate.SharedKeys.v45365,
       maskMove1154)]⟩,
     ⟨(blockIndex 200), (blockIndex 253), mark200, mark253, template343, [
       (EN.Certificate.SharedKeys.v39628, maskMove574), (EN.Certificate.SharedKeys.v45364,
       maskMove1154)]⟩,
     ⟨(blockIndex 200), (blockIndex 254), mark200, mark254, template343, [
       (EN.Certificate.SharedKeys.v39623, maskMove574), (EN.Certificate.SharedKeys.v45366,
       maskMove1154)]⟩,
     ⟨(blockIndex 200), (blockIndex 259), mark200, mark259, template348, [
       (EN.Certificate.SharedKeys.v31760, maskMove587), (EN.Certificate.SharedKeys.v45122,
       maskMove1174)]⟩,
     ⟨(blockIndex 200), (blockIndex 261), mark200, mark261, template348, [
       (EN.Certificate.SharedKeys.v31762, maskMove587), (EN.Certificate.SharedKeys.v45123,
       maskMove1176)]⟩,
     ⟨(blockIndex 200), (blockIndex 262), mark200, mark262, template348, [
       (EN.Certificate.SharedKeys.v31763, maskMove587), (EN.Certificate.SharedKeys.v45119,
       maskMove1177)]⟩,
     ⟨(blockIndex 200), (blockIndex 263), mark200, mark263, template348, [
       (EN.Certificate.SharedKeys.v31742, maskMove587), (EN.Certificate.SharedKeys.v45124,
       maskMove1174)]⟩,
     ⟨(blockIndex 200), (blockIndex 264), mark200, mark264, template349, [
       (EN.Certificate.SharedKeys.v38956, maskMove589), (EN.Certificate.SharedKeys.v45178,
       maskMove1178)]⟩,
     ⟨(blockIndex 200), (blockIndex 265), mark200, mark265, template349, [
       (EN.Certificate.SharedKeys.v38984, maskMove589), (EN.Certificate.SharedKeys.v45220,
       maskMove1178)]⟩,
     ⟨(blockIndex 200), (blockIndex 266), mark200, mark266, template349, [
       (EN.Certificate.SharedKeys.v38982, maskMove589), (EN.Certificate.SharedKeys.v45190,
       maskMove1178)]⟩,
     ⟨(blockIndex 200), (blockIndex 267), mark200, mark267, template349, [
       (EN.Certificate.SharedKeys.v38979, maskMove589), (EN.Certificate.SharedKeys.v45211,
       maskMove1178)]⟩,
     ⟨(blockIndex 200), (blockIndex 268), mark200, mark268, template349, [
       (EN.Certificate.SharedKeys.v38983, maskMove589), (EN.Certificate.SharedKeys.v45201,
       maskMove1178)]⟩,
     ⟨(blockIndex 200), (blockIndex 269), mark200, mark269, template349, [
       (EN.Certificate.SharedKeys.v38977, maskMove589), (EN.Certificate.SharedKeys.v45241,
       maskMove1178)]⟩,
     ⟨(blockIndex 200), (blockIndex 270), mark200, mark270, template349, [
       (EN.Certificate.SharedKeys.v38967, maskMove589), (EN.Certificate.SharedKeys.v45228,
       maskMove1178)]⟩] (by checked_rfl)

end Representatives9728

namespace Representatives9760


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0010

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 200), (blockIndex 271), mark200, mark271, template349, [
      (EN.Certificate.SharedKeys.v38986, maskMove589), (EN.Certificate.SharedKeys.v45243,
      maskMove1178)]⟩,
     ⟨(blockIndex 200), (blockIndex 272), mark200, mark272, template349, [
       (EN.Certificate.SharedKeys.v38985, maskMove589), (EN.Certificate.SharedKeys.v45242,
       maskMove1178)]⟩,
     ⟨(blockIndex 200), (blockIndex 273), mark200, mark273, template349, [
       (EN.Certificate.SharedKeys.v38980, maskMove589), (EN.Certificate.SharedKeys.v45245,
       maskMove1178)]⟩,
     ⟨(blockIndex 200), (blockIndex 274), mark200, mark274, template350, [
       (EN.Certificate.SharedKeys.v33675, maskMove600), (EN.Certificate.SharedKeys.v45175,
       maskMove1191)]⟩,
     ⟨(blockIndex 200), (blockIndex 275), mark200, mark275, template350, [
       (EN.Certificate.SharedKeys.v33694, maskMove600), (EN.Certificate.SharedKeys.v45220,
       maskMove1191)]⟩,
     ⟨(blockIndex 200), (blockIndex 276), mark200, mark276, template350, [
       (EN.Certificate.SharedKeys.v33691, maskMove600), (EN.Certificate.SharedKeys.v45218,
       maskMove1191)]⟩,
     ⟨(blockIndex 200), (blockIndex 277), mark200, mark277, template350, [
       (EN.Certificate.SharedKeys.v33688, maskMove600), (EN.Certificate.SharedKeys.v45219,
       maskMove1191)]⟩,
     ⟨(blockIndex 200), (blockIndex 278), mark200, mark278, template350, [
       (EN.Certificate.SharedKeys.v33685, maskMove600), (EN.Certificate.SharedKeys.v45217,
       maskMove1191)]⟩,
     ⟨(blockIndex 200), (blockIndex 279), mark200, mark279, template350, [
       (EN.Certificate.SharedKeys.v33664, maskMove600), (EN.Certificate.SharedKeys.v45187,
       maskMove1191)]⟩,
     ⟨(blockIndex 200), (blockIndex 280), mark200, mark280, template350, [
       (EN.Certificate.SharedKeys.v33686, maskMove600), (EN.Certificate.SharedKeys.v45198,
       maskMove1191)]⟩,
     ⟨(blockIndex 200), (blockIndex 281), mark200, mark281, template350, [
       (EN.Certificate.SharedKeys.v33692, maskMove600), (EN.Certificate.SharedKeys.v45222,
       maskMove1191)]⟩,
     ⟨(blockIndex 200), (blockIndex 282), mark200, mark282, template350, [
       (EN.Certificate.SharedKeys.v33693, maskMove600), (EN.Certificate.SharedKeys.v45221,
       maskMove1191)]⟩,
     ⟨(blockIndex 200), (blockIndex 283), mark200, mark283, template350, [
       (EN.Certificate.SharedKeys.v33689, maskMove600), (EN.Certificate.SharedKeys.v45223,
       maskMove1191)]⟩,
     ⟨(blockIndex 200), (blockIndex 284), mark200, mark284, template351, [
       (EN.Certificate.SharedKeys.v39608, maskMove602), (EN.Certificate.SharedKeys.v45351,
       maskMove1194)]⟩,
     ⟨(blockIndex 200), (blockIndex 285), mark200, mark285, template351, [
       (EN.Certificate.SharedKeys.v39648, maskMove602), (EN.Certificate.SharedKeys.v45390,
       maskMove1194)]⟩,
     ⟨(blockIndex 200), (blockIndex 286), mark200, mark286, template351, [
       (EN.Certificate.SharedKeys.v39646, maskMove602), (EN.Certificate.SharedKeys.v45363,
       maskMove1193)]⟩,
     ⟨(blockIndex 200), (blockIndex 287), mark200, mark287, template351, [
       (EN.Certificate.SharedKeys.v39643, maskMove602), (EN.Certificate.SharedKeys.v45383,
       maskMove1193)]⟩,
     ⟨(blockIndex 200), (blockIndex 288), mark200, mark288, template351, [
       (EN.Certificate.SharedKeys.v39647, maskMove602), (EN.Certificate.SharedKeys.v45374,
       maskMove1193)]⟩,
     ⟨(blockIndex 200), (blockIndex 289), mark200, mark289, template351, [
       (EN.Certificate.SharedKeys.v39641, maskMove602), (EN.Certificate.SharedKeys.v45389,
       maskMove1194)]⟩,
     ⟨(blockIndex 200), (blockIndex 290), mark200, mark290, template351, [
       (EN.Certificate.SharedKeys.v39620, maskMove602), (EN.Certificate.SharedKeys.v45359,
       maskMove1194)]⟩,
     ⟨(blockIndex 200), (blockIndex 291), mark200, mark291, template351, [
       (EN.Certificate.SharedKeys.v39631, maskMove602), (EN.Certificate.SharedKeys.v45371,
       maskMove1194)]⟩,
     ⟨(blockIndex 200), (blockIndex 292), mark200, mark292, template351, [
       (EN.Certificate.SharedKeys.v39650, maskMove602), (EN.Certificate.SharedKeys.v45392,
       maskMove1194)]⟩,
     ⟨(blockIndex 200), (blockIndex 293), mark200, mark293, template351, [
       (EN.Certificate.SharedKeys.v39649, maskMove602), (EN.Certificate.SharedKeys.v45391,
       maskMove1194)]⟩,
     ⟨(blockIndex 200), (blockIndex 294), mark200, mark294, template351, [
       (EN.Certificate.SharedKeys.v39644, maskMove602), (EN.Certificate.SharedKeys.v45393,
       maskMove1194)]⟩,
     ⟨(blockIndex 200), (blockIndex 295), mark200, mark295, template344, [
       (EN.Certificate.SharedKeys.v39918, maskMove614), (EN.Certificate.SharedKeys.v45775,
       maskMove1207)]⟩,
     ⟨(blockIndex 200), (blockIndex 296), mark200, mark296, template344, [
       (EN.Certificate.SharedKeys.v39921, maskMove614), (EN.Certificate.SharedKeys.v45790,
       maskMove1207)]⟩,
     ⟨(blockIndex 200), (blockIndex 297), mark200, mark297, template344, [
       (EN.Certificate.SharedKeys.v39923, maskMove614), (EN.Certificate.SharedKeys.v45791,
       maskMove1207)]⟩,
     ⟨(blockIndex 200), (blockIndex 298), mark200, mark298, template344, [
       (EN.Certificate.SharedKeys.v39895, maskMove614), (EN.Certificate.SharedKeys.v45788,
       maskMove1207)]⟩,
     ⟨(blockIndex 200), (blockIndex 299), mark200, mark299, template344, [
       (EN.Certificate.SharedKeys.v39916, maskMove614), (EN.Certificate.SharedKeys.v45781,
       maskMove1207)]⟩,
     ⟨(blockIndex 200), (blockIndex 300), mark200, mark300, template344, [
       (EN.Certificate.SharedKeys.v39917, maskMove614), (EN.Certificate.SharedKeys.v45782,
       maskMove1207)]⟩,
     ⟨(blockIndex 200), (blockIndex 301), mark200, mark301, template344, [
       (EN.Certificate.SharedKeys.v39920, maskMove614), (EN.Certificate.SharedKeys.v45792,
       maskMove1207)]⟩,
     ⟨(blockIndex 200), (blockIndex 302), mark200, mark302, template344, [
       (EN.Certificate.SharedKeys.v39922, maskMove614), (EN.Certificate.SharedKeys.v45785,
       maskMove1207)]⟩] (by checked_rfl)

end Representatives9760

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives9792


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0010

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 200), (blockIndex 303), mark200, mark303, template344, [
      (EN.Certificate.SharedKeys.v39924, maskMove614), (EN.Certificate.SharedKeys.v45786,
      maskMove1207)]⟩,
     ⟨(blockIndex 200), (blockIndex 304), mark200, mark304, template344, [
       (EN.Certificate.SharedKeys.v39903, maskMove614), (EN.Certificate.SharedKeys.v45784,
       maskMove1207)]⟩,
     ⟨(blockIndex 200), (blockIndex 305), mark200, mark305, template345, [
       (EN.Certificate.SharedKeys.v44340, maskMove618), (EN.Certificate.SharedKeys.v45831,
       maskMove1211)]⟩,
     ⟨(blockIndex 200), (blockIndex 306), mark200, mark306, template345, [
       (EN.Certificate.SharedKeys.v44356, maskMove618), (EN.Certificate.SharedKeys.v45842,
       maskMove1211)]⟩,
     ⟨(blockIndex 200), (blockIndex 307), mark200, mark307, template345, [
       (EN.Certificate.SharedKeys.v44357, maskMove618), (EN.Certificate.SharedKeys.v45843,
       maskMove1212)]⟩,
     ⟨(blockIndex 200), (blockIndex 308), mark200, mark308, template345, [
       (EN.Certificate.SharedKeys.v44352, maskMove618), (EN.Certificate.SharedKeys.v45851,
       maskMove1211)]⟩,
     ⟨(blockIndex 200), (blockIndex 309), mark200, mark309, template345, [
       (EN.Certificate.SharedKeys.v44355, maskMove618), (EN.Certificate.SharedKeys.v45821,
       maskMove1211)]⟩,
     ⟨(blockIndex 200), (blockIndex 310), mark200, mark310, template345, [
       (EN.Certificate.SharedKeys.v44349, maskMove618), (EN.Certificate.SharedKeys.v45880,
       maskMove1211)]⟩,
     ⟨(blockIndex 200), (blockIndex 311), mark200, mark311, template345, [
       (EN.Certificate.SharedKeys.v44350, maskMove618), (EN.Certificate.SharedKeys.v45881,
       maskMove1211)]⟩,
     ⟨(blockIndex 200), (blockIndex 312), mark200, mark312, template345, [
       (EN.Certificate.SharedKeys.v44360, maskMove618), (EN.Certificate.SharedKeys.v45882,
       maskMove1211)]⟩,
     ⟨(blockIndex 200), (blockIndex 313), mark200, mark313, template345, [
       (EN.Certificate.SharedKeys.v44358, maskMove618), (EN.Certificate.SharedKeys.v45865,
       maskMove1211)]⟩,
     ⟨(blockIndex 200), (blockIndex 314), mark200, mark314, template345, [
       (EN.Certificate.SharedKeys.v44359, maskMove618), (EN.Certificate.SharedKeys.v45866,
       maskMove1212)]⟩,
     ⟨(blockIndex 200), (blockIndex 315), mark200, mark315, template345, [
       (EN.Certificate.SharedKeys.v44353, maskMove618), (EN.Certificate.SharedKeys.v45871,
       maskMove1211)]⟩,
     ⟨(blockIndex 200), (blockIndex 316), mark200, mark316, template346, [
       (EN.Certificate.SharedKeys.v40468, maskMove634), (EN.Certificate.SharedKeys.v45824,
       maskMove1231)]⟩,
     ⟨(blockIndex 200), (blockIndex 317), mark200, mark317, template346, [
       (EN.Certificate.SharedKeys.v40473, maskMove634), (EN.Certificate.SharedKeys.v45842,
       maskMove1231)]⟩,
     ⟨(blockIndex 200), (blockIndex 318), mark200, mark318, template346, [
       (EN.Certificate.SharedKeys.v40474, maskMove634), (EN.Certificate.SharedKeys.v45843,
       maskMove1231)]⟩,
     ⟨(blockIndex 200), (blockIndex 319), mark200, mark319, template346, [
       (EN.Certificate.SharedKeys.v40470, maskMove634), (EN.Certificate.SharedKeys.v45840,
       maskMove1231)]⟩,
     ⟨(blockIndex 200), (blockIndex 320), mark200, mark320, template346, [
       (EN.Certificate.SharedKeys.v40466, maskMove634), (EN.Certificate.SharedKeys.v45833,
       maskMove1231)]⟩,
     ⟨(blockIndex 200), (blockIndex 321), mark200, mark321, template346, [
       (EN.Certificate.SharedKeys.v40467, maskMove634), (EN.Certificate.SharedKeys.v45834,
       maskMove1231)]⟩,
     ⟨(blockIndex 200), (blockIndex 322), mark200, mark322, template346, [
       (EN.Certificate.SharedKeys.v40468, maskMove636), (EN.Certificate.SharedKeys.v45814,
       maskMove1231)]⟩,
     ⟨(blockIndex 200), (blockIndex 323), mark200, mark323, template346, [
       (EN.Certificate.SharedKeys.v40472, maskMove634), (EN.Certificate.SharedKeys.v45844,
       maskMove1231)]⟩,
     ⟨(blockIndex 200), (blockIndex 324), mark200, mark324, template346, [
       (EN.Certificate.SharedKeys.v40473, maskMove636), (EN.Certificate.SharedKeys.v45837,
       maskMove1231)]⟩,
     ⟨(blockIndex 200), (blockIndex 325), mark200, mark325, template346, [
       (EN.Certificate.SharedKeys.v40474, maskMove636), (EN.Certificate.SharedKeys.v45838,
       maskMove1231)]⟩,
     ⟨(blockIndex 200), (blockIndex 326), mark200, mark326, template346, [
       (EN.Certificate.SharedKeys.v40470, maskMove636), (EN.Certificate.SharedKeys.v45836,
       maskMove1231)]⟩,
     ⟨(blockIndex 200), (blockIndex 327), mark200, mark327, template347, [
       (EN.Certificate.SharedKeys.v44474, maskMove639), (EN.Certificate.SharedKeys.v46071,
       maskMove1239)]⟩,
     ⟨(blockIndex 200), (blockIndex 328), mark200, mark328, template347, [
       (EN.Certificate.SharedKeys.v44489, maskMove639), (EN.Certificate.SharedKeys.v46080,
       maskMove1239)]⟩,
     ⟨(blockIndex 200), (blockIndex 329), mark200, mark329, template347, [
       (EN.Certificate.SharedKeys.v44490, maskMove639), (EN.Certificate.SharedKeys.v46081,
       maskMove1239)]⟩,
     ⟨(blockIndex 200), (blockIndex 330), mark200, mark330, template347, [
       (EN.Certificate.SharedKeys.v44486, maskMove639), (EN.Certificate.SharedKeys.v46078,
       maskMove1239)]⟩,
     ⟨(blockIndex 200), (blockIndex 331), mark200, mark331, template347, [
       (EN.Certificate.SharedKeys.v44488, maskMove639), (EN.Certificate.SharedKeys.v46050,
       maskMove1237)]⟩,
     ⟨(blockIndex 200), (blockIndex 332), mark200, mark332, template347, [
       (EN.Certificate.SharedKeys.v44483, maskMove639), (EN.Certificate.SharedKeys.v46075,
       maskMove1239)]⟩,
     ⟨(blockIndex 200), (blockIndex 333), mark200, mark333, template347, [
       (EN.Certificate.SharedKeys.v44484, maskMove639), (EN.Certificate.SharedKeys.v46076,
       maskMove1239)]⟩,
     ⟨(blockIndex 200), (blockIndex 334), mark200, mark334, template347, [
       (EN.Certificate.SharedKeys.v44474, maskMove641), (EN.Certificate.SharedKeys.v46046,
       maskMove1239)]⟩] (by checked_rfl)

end Representatives9792

namespace Representatives9824


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part014

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0010

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 200), (blockIndex 335), mark200, mark335, template347, [
      (EN.Certificate.SharedKeys.v44491, maskMove639), (EN.Certificate.SharedKeys.v46082,
      maskMove1239)]⟩,
     ⟨(blockIndex 200), (blockIndex 336), mark200, mark336, template347, [
       (EN.Certificate.SharedKeys.v44489, maskMove641), (EN.Certificate.SharedKeys.v46065,
       maskMove1239)]⟩,
     ⟨(blockIndex 200), (blockIndex 337), mark200, mark337, template347, [
       (EN.Certificate.SharedKeys.v44490, maskMove641), (EN.Certificate.SharedKeys.v46066,
       maskMove1240)]⟩,
     ⟨(blockIndex 200), (blockIndex 338), mark200, mark338, template347, [
       (EN.Certificate.SharedKeys.v44486, maskMove641), (EN.Certificate.SharedKeys.v46056,
       maskMove1239)]⟩,
     ⟨(blockIndex 202), (blockIndex 202), mark202, mark202, template338, [
       (EN.Certificate.SharedKeys.v23853, maskMove551), (EN.Certificate.SharedKeys.v44841,
       maskMove1117)]⟩,
     ⟨(blockIndex 202), (blockIndex 203), mark202, mark203, template338, [
       (EN.Certificate.SharedKeys.v23858, maskMove551), (EN.Certificate.SharedKeys.v44844,
       maskMove1117)]⟩,
     ⟨(blockIndex 202), (blockIndex 204), mark202, mark204, template338, [
       (EN.Certificate.SharedKeys.v23856, maskMove551), (EN.Certificate.SharedKeys.v44846,
       maskMove1117)]⟩,
     ⟨(blockIndex 202), (blockIndex 205), mark202, mark205, template339, [
       (EN.Certificate.SharedKeys.v32961, maskMove554), (EN.Certificate.SharedKeys.v44929,
       maskMove1121)]⟩,
     ⟨(blockIndex 202), (blockIndex 206), mark202, mark206, template339, [
       (EN.Certificate.SharedKeys.v32991, maskMove554), (EN.Certificate.SharedKeys.v44939,
       maskMove1120)]⟩,
     ⟨(blockIndex 202), (blockIndex 208), mark202, mark208, template339, [
       (EN.Certificate.SharedKeys.v32988, maskMove554), (EN.Certificate.SharedKeys.v44954,
       maskMove1121)]⟩,
     ⟨(blockIndex 202), (blockIndex 209), mark202, mark209, template339, [
       (EN.Certificate.SharedKeys.v32992, maskMove554), (EN.Certificate.SharedKeys.v44948,
       maskMove1120)]⟩,
     ⟨(blockIndex 202), (blockIndex 210), mark202, mark210, template339, [
       (EN.Certificate.SharedKeys.v32971, maskMove554), (EN.Certificate.SharedKeys.v44935,
       maskMove1121)]⟩,
     ⟨(blockIndex 202), (blockIndex 212), mark202, mark212, template339, [
       (EN.Certificate.SharedKeys.v32980, maskMove554), (EN.Certificate.SharedKeys.v44946,
       maskMove1121)]⟩,
     ⟨(blockIndex 202), (blockIndex 213), mark202, mark213, template339, [
       (EN.Certificate.SharedKeys.v32993, maskMove554), (EN.Certificate.SharedKeys.v44955,
       maskMove1121)]⟩,
     ⟨(blockIndex 202), (blockIndex 214), mark202, mark214, template339, [
       (EN.Certificate.SharedKeys.v32989, maskMove554), (EN.Certificate.SharedKeys.v44956,
       maskMove1121)]⟩,
     ⟨(blockIndex 202), (blockIndex 220), mark202, mark220, template340, [
       (EN.Certificate.SharedKeys.v31761, maskMove563), (EN.Certificate.SharedKeys.v45117,
       maskMove1134)]⟩,
     ⟨(blockIndex 202), (blockIndex 222), mark202, mark222, template340, [
       (EN.Certificate.SharedKeys.v31766, maskMove563), (EN.Certificate.SharedKeys.v45118,
       maskMove1136)]⟩,
     ⟨(blockIndex 202), (blockIndex 223), mark202, mark223, template340, [
       (EN.Certificate.SharedKeys.v31743, maskMove563), (EN.Certificate.SharedKeys.v45120,
       maskMove1134)]⟩,
     ⟨(blockIndex 202), (blockIndex 224), mark202, mark224, template341, [
       (EN.Certificate.SharedKeys.v38957, maskMove565), (EN.Certificate.SharedKeys.v45177,
       maskMove1138)]⟩,
     ⟨(blockIndex 202), (blockIndex 225), mark202, mark225, template341, [
       (EN.Certificate.SharedKeys.v38991, maskMove565), (EN.Certificate.SharedKeys.v45189,
       maskMove1138)]⟩,
     ⟨(blockIndex 202), (blockIndex 226), mark202, mark226, template341, [
       (EN.Certificate.SharedKeys.v38993, maskMove565), (EN.Certificate.SharedKeys.v45219,
       maskMove1138)]⟩,
     ⟨(blockIndex 202), (blockIndex 227), mark202, mark227, template341, [
       (EN.Certificate.SharedKeys.v38988, maskMove565), (EN.Certificate.SharedKeys.v45210,
       maskMove1138)]⟩,
     ⟨(blockIndex 202), (blockIndex 228), mark202, mark228, template341, [
       (EN.Certificate.SharedKeys.v38992, maskMove565), (EN.Certificate.SharedKeys.v45200,
       maskMove1138)]⟩,
     ⟨(blockIndex 202), (blockIndex 229), mark202, mark229, template341, [
       (EN.Certificate.SharedKeys.v38968, maskMove565), (EN.Certificate.SharedKeys.v45227,
       maskMove1138)]⟩,
     ⟨(blockIndex 202), (blockIndex 230), mark202, mark230, template341, [
       (EN.Certificate.SharedKeys.v38978, maskMove565), (EN.Certificate.SharedKeys.v45235,
       maskMove1138)]⟩,
     ⟨(blockIndex 202), (blockIndex 231), mark202, mark231, template341, [
       (EN.Certificate.SharedKeys.v38995, maskMove565), (EN.Certificate.SharedKeys.v45237,
       maskMove1138)]⟩,
     ⟨(blockIndex 202), (blockIndex 232), mark202, mark232, template341, [
       (EN.Certificate.SharedKeys.v38994, maskMove565), (EN.Certificate.SharedKeys.v45236,
       maskMove1138)]⟩,
     ⟨(blockIndex 202), (blockIndex 233), mark202, mark233, template341, [
       (EN.Certificate.SharedKeys.v38989, maskMove565), (EN.Certificate.SharedKeys.v45239,
       maskMove1138)]⟩,
     ⟨(blockIndex 202), (blockIndex 234), mark202, mark234, template342, [
       (EN.Certificate.SharedKeys.v33677, maskMove572), (EN.Certificate.SharedKeys.v45174,
       maskMove1151)]⟩,
     ⟨(blockIndex 202), (blockIndex 235), mark202, mark235, template342, [
       (EN.Certificate.SharedKeys.v33708, maskMove572), (EN.Certificate.SharedKeys.v45209,
       maskMove1151)]⟩,
     ⟨(blockIndex 202), (blockIndex 236), mark202, mark236, template342, [
       (EN.Certificate.SharedKeys.v33711, maskMove572), (EN.Certificate.SharedKeys.v45211,
       maskMove1151)]⟩,
     ⟨(blockIndex 202), (blockIndex 237), mark202, mark237, template342, [
       (EN.Certificate.SharedKeys.v33705, maskMove572), (EN.Certificate.SharedKeys.v45210,
       maskMove1151)]⟩] (by checked_rfl)

end Representatives9824

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives9856


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0010

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 202), (blockIndex 238), mark202, mark238, template342, [
      (EN.Certificate.SharedKeys.v33666, maskMove572), (EN.Certificate.SharedKeys.v45186,
      maskMove1151)]⟩,
     ⟨(blockIndex 202), (blockIndex 239), mark202, mark239, template342, [
       (EN.Certificate.SharedKeys.v33687, maskMove572), (EN.Certificate.SharedKeys.v45208,
       maskMove1151)]⟩,
     ⟨(blockIndex 202), (blockIndex 240), mark202, mark240, template342, [
       (EN.Certificate.SharedKeys.v33696, maskMove572), (EN.Certificate.SharedKeys.v45197,
       maskMove1151)]⟩,
     ⟨(blockIndex 202), (blockIndex 241), mark202, mark241, template342, [
       (EN.Certificate.SharedKeys.v33709, maskMove572), (EN.Certificate.SharedKeys.v45213,
       maskMove1151)]⟩,
     ⟨(blockIndex 202), (blockIndex 242), mark202, mark242, template342, [
       (EN.Certificate.SharedKeys.v33710, maskMove572), (EN.Certificate.SharedKeys.v45212,
       maskMove1151)]⟩,
     ⟨(blockIndex 202), (blockIndex 243), mark202, mark243, template342, [
       (EN.Certificate.SharedKeys.v33706, maskMove572), (EN.Certificate.SharedKeys.v45214,
       maskMove1151)]⟩,
     ⟨(blockIndex 202), (blockIndex 244), mark202, mark244, template343, [
       (EN.Certificate.SharedKeys.v39609, maskMove574), (EN.Certificate.SharedKeys.v45350,
       maskMove1154)]⟩,
     ⟨(blockIndex 202), (blockIndex 245), mark202, mark245, template343, [
       (EN.Certificate.SharedKeys.v39655, maskMove574), (EN.Certificate.SharedKeys.v45362,
       maskMove1153)]⟩,
     ⟨(blockIndex 202), (blockIndex 246), mark202, mark246, template343, [
       (EN.Certificate.SharedKeys.v39657, maskMove574), (EN.Certificate.SharedKeys.v45383,
       maskMove1154)]⟩,
     ⟨(blockIndex 202), (blockIndex 247), mark202, mark247, template343, [
       (EN.Certificate.SharedKeys.v39652, maskMove574), (EN.Certificate.SharedKeys.v45382,
       maskMove1154)]⟩,
     ⟨(blockIndex 202), (blockIndex 248), mark202, mark248, template343, [
       (EN.Certificate.SharedKeys.v39656, maskMove574), (EN.Certificate.SharedKeys.v45373,
       maskMove1153)]⟩,
     ⟨(blockIndex 202), (blockIndex 249), mark202, mark249, template343, [
       (EN.Certificate.SharedKeys.v39621, maskMove574), (EN.Certificate.SharedKeys.v45358,
       maskMove1154)]⟩,
     ⟨(blockIndex 202), (blockIndex 250), mark202, mark250, template343, [
       (EN.Certificate.SharedKeys.v39642, maskMove574), (EN.Certificate.SharedKeys.v45381,
       maskMove1154)]⟩,
     ⟨(blockIndex 202), (blockIndex 251), mark202, mark251, template343, [
       (EN.Certificate.SharedKeys.v39632, maskMove574), (EN.Certificate.SharedKeys.v45370,
       maskMove1154)]⟩,
     ⟨(blockIndex 202), (blockIndex 252), mark202, mark252, template343, [
       (EN.Certificate.SharedKeys.v39659, maskMove574), (EN.Certificate.SharedKeys.v45385,
       maskMove1154)]⟩,
     ⟨(blockIndex 202), (blockIndex 253), mark202, mark253, template343, [
       (EN.Certificate.SharedKeys.v39658, maskMove574), (EN.Certificate.SharedKeys.v45384,
       maskMove1154)]⟩,
     ⟨(blockIndex 202), (blockIndex 254), mark202, mark254, template343, [
       (EN.Certificate.SharedKeys.v39653, maskMove574), (EN.Certificate.SharedKeys.v45386,
       maskMove1154)]⟩,
     ⟨(blockIndex 202), (blockIndex 295), mark202, mark295, template344, [
       (EN.Certificate.SharedKeys.v39926, maskMove614), (EN.Certificate.SharedKeys.v45776,
       maskMove1207)]⟩,
     ⟨(blockIndex 202), (blockIndex 296), mark202, mark296, template344, [
       (EN.Certificate.SharedKeys.v39932, maskMove614), (EN.Certificate.SharedKeys.v45788,
       maskMove1206)]⟩,
     ⟨(blockIndex 202), (blockIndex 298), mark202, mark298, template344, [
       (EN.Certificate.SharedKeys.v39897, maskMove614), (EN.Certificate.SharedKeys.v45797,
       maskMove1207)]⟩,
     ⟨(blockIndex 202), (blockIndex 299), mark202, mark299, template344, [
       (EN.Certificate.SharedKeys.v39919, maskMove614), (EN.Certificate.SharedKeys.v45783,
       maskMove1207)]⟩,
     ⟨(blockIndex 202), (blockIndex 301), mark202, mark301, template344, [
       (EN.Certificate.SharedKeys.v39931, maskMove614), (EN.Certificate.SharedKeys.v45799,
       maskMove1207)]⟩,
     ⟨(blockIndex 202), (blockIndex 302), mark202, mark302, template344, [
       (EN.Certificate.SharedKeys.v39933, maskMove614), (EN.Certificate.SharedKeys.v45795,
       maskMove1207)]⟩,
     ⟨(blockIndex 202), (blockIndex 304), mark202, mark304, template344, [
       (EN.Certificate.SharedKeys.v39905, maskMove614), (EN.Certificate.SharedKeys.v45794,
       maskMove1207)]⟩,
     ⟨(blockIndex 202), (blockIndex 305), mark202, mark305, template345, [
       (EN.Certificate.SharedKeys.v44341, maskMove618), (EN.Certificate.SharedKeys.v45829,
       maskMove1211)]⟩,
     ⟨(blockIndex 202), (blockIndex 306), mark202, mark306, template345, [
       (EN.Certificate.SharedKeys.v44366, maskMove618), (EN.Certificate.SharedKeys.v45840,
       maskMove1211)]⟩,
     ⟨(blockIndex 202), (blockIndex 308), mark202, mark308, template345, [
       (EN.Certificate.SharedKeys.v44362, maskMove618), (EN.Certificate.SharedKeys.v45849,
       maskMove1211)]⟩,
     ⟨(blockIndex 202), (blockIndex 309), mark202, mark309, template345, [
       (EN.Certificate.SharedKeys.v44365, maskMove618), (EN.Certificate.SharedKeys.v45819,
       maskMove1211)]⟩,
     ⟨(blockIndex 202), (blockIndex 310), mark202, mark310, template345, [
       (EN.Certificate.SharedKeys.v44351, maskMove618), (EN.Certificate.SharedKeys.v45875,
       maskMove1211)]⟩,
     ⟨(blockIndex 202), (blockIndex 312), mark202, mark312, template345, [
       (EN.Certificate.SharedKeys.v44368, maskMove618), (EN.Certificate.SharedKeys.v45876,
       maskMove1211)]⟩,
     ⟨(blockIndex 202), (blockIndex 313), mark202, mark313, template345, [
       (EN.Certificate.SharedKeys.v44367, maskMove618), (EN.Certificate.SharedKeys.v45863,
       maskMove1211)]⟩,
     ⟨(blockIndex 202), (blockIndex 315), mark202, mark315, template345, [
       (EN.Certificate.SharedKeys.v44363, maskMove618), (EN.Certificate.SharedKeys.v45869,
       maskMove1211)]⟩] (by checked_rfl)

end Representatives9856

namespace Representatives9888


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part014

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0010

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 202), (blockIndex 316), mark202, mark316, template346, [
      (EN.Certificate.SharedKeys.v40477, maskMove634), (EN.Certificate.SharedKeys.v45825,
      maskMove1231)]⟩,
     ⟨(blockIndex 202), (blockIndex 317), mark202, mark317, template346, [
       (EN.Certificate.SharedKeys.v40488, maskMove634), (EN.Certificate.SharedKeys.v45851,
       maskMove1231)]⟩,
     ⟨(blockIndex 202), (blockIndex 319), mark202, mark319, template346, [
       (EN.Certificate.SharedKeys.v40485, maskMove634), (EN.Certificate.SharedKeys.v45849,
       maskMove1231)]⟩,
     ⟨(blockIndex 202), (blockIndex 320), mark202, mark320, template346, [
       (EN.Certificate.SharedKeys.v40469, maskMove634), (EN.Certificate.SharedKeys.v45835,
       maskMove1231)]⟩,
     ⟨(blockIndex 202), (blockIndex 322), mark202, mark322, template346, [
       (EN.Certificate.SharedKeys.v40477, maskMove636), (EN.Certificate.SharedKeys.v45815,
       maskMove1231)]⟩,
     ⟨(blockIndex 202), (blockIndex 323), mark202, mark323, template346, [
       (EN.Certificate.SharedKeys.v40487, maskMove634), (EN.Certificate.SharedKeys.v45852,
       maskMove1231)]⟩,
     ⟨(blockIndex 202), (blockIndex 324), mark202, mark324, template346, [
       (EN.Certificate.SharedKeys.v40488, maskMove636), (EN.Certificate.SharedKeys.v45847,
       maskMove1231)]⟩,
     ⟨(blockIndex 202), (blockIndex 326), mark202, mark326, template346, [
       (EN.Certificate.SharedKeys.v40485, maskMove636), (EN.Certificate.SharedKeys.v45846,
       maskMove1231)]⟩,
     ⟨(blockIndex 202), (blockIndex 327), mark202, mark327, template347, [
       (EN.Certificate.SharedKeys.v44475, maskMove639), (EN.Certificate.SharedKeys.v46072,
       maskMove1239)]⟩,
     ⟨(blockIndex 202), (blockIndex 328), mark202, mark328, template347, [
       (EN.Certificate.SharedKeys.v44496, maskMove639), (EN.Certificate.SharedKeys.v46078,
       maskMove1237)]⟩,
     ⟨(blockIndex 202), (blockIndex 330), mark202, mark330, template347, [
       (EN.Certificate.SharedKeys.v44493, maskMove639), (EN.Certificate.SharedKeys.v46084,
       maskMove1239)]⟩,
     ⟨(blockIndex 202), (blockIndex 331), mark202, mark331, template347, [
       (EN.Certificate.SharedKeys.v44495, maskMove639), (EN.Certificate.SharedKeys.v46048,
       maskMove1237)]⟩,
     ⟨(blockIndex 202), (blockIndex 332), mark202, mark332, template347, [
       (EN.Certificate.SharedKeys.v44485, maskMove639), (EN.Certificate.SharedKeys.v46077,
       maskMove1239)]⟩,
     ⟨(blockIndex 202), (blockIndex 334), mark202, mark334, template347, [
       (EN.Certificate.SharedKeys.v44475, maskMove641), (EN.Certificate.SharedKeys.v46047,
       maskMove1239)]⟩,
     ⟨(blockIndex 202), (blockIndex 335), mark202, mark335, template347, [
       (EN.Certificate.SharedKeys.v44497, maskMove639), (EN.Certificate.SharedKeys.v46086,
       maskMove1239)]⟩,
     ⟨(blockIndex 202), (blockIndex 336), mark202, mark336, template347, [
       (EN.Certificate.SharedKeys.v44496, maskMove641), (EN.Certificate.SharedKeys.v46067,
       maskMove1239)]⟩,
     ⟨(blockIndex 202), (blockIndex 338), mark202, mark338, template347, [
       (EN.Certificate.SharedKeys.v44493, maskMove641), (EN.Certificate.SharedKeys.v46057,
       maskMove1239)]⟩,
     ⟨(blockIndex 203), (blockIndex 203), mark203, mark203, template338, [
       (EN.Certificate.SharedKeys.v23870, maskMove551), (EN.Certificate.SharedKeys.v44858,
       maskMove1117)]⟩,
     ⟨(blockIndex 203), (blockIndex 204), mark203, mark204, template338, [
       (EN.Certificate.SharedKeys.v23866, maskMove552), (EN.Certificate.SharedKeys.v44859,
       maskMove1118)]⟩,
     ⟨(blockIndex 203), (blockIndex 205), mark203, mark205, template339, [
       (EN.Certificate.SharedKeys.v32967, maskMove554), (EN.Certificate.SharedKeys.v44930,
       maskMove1121)]⟩,
     ⟨(blockIndex 203), (blockIndex 206), mark203, mark206, template339, [
       (EN.Certificate.SharedKeys.v33012, maskMove554), (EN.Certificate.SharedKeys.v44941,
       maskMove1120)]⟩,
     ⟨(blockIndex 203), (blockIndex 208), mark203, mark208, template339, [
       (EN.Certificate.SharedKeys.v32999, maskMove554), (EN.Certificate.SharedKeys.v44955,
       maskMove1120)]⟩,
     ⟨(blockIndex 203), (blockIndex 209), mark203, mark209, template339, [
       (EN.Certificate.SharedKeys.v33014, maskMove554), (EN.Certificate.SharedKeys.v44949,
       maskMove1120)]⟩,
     ⟨(blockIndex 203), (blockIndex 210), mark203, mark210, template339, [
       (EN.Certificate.SharedKeys.v32978, maskMove554), (EN.Certificate.SharedKeys.v44941,
       maskMove1121)]⟩,
     ⟨(blockIndex 203), (blockIndex 212), mark203, mark212, template339, [
       (EN.Certificate.SharedKeys.v32986, maskMove554), (EN.Certificate.SharedKeys.v44949,
       maskMove1121)]⟩,
     ⟨(blockIndex 203), (blockIndex 213), mark203, mark213, template339, [
       (EN.Certificate.SharedKeys.v33015, maskMove554), (EN.Certificate.SharedKeys.v44959,
       maskMove1121)]⟩,
     ⟨(blockIndex 203), (blockIndex 214), mark203, mark214, template339, [
       (EN.Certificate.SharedKeys.v33004, maskMove554), (EN.Certificate.SharedKeys.v44960,
       maskMove1121)]⟩,
     ⟨(blockIndex 203), (blockIndex 220), mark203, mark220, template340, [
       (EN.Certificate.SharedKeys.v31762, maskMove563), (EN.Certificate.SharedKeys.v45123,
       maskMove1136)]⟩,
     ⟨(blockIndex 203), (blockIndex 223), mark203, mark223, template340, [
       (EN.Certificate.SharedKeys.v31745, maskMove563), (EN.Certificate.SharedKeys.v45125,
       maskMove1137)]⟩,
     ⟨(blockIndex 203), (blockIndex 224), mark203, mark224, template341, [
       (EN.Certificate.SharedKeys.v38965, maskMove565), (EN.Certificate.SharedKeys.v45180,
       maskMove1138)]⟩,
     ⟨(blockIndex 203), (blockIndex 225), mark203, mark225, template341, [
       (EN.Certificate.SharedKeys.v39021, maskMove565), (EN.Certificate.SharedKeys.v45192,
       maskMove1138)]⟩,
     ⟨(blockIndex 203), (blockIndex 226), mark203, mark226, template341, [
       (EN.Certificate.SharedKeys.v39028, maskMove565), (EN.Certificate.SharedKeys.v45222,
       maskMove1138)]⟩] (by checked_rfl)

end Representatives9888

end EN.Certificate.ReplayFlagActions.Block341
end
end
end

section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives9920


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0010

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 203), (blockIndex 227), mark203, mark227, template341, [
      (EN.Certificate.SharedKeys.v39003, maskMove565), (EN.Certificate.SharedKeys.v45213,
      maskMove1138)]⟩,
     ⟨(blockIndex 203), (blockIndex 228), mark203, mark228, template341, [
       (EN.Certificate.SharedKeys.v39025, maskMove565), (EN.Certificate.SharedKeys.v45203,
       maskMove1138)]⟩,
     ⟨(blockIndex 203), (blockIndex 229), mark203, mark229, template341, [
       (EN.Certificate.SharedKeys.v38976, maskMove565), (EN.Certificate.SharedKeys.v45230,
       maskMove1138)]⟩,
     ⟨(blockIndex 203), (blockIndex 230), mark203, mark230, template341, [
       (EN.Certificate.SharedKeys.v38986, maskMove565), (EN.Certificate.SharedKeys.v45243,
       maskMove1138)]⟩,
     ⟨(blockIndex 203), (blockIndex 231), mark203, mark231, template341, [
       (EN.Certificate.SharedKeys.v39031, maskMove565), (EN.Certificate.SharedKeys.v45252,
       maskMove1138)]⟩,
     ⟨(blockIndex 203), (blockIndex 232), mark203, mark232, template341, [
       (EN.Certificate.SharedKeys.v39030, maskMove565), (EN.Certificate.SharedKeys.v45248,
       maskMove1138)]⟩,
     ⟨(blockIndex 203), (blockIndex 233), mark203, mark233, template341, [
       (EN.Certificate.SharedKeys.v39010, maskMove565), (EN.Certificate.SharedKeys.v45254,
       maskMove1138)]⟩,
     ⟨(blockIndex 203), (blockIndex 234), mark203, mark234, template342, [
       (EN.Certificate.SharedKeys.v33682, maskMove572), (EN.Certificate.SharedKeys.v45180,
       maskMove1151)]⟩,
     ⟨(blockIndex 203), (blockIndex 235), mark203, mark235, template342, [
       (EN.Certificate.SharedKeys.v33731, maskMove572), (EN.Certificate.SharedKeys.v45230,
       maskMove1151)]⟩,
     ⟨(blockIndex 203), (blockIndex 236), mark203, mark236, template342, [
       (EN.Certificate.SharedKeys.v33736, maskMove572), (EN.Certificate.SharedKeys.v45243,
       maskMove1151)]⟩,
     ⟨(blockIndex 203), (blockIndex 237), mark203, mark237, template342, [
       (EN.Certificate.SharedKeys.v33716, maskMove572), (EN.Certificate.SharedKeys.v45237,
       maskMove1151)]⟩,
     ⟨(blockIndex 203), (blockIndex 238), mark203, mark238, template342, [
       (EN.Certificate.SharedKeys.v33671, maskMove572), (EN.Certificate.SharedKeys.v45192,
       maskMove1151)]⟩,
     ⟨(blockIndex 203), (blockIndex 239), mark203, mark239, template342, [
       (EN.Certificate.SharedKeys.v33692, maskMove572), (EN.Certificate.SharedKeys.v45222,
       maskMove1151)]⟩,
     ⟨(blockIndex 203), (blockIndex 240), mark203, mark240, template342, [
       (EN.Certificate.SharedKeys.v33701, maskMove572), (EN.Certificate.SharedKeys.v45203,
       maskMove1151)]⟩,
     ⟨(blockIndex 203), (blockIndex 241), mark203, mark241, template342, [
       (EN.Certificate.SharedKeys.v33734, maskMove572), (EN.Certificate.SharedKeys.v45252,
       maskMove1151)]⟩,
     ⟨(blockIndex 203), (blockIndex 242), mark203, mark242, template342, [
       (EN.Certificate.SharedKeys.v33735, maskMove572), (EN.Certificate.SharedKeys.v45248,
       maskMove1151)]⟩,
     ⟨(blockIndex 203), (blockIndex 243), mark203, mark243, template342, [
       (EN.Certificate.SharedKeys.v33722, maskMove572), (EN.Certificate.SharedKeys.v45253,
       maskMove1151)]⟩,
     ⟨(blockIndex 203), (blockIndex 244), mark203, mark244, template343, [
       (EN.Certificate.SharedKeys.v39617, maskMove574), (EN.Certificate.SharedKeys.v45353,
       maskMove1154)]⟩,
     ⟨(blockIndex 203), (blockIndex 245), mark203, mark245, template343, [
       (EN.Certificate.SharedKeys.v39685, maskMove574), (EN.Certificate.SharedKeys.v45365,
       maskMove1153)]⟩,
     ⟨(blockIndex 203), (blockIndex 246), mark203, mark246, template343, [
       (EN.Certificate.SharedKeys.v39692, maskMove574), (EN.Certificate.SharedKeys.v45392,
       maskMove1153)]⟩,
     ⟨(blockIndex 203), (blockIndex 247), mark203, mark247, template343, [
       (EN.Certificate.SharedKeys.v39667, maskMove574), (EN.Certificate.SharedKeys.v45385,
       maskMove1153)]⟩,
     ⟨(blockIndex 203), (blockIndex 248), mark203, mark248, template343, [
       (EN.Certificate.SharedKeys.v39689, maskMove574), (EN.Certificate.SharedKeys.v45376,
       maskMove1153)]⟩,
     ⟨(blockIndex 203), (blockIndex 249), mark203, mark249, template343, [
       (EN.Certificate.SharedKeys.v39629, maskMove574), (EN.Certificate.SharedKeys.v45365,
       maskMove1154)]⟩,
     ⟨(blockIndex 203), (blockIndex 250), mark203, mark250, template343, [
       (EN.Certificate.SharedKeys.v39650, maskMove574), (EN.Certificate.SharedKeys.v45392,
       maskMove1154)]⟩,
     ⟨(blockIndex 203), (blockIndex 251), mark203, mark251, template343, [
       (EN.Certificate.SharedKeys.v39640, maskMove574), (EN.Certificate.SharedKeys.v45376,
       maskMove1154)]⟩,
     ⟨(blockIndex 203), (blockIndex 252), mark203, mark252, template343, [
       (EN.Certificate.SharedKeys.v39695, maskMove574), (EN.Certificate.SharedKeys.v45400,
       maskMove1154)]⟩,
     ⟨(blockIndex 203), (blockIndex 253), mark203, mark253, template343, [
       (EN.Certificate.SharedKeys.v39694, maskMove574), (EN.Certificate.SharedKeys.v45397,
       maskMove1154)]⟩,
     ⟨(blockIndex 203), (blockIndex 254), mark203, mark254, template343, [
       (EN.Certificate.SharedKeys.v39674, maskMove574), (EN.Certificate.SharedKeys.v45401,
       maskMove1154)]⟩,
     ⟨(blockIndex 203), (blockIndex 295), mark203, mark295, template344, [
       (EN.Certificate.SharedKeys.v39927, maskMove614), (EN.Certificate.SharedKeys.v45780,
       maskMove1207)]⟩,
     ⟨(blockIndex 203), (blockIndex 296), mark203, mark296, template344, [
       (EN.Certificate.SharedKeys.v39935, maskMove614), (EN.Certificate.SharedKeys.v45792,
       maskMove1206)]⟩,
     ⟨(blockIndex 203), (blockIndex 298), mark203, mark298, template344, [
       (EN.Certificate.SharedKeys.v39898, maskMove614), (EN.Certificate.SharedKeys.v45799,
       maskMove1206)]⟩,
     ⟨(blockIndex 203), (blockIndex 299), mark203, mark299, template344, [
       (EN.Certificate.SharedKeys.v39920, maskMove614), (EN.Certificate.SharedKeys.v45792,
       maskMove1207)]⟩] (by checked_rfl)

end Representatives9920

namespace Representatives9952


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part014

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0010

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 203), (blockIndex 301), mark203, mark301, template344, [
      (EN.Certificate.SharedKeys.v39934, maskMove614), (EN.Certificate.SharedKeys.v45811,
      maskMove1207)]⟩,
     ⟨(blockIndex 203), (blockIndex 302), mark203, mark302, template344, [
       (EN.Certificate.SharedKeys.v39936, maskMove614), (EN.Certificate.SharedKeys.v45808,
       maskMove1207)]⟩,
     ⟨(blockIndex 203), (blockIndex 304), mark203, mark304, template344, [
       (EN.Certificate.SharedKeys.v39906, maskMove614), (EN.Certificate.SharedKeys.v45804,
       maskMove1207)]⟩,
     ⟨(blockIndex 203), (blockIndex 305), mark203, mark305, template345, [
       (EN.Certificate.SharedKeys.v44348, maskMove618), (EN.Certificate.SharedKeys.v45832,
       maskMove1211)]⟩,
     ⟨(blockIndex 203), (blockIndex 306), mark203, mark306, template345, [
       (EN.Certificate.SharedKeys.v44395, maskMove618), (EN.Certificate.SharedKeys.v45844,
       maskMove1211)]⟩,
     ⟨(blockIndex 203), (blockIndex 308), mark203, mark308, template345, [
       (EN.Certificate.SharedKeys.v44375, maskMove618), (EN.Certificate.SharedKeys.v45852,
       maskMove1211)]⟩,
     ⟨(blockIndex 203), (blockIndex 309), mark203, mark309, template345, [
       (EN.Certificate.SharedKeys.v44390, maskMove618), (EN.Certificate.SharedKeys.v45822,
       maskMove1211)]⟩,
     ⟨(blockIndex 203), (blockIndex 310), mark203, mark310, template345, [
       (EN.Certificate.SharedKeys.v44360, maskMove618), (EN.Certificate.SharedKeys.v45882,
       maskMove1211)]⟩,
     ⟨(blockIndex 203), (blockIndex 312), mark203, mark312, template345, [
       (EN.Certificate.SharedKeys.v44399, maskMove618), (EN.Certificate.SharedKeys.v45883,
       maskMove1211)]⟩,
     ⟨(blockIndex 203), (blockIndex 313), mark203, mark313, template345, [
       (EN.Certificate.SharedKeys.v44398, maskMove618), (EN.Certificate.SharedKeys.v45867,
       maskMove1211)]⟩,
     ⟨(blockIndex 203), (blockIndex 315), mark203, mark315, template345, [
       (EN.Certificate.SharedKeys.v44381, maskMove618), (EN.Certificate.SharedKeys.v45872,
       maskMove1211)]⟩,
     ⟨(blockIndex 203), (blockIndex 316), mark203, mark316, template346, [
       (EN.Certificate.SharedKeys.v40481, maskMove634), (EN.Certificate.SharedKeys.v45832,
       maskMove1231)]⟩,
     ⟨(blockIndex 203), (blockIndex 317), mark203, mark317, template346, [
       (EN.Certificate.SharedKeys.v40499, maskMove634), (EN.Certificate.SharedKeys.v45882,
       maskMove1231)]⟩,
     ⟨(blockIndex 203), (blockIndex 319), mark203, mark319, template346, [
       (EN.Certificate.SharedKeys.v40492, maskMove634), (EN.Certificate.SharedKeys.v45876,
       maskMove1231)]⟩,
     ⟨(blockIndex 203), (blockIndex 320), mark203, mark320, template346, [
       (EN.Certificate.SharedKeys.v40472, maskMove634), (EN.Certificate.SharedKeys.v45844,
       maskMove1231)]⟩,
     ⟨(blockIndex 203), (blockIndex 322), mark203, mark322, template346, [
       (EN.Certificate.SharedKeys.v40481, maskMove636), (EN.Certificate.SharedKeys.v45822,
       maskMove1231)]⟩,
     ⟨(blockIndex 203), (blockIndex 323), mark203, mark323, template346, [
       (EN.Certificate.SharedKeys.v40498, maskMove634), (EN.Certificate.SharedKeys.v45883,
       maskMove1231)]⟩,
     ⟨(blockIndex 203), (blockIndex 324), mark203, mark324, template346, [
       (EN.Certificate.SharedKeys.v40499, maskMove636), (EN.Certificate.SharedKeys.v45867,
       maskMove1231)]⟩,
     ⟨(blockIndex 203), (blockIndex 326), mark203, mark326, template346, [
       (EN.Certificate.SharedKeys.v40492, maskMove636), (EN.Certificate.SharedKeys.v45859,
       maskMove1231)]⟩,
     ⟨(blockIndex 203), (blockIndex 327), mark203, mark327, template347, [
       (EN.Certificate.SharedKeys.v44482, maskMove639), (EN.Certificate.SharedKeys.v46074,
       maskMove1239)]⟩,
     ⟨(blockIndex 203), (blockIndex 328), mark203, mark328, template347, [
       (EN.Certificate.SharedKeys.v44516, maskMove639), (EN.Certificate.SharedKeys.v46082,
       maskMove1237)]⟩,
     ⟨(blockIndex 203), (blockIndex 330), mark203, mark330, template347, [
       (EN.Certificate.SharedKeys.v44504, maskMove639), (EN.Certificate.SharedKeys.v46086,
       maskMove1237)]⟩,
     ⟨(blockIndex 203), (blockIndex 331), mark203, mark331, template347, [
       (EN.Certificate.SharedKeys.v44511, maskMove639), (EN.Certificate.SharedKeys.v46051,
       maskMove1237)]⟩,
     ⟨(blockIndex 203), (blockIndex 332), mark203, mark332, template347, [
       (EN.Certificate.SharedKeys.v44491, maskMove639), (EN.Certificate.SharedKeys.v46082,
       maskMove1239)]⟩,
     ⟨(blockIndex 203), (blockIndex 334), mark203, mark334, template347, [
       (EN.Certificate.SharedKeys.v44482, maskMove641), (EN.Certificate.SharedKeys.v46051,
       maskMove1239)]⟩,
     ⟨(blockIndex 203), (blockIndex 335), mark203, mark335, template347, [
       (EN.Certificate.SharedKeys.v44517, maskMove639), (EN.Certificate.SharedKeys.v46089,
       maskMove1239)]⟩,
     ⟨(blockIndex 203), (blockIndex 336), mark203, mark336, template347, [
       (EN.Certificate.SharedKeys.v44516, maskMove641), (EN.Certificate.SharedKeys.v46069,
       maskMove1239)]⟩,
     ⟨(blockIndex 203), (blockIndex 338), mark203, mark338, template347, [
       (EN.Certificate.SharedKeys.v44504, maskMove641), (EN.Certificate.SharedKeys.v46061,
       maskMove1239)]⟩,
     ⟨(blockIndex 204), (blockIndex 204), mark204, mark204, template338, [
       (EN.Certificate.SharedKeys.v23864, maskMove551), (EN.Certificate.SharedKeys.v44862,
       maskMove1117)]⟩,
     ⟨(blockIndex 204), (blockIndex 205), mark204, mark205, template339, [
       (EN.Certificate.SharedKeys.v32964, maskMove554), (EN.Certificate.SharedKeys.v44932,
       maskMove1121)]⟩,
     ⟨(blockIndex 204), (blockIndex 206), mark204, mark206, template339, [
       (EN.Certificate.SharedKeys.v33006, maskMove554), (EN.Certificate.SharedKeys.v44944,
       maskMove1120)]⟩,
     ⟨(blockIndex 204), (blockIndex 208), mark204, mark208, template339, [
       (EN.Certificate.SharedKeys.v32996, maskMove554), (EN.Certificate.SharedKeys.v44958,
       maskMove1120)]⟩] (by checked_rfl)

end Representatives9952

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives9984


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0010

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 204), (blockIndex 209), mark204, mark209, template339, [
      (EN.Certificate.SharedKeys.v33007, maskMove554), (EN.Certificate.SharedKeys.v44952,
      maskMove1120)]⟩,
     ⟨(blockIndex 204), (blockIndex 210), mark204, mark210, template339, [
       (EN.Certificate.SharedKeys.v32974, maskMove554), (EN.Certificate.SharedKeys.v44944,
       maskMove1121)]⟩,
     ⟨(blockIndex 204), (blockIndex 212), mark204, mark212, template339, [
       (EN.Certificate.SharedKeys.v32983, maskMove554), (EN.Certificate.SharedKeys.v44952,
       maskMove1121)]⟩,
     ⟨(blockIndex 204), (blockIndex 213), mark204, mark213, template339, [
       (EN.Certificate.SharedKeys.v33008, maskMove554), (EN.Certificate.SharedKeys.v44961,
       maskMove1121)]⟩,
     ⟨(blockIndex 204), (blockIndex 214), mark204, mark214, template339, [
       (EN.Certificate.SharedKeys.v33001, maskMove554), (EN.Certificate.SharedKeys.v44964,
       maskMove1121)]⟩,
     ⟨(blockIndex 204), (blockIndex 223), mark204, mark223, template340, [
       (EN.Certificate.SharedKeys.v31739, maskMove563), (EN.Certificate.SharedKeys.v45127,
       maskMove1136)]⟩,
     ⟨(blockIndex 204), (blockIndex 224), mark204, mark224, template341, [
       (EN.Certificate.SharedKeys.v38960, maskMove565), (EN.Certificate.SharedKeys.v45183,
       maskMove1138)]⟩,
     ⟨(blockIndex 204), (blockIndex 225), mark204, mark225, template341, [
       (EN.Certificate.SharedKeys.v39012, maskMove565), (EN.Certificate.SharedKeys.v45195,
       maskMove1138)]⟩,
     ⟨(blockIndex 204), (blockIndex 226), mark204, mark226, template341, [
       (EN.Certificate.SharedKeys.v39014, maskMove565), (EN.Certificate.SharedKeys.v45225,
       maskMove1138)]⟩,
     ⟨(blockIndex 204), (blockIndex 227), mark204, mark227, template341, [
       (EN.Certificate.SharedKeys.v38998, maskMove565), (EN.Certificate.SharedKeys.v45216,
       maskMove1138)]⟩,
     ⟨(blockIndex 204), (blockIndex 228), mark204, mark228, template341, [
       (EN.Certificate.SharedKeys.v39013, maskMove565), (EN.Certificate.SharedKeys.v45206,
       maskMove1138)]⟩,
     ⟨(blockIndex 204), (blockIndex 229), mark204, mark229, template341, [
       (EN.Certificate.SharedKeys.v38971, maskMove565), (EN.Certificate.SharedKeys.v45233,
       maskMove1138)]⟩,
     ⟨(blockIndex 204), (blockIndex 230), mark204, mark230, template341, [
       (EN.Certificate.SharedKeys.v38981, maskMove565), (EN.Certificate.SharedKeys.v45246,
       maskMove1138)]⟩,
     ⟨(blockIndex 204), (blockIndex 231), mark204, mark231, template341, [
       (EN.Certificate.SharedKeys.v39016, maskMove565), (EN.Certificate.SharedKeys.v45255,
       maskMove1138)]⟩,
     ⟨(blockIndex 204), (blockIndex 232), mark204, mark232, template341, [
       (EN.Certificate.SharedKeys.v39015, maskMove565), (EN.Certificate.SharedKeys.v45251,
       maskMove1138)]⟩,
     ⟨(blockIndex 204), (blockIndex 233), mark204, mark233, template341, [
       (EN.Certificate.SharedKeys.v39005, maskMove565), (EN.Certificate.SharedKeys.v45260,
       maskMove1138)]⟩,
     ⟨(blockIndex 204), (blockIndex 234), mark204, mark234, template342, [
       (EN.Certificate.SharedKeys.v33680, maskMove572), (EN.Certificate.SharedKeys.v45183,
       maskMove1151)]⟩,
     ⟨(blockIndex 204), (blockIndex 235), mark204, mark235, template342, [
       (EN.Certificate.SharedKeys.v33726, maskMove572), (EN.Certificate.SharedKeys.v45233,
       maskMove1151)]⟩,
     ⟨(blockIndex 204), (blockIndex 236), mark204, mark236, template342, [
       (EN.Certificate.SharedKeys.v33729, maskMove572), (EN.Certificate.SharedKeys.v45246,
       maskMove1151)]⟩,
     ⟨(blockIndex 204), (blockIndex 237), mark204, mark237, template342, [
       (EN.Certificate.SharedKeys.v33714, maskMove572), (EN.Certificate.SharedKeys.v45240,
       maskMove1151)]⟩,
     ⟨(blockIndex 204), (blockIndex 238), mark204, mark238, template342, [
       (EN.Certificate.SharedKeys.v33669, maskMove572), (EN.Certificate.SharedKeys.v45195,
       maskMove1151)]⟩,
     ⟨(blockIndex 204), (blockIndex 239), mark204, mark239, template342, [
       (EN.Certificate.SharedKeys.v33690, maskMove572), (EN.Certificate.SharedKeys.v45225,
       maskMove1151)]⟩,
     ⟨(blockIndex 204), (blockIndex 240), mark204, mark240, template342, [
       (EN.Certificate.SharedKeys.v33699, maskMove572), (EN.Certificate.SharedKeys.v45206,
       maskMove1151)]⟩,
     ⟨(blockIndex 204), (blockIndex 241), mark204, mark241, template342, [
       (EN.Certificate.SharedKeys.v33727, maskMove572), (EN.Certificate.SharedKeys.v45255,
       maskMove1151)]⟩,
     ⟨(blockIndex 204), (blockIndex 242), mark204, mark242, template342, [
       (EN.Certificate.SharedKeys.v33728, maskMove572), (EN.Certificate.SharedKeys.v45251,
       maskMove1151)]⟩,
     ⟨(blockIndex 204), (blockIndex 243), mark204, mark243, template342, [
       (EN.Certificate.SharedKeys.v33720, maskMove572), (EN.Certificate.SharedKeys.v45258,
       maskMove1151)]⟩,
     ⟨(blockIndex 204), (blockIndex 244), mark204, mark244, template343, [
       (EN.Certificate.SharedKeys.v39612, maskMove574), (EN.Certificate.SharedKeys.v45355,
       maskMove1154)]⟩,
     ⟨(blockIndex 204), (blockIndex 245), mark204, mark245, template343, [
       (EN.Certificate.SharedKeys.v39676, maskMove574), (EN.Certificate.SharedKeys.v45368,
       maskMove1153)]⟩,
     ⟨(blockIndex 204), (blockIndex 246), mark204, mark246, template343, [
       (EN.Certificate.SharedKeys.v39678, maskMove574), (EN.Certificate.SharedKeys.v45395,
       maskMove1153)]⟩,
     ⟨(blockIndex 204), (blockIndex 247), mark204, mark247, template343, [
       (EN.Certificate.SharedKeys.v39662, maskMove574), (EN.Certificate.SharedKeys.v45388,
       maskMove1153)]⟩,
     ⟨(blockIndex 204), (blockIndex 248), mark204, mark248, template343, [
       (EN.Certificate.SharedKeys.v39677, maskMove574), (EN.Certificate.SharedKeys.v45379,
       maskMove1153)]⟩,
     ⟨(blockIndex 204), (blockIndex 249), mark204, mark249, template343, [
       (EN.Certificate.SharedKeys.v39624, maskMove574), (EN.Certificate.SharedKeys.v45368,
       maskMove1154)]⟩] (by checked_rfl)

end Representatives9984

namespace Representatives10016


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0010

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 204), (blockIndex 250), mark204, mark250, template343, [
      (EN.Certificate.SharedKeys.v39645, maskMove574), (EN.Certificate.SharedKeys.v45395,
      maskMove1154)]⟩,
     ⟨(blockIndex 204), (blockIndex 251), mark204, mark251, template343, [
       (EN.Certificate.SharedKeys.v39635, maskMove574), (EN.Certificate.SharedKeys.v45379,
       maskMove1154)]⟩,
     ⟨(blockIndex 204), (blockIndex 252), mark204, mark252, template343, [
       (EN.Certificate.SharedKeys.v39680, maskMove574), (EN.Certificate.SharedKeys.v45402,
       maskMove1154)]⟩,
     ⟨(blockIndex 204), (blockIndex 253), mark204, mark253, template343, [
       (EN.Certificate.SharedKeys.v39679, maskMove574), (EN.Certificate.SharedKeys.v45399,
       maskMove1154)]⟩,
     ⟨(blockIndex 204), (blockIndex 254), mark204, mark254, template343, [
       (EN.Certificate.SharedKeys.v39669, maskMove574), (EN.Certificate.SharedKeys.v45405,
       maskMove1154)]⟩,
     ⟨(blockIndex 204), (blockIndex 295), mark204, mark295, template344, [
       (EN.Certificate.SharedKeys.v39911, maskMove614), (EN.Certificate.SharedKeys.v45779,
       maskMove1207)]⟩,
     ⟨(blockIndex 204), (blockIndex 296), mark204, mark296, template344, [
       (EN.Certificate.SharedKeys.v39914, maskMove614), (EN.Certificate.SharedKeys.v45789,
       maskMove1206)]⟩,
     ⟨(blockIndex 204), (blockIndex 298), mark204, mark298, template344, [
       (EN.Certificate.SharedKeys.v39894, maskMove614), (EN.Certificate.SharedKeys.v45798,
       maskMove1206)]⟩,
     ⟨(blockIndex 204), (blockIndex 299), mark204, mark299, template344, [
       (EN.Certificate.SharedKeys.v39910, maskMove614), (EN.Certificate.SharedKeys.v45789,
       maskMove1207)]⟩,
     ⟨(blockIndex 204), (blockIndex 301), mark204, mark301, template344, [
       (EN.Certificate.SharedKeys.v39913, maskMove614), (EN.Certificate.SharedKeys.v45810,
       maskMove1207)]⟩,
     ⟨(blockIndex 204), (blockIndex 302), mark204, mark302, template344, [
       (EN.Certificate.SharedKeys.v39915, maskMove614), (EN.Certificate.SharedKeys.v45807,
       maskMove1207)]⟩,
     ⟨(blockIndex 204), (blockIndex 304), mark204, mark304, template344, [
       (EN.Certificate.SharedKeys.v39902, maskMove614), (EN.Certificate.SharedKeys.v45803,
       maskMove1207)]⟩,
     ⟨(blockIndex 204), (blockIndex 305), mark204, mark305, template345, [
       (EN.Certificate.SharedKeys.v44344, maskMove618), (EN.Certificate.SharedKeys.v45830,
       maskMove1211)]⟩,
     ⟨(blockIndex 204), (blockIndex 306), mark204, mark306, template345, [
       (EN.Certificate.SharedKeys.v44384, maskMove618), (EN.Certificate.SharedKeys.v45841,
       maskMove1211)]⟩,
     ⟨(blockIndex 204), (blockIndex 308), mark204, mark308, template345, [
       (EN.Certificate.SharedKeys.v44371, maskMove618), (EN.Certificate.SharedKeys.v45850,
       maskMove1211)]⟩,
     ⟨(blockIndex 204), (blockIndex 309), mark204, mark309, template345, [
       (EN.Certificate.SharedKeys.v44383, maskMove618), (EN.Certificate.SharedKeys.v45820,
       maskMove1211)]⟩,
     ⟨(blockIndex 204), (blockIndex 310), mark204, mark310, template345, [
       (EN.Certificate.SharedKeys.v44354, maskMove618), (EN.Certificate.SharedKeys.v45878,
       maskMove1211)]⟩,
     ⟨(blockIndex 204), (blockIndex 312), mark204, mark312, template345, [
       (EN.Certificate.SharedKeys.v44386, maskMove618), (EN.Certificate.SharedKeys.v45879,
       maskMove1211)]⟩,
     ⟨(blockIndex 204), (blockIndex 313), mark204, mark313, template345, [
       (EN.Certificate.SharedKeys.v44385, maskMove618), (EN.Certificate.SharedKeys.v45864,
       maskMove1211)]⟩,
     ⟨(blockIndex 204), (blockIndex 315), mark204, mark315, template345, [
       (EN.Certificate.SharedKeys.v44377, maskMove618), (EN.Certificate.SharedKeys.v45870,
       maskMove1211)]⟩,
     ⟨(blockIndex 204), (blockIndex 316), mark204, mark316, template346, [
       (EN.Certificate.SharedKeys.v40480, maskMove634), (EN.Certificate.SharedKeys.v45830,
       maskMove1231)]⟩,
     ⟨(blockIndex 204), (blockIndex 317), mark204, mark317, template346, [
       (EN.Certificate.SharedKeys.v40497, maskMove634), (EN.Certificate.SharedKeys.v45878,
       maskMove1231)]⟩,
     ⟨(blockIndex 204), (blockIndex 319), mark204, mark319, template346, [
       (EN.Certificate.SharedKeys.v40491, maskMove634), (EN.Certificate.SharedKeys.v45874,
       maskMove1231)]⟩,
     ⟨(blockIndex 204), (blockIndex 320), mark204, mark320, template346, [
       (EN.Certificate.SharedKeys.v40471, maskMove634), (EN.Certificate.SharedKeys.v45841,
       maskMove1231)]⟩,
     ⟨(blockIndex 204), (blockIndex 322), mark204, mark322, template346, [
       (EN.Certificate.SharedKeys.v40480, maskMove636), (EN.Certificate.SharedKeys.v45820,
       maskMove1231)]⟩,
     ⟨(blockIndex 204), (blockIndex 323), mark204, mark323, template346, [
       (EN.Certificate.SharedKeys.v40496, maskMove634), (EN.Certificate.SharedKeys.v45879,
       maskMove1231)]⟩,
     ⟨(blockIndex 204), (blockIndex 324), mark204, mark324, template346, [
       (EN.Certificate.SharedKeys.v40497, maskMove636), (EN.Certificate.SharedKeys.v45864,
       maskMove1231)]⟩,
     ⟨(blockIndex 204), (blockIndex 326), mark204, mark326, template346, [
       (EN.Certificate.SharedKeys.v40491, maskMove636), (EN.Certificate.SharedKeys.v45857,
       maskMove1231)]⟩,
     ⟨(blockIndex 204), (blockIndex 327), mark204, mark327, template347, [
       (EN.Certificate.SharedKeys.v44478, maskMove639), (EN.Certificate.SharedKeys.v46073,
       maskMove1239)]⟩,
     ⟨(blockIndex 204), (blockIndex 328), mark204, mark328, template347, [
       (EN.Certificate.SharedKeys.v44507, maskMove639), (EN.Certificate.SharedKeys.v46079,
       maskMove1237)]⟩,
     ⟨(blockIndex 204), (blockIndex 330), mark204, mark330, template347, [
       (EN.Certificate.SharedKeys.v44500, maskMove639), (EN.Certificate.SharedKeys.v46085,
       maskMove1237)]⟩,
     ⟨(blockIndex 204), (blockIndex 331), mark204, mark331, template347, [
       (EN.Certificate.SharedKeys.v44506, maskMove639), (EN.Certificate.SharedKeys.v46049,
       maskMove1237)]⟩] (by checked_rfl)

end Representatives10016

end EN.Certificate.ReplayFlagActions.Block341
end
end
end
end
