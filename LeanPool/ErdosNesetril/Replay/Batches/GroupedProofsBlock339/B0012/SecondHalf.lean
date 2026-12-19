/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Replay.Batches.GroupedProofsBlock339.B0012.FirstHalf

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

namespace Representatives16064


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
    [⟨(blockIndex 114), (blockIndex 269), mark114, mark269, template378, [
      (EN.Certificate.SharedKeys.v39482, maskMove586), (EN.Certificate.SharedKeys.v40633,
      maskMove1355)]⟩,
     ⟨(blockIndex 114), (blockIndex 270), mark114, mark270, template378, [
       (EN.Certificate.SharedKeys.v39495, maskMove586), (EN.Certificate.SharedKeys.v40649,
       maskMove1355)]⟩,
     ⟨(blockIndex 114), (blockIndex 271), mark114, mark271, template379, [
       (EN.Certificate.SharedKeys.v39535, maskMove591), (EN.Certificate.SharedKeys.v40669,
       maskMove1358)]⟩,
     ⟨(blockIndex 114), (blockIndex 272), mark114, mark272, template379, [
       (EN.Certificate.SharedKeys.v39546, maskMove591), (EN.Certificate.SharedKeys.v40678,
       maskMove1358)]⟩,
     ⟨(blockIndex 114), (blockIndex 273), mark114, mark273, template379, [
       (EN.Certificate.SharedKeys.v39565, maskMove591), (EN.Certificate.SharedKeys.v40685,
       maskMove1358)]⟩,
     ⟨(blockIndex 114), (blockIndex 274), mark114, mark274, template379, [
       (EN.Certificate.SharedKeys.v39523, maskMove591), (EN.Certificate.SharedKeys.v40661,
       maskMove1358)]⟩,
     ⟨(blockIndex 114), (blockIndex 275), mark114, mark275, template379, [
       (EN.Certificate.SharedKeys.v39597, maskMove591), (EN.Certificate.SharedKeys.v40691,
       maskMove1358)]⟩,
     ⟨(blockIndex 114), (blockIndex 276), mark114, mark276, template379, [
       (EN.Certificate.SharedKeys.v39591, maskMove591), (EN.Certificate.SharedKeys.v40688,
       maskMove1358)]⟩,
     ⟨(blockIndex 114), (blockIndex 277), mark114, mark277, template379, [
       (EN.Certificate.SharedKeys.v39595, maskMove591), (EN.Certificate.SharedKeys.v40689,
       maskMove1358)]⟩,
     ⟨(blockIndex 114), (blockIndex 278), mark114, mark278, template379, [
       (EN.Certificate.SharedKeys.v39580, maskMove591), (EN.Certificate.SharedKeys.v40680,
       maskMove1360)]⟩,
     ⟨(blockIndex 114), (blockIndex 279), mark114, mark279, template379, [
       (EN.Certificate.SharedKeys.v39573, maskMove591), (EN.Certificate.SharedKeys.v40670,
       maskMove1360)]⟩,
     ⟨(blockIndex 114), (blockIndex 280), mark114, mark280, template379, [
       (EN.Certificate.SharedKeys.v39586, maskMove591), (EN.Certificate.SharedKeys.v40686,
       maskMove1360)]⟩,
     ⟨(blockIndex 114), (blockIndex 281), mark114, mark281, template380, [
       (EN.Certificate.SharedKeys.v40015, maskMove602), (EN.Certificate.SharedKeys.v40736,
       maskMove1373)]⟩,
     ⟨(blockIndex 114), (blockIndex 282), mark114, mark282, template380, [
       (EN.Certificate.SharedKeys.v40027, maskMove602), (EN.Certificate.SharedKeys.v40743,
       maskMove1373)]⟩,
     ⟨(blockIndex 114), (blockIndex 283), mark114, mark283, template380, [
       (EN.Certificate.SharedKeys.v40048, maskMove602), (EN.Certificate.SharedKeys.v40748,
       maskMove1373)]⟩,
     ⟨(blockIndex 114), (blockIndex 284), mark114, mark284, template380, [
       (EN.Certificate.SharedKeys.v40087, maskMove602), (EN.Certificate.SharedKeys.v40754,
       maskMove1373)]⟩,
     ⟨(blockIndex 114), (blockIndex 285), mark114, mark285, template380, [
       (EN.Certificate.SharedKeys.v40083, maskMove602), (EN.Certificate.SharedKeys.v40751,
       maskMove1373)]⟩,
     ⟨(blockIndex 114), (blockIndex 286), mark114, mark286, template380, [
       (EN.Certificate.SharedKeys.v40057, maskMove602), (EN.Certificate.SharedKeys.v40702,
       maskMove1373)]⟩,
     ⟨(blockIndex 114), (blockIndex 287), mark114, mark287, template380, [
       (EN.Certificate.SharedKeys.v40092, maskMove602), (EN.Certificate.SharedKeys.v40756,
       maskMove1373)]⟩,
     ⟨(blockIndex 114), (blockIndex 288), mark114, mark288, template380, [
       (EN.Certificate.SharedKeys.v40072, maskMove602), (EN.Certificate.SharedKeys.v40722,
       maskMove1373)]⟩,
     ⟨(blockIndex 114), (blockIndex 289), mark114, mark289, template380, [
       (EN.Certificate.SharedKeys.v40065, maskMove602), (EN.Certificate.SharedKeys.v40711,
       maskMove1373)]⟩,
     ⟨(blockIndex 114), (blockIndex 290), mark114, mark290, template380, [
       (EN.Certificate.SharedKeys.v40078, maskMove602), (EN.Certificate.SharedKeys.v40730,
       maskMove1373)]⟩,
     ⟨(blockIndex 114), (blockIndex 291), mark114, mark291, template381, [
       (EN.Certificate.SharedKeys.v40120, maskMove605), (EN.Certificate.SharedKeys.v40812,
       maskMove1376)]⟩,
     ⟨(blockIndex 114), (blockIndex 292), mark114, mark292, template381, [
       (EN.Certificate.SharedKeys.v40132, maskMove605), (EN.Certificate.SharedKeys.v40819,
       maskMove1376)]⟩,
     ⟨(blockIndex 114), (blockIndex 293), mark114, mark293, template381, [
       (EN.Certificate.SharedKeys.v40153, maskMove605), (EN.Certificate.SharedKeys.v40824,
       maskMove1376)]⟩,
     ⟨(blockIndex 114), (blockIndex 294), mark114, mark294, template381, [
       (EN.Certificate.SharedKeys.v40107, maskMove605), (EN.Certificate.SharedKeys.v40768,
       maskMove1376)]⟩,
     ⟨(blockIndex 114), (blockIndex 295), mark114, mark295, template381, [
       (EN.Certificate.SharedKeys.v40192, maskMove605), (EN.Certificate.SharedKeys.v40830,
       maskMove1376)]⟩,
     ⟨(blockIndex 114), (blockIndex 296), mark114, mark296, template381, [
       (EN.Certificate.SharedKeys.v40188, maskMove605), (EN.Certificate.SharedKeys.v40827,
       maskMove1376)]⟩,
     ⟨(blockIndex 114), (blockIndex 297), mark114, mark297, template381, [
       (EN.Certificate.SharedKeys.v40162, maskMove605), (EN.Certificate.SharedKeys.v40778,
       maskMove1376)]⟩,
     ⟨(blockIndex 114), (blockIndex 298), mark114, mark298, template381, [
       (EN.Certificate.SharedKeys.v40197, maskMove605), (EN.Certificate.SharedKeys.v40832,
       maskMove1376)]⟩,
     ⟨(blockIndex 114), (blockIndex 299), mark114, mark299, template381, [
       (EN.Certificate.SharedKeys.v40177, maskMove605), (EN.Certificate.SharedKeys.v40798,
       maskMove1376)]⟩,
     ⟨(blockIndex 114), (blockIndex 300), mark114, mark300, template381, [
       (EN.Certificate.SharedKeys.v40170, maskMove605), (EN.Certificate.SharedKeys.v40787,
       maskMove1376)]⟩] (by checked_rfl)

end Representatives16064

namespace Representatives16096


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
    [⟨(blockIndex 114), (blockIndex 301), mark114, mark301, template381, [
      (EN.Certificate.SharedKeys.v40183, maskMove605), (EN.Certificate.SharedKeys.v40806,
      maskMove1376)]⟩,
     ⟨(blockIndex 115), (blockIndex 115), mark115, mark115, template361, [
       (EN.Certificate.SharedKeys.v21067, maskMove235), (EN.Certificate.SharedKeys.v31240,
       maskMove966)]⟩,
     ⟨(blockIndex 115), (blockIndex 132), mark115, mark132, template362, [
       (EN.Certificate.SharedKeys.v27231, maskMove246), (EN.Certificate.SharedKeys.v36978,
       maskMove984)]⟩,
     ⟨(blockIndex 115), (blockIndex 133), mark115, mark133, template363, [
       (EN.Certificate.SharedKeys.v31027, maskMove264), (EN.Certificate.SharedKeys.v38033,
       maskMove999)]⟩,
     ⟨(blockIndex 115), (blockIndex 134), mark115, mark134, template363, [
       (EN.Certificate.SharedKeys.v31038, maskMove264), (EN.Certificate.SharedKeys.v38042,
       maskMove997)]⟩,
     ⟨(blockIndex 115), (blockIndex 135), mark115, mark135, template363, [
       (EN.Certificate.SharedKeys.v31057, maskMove264), (EN.Certificate.SharedKeys.v38047,
       maskMove999)]⟩,
     ⟨(blockIndex 115), (blockIndex 136), mark115, mark136, template363, [
       (EN.Certificate.SharedKeys.v31072, maskMove264), (EN.Certificate.SharedKeys.v38058,
       maskMove997)]⟩,
     ⟨(blockIndex 115), (blockIndex 137), mark115, mark137, template363, [
       (EN.Certificate.SharedKeys.v31065, maskMove264), (EN.Certificate.SharedKeys.v38052,
       maskMove999)]⟩,
     ⟨(blockIndex 115), (blockIndex 138), mark115, mark138, template363, [
       (EN.Certificate.SharedKeys.v31078, maskMove264), (EN.Certificate.SharedKeys.v38053,
       maskMove1000)]⟩,
     ⟨(blockIndex 115), (blockIndex 139), mark115, mark139, template363, [
       (EN.Certificate.SharedKeys.v31087, maskMove264), (EN.Certificate.SharedKeys.v38062,
       maskMove997)]⟩,
     ⟨(blockIndex 115), (blockIndex 140), mark115, mark140, template363, [
       (EN.Certificate.SharedKeys.v31093, maskMove264), (EN.Certificate.SharedKeys.v38064,
       maskMove999)]⟩,
     ⟨(blockIndex 115), (blockIndex 141), mark115, mark141, template363, [
       (EN.Certificate.SharedKeys.v31090, maskMove264), (EN.Certificate.SharedKeys.v38060,
       maskMove999)]⟩,
     ⟨(blockIndex 115), (blockIndex 142), mark115, mark142, template364, [
       (EN.Certificate.SharedKeys.v31193, maskMove267), (EN.Certificate.SharedKeys.v38074,
       maskMove1004)]⟩,
     ⟨(blockIndex 115), (blockIndex 143), mark115, mark143, template364, [
       (EN.Certificate.SharedKeys.v31205, maskMove267), (EN.Certificate.SharedKeys.v38083,
       maskMove1003)]⟩,
     ⟨(blockIndex 115), (blockIndex 144), mark115, mark144, template364, [
       (EN.Certificate.SharedKeys.v31220, maskMove267), (EN.Certificate.SharedKeys.v38088,
       maskMove1004)]⟩,
     ⟨(blockIndex 115), (blockIndex 145), mark115, mark145, template364, [
       (EN.Certificate.SharedKeys.v31205, maskMove268), (EN.Certificate.SharedKeys.v38074,
       maskMove1006)]⟩,
     ⟨(blockIndex 115), (blockIndex 146), mark115, mark146, template364, [
       (EN.Certificate.SharedKeys.v31233, maskMove267), (EN.Certificate.SharedKeys.v38103,
       maskMove1003)]⟩,
     ⟨(blockIndex 115), (blockIndex 147), mark115, mark147, template364, [
       (EN.Certificate.SharedKeys.v31226, maskMove267), (EN.Certificate.SharedKeys.v38097,
       maskMove1004)]⟩,
     ⟨(blockIndex 115), (blockIndex 148), mark115, mark148, template364, [
       (EN.Certificate.SharedKeys.v31233, maskMove268), (EN.Certificate.SharedKeys.v38092,
       maskMove1004)]⟩,
     ⟨(blockIndex 115), (blockIndex 149), mark115, mark149, template364, [
       (EN.Certificate.SharedKeys.v31241, maskMove267), (EN.Certificate.SharedKeys.v38105,
       maskMove1003)]⟩,
     ⟨(blockIndex 115), (blockIndex 150), mark115, mark150, template364, [
       (EN.Certificate.SharedKeys.v31244, maskMove267), (EN.Certificate.SharedKeys.v38103,
       maskMove1005)]⟩,
     ⟨(blockIndex 115), (blockIndex 151), mark115, mark151, template364, [
       (EN.Certificate.SharedKeys.v31241, maskMove268), (EN.Certificate.SharedKeys.v38097,
       maskMove1006)]⟩,
     ⟨(blockIndex 115), (blockIndex 152), mark115, mark152, template365, [
       (EN.Certificate.SharedKeys.v09211, maskMove24)]⟩,
     ⟨(blockIndex 115), (blockIndex 153), mark115, mark153, template366, [
       (EN.Certificate.SharedKeys.v34721, maskMove371), (EN.Certificate.SharedKeys.v38503,
       maskMove1123)]⟩,
     ⟨(blockIndex 115), (blockIndex 154), mark115, mark154, template365, [
       (EN.Certificate.SharedKeys.v09266, maskMove23)]⟩,
     ⟨(blockIndex 115), (blockIndex 155), mark115, mark155, template366, [
       (EN.Certificate.SharedKeys.v34735, maskMove370), (EN.Certificate.SharedKeys.v38517,
       maskMove1124)]⟩,
     ⟨(blockIndex 115), (blockIndex 156), mark115, mark156, template365, [
       (EN.Certificate.SharedKeys.v09292, maskMove24)]⟩,
     ⟨(blockIndex 115), (blockIndex 157), mark115, mark157, template366, [
       (EN.Certificate.SharedKeys.v34727, maskMove371), (EN.Certificate.SharedKeys.v38513,
       maskMove1124)]⟩,
     ⟨(blockIndex 115), (blockIndex 158), mark115, mark158, template365, [
       (EN.Certificate.SharedKeys.v09339, maskMove23)]⟩,
     ⟨(blockIndex 115), (blockIndex 159), mark115, mark159, template366, [
       (EN.Certificate.SharedKeys.v34744, maskMove370), (EN.Certificate.SharedKeys.v38515,
       maskMove1124)]⟩,
     ⟨(blockIndex 115), (blockIndex 160), mark115, mark160, template365, [
       (EN.Certificate.SharedKeys.v09312, maskMove24)]⟩,
     ⟨(blockIndex 115), (blockIndex 161), mark115, mark161, template366, [
       (EN.Certificate.SharedKeys.v34739, maskMove371), (EN.Certificate.SharedKeys.v38516,
       maskMove1124)]⟩] (by checked_rfl)

end Representatives16096

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives16128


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
    [⟨(blockIndex 115), (blockIndex 162), mark115, mark162, template365, [
      (EN.Certificate.SharedKeys.v09353, maskMove23)]⟩,
     ⟨(blockIndex 115), (blockIndex 163), mark115, mark163, template366, [
       (EN.Certificate.SharedKeys.v34747, maskMove370), (EN.Certificate.SharedKeys.v38518,
       maskMove1124)]⟩,
     ⟨(blockIndex 115), (blockIndex 164), mark115, mark164, template366, [
       (EN.Certificate.SharedKeys.v34748, maskMove371), (EN.Certificate.SharedKeys.v38514,
       maskMove1124)]⟩,
     ⟨(blockIndex 115), (blockIndex 165), mark115, mark165, template367, [
       (EN.Certificate.SharedKeys.v34804, maskMove376), (EN.Certificate.SharedKeys.v38553,
       maskMove1126)]⟩,
     ⟨(blockIndex 115), (blockIndex 166), mark115, mark166, template367, [
       (EN.Certificate.SharedKeys.v34819, maskMove374), (EN.Certificate.SharedKeys.v38572,
       maskMove1126)]⟩,
     ⟨(blockIndex 115), (blockIndex 167), mark115, mark167, template367, [
       (EN.Certificate.SharedKeys.v34811, maskMove376), (EN.Certificate.SharedKeys.v38580,
       maskMove1126)]⟩,
     ⟨(blockIndex 115), (blockIndex 168), mark115, mark168, template367, [
       (EN.Certificate.SharedKeys.v34811, maskMove377), (EN.Certificate.SharedKeys.v38542,
       maskMove1126)]⟩,
     ⟨(blockIndex 115), (blockIndex 169), mark115, mark169, template367, [
       (EN.Certificate.SharedKeys.v34828, maskMove374), (EN.Certificate.SharedKeys.v38605,
       maskMove1126)]⟩,
     ⟨(blockIndex 115), (blockIndex 170), mark115, mark170, template367, [
       (EN.Certificate.SharedKeys.v34823, maskMove376), (EN.Certificate.SharedKeys.v38598,
       maskMove1126)]⟩,
     ⟨(blockIndex 115), (blockIndex 171), mark115, mark171, template367, [
       (EN.Certificate.SharedKeys.v34831, maskMove374), (EN.Certificate.SharedKeys.v38608,
       maskMove1126)]⟩,
     ⟨(blockIndex 115), (blockIndex 172), mark115, mark172, template367, [
       (EN.Certificate.SharedKeys.v34832, maskMove376), (EN.Certificate.SharedKeys.v38593,
       maskMove1126)]⟩,
     ⟨(blockIndex 115), (blockIndex 173), mark115, mark173, template368, [
       (EN.Certificate.SharedKeys.v34967, maskMove384), (EN.Certificate.SharedKeys.v39277,
       maskMove1134)]⟩,
     ⟨(blockIndex 115), (blockIndex 174), mark115, mark174, template368, [
       (EN.Certificate.SharedKeys.v34997, maskMove383), (EN.Certificate.SharedKeys.v39298,
       maskMove1134)]⟩,
     ⟨(blockIndex 115), (blockIndex 175), mark115, mark175, template368, [
       (EN.Certificate.SharedKeys.v34992, maskMove384), (EN.Certificate.SharedKeys.v39307,
       maskMove1134)]⟩,
     ⟨(blockIndex 115), (blockIndex 176), mark115, mark176, template368, [
       (EN.Certificate.SharedKeys.v34988, maskMove383), (EN.Certificate.SharedKeys.v39340,
       maskMove1134)]⟩,
     ⟨(blockIndex 115), (blockIndex 177), mark115, mark177, template368, [
       (EN.Certificate.SharedKeys.v34974, maskMove384), (EN.Certificate.SharedKeys.v39333,
       maskMove1134)]⟩,
     ⟨(blockIndex 115), (blockIndex 178), mark115, mark178, template368, [
       (EN.Certificate.SharedKeys.v34980, maskMove384), (EN.Certificate.SharedKeys.v39315,
       maskMove1134)]⟩,
     ⟨(blockIndex 115), (blockIndex 179), mark115, mark179, template368, [
       (EN.Certificate.SharedKeys.v35000, maskMove383), (EN.Certificate.SharedKeys.v39343,
       maskMove1134)]⟩,
     ⟨(blockIndex 115), (blockIndex 180), mark115, mark180, template368, [
       (EN.Certificate.SharedKeys.v35001, maskMove384), (EN.Certificate.SharedKeys.v39328,
       maskMove1134)]⟩,
     ⟨(blockIndex 115), (blockIndex 181), mark115, mark181, template369, [
       (EN.Certificate.SharedKeys.v35299, maskMove387), (EN.Certificate.SharedKeys.v39368,
       maskMove1137)]⟩,
     ⟨(blockIndex 115), (blockIndex 182), mark115, mark182, template369, [
       (EN.Certificate.SharedKeys.v35323, maskMove386), (EN.Certificate.SharedKeys.v39389,
       maskMove1137)]⟩,
     ⟨(blockIndex 115), (blockIndex 183), mark115, mark183, template369, [
       (EN.Certificate.SharedKeys.v35314, maskMove387), (EN.Certificate.SharedKeys.v39398,
       maskMove1137)]⟩,
     ⟨(blockIndex 115), (blockIndex 184), mark115, mark184, template369, [
       (EN.Certificate.SharedKeys.v35307, maskMove387), (EN.Certificate.SharedKeys.v39356,
       maskMove1137)]⟩,
     ⟨(blockIndex 115), (blockIndex 185), mark115, mark185, template369, [
       (EN.Certificate.SharedKeys.v35337, maskMove386), (EN.Certificate.SharedKeys.v39431,
       maskMove1137)]⟩,
     ⟨(blockIndex 115), (blockIndex 186), mark115, mark186, template369, [
       (EN.Certificate.SharedKeys.v35328, maskMove387), (EN.Certificate.SharedKeys.v39424,
       maskMove1137)]⟩,
     ⟨(blockIndex 115), (blockIndex 187), mark115, mark187, template369, [
       (EN.Certificate.SharedKeys.v35332, maskMove387), (EN.Certificate.SharedKeys.v39406,
       maskMove1137)]⟩,
     ⟨(blockIndex 115), (blockIndex 188), mark115, mark188, template369, [
       (EN.Certificate.SharedKeys.v35340, maskMove386), (EN.Certificate.SharedKeys.v39434,
       maskMove1137)]⟩,
     ⟨(blockIndex 115), (blockIndex 189), mark115, mark189, template369, [
       (EN.Certificate.SharedKeys.v35341, maskMove387), (EN.Certificate.SharedKeys.v39419,
       maskMove1137)]⟩,
     ⟨(blockIndex 115), (blockIndex 190), mark115, mark190, template370, [
       (EN.Certificate.SharedKeys.v38504, maskMove421), (EN.Certificate.SharedKeys.v40372,
       maskMove1161)]⟩,
     ⟨(blockIndex 115), (blockIndex 191), mark115, mark191, template370, [
       (EN.Certificate.SharedKeys.v38510, maskMove422), (EN.Certificate.SharedKeys.v40383,
       maskMove1160)]⟩,
     ⟨(blockIndex 115), (blockIndex 192), mark115, mark192, template370, [
       (EN.Certificate.SharedKeys.v38524, maskMove421), (EN.Certificate.SharedKeys.v40389,
       maskMove1161)]⟩,
     ⟨(blockIndex 115), (blockIndex 193), mark115, mark193, template370, [
       (EN.Certificate.SharedKeys.v38504, maskMove422), (EN.Certificate.SharedKeys.v40408,
       maskMove1160)]⟩] (by checked_rfl)

end Representatives16128

namespace Representatives16160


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
    [⟨(blockIndex 115), (blockIndex 194), mark115, mark194, template370, [
      (EN.Certificate.SharedKeys.v38530, maskMove421), (EN.Certificate.SharedKeys.v40404,
      maskMove1161)]⟩,
     ⟨(blockIndex 115), (blockIndex 195), mark115, mark195, template370, [
       (EN.Certificate.SharedKeys.v38518, maskMove422), (EN.Certificate.SharedKeys.v40410,
       maskMove1160)]⟩,
     ⟨(blockIndex 115), (blockIndex 196), mark115, mark196, template370, [
       (EN.Certificate.SharedKeys.v38524, maskMove422), (EN.Certificate.SharedKeys.v40397,
       maskMove1160)]⟩,
     ⟨(blockIndex 115), (blockIndex 197), mark115, mark197, template370, [
       (EN.Certificate.SharedKeys.v38527, maskMove422), (EN.Certificate.SharedKeys.v40401,
       maskMove1161)]⟩,
     ⟨(blockIndex 115), (blockIndex 198), mark115, mark198, template371, [
       (EN.Certificate.SharedKeys.v38554, maskMove425), (EN.Certificate.SharedKeys.v40427,
       maskMove1164)]⟩,
     ⟨(blockIndex 115), (blockIndex 199), mark115, mark199, template371, [
       (EN.Certificate.SharedKeys.v38564, maskMove425), (EN.Certificate.SharedKeys.v40438,
       maskMove1163)]⟩,
     ⟨(blockIndex 115), (blockIndex 200), mark115, mark200, template371, [
       (EN.Certificate.SharedKeys.v38581, maskMove425), (EN.Certificate.SharedKeys.v40444,
       maskMove1164)]⟩,
     ⟨(blockIndex 115), (blockIndex 201), mark115, mark201, template371, [
       (EN.Certificate.SharedKeys.v38543, maskMove425), (EN.Certificate.SharedKeys.v40419,
       maskMove1164)]⟩,
     ⟨(blockIndex 115), (blockIndex 202), mark115, mark202, template371, [
       (EN.Certificate.SharedKeys.v38603, maskMove425), (EN.Certificate.SharedKeys.v40463,
       maskMove1163)]⟩,
     ⟨(blockIndex 115), (blockIndex 203), mark115, mark203, template371, [
       (EN.Certificate.SharedKeys.v38599, maskMove425), (EN.Certificate.SharedKeys.v40459,
       maskMove1164)]⟩,
     ⟨(blockIndex 115), (blockIndex 204), mark115, mark204, template371, [
       (EN.Certificate.SharedKeys.v38608, maskMove425), (EN.Certificate.SharedKeys.v40465,
       maskMove1163)]⟩,
     ⟨(blockIndex 115), (blockIndex 205), mark115, mark205, template371, [
       (EN.Certificate.SharedKeys.v38588, maskMove425), (EN.Certificate.SharedKeys.v40452,
       maskMove1163)]⟩,
     ⟨(blockIndex 115), (blockIndex 206), mark115, mark206, template371, [
       (EN.Certificate.SharedKeys.v38594, maskMove425), (EN.Certificate.SharedKeys.v40456,
       maskMove1164)]⟩,
     ⟨(blockIndex 115), (blockIndex 207), mark115, mark207, template372, [
       (EN.Certificate.SharedKeys.v39278, maskMove439), (EN.Certificate.SharedKeys.v40558,
       maskMove1181)]⟩,
     ⟨(blockIndex 115), (blockIndex 208), mark115, mark208, template372, [
       (EN.Certificate.SharedKeys.v39289, maskMove439), (EN.Certificate.SharedKeys.v40569,
       maskMove1180)]⟩,
     ⟨(blockIndex 115), (blockIndex 209), mark115, mark209, template372, [
       (EN.Certificate.SharedKeys.v39308, maskMove439), (EN.Certificate.SharedKeys.v40574,
       maskMove1181)]⟩,
     ⟨(blockIndex 115), (blockIndex 210), mark115, mark210, template372, [
       (EN.Certificate.SharedKeys.v39338, maskMove439), (EN.Certificate.SharedKeys.v40581,
       maskMove1180)]⟩,
     ⟨(blockIndex 115), (blockIndex 211), mark115, mark211, template372, [
       (EN.Certificate.SharedKeys.v39334, maskMove439), (EN.Certificate.SharedKeys.v40577,
       maskMove1181)]⟩,
     ⟨(blockIndex 115), (blockIndex 212), mark115, mark212, template372, [
       (EN.Certificate.SharedKeys.v39316, maskMove439), (EN.Certificate.SharedKeys.v40558,
       maskMove1183)]⟩,
     ⟨(blockIndex 115), (blockIndex 213), mark115, mark213, template372, [
       (EN.Certificate.SharedKeys.v39343, maskMove439), (EN.Certificate.SharedKeys.v40583,
       maskMove1180)]⟩,
     ⟨(blockIndex 115), (blockIndex 214), mark115, mark214, template372, [
       (EN.Certificate.SharedKeys.v39323, maskMove439), (EN.Certificate.SharedKeys.v40569,
       maskMove1182)]⟩,
     ⟨(blockIndex 115), (blockIndex 215), mark115, mark215, template372, [
       (EN.Certificate.SharedKeys.v39329, maskMove439), (EN.Certificate.SharedKeys.v40574,
       maskMove1183)]⟩,
     ⟨(blockIndex 115), (blockIndex 216), mark115, mark216, template373, [
       (EN.Certificate.SharedKeys.v39369, maskMove442), (EN.Certificate.SharedKeys.v40599,
       maskMove1186)]⟩,
     ⟨(blockIndex 115), (blockIndex 217), mark115, mark217, template373, [
       (EN.Certificate.SharedKeys.v39380, maskMove442), (EN.Certificate.SharedKeys.v40610,
       maskMove1185)]⟩,
     ⟨(blockIndex 115), (blockIndex 218), mark115, mark218, template373, [
       (EN.Certificate.SharedKeys.v39399, maskMove442), (EN.Certificate.SharedKeys.v40615,
       maskMove1186)]⟩,
     ⟨(blockIndex 115), (blockIndex 219), mark115, mark219, template373, [
       (EN.Certificate.SharedKeys.v39357, maskMove442), (EN.Certificate.SharedKeys.v40590,
       maskMove1186)]⟩,
     ⟨(blockIndex 115), (blockIndex 220), mark115, mark220, template373, [
       (EN.Certificate.SharedKeys.v39429, maskMove442), (EN.Certificate.SharedKeys.v40622,
       maskMove1185)]⟩,
     ⟨(blockIndex 115), (blockIndex 221), mark115, mark221, template373, [
       (EN.Certificate.SharedKeys.v39425, maskMove442), (EN.Certificate.SharedKeys.v40618,
       maskMove1186)]⟩,
     ⟨(blockIndex 115), (blockIndex 222), mark115, mark222, template373, [
       (EN.Certificate.SharedKeys.v39407, maskMove442), (EN.Certificate.SharedKeys.v40599,
       maskMove1188)]⟩,
     ⟨(blockIndex 115), (blockIndex 223), mark115, mark223, template373, [
       (EN.Certificate.SharedKeys.v39434, maskMove442), (EN.Certificate.SharedKeys.v40624,
       maskMove1185)]⟩,
     ⟨(blockIndex 115), (blockIndex 224), mark115, mark224, template373, [
       (EN.Certificate.SharedKeys.v39414, maskMove442), (EN.Certificate.SharedKeys.v40610,
       maskMove1187)]⟩,
     ⟨(blockIndex 115), (blockIndex 225), mark115, mark225, template373, [
       (EN.Certificate.SharedKeys.v39420, maskMove442), (EN.Certificate.SharedKeys.v40615,
       maskMove1188)]⟩] (by checked_rfl)

end Representatives16160

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives16192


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
    [⟨(blockIndex 115), (blockIndex 226), mark115, mark226, template374, [
      (EN.Certificate.SharedKeys.v35199, maskMove540), (EN.Certificate.SharedKeys.v39444,
      maskMove1306)]⟩,
     ⟨(blockIndex 115), (blockIndex 227), mark115, mark227, template374, [
       (EN.Certificate.SharedKeys.v35211, maskMove539), (EN.Certificate.SharedKeys.v39465,
       maskMove1306)]⟩,
     ⟨(blockIndex 115), (blockIndex 228), mark115, mark228, template374, [
       (EN.Certificate.SharedKeys.v35205, maskMove540), (EN.Certificate.SharedKeys.v39474,
       maskMove1306)]⟩,
     ⟨(blockIndex 115), (blockIndex 229), mark115, mark229, template374, [
       (EN.Certificate.SharedKeys.v35213, maskMove542), (EN.Certificate.SharedKeys.v39507,
       maskMove1306)]⟩,
     ⟨(blockIndex 115), (blockIndex 230), mark115, mark230, template374, [
       (EN.Certificate.SharedKeys.v35196, maskMove542), (EN.Certificate.SharedKeys.v39500,
       maskMove1306)]⟩,
     ⟨(blockIndex 115), (blockIndex 231), mark115, mark231, template374, [
       (EN.Certificate.SharedKeys.v35209, maskMove541), (EN.Certificate.SharedKeys.v39505,
       maskMove1306)]⟩,
     ⟨(blockIndex 115), (blockIndex 232), mark115, mark232, template374, [
       (EN.Certificate.SharedKeys.v35203, maskMove542), (EN.Certificate.SharedKeys.v39482,
       maskMove1306)]⟩,
     ⟨(blockIndex 115), (blockIndex 233), mark115, mark233, template374, [
       (EN.Certificate.SharedKeys.v35214, maskMove542), (EN.Certificate.SharedKeys.v39495,
       maskMove1306)]⟩,
     ⟨(blockIndex 115), (blockIndex 234), mark115, mark234, template375, [
       (EN.Certificate.SharedKeys.v35349, maskMove545), (EN.Certificate.SharedKeys.v39535,
       maskMove1309)]⟩,
     ⟨(blockIndex 115), (blockIndex 235), mark115, mark235, template375, [
       (EN.Certificate.SharedKeys.v35372, maskMove544), (EN.Certificate.SharedKeys.v39556,
       maskMove1309)]⟩,
     ⟨(blockIndex 115), (blockIndex 236), mark115, mark236, template375, [
       (EN.Certificate.SharedKeys.v35364, maskMove545), (EN.Certificate.SharedKeys.v39565,
       maskMove1309)]⟩,
     ⟨(blockIndex 115), (blockIndex 237), mark115, mark237, template375, [
       (EN.Certificate.SharedKeys.v35357, maskMove545), (EN.Certificate.SharedKeys.v39523,
       maskMove1309)]⟩,
     ⟨(blockIndex 115), (blockIndex 238), mark115, mark238, template375, [
       (EN.Certificate.SharedKeys.v35388, maskMove545), (EN.Certificate.SharedKeys.v39598,
       maskMove1309)]⟩,
     ⟨(blockIndex 115), (blockIndex 239), mark115, mark239, template375, [
       (EN.Certificate.SharedKeys.v35378, maskMove545), (EN.Certificate.SharedKeys.v39591,
       maskMove1309)]⟩,
     ⟨(blockIndex 115), (blockIndex 240), mark115, mark240, template375, [
       (EN.Certificate.SharedKeys.v35386, maskMove544), (EN.Certificate.SharedKeys.v39596,
       maskMove1309)]⟩,
     ⟨(blockIndex 115), (blockIndex 241), mark115, mark241, template375, [
       (EN.Certificate.SharedKeys.v35382, maskMove545), (EN.Certificate.SharedKeys.v39573,
       maskMove1309)]⟩,
     ⟨(blockIndex 115), (blockIndex 242), mark115, mark242, template375, [
       (EN.Certificate.SharedKeys.v35389, maskMove545), (EN.Certificate.SharedKeys.v39586,
       maskMove1309)]⟩,
     ⟨(blockIndex 115), (blockIndex 243), mark115, mark243, template376, [
       (EN.Certificate.SharedKeys.v35916, maskMove552), (EN.Certificate.SharedKeys.v40015,
       maskMove1316)]⟩,
     ⟨(blockIndex 115), (blockIndex 244), mark115, mark244, template376, [
       (EN.Certificate.SharedKeys.v35934, maskMove551), (EN.Certificate.SharedKeys.v40038,
       maskMove1316)]⟩,
     ⟨(blockIndex 115), (blockIndex 245), mark115, mark245, template376, [
       (EN.Certificate.SharedKeys.v35924, maskMove552), (EN.Certificate.SharedKeys.v40048,
       maskMove1316)]⟩,
     ⟨(blockIndex 115), (blockIndex 246), mark115, mark246, template376, [
       (EN.Certificate.SharedKeys.v35951, maskMove551), (EN.Certificate.SharedKeys.v40090,
       maskMove1316)]⟩,
     ⟨(blockIndex 115), (blockIndex 247), mark115, mark247, template376, [
       (EN.Certificate.SharedKeys.v35940, maskMove552), (EN.Certificate.SharedKeys.v40083,
       maskMove1316)]⟩,
     ⟨(blockIndex 115), (blockIndex 248), mark115, mark248, template376, [
       (EN.Certificate.SharedKeys.v35945, maskMove552), (EN.Certificate.SharedKeys.v40057,
       maskMove1316)]⟩,
     ⟨(blockIndex 115), (blockIndex 249), mark115, mark249, template376, [
       (EN.Certificate.SharedKeys.v35957, maskMove551), (EN.Certificate.SharedKeys.v40093,
       maskMove1316)]⟩,
     ⟨(blockIndex 115), (blockIndex 250), mark115, mark250, template376, [
       (EN.Certificate.SharedKeys.v35954, maskMove552), (EN.Certificate.SharedKeys.v40065,
       maskMove1316)]⟩,
     ⟨(blockIndex 115), (blockIndex 251), mark115, mark251, template376, [
       (EN.Certificate.SharedKeys.v35958, maskMove552), (EN.Certificate.SharedKeys.v40078,
       maskMove1316)]⟩,
     ⟨(blockIndex 115), (blockIndex 252), mark115, mark252, template377, [
       (EN.Certificate.SharedKeys.v36041, maskMove555), (EN.Certificate.SharedKeys.v40120,
       maskMove1318)]⟩,
     ⟨(blockIndex 115), (blockIndex 253), mark115, mark253, template377, [
       (EN.Certificate.SharedKeys.v36068, maskMove554), (EN.Certificate.SharedKeys.v40143,
       maskMove1318)]⟩,
     ⟨(blockIndex 115), (blockIndex 254), mark115, mark254, template377, [
       (EN.Certificate.SharedKeys.v36058, maskMove555), (EN.Certificate.SharedKeys.v40153,
       maskMove1318)]⟩,
     ⟨(blockIndex 115), (blockIndex 255), mark115, mark255, template377, [
       (EN.Certificate.SharedKeys.v36050, maskMove555), (EN.Certificate.SharedKeys.v40107,
       maskMove1318)]⟩,
     ⟨(blockIndex 115), (blockIndex 256), mark115, mark256, template377, [
       (EN.Certificate.SharedKeys.v36085, maskMove554), (EN.Certificate.SharedKeys.v40195,
       maskMove1318)]⟩,
     ⟨(blockIndex 115), (blockIndex 257), mark115, mark257, template377, [
       (EN.Certificate.SharedKeys.v36074, maskMove555), (EN.Certificate.SharedKeys.v40188,
       maskMove1318)]⟩] (by checked_rfl)

end Representatives16192

namespace Representatives16224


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
    [⟨(blockIndex 115), (blockIndex 258), mark115, mark258, template377, [
      (EN.Certificate.SharedKeys.v36079, maskMove555), (EN.Certificate.SharedKeys.v40162,
      maskMove1318)]⟩,
     ⟨(blockIndex 115), (blockIndex 259), mark115, mark259, template377, [
       (EN.Certificate.SharedKeys.v36091, maskMove554), (EN.Certificate.SharedKeys.v40198,
       maskMove1318)]⟩,
     ⟨(blockIndex 115), (blockIndex 260), mark115, mark260, template377, [
       (EN.Certificate.SharedKeys.v36088, maskMove555), (EN.Certificate.SharedKeys.v40170,
       maskMove1318)]⟩,
     ⟨(blockIndex 115), (blockIndex 261), mark115, mark261, template377, [
       (EN.Certificate.SharedKeys.v36092, maskMove555), (EN.Certificate.SharedKeys.v40183,
       maskMove1318)]⟩,
     ⟨(blockIndex 115), (blockIndex 262), mark115, mark262, template378, [
       (EN.Certificate.SharedKeys.v39445, maskMove586), (EN.Certificate.SharedKeys.v40632,
       maskMove1354)]⟩,
     ⟨(blockIndex 115), (blockIndex 263), mark115, mark263, template378, [
       (EN.Certificate.SharedKeys.v39456, maskMove586), (EN.Certificate.SharedKeys.v40642,
       maskMove1353)]⟩,
     ⟨(blockIndex 115), (blockIndex 264), mark115, mark264, template378, [
       (EN.Certificate.SharedKeys.v39475, maskMove586), (EN.Certificate.SharedKeys.v40648,
       maskMove1354)]⟩,
     ⟨(blockIndex 115), (blockIndex 265), mark115, mark265, template378, [
       (EN.Certificate.SharedKeys.v39509, maskMove586), (EN.Certificate.SharedKeys.v40655,
       maskMove1354)]⟩,
     ⟨(blockIndex 115), (blockIndex 266), mark115, mark266, template378, [
       (EN.Certificate.SharedKeys.v39501, maskMove586), (EN.Certificate.SharedKeys.v40651,
       maskMove1354)]⟩,
     ⟨(blockIndex 115), (blockIndex 267), mark115, mark267, template378, [
       (EN.Certificate.SharedKeys.v39505, maskMove586), (EN.Certificate.SharedKeys.v40653,
       maskMove1353)]⟩,
     ⟨(blockIndex 115), (blockIndex 268), mark115, mark268, template378, [
       (EN.Certificate.SharedKeys.v39490, maskMove586), (EN.Certificate.SharedKeys.v40644,
       maskMove1355)]⟩,
     ⟨(blockIndex 115), (blockIndex 269), mark115, mark269, template378, [
       (EN.Certificate.SharedKeys.v39483, maskMove586), (EN.Certificate.SharedKeys.v40633,
       maskMove1356)]⟩,
     ⟨(blockIndex 115), (blockIndex 270), mark115, mark270, template378, [
       (EN.Certificate.SharedKeys.v39496, maskMove586), (EN.Certificate.SharedKeys.v40649,
       maskMove1356)]⟩,
     ⟨(blockIndex 115), (blockIndex 271), mark115, mark271, template379, [
       (EN.Certificate.SharedKeys.v39536, maskMove591), (EN.Certificate.SharedKeys.v40669,
       maskMove1359)]⟩,
     ⟨(blockIndex 115), (blockIndex 272), mark115, mark272, template379, [
       (EN.Certificate.SharedKeys.v39547, maskMove591), (EN.Certificate.SharedKeys.v40679,
       maskMove1358)]⟩,
     ⟨(blockIndex 115), (blockIndex 273), mark115, mark273, template379, [
       (EN.Certificate.SharedKeys.v39566, maskMove591), (EN.Certificate.SharedKeys.v40685,
       maskMove1359)]⟩,
     ⟨(blockIndex 115), (blockIndex 274), mark115, mark274, template379, [
       (EN.Certificate.SharedKeys.v39524, maskMove591), (EN.Certificate.SharedKeys.v40661,
       maskMove1359)]⟩,
     ⟨(blockIndex 115), (blockIndex 275), mark115, mark275, template379, [
       (EN.Certificate.SharedKeys.v39600, maskMove591), (EN.Certificate.SharedKeys.v40692,
       maskMove1359)]⟩,
     ⟨(blockIndex 115), (blockIndex 276), mark115, mark276, template379, [
       (EN.Certificate.SharedKeys.v39592, maskMove591), (EN.Certificate.SharedKeys.v40688,
       maskMove1359)]⟩,
     ⟨(blockIndex 115), (blockIndex 277), mark115, mark277, template379, [
       (EN.Certificate.SharedKeys.v39596, maskMove591), (EN.Certificate.SharedKeys.v40690,
       maskMove1358)]⟩,
     ⟨(blockIndex 115), (blockIndex 278), mark115, mark278, template379, [
       (EN.Certificate.SharedKeys.v39581, maskMove591), (EN.Certificate.SharedKeys.v40681,
       maskMove1360)]⟩,
     ⟨(blockIndex 115), (blockIndex 279), mark115, mark279, template379, [
       (EN.Certificate.SharedKeys.v39574, maskMove591), (EN.Certificate.SharedKeys.v40670,
       maskMove1361)]⟩,
     ⟨(blockIndex 115), (blockIndex 280), mark115, mark280, template379, [
       (EN.Certificate.SharedKeys.v39587, maskMove591), (EN.Certificate.SharedKeys.v40686,
       maskMove1361)]⟩,
     ⟨(blockIndex 115), (blockIndex 281), mark115, mark281, template380, [
       (EN.Certificate.SharedKeys.v40016, maskMove602), (EN.Certificate.SharedKeys.v40736,
       maskMove1374)]⟩,
     ⟨(blockIndex 115), (blockIndex 282), mark115, mark282, template380, [
       (EN.Certificate.SharedKeys.v40028, maskMove602), (EN.Certificate.SharedKeys.v40744,
       maskMove1373)]⟩,
     ⟨(blockIndex 115), (blockIndex 283), mark115, mark283, template380, [
       (EN.Certificate.SharedKeys.v40049, maskMove602), (EN.Certificate.SharedKeys.v40748,
       maskMove1374)]⟩,
     ⟨(blockIndex 115), (blockIndex 284), mark115, mark284, template380, [
       (EN.Certificate.SharedKeys.v40088, maskMove602), (EN.Certificate.SharedKeys.v40755,
       maskMove1373)]⟩,
     ⟨(blockIndex 115), (blockIndex 285), mark115, mark285, template380, [
       (EN.Certificate.SharedKeys.v40084, maskMove602), (EN.Certificate.SharedKeys.v40751,
       maskMove1374)]⟩,
     ⟨(blockIndex 115), (blockIndex 286), mark115, mark286, template380, [
       (EN.Certificate.SharedKeys.v40058, maskMove602), (EN.Certificate.SharedKeys.v40702,
       maskMove1374)]⟩,
     ⟨(blockIndex 115), (blockIndex 287), mark115, mark287, template380, [
       (EN.Certificate.SharedKeys.v40093, maskMove602), (EN.Certificate.SharedKeys.v40757,
       maskMove1373)]⟩,
     ⟨(blockIndex 115), (blockIndex 288), mark115, mark288, template380, [
       (EN.Certificate.SharedKeys.v40073, maskMove602), (EN.Certificate.SharedKeys.v40723,
       maskMove1373)]⟩,
     ⟨(blockIndex 115), (blockIndex 289), mark115, mark289, template380, [
       (EN.Certificate.SharedKeys.v40066, maskMove602), (EN.Certificate.SharedKeys.v40711,
       maskMove1374)]⟩] (by checked_rfl)

end Representatives16224

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives16256


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0011

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0012

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 115), (blockIndex 290), mark115, mark290, template380, [
      (EN.Certificate.SharedKeys.v40079, maskMove602), (EN.Certificate.SharedKeys.v40730,
      maskMove1374)]⟩,
     ⟨(blockIndex 115), (blockIndex 291), mark115, mark291, template381, [
       (EN.Certificate.SharedKeys.v40121, maskMove605), (EN.Certificate.SharedKeys.v40812,
       maskMove1377)]⟩,
     ⟨(blockIndex 115), (blockIndex 292), mark115, mark292, template381, [
       (EN.Certificate.SharedKeys.v40133, maskMove605), (EN.Certificate.SharedKeys.v40820,
       maskMove1376)]⟩,
     ⟨(blockIndex 115), (blockIndex 293), mark115, mark293, template381, [
       (EN.Certificate.SharedKeys.v40154, maskMove605), (EN.Certificate.SharedKeys.v40824,
       maskMove1377)]⟩,
     ⟨(blockIndex 115), (blockIndex 294), mark115, mark294, template381, [
       (EN.Certificate.SharedKeys.v40108, maskMove605), (EN.Certificate.SharedKeys.v40768,
       maskMove1377)]⟩,
     ⟨(blockIndex 115), (blockIndex 295), mark115, mark295, template381, [
       (EN.Certificate.SharedKeys.v40193, maskMove605), (EN.Certificate.SharedKeys.v40831,
       maskMove1376)]⟩,
     ⟨(blockIndex 115), (blockIndex 296), mark115, mark296, template381, [
       (EN.Certificate.SharedKeys.v40189, maskMove605), (EN.Certificate.SharedKeys.v40827,
       maskMove1377)]⟩,
     ⟨(blockIndex 115), (blockIndex 297), mark115, mark297, template381, [
       (EN.Certificate.SharedKeys.v40163, maskMove605), (EN.Certificate.SharedKeys.v40778,
       maskMove1377)]⟩,
     ⟨(blockIndex 115), (blockIndex 298), mark115, mark298, template381, [
       (EN.Certificate.SharedKeys.v40198, maskMove605), (EN.Certificate.SharedKeys.v40833,
       maskMove1376)]⟩,
     ⟨(blockIndex 115), (blockIndex 299), mark115, mark299, template381, [
       (EN.Certificate.SharedKeys.v40178, maskMove605), (EN.Certificate.SharedKeys.v40799,
       maskMove1376)]⟩,
     ⟨(blockIndex 115), (blockIndex 300), mark115, mark300, template381, [
       (EN.Certificate.SharedKeys.v40171, maskMove605), (EN.Certificate.SharedKeys.v40787,
       maskMove1377)]⟩,
     ⟨(blockIndex 115), (blockIndex 301), mark115, mark301, template381, [
       (EN.Certificate.SharedKeys.v40184, maskMove605), (EN.Certificate.SharedKeys.v40806,
       maskMove1377)]⟩,
     ⟨(blockIndex 133), (blockIndex 133), mark133, mark133, template382, [
       (EN.Certificate.SharedKeys.v35177, maskMove269), (EN.Certificate.SharedKeys.v43658,
       maskMove1007)]⟩,
     ⟨(blockIndex 133), (blockIndex 134), mark133, mark134, template382, [
       (EN.Certificate.SharedKeys.v35179, maskMove269), (EN.Certificate.SharedKeys.v43659,
       maskMove1007)]⟩,
     ⟨(blockIndex 133), (blockIndex 135), mark133, mark135, template382, [
       (EN.Certificate.SharedKeys.v35182, maskMove269), (EN.Certificate.SharedKeys.v43660,
       maskMove1007)]⟩,
     ⟨(blockIndex 133), (blockIndex 136), mark133, mark136, template382, [
       (EN.Certificate.SharedKeys.v35165, maskMove269), (EN.Certificate.SharedKeys.v43661,
       maskMove1007)]⟩,
     ⟨(blockIndex 133), (blockIndex 137), mark133, mark137, template382, [
       (EN.Certificate.SharedKeys.v35170, maskMove269), (EN.Certificate.SharedKeys.v43662,
       maskMove1007)]⟩,
     ⟨(blockIndex 133), (blockIndex 138), mark133, mark138, template382, [
       (EN.Certificate.SharedKeys.v35178, maskMove270), (EN.Certificate.SharedKeys.v43662,
       maskMove1010)]⟩,
     ⟨(blockIndex 133), (blockIndex 139), mark133, mark139, template382, [
       (EN.Certificate.SharedKeys.v35173, maskMove271), (EN.Certificate.SharedKeys.v43663,
       maskMove1007)]⟩,
     ⟨(blockIndex 133), (blockIndex 140), mark133, mark140, template382, [
       (EN.Certificate.SharedKeys.v35180, maskMove270), (EN.Certificate.SharedKeys.v43663,
       maskMove1010)]⟩,
     ⟨(blockIndex 133), (blockIndex 141), mark133, mark141, template382, [
       (EN.Certificate.SharedKeys.v35181, maskMove270), (EN.Certificate.SharedKeys.v43664,
       maskMove1008)]⟩,
     ⟨(blockIndex 133), (blockIndex 142), mark133, mark142, template383, [
       (EN.Certificate.SharedKeys.v37924, maskMove272), (EN.Certificate.SharedKeys.v43680,
       maskMove1013)]⟩,
     ⟨(blockIndex 133), (blockIndex 143), mark133, mark143, template383, [
       (EN.Certificate.SharedKeys.v37925, maskMove272), (EN.Certificate.SharedKeys.v43681,
       maskMove1013)]⟩,
     ⟨(blockIndex 133), (blockIndex 144), mark133, mark144, template383, [
       (EN.Certificate.SharedKeys.v37927, maskMove272), (EN.Certificate.SharedKeys.v43682,
       maskMove1013)]⟩,
     ⟨(blockIndex 133), (blockIndex 145), mark133, mark145, template383, [
       (EN.Certificate.SharedKeys.v37926, maskMove272), (EN.Certificate.SharedKeys.v43681,
       maskMove1015)]⟩,
     ⟨(blockIndex 133), (blockIndex 146), mark133, mark146, template383, [
       (EN.Certificate.SharedKeys.v37928, maskMove272), (EN.Certificate.SharedKeys.v43683,
       maskMove1013)]⟩,
     ⟨(blockIndex 133), (blockIndex 147), mark133, mark147, template383, [
       (EN.Certificate.SharedKeys.v37929, maskMove272), (EN.Certificate.SharedKeys.v43684,
       maskMove1013)]⟩,
     ⟨(blockIndex 133), (blockIndex 148), mark133, mark148, template383, [
       (EN.Certificate.SharedKeys.v37930, maskMove272), (EN.Certificate.SharedKeys.v43683,
       maskMove1015)]⟩,
     ⟨(blockIndex 133), (blockIndex 149), mark133, mark149, template383, [
       (EN.Certificate.SharedKeys.v37932, maskMove272), (EN.Certificate.SharedKeys.v43686,
       maskMove1013)]⟩,
     ⟨(blockIndex 133), (blockIndex 150), mark133, mark150, template383, [
       (EN.Certificate.SharedKeys.v37933, maskMove272), (EN.Certificate.SharedKeys.v43685,
       maskMove1013)]⟩,
     ⟨(blockIndex 133), (blockIndex 151), mark133, mark151, template383, [
       (EN.Certificate.SharedKeys.v37935, maskMove272), (EN.Certificate.SharedKeys.v43686,
       maskMove1015)]⟩,
     ⟨(blockIndex 133), (blockIndex 152), mark133, mark152, template384, [
       (EN.Certificate.SharedKeys.v12020, maskMove28)]⟩] (by checked_rfl)

end Representatives16256

namespace Representatives16288


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0012

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 133), (blockIndex 153), mark133, mark153, template385, [
      (EN.Certificate.SharedKeys.v30887, maskMove388), (EN.Certificate.SharedKeys.v38389,
      maskMove1138)]⟩,
     ⟨(blockIndex 133), (blockIndex 154), mark133, mark154, template384, [
       (EN.Certificate.SharedKeys.v12026, maskMove28)]⟩,
     ⟨(blockIndex 133), (blockIndex 155), mark133, mark155, template385, [
       (EN.Certificate.SharedKeys.v30888, maskMove388), (EN.Certificate.SharedKeys.v38391,
       maskMove1138)]⟩,
     ⟨(blockIndex 133), (blockIndex 156), mark133, mark156, template384, [
       (EN.Certificate.SharedKeys.v12031, maskMove28)]⟩,
     ⟨(blockIndex 133), (blockIndex 157), mark133, mark157, template385, [
       (EN.Certificate.SharedKeys.v30869, maskMove388), (EN.Certificate.SharedKeys.v38380,
       maskMove1138)]⟩,
     ⟨(blockIndex 133), (blockIndex 158), mark133, mark158, template384, [
       (EN.Certificate.SharedKeys.v12037, maskMove28)]⟩,
     ⟨(blockIndex 133), (blockIndex 159), mark133, mark159, template385, [
       (EN.Certificate.SharedKeys.v30878, maskMove388), (EN.Certificate.SharedKeys.v38387,
       maskMove1138)]⟩,
     ⟨(blockIndex 133), (blockIndex 160), mark133, mark160, template384, [
       (EN.Certificate.SharedKeys.v12043, maskMove28)]⟩,
     ⟨(blockIndex 133), (blockIndex 161), mark133, mark161, template385, [
       (EN.Certificate.SharedKeys.v30882, maskMove388), (EN.Certificate.SharedKeys.v38390,
       maskMove1138)]⟩,
     ⟨(blockIndex 133), (blockIndex 162), mark133, mark162, template384, [
       (EN.Certificate.SharedKeys.v12050, maskMove28)]⟩,
     ⟨(blockIndex 133), (blockIndex 163), mark133, mark163, template385, [
       (EN.Certificate.SharedKeys.v30885, maskMove390), (EN.Certificate.SharedKeys.v38392,
       maskMove1138)]⟩,
     ⟨(blockIndex 133), (blockIndex 164), mark133, mark164, template385, [
       (EN.Certificate.SharedKeys.v30874, maskMove388), (EN.Certificate.SharedKeys.v38384,
       maskMove1138)]⟩,
     ⟨(blockIndex 133), (blockIndex 165), mark133, mark165, template386, [
       (EN.Certificate.SharedKeys.v43756, maskMove395), (EN.Certificate.SharedKeys.v43930,
       maskMove1142)]⟩,
     ⟨(blockIndex 133), (blockIndex 166), mark133, mark166, template386, [
       (EN.Certificate.SharedKeys.v43757, maskMove395), (EN.Certificate.SharedKeys.v43931,
       maskMove1142)]⟩,
     ⟨(blockIndex 133), (blockIndex 167), mark133, mark167, template386, [
       (EN.Certificate.SharedKeys.v43750, maskMove395), (EN.Certificate.SharedKeys.v43932,
       maskMove1142)]⟩,
     ⟨(blockIndex 133), (blockIndex 168), mark133, mark168, template386, [
       (EN.Certificate.SharedKeys.v43750, maskMove396), (EN.Certificate.SharedKeys.v43922,
       maskMove1142)]⟩,
     ⟨(blockIndex 133), (blockIndex 169), mark133, mark169, template386, [
       (EN.Certificate.SharedKeys.v43759, maskMove395), (EN.Certificate.SharedKeys.v43938,
       maskMove1142)]⟩,
     ⟨(blockIndex 133), (blockIndex 170), mark133, mark170, template386, [
       (EN.Certificate.SharedKeys.v43760, maskMove395), (EN.Certificate.SharedKeys.v43939,
       maskMove1142)]⟩,
     ⟨(blockIndex 133), (blockIndex 171), mark133, mark171, template386, [
       (EN.Certificate.SharedKeys.v43761, maskMove395), (EN.Certificate.SharedKeys.v43940,
       maskMove1142)]⟩,
     ⟨(blockIndex 133), (blockIndex 172), mark133, mark172, template386, [
       (EN.Certificate.SharedKeys.v43758, maskMove395), (EN.Certificate.SharedKeys.v43934,
       maskMove1142)]⟩,
     ⟨(blockIndex 133), (blockIndex 173), mark133, mark173, template387, [
       (EN.Certificate.SharedKeys.v32437, maskMove408), (EN.Certificate.SharedKeys.v40923,
       maskMove1146)]⟩,
     ⟨(blockIndex 133), (blockIndex 174), mark133, mark174, template387, [
       (EN.Certificate.SharedKeys.v32442, maskMove408), (EN.Certificate.SharedKeys.v40929,
       maskMove1146)]⟩,
     ⟨(blockIndex 133), (blockIndex 175), mark133, mark175, template387, [
       (EN.Certificate.SharedKeys.v32439, maskMove408), (EN.Certificate.SharedKeys.v40931,
       maskMove1146)]⟩,
     ⟨(blockIndex 133), (blockIndex 176), mark133, mark176, template387, [
       (EN.Certificate.SharedKeys.v32420, maskMove408), (EN.Certificate.SharedKeys.v40914,
       maskMove1147)]⟩,
     ⟨(blockIndex 133), (blockIndex 177), mark133, mark177, template387, [
       (EN.Certificate.SharedKeys.v32429, maskMove408), (EN.Certificate.SharedKeys.v40925,
       maskMove1146)]⟩,
     ⟨(blockIndex 133), (blockIndex 178), mark133, mark178, template387, [
       (EN.Certificate.SharedKeys.v32438, maskMove408), (EN.Certificate.SharedKeys.v40924,
       maskMove1147)]⟩,
     ⟨(blockIndex 133), (blockIndex 179), mark133, mark179, template387, [
       (EN.Certificate.SharedKeys.v32441, maskMove408), (EN.Certificate.SharedKeys.v40930,
       maskMove1146)]⟩,
     ⟨(blockIndex 133), (blockIndex 180), mark133, mark180, template387, [
       (EN.Certificate.SharedKeys.v32440, maskMove408), (EN.Certificate.SharedKeys.v40932,
       maskMove1146)]⟩,
     ⟨(blockIndex 133), (blockIndex 181), mark133, mark181, template388, [
       (EN.Certificate.SharedKeys.v43873, maskMove412), (EN.Certificate.SharedKeys.v44186,
       maskMove1150)]⟩,
     ⟨(blockIndex 133), (blockIndex 182), mark133, mark182, template388, [
       (EN.Certificate.SharedKeys.v43874, maskMove412), (EN.Certificate.SharedKeys.v44187,
       maskMove1150)]⟩,
     ⟨(blockIndex 133), (blockIndex 183), mark133, mark183, template388, [
       (EN.Certificate.SharedKeys.v43875, maskMove412), (EN.Certificate.SharedKeys.v44188,
       maskMove1150)]⟩,
     ⟨(blockIndex 133), (blockIndex 184), mark133, mark184, template388, [
       (EN.Certificate.SharedKeys.v43864, maskMove412), (EN.Certificate.SharedKeys.v44179,
       maskMove1150)]⟩] (by checked_rfl)

end Representatives16288

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives16320


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0012

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 133), (blockIndex 185), mark133, mark185, template388, [
      (EN.Certificate.SharedKeys.v43878, maskMove412), (EN.Certificate.SharedKeys.v44193,
      maskMove1150)]⟩,
     ⟨(blockIndex 133), (blockIndex 186), mark133, mark186, template388, [
       (EN.Certificate.SharedKeys.v43879, maskMove412), (EN.Certificate.SharedKeys.v44194,
       maskMove1150)]⟩,
     ⟨(blockIndex 133), (blockIndex 187), mark133, mark187, template388, [
       (EN.Certificate.SharedKeys.v43876, maskMove412), (EN.Certificate.SharedKeys.v44189,
       maskMove1150)]⟩,
     ⟨(blockIndex 133), (blockIndex 188), mark133, mark188, template388, [
       (EN.Certificate.SharedKeys.v43880, maskMove412), (EN.Certificate.SharedKeys.v44197,
       maskMove1150)]⟩,
     ⟨(blockIndex 133), (blockIndex 189), mark133, mark189, template388, [
       (EN.Certificate.SharedKeys.v43877, maskMove412), (EN.Certificate.SharedKeys.v44191,
       maskMove1150)]⟩,
     ⟨(blockIndex 133), (blockIndex 190), mark133, mark190, template389, [
       (EN.Certificate.SharedKeys.v32463, maskMove443), (EN.Certificate.SharedKeys.v40942,
       maskMove1190)]⟩,
     ⟨(blockIndex 133), (blockIndex 191), mark133, mark191, template389, [
       (EN.Certificate.SharedKeys.v32442, maskMove443), (EN.Certificate.SharedKeys.v40929,
       maskMove1189)]⟩,
     ⟨(blockIndex 133), (blockIndex 192), mark133, mark192, template389, [
       (EN.Certificate.SharedKeys.v32453, maskMove443), (EN.Certificate.SharedKeys.v40947,
       maskMove1190)]⟩,
     ⟨(blockIndex 133), (blockIndex 193), mark133, mark193, template389, [
       (EN.Certificate.SharedKeys.v32425, maskMove443), (EN.Certificate.SharedKeys.v40917,
       maskMove1190)]⟩,
     ⟨(blockIndex 133), (blockIndex 194), mark133, mark194, template389, [
       (EN.Certificate.SharedKeys.v32461, maskMove443), (EN.Certificate.SharedKeys.v40943,
       maskMove1190)]⟩,
     ⟨(blockIndex 133), (blockIndex 195), mark133, mark195, template389, [
       (EN.Certificate.SharedKeys.v32435, maskMove443), (EN.Certificate.SharedKeys.v40935,
       maskMove1190)]⟩,
     ⟨(blockIndex 133), (blockIndex 196), mark133, mark196, template389, [
       (EN.Certificate.SharedKeys.v32448, maskMove443), (EN.Certificate.SharedKeys.v40927,
       maskMove1190)]⟩,
     ⟨(blockIndex 133), (blockIndex 197), mark133, mark197, template389, [
       (EN.Certificate.SharedKeys.v32457, maskMove443), (EN.Certificate.SharedKeys.v40946,
       maskMove1190)]⟩,
     ⟨(blockIndex 133), (blockIndex 198), mark133, mark198, template390, [
       (EN.Certificate.SharedKeys.v43882, maskMove446), (EN.Certificate.SharedKeys.v44198,
       maskMove1193)]⟩,
     ⟨(blockIndex 133), (blockIndex 199), mark133, mark199, template390, [
       (EN.Certificate.SharedKeys.v43874, maskMove446), (EN.Certificate.SharedKeys.v44187,
       maskMove1193)]⟩,
     ⟨(blockIndex 133), (blockIndex 200), mark133, mark200, template390, [
       (EN.Certificate.SharedKeys.v43883, maskMove446), (EN.Certificate.SharedKeys.v44199,
       maskMove1193)]⟩,
     ⟨(blockIndex 133), (blockIndex 201), mark133, mark201, template390, [
       (EN.Certificate.SharedKeys.v43865, maskMove446), (EN.Certificate.SharedKeys.v44180,
       maskMove1193)]⟩,
     ⟨(blockIndex 133), (blockIndex 202), mark133, mark202, template390, [
       (EN.Certificate.SharedKeys.v43886, maskMove446), (EN.Certificate.SharedKeys.v44203,
       maskMove1193)]⟩,
     ⟨(blockIndex 133), (blockIndex 203), mark133, mark203, template390, [
       (EN.Certificate.SharedKeys.v43888, maskMove446), (EN.Certificate.SharedKeys.v44207,
       maskMove1193)]⟩,
     ⟨(blockIndex 133), (blockIndex 204), mark133, mark204, template390, [
       (EN.Certificate.SharedKeys.v43887, maskMove446), (EN.Certificate.SharedKeys.v44204,
       maskMove1193)]⟩,
     ⟨(blockIndex 133), (blockIndex 205), mark133, mark205, template390, [
       (EN.Certificate.SharedKeys.v43884, maskMove446), (EN.Certificate.SharedKeys.v44190,
       maskMove1194)]⟩,
     ⟨(blockIndex 133), (blockIndex 206), mark133, mark206, template390, [
       (EN.Certificate.SharedKeys.v43885, maskMove446), (EN.Certificate.SharedKeys.v44201,
       maskMove1193)]⟩,
     ⟨(blockIndex 133), (blockIndex 207), mark133, mark207, template391, [
       (EN.Certificate.SharedKeys.v35487, maskMove449), (EN.Certificate.SharedKeys.v41522,
       maskMove1197)]⟩,
     ⟨(blockIndex 133), (blockIndex 208), mark133, mark208, template391, [
       (EN.Certificate.SharedKeys.v35489, maskMove449), (EN.Certificate.SharedKeys.v41524,
       maskMove1197)]⟩,
     ⟨(blockIndex 133), (blockIndex 209), mark133, mark209, template391, [
       (EN.Certificate.SharedKeys.v35491, maskMove449), (EN.Certificate.SharedKeys.v41529,
       maskMove1197)]⟩,
     ⟨(blockIndex 133), (blockIndex 210), mark133, mark210, template391, [
       (EN.Certificate.SharedKeys.v35476, maskMove449), (EN.Certificate.SharedKeys.v41494,
       maskMove1197)]⟩,
     ⟨(blockIndex 133), (blockIndex 211), mark133, mark211, template391, [
       (EN.Certificate.SharedKeys.v35481, maskMove449), (EN.Certificate.SharedKeys.v41523,
       maskMove1197)]⟩,
     ⟨(blockIndex 133), (blockIndex 212), mark133, mark212, template391, [
       (EN.Certificate.SharedKeys.v35488, maskMove449), (EN.Certificate.SharedKeys.v41513,
       maskMove1197)]⟩,
     ⟨(blockIndex 133), (blockIndex 213), mark133, mark213, template391, [
       (EN.Certificate.SharedKeys.v35484, maskMove451), (EN.Certificate.SharedKeys.v41525,
       maskMove1197)]⟩,
     ⟨(blockIndex 133), (blockIndex 214), mark133, mark214, template391, [
       (EN.Certificate.SharedKeys.v35490, maskMove449), (EN.Certificate.SharedKeys.v41516,
       maskMove1198)]⟩,
     ⟨(blockIndex 133), (blockIndex 215), mark133, mark215, template391, [
       (EN.Certificate.SharedKeys.v35492, maskMove449), (EN.Certificate.SharedKeys.v41528,
       maskMove1197)]⟩,
     ⟨(blockIndex 133), (blockIndex 216), mark133, mark216, template392, [
       (EN.Certificate.SharedKeys.v44154, maskMove456), (EN.Certificate.SharedKeys.v44267,
       maskMove1207)]⟩] (by checked_rfl)

end Representatives16320

namespace Representatives16352


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0012

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 133), (blockIndex 217), mark133, mark217, template392, [
      (EN.Certificate.SharedKeys.v44155, maskMove456), (EN.Certificate.SharedKeys.v44268,
      maskMove1207)]⟩,
     ⟨(blockIndex 133), (blockIndex 218), mark133, mark218, template392, [
       (EN.Certificate.SharedKeys.v44156, maskMove456), (EN.Certificate.SharedKeys.v44269,
       maskMove1207)]⟩,
     ⟨(blockIndex 133), (blockIndex 219), mark133, mark219, template392, [
       (EN.Certificate.SharedKeys.v44149, maskMove456), (EN.Certificate.SharedKeys.v44233,
       maskMove1207)]⟩,
     ⟨(blockIndex 133), (blockIndex 220), mark133, mark220, template392, [
       (EN.Certificate.SharedKeys.v44160, maskMove456), (EN.Certificate.SharedKeys.v44270,
       maskMove1207)]⟩,
     ⟨(blockIndex 133), (blockIndex 221), mark133, mark221, template392, [
       (EN.Certificate.SharedKeys.v44161, maskMove456), (EN.Certificate.SharedKeys.v44272,
       maskMove1207)]⟩,
     ⟨(blockIndex 133), (blockIndex 222), mark133, mark222, template392, [
       (EN.Certificate.SharedKeys.v44157, maskMove456), (EN.Certificate.SharedKeys.v44243,
       maskMove1207)]⟩,
     ⟨(blockIndex 133), (blockIndex 223), mark133, mark223, template392, [
       (EN.Certificate.SharedKeys.v44162, maskMove456), (EN.Certificate.SharedKeys.v44274,
       maskMove1207)]⟩,
     ⟨(blockIndex 133), (blockIndex 224), mark133, mark224, template392, [
       (EN.Certificate.SharedKeys.v44158, maskMove456), (EN.Certificate.SharedKeys.v44244,
       maskMove1208)]⟩,
     ⟨(blockIndex 133), (blockIndex 225), mark133, mark225, template392, [
       (EN.Certificate.SharedKeys.v44159, maskMove456), (EN.Certificate.SharedKeys.v44261,
       maskMove1207)]⟩,
     ⟨(blockIndex 133), (blockIndex 226), mark133, mark226, template393, [
       (EN.Certificate.SharedKeys.v38389, maskMove556), (EN.Certificate.SharedKeys.v44294,
       maskMove1319)]⟩,
     ⟨(blockIndex 133), (blockIndex 227), mark133, mark227, template393, [
       (EN.Certificate.SharedKeys.v38391, maskMove556), (EN.Certificate.SharedKeys.v44295,
       maskMove1319)]⟩,
     ⟨(blockIndex 133), (blockIndex 228), mark133, mark228, template393, [
       (EN.Certificate.SharedKeys.v38380, maskMove556), (EN.Certificate.SharedKeys.v44296,
       maskMove1319)]⟩,
     ⟨(blockIndex 133), (blockIndex 229), mark133, mark229, template393, [
       (EN.Certificate.SharedKeys.v38387, maskMove556), (EN.Certificate.SharedKeys.v44302,
       maskMove1319)]⟩,
     ⟨(blockIndex 133), (blockIndex 230), mark133, mark230, template393, [
       (EN.Certificate.SharedKeys.v38360, maskMove556), (EN.Certificate.SharedKeys.v44300,
       maskMove1319)]⟩,
     ⟨(blockIndex 133), (blockIndex 231), mark133, mark231, template393, [
       (EN.Certificate.SharedKeys.v38362, maskMove557), (EN.Certificate.SharedKeys.v44301,
       maskMove1319)]⟩,
     ⟨(blockIndex 133), (blockIndex 232), mark133, mark232, template393, [
       (EN.Certificate.SharedKeys.v38375, maskMove556), (EN.Certificate.SharedKeys.v44297,
       maskMove1319)]⟩,
     ⟨(blockIndex 133), (blockIndex 233), mark133, mark233, template393, [
       (EN.Certificate.SharedKeys.v38384, maskMove556), (EN.Certificate.SharedKeys.v44298,
       maskMove1319)]⟩,
     ⟨(blockIndex 133), (blockIndex 234), mark133, mark234, template394, [
       (EN.Certificate.SharedKeys.v43930, maskMove566), (EN.Certificate.SharedKeys.v44319,
       maskMove1327)]⟩,
     ⟨(blockIndex 133), (blockIndex 235), mark133, mark235, template394, [
       (EN.Certificate.SharedKeys.v43931, maskMove566), (EN.Certificate.SharedKeys.v44320,
       maskMove1327)]⟩,
     ⟨(blockIndex 133), (blockIndex 236), mark133, mark236, template394, [
       (EN.Certificate.SharedKeys.v43932, maskMove566), (EN.Certificate.SharedKeys.v44321,
       maskMove1327)]⟩,
     ⟨(blockIndex 133), (blockIndex 237), mark133, mark237, template394, [
       (EN.Certificate.SharedKeys.v43922, maskMove566), (EN.Certificate.SharedKeys.v44315,
       maskMove1327)]⟩,
     ⟨(blockIndex 133), (blockIndex 238), mark133, mark238, template394, [
       (EN.Certificate.SharedKeys.v43938, maskMove566), (EN.Certificate.SharedKeys.v44327,
       maskMove1327)]⟩,
     ⟨(blockIndex 133), (blockIndex 239), mark133, mark239, template394, [
       (EN.Certificate.SharedKeys.v43935, maskMove566), (EN.Certificate.SharedKeys.v44325,
       maskMove1327)]⟩,
     ⟨(blockIndex 133), (blockIndex 240), mark133, mark240, template394, [
       (EN.Certificate.SharedKeys.v43936, maskMove566), (EN.Certificate.SharedKeys.v44326,
       maskMove1327)]⟩,
     ⟨(blockIndex 133), (blockIndex 241), mark133, mark241, template394, [
       (EN.Certificate.SharedKeys.v43933, maskMove566), (EN.Certificate.SharedKeys.v44322,
       maskMove1327)]⟩,
     ⟨(blockIndex 133), (blockIndex 242), mark133, mark242, template394, [
       (EN.Certificate.SharedKeys.v43934, maskMove566), (EN.Certificate.SharedKeys.v44323,
       maskMove1327)]⟩,
     ⟨(blockIndex 133), (blockIndex 243), mark133, mark243, template395, [
       (EN.Certificate.SharedKeys.v40923, maskMove572), (EN.Certificate.SharedKeys.v44369,
       maskMove1335)]⟩,
     ⟨(blockIndex 133), (blockIndex 244), mark133, mark244, template395, [
       (EN.Certificate.SharedKeys.v40929, maskMove572), (EN.Certificate.SharedKeys.v44370,
       maskMove1335)]⟩,
     ⟨(blockIndex 133), (blockIndex 245), mark133, mark245, template395, [
       (EN.Certificate.SharedKeys.v40931, maskMove572), (EN.Certificate.SharedKeys.v44371,
       maskMove1335)]⟩,
     ⟨(blockIndex 133), (blockIndex 246), mark133, mark246, template395, [
       (EN.Certificate.SharedKeys.v40914, maskMove573), (EN.Certificate.SharedKeys.v44372,
       maskMove1335)]⟩,
     ⟨(blockIndex 133), (blockIndex 247), mark133, mark247, template395, [
       (EN.Certificate.SharedKeys.v40913, maskMove572), (EN.Certificate.SharedKeys.v44373,
       maskMove1335)]⟩,
     ⟨(blockIndex 133), (blockIndex 248), mark133, mark248, template395, [
       (EN.Certificate.SharedKeys.v40924, maskMove573), (EN.Certificate.SharedKeys.v44342,
       maskMove1335)]⟩] (by checked_rfl)

end Representatives16352

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives16384


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0012

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 133), (blockIndex 249), mark133, mark249, template395, [
      (EN.Certificate.SharedKeys.v40926, maskMove572), (EN.Certificate.SharedKeys.v44374,
      maskMove1335)]⟩,
     ⟨(blockIndex 133), (blockIndex 250), mark133, mark250, template395, [
       (EN.Certificate.SharedKeys.v40927, maskMove572), (EN.Certificate.SharedKeys.v44352,
       maskMove1335)]⟩,
     ⟨(blockIndex 133), (blockIndex 251), mark133, mark251, template395, [
       (EN.Certificate.SharedKeys.v40932, maskMove572), (EN.Certificate.SharedKeys.v44362,
       maskMove1335)]⟩,
     ⟨(blockIndex 133), (blockIndex 252), mark133, mark252, template396, [
       (EN.Certificate.SharedKeys.v44186, maskMove576), (EN.Certificate.SharedKeys.v44441,
       maskMove1341)]⟩,
     ⟨(blockIndex 133), (blockIndex 253), mark133, mark253, template396, [
       (EN.Certificate.SharedKeys.v44187, maskMove576), (EN.Certificate.SharedKeys.v44442,
       maskMove1341)]⟩,
     ⟨(blockIndex 133), (blockIndex 254), mark133, mark254, template396, [
       (EN.Certificate.SharedKeys.v44188, maskMove576), (EN.Certificate.SharedKeys.v44443,
       maskMove1341)]⟩,
     ⟨(blockIndex 133), (blockIndex 255), mark133, mark255, template396, [
       (EN.Certificate.SharedKeys.v44179, maskMove576), (EN.Certificate.SharedKeys.v44404,
       maskMove1341)]⟩,
     ⟨(blockIndex 133), (blockIndex 256), mark133, mark256, template396, [
       (EN.Certificate.SharedKeys.v44193, maskMove576), (EN.Certificate.SharedKeys.v44444,
       maskMove1341)]⟩,
     ⟨(blockIndex 133), (blockIndex 257), mark133, mark257, template396, [
       (EN.Certificate.SharedKeys.v44192, maskMove576), (EN.Certificate.SharedKeys.v44445,
       maskMove1341)]⟩,
     ⟨(blockIndex 133), (blockIndex 258), mark133, mark258, template396, [
       (EN.Certificate.SharedKeys.v44189, maskMove576), (EN.Certificate.SharedKeys.v44414,
       maskMove1341)]⟩,
     ⟨(blockIndex 133), (blockIndex 259), mark133, mark259, template396, [
       (EN.Certificate.SharedKeys.v44195, maskMove576), (EN.Certificate.SharedKeys.v44446,
       maskMove1341)]⟩,
     ⟨(blockIndex 133), (blockIndex 260), mark133, mark260, template396, [
       (EN.Certificate.SharedKeys.v44190, maskMove576), (EN.Certificate.SharedKeys.v44424,
       maskMove1341)]⟩,
     ⟨(blockIndex 133), (blockIndex 261), mark133, mark261, template396, [
       (EN.Certificate.SharedKeys.v44191, maskMove576), (EN.Certificate.SharedKeys.v44434,
       maskMove1341)]⟩,
     ⟨(blockIndex 133), (blockIndex 262), mark133, mark262, template397, [
       (EN.Certificate.SharedKeys.v40942, maskMove607), (EN.Certificate.SharedKeys.v44376,
       maskMove1378)]⟩,
     ⟨(blockIndex 133), (blockIndex 263), mark133, mark263, template397, [
       (EN.Certificate.SharedKeys.v40929, maskMove606), (EN.Certificate.SharedKeys.v44370,
       maskMove1378)]⟩,
     ⟨(blockIndex 133), (blockIndex 264), mark133, mark264, template397, [
       (EN.Certificate.SharedKeys.v40947, maskMove607), (EN.Certificate.SharedKeys.v44377,
       maskMove1378)]⟩,
     ⟨(blockIndex 133), (blockIndex 265), mark133, mark265, template397, [
       (EN.Certificate.SharedKeys.v40917, maskMove607), (EN.Certificate.SharedKeys.v44378,
       maskMove1378)]⟩,
     ⟨(blockIndex 133), (blockIndex 266), mark133, mark266, template397, [
       (EN.Certificate.SharedKeys.v40939, maskMove607), (EN.Certificate.SharedKeys.v44380,
       maskMove1378)]⟩,
     ⟨(blockIndex 133), (blockIndex 267), mark133, mark267, template397, [
       (EN.Certificate.SharedKeys.v40919, maskMove606), (EN.Certificate.SharedKeys.v44379,
       maskMove1378)]⟩,
     ⟨(blockIndex 133), (blockIndex 268), mark133, mark268, template397, [
       (EN.Certificate.SharedKeys.v40927, maskMove607), (EN.Certificate.SharedKeys.v44343,
       maskMove1378)]⟩,
     ⟨(blockIndex 133), (blockIndex 269), mark133, mark269, template397, [
       (EN.Certificate.SharedKeys.v40944, maskMove607), (EN.Certificate.SharedKeys.v44353,
       maskMove1378)]⟩,
     ⟨(blockIndex 133), (blockIndex 270), mark133, mark270, template397, [
       (EN.Certificate.SharedKeys.v40946, maskMove607), (EN.Certificate.SharedKeys.v44363,
       maskMove1378)]⟩,
     ⟨(blockIndex 133), (blockIndex 271), mark133, mark271, template398, [
       (EN.Certificate.SharedKeys.v44198, maskMove609), (EN.Certificate.SharedKeys.v44448,
       maskMove1384)]⟩,
     ⟨(blockIndex 133), (blockIndex 272), mark133, mark272, template398, [
       (EN.Certificate.SharedKeys.v44187, maskMove609), (EN.Certificate.SharedKeys.v44442,
       maskMove1384)]⟩,
     ⟨(blockIndex 133), (blockIndex 273), mark133, mark273, template398, [
       (EN.Certificate.SharedKeys.v44199, maskMove609), (EN.Certificate.SharedKeys.v44449,
       maskMove1384)]⟩,
     ⟨(blockIndex 133), (blockIndex 274), mark133, mark274, template398, [
       (EN.Certificate.SharedKeys.v44180, maskMove609), (EN.Certificate.SharedKeys.v44405,
       maskMove1384)]⟩,
     ⟨(blockIndex 133), (blockIndex 275), mark133, mark275, template398, [
       (EN.Certificate.SharedKeys.v44203, maskMove609), (EN.Certificate.SharedKeys.v44450,
       maskMove1384)]⟩,
     ⟨(blockIndex 133), (blockIndex 276), mark133, mark276, template398, [
       (EN.Certificate.SharedKeys.v44205, maskMove609), (EN.Certificate.SharedKeys.v44452,
       maskMove1384)]⟩,
     ⟨(blockIndex 133), (blockIndex 277), mark133, mark277, template398, [
       (EN.Certificate.SharedKeys.v44202, maskMove609), (EN.Certificate.SharedKeys.v44451,
       maskMove1384)]⟩,
     ⟨(blockIndex 133), (blockIndex 278), mark133, mark278, template398, [
       (EN.Certificate.SharedKeys.v44190, maskMove610), (EN.Certificate.SharedKeys.v44415,
       maskMove1384)]⟩,
     ⟨(blockIndex 133), (blockIndex 279), mark133, mark279, template398, [
       (EN.Certificate.SharedKeys.v44200, maskMove609), (EN.Certificate.SharedKeys.v44425,
       maskMove1384)]⟩,
     ⟨(blockIndex 133), (blockIndex 280), mark133, mark280, template398, [
       (EN.Certificate.SharedKeys.v44201, maskMove609), (EN.Certificate.SharedKeys.v44435,
       maskMove1384)]⟩] (by checked_rfl)

end Representatives16384

namespace Representatives16416


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0011

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0012

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 133), (blockIndex 281), mark133, mark281, template399, [
      (EN.Certificate.SharedKeys.v41522, maskMove612), (EN.Certificate.SharedKeys.v44498,
      maskMove1390)]⟩,
     ⟨(blockIndex 133), (blockIndex 282), mark133, mark282, template399, [
       (EN.Certificate.SharedKeys.v41524, maskMove612), (EN.Certificate.SharedKeys.v44499,
       maskMove1390)]⟩,
     ⟨(blockIndex 133), (blockIndex 283), mark133, mark283, template399, [
       (EN.Certificate.SharedKeys.v41529, maskMove612), (EN.Certificate.SharedKeys.v44500,
       maskMove1390)]⟩,
     ⟨(blockIndex 133), (blockIndex 284), mark133, mark284, template399, [
       (EN.Certificate.SharedKeys.v41494, maskMove612), (EN.Certificate.SharedKeys.v44501,
       maskMove1390)]⟩,
     ⟨(blockIndex 133), (blockIndex 285), mark133, mark285, template399, [
       (EN.Certificate.SharedKeys.v41502, maskMove612), (EN.Certificate.SharedKeys.v44502,
       maskMove1390)]⟩,
     ⟨(blockIndex 133), (blockIndex 286), mark133, mark286, template399, [
       (EN.Certificate.SharedKeys.v41513, maskMove612), (EN.Certificate.SharedKeys.v44476,
       maskMove1390)]⟩,
     ⟨(blockIndex 133), (blockIndex 287), mark133, mark287, template399, [
       (EN.Certificate.SharedKeys.v41506, maskMove613), (EN.Certificate.SharedKeys.v44503,
       maskMove1390)]⟩,
     ⟨(blockIndex 133), (blockIndex 288), mark133, mark288, template399, [
       (EN.Certificate.SharedKeys.v41516, maskMove613), (EN.Certificate.SharedKeys.v44477,
       maskMove1392)]⟩,
     ⟨(blockIndex 133), (blockIndex 289), mark133, mark289, template399, [
       (EN.Certificate.SharedKeys.v41526, maskMove612), (EN.Certificate.SharedKeys.v44486,
       maskMove1390)]⟩,
     ⟨(blockIndex 133), (blockIndex 290), mark133, mark290, template399, [
       (EN.Certificate.SharedKeys.v41528, maskMove612), (EN.Certificate.SharedKeys.v44493,
       maskMove1390)]⟩,
     ⟨(blockIndex 133), (blockIndex 291), mark133, mark291, template400, [
       (EN.Certificate.SharedKeys.v44267, maskMove618), (EN.Certificate.SharedKeys.v44553,
       maskMove1398)]⟩,
     ⟨(blockIndex 133), (blockIndex 292), mark133, mark292, template400, [
       (EN.Certificate.SharedKeys.v44268, maskMove618), (EN.Certificate.SharedKeys.v44554,
       maskMove1398)]⟩,
     ⟨(blockIndex 133), (blockIndex 293), mark133, mark293, template400, [
       (EN.Certificate.SharedKeys.v44269, maskMove618), (EN.Certificate.SharedKeys.v44555,
       maskMove1398)]⟩,
     ⟨(blockIndex 133), (blockIndex 294), mark133, mark294, template400, [
       (EN.Certificate.SharedKeys.v44233, maskMove618), (EN.Certificate.SharedKeys.v44522,
       maskMove1398)]⟩,
     ⟨(blockIndex 133), (blockIndex 295), mark133, mark295, template400, [
       (EN.Certificate.SharedKeys.v44270, maskMove618), (EN.Certificate.SharedKeys.v44556,
       maskMove1398)]⟩,
     ⟨(blockIndex 133), (blockIndex 296), mark133, mark296, template400, [
       (EN.Certificate.SharedKeys.v44271, maskMove618), (EN.Certificate.SharedKeys.v44557,
       maskMove1398)]⟩,
     ⟨(blockIndex 133), (blockIndex 297), mark133, mark297, template400, [
       (EN.Certificate.SharedKeys.v44243, maskMove618), (EN.Certificate.SharedKeys.v44531,
       maskMove1398)]⟩,
     ⟨(blockIndex 133), (blockIndex 298), mark133, mark298, template400, [
       (EN.Certificate.SharedKeys.v44273, maskMove618), (EN.Certificate.SharedKeys.v44558,
       maskMove1398)]⟩,
     ⟨(blockIndex 133), (blockIndex 299), mark133, mark299, template400, [
       (EN.Certificate.SharedKeys.v44244, maskMove619), (EN.Certificate.SharedKeys.v44532,
       maskMove1400)]⟩,
     ⟨(blockIndex 133), (blockIndex 300), mark133, mark300, template400, [
       (EN.Certificate.SharedKeys.v44254, maskMove618), (EN.Certificate.SharedKeys.v44541,
       maskMove1398)]⟩,
     ⟨(blockIndex 133), (blockIndex 301), mark133, mark301, template400, [
       (EN.Certificate.SharedKeys.v44261, maskMove618), (EN.Certificate.SharedKeys.v44548,
       maskMove1398)]⟩,
     ⟨(blockIndex 135), (blockIndex 135), mark135, mark135, template382, [
       (EN.Certificate.SharedKeys.v35193, maskMove269), (EN.Certificate.SharedKeys.v43665,
       maskMove1007)]⟩,
     ⟨(blockIndex 135), (blockIndex 136), mark135, mark136, template382, [
       (EN.Certificate.SharedKeys.v35168, maskMove269), (EN.Certificate.SharedKeys.v43666,
       maskMove1007)]⟩,
     ⟨(blockIndex 135), (blockIndex 137), mark135, mark137, template382, [
       (EN.Certificate.SharedKeys.v35176, maskMove269), (EN.Certificate.SharedKeys.v43667,
       maskMove1007)]⟩,
     ⟨(blockIndex 135), (blockIndex 138), mark135, mark138, template382, [
       (EN.Certificate.SharedKeys.v35189, maskMove270), (EN.Certificate.SharedKeys.v43667,
       maskMove1010)]⟩,
     ⟨(blockIndex 135), (blockIndex 141), mark135, mark141, template382, [
       (EN.Certificate.SharedKeys.v35192, maskMove270), (EN.Certificate.SharedKeys.v43668,
       maskMove1008)]⟩,
     ⟨(blockIndex 135), (blockIndex 142), mark135, mark142, template383, [
       (EN.Certificate.SharedKeys.v37927, maskMove272), (EN.Certificate.SharedKeys.v43682,
       maskMove1013)]⟩,
     ⟨(blockIndex 135), (blockIndex 144), mark135, mark144, template383, [
       (EN.Certificate.SharedKeys.v37945, maskMove272), (EN.Certificate.SharedKeys.v43688,
       maskMove1013)]⟩,
     ⟨(blockIndex 135), (blockIndex 145), mark135, mark145, template383, [
       (EN.Certificate.SharedKeys.v37938, maskMove272), (EN.Certificate.SharedKeys.v43682,
       maskMove1019)]⟩,
     ⟨(blockIndex 135), (blockIndex 146), mark135, mark146, template383, [
       (EN.Certificate.SharedKeys.v37946, maskMove272), (EN.Certificate.SharedKeys.v43689,
       maskMove1013)]⟩,
     ⟨(blockIndex 135), (blockIndex 147), mark135, mark147, template383, [
       (EN.Certificate.SharedKeys.v37947, maskMove272), (EN.Certificate.SharedKeys.v43690,
       maskMove1013)]⟩,
     ⟨(blockIndex 135), (blockIndex 148), mark135, mark148, template383, [
       (EN.Certificate.SharedKeys.v37948, maskMove272), (EN.Certificate.SharedKeys.v43689,
       maskMove1015)]⟩] (by checked_rfl)

end Representatives16416

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives16448


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0011

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0012

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 135), (blockIndex 151), mark135, mark151, template383, [
      (EN.Certificate.SharedKeys.v37950, maskMove272), (EN.Certificate.SharedKeys.v43690,
      maskMove1019)]⟩,
     ⟨(blockIndex 135), (blockIndex 152), mark135, mark152, template384, [
       (EN.Certificate.SharedKeys.v12031, maskMove28)]⟩,
     ⟨(blockIndex 135), (blockIndex 153), mark135, mark153, template385, [
       (EN.Certificate.SharedKeys.v30869, maskMove388), (EN.Certificate.SharedKeys.v38380,
       maskMove1138)]⟩,
     ⟨(blockIndex 135), (blockIndex 156), mark135, mark156, template384, [
       (EN.Certificate.SharedKeys.v12063, maskMove28)]⟩,
     ⟨(blockIndex 135), (blockIndex 157), mark135, mark157, template385, [
       (EN.Certificate.SharedKeys.v30865, maskMove388), (EN.Certificate.SharedKeys.v38377,
       maskMove1138)]⟩,
     ⟨(blockIndex 135), (blockIndex 158), mark135, mark158, template384, [
       (EN.Certificate.SharedKeys.v12068, maskMove28)]⟩,
     ⟨(blockIndex 135), (blockIndex 159), mark135, mark159, template385, [
       (EN.Certificate.SharedKeys.v30867, maskMove388), (EN.Certificate.SharedKeys.v38379,
       maskMove1138)]⟩,
     ⟨(blockIndex 135), (blockIndex 160), mark135, mark160, template384, [
       (EN.Certificate.SharedKeys.v12073, maskMove28)]⟩,
     ⟨(blockIndex 135), (blockIndex 161), mark135, mark161, template385, [
       (EN.Certificate.SharedKeys.v30868, maskMove388), (EN.Certificate.SharedKeys.v38381,
       maskMove1138)]⟩,
     ⟨(blockIndex 135), (blockIndex 164), mark135, mark164, template385, [
       (EN.Certificate.SharedKeys.v30866, maskMove388), (EN.Certificate.SharedKeys.v38378,
       maskMove1138)]⟩,
     ⟨(blockIndex 135), (blockIndex 165), mark135, mark165, template386, [
       (EN.Certificate.SharedKeys.v43750, maskMove395), (EN.Certificate.SharedKeys.v43932,
       maskMove1142)]⟩,
     ⟨(blockIndex 135), (blockIndex 167), mark135, mark167, template386, [
       (EN.Certificate.SharedKeys.v43749, maskMove395), (EN.Certificate.SharedKeys.v43941,
       maskMove1142)]⟩,
     ⟨(blockIndex 135), (blockIndex 168), mark135, mark168, template386, [
       (EN.Certificate.SharedKeys.v43751, maskMove395), (EN.Certificate.SharedKeys.v43923,
       maskMove1142)]⟩,
     ⟨(blockIndex 135), (blockIndex 169), mark135, mark169, template386, [
       (EN.Certificate.SharedKeys.v43753, maskMove395), (EN.Certificate.SharedKeys.v43946,
       maskMove1142)]⟩,
     ⟨(blockIndex 135), (blockIndex 170), mark135, mark170, template386, [
       (EN.Certificate.SharedKeys.v43754, maskMove395), (EN.Certificate.SharedKeys.v43947,
       maskMove1142)]⟩,
     ⟨(blockIndex 135), (blockIndex 172), mark135, mark172, template386, [
       (EN.Certificate.SharedKeys.v43752, maskMove395), (EN.Certificate.SharedKeys.v43943,
       maskMove1142)]⟩,
     ⟨(blockIndex 135), (blockIndex 173), mark135, mark173, template387, [
       (EN.Certificate.SharedKeys.v32439, maskMove408), (EN.Certificate.SharedKeys.v40931,
       maskMove1146)]⟩,
     ⟨(blockIndex 135), (blockIndex 174), mark135, mark174, template387, [
       (EN.Certificate.SharedKeys.v32453, maskMove408), (EN.Certificate.SharedKeys.v40947,
       maskMove1147)]⟩,
     ⟨(blockIndex 135), (blockIndex 175), mark135, mark175, template387, [
       (EN.Certificate.SharedKeys.v32450, maskMove408), (EN.Certificate.SharedKeys.v40952,
       maskMove1146)]⟩,
     ⟨(blockIndex 135), (blockIndex 176), mark135, mark176, template387, [
       (EN.Certificate.SharedKeys.v32422, maskMove408), (EN.Certificate.SharedKeys.v40922,
       maskMove1147)]⟩,
     ⟨(blockIndex 135), (blockIndex 177), mark135, mark177, template387, [
       (EN.Certificate.SharedKeys.v32431, maskMove408), (EN.Certificate.SharedKeys.v40937,
       maskMove1146)]⟩,
     ⟨(blockIndex 135), (blockIndex 178), mark135, mark178, template387, [
       (EN.Certificate.SharedKeys.v32445, maskMove408), (EN.Certificate.SharedKeys.v40932,
       maskMove1147)]⟩,
     ⟨(blockIndex 135), (blockIndex 179), mark135, mark179, template387, [
       (EN.Certificate.SharedKeys.v32452, maskMove408), (EN.Certificate.SharedKeys.v40951,
       maskMove1147)]⟩,
     ⟨(blockIndex 135), (blockIndex 180), mark135, mark180, template387, [
       (EN.Certificate.SharedKeys.v32451, maskMove408), (EN.Certificate.SharedKeys.v40953,
       maskMove1147)]⟩,
     ⟨(blockIndex 135), (blockIndex 181), mark135, mark181, template388, [
       (EN.Certificate.SharedKeys.v43875, maskMove412), (EN.Certificate.SharedKeys.v44188,
       maskMove1150)]⟩,
     ⟨(blockIndex 135), (blockIndex 182), mark135, mark182, template388, [
       (EN.Certificate.SharedKeys.v43883, maskMove412), (EN.Certificate.SharedKeys.v44199,
       maskMove1150)]⟩,
     ⟨(blockIndex 135), (blockIndex 183), mark135, mark183, template388, [
       (EN.Certificate.SharedKeys.v43890, maskMove412), (EN.Certificate.SharedKeys.v44208,
       maskMove1150)]⟩,
     ⟨(blockIndex 135), (blockIndex 184), mark135, mark184, template388, [
       (EN.Certificate.SharedKeys.v43866, maskMove412), (EN.Certificate.SharedKeys.v44181,
       maskMove1150)]⟩,
     ⟨(blockIndex 135), (blockIndex 185), mark135, mark185, template388, [
       (EN.Certificate.SharedKeys.v43893, maskMove412), (EN.Certificate.SharedKeys.v44211,
       maskMove1150)]⟩,
     ⟨(blockIndex 135), (blockIndex 186), mark135, mark186, template388, [
       (EN.Certificate.SharedKeys.v43894, maskMove412), (EN.Certificate.SharedKeys.v44212,
       maskMove1150)]⟩,
     ⟨(blockIndex 135), (blockIndex 187), mark135, mark187, template388, [
       (EN.Certificate.SharedKeys.v43891, maskMove412), (EN.Certificate.SharedKeys.v44191,
       maskMove1151)]⟩,
     ⟨(blockIndex 135), (blockIndex 188), mark135, mark188, template388, [
       (EN.Certificate.SharedKeys.v43895, maskMove412), (EN.Certificate.SharedKeys.v44215,
       maskMove1150)]⟩] (by checked_rfl)

end Representatives16448

namespace Representatives16480


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0012

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 135), (blockIndex 189), mark135, mark189, template388, [
      (EN.Certificate.SharedKeys.v43892, maskMove412), (EN.Certificate.SharedKeys.v44209,
      maskMove1150)]⟩,
     ⟨(blockIndex 135), (blockIndex 207), mark135, mark207, template391, [
       (EN.Certificate.SharedKeys.v35491, maskMove449), (EN.Certificate.SharedKeys.v41529,
       maskMove1197)]⟩,
     ⟨(blockIndex 135), (blockIndex 209), mark135, mark209, template391, [
       (EN.Certificate.SharedKeys.v35494, maskMove449), (EN.Certificate.SharedKeys.v41545,
       maskMove1197)]⟩,
     ⟨(blockIndex 135), (blockIndex 210), mark135, mark210, template391, [
       (EN.Certificate.SharedKeys.v35477, maskMove449), (EN.Certificate.SharedKeys.v41499,
       maskMove1197)]⟩,
     ⟨(blockIndex 135), (blockIndex 211), mark135, mark211, template391, [
       (EN.Certificate.SharedKeys.v35485, maskMove449), (EN.Certificate.SharedKeys.v41535,
       maskMove1197)]⟩,
     ⟨(blockIndex 135), (blockIndex 212), mark135, mark212, template391, [
       (EN.Certificate.SharedKeys.v35492, maskMove452), (EN.Certificate.SharedKeys.v41521,
       maskMove1197)]⟩,
     ⟨(blockIndex 135), (blockIndex 215), mark135, mark215, template391, [
       (EN.Certificate.SharedKeys.v35495, maskMove449), (EN.Certificate.SharedKeys.v41544,
       maskMove1197)]⟩,
     ⟨(blockIndex 135), (blockIndex 216), mark135, mark216, template392, [
       (EN.Certificate.SharedKeys.v44156, maskMove456), (EN.Certificate.SharedKeys.v44269,
       maskMove1207)]⟩,
     ⟨(blockIndex 135), (blockIndex 218), mark135, mark218, template392, [
       (EN.Certificate.SharedKeys.v44164, maskMove456), (EN.Certificate.SharedKeys.v44276,
       maskMove1207)]⟩,
     ⟨(blockIndex 135), (blockIndex 219), mark135, mark219, template392, [
       (EN.Certificate.SharedKeys.v44150, maskMove456), (EN.Certificate.SharedKeys.v44234,
       maskMove1207)]⟩,
     ⟨(blockIndex 135), (blockIndex 220), mark135, mark220, template392, [
       (EN.Certificate.SharedKeys.v44166, maskMove456), (EN.Certificate.SharedKeys.v44277,
       maskMove1207)]⟩,
     ⟨(blockIndex 135), (blockIndex 221), mark135, mark221, template392, [
       (EN.Certificate.SharedKeys.v44167, maskMove456), (EN.Certificate.SharedKeys.v44279,
       maskMove1207)]⟩,
     ⟨(blockIndex 135), (blockIndex 222), mark135, mark222, template392, [
       (EN.Certificate.SharedKeys.v44159, maskMove460), (EN.Certificate.SharedKeys.v44245,
       maskMove1207)]⟩,
     ⟨(blockIndex 135), (blockIndex 225), mark135, mark225, template392, [
       (EN.Certificate.SharedKeys.v44165, maskMove456), (EN.Certificate.SharedKeys.v44262,
       maskMove1207)]⟩,
     ⟨(blockIndex 135), (blockIndex 226), mark135, mark226, template393, [
       (EN.Certificate.SharedKeys.v38380, maskMove556), (EN.Certificate.SharedKeys.v44296,
       maskMove1319)]⟩,
     ⟨(blockIndex 135), (blockIndex 228), mark135, mark228, template393, [
       (EN.Certificate.SharedKeys.v38377, maskMove556), (EN.Certificate.SharedKeys.v44303,
       maskMove1319)]⟩,
     ⟨(blockIndex 135), (blockIndex 229), mark135, mark229, template393, [
       (EN.Certificate.SharedKeys.v38379, maskMove556), (EN.Certificate.SharedKeys.v44307,
       maskMove1319)]⟩,
     ⟨(blockIndex 135), (blockIndex 230), mark135, mark230, template393, [
       (EN.Certificate.SharedKeys.v38357, maskMove556), (EN.Certificate.SharedKeys.v44306,
       maskMove1319)]⟩,
     ⟨(blockIndex 135), (blockIndex 232), mark135, mark232, template393, [
       (EN.Certificate.SharedKeys.v38372, maskMove556), (EN.Certificate.SharedKeys.v44298,
       maskMove1323)]⟩,
     ⟨(blockIndex 135), (blockIndex 233), mark135, mark233, template393, [
       (EN.Certificate.SharedKeys.v38378, maskMove556), (EN.Certificate.SharedKeys.v44304,
       maskMove1319)]⟩,
     ⟨(blockIndex 135), (blockIndex 234), mark135, mark234, template394, [
       (EN.Certificate.SharedKeys.v43932, maskMove566), (EN.Certificate.SharedKeys.v44321,
       maskMove1327)]⟩,
     ⟨(blockIndex 135), (blockIndex 236), mark135, mark236, template394, [
       (EN.Certificate.SharedKeys.v43941, maskMove566), (EN.Certificate.SharedKeys.v44328,
       maskMove1327)]⟩,
     ⟨(blockIndex 135), (blockIndex 237), mark135, mark237, template394, [
       (EN.Certificate.SharedKeys.v43923, maskMove566), (EN.Certificate.SharedKeys.v44316,
       maskMove1327)]⟩,
     ⟨(blockIndex 135), (blockIndex 238), mark135, mark238, template394, [
       (EN.Certificate.SharedKeys.v43946, maskMove566), (EN.Certificate.SharedKeys.v44332,
       maskMove1327)]⟩,
     ⟨(blockIndex 135), (blockIndex 239), mark135, mark239, template394, [
       (EN.Certificate.SharedKeys.v43944, maskMove566), (EN.Certificate.SharedKeys.v44331,
       maskMove1327)]⟩,
     ⟨(blockIndex 135), (blockIndex 241), mark135, mark241, template394, [
       (EN.Certificate.SharedKeys.v43942, maskMove566), (EN.Certificate.SharedKeys.v44323,
       maskMove1331)]⟩,
     ⟨(blockIndex 135), (blockIndex 242), mark135, mark242, template394, [
       (EN.Certificate.SharedKeys.v43943, maskMove566), (EN.Certificate.SharedKeys.v44329,
       maskMove1327)]⟩,
     ⟨(blockIndex 135), (blockIndex 243), mark135, mark243, template395, [
       (EN.Certificate.SharedKeys.v40931, maskMove572), (EN.Certificate.SharedKeys.v44371,
       maskMove1335)]⟩,
     ⟨(blockIndex 135), (blockIndex 244), mark135, mark244, template395, [
       (EN.Certificate.SharedKeys.v40947, maskMove573), (EN.Certificate.SharedKeys.v44377,
       maskMove1335)]⟩,
     ⟨(blockIndex 135), (blockIndex 245), mark135, mark245, template395, [
       (EN.Certificate.SharedKeys.v40952, maskMove572), (EN.Certificate.SharedKeys.v44382,
       maskMove1335)]⟩,
     ⟨(blockIndex 135), (blockIndex 246), mark135, mark246, template395, [
       (EN.Certificate.SharedKeys.v40922, maskMove573), (EN.Certificate.SharedKeys.v44383,
       maskMove1335)]⟩,
     ⟨(blockIndex 135), (blockIndex 247), mark135, mark247, template395, [
       (EN.Certificate.SharedKeys.v40921, maskMove572), (EN.Certificate.SharedKeys.v44384,
       maskMove1335)]⟩] (by checked_rfl)

end Representatives16480

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives16512


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0011

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0012

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 135), (blockIndex 248), mark135, mark248, template395, [
      (EN.Certificate.SharedKeys.v40932, maskMove573), (EN.Certificate.SharedKeys.v44344,
      maskMove1335)]⟩,
     ⟨(blockIndex 135), (blockIndex 249), mark135, mark249, template395, [
       (EN.Certificate.SharedKeys.v40941, maskMove572), (EN.Certificate.SharedKeys.v44385,
       maskMove1335)]⟩,
     ⟨(blockIndex 135), (blockIndex 250), mark135, mark250, template395, [
       (EN.Certificate.SharedKeys.v40946, maskMove572), (EN.Certificate.SharedKeys.v44354,
       maskMove1335)]⟩,
     ⟨(blockIndex 135), (blockIndex 251), mark135, mark251, template395, [
       (EN.Certificate.SharedKeys.v40953, maskMove573), (EN.Certificate.SharedKeys.v44364,
       maskMove1335)]⟩,
     ⟨(blockIndex 135), (blockIndex 252), mark135, mark252, template396, [
       (EN.Certificate.SharedKeys.v44188, maskMove576), (EN.Certificate.SharedKeys.v44443,
       maskMove1341)]⟩,
     ⟨(blockIndex 135), (blockIndex 253), mark135, mark253, template396, [
       (EN.Certificate.SharedKeys.v44199, maskMove576), (EN.Certificate.SharedKeys.v44449,
       maskMove1341)]⟩,
     ⟨(blockIndex 135), (blockIndex 254), mark135, mark254, template396, [
       (EN.Certificate.SharedKeys.v44208, maskMove576), (EN.Certificate.SharedKeys.v44454,
       maskMove1341)]⟩,
     ⟨(blockIndex 135), (blockIndex 255), mark135, mark255, template396, [
       (EN.Certificate.SharedKeys.v44181, maskMove576), (EN.Certificate.SharedKeys.v44406,
       maskMove1341)]⟩,
     ⟨(blockIndex 135), (blockIndex 256), mark135, mark256, template396, [
       (EN.Certificate.SharedKeys.v44211, maskMove576), (EN.Certificate.SharedKeys.v44455,
       maskMove1341)]⟩,
     ⟨(blockIndex 135), (blockIndex 257), mark135, mark257, template396, [
       (EN.Certificate.SharedKeys.v44210, maskMove576), (EN.Certificate.SharedKeys.v44456,
       maskMove1341)]⟩,
     ⟨(blockIndex 135), (blockIndex 258), mark135, mark258, template396, [
       (EN.Certificate.SharedKeys.v44191, maskMove577), (EN.Certificate.SharedKeys.v44416,
       maskMove1341)]⟩,
     ⟨(blockIndex 135), (blockIndex 259), mark135, mark259, template396, [
       (EN.Certificate.SharedKeys.v44213, maskMove576), (EN.Certificate.SharedKeys.v44457,
       maskMove1341)]⟩,
     ⟨(blockIndex 135), (blockIndex 260), mark135, mark260, template396, [
       (EN.Certificate.SharedKeys.v44201, maskMove577), (EN.Certificate.SharedKeys.v44426,
       maskMove1341)]⟩,
     ⟨(blockIndex 135), (blockIndex 261), mark135, mark261, template396, [
       (EN.Certificate.SharedKeys.v44209, maskMove576), (EN.Certificate.SharedKeys.v44436,
       maskMove1341)]⟩,
     ⟨(blockIndex 135), (blockIndex 281), mark135, mark281, template399, [
       (EN.Certificate.SharedKeys.v41529, maskMove612), (EN.Certificate.SharedKeys.v44500,
       maskMove1390)]⟩,
     ⟨(blockIndex 135), (blockIndex 283), mark135, mark283, template399, [
       (EN.Certificate.SharedKeys.v41545, maskMove612), (EN.Certificate.SharedKeys.v44505,
       maskMove1390)]⟩,
     ⟨(blockIndex 135), (blockIndex 284), mark135, mark284, template399, [
       (EN.Certificate.SharedKeys.v41499, maskMove612), (EN.Certificate.SharedKeys.v44506,
       maskMove1390)]⟩,
     ⟨(blockIndex 135), (blockIndex 285), mark135, mark285, template399, [
       (EN.Certificate.SharedKeys.v41511, maskMove612), (EN.Certificate.SharedKeys.v44507,
       maskMove1390)]⟩,
     ⟨(blockIndex 135), (blockIndex 286), mark135, mark286, template399, [
       (EN.Certificate.SharedKeys.v41521, maskMove612), (EN.Certificate.SharedKeys.v44478,
       maskMove1390)]⟩,
     ⟨(blockIndex 135), (blockIndex 289), mark135, mark289, template399, [
       (EN.Certificate.SharedKeys.v41539, maskMove612), (EN.Certificate.SharedKeys.v44487,
       maskMove1390)]⟩,
     ⟨(blockIndex 135), (blockIndex 290), mark135, mark290, template399, [
       (EN.Certificate.SharedKeys.v41544, maskMove612), (EN.Certificate.SharedKeys.v44494,
       maskMove1390)]⟩,
     ⟨(blockIndex 135), (blockIndex 291), mark135, mark291, template400, [
       (EN.Certificate.SharedKeys.v44269, maskMove618), (EN.Certificate.SharedKeys.v44555,
       maskMove1398)]⟩,
     ⟨(blockIndex 135), (blockIndex 293), mark135, mark293, template400, [
       (EN.Certificate.SharedKeys.v44276, maskMove618), (EN.Certificate.SharedKeys.v44560,
       maskMove1398)]⟩,
     ⟨(blockIndex 135), (blockIndex 294), mark135, mark294, template400, [
       (EN.Certificate.SharedKeys.v44234, maskMove618), (EN.Certificate.SharedKeys.v44523,
       maskMove1398)]⟩,
     ⟨(blockIndex 135), (blockIndex 295), mark135, mark295, template400, [
       (EN.Certificate.SharedKeys.v44277, maskMove618), (EN.Certificate.SharedKeys.v44561,
       maskMove1398)]⟩,
     ⟨(blockIndex 135), (blockIndex 296), mark135, mark296, template400, [
       (EN.Certificate.SharedKeys.v44278, maskMove618), (EN.Certificate.SharedKeys.v44562,
       maskMove1398)]⟩,
     ⟨(blockIndex 135), (blockIndex 297), mark135, mark297, template400, [
       (EN.Certificate.SharedKeys.v44245, maskMove618), (EN.Certificate.SharedKeys.v44533,
       maskMove1398)]⟩,
     ⟨(blockIndex 135), (blockIndex 300), mark135, mark300, template400, [
       (EN.Certificate.SharedKeys.v44255, maskMove618), (EN.Certificate.SharedKeys.v44542,
       maskMove1398)]⟩,
     ⟨(blockIndex 135), (blockIndex 301), mark135, mark301, template400, [
       (EN.Certificate.SharedKeys.v44262, maskMove618), (EN.Certificate.SharedKeys.v44549,
       maskMove1398)]⟩,
     ⟨(blockIndex 136), (blockIndex 136), mark136, mark136, template382, [
       (EN.Certificate.SharedKeys.v35163, maskMove269), (EN.Certificate.SharedKeys.v43669,
       maskMove1007)]⟩,
     ⟨(blockIndex 136), (blockIndex 137), mark136, mark137, template382, [
       (EN.Certificate.SharedKeys.v35164, maskMove269), (EN.Certificate.SharedKeys.v43670,
       maskMove1007)]⟩,
     ⟨(blockIndex 136), (blockIndex 138), mark136, mark138, template382, [
       (EN.Certificate.SharedKeys.v35166, maskMove270), (EN.Certificate.SharedKeys.v43670,
       maskMove1010)]⟩] (by checked_rfl)

end Representatives16512

namespace Representatives16544


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0011

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0012

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 136), (blockIndex 141), mark136, mark141, template382, [
      (EN.Certificate.SharedKeys.v35167, maskMove270), (EN.Certificate.SharedKeys.v43671,
      maskMove1008)]⟩,
     ⟨(blockIndex 136), (blockIndex 142), mark136, mark142, template383, [
       (EN.Certificate.SharedKeys.v37928, maskMove272), (EN.Certificate.SharedKeys.v43683,
       maskMove1013)]⟩,
     ⟨(blockIndex 136), (blockIndex 144), mark136, mark144, template383, [
       (EN.Certificate.SharedKeys.v37946, maskMove272), (EN.Certificate.SharedKeys.v43689,
       maskMove1013)]⟩,
     ⟨(blockIndex 136), (blockIndex 145), mark136, mark145, template383, [
       (EN.Certificate.SharedKeys.v37939, maskMove272), (EN.Certificate.SharedKeys.v43685,
       maskMove1019)]⟩,
     ⟨(blockIndex 136), (blockIndex 146), mark136, mark146, template383, [
       (EN.Certificate.SharedKeys.v37952, maskMove272), (EN.Certificate.SharedKeys.v43692,
       maskMove1013)]⟩,
     ⟨(blockIndex 136), (blockIndex 147), mark136, mark147, template383, [
       (EN.Certificate.SharedKeys.v37953, maskMove272), (EN.Certificate.SharedKeys.v43694,
       maskMove1013)]⟩,
     ⟨(blockIndex 136), (blockIndex 148), mark136, mark148, template383, [
       (EN.Certificate.SharedKeys.v37954, maskMove272), (EN.Certificate.SharedKeys.v43693,
       maskMove1013)]⟩,
     ⟨(blockIndex 136), (blockIndex 151), mark136, mark151, template383, [
       (EN.Certificate.SharedKeys.v37956, maskMove272), (EN.Certificate.SharedKeys.v43695,
       maskMove1013)]⟩,
     ⟨(blockIndex 136), (blockIndex 152), mark136, mark152, template384, [
       (EN.Certificate.SharedKeys.v12037, maskMove28)]⟩,
     ⟨(blockIndex 136), (blockIndex 153), mark136, mark153, template385, [
       (EN.Certificate.SharedKeys.v30878, maskMove388), (EN.Certificate.SharedKeys.v38387,
       maskMove1138)]⟩,
     ⟨(blockIndex 136), (blockIndex 156), mark136, mark156, template384, [
       (EN.Certificate.SharedKeys.v12068, maskMove28)]⟩,
     ⟨(blockIndex 136), (blockIndex 157), mark136, mark157, template385, [
       (EN.Certificate.SharedKeys.v30867, maskMove388), (EN.Certificate.SharedKeys.v38379,
       maskMove1138)]⟩,
     ⟨(blockIndex 136), (blockIndex 158), mark136, mark158, template384, [
       (EN.Certificate.SharedKeys.v12085, maskMove28)]⟩,
     ⟨(blockIndex 136), (blockIndex 159), mark136, mark159, template385, [
       (EN.Certificate.SharedKeys.v30876, maskMove388), (EN.Certificate.SharedKeys.v38386,
       maskMove1138)]⟩,
     ⟨(blockIndex 136), (blockIndex 160), mark136, mark160, template384, [
       (EN.Certificate.SharedKeys.v12090, maskMove28)]⟩,
     ⟨(blockIndex 136), (blockIndex 161), mark136, mark161, template385, [
       (EN.Certificate.SharedKeys.v30877, maskMove388), (EN.Certificate.SharedKeys.v38388,
       maskMove1138)]⟩,
     ⟨(blockIndex 136), (blockIndex 164), mark136, mark164, template385, [
       (EN.Certificate.SharedKeys.v30872, maskMove388), (EN.Certificate.SharedKeys.v38383,
       maskMove1138)]⟩,
     ⟨(blockIndex 136), (blockIndex 165), mark136, mark165, template386, [
       (EN.Certificate.SharedKeys.v43759, maskMove395), (EN.Certificate.SharedKeys.v43938,
       maskMove1142)]⟩,
     ⟨(blockIndex 136), (blockIndex 167), mark136, mark167, template386, [
       (EN.Certificate.SharedKeys.v43753, maskMove395), (EN.Certificate.SharedKeys.v43946,
       maskMove1142)]⟩,
     ⟨(blockIndex 136), (blockIndex 168), mark136, mark168, template386, [
       (EN.Certificate.SharedKeys.v43753, maskMove396), (EN.Certificate.SharedKeys.v43928,
       maskMove1142)]⟩,
     ⟨(blockIndex 136), (blockIndex 169), mark136, mark169, template386, [
       (EN.Certificate.SharedKeys.v43767, maskMove395), (EN.Certificate.SharedKeys.v43968,
       maskMove1142)]⟩,
     ⟨(blockIndex 136), (blockIndex 170), mark136, mark170, template386, [
       (EN.Certificate.SharedKeys.v43768, maskMove395), (EN.Certificate.SharedKeys.v43969,
       maskMove1142)]⟩,
     ⟨(blockIndex 136), (blockIndex 172), mark136, mark172, template386, [
       (EN.Certificate.SharedKeys.v43764, maskMove395), (EN.Certificate.SharedKeys.v43957,
       maskMove1142)]⟩,
     ⟨(blockIndex 136), (blockIndex 173), mark136, mark173, template387, [
       (EN.Certificate.SharedKeys.v32420, maskMove408), (EN.Certificate.SharedKeys.v40914,
       maskMove1147)]⟩,
     ⟨(blockIndex 136), (blockIndex 174), mark136, mark174, template387, [
       (EN.Certificate.SharedKeys.v32425, maskMove408), (EN.Certificate.SharedKeys.v40917,
       maskMove1147)]⟩,
     ⟨(blockIndex 136), (blockIndex 175), mark136, mark175, template387, [
       (EN.Certificate.SharedKeys.v32422, maskMove408), (EN.Certificate.SharedKeys.v40922,
       maskMove1147)]⟩,
     ⟨(blockIndex 136), (blockIndex 176), mark136, mark176, template387, [
       (EN.Certificate.SharedKeys.v32418, maskMove408), (EN.Certificate.SharedKeys.v40911,
       maskMove1147)]⟩,
     ⟨(blockIndex 136), (blockIndex 177), mark136, mark177, template387, [
       (EN.Certificate.SharedKeys.v32419, maskMove408), (EN.Certificate.SharedKeys.v40915,
       maskMove1147)]⟩,
     ⟨(blockIndex 136), (blockIndex 178), mark136, mark178, template387, [
       (EN.Certificate.SharedKeys.v32421, maskMove408), (EN.Certificate.SharedKeys.v40913,
       maskMove1147)]⟩,
     ⟨(blockIndex 136), (blockIndex 179), mark136, mark179, template387, [
       (EN.Certificate.SharedKeys.v32424, maskMove408), (EN.Certificate.SharedKeys.v40918,
       maskMove1147)]⟩,
     ⟨(blockIndex 136), (blockIndex 180), mark136, mark180, template387, [
       (EN.Certificate.SharedKeys.v32423, maskMove408), (EN.Certificate.SharedKeys.v40921,
       maskMove1147)]⟩,
     ⟨(blockIndex 136), (blockIndex 181), mark136, mark181, template388, [
       (EN.Certificate.SharedKeys.v43878, maskMove412), (EN.Certificate.SharedKeys.v44193,
       maskMove1150)]⟩] (by checked_rfl)

end Representatives16544

end EN.Certificate.ReplayFlagActions.Block339
end
end
end
end

/- ENReplay.Batches.GroupedProofsBlock339.B0016 -/
section
section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives16576


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0012

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 136), (blockIndex 182), mark136, mark182, template388, [
      (EN.Certificate.SharedKeys.v43886, maskMove412), (EN.Certificate.SharedKeys.v44203,
      maskMove1150)]⟩,
     ⟨(blockIndex 136), (blockIndex 183), mark136, mark183, template388, [
       (EN.Certificate.SharedKeys.v43893, maskMove412), (EN.Certificate.SharedKeys.v44211,
       maskMove1150)]⟩,
     ⟨(blockIndex 136), (blockIndex 184), mark136, mark184, template388, [
       (EN.Certificate.SharedKeys.v43869, maskMove412), (EN.Certificate.SharedKeys.v44182,
       maskMove1151)]⟩,
     ⟨(blockIndex 136), (blockIndex 185), mark136, mark185, template388, [
       (EN.Certificate.SharedKeys.v43908, maskMove412), (EN.Certificate.SharedKeys.v44216,
       maskMove1151)]⟩,
     ⟨(blockIndex 136), (blockIndex 186), mark136, mark186, template388, [
       (EN.Certificate.SharedKeys.v43909, maskMove412), (EN.Certificate.SharedKeys.v44218,
       maskMove1151)]⟩,
     ⟨(blockIndex 136), (blockIndex 187), mark136, mark187, template388, [
       (EN.Certificate.SharedKeys.v43899, maskMove412), (EN.Certificate.SharedKeys.v44192,
       maskMove1151)]⟩,
     ⟨(blockIndex 136), (blockIndex 188), mark136, mark188, template388, [
       (EN.Certificate.SharedKeys.v43910, maskMove412), (EN.Certificate.SharedKeys.v44220,
       maskMove1151)]⟩,
     ⟨(blockIndex 136), (blockIndex 189), mark136, mark189, template388, [
       (EN.Certificate.SharedKeys.v43904, maskMove412), (EN.Certificate.SharedKeys.v44210,
       maskMove1151)]⟩,
     ⟨(blockIndex 136), (blockIndex 207), mark136, mark207, template391, [
       (EN.Certificate.SharedKeys.v35476, maskMove449), (EN.Certificate.SharedKeys.v41494,
       maskMove1197)]⟩,
     ⟨(blockIndex 136), (blockIndex 209), mark136, mark209, template391, [
       (EN.Certificate.SharedKeys.v35477, maskMove449), (EN.Certificate.SharedKeys.v41499,
       maskMove1197)]⟩,
     ⟨(blockIndex 136), (blockIndex 210), mark136, mark210, template391, [
       (EN.Certificate.SharedKeys.v35474, maskMove449), (EN.Certificate.SharedKeys.v41491,
       maskMove1197)]⟩,
     ⟨(blockIndex 136), (blockIndex 211), mark136, mark211, template391, [
       (EN.Certificate.SharedKeys.v35475, maskMove449), (EN.Certificate.SharedKeys.v41495,
       maskMove1197)]⟩,
     ⟨(blockIndex 136), (blockIndex 212), mark136, mark212, template391, [
       (EN.Certificate.SharedKeys.v35476, maskMove452), (EN.Certificate.SharedKeys.v41493,
       maskMove1197)]⟩,
     ⟨(blockIndex 136), (blockIndex 215), mark136, mark215, template391, [
       (EN.Certificate.SharedKeys.v35477, maskMove452), (EN.Certificate.SharedKeys.v41498,
       maskMove1197)]⟩,
     ⟨(blockIndex 136), (blockIndex 216), mark136, mark216, template392, [
       (EN.Certificate.SharedKeys.v44160, maskMove456), (EN.Certificate.SharedKeys.v44270,
       maskMove1207)]⟩,
     ⟨(blockIndex 136), (blockIndex 218), mark136, mark218, template392, [
       (EN.Certificate.SharedKeys.v44166, maskMove456), (EN.Certificate.SharedKeys.v44277,
       maskMove1207)]⟩,
     ⟨(blockIndex 136), (blockIndex 219), mark136, mark219, template392, [
       (EN.Certificate.SharedKeys.v44151, maskMove456), (EN.Certificate.SharedKeys.v44235,
       maskMove1207)]⟩,
     ⟨(blockIndex 136), (blockIndex 220), mark136, mark220, template392, [
       (EN.Certificate.SharedKeys.v44169, maskMove456), (EN.Certificate.SharedKeys.v44281,
       maskMove1207)]⟩,
     ⟨(blockIndex 136), (blockIndex 221), mark136, mark221, template392, [
       (EN.Certificate.SharedKeys.v44170, maskMove456), (EN.Certificate.SharedKeys.v44283,
       maskMove1207)]⟩,
     ⟨(blockIndex 136), (blockIndex 222), mark136, mark222, template392, [
       (EN.Certificate.SharedKeys.v44160, maskMove460), (EN.Certificate.SharedKeys.v44246,
       maskMove1207)]⟩,
     ⟨(blockIndex 136), (blockIndex 225), mark136, mark225, template392, [
       (EN.Certificate.SharedKeys.v44166, maskMove460), (EN.Certificate.SharedKeys.v44263,
       maskMove1207)]⟩,
     ⟨(blockIndex 136), (blockIndex 226), mark136, mark226, template393, [
       (EN.Certificate.SharedKeys.v38387, maskMove556), (EN.Certificate.SharedKeys.v44302,
       maskMove1319)]⟩,
     ⟨(blockIndex 136), (blockIndex 228), mark136, mark228, template393, [
       (EN.Certificate.SharedKeys.v38379, maskMove556), (EN.Certificate.SharedKeys.v44307,
       maskMove1319)]⟩,
     ⟨(blockIndex 136), (blockIndex 229), mark136, mark229, template393, [
       (EN.Certificate.SharedKeys.v38386, maskMove556), (EN.Certificate.SharedKeys.v44308,
       maskMove1323)]⟩,
     ⟨(blockIndex 136), (blockIndex 230), mark136, mark230, template393, [
       (EN.Certificate.SharedKeys.v38359, maskMove556), (EN.Certificate.SharedKeys.v44309,
       maskMove1323)]⟩,
     ⟨(blockIndex 136), (blockIndex 232), mark136, mark232, template393, [
       (EN.Certificate.SharedKeys.v38374, maskMove556), (EN.Certificate.SharedKeys.v44299,
       maskMove1323)]⟩,
     ⟨(blockIndex 136), (blockIndex 233), mark136, mark233, template393, [
       (EN.Certificate.SharedKeys.v38383, maskMove556), (EN.Certificate.SharedKeys.v44305,
       maskMove1323)]⟩,
     ⟨(blockIndex 136), (blockIndex 234), mark136, mark234, template394, [
       (EN.Certificate.SharedKeys.v43938, maskMove566), (EN.Certificate.SharedKeys.v44327,
       maskMove1327)]⟩,
     ⟨(blockIndex 136), (blockIndex 236), mark136, mark236, template394, [
       (EN.Certificate.SharedKeys.v43946, maskMove566), (EN.Certificate.SharedKeys.v44332,
       maskMove1327)]⟩,
     ⟨(blockIndex 136), (blockIndex 237), mark136, mark237, template394, [
       (EN.Certificate.SharedKeys.v43928, maskMove566), (EN.Certificate.SharedKeys.v44317,
       maskMove1331)]⟩,
     ⟨(blockIndex 136), (blockIndex 238), mark136, mark238, template394, [
       (EN.Certificate.SharedKeys.v43968, maskMove566), (EN.Certificate.SharedKeys.v44333,
       maskMove1331)]⟩,
     ⟨(blockIndex 136), (blockIndex 239), mark136, mark239, template394, [
       (EN.Certificate.SharedKeys.v43962, maskMove566), (EN.Certificate.SharedKeys.v44334,
       maskMove1331)]⟩] (by checked_rfl)

end Representatives16576

namespace Representatives16608


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0012

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 136), (blockIndex 241), mark136, mark241, template394, [
      (EN.Certificate.SharedKeys.v43952, maskMove566), (EN.Certificate.SharedKeys.v44324,
      maskMove1331)]⟩,
     ⟨(blockIndex 136), (blockIndex 242), mark136, mark242, template394, [
       (EN.Certificate.SharedKeys.v43957, maskMove566), (EN.Certificate.SharedKeys.v44330,
       maskMove1331)]⟩,
     ⟨(blockIndex 136), (blockIndex 243), mark136, mark243, template395, [
       (EN.Certificate.SharedKeys.v40914, maskMove573), (EN.Certificate.SharedKeys.v44372,
       maskMove1335)]⟩,
     ⟨(blockIndex 136), (blockIndex 244), mark136, mark244, template395, [
       (EN.Certificate.SharedKeys.v40917, maskMove573), (EN.Certificate.SharedKeys.v44378,
       maskMove1335)]⟩,
     ⟨(blockIndex 136), (blockIndex 245), mark136, mark245, template395, [
       (EN.Certificate.SharedKeys.v40922, maskMove573), (EN.Certificate.SharedKeys.v44383,
       maskMove1335)]⟩,
     ⟨(blockIndex 136), (blockIndex 246), mark136, mark246, template395, [
       (EN.Certificate.SharedKeys.v40911, maskMove573), (EN.Certificate.SharedKeys.v44387,
       maskMove1335)]⟩,
     ⟨(blockIndex 136), (blockIndex 247), mark136, mark247, template395, [
       (EN.Certificate.SharedKeys.v40912, maskMove573), (EN.Certificate.SharedKeys.v44388,
       maskMove1335)]⟩,
     ⟨(blockIndex 136), (blockIndex 248), mark136, mark248, template395, [
       (EN.Certificate.SharedKeys.v40913, maskMove573), (EN.Certificate.SharedKeys.v44345,
       maskMove1335)]⟩,
     ⟨(blockIndex 136), (blockIndex 249), mark136, mark249, template395, [
       (EN.Certificate.SharedKeys.v40916, maskMove573), (EN.Certificate.SharedKeys.v44389,
       maskMove1335)]⟩,
     ⟨(blockIndex 136), (blockIndex 250), mark136, mark250, template395, [
       (EN.Certificate.SharedKeys.v40919, maskMove573), (EN.Certificate.SharedKeys.v44355,
       maskMove1335)]⟩,
     ⟨(blockIndex 136), (blockIndex 251), mark136, mark251, template395, [
       (EN.Certificate.SharedKeys.v40921, maskMove573), (EN.Certificate.SharedKeys.v44365,
       maskMove1335)]⟩,
     ⟨(blockIndex 136), (blockIndex 252), mark136, mark252, template396, [
       (EN.Certificate.SharedKeys.v44193, maskMove576), (EN.Certificate.SharedKeys.v44444,
       maskMove1341)]⟩,
     ⟨(blockIndex 136), (blockIndex 253), mark136, mark253, template396, [
       (EN.Certificate.SharedKeys.v44203, maskMove576), (EN.Certificate.SharedKeys.v44450,
       maskMove1341)]⟩,
     ⟨(blockIndex 136), (blockIndex 254), mark136, mark254, template396, [
       (EN.Certificate.SharedKeys.v44211, maskMove576), (EN.Certificate.SharedKeys.v44455,
       maskMove1341)]⟩,
     ⟨(blockIndex 136), (blockIndex 255), mark136, mark255, template396, [
       (EN.Certificate.SharedKeys.v44182, maskMove577), (EN.Certificate.SharedKeys.v44407,
       maskMove1341)]⟩,
     ⟨(blockIndex 136), (blockIndex 256), mark136, mark256, template396, [
       (EN.Certificate.SharedKeys.v44216, maskMove577), (EN.Certificate.SharedKeys.v44459,
       maskMove1341)]⟩,
     ⟨(blockIndex 136), (blockIndex 257), mark136, mark257, template396, [
       (EN.Certificate.SharedKeys.v44217, maskMove576), (EN.Certificate.SharedKeys.v44460,
       maskMove1341)]⟩,
     ⟨(blockIndex 136), (blockIndex 258), mark136, mark258, template396, [
       (EN.Certificate.SharedKeys.v44192, maskMove577), (EN.Certificate.SharedKeys.v44417,
       maskMove1341)]⟩,
     ⟨(blockIndex 136), (blockIndex 259), mark136, mark259, template396, [
       (EN.Certificate.SharedKeys.v44219, maskMove577), (EN.Certificate.SharedKeys.v44461,
       maskMove1341)]⟩,
     ⟨(blockIndex 136), (blockIndex 260), mark136, mark260, template396, [
       (EN.Certificate.SharedKeys.v44202, maskMove577), (EN.Certificate.SharedKeys.v44427,
       maskMove1341)]⟩,
     ⟨(blockIndex 136), (blockIndex 261), mark136, mark261, template396, [
       (EN.Certificate.SharedKeys.v44210, maskMove577), (EN.Certificate.SharedKeys.v44437,
       maskMove1341)]⟩,
     ⟨(blockIndex 136), (blockIndex 281), mark136, mark281, template399, [
       (EN.Certificate.SharedKeys.v41494, maskMove612), (EN.Certificate.SharedKeys.v44501,
       maskMove1390)]⟩,
     ⟨(blockIndex 136), (blockIndex 283), mark136, mark283, template399, [
       (EN.Certificate.SharedKeys.v41499, maskMove612), (EN.Certificate.SharedKeys.v44506,
       maskMove1390)]⟩,
     ⟨(blockIndex 136), (blockIndex 284), mark136, mark284, template399, [
       (EN.Certificate.SharedKeys.v41491, maskMove612), (EN.Certificate.SharedKeys.v44509,
       maskMove1390)]⟩,
     ⟨(blockIndex 136), (blockIndex 285), mark136, mark285, template399, [
       (EN.Certificate.SharedKeys.v41492, maskMove612), (EN.Certificate.SharedKeys.v44510,
       maskMove1390)]⟩,
     ⟨(blockIndex 136), (blockIndex 286), mark136, mark286, template399, [
       (EN.Certificate.SharedKeys.v41493, maskMove612), (EN.Certificate.SharedKeys.v44479,
       maskMove1390)]⟩,
     ⟨(blockIndex 136), (blockIndex 289), mark136, mark289, template399, [
       (EN.Certificate.SharedKeys.v41496, maskMove612), (EN.Certificate.SharedKeys.v44488,
       maskMove1390)]⟩,
     ⟨(blockIndex 136), (blockIndex 290), mark136, mark290, template399, [
       (EN.Certificate.SharedKeys.v41498, maskMove612), (EN.Certificate.SharedKeys.v44495,
       maskMove1390)]⟩,
     ⟨(blockIndex 136), (blockIndex 291), mark136, mark291, template400, [
       (EN.Certificate.SharedKeys.v44270, maskMove618), (EN.Certificate.SharedKeys.v44556,
       maskMove1398)]⟩,
     ⟨(blockIndex 136), (blockIndex 293), mark136, mark293, template400, [
       (EN.Certificate.SharedKeys.v44277, maskMove618), (EN.Certificate.SharedKeys.v44561,
       maskMove1398)]⟩,
     ⟨(blockIndex 136), (blockIndex 294), mark136, mark294, template400, [
       (EN.Certificate.SharedKeys.v44235, maskMove618), (EN.Certificate.SharedKeys.v44524,
       maskMove1398)]⟩,
     ⟨(blockIndex 136), (blockIndex 295), mark136, mark295, template400, [
       (EN.Certificate.SharedKeys.v44281, maskMove618), (EN.Certificate.SharedKeys.v44564,
       maskMove1398)]⟩] (by checked_rfl)

end Representatives16608

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives1664


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0001

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0002

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 10), (blockIndex 187), mark10, mark187, template60, [
      (EN.Certificate.SharedKeys.v12700, maskMove46)]⟩,
     ⟨(blockIndex 10), (blockIndex 188), mark10, mark188, template60, [
       (EN.Certificate.SharedKeys.v12734, maskMove45)]⟩,
     ⟨(blockIndex 10), (blockIndex 189), mark10, mark189, template60, [
       (EN.Certificate.SharedKeys.v12723, maskMove45)]⟩,
     ⟨(blockIndex 10), (blockIndex 207), mark10, mark207, template63, [
       (EN.Certificate.SharedKeys.v11036, maskMove50)]⟩,
     ⟨(blockIndex 10), (blockIndex 209), mark10, mark209, template63, [
       (EN.Certificate.SharedKeys.v11068, maskMove50)]⟩,
     ⟨(blockIndex 10), (blockIndex 210), mark10, mark210, template63, [
       (EN.Certificate.SharedKeys.v10992, maskMove50)]⟩,
     ⟨(blockIndex 10), (blockIndex 211), mark10, mark211, template63, [
       (EN.Certificate.SharedKeys.v11061, maskMove50)]⟩,
     ⟨(blockIndex 10), (blockIndex 212), mark10, mark212, template63, [
       (EN.Certificate.SharedKeys.v11042, maskMove52)]⟩,
     ⟨(blockIndex 10), (blockIndex 215), mark10, mark215, template63, [
       (EN.Certificate.SharedKeys.v11073, maskMove52)]⟩,
     ⟨(blockIndex 10), (blockIndex 216), mark10, mark216, template64, [
       (EN.Certificate.SharedKeys.v13432, maskMove54)]⟩,
     ⟨(blockIndex 10), (blockIndex 218), mark10, mark218, template64, [
       (EN.Certificate.SharedKeys.v13448, maskMove54)]⟩,
     ⟨(blockIndex 10), (blockIndex 219), mark10, mark219, template64, [
       (EN.Certificate.SharedKeys.v13406, maskMove54)]⟩,
     ⟨(blockIndex 10), (blockIndex 220), mark10, mark220, template64, [
       (EN.Certificate.SharedKeys.v13414, maskMove58)]⟩,
     ⟨(blockIndex 10), (blockIndex 221), mark10, mark221, template64, [
       (EN.Certificate.SharedKeys.v13457, maskMove58)]⟩,
     ⟨(blockIndex 10), (blockIndex 222), mark10, mark222, template64, [
       (EN.Certificate.SharedKeys.v13441, maskMove56)]⟩,
     ⟨(blockIndex 10), (blockIndex 225), mark10, mark225, template64, [
       (EN.Certificate.SharedKeys.v13453, maskMove56)]⟩,
     ⟨(blockIndex 10), (blockIndex 226), mark10, mark226, template65, [
       (EN.Certificate.SharedKeys.v12765, maskMove62)]⟩,
     ⟨(blockIndex 10), (blockIndex 228), mark10, mark228, template65, [
       (EN.Certificate.SharedKeys.v12801, maskMove62)]⟩,
     ⟨(blockIndex 10), (blockIndex 229), mark10, mark229, template65, [
       (EN.Certificate.SharedKeys.v12817, maskMove62)]⟩,
     ⟨(blockIndex 10), (blockIndex 230), mark10, mark230, template65, [
       (EN.Certificate.SharedKeys.v12770, maskMove64)]⟩,
     ⟨(blockIndex 10), (blockIndex 232), mark10, mark232, template65, [
       (EN.Certificate.SharedKeys.v12805, maskMove64)]⟩,
     ⟨(blockIndex 10), (blockIndex 233), mark10, mark233, template65, [
       (EN.Certificate.SharedKeys.v12811, maskMove62)]⟩,
     ⟨(blockIndex 10), (blockIndex 234), mark10, mark234, template66, [
       (EN.Certificate.SharedKeys.v12893, maskMove66)]⟩,
     ⟨(blockIndex 10), (blockIndex 236), mark10, mark236, template66, [
       (EN.Certificate.SharedKeys.v12934, maskMove66)]⟩,
     ⟨(blockIndex 10), (blockIndex 237), mark10, mark237, template66, [
       (EN.Certificate.SharedKeys.v12848, maskMove66)]⟩,
     ⟨(blockIndex 10), (blockIndex 238), mark10, mark238, template66, [
       (EN.Certificate.SharedKeys.v12959, maskMove66)]⟩,
     ⟨(blockIndex 10), (blockIndex 239), mark10, mark239, template66, [
       (EN.Certificate.SharedKeys.v12953, maskMove66)]⟩,
     ⟨(blockIndex 10), (blockIndex 241), mark10, mark241, template66, [
       (EN.Certificate.SharedKeys.v12940, maskMove66)]⟩,
     ⟨(blockIndex 10), (blockIndex 242), mark10, mark242, template66, [
       (EN.Certificate.SharedKeys.v12946, maskMove66)]⟩,
     ⟨(blockIndex 10), (blockIndex 243), mark10, mark243, template67, [
       (EN.Certificate.SharedKeys.v13478, maskMove68)]⟩,
     ⟨(blockIndex 10), (blockIndex 244), mark10, mark244, template67, [
       (EN.Certificate.SharedKeys.v13532, maskMove68)]⟩,
     ⟨(blockIndex 10), (blockIndex 245), mark10, mark245, template67, [
       (EN.Certificate.SharedKeys.v13572, maskMove68)]⟩] (by checked_rfl)

end Representatives1664

namespace Representatives1696


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0002

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 10), (blockIndex 246), mark10, mark246, template67, [
      (EN.Certificate.SharedKeys.v13591, maskMove68)]⟩,
     ⟨(blockIndex 10), (blockIndex 247), mark10, mark247, template67, [
       (EN.Certificate.SharedKeys.v13584, maskMove68)]⟩,
     ⟨(blockIndex 10), (blockIndex 248), mark10, mark248, template67, [
       (EN.Certificate.SharedKeys.v13496, maskMove69)]⟩,
     ⟨(blockIndex 10), (blockIndex 249), mark10, mark249, template67, [
       (EN.Certificate.SharedKeys.v13598, maskMove68)]⟩,
     ⟨(blockIndex 10), (blockIndex 250), mark10, mark250, template67, [
       (EN.Certificate.SharedKeys.v13543, maskMove69)]⟩,
     ⟨(blockIndex 10), (blockIndex 251), mark10, mark251, template67, [
       (EN.Certificate.SharedKeys.v13577, maskMove69)]⟩,
     ⟨(blockIndex 10), (blockIndex 252), mark10, mark252, template68, [
       (EN.Certificate.SharedKeys.v13681, maskMove70)]⟩,
     ⟨(blockIndex 10), (blockIndex 253), mark10, mark253, template68, [
       (EN.Certificate.SharedKeys.v13735, maskMove70)]⟩,
     ⟨(blockIndex 10), (blockIndex 254), mark10, mark254, template68, [
       (EN.Certificate.SharedKeys.v13775, maskMove70)]⟩,
     ⟨(blockIndex 10), (blockIndex 255), mark10, mark255, template68, [
       (EN.Certificate.SharedKeys.v13648, maskMove70)]⟩,
     ⟨(blockIndex 10), (blockIndex 256), mark10, mark256, template68, [
       (EN.Certificate.SharedKeys.v13794, maskMove70)]⟩,
     ⟨(blockIndex 10), (blockIndex 257), mark10, mark257, template68, [
       (EN.Certificate.SharedKeys.v13787, maskMove70)]⟩,
     ⟨(blockIndex 10), (blockIndex 258), mark10, mark258, template68, [
       (EN.Certificate.SharedKeys.v13699, maskMove71)]⟩,
     ⟨(blockIndex 10), (blockIndex 259), mark10, mark259, template68, [
       (EN.Certificate.SharedKeys.v13801, maskMove70)]⟩,
     ⟨(blockIndex 10), (blockIndex 260), mark10, mark260, template68, [
       (EN.Certificate.SharedKeys.v13746, maskMove71)]⟩,
     ⟨(blockIndex 10), (blockIndex 261), mark10, mark261, template68, [
       (EN.Certificate.SharedKeys.v13780, maskMove71)]⟩,
     ⟨(blockIndex 10), (blockIndex 281), mark10, mark281, template71, [
       (EN.Certificate.SharedKeys.v13983, maskMove76)]⟩,
     ⟨(blockIndex 10), (blockIndex 283), mark10, mark283, template71, [
       (EN.Certificate.SharedKeys.v14010, maskMove76)]⟩,
     ⟨(blockIndex 10), (blockIndex 284), mark10, mark284, template71, [
       (EN.Certificate.SharedKeys.v14016, maskMove76)]⟩,
     ⟨(blockIndex 10), (blockIndex 285), mark10, mark285, template71, [
       (EN.Certificate.SharedKeys.v14023, maskMove76)]⟩,
     ⟨(blockIndex 10), (blockIndex 286), mark10, mark286, template71, [
       (EN.Certificate.SharedKeys.v13872, maskMove76)]⟩,
     ⟨(blockIndex 10), (blockIndex 289), mark10, mark289, template71, [
       (EN.Certificate.SharedKeys.v13918, maskMove76)]⟩,
     ⟨(blockIndex 10), (blockIndex 290), mark10, mark290, template71, [
       (EN.Certificate.SharedKeys.v13950, maskMove76)]⟩,
     ⟨(blockIndex 10), (blockIndex 291), mark10, mark291, template72, [
       (EN.Certificate.SharedKeys.v14259, maskMove78)]⟩,
     ⟨(blockIndex 10), (blockIndex 293), mark10, mark293, template72, [
       (EN.Certificate.SharedKeys.v14286, maskMove78)]⟩,
     ⟨(blockIndex 10), (blockIndex 294), mark10, mark294, template72, [
       (EN.Certificate.SharedKeys.v14087, maskMove78)]⟩,
     ⟨(blockIndex 10), (blockIndex 295), mark10, mark295, template72, [
       (EN.Certificate.SharedKeys.v14292, maskMove78)]⟩,
     ⟨(blockIndex 10), (blockIndex 296), mark10, mark296, template72, [
       (EN.Certificate.SharedKeys.v14299, maskMove78)]⟩,
     ⟨(blockIndex 10), (blockIndex 297), mark10, mark297, template72, [
       (EN.Certificate.SharedKeys.v14148, maskMove78)]⟩,
     ⟨(blockIndex 10), (blockIndex 300), mark10, mark300, template72, [
       (EN.Certificate.SharedKeys.v14194, maskMove78)]⟩,
     ⟨(blockIndex 10), (blockIndex 301), mark10, mark301, template72, [
       (EN.Certificate.SharedKeys.v14226, maskMove78)]⟩,
     ⟨(blockIndex 11), (blockIndex 11), mark11, mark11, template73, [
       (EN.Certificate.SharedKeys.v16158, maskMove80), (EN.Certificate.SharedKeys.v21722,
       maskMove830)]⟩] (by checked_rfl)

end Representatives1696

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives16640


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0011

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0012

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 136), (blockIndex 296), mark136, mark296, template400, [
      (EN.Certificate.SharedKeys.v44282, maskMove618), (EN.Certificate.SharedKeys.v44565,
      maskMove1398)]⟩,
     ⟨(blockIndex 136), (blockIndex 297), mark136, mark297, template400, [
       (EN.Certificate.SharedKeys.v44246, maskMove618), (EN.Certificate.SharedKeys.v44534,
       maskMove1398)]⟩,
     ⟨(blockIndex 136), (blockIndex 300), mark136, mark300, template400, [
       (EN.Certificate.SharedKeys.v44256, maskMove618), (EN.Certificate.SharedKeys.v44543,
       maskMove1398)]⟩,
     ⟨(blockIndex 136), (blockIndex 301), mark136, mark301, template400, [
       (EN.Certificate.SharedKeys.v44263, maskMove618), (EN.Certificate.SharedKeys.v44550,
       maskMove1398)]⟩,
     ⟨(blockIndex 137), (blockIndex 137), mark137, mark137, template382, [
       (EN.Certificate.SharedKeys.v35169, maskMove269), (EN.Certificate.SharedKeys.v43672,
       maskMove1007)]⟩,
     ⟨(blockIndex 137), (blockIndex 138), mark137, mark138, template382, [
       (EN.Certificate.SharedKeys.v35171, maskMove270), (EN.Certificate.SharedKeys.v43673,
       maskMove1008)]⟩,
     ⟨(blockIndex 137), (blockIndex 139), mark137, mark139, template382, [
       (EN.Certificate.SharedKeys.v35172, maskMove269), (EN.Certificate.SharedKeys.v43674,
       maskMove1007)]⟩,
     ⟨(blockIndex 137), (blockIndex 140), mark137, mark140, template382, [
       (EN.Certificate.SharedKeys.v35174, maskMove270), (EN.Certificate.SharedKeys.v43675,
       maskMove1008)]⟩,
     ⟨(blockIndex 137), (blockIndex 141), mark137, mark141, template382, [
       (EN.Certificate.SharedKeys.v35175, maskMove270), (EN.Certificate.SharedKeys.v43676,
       maskMove1008)]⟩,
     ⟨(blockIndex 137), (blockIndex 142), mark137, mark142, template383, [
       (EN.Certificate.SharedKeys.v37929, maskMove272), (EN.Certificate.SharedKeys.v43684,
       maskMove1013)]⟩,
     ⟨(blockIndex 137), (blockIndex 143), mark137, mark143, template383, [
       (EN.Certificate.SharedKeys.v37932, maskMove273), (EN.Certificate.SharedKeys.v43686,
       maskMove1017)]⟩,
     ⟨(blockIndex 137), (blockIndex 144), mark137, mark144, template383, [
       (EN.Certificate.SharedKeys.v37947, maskMove272), (EN.Certificate.SharedKeys.v43690,
       maskMove1013)]⟩,
     ⟨(blockIndex 137), (blockIndex 145), mark137, mark145, template383, [
       (EN.Certificate.SharedKeys.v37940, maskMove272), (EN.Certificate.SharedKeys.v43686,
       maskMove1019)]⟩,
     ⟨(blockIndex 137), (blockIndex 146), mark137, mark146, template383, [
       (EN.Certificate.SharedKeys.v37953, maskMove272), (EN.Certificate.SharedKeys.v43694,
       maskMove1013)]⟩,
     ⟨(blockIndex 137), (blockIndex 147), mark137, mark147, template383, [
       (EN.Certificate.SharedKeys.v37958, maskMove272), (EN.Certificate.SharedKeys.v43697,
       maskMove1013)]⟩,
     ⟨(blockIndex 137), (blockIndex 148), mark137, mark148, template383, [
       (EN.Certificate.SharedKeys.v37959, maskMove272), (EN.Certificate.SharedKeys.v43694,
       maskMove1015)]⟩,
     ⟨(blockIndex 137), (blockIndex 149), mark137, mark149, template383, [
       (EN.Certificate.SharedKeys.v37961, maskMove272), (EN.Certificate.SharedKeys.v43699,
       maskMove1013)]⟩,
     ⟨(blockIndex 137), (blockIndex 150), mark137, mark150, template383, [
       (EN.Certificate.SharedKeys.v37962, maskMove272), (EN.Certificate.SharedKeys.v43695,
       maskMove1021)]⟩,
     ⟨(blockIndex 137), (blockIndex 151), mark137, mark151, template383, [
       (EN.Certificate.SharedKeys.v37964, maskMove272), (EN.Certificate.SharedKeys.v43699,
       maskMove1015)]⟩,
     ⟨(blockIndex 137), (blockIndex 152), mark137, mark152, template384, [
       (EN.Certificate.SharedKeys.v12043, maskMove28)]⟩,
     ⟨(blockIndex 137), (blockIndex 153), mark137, mark153, template385, [
       (EN.Certificate.SharedKeys.v30882, maskMove388), (EN.Certificate.SharedKeys.v38390,
       maskMove1138)]⟩,
     ⟨(blockIndex 137), (blockIndex 154), mark137, mark154, template384, [
       (EN.Certificate.SharedKeys.v12050, maskMove30)]⟩,
     ⟨(blockIndex 137), (blockIndex 155), mark137, mark155, template385, [
       (EN.Certificate.SharedKeys.v30885, maskMove388), (EN.Certificate.SharedKeys.v38392,
       maskMove1139)]⟩,
     ⟨(blockIndex 137), (blockIndex 156), mark137, mark156, template384, [
       (EN.Certificate.SharedKeys.v12073, maskMove28)]⟩,
     ⟨(blockIndex 137), (blockIndex 157), mark137, mark157, template385, [
       (EN.Certificate.SharedKeys.v30868, maskMove388), (EN.Certificate.SharedKeys.v38381,
       maskMove1138)]⟩,
     ⟨(blockIndex 137), (blockIndex 158), mark137, mark158, template384, [
       (EN.Certificate.SharedKeys.v12090, maskMove28)]⟩,
     ⟨(blockIndex 137), (blockIndex 159), mark137, mark159, template385, [
       (EN.Certificate.SharedKeys.v30877, maskMove388), (EN.Certificate.SharedKeys.v38388,
       maskMove1138)]⟩,
     ⟨(blockIndex 137), (blockIndex 160), mark137, mark160, template384, [
       (EN.Certificate.SharedKeys.v12102, maskMove28)]⟩,
     ⟨(blockIndex 137), (blockIndex 161), mark137, mark161, template385, [
       (EN.Certificate.SharedKeys.v30880, maskMove388), (EN.Certificate.SharedKeys.v38393,
       maskMove1138)]⟩,
     ⟨(blockIndex 137), (blockIndex 162), mark137, mark162, template384, [
       (EN.Certificate.SharedKeys.v12115, maskMove28)]⟩,
     ⟨(blockIndex 137), (blockIndex 163), mark137, mark163, template385, [
       (EN.Certificate.SharedKeys.v30883, maskMove388), (EN.Certificate.SharedKeys.v38394,
       maskMove1138)]⟩,
     ⟨(blockIndex 137), (blockIndex 164), mark137, mark164, template385, [
       (EN.Certificate.SharedKeys.v30873, maskMove388), (EN.Certificate.SharedKeys.v38385,
       maskMove1138)]⟩] (by checked_rfl)

end Representatives16640

namespace Representatives16672


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0012

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 137), (blockIndex 165), mark137, mark165, template386, [
      (EN.Certificate.SharedKeys.v43760, maskMove395), (EN.Certificate.SharedKeys.v43939,
      maskMove1142)]⟩,
     ⟨(blockIndex 137), (blockIndex 166), mark137, mark166, template386, [
       (EN.Certificate.SharedKeys.v43761, maskMove399), (EN.Certificate.SharedKeys.v43940,
       maskMove1143)]⟩,
     ⟨(blockIndex 137), (blockIndex 167), mark137, mark167, template386, [
       (EN.Certificate.SharedKeys.v43754, maskMove395), (EN.Certificate.SharedKeys.v43947,
       maskMove1142)]⟩,
     ⟨(blockIndex 137), (blockIndex 168), mark137, mark168, template386, [
       (EN.Certificate.SharedKeys.v43754, maskMove396), (EN.Certificate.SharedKeys.v43929,
       maskMove1142)]⟩,
     ⟨(blockIndex 137), (blockIndex 169), mark137, mark169, template386, [
       (EN.Certificate.SharedKeys.v43768, maskMove395), (EN.Certificate.SharedKeys.v43969,
       maskMove1142)]⟩,
     ⟨(blockIndex 137), (blockIndex 170), mark137, mark170, template386, [
       (EN.Certificate.SharedKeys.v43770, maskMove395), (EN.Certificate.SharedKeys.v43970,
       maskMove1142)]⟩,
     ⟨(blockIndex 137), (blockIndex 171), mark137, mark171, template386, [
       (EN.Certificate.SharedKeys.v43772, maskMove395), (EN.Certificate.SharedKeys.v43971,
       maskMove1142)]⟩,
     ⟨(blockIndex 137), (blockIndex 172), mark137, mark172, template386, [
       (EN.Certificate.SharedKeys.v43765, maskMove395), (EN.Certificate.SharedKeys.v43958,
       maskMove1142)]⟩,
     ⟨(blockIndex 137), (blockIndex 173), mark137, mark173, template387, [
       (EN.Certificate.SharedKeys.v32429, maskMove408), (EN.Certificate.SharedKeys.v40925,
       maskMove1146)]⟩,
     ⟨(blockIndex 137), (blockIndex 174), mark137, mark174, template387, [
       (EN.Certificate.SharedKeys.v32435, maskMove408), (EN.Certificate.SharedKeys.v40935,
       maskMove1147)]⟩,
     ⟨(blockIndex 137), (blockIndex 175), mark137, mark175, template387, [
       (EN.Certificate.SharedKeys.v32431, maskMove408), (EN.Certificate.SharedKeys.v40937,
       maskMove1146)]⟩,
     ⟨(blockIndex 137), (blockIndex 176), mark137, mark176, template387, [
       (EN.Certificate.SharedKeys.v32419, maskMove408), (EN.Certificate.SharedKeys.v40915,
       maskMove1147)]⟩,
     ⟨(blockIndex 137), (blockIndex 177), mark137, mark177, template387, [
       (EN.Certificate.SharedKeys.v32427, maskMove408), (EN.Certificate.SharedKeys.v40933,
       maskMove1147)]⟩,
     ⟨(blockIndex 137), (blockIndex 178), mark137, mark178, template387, [
       (EN.Certificate.SharedKeys.v32430, maskMove408), (EN.Certificate.SharedKeys.v40925,
       maskMove1147)]⟩,
     ⟨(blockIndex 137), (blockIndex 179), mark137, mark179, template387, [
       (EN.Certificate.SharedKeys.v32433, maskMove408), (EN.Certificate.SharedKeys.v40936,
       maskMove1147)]⟩,
     ⟨(blockIndex 137), (blockIndex 180), mark137, mark180, template387, [
       (EN.Certificate.SharedKeys.v32432, maskMove408), (EN.Certificate.SharedKeys.v40937,
       maskMove1147)]⟩,
     ⟨(blockIndex 137), (blockIndex 181), mark137, mark181, template388, [
       (EN.Certificate.SharedKeys.v43879, maskMove412), (EN.Certificate.SharedKeys.v44194,
       maskMove1150)]⟩,
     ⟨(blockIndex 137), (blockIndex 182), mark137, mark182, template388, [
       (EN.Certificate.SharedKeys.v43887, maskMove412), (EN.Certificate.SharedKeys.v44204,
       maskMove1150)]⟩,
     ⟨(blockIndex 137), (blockIndex 183), mark137, mark183, template388, [
       (EN.Certificate.SharedKeys.v43894, maskMove412), (EN.Certificate.SharedKeys.v44212,
       maskMove1150)]⟩,
     ⟨(blockIndex 137), (blockIndex 184), mark137, mark184, template388, [
       (EN.Certificate.SharedKeys.v43870, maskMove412), (EN.Certificate.SharedKeys.v44183,
       maskMove1150)]⟩,
     ⟨(blockIndex 137), (blockIndex 185), mark137, mark185, template388, [
       (EN.Certificate.SharedKeys.v43909, maskMove412), (EN.Certificate.SharedKeys.v44218,
       maskMove1151)]⟩,
     ⟨(blockIndex 137), (blockIndex 186), mark137, mark186, template388, [
       (EN.Certificate.SharedKeys.v43912, maskMove412), (EN.Certificate.SharedKeys.v44222,
       maskMove1150)]⟩,
     ⟨(blockIndex 137), (blockIndex 187), mark137, mark187, template388, [
       (EN.Certificate.SharedKeys.v43900, maskMove412), (EN.Certificate.SharedKeys.v44194,
       maskMove1151)]⟩,
     ⟨(blockIndex 137), (blockIndex 188), mark137, mark188, template388, [
       (EN.Certificate.SharedKeys.v43914, maskMove412), (EN.Certificate.SharedKeys.v44224,
       maskMove1151)]⟩,
     ⟨(blockIndex 137), (blockIndex 189), mark137, mark189, template388, [
       (EN.Certificate.SharedKeys.v43905, maskMove412), (EN.Certificate.SharedKeys.v44212,
       maskMove1151)]⟩,
     ⟨(blockIndex 137), (blockIndex 190), mark137, mark190, template389, [
       (EN.Certificate.SharedKeys.v32461, maskMove443), (EN.Certificate.SharedKeys.v40943,
       maskMove1190)]⟩,
     ⟨(blockIndex 137), (blockIndex 191), mark137, mark191, template389, [
       (EN.Certificate.SharedKeys.v32441, maskMove443), (EN.Certificate.SharedKeys.v40930,
       maskMove1189)]⟩,
     ⟨(blockIndex 137), (blockIndex 192), mark137, mark192, template389, [
       (EN.Certificate.SharedKeys.v32452, maskMove443), (EN.Certificate.SharedKeys.v40951,
       maskMove1190)]⟩,
     ⟨(blockIndex 137), (blockIndex 193), mark137, mark193, template389, [
       (EN.Certificate.SharedKeys.v32424, maskMove443), (EN.Certificate.SharedKeys.v40918,
       maskMove1190)]⟩,
     ⟨(blockIndex 137), (blockIndex 194), mark137, mark194, template389, [
       (EN.Certificate.SharedKeys.v32459, maskMove443), (EN.Certificate.SharedKeys.v40948,
       maskMove1190)]⟩,
     ⟨(blockIndex 137), (blockIndex 195), mark137, mark195, template389, [
       (EN.Certificate.SharedKeys.v32433, maskMove443), (EN.Certificate.SharedKeys.v40936,
       maskMove1190)]⟩,
     ⟨(blockIndex 137), (blockIndex 196), mark137, mark196, template389, [
       (EN.Certificate.SharedKeys.v32447, maskMove443), (EN.Certificate.SharedKeys.v40928,
       maskMove1190)]⟩] (by checked_rfl)

end Representatives16672

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives16704


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0012

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 137), (blockIndex 197), mark137, mark197, template389, [
      (EN.Certificate.SharedKeys.v32456, maskMove443), (EN.Certificate.SharedKeys.v40950,
      maskMove1190)]⟩,
     ⟨(blockIndex 137), (blockIndex 198), mark137, mark198, template390, [
       (EN.Certificate.SharedKeys.v43888, maskMove446), (EN.Certificate.SharedKeys.v44207,
       maskMove1193)]⟩,
     ⟨(blockIndex 137), (blockIndex 199), mark137, mark199, template390, [
       (EN.Certificate.SharedKeys.v43880, maskMove446), (EN.Certificate.SharedKeys.v44197,
       maskMove1193)]⟩,
     ⟨(blockIndex 137), (blockIndex 200), mark137, mark200, template390, [
       (EN.Certificate.SharedKeys.v43895, maskMove446), (EN.Certificate.SharedKeys.v44215,
       maskMove1193)]⟩,
     ⟨(blockIndex 137), (blockIndex 201), mark137, mark201, template390, [
       (EN.Certificate.SharedKeys.v43871, maskMove446), (EN.Certificate.SharedKeys.v44185,
       maskMove1194)]⟩,
     ⟨(blockIndex 137), (blockIndex 202), mark137, mark202, template390, [
       (EN.Certificate.SharedKeys.v43910, maskMove446), (EN.Certificate.SharedKeys.v44220,
       maskMove1194)]⟩,
     ⟨(blockIndex 137), (blockIndex 203), mark137, mark203, template390, [
       (EN.Certificate.SharedKeys.v43917, maskMove446), (EN.Certificate.SharedKeys.v44227,
       maskMove1194)]⟩,
     ⟨(blockIndex 137), (blockIndex 204), mark137, mark204, template390, [
       (EN.Certificate.SharedKeys.v43914, maskMove446), (EN.Certificate.SharedKeys.v44224,
       maskMove1194)]⟩,
     ⟨(blockIndex 137), (blockIndex 205), mark137, mark205, template390, [
       (EN.Certificate.SharedKeys.v43901, maskMove446), (EN.Certificate.SharedKeys.v44196,
       maskMove1194)]⟩,
     ⟨(blockIndex 137), (blockIndex 206), mark137, mark206, template390, [
       (EN.Certificate.SharedKeys.v43906, maskMove446), (EN.Certificate.SharedKeys.v44214,
       maskMove1194)]⟩,
     ⟨(blockIndex 137), (blockIndex 207), mark137, mark207, template391, [
       (EN.Certificate.SharedKeys.v35481, maskMove449), (EN.Certificate.SharedKeys.v41523,
       maskMove1197)]⟩,
     ⟨(blockIndex 137), (blockIndex 208), mark137, mark208, template391, [
       (EN.Certificate.SharedKeys.v35484, maskMove449), (EN.Certificate.SharedKeys.v41525,
       maskMove1198)]⟩,
     ⟨(blockIndex 137), (blockIndex 209), mark137, mark209, template391, [
       (EN.Certificate.SharedKeys.v35485, maskMove449), (EN.Certificate.SharedKeys.v41535,
       maskMove1197)]⟩,
     ⟨(blockIndex 137), (blockIndex 210), mark137, mark210, template391, [
       (EN.Certificate.SharedKeys.v35475, maskMove449), (EN.Certificate.SharedKeys.v41495,
       maskMove1197)]⟩,
     ⟨(blockIndex 137), (blockIndex 211), mark137, mark211, template391, [
       (EN.Certificate.SharedKeys.v35479, maskMove449), (EN.Certificate.SharedKeys.v41530,
       maskMove1197)]⟩,
     ⟨(blockIndex 137), (blockIndex 212), mark137, mark212, template391, [
       (EN.Certificate.SharedKeys.v35481, maskMove452), (EN.Certificate.SharedKeys.v41514,
       maskMove1197)]⟩,
     ⟨(blockIndex 137), (blockIndex 213), mark137, mark213, template391, [
       (EN.Certificate.SharedKeys.v35482, maskMove449), (EN.Certificate.SharedKeys.v41531,
       maskMove1197)]⟩,
     ⟨(blockIndex 137), (blockIndex 214), mark137, mark214, template391, [
       (EN.Certificate.SharedKeys.v35484, maskMove452), (EN.Certificate.SharedKeys.v41517,
       maskMove1198)]⟩,
     ⟨(blockIndex 137), (blockIndex 215), mark137, mark215, template391, [
       (EN.Certificate.SharedKeys.v35485, maskMove452), (EN.Certificate.SharedKeys.v41534,
       maskMove1197)]⟩,
     ⟨(blockIndex 137), (blockIndex 216), mark137, mark216, template392, [
       (EN.Certificate.SharedKeys.v44161, maskMove456), (EN.Certificate.SharedKeys.v44272,
       maskMove1207)]⟩,
     ⟨(blockIndex 137), (blockIndex 217), mark137, mark217, template392, [
       (EN.Certificate.SharedKeys.v44162, maskMove458), (EN.Certificate.SharedKeys.v44274,
       maskMove1208)]⟩,
     ⟨(blockIndex 137), (blockIndex 218), mark137, mark218, template392, [
       (EN.Certificate.SharedKeys.v44167, maskMove456), (EN.Certificate.SharedKeys.v44279,
       maskMove1207)]⟩,
     ⟨(blockIndex 137), (blockIndex 219), mark137, mark219, template392, [
       (EN.Certificate.SharedKeys.v44152, maskMove456), (EN.Certificate.SharedKeys.v44237,
       maskMove1207)]⟩,
     ⟨(blockIndex 137), (blockIndex 220), mark137, mark220, template392, [
       (EN.Certificate.SharedKeys.v44170, maskMove456), (EN.Certificate.SharedKeys.v44283,
       maskMove1207)]⟩,
     ⟨(blockIndex 137), (blockIndex 221), mark137, mark221, template392, [
       (EN.Certificate.SharedKeys.v44172, maskMove456), (EN.Certificate.SharedKeys.v44290,
       maskMove1207)]⟩,
     ⟨(blockIndex 137), (blockIndex 222), mark137, mark222, template392, [
       (EN.Certificate.SharedKeys.v44161, maskMove460), (EN.Certificate.SharedKeys.v44248,
       maskMove1207)]⟩,
     ⟨(blockIndex 137), (blockIndex 223), mark137, mark223, template392, [
       (EN.Certificate.SharedKeys.v44174, maskMove456), (EN.Certificate.SharedKeys.v44291,
       maskMove1207)]⟩,
     ⟨(blockIndex 137), (blockIndex 224), mark137, mark224, template392, [
       (EN.Certificate.SharedKeys.v44162, maskMove462), (EN.Certificate.SharedKeys.v44250,
       maskMove1208)]⟩,
     ⟨(blockIndex 137), (blockIndex 225), mark137, mark225, template392, [
       (EN.Certificate.SharedKeys.v44167, maskMove460), (EN.Certificate.SharedKeys.v44265,
       maskMove1207)]⟩,
     ⟨(blockIndex 137), (blockIndex 226), mark137, mark226, template393, [
       (EN.Certificate.SharedKeys.v38360, maskMove556), (EN.Certificate.SharedKeys.v44300,
       maskMove1319)]⟩,
     ⟨(blockIndex 137), (blockIndex 227), mark137, mark227, template393, [
       (EN.Certificate.SharedKeys.v38362, maskMove556), (EN.Certificate.SharedKeys.v44301,
       maskMove1321)]⟩,
     ⟨(blockIndex 137), (blockIndex 228), mark137, mark228, template393, [
       (EN.Certificate.SharedKeys.v38357, maskMove556), (EN.Certificate.SharedKeys.v44306,
       maskMove1319)]⟩] (by checked_rfl)

end Representatives16704

namespace Representatives16736


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0012

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 137), (blockIndex 229), mark137, mark229, template393, [
      (EN.Certificate.SharedKeys.v38359, maskMove556), (EN.Certificate.SharedKeys.v44309,
      maskMove1323)]⟩,
     ⟨(blockIndex 137), (blockIndex 230), mark137, mark230, template393, [
       (EN.Certificate.SharedKeys.v38353, maskMove556), (EN.Certificate.SharedKeys.v44311,
       maskMove1319)]⟩,
     ⟨(blockIndex 137), (blockIndex 231), mark137, mark231, template393, [
       (EN.Certificate.SharedKeys.v38354, maskMove556), (EN.Certificate.SharedKeys.v44312,
       maskMove1319)]⟩,
     ⟨(blockIndex 137), (blockIndex 232), mark137, mark232, template393, [
       (EN.Certificate.SharedKeys.v38356, maskMove556), (EN.Certificate.SharedKeys.v44300,
       maskMove1323)]⟩,
     ⟨(blockIndex 137), (blockIndex 233), mark137, mark233, template393, [
       (EN.Certificate.SharedKeys.v38358, maskMove556), (EN.Certificate.SharedKeys.v44306,
       maskMove1323)]⟩,
     ⟨(blockIndex 137), (blockIndex 234), mark137, mark234, template394, [
       (EN.Certificate.SharedKeys.v43935, maskMove566), (EN.Certificate.SharedKeys.v44325,
       maskMove1327)]⟩,
     ⟨(blockIndex 137), (blockIndex 235), mark137, mark235, template394, [
       (EN.Certificate.SharedKeys.v43936, maskMove567), (EN.Certificate.SharedKeys.v44326,
       maskMove1329)]⟩,
     ⟨(blockIndex 137), (blockIndex 236), mark137, mark236, template394, [
       (EN.Certificate.SharedKeys.v43944, maskMove566), (EN.Certificate.SharedKeys.v44331,
       maskMove1327)]⟩,
     ⟨(blockIndex 137), (blockIndex 237), mark137, mark237, template394, [
       (EN.Certificate.SharedKeys.v43926, maskMove566), (EN.Certificate.SharedKeys.v44318,
       maskMove1327)]⟩,
     ⟨(blockIndex 137), (blockIndex 238), mark137, mark238, template394, [
       (EN.Certificate.SharedKeys.v43962, maskMove566), (EN.Certificate.SharedKeys.v44334,
       maskMove1331)]⟩,
     ⟨(blockIndex 137), (blockIndex 239), mark137, mark239, template394, [
       (EN.Certificate.SharedKeys.v43959, maskMove566), (EN.Certificate.SharedKeys.v44336,
       maskMove1327)]⟩,
     ⟨(blockIndex 137), (blockIndex 240), mark137, mark240, template394, [
       (EN.Certificate.SharedKeys.v43960, maskMove566), (EN.Certificate.SharedKeys.v44337,
       maskMove1327)]⟩,
     ⟨(blockIndex 137), (blockIndex 241), mark137, mark241, template394, [
       (EN.Certificate.SharedKeys.v43950, maskMove566), (EN.Certificate.SharedKeys.v44325,
       maskMove1331)]⟩,
     ⟨(blockIndex 137), (blockIndex 242), mark137, mark242, template394, [
       (EN.Certificate.SharedKeys.v43955, maskMove566), (EN.Certificate.SharedKeys.v44331,
       maskMove1331)]⟩,
     ⟨(blockIndex 137), (blockIndex 243), mark137, mark243, template395, [
       (EN.Certificate.SharedKeys.v40913, maskMove572), (EN.Certificate.SharedKeys.v44373,
       maskMove1335)]⟩,
     ⟨(blockIndex 137), (blockIndex 244), mark137, mark244, template395, [
       (EN.Certificate.SharedKeys.v40919, maskMove572), (EN.Certificate.SharedKeys.v44379,
       maskMove1335)]⟩,
     ⟨(blockIndex 137), (blockIndex 245), mark137, mark245, template395, [
       (EN.Certificate.SharedKeys.v40921, maskMove572), (EN.Certificate.SharedKeys.v44384,
       maskMove1335)]⟩,
     ⟨(blockIndex 137), (blockIndex 246), mark137, mark246, template395, [
       (EN.Certificate.SharedKeys.v40912, maskMove573), (EN.Certificate.SharedKeys.v44388,
       maskMove1335)]⟩,
     ⟨(blockIndex 137), (blockIndex 247), mark137, mark247, template395, [
       (EN.Certificate.SharedKeys.v40911, maskMove572), (EN.Certificate.SharedKeys.v44391,
       maskMove1335)]⟩,
     ⟨(blockIndex 137), (blockIndex 248), mark137, mark248, template395, [
       (EN.Certificate.SharedKeys.v40914, maskMove572), (EN.Certificate.SharedKeys.v44346,
       maskMove1335)]⟩,
     ⟨(blockIndex 137), (blockIndex 249), mark137, mark249, template395, [
       (EN.Certificate.SharedKeys.v40916, maskMove572), (EN.Certificate.SharedKeys.v44393,
       maskMove1335)]⟩,
     ⟨(blockIndex 137), (blockIndex 250), mark137, mark250, template395, [
       (EN.Certificate.SharedKeys.v40917, maskMove572), (EN.Certificate.SharedKeys.v44356,
       maskMove1335)]⟩,
     ⟨(blockIndex 137), (blockIndex 251), mark137, mark251, template395, [
       (EN.Certificate.SharedKeys.v40922, maskMove572), (EN.Certificate.SharedKeys.v44366,
       maskMove1335)]⟩,
     ⟨(blockIndex 137), (blockIndex 252), mark137, mark252, template396, [
       (EN.Certificate.SharedKeys.v44192, maskMove576), (EN.Certificate.SharedKeys.v44445,
       maskMove1341)]⟩,
     ⟨(blockIndex 137), (blockIndex 253), mark137, mark253, template396, [
       (EN.Certificate.SharedKeys.v44202, maskMove576), (EN.Certificate.SharedKeys.v44451,
       maskMove1341)]⟩,
     ⟨(blockIndex 137), (blockIndex 254), mark137, mark254, template396, [
       (EN.Certificate.SharedKeys.v44210, maskMove576), (EN.Certificate.SharedKeys.v44456,
       maskMove1341)]⟩,
     ⟨(blockIndex 137), (blockIndex 255), mark137, mark255, template396, [
       (EN.Certificate.SharedKeys.v44182, maskMove576), (EN.Certificate.SharedKeys.v44408,
       maskMove1341)]⟩,
     ⟨(blockIndex 137), (blockIndex 256), mark137, mark256, template396, [
       (EN.Certificate.SharedKeys.v44217, maskMove576), (EN.Certificate.SharedKeys.v44460,
       maskMove1341)]⟩,
     ⟨(blockIndex 137), (blockIndex 257), mark137, mark257, template396, [
       (EN.Certificate.SharedKeys.v44216, maskMove576), (EN.Certificate.SharedKeys.v44463,
       maskMove1341)]⟩,
     ⟨(blockIndex 137), (blockIndex 258), mark137, mark258, template396, [
       (EN.Certificate.SharedKeys.v44193, maskMove577), (EN.Certificate.SharedKeys.v44418,
       maskMove1341)]⟩,
     ⟨(blockIndex 137), (blockIndex 259), mark137, mark259, template396, [
       (EN.Certificate.SharedKeys.v44219, maskMove576), (EN.Certificate.SharedKeys.v44465,
       maskMove1341)]⟩,
     ⟨(blockIndex 137), (blockIndex 260), mark137, mark260, template396, [
       (EN.Certificate.SharedKeys.v44203, maskMove577), (EN.Certificate.SharedKeys.v44428,
       maskMove1341)]⟩] (by checked_rfl)

end Representatives16736

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives16768


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0012

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 137), (blockIndex 261), mark137, mark261, template396, [
      (EN.Certificate.SharedKeys.v44211, maskMove577), (EN.Certificate.SharedKeys.v44438,
      maskMove1341)]⟩,
     ⟨(blockIndex 137), (blockIndex 262), mark137, mark262, template397, [
       (EN.Certificate.SharedKeys.v40939, maskMove607), (EN.Certificate.SharedKeys.v44380,
       maskMove1378)]⟩,
     ⟨(blockIndex 137), (blockIndex 263), mark137, mark263, template397, [
       (EN.Certificate.SharedKeys.v40926, maskMove606), (EN.Certificate.SharedKeys.v44374,
       maskMove1378)]⟩,
     ⟨(blockIndex 137), (blockIndex 264), mark137, mark264, template397, [
       (EN.Certificate.SharedKeys.v40941, maskMove606), (EN.Certificate.SharedKeys.v44385,
       maskMove1378)]⟩,
     ⟨(blockIndex 137), (blockIndex 265), mark137, mark265, template397, [
       (EN.Certificate.SharedKeys.v40916, maskMove607), (EN.Certificate.SharedKeys.v44389,
       maskMove1378)]⟩,
     ⟨(blockIndex 137), (blockIndex 266), mark137, mark266, template397, [
       (EN.Certificate.SharedKeys.v40938, maskMove607), (EN.Certificate.SharedKeys.v44396,
       maskMove1378)]⟩,
     ⟨(blockIndex 137), (blockIndex 267), mark137, mark267, template397, [
       (EN.Certificate.SharedKeys.v40916, maskMove606), (EN.Certificate.SharedKeys.v44393,
       maskMove1378)]⟩,
     ⟨(blockIndex 137), (blockIndex 268), mark137, mark268, template397, [
       (EN.Certificate.SharedKeys.v40926, maskMove607), (EN.Certificate.SharedKeys.v44347,
       maskMove1378)]⟩,
     ⟨(blockIndex 137), (blockIndex 269), mark137, mark269, template397, [
       (EN.Certificate.SharedKeys.v40939, maskMove606), (EN.Certificate.SharedKeys.v44358,
       maskMove1378)]⟩,
     ⟨(blockIndex 137), (blockIndex 270), mark137, mark270, template397, [
       (EN.Certificate.SharedKeys.v40941, maskMove607), (EN.Certificate.SharedKeys.v44367,
       maskMove1378)]⟩,
     ⟨(blockIndex 137), (blockIndex 271), mark137, mark271, template398, [
       (EN.Certificate.SharedKeys.v44205, maskMove609), (EN.Certificate.SharedKeys.v44452,
       maskMove1384)]⟩,
     ⟨(blockIndex 137), (blockIndex 272), mark137, mark272, template398, [
       (EN.Certificate.SharedKeys.v44195, maskMove609), (EN.Certificate.SharedKeys.v44446,
       maskMove1384)]⟩,
     ⟨(blockIndex 137), (blockIndex 273), mark137, mark273, template398, [
       (EN.Certificate.SharedKeys.v44213, maskMove609), (EN.Certificate.SharedKeys.v44457,
       maskMove1384)]⟩,
     ⟨(blockIndex 137), (blockIndex 274), mark137, mark274, template398, [
       (EN.Certificate.SharedKeys.v44184, maskMove609), (EN.Certificate.SharedKeys.v44409,
       maskMove1384)]⟩,
     ⟨(blockIndex 137), (blockIndex 275), mark137, mark275, template398, [
       (EN.Certificate.SharedKeys.v44219, maskMove610), (EN.Certificate.SharedKeys.v44461,
       maskMove1384)]⟩,
     ⟨(blockIndex 137), (blockIndex 276), mark137, mark276, template398, [
       (EN.Certificate.SharedKeys.v44225, maskMove609), (EN.Certificate.SharedKeys.v44468,
       maskMove1384)]⟩,
     ⟨(blockIndex 137), (blockIndex 277), mark137, mark277, template398, [
       (EN.Certificate.SharedKeys.v44219, maskMove609), (EN.Certificate.SharedKeys.v44465,
       maskMove1384)]⟩,
     ⟨(blockIndex 137), (blockIndex 278), mark137, mark278, template398, [
       (EN.Certificate.SharedKeys.v44195, maskMove610), (EN.Certificate.SharedKeys.v44419,
       maskMove1384)]⟩,
     ⟨(blockIndex 137), (blockIndex 279), mark137, mark279, template398, [
       (EN.Certificate.SharedKeys.v44205, maskMove610), (EN.Certificate.SharedKeys.v44430,
       maskMove1384)]⟩,
     ⟨(blockIndex 137), (blockIndex 280), mark137, mark280, template398, [
       (EN.Certificate.SharedKeys.v44213, maskMove610), (EN.Certificate.SharedKeys.v44439,
       maskMove1384)]⟩,
     ⟨(blockIndex 137), (blockIndex 281), mark137, mark281, template399, [
       (EN.Certificate.SharedKeys.v41502, maskMove612), (EN.Certificate.SharedKeys.v44502,
       maskMove1390)]⟩,
     ⟨(blockIndex 137), (blockIndex 282), mark137, mark282, template399, [
       (EN.Certificate.SharedKeys.v41506, maskMove612), (EN.Certificate.SharedKeys.v44503,
       maskMove1392)]⟩,
     ⟨(blockIndex 137), (blockIndex 283), mark137, mark283, template399, [
       (EN.Certificate.SharedKeys.v41511, maskMove612), (EN.Certificate.SharedKeys.v44507,
       maskMove1390)]⟩,
     ⟨(blockIndex 137), (blockIndex 284), mark137, mark284, template399, [
       (EN.Certificate.SharedKeys.v41492, maskMove612), (EN.Certificate.SharedKeys.v44510,
       maskMove1390)]⟩,
     ⟨(blockIndex 137), (blockIndex 285), mark137, mark285, template399, [
       (EN.Certificate.SharedKeys.v41500, maskMove612), (EN.Certificate.SharedKeys.v44512,
       maskMove1390)]⟩,
     ⟨(blockIndex 137), (blockIndex 286), mark137, mark286, template399, [
       (EN.Certificate.SharedKeys.v41501, maskMove612), (EN.Certificate.SharedKeys.v44480,
       maskMove1390)]⟩,
     ⟨(blockIndex 137), (blockIndex 287), mark137, mark287, template399, [
       (EN.Certificate.SharedKeys.v41504, maskMove612), (EN.Certificate.SharedKeys.v44514,
       maskMove1390)]⟩,
     ⟨(blockIndex 137), (blockIndex 288), mark137, mark288, template399, [
       (EN.Certificate.SharedKeys.v41505, maskMove612), (EN.Certificate.SharedKeys.v44481,
       maskMove1392)]⟩,
     ⟨(blockIndex 137), (blockIndex 289), mark137, mark289, template399, [
       (EN.Certificate.SharedKeys.v41508, maskMove612), (EN.Certificate.SharedKeys.v44489,
       maskMove1390)]⟩,
     ⟨(blockIndex 137), (blockIndex 290), mark137, mark290, template399, [
       (EN.Certificate.SharedKeys.v41510, maskMove612), (EN.Certificate.SharedKeys.v44496,
       maskMove1390)]⟩,
     ⟨(blockIndex 137), (blockIndex 291), mark137, mark291, template400, [
       (EN.Certificate.SharedKeys.v44271, maskMove618), (EN.Certificate.SharedKeys.v44557,
       maskMove1398)]⟩,
     ⟨(blockIndex 137), (blockIndex 292), mark137, mark292, template400, [
       (EN.Certificate.SharedKeys.v44273, maskMove619), (EN.Certificate.SharedKeys.v44558,
       maskMove1400)]⟩] (by checked_rfl)

end Representatives16768

namespace Representatives16800


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0011

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0012

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 137), (blockIndex 293), mark137, mark293, template400, [
      (EN.Certificate.SharedKeys.v44278, maskMove618), (EN.Certificate.SharedKeys.v44562,
      maskMove1398)]⟩,
     ⟨(blockIndex 137), (blockIndex 294), mark137, mark294, template400, [
       (EN.Certificate.SharedKeys.v44236, maskMove618), (EN.Certificate.SharedKeys.v44525,
       maskMove1398)]⟩,
     ⟨(blockIndex 137), (blockIndex 295), mark137, mark295, template400, [
       (EN.Certificate.SharedKeys.v44282, maskMove618), (EN.Certificate.SharedKeys.v44565,
       maskMove1398)]⟩,
     ⟨(blockIndex 137), (blockIndex 296), mark137, mark296, template400, [
       (EN.Certificate.SharedKeys.v44285, maskMove618), (EN.Certificate.SharedKeys.v44567,
       maskMove1398)]⟩,
     ⟨(blockIndex 137), (blockIndex 297), mark137, mark297, template400, [
       (EN.Certificate.SharedKeys.v44247, maskMove618), (EN.Certificate.SharedKeys.v44535,
       maskMove1398)]⟩,
     ⟨(blockIndex 137), (blockIndex 298), mark137, mark298, template400, [
       (EN.Certificate.SharedKeys.v44287, maskMove618), (EN.Certificate.SharedKeys.v44569,
       maskMove1398)]⟩,
     ⟨(blockIndex 137), (blockIndex 299), mark137, mark299, template400, [
       (EN.Certificate.SharedKeys.v44249, maskMove619), (EN.Certificate.SharedKeys.v44536,
       maskMove1400)]⟩,
     ⟨(blockIndex 137), (blockIndex 300), mark137, mark300, template400, [
       (EN.Certificate.SharedKeys.v44257, maskMove618), (EN.Certificate.SharedKeys.v44544,
       maskMove1398)]⟩,
     ⟨(blockIndex 137), (blockIndex 301), mark137, mark301, template400, [
       (EN.Certificate.SharedKeys.v44264, maskMove618), (EN.Certificate.SharedKeys.v44551,
       maskMove1398)]⟩,
     ⟨(blockIndex 138), (blockIndex 138), mark138, mark138, template382, [
       (EN.Certificate.SharedKeys.v35184, maskMove269), (EN.Certificate.SharedKeys.v43673,
       maskMove1012)]⟩,
     ⟨(blockIndex 138), (blockIndex 140), mark138, mark140, template382, [
       (EN.Certificate.SharedKeys.v35186, maskMove269), (EN.Certificate.SharedKeys.v43675,
       maskMove1011)]⟩,
     ⟨(blockIndex 138), (blockIndex 141), mark138, mark141, template382, [
       (EN.Certificate.SharedKeys.v35188, maskMove269), (EN.Certificate.SharedKeys.v43677,
       maskMove1009)]⟩,
     ⟨(blockIndex 138), (blockIndex 142), mark138, mark142, template383, [
       (EN.Certificate.SharedKeys.v37931, maskMove272), (EN.Certificate.SharedKeys.v43684,
       maskMove1014)]⟩,
     ⟨(blockIndex 138), (blockIndex 143), mark138, mark143, template383, [
       (EN.Certificate.SharedKeys.v37934, maskMove273), (EN.Certificate.SharedKeys.v43686,
       maskMove1018)]⟩,
     ⟨(blockIndex 138), (blockIndex 144), mark138, mark144, template383, [
       (EN.Certificate.SharedKeys.v37949, maskMove272), (EN.Certificate.SharedKeys.v43690,
       maskMove1014)]⟩,
     ⟨(blockIndex 138), (blockIndex 145), mark138, mark145, template383, [
       (EN.Certificate.SharedKeys.v37942, maskMove272), (EN.Certificate.SharedKeys.v43686,
       maskMove1020)]⟩,
     ⟨(blockIndex 138), (blockIndex 146), mark138, mark146, template383, [
       (EN.Certificate.SharedKeys.v37955, maskMove272), (EN.Certificate.SharedKeys.v43694,
       maskMove1014)]⟩,
     ⟨(blockIndex 138), (blockIndex 147), mark138, mark147, template383, [
       (EN.Certificate.SharedKeys.v37960, maskMove272), (EN.Certificate.SharedKeys.v43698,
       maskMove1013)]⟩,
     ⟨(blockIndex 138), (blockIndex 148), mark138, mark148, template383, [
       (EN.Certificate.SharedKeys.v37967, maskMove272), (EN.Certificate.SharedKeys.v43694,
       maskMove1016)]⟩,
     ⟨(blockIndex 138), (blockIndex 149), mark138, mark149, template383, [
       (EN.Certificate.SharedKeys.v37963, maskMove273), (EN.Certificate.SharedKeys.v43700,
       maskMove1014)]⟩,
     ⟨(blockIndex 138), (blockIndex 150), mark138, mark150, template383, [
       (EN.Certificate.SharedKeys.v37969, maskMove273), (EN.Certificate.SharedKeys.v43695,
       maskMove1022)]⟩,
     ⟨(blockIndex 138), (blockIndex 151), mark138, mark151, template383, [
       (EN.Certificate.SharedKeys.v37974, maskMove272), (EN.Certificate.SharedKeys.v43700,
       maskMove1016)]⟩,
     ⟨(blockIndex 138), (blockIndex 152), mark138, mark152, template384, [
       (EN.Certificate.SharedKeys.v12043, maskMove29)]⟩,
     ⟨(blockIndex 138), (blockIndex 153), mark138, mark153, template385, [
       (EN.Certificate.SharedKeys.v30882, maskMove389), (EN.Certificate.SharedKeys.v38360,
       maskMove1138)]⟩,
     ⟨(blockIndex 138), (blockIndex 154), mark138, mark154, template384, [
       (EN.Certificate.SharedKeys.v12050, maskMove31)]⟩,
     ⟨(blockIndex 138), (blockIndex 155), mark138, mark155, template385, [
       (EN.Certificate.SharedKeys.v30885, maskMove389), (EN.Certificate.SharedKeys.v38362,
       maskMove1138)]⟩,
     ⟨(blockIndex 138), (blockIndex 156), mark138, mark156, template384, [
       (EN.Certificate.SharedKeys.v12073, maskMove29)]⟩,
     ⟨(blockIndex 138), (blockIndex 157), mark138, mark157, template385, [
       (EN.Certificate.SharedKeys.v30868, maskMove389), (EN.Certificate.SharedKeys.v38357,
       maskMove1138)]⟩,
     ⟨(blockIndex 138), (blockIndex 158), mark138, mark158, template384, [
       (EN.Certificate.SharedKeys.v12090, maskMove29)]⟩,
     ⟨(blockIndex 138), (blockIndex 159), mark138, mark159, template385, [
       (EN.Certificate.SharedKeys.v30877, maskMove389), (EN.Certificate.SharedKeys.v38359,
       maskMove1138)]⟩,
     ⟨(blockIndex 138), (blockIndex 160), mark138, mark160, template384, [
       (EN.Certificate.SharedKeys.v12109, maskMove28)]⟩,
     ⟨(blockIndex 138), (blockIndex 161), mark138, mark161, template385, [
       (EN.Certificate.SharedKeys.v30881, maskMove388), (EN.Certificate.SharedKeys.v38361,
       maskMove1138)]⟩] (by checked_rfl)

end Representatives16800

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives16832


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0012

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 138), (blockIndex 162), mark138, mark162, template384, [
      (EN.Certificate.SharedKeys.v12121, maskMove29)]⟩,
     ⟨(blockIndex 138), (blockIndex 163), mark138, mark163, template385, [
       (EN.Certificate.SharedKeys.v30884, maskMove389), (EN.Certificate.SharedKeys.v38363,
       maskMove1138)]⟩,
     ⟨(blockIndex 138), (blockIndex 164), mark138, mark164, template385, [
       (EN.Certificate.SharedKeys.v30873, maskMove389), (EN.Certificate.SharedKeys.v38358,
       maskMove1138)]⟩,
     ⟨(blockIndex 138), (blockIndex 165), mark138, mark165, template386, [
       (EN.Certificate.SharedKeys.v43760, maskMove397), (EN.Certificate.SharedKeys.v43935,
       maskMove1142)]⟩,
     ⟨(blockIndex 138), (blockIndex 166), mark138, mark166, template386, [
       (EN.Certificate.SharedKeys.v43761, maskMove400), (EN.Certificate.SharedKeys.v43936,
       maskMove1143)]⟩,
     ⟨(blockIndex 138), (blockIndex 167), mark138, mark167, template386, [
       (EN.Certificate.SharedKeys.v43754, maskMove397), (EN.Certificate.SharedKeys.v43944,
       maskMove1142)]⟩,
     ⟨(blockIndex 138), (blockIndex 168), mark138, mark168, template386, [
       (EN.Certificate.SharedKeys.v43754, maskMove398), (EN.Certificate.SharedKeys.v43926,
       maskMove1142)]⟩,
     ⟨(blockIndex 138), (blockIndex 169), mark138, mark169, template386, [
       (EN.Certificate.SharedKeys.v43768, maskMove397), (EN.Certificate.SharedKeys.v43962,
       maskMove1142)]⟩,
     ⟨(blockIndex 138), (blockIndex 170), mark138, mark170, template386, [
       (EN.Certificate.SharedKeys.v43771, maskMove395), (EN.Certificate.SharedKeys.v43963,
       maskMove1142)]⟩,
     ⟨(blockIndex 138), (blockIndex 171), mark138, mark171, template386, [
       (EN.Certificate.SharedKeys.v43773, maskMove397), (EN.Certificate.SharedKeys.v43964,
       maskMove1142)]⟩,
     ⟨(blockIndex 138), (blockIndex 172), mark138, mark172, template386, [
       (EN.Certificate.SharedKeys.v43765, maskMove397), (EN.Certificate.SharedKeys.v43955,
       maskMove1142)]⟩,
     ⟨(blockIndex 138), (blockIndex 173), mark138, mark173, template387, [
       (EN.Certificate.SharedKeys.v32429, maskMove409), (EN.Certificate.SharedKeys.v40913,
       maskMove1146)]⟩,
     ⟨(blockIndex 138), (blockIndex 174), mark138, mark174, template387, [
       (EN.Certificate.SharedKeys.v32435, maskMove409), (EN.Certificate.SharedKeys.v40919,
       maskMove1146)]⟩,
     ⟨(blockIndex 138), (blockIndex 175), mark138, mark175, template387, [
       (EN.Certificate.SharedKeys.v32431, maskMove409), (EN.Certificate.SharedKeys.v40921,
       maskMove1146)]⟩,
     ⟨(blockIndex 138), (blockIndex 176), mark138, mark176, template387, [
       (EN.Certificate.SharedKeys.v32419, maskMove409), (EN.Certificate.SharedKeys.v40912,
       maskMove1147)]⟩,
     ⟨(blockIndex 138), (blockIndex 177), mark138, mark177, template387, [
       (EN.Certificate.SharedKeys.v32428, maskMove408), (EN.Certificate.SharedKeys.v40915,
       maskMove1146)]⟩,
     ⟨(blockIndex 138), (blockIndex 178), mark138, mark178, template387, [
       (EN.Certificate.SharedKeys.v32430, maskMove409), (EN.Certificate.SharedKeys.v40914,
       maskMove1146)]⟩,
     ⟨(blockIndex 138), (blockIndex 179), mark138, mark179, template387, [
       (EN.Certificate.SharedKeys.v32434, maskMove409), (EN.Certificate.SharedKeys.v40920,
       maskMove1146)]⟩,
     ⟨(blockIndex 138), (blockIndex 180), mark138, mark180, template387, [
       (EN.Certificate.SharedKeys.v32432, maskMove409), (EN.Certificate.SharedKeys.v40922,
       maskMove1146)]⟩,
     ⟨(blockIndex 138), (blockIndex 181), mark138, mark181, template388, [
       (EN.Certificate.SharedKeys.v43879, maskMove413), (EN.Certificate.SharedKeys.v44192,
       maskMove1150)]⟩,
     ⟨(blockIndex 138), (blockIndex 182), mark138, mark182, template388, [
       (EN.Certificate.SharedKeys.v43887, maskMove413), (EN.Certificate.SharedKeys.v44202,
       maskMove1150)]⟩,
     ⟨(blockIndex 138), (blockIndex 183), mark138, mark183, template388, [
       (EN.Certificate.SharedKeys.v43894, maskMove413), (EN.Certificate.SharedKeys.v44210,
       maskMove1150)]⟩,
     ⟨(blockIndex 138), (blockIndex 184), mark138, mark184, template388, [
       (EN.Certificate.SharedKeys.v43870, maskMove413), (EN.Certificate.SharedKeys.v44182,
       maskMove1150)]⟩,
     ⟨(blockIndex 138), (blockIndex 185), mark138, mark185, template388, [
       (EN.Certificate.SharedKeys.v43909, maskMove413), (EN.Certificate.SharedKeys.v44217,
       maskMove1150)]⟩,
     ⟨(blockIndex 138), (blockIndex 186), mark138, mark186, template388, [
       (EN.Certificate.SharedKeys.v43913, maskMove412), (EN.Certificate.SharedKeys.v44218,
       maskMove1150)]⟩,
     ⟨(blockIndex 138), (blockIndex 187), mark138, mark187, template388, [
       (EN.Certificate.SharedKeys.v43900, maskMove413), (EN.Certificate.SharedKeys.v44193,
       maskMove1151)]⟩,
     ⟨(blockIndex 138), (blockIndex 188), mark138, mark188, template388, [
       (EN.Certificate.SharedKeys.v43915, maskMove413), (EN.Certificate.SharedKeys.v44221,
       maskMove1150)]⟩,
     ⟨(blockIndex 138), (blockIndex 189), mark138, mark189, template388, [
       (EN.Certificate.SharedKeys.v43905, maskMove413), (EN.Certificate.SharedKeys.v44211,
       maskMove1151)]⟩,
     ⟨(blockIndex 138), (blockIndex 190), mark138, mark190, template389, [
       (EN.Certificate.SharedKeys.v32461, maskMove444), (EN.Certificate.SharedKeys.v40939,
       maskMove1190)]⟩,
     ⟨(blockIndex 138), (blockIndex 191), mark138, mark191, template389, [
       (EN.Certificate.SharedKeys.v32441, maskMove444), (EN.Certificate.SharedKeys.v40926,
       maskMove1189)]⟩,
     ⟨(blockIndex 138), (blockIndex 192), mark138, mark192, template389, [
       (EN.Certificate.SharedKeys.v32452, maskMove444), (EN.Certificate.SharedKeys.v40941,
       maskMove1189)]⟩,
     ⟨(blockIndex 138), (blockIndex 193), mark138, mark193, template389, [
       (EN.Certificate.SharedKeys.v32424, maskMove444), (EN.Certificate.SharedKeys.v40916,
       maskMove1190)]⟩] (by checked_rfl)

end Representatives16832

namespace Representatives16864


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0012

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 138), (blockIndex 194), mark138, mark194, template389, [
      (EN.Certificate.SharedKeys.v32460, maskMove443), (EN.Certificate.SharedKeys.v40940,
      maskMove1190)]⟩,
     ⟨(blockIndex 138), (blockIndex 195), mark138, mark195, template389, [
       (EN.Certificate.SharedKeys.v32434, maskMove443), (EN.Certificate.SharedKeys.v40934,
       maskMove1190)]⟩,
     ⟨(blockIndex 138), (blockIndex 196), mark138, mark196, template389, [
       (EN.Certificate.SharedKeys.v32447, maskMove444), (EN.Certificate.SharedKeys.v40926,
       maskMove1190)]⟩,
     ⟨(blockIndex 138), (blockIndex 197), mark138, mark197, template389, [
       (EN.Certificate.SharedKeys.v32456, maskMove444), (EN.Certificate.SharedKeys.v40941,
       maskMove1190)]⟩,
     ⟨(blockIndex 138), (blockIndex 198), mark138, mark198, template390, [
       (EN.Certificate.SharedKeys.v43888, maskMove447), (EN.Certificate.SharedKeys.v44205,
       maskMove1193)]⟩,
     ⟨(blockIndex 138), (blockIndex 199), mark138, mark199, template390, [
       (EN.Certificate.SharedKeys.v43880, maskMove447), (EN.Certificate.SharedKeys.v44195,
       maskMove1193)]⟩,
     ⟨(blockIndex 138), (blockIndex 200), mark138, mark200, template390, [
       (EN.Certificate.SharedKeys.v43895, maskMove447), (EN.Certificate.SharedKeys.v44213,
       maskMove1193)]⟩,
     ⟨(blockIndex 138), (blockIndex 201), mark138, mark201, template390, [
       (EN.Certificate.SharedKeys.v43871, maskMove447), (EN.Certificate.SharedKeys.v44184,
       maskMove1193)]⟩,
     ⟨(blockIndex 138), (blockIndex 202), mark138, mark202, template390, [
       (EN.Certificate.SharedKeys.v43910, maskMove447), (EN.Certificate.SharedKeys.v44219,
       maskMove1194)]⟩,
     ⟨(blockIndex 138), (blockIndex 203), mark138, mark203, template390, [
       (EN.Certificate.SharedKeys.v43918, maskMove446), (EN.Certificate.SharedKeys.v44226,
       maskMove1194)]⟩,
     ⟨(blockIndex 138), (blockIndex 204), mark138, mark204, template390, [
       (EN.Certificate.SharedKeys.v43915, maskMove446), (EN.Certificate.SharedKeys.v44223,
       maskMove1193)]⟩,
     ⟨(blockIndex 138), (blockIndex 205), mark138, mark205, template390, [
       (EN.Certificate.SharedKeys.v43901, maskMove447), (EN.Certificate.SharedKeys.v44195,
       maskMove1194)]⟩,
     ⟨(blockIndex 138), (blockIndex 206), mark138, mark206, template390, [
       (EN.Certificate.SharedKeys.v43906, maskMove447), (EN.Certificate.SharedKeys.v44213,
       maskMove1194)]⟩,
     ⟨(blockIndex 138), (blockIndex 207), mark138, mark207, template391, [
       (EN.Certificate.SharedKeys.v35481, maskMove450), (EN.Certificate.SharedKeys.v41502,
       maskMove1197)]⟩,
     ⟨(blockIndex 138), (blockIndex 208), mark138, mark208, template391, [
       (EN.Certificate.SharedKeys.v35484, maskMove450), (EN.Certificate.SharedKeys.v41506,
       maskMove1197)]⟩,
     ⟨(blockIndex 138), (blockIndex 209), mark138, mark209, template391, [
       (EN.Certificate.SharedKeys.v35485, maskMove450), (EN.Certificate.SharedKeys.v41511,
       maskMove1197)]⟩,
     ⟨(blockIndex 138), (blockIndex 210), mark138, mark210, template391, [
       (EN.Certificate.SharedKeys.v35475, maskMove450), (EN.Certificate.SharedKeys.v41492,
       maskMove1197)]⟩,
     ⟨(blockIndex 138), (blockIndex 211), mark138, mark211, template391, [
       (EN.Certificate.SharedKeys.v35480, maskMove449), (EN.Certificate.SharedKeys.v41503,
       maskMove1197)]⟩,
     ⟨(blockIndex 138), (blockIndex 212), mark138, mark212, template391, [
       (EN.Certificate.SharedKeys.v35481, maskMove453), (EN.Certificate.SharedKeys.v41501,
       maskMove1197)]⟩,
     ⟨(blockIndex 138), (blockIndex 213), mark138, mark213, template391, [
       (EN.Certificate.SharedKeys.v35483, maskMove450), (EN.Certificate.SharedKeys.v41507,
       maskMove1197)]⟩,
     ⟨(blockIndex 138), (blockIndex 214), mark138, mark214, template391, [
       (EN.Certificate.SharedKeys.v35484, maskMove453), (EN.Certificate.SharedKeys.v41505,
       maskMove1197)]⟩,
     ⟨(blockIndex 138), (blockIndex 215), mark138, mark215, template391, [
       (EN.Certificate.SharedKeys.v35485, maskMove453), (EN.Certificate.SharedKeys.v41510,
       maskMove1197)]⟩,
     ⟨(blockIndex 138), (blockIndex 216), mark138, mark216, template392, [
       (EN.Certificate.SharedKeys.v44161, maskMove457), (EN.Certificate.SharedKeys.v44271,
       maskMove1207)]⟩,
     ⟨(blockIndex 138), (blockIndex 217), mark138, mark217, template392, [
       (EN.Certificate.SharedKeys.v44162, maskMove459), (EN.Certificate.SharedKeys.v44273,
       maskMove1208)]⟩,
     ⟨(blockIndex 138), (blockIndex 218), mark138, mark218, template392, [
       (EN.Certificate.SharedKeys.v44167, maskMove457), (EN.Certificate.SharedKeys.v44278,
       maskMove1207)]⟩,
     ⟨(blockIndex 138), (blockIndex 219), mark138, mark219, template392, [
       (EN.Certificate.SharedKeys.v44152, maskMove457), (EN.Certificate.SharedKeys.v44236,
       maskMove1207)]⟩,
     ⟨(blockIndex 138), (blockIndex 220), mark138, mark220, template392, [
       (EN.Certificate.SharedKeys.v44170, maskMove457), (EN.Certificate.SharedKeys.v44282,
       maskMove1207)]⟩,
     ⟨(blockIndex 138), (blockIndex 221), mark138, mark221, template392, [
       (EN.Certificate.SharedKeys.v44173, maskMove456), (EN.Certificate.SharedKeys.v44286,
       maskMove1207)]⟩,
     ⟨(blockIndex 138), (blockIndex 222), mark138, mark222, template392, [
       (EN.Certificate.SharedKeys.v44161, maskMove461), (EN.Certificate.SharedKeys.v44247,
       maskMove1207)]⟩,
     ⟨(blockIndex 138), (blockIndex 223), mark138, mark223, template392, [
       (EN.Certificate.SharedKeys.v44175, maskMove457), (EN.Certificate.SharedKeys.v44288,
       maskMove1207)]⟩,
     ⟨(blockIndex 138), (blockIndex 224), mark138, mark224, template392, [
       (EN.Certificate.SharedKeys.v44162, maskMove463), (EN.Certificate.SharedKeys.v44249,
       maskMove1208)]⟩,
     ⟨(blockIndex 138), (blockIndex 225), mark138, mark225, template392, [
       (EN.Certificate.SharedKeys.v44167, maskMove461), (EN.Certificate.SharedKeys.v44264,
       maskMove1207)]⟩] (by checked_rfl)

end Representatives16864

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives16896


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0012

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 138), (blockIndex 226), mark138, mark226, template393, [
      (EN.Certificate.SharedKeys.v38390, maskMove556), (EN.Certificate.SharedKeys.v44300,
      maskMove1320)]⟩,
     ⟨(blockIndex 138), (blockIndex 227), mark138, mark227, template393, [
       (EN.Certificate.SharedKeys.v38392, maskMove557), (EN.Certificate.SharedKeys.v44301,
       maskMove1322)]⟩,
     ⟨(blockIndex 138), (blockIndex 228), mark138, mark228, template393, [
       (EN.Certificate.SharedKeys.v38381, maskMove556), (EN.Certificate.SharedKeys.v44306,
       maskMove1320)]⟩,
     ⟨(blockIndex 138), (blockIndex 229), mark138, mark229, template393, [
       (EN.Certificate.SharedKeys.v38388, maskMove556), (EN.Certificate.SharedKeys.v44309,
       maskMove1324)]⟩,
     ⟨(blockIndex 138), (blockIndex 230), mark138, mark230, template393, [
       (EN.Certificate.SharedKeys.v38361, maskMove556), (EN.Certificate.SharedKeys.v44312,
       maskMove1323)]⟩,
     ⟨(blockIndex 138), (blockIndex 231), mark138, mark231, template393, [
       (EN.Certificate.SharedKeys.v38363, maskMove557), (EN.Certificate.SharedKeys.v44313,
       maskMove1321)]⟩,
     ⟨(blockIndex 138), (blockIndex 232), mark138, mark232, template393, [
       (EN.Certificate.SharedKeys.v38376, maskMove556), (EN.Certificate.SharedKeys.v44301,
       maskMove1323)]⟩,
     ⟨(blockIndex 138), (blockIndex 233), mark138, mark233, template393, [
       (EN.Certificate.SharedKeys.v38385, maskMove556), (EN.Certificate.SharedKeys.v44306,
       maskMove1324)]⟩,
     ⟨(blockIndex 138), (blockIndex 234), mark138, mark234, template394, [
       (EN.Certificate.SharedKeys.v43939, maskMove566), (EN.Certificate.SharedKeys.v44325,
       maskMove1328)]⟩,
     ⟨(blockIndex 138), (blockIndex 235), mark138, mark235, template394, [
       (EN.Certificate.SharedKeys.v43940, maskMove567), (EN.Certificate.SharedKeys.v44326,
       maskMove1330)]⟩,
     ⟨(blockIndex 138), (blockIndex 236), mark138, mark236, template394, [
       (EN.Certificate.SharedKeys.v43947, maskMove566), (EN.Certificate.SharedKeys.v44331,
       maskMove1328)]⟩,
     ⟨(blockIndex 138), (blockIndex 237), mark138, mark237, template394, [
       (EN.Certificate.SharedKeys.v43929, maskMove566), (EN.Certificate.SharedKeys.v44318,
       maskMove1328)]⟩,
     ⟨(blockIndex 138), (blockIndex 238), mark138, mark238, template394, [
       (EN.Certificate.SharedKeys.v43969, maskMove566), (EN.Certificate.SharedKeys.v44334,
       maskMove1332)]⟩,
     ⟨(blockIndex 138), (blockIndex 239), mark138, mark239, template394, [
       (EN.Certificate.SharedKeys.v43963, maskMove566), (EN.Certificate.SharedKeys.v44337,
       maskMove1331)]⟩,
     ⟨(blockIndex 138), (blockIndex 240), mark138, mark240, template394, [
       (EN.Certificate.SharedKeys.v43964, maskMove567), (EN.Certificate.SharedKeys.v44338,
       maskMove1329)]⟩,
     ⟨(blockIndex 138), (blockIndex 241), mark138, mark241, template394, [
       (EN.Certificate.SharedKeys.v43953, maskMove566), (EN.Certificate.SharedKeys.v44326,
       maskMove1331)]⟩,
     ⟨(blockIndex 138), (blockIndex 242), mark138, mark242, template394, [
       (EN.Certificate.SharedKeys.v43958, maskMove566), (EN.Certificate.SharedKeys.v44331,
       maskMove1332)]⟩,
     ⟨(blockIndex 138), (blockIndex 243), mark138, mark243, template395, [
       (EN.Certificate.SharedKeys.v40925, maskMove572), (EN.Certificate.SharedKeys.v44373,
       maskMove1336)]⟩,
     ⟨(blockIndex 138), (blockIndex 244), mark138, mark244, template395, [
       (EN.Certificate.SharedKeys.v40935, maskMove573), (EN.Certificate.SharedKeys.v44379,
       maskMove1336)]⟩,
     ⟨(blockIndex 138), (blockIndex 245), mark138, mark245, template395, [
       (EN.Certificate.SharedKeys.v40937, maskMove572), (EN.Certificate.SharedKeys.v44384,
       maskMove1336)]⟩,
     ⟨(blockIndex 138), (blockIndex 246), mark138, mark246, template395, [
       (EN.Certificate.SharedKeys.v40915, maskMove573), (EN.Certificate.SharedKeys.v44388,
       maskMove1336)]⟩,
     ⟨(blockIndex 138), (blockIndex 247), mark138, mark247, template395, [
       (EN.Certificate.SharedKeys.v40915, maskMove572), (EN.Certificate.SharedKeys.v44392,
       maskMove1335)]⟩,
     ⟨(blockIndex 138), (blockIndex 248), mark138, mark248, template395, [
       (EN.Certificate.SharedKeys.v40925, maskMove573), (EN.Certificate.SharedKeys.v44346,
       maskMove1336)]⟩,
     ⟨(blockIndex 138), (blockIndex 249), mark138, mark249, template395, [
       (EN.Certificate.SharedKeys.v40934, maskMove573), (EN.Certificate.SharedKeys.v44394,
       maskMove1336)]⟩,
     ⟨(blockIndex 138), (blockIndex 250), mark138, mark250, template395, [
       (EN.Certificate.SharedKeys.v40935, maskMove572), (EN.Certificate.SharedKeys.v44357,
       maskMove1335)]⟩,
     ⟨(blockIndex 138), (blockIndex 251), mark138, mark251, template395, [
       (EN.Certificate.SharedKeys.v40937, maskMove573), (EN.Certificate.SharedKeys.v44366,
       maskMove1336)]⟩,
     ⟨(blockIndex 138), (blockIndex 252), mark138, mark252, template396, [
       (EN.Certificate.SharedKeys.v44194, maskMove576), (EN.Certificate.SharedKeys.v44445,
       maskMove1342)]⟩,
     ⟨(blockIndex 138), (blockIndex 253), mark138, mark253, template396, [
       (EN.Certificate.SharedKeys.v44204, maskMove576), (EN.Certificate.SharedKeys.v44451,
       maskMove1342)]⟩,
     ⟨(blockIndex 138), (blockIndex 254), mark138, mark254, template396, [
       (EN.Certificate.SharedKeys.v44212, maskMove576), (EN.Certificate.SharedKeys.v44456,
       maskMove1342)]⟩,
     ⟨(blockIndex 138), (blockIndex 255), mark138, mark255, template396, [
       (EN.Certificate.SharedKeys.v44183, maskMove576), (EN.Certificate.SharedKeys.v44408,
       maskMove1342)]⟩,
     ⟨(blockIndex 138), (blockIndex 256), mark138, mark256, template396, [
       (EN.Certificate.SharedKeys.v44218, maskMove577), (EN.Certificate.SharedKeys.v44460,
       maskMove1342)]⟩,
     ⟨(blockIndex 138), (blockIndex 257), mark138, mark257, template396, [
       (EN.Certificate.SharedKeys.v44218, maskMove576), (EN.Certificate.SharedKeys.v44464,
       maskMove1341)]⟩] (by checked_rfl)

end Representatives16896

namespace Representatives16928


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0012

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 138), (blockIndex 258), mark138, mark258, template396, [
      (EN.Certificate.SharedKeys.v44194, maskMove577), (EN.Certificate.SharedKeys.v44418,
      maskMove1342)]⟩,
     ⟨(blockIndex 138), (blockIndex 259), mark138, mark259, template396, [
       (EN.Certificate.SharedKeys.v44223, maskMove576), (EN.Certificate.SharedKeys.v44466,
       maskMove1342)]⟩,
     ⟨(blockIndex 138), (blockIndex 260), mark138, mark260, template396, [
       (EN.Certificate.SharedKeys.v44204, maskMove577), (EN.Certificate.SharedKeys.v44429,
       maskMove1341)]⟩,
     ⟨(blockIndex 138), (blockIndex 261), mark138, mark261, template396, [
       (EN.Certificate.SharedKeys.v44212, maskMove577), (EN.Certificate.SharedKeys.v44438,
       maskMove1342)]⟩,
     ⟨(blockIndex 138), (blockIndex 262), mark138, mark262, template397, [
       (EN.Certificate.SharedKeys.v40943, maskMove607), (EN.Certificate.SharedKeys.v44380,
       maskMove1379)]⟩,
     ⟨(blockIndex 138), (blockIndex 263), mark138, mark263, template397, [
       (EN.Certificate.SharedKeys.v40930, maskMove606), (EN.Certificate.SharedKeys.v44374,
       maskMove1379)]⟩,
     ⟨(blockIndex 138), (blockIndex 264), mark138, mark264, template397, [
       (EN.Certificate.SharedKeys.v40951, maskMove607), (EN.Certificate.SharedKeys.v44385,
       maskMove1379)]⟩,
     ⟨(blockIndex 138), (blockIndex 265), mark138, mark265, template397, [
       (EN.Certificate.SharedKeys.v40918, maskMove607), (EN.Certificate.SharedKeys.v44389,
       maskMove1379)]⟩,
     ⟨(blockIndex 138), (blockIndex 266), mark138, mark266, template397, [
       (EN.Certificate.SharedKeys.v40940, maskMove607), (EN.Certificate.SharedKeys.v44397,
       maskMove1378)]⟩,
     ⟨(blockIndex 138), (blockIndex 267), mark138, mark267, template397, [
       (EN.Certificate.SharedKeys.v40920, maskMove606), (EN.Certificate.SharedKeys.v44394,
       maskMove1378)]⟩,
     ⟨(blockIndex 138), (blockIndex 268), mark138, mark268, template397, [
       (EN.Certificate.SharedKeys.v40928, maskMove607), (EN.Certificate.SharedKeys.v44347,
       maskMove1379)]⟩,
     ⟨(blockIndex 138), (blockIndex 269), mark138, mark269, template397, [
       (EN.Certificate.SharedKeys.v40945, maskMove606), (EN.Certificate.SharedKeys.v44359,
       maskMove1378)]⟩,
     ⟨(blockIndex 138), (blockIndex 270), mark138, mark270, template397, [
       (EN.Certificate.SharedKeys.v40950, maskMove607), (EN.Certificate.SharedKeys.v44367,
       maskMove1379)]⟩,
     ⟨(blockIndex 138), (blockIndex 271), mark138, mark271, template398, [
       (EN.Certificate.SharedKeys.v44207, maskMove609), (EN.Certificate.SharedKeys.v44452,
       maskMove1385)]⟩,
     ⟨(blockIndex 138), (blockIndex 272), mark138, mark272, template398, [
       (EN.Certificate.SharedKeys.v44197, maskMove609), (EN.Certificate.SharedKeys.v44446,
       maskMove1385)]⟩,
     ⟨(blockIndex 138), (blockIndex 273), mark138, mark273, template398, [
       (EN.Certificate.SharedKeys.v44215, maskMove609), (EN.Certificate.SharedKeys.v44457,
       maskMove1385)]⟩,
     ⟨(blockIndex 138), (blockIndex 274), mark138, mark274, template398, [
       (EN.Certificate.SharedKeys.v44185, maskMove610), (EN.Certificate.SharedKeys.v44409,
       maskMove1385)]⟩,
     ⟨(blockIndex 138), (blockIndex 275), mark138, mark275, template398, [
       (EN.Certificate.SharedKeys.v44220, maskMove610), (EN.Certificate.SharedKeys.v44461,
       maskMove1385)]⟩,
     ⟨(blockIndex 138), (blockIndex 276), mark138, mark276, template398, [
       (EN.Certificate.SharedKeys.v44226, maskMove610), (EN.Certificate.SharedKeys.v44469,
       maskMove1384)]⟩,
     ⟨(blockIndex 138), (blockIndex 277), mark138, mark277, template398, [
       (EN.Certificate.SharedKeys.v44221, maskMove609), (EN.Certificate.SharedKeys.v44466,
       maskMove1384)]⟩,
     ⟨(blockIndex 138), (blockIndex 278), mark138, mark278, template398, [
       (EN.Certificate.SharedKeys.v44196, maskMove610), (EN.Certificate.SharedKeys.v44419,
       maskMove1385)]⟩,
     ⟨(blockIndex 138), (blockIndex 279), mark138, mark279, template398, [
       (EN.Certificate.SharedKeys.v44206, maskMove610), (EN.Certificate.SharedKeys.v44431,
       maskMove1384)]⟩,
     ⟨(blockIndex 138), (blockIndex 280), mark138, mark280, template398, [
       (EN.Certificate.SharedKeys.v44214, maskMove610), (EN.Certificate.SharedKeys.v44439,
       maskMove1385)]⟩,
     ⟨(blockIndex 138), (blockIndex 281), mark138, mark281, template399, [
       (EN.Certificate.SharedKeys.v41523, maskMove612), (EN.Certificate.SharedKeys.v44502,
       maskMove1391)]⟩,
     ⟨(blockIndex 138), (blockIndex 282), mark138, mark282, template399, [
       (EN.Certificate.SharedKeys.v41525, maskMove613), (EN.Certificate.SharedKeys.v44503,
       maskMove1393)]⟩,
     ⟨(blockIndex 138), (blockIndex 283), mark138, mark283, template399, [
       (EN.Certificate.SharedKeys.v41535, maskMove612), (EN.Certificate.SharedKeys.v44507,
       maskMove1391)]⟩,
     ⟨(blockIndex 138), (blockIndex 284), mark138, mark284, template399, [
       (EN.Certificate.SharedKeys.v41495, maskMove612), (EN.Certificate.SharedKeys.v44510,
       maskMove1391)]⟩,
     ⟨(blockIndex 138), (blockIndex 285), mark138, mark285, template399, [
       (EN.Certificate.SharedKeys.v41503, maskMove612), (EN.Certificate.SharedKeys.v44513,
       maskMove1390)]⟩,
     ⟨(blockIndex 138), (blockIndex 286), mark138, mark286, template399, [
       (EN.Certificate.SharedKeys.v41514, maskMove612), (EN.Certificate.SharedKeys.v44480,
       maskMove1391)]⟩,
     ⟨(blockIndex 138), (blockIndex 287), mark138, mark287, template399, [
       (EN.Certificate.SharedKeys.v41507, maskMove613), (EN.Certificate.SharedKeys.v44515,
       maskMove1391)]⟩,
     ⟨(blockIndex 138), (blockIndex 288), mark138, mark288, template399, [
       (EN.Certificate.SharedKeys.v41517, maskMove613), (EN.Certificate.SharedKeys.v44481,
       maskMove1393)]⟩,
     ⟨(blockIndex 138), (blockIndex 289), mark138, mark289, template399, [
       (EN.Certificate.SharedKeys.v41532, maskMove612), (EN.Certificate.SharedKeys.v44490,
       maskMove1390)]⟩] (by checked_rfl)

end Representatives16928

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives16960


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0011

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0012

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 138), (blockIndex 290), mark138, mark290, template399, [
      (EN.Certificate.SharedKeys.v41534, maskMove612), (EN.Certificate.SharedKeys.v44496,
      maskMove1391)]⟩,
     ⟨(blockIndex 138), (blockIndex 291), mark138, mark291, template400, [
       (EN.Certificate.SharedKeys.v44272, maskMove618), (EN.Certificate.SharedKeys.v44557,
       maskMove1399)]⟩,
     ⟨(blockIndex 138), (blockIndex 292), mark138, mark292, template400, [
       (EN.Certificate.SharedKeys.v44274, maskMove619), (EN.Certificate.SharedKeys.v44558,
       maskMove1401)]⟩,
     ⟨(blockIndex 138), (blockIndex 293), mark138, mark293, template400, [
       (EN.Certificate.SharedKeys.v44279, maskMove618), (EN.Certificate.SharedKeys.v44562,
       maskMove1399)]⟩,
     ⟨(blockIndex 138), (blockIndex 294), mark138, mark294, template400, [
       (EN.Certificate.SharedKeys.v44237, maskMove618), (EN.Certificate.SharedKeys.v44525,
       maskMove1399)]⟩,
     ⟨(blockIndex 138), (blockIndex 295), mark138, mark295, template400, [
       (EN.Certificate.SharedKeys.v44283, maskMove618), (EN.Certificate.SharedKeys.v44565,
       maskMove1399)]⟩,
     ⟨(blockIndex 138), (blockIndex 296), mark138, mark296, template400, [
       (EN.Certificate.SharedKeys.v44286, maskMove618), (EN.Certificate.SharedKeys.v44568,
       maskMove1398)]⟩,
     ⟨(blockIndex 138), (blockIndex 297), mark138, mark297, template400, [
       (EN.Certificate.SharedKeys.v44248, maskMove618), (EN.Certificate.SharedKeys.v44535,
       maskMove1399)]⟩,
     ⟨(blockIndex 138), (blockIndex 298), mark138, mark298, template400, [
       (EN.Certificate.SharedKeys.v44288, maskMove619), (EN.Certificate.SharedKeys.v44570,
       maskMove1399)]⟩,
     ⟨(blockIndex 138), (blockIndex 299), mark138, mark299, template400, [
       (EN.Certificate.SharedKeys.v44250, maskMove619), (EN.Certificate.SharedKeys.v44536,
       maskMove1401)]⟩,
     ⟨(blockIndex 138), (blockIndex 300), mark138, mark300, template400, [
       (EN.Certificate.SharedKeys.v44258, maskMove618), (EN.Certificate.SharedKeys.v44545,
       maskMove1398)]⟩,
     ⟨(blockIndex 138), (blockIndex 301), mark138, mark301, template400, [
       (EN.Certificate.SharedKeys.v44265, maskMove618), (EN.Certificate.SharedKeys.v44551,
       maskMove1399)]⟩,
     ⟨(blockIndex 141), (blockIndex 141), mark141, mark141, template382, [
       (EN.Certificate.SharedKeys.v35191, maskMove269), (EN.Certificate.SharedKeys.v43679,
       maskMove1007)]⟩,
     ⟨(blockIndex 141), (blockIndex 142), mark141, mark142, template383, [
       (EN.Certificate.SharedKeys.v37936, maskMove272), (EN.Certificate.SharedKeys.v43687,
       maskMove1013)]⟩,
     ⟨(blockIndex 141), (blockIndex 144), mark141, mark144, template383, [
       (EN.Certificate.SharedKeys.v37951, maskMove272), (EN.Certificate.SharedKeys.v43691,
       maskMove1013)]⟩,
     ⟨(blockIndex 141), (blockIndex 145), mark141, mark145, template383, [
       (EN.Certificate.SharedKeys.v37944, maskMove272), (EN.Certificate.SharedKeys.v43687,
       maskMove1019)]⟩,
     ⟨(blockIndex 141), (blockIndex 146), mark141, mark146, template383, [
       (EN.Certificate.SharedKeys.v37957, maskMove272), (EN.Certificate.SharedKeys.v43696,
       maskMove1013)]⟩,
     ⟨(blockIndex 141), (blockIndex 147), mark141, mark147, template383, [
       (EN.Certificate.SharedKeys.v37965, maskMove272), (EN.Certificate.SharedKeys.v43701,
       maskMove1013)]⟩,
     ⟨(blockIndex 141), (blockIndex 148), mark141, mark148, template383, [
       (EN.Certificate.SharedKeys.v37971, maskMove272), (EN.Certificate.SharedKeys.v43696,
       maskMove1015)]⟩,
     ⟨(blockIndex 141), (blockIndex 151), mark141, mark151, template383, [
       (EN.Certificate.SharedKeys.v37977, maskMove272), (EN.Certificate.SharedKeys.v43701,
       maskMove1019)]⟩,
     ⟨(blockIndex 141), (blockIndex 152), mark141, mark152, template384, [
       (EN.Certificate.SharedKeys.v12057, maskMove28)]⟩,
     ⟨(blockIndex 141), (blockIndex 153), mark141, mark153, template385, [
       (EN.Certificate.SharedKeys.v30889, maskMove388), (EN.Certificate.SharedKeys.v38369,
       maskMove1138)]⟩,
     ⟨(blockIndex 141), (blockIndex 156), mark141, mark156, template384, [
       (EN.Certificate.SharedKeys.v12080, maskMove28)]⟩,
     ⟨(blockIndex 141), (blockIndex 157), mark141, mark157, template385, [
       (EN.Certificate.SharedKeys.v30870, maskMove388), (EN.Certificate.SharedKeys.v38366,
       maskMove1138)]⟩,
     ⟨(blockIndex 141), (blockIndex 158), mark141, mark158, template384, [
       (EN.Certificate.SharedKeys.v12097, maskMove28)]⟩,
     ⟨(blockIndex 141), (blockIndex 159), mark141, mark159, template385, [
       (EN.Certificate.SharedKeys.v30879, maskMove388), (EN.Certificate.SharedKeys.v38368,
       maskMove1138)]⟩,
     ⟨(blockIndex 141), (blockIndex 160), mark141, mark160, template384, [
       (EN.Certificate.SharedKeys.v12126, maskMove28)]⟩,
     ⟨(blockIndex 141), (blockIndex 161), mark141, mark161, template385, [
       (EN.Certificate.SharedKeys.v30886, maskMove388), (EN.Certificate.SharedKeys.v38370,
       maskMove1138)]⟩,
     ⟨(blockIndex 141), (blockIndex 164), mark141, mark164, template385, [
       (EN.Certificate.SharedKeys.v30875, maskMove388), (EN.Certificate.SharedKeys.v38367,
       maskMove1138)]⟩,
     ⟨(blockIndex 141), (blockIndex 165), mark141, mark165, template386, [
       (EN.Certificate.SharedKeys.v43762, maskMove395), (EN.Certificate.SharedKeys.v43937,
       maskMove1142)]⟩,
     ⟨(blockIndex 141), (blockIndex 167), mark141, mark167, template386, [
       (EN.Certificate.SharedKeys.v43755, maskMove395), (EN.Certificate.SharedKeys.v43945,
       maskMove1142)]⟩,
     ⟨(blockIndex 141), (blockIndex 168), mark141, mark168, template386, [
       (EN.Certificate.SharedKeys.v43755, maskMove396), (EN.Certificate.SharedKeys.v43927,
       maskMove1142)]⟩] (by checked_rfl)

end Representatives16960

namespace Representatives16992


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0012

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 141), (blockIndex 169), mark141, mark169, template386, [
      (EN.Certificate.SharedKeys.v43769, maskMove395), (EN.Certificate.SharedKeys.v43966,
      maskMove1142)]⟩,
     ⟨(blockIndex 141), (blockIndex 170), mark141, mark170, template386, [
       (EN.Certificate.SharedKeys.v43774, maskMove395), (EN.Certificate.SharedKeys.v43967,
       maskMove1142)]⟩,
     ⟨(blockIndex 141), (blockIndex 172), mark141, mark172, template386, [
       (EN.Certificate.SharedKeys.v43766, maskMove395), (EN.Certificate.SharedKeys.v43956,
       maskMove1142)]⟩,
     ⟨(blockIndex 141), (blockIndex 173), mark141, mark173, template387, [
       (EN.Certificate.SharedKeys.v32443, maskMove408), (EN.Certificate.SharedKeys.v40928,
       maskMove1146)]⟩,
     ⟨(blockIndex 141), (blockIndex 174), mark141, mark174, template387, [
       (EN.Certificate.SharedKeys.v32464, maskMove408), (EN.Certificate.SharedKeys.v40945,
       maskMove1147)]⟩,
     ⟨(blockIndex 141), (blockIndex 175), mark141, mark175, template387, [
       (EN.Certificate.SharedKeys.v32454, maskMove408), (EN.Certificate.SharedKeys.v40950,
       maskMove1146)]⟩,
     ⟨(blockIndex 141), (blockIndex 176), mark141, mark176, template387, [
       (EN.Certificate.SharedKeys.v32426, maskMove408), (EN.Certificate.SharedKeys.v40920,
       maskMove1147)]⟩,
     ⟨(blockIndex 141), (blockIndex 177), mark141, mark177, template387, [
       (EN.Certificate.SharedKeys.v32436, maskMove408), (EN.Certificate.SharedKeys.v40936,
       maskMove1146)]⟩,
     ⟨(blockIndex 141), (blockIndex 178), mark141, mark178, template387, [
       (EN.Certificate.SharedKeys.v32449, maskMove408), (EN.Certificate.SharedKeys.v40930,
       maskMove1147)]⟩,
     ⟨(blockIndex 141), (blockIndex 179), mark141, mark179, template387, [
       (EN.Certificate.SharedKeys.v32462, maskMove408), (EN.Certificate.SharedKeys.v40949,
       maskMove1147)]⟩,
     ⟨(blockIndex 141), (blockIndex 180), mark141, mark180, template387, [
       (EN.Certificate.SharedKeys.v32458, maskMove408), (EN.Certificate.SharedKeys.v40951,
       maskMove1146)]⟩,
     ⟨(blockIndex 141), (blockIndex 181), mark141, mark181, template388, [
       (EN.Certificate.SharedKeys.v43881, maskMove412), (EN.Certificate.SharedKeys.v44196,
       maskMove1150)]⟩,
     ⟨(blockIndex 141), (blockIndex 182), mark141, mark182, template388, [
       (EN.Certificate.SharedKeys.v43889, maskMove412), (EN.Certificate.SharedKeys.v44206,
       maskMove1150)]⟩,
     ⟨(blockIndex 141), (blockIndex 183), mark141, mark183, template388, [
       (EN.Certificate.SharedKeys.v43896, maskMove412), (EN.Certificate.SharedKeys.v44214,
       maskMove1150)]⟩,
     ⟨(blockIndex 141), (blockIndex 184), mark141, mark184, template388, [
       (EN.Certificate.SharedKeys.v43872, maskMove412), (EN.Certificate.SharedKeys.v44185,
       maskMove1150)]⟩,
     ⟨(blockIndex 141), (blockIndex 185), mark141, mark185, template388, [
       (EN.Certificate.SharedKeys.v43911, maskMove412), (EN.Certificate.SharedKeys.v44221,
       maskMove1151)]⟩,
     ⟨(blockIndex 141), (blockIndex 186), mark141, mark186, template388, [
       (EN.Certificate.SharedKeys.v43916, maskMove412), (EN.Certificate.SharedKeys.v44224,
       maskMove1150)]⟩,
     ⟨(blockIndex 141), (blockIndex 187), mark141, mark187, template388, [
       (EN.Certificate.SharedKeys.v43902, maskMove412), (EN.Certificate.SharedKeys.v44197,
       maskMove1151)]⟩,
     ⟨(blockIndex 141), (blockIndex 188), mark141, mark188, template388, [
       (EN.Certificate.SharedKeys.v43919, maskMove412), (EN.Certificate.SharedKeys.v44228,
       maskMove1150)]⟩,
     ⟨(blockIndex 141), (blockIndex 189), mark141, mark189, template388, [
       (EN.Certificate.SharedKeys.v43907, maskMove412), (EN.Certificate.SharedKeys.v44215,
       maskMove1151)]⟩,
     ⟨(blockIndex 141), (blockIndex 207), mark141, mark207, template391, [
       (EN.Certificate.SharedKeys.v35493, maskMove449), (EN.Certificate.SharedKeys.v41527,
       maskMove1197)]⟩,
     ⟨(blockIndex 141), (blockIndex 209), mark141, mark209, template391, [
       (EN.Certificate.SharedKeys.v35496, maskMove449), (EN.Certificate.SharedKeys.v41542,
       maskMove1197)]⟩,
     ⟨(blockIndex 141), (blockIndex 210), mark141, mark210, template391, [
       (EN.Certificate.SharedKeys.v35478, maskMove449), (EN.Certificate.SharedKeys.v41497,
       maskMove1197)]⟩,
     ⟨(blockIndex 141), (blockIndex 211), mark141, mark211, template391, [
       (EN.Certificate.SharedKeys.v35486, maskMove449), (EN.Certificate.SharedKeys.v41533,
       maskMove1197)]⟩,
     ⟨(blockIndex 141), (blockIndex 212), mark141, mark212, template391, [
       (EN.Certificate.SharedKeys.v35493, maskMove452), (EN.Certificate.SharedKeys.v41519,
       maskMove1197)]⟩,
     ⟨(blockIndex 141), (blockIndex 215), mark141, mark215, template391, [
       (EN.Certificate.SharedKeys.v35496, maskMove452), (EN.Certificate.SharedKeys.v41541,
       maskMove1197)]⟩,
     ⟨(blockIndex 141), (blockIndex 216), mark141, mark216, template392, [
       (EN.Certificate.SharedKeys.v44163, maskMove456), (EN.Certificate.SharedKeys.v44275,
       maskMove1207)]⟩,
     ⟨(blockIndex 141), (blockIndex 218), mark141, mark218, template392, [
       (EN.Certificate.SharedKeys.v44168, maskMove456), (EN.Certificate.SharedKeys.v44280,
       maskMove1207)]⟩,
     ⟨(blockIndex 141), (blockIndex 219), mark141, mark219, template392, [
       (EN.Certificate.SharedKeys.v44153, maskMove456), (EN.Certificate.SharedKeys.v44238,
       maskMove1207)]⟩,
     ⟨(blockIndex 141), (blockIndex 220), mark141, mark220, template392, [
       (EN.Certificate.SharedKeys.v44171, maskMove456), (EN.Certificate.SharedKeys.v44284,
       maskMove1207)]⟩,
     ⟨(blockIndex 141), (blockIndex 221), mark141, mark221, template392, [
       (EN.Certificate.SharedKeys.v44176, maskMove456), (EN.Certificate.SharedKeys.v44292,
       maskMove1207)]⟩,
     ⟨(blockIndex 141), (blockIndex 222), mark141, mark222, template392, [
       (EN.Certificate.SharedKeys.v44163, maskMove460), (EN.Certificate.SharedKeys.v44251,
       maskMove1207)]⟩] (by checked_rfl)

end Representatives16992

end EN.Certificate.ReplayFlagActions.Block339
end
end
end

section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives17024


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0012

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 141), (blockIndex 225), mark141, mark225, template392, [
      (EN.Certificate.SharedKeys.v44168, maskMove460), (EN.Certificate.SharedKeys.v44266,
      maskMove1207)]⟩,
     ⟨(blockIndex 141), (blockIndex 226), mark141, mark226, template393, [
       (EN.Certificate.SharedKeys.v38369, maskMove556), (EN.Certificate.SharedKeys.v44299,
       maskMove1319)]⟩,
     ⟨(blockIndex 141), (blockIndex 228), mark141, mark228, template393, [
       (EN.Certificate.SharedKeys.v38366, maskMove556), (EN.Certificate.SharedKeys.v44305,
       maskMove1319)]⟩,
     ⟨(blockIndex 141), (blockIndex 229), mark141, mark229, template393, [
       (EN.Certificate.SharedKeys.v38368, maskMove556), (EN.Certificate.SharedKeys.v44310,
       maskMove1319)]⟩,
     ⟨(blockIndex 141), (blockIndex 230), mark141, mark230, template393, [
       (EN.Certificate.SharedKeys.v38355, maskMove556), (EN.Certificate.SharedKeys.v44309,
       maskMove1319)]⟩,
     ⟨(blockIndex 141), (blockIndex 232), mark141, mark232, template393, [
       (EN.Certificate.SharedKeys.v38365, maskMove556), (EN.Certificate.SharedKeys.v44302,
       maskMove1323)]⟩,
     ⟨(blockIndex 141), (blockIndex 233), mark141, mark233, template393, [
       (EN.Certificate.SharedKeys.v38367, maskMove556), (EN.Certificate.SharedKeys.v44307,
       maskMove1323)]⟩,
     ⟨(blockIndex 141), (blockIndex 234), mark141, mark234, template394, [
       (EN.Certificate.SharedKeys.v43937, maskMove566), (EN.Certificate.SharedKeys.v44324,
       maskMove1327)]⟩,
     ⟨(blockIndex 141), (blockIndex 236), mark141, mark236, template394, [
       (EN.Certificate.SharedKeys.v43945, maskMove566), (EN.Certificate.SharedKeys.v44330,
       maskMove1327)]⟩,
     ⟨(blockIndex 141), (blockIndex 237), mark141, mark237, template394, [
       (EN.Certificate.SharedKeys.v43927, maskMove566), (EN.Certificate.SharedKeys.v44317,
       maskMove1327)]⟩,
     ⟨(blockIndex 141), (blockIndex 238), mark141, mark238, template394, [
       (EN.Certificate.SharedKeys.v43966, maskMove566), (EN.Certificate.SharedKeys.v44335,
       maskMove1327)]⟩,
     ⟨(blockIndex 141), (blockIndex 239), mark141, mark239, template394, [
       (EN.Certificate.SharedKeys.v43961, maskMove566), (EN.Certificate.SharedKeys.v44334,
       maskMove1327)]⟩,
     ⟨(blockIndex 141), (blockIndex 241), mark141, mark241, template394, [
       (EN.Certificate.SharedKeys.v43951, maskMove566), (EN.Certificate.SharedKeys.v44327,
       maskMove1331)]⟩,
     ⟨(blockIndex 141), (blockIndex 242), mark141, mark242, template394, [
       (EN.Certificate.SharedKeys.v43956, maskMove566), (EN.Certificate.SharedKeys.v44332,
       maskMove1331)]⟩,
     ⟨(blockIndex 141), (blockIndex 243), mark141, mark243, template395, [
       (EN.Certificate.SharedKeys.v40928, maskMove572), (EN.Certificate.SharedKeys.v44375,
       maskMove1335)]⟩,
     ⟨(blockIndex 141), (blockIndex 244), mark141, mark244, template395, [
       (EN.Certificate.SharedKeys.v40945, maskMove573), (EN.Certificate.SharedKeys.v44381,
       maskMove1335)]⟩,
     ⟨(blockIndex 141), (blockIndex 245), mark141, mark245, template395, [
       (EN.Certificate.SharedKeys.v40950, maskMove572), (EN.Certificate.SharedKeys.v44386,
       maskMove1335)]⟩,
     ⟨(blockIndex 141), (blockIndex 246), mark141, mark246, template395, [
       (EN.Certificate.SharedKeys.v40920, maskMove573), (EN.Certificate.SharedKeys.v44390,
       maskMove1335)]⟩,
     ⟨(blockIndex 141), (blockIndex 247), mark141, mark247, template395, [
       (EN.Certificate.SharedKeys.v40918, maskMove572), (EN.Certificate.SharedKeys.v44395,
       maskMove1335)]⟩,
     ⟨(blockIndex 141), (blockIndex 248), mark141, mark248, template395, [
       (EN.Certificate.SharedKeys.v40930, maskMove573), (EN.Certificate.SharedKeys.v44348,
       maskMove1335)]⟩,
     ⟨(blockIndex 141), (blockIndex 249), mark141, mark249, template395, [
       (EN.Certificate.SharedKeys.v40940, maskMove572), (EN.Certificate.SharedKeys.v44398,
       maskMove1335)]⟩,
     ⟨(blockIndex 141), (blockIndex 250), mark141, mark250, template395, [
       (EN.Certificate.SharedKeys.v40943, maskMove572), (EN.Certificate.SharedKeys.v44360,
       maskMove1335)]⟩,
     ⟨(blockIndex 141), (blockIndex 251), mark141, mark251, template395, [
       (EN.Certificate.SharedKeys.v40951, maskMove572), (EN.Certificate.SharedKeys.v44368,
       maskMove1335)]⟩,
     ⟨(blockIndex 141), (blockIndex 252), mark141, mark252, template396, [
       (EN.Certificate.SharedKeys.v44196, maskMove576), (EN.Certificate.SharedKeys.v44447,
       maskMove1341)]⟩,
     ⟨(blockIndex 141), (blockIndex 253), mark141, mark253, template396, [
       (EN.Certificate.SharedKeys.v44206, maskMove576), (EN.Certificate.SharedKeys.v44453,
       maskMove1341)]⟩,
     ⟨(blockIndex 141), (blockIndex 254), mark141, mark254, template396, [
       (EN.Certificate.SharedKeys.v44214, maskMove576), (EN.Certificate.SharedKeys.v44458,
       maskMove1341)]⟩,
     ⟨(blockIndex 141), (blockIndex 255), mark141, mark255, template396, [
       (EN.Certificate.SharedKeys.v44185, maskMove576), (EN.Certificate.SharedKeys.v44410,
       maskMove1341)]⟩,
     ⟨(blockIndex 141), (blockIndex 256), mark141, mark256, template396, [
       (EN.Certificate.SharedKeys.v44221, maskMove577), (EN.Certificate.SharedKeys.v44462,
       maskMove1341)]⟩,
     ⟨(blockIndex 141), (blockIndex 257), mark141, mark257, template396, [
       (EN.Certificate.SharedKeys.v44220, maskMove576), (EN.Certificate.SharedKeys.v44467,
       maskMove1341)]⟩,
     ⟨(blockIndex 141), (blockIndex 258), mark141, mark258, template396, [
       (EN.Certificate.SharedKeys.v44197, maskMove577), (EN.Certificate.SharedKeys.v44420,
       maskMove1341)]⟩,
     ⟨(blockIndex 141), (blockIndex 259), mark141, mark259, template396, [
       (EN.Certificate.SharedKeys.v44226, maskMove576), (EN.Certificate.SharedKeys.v44470,
       maskMove1341)]⟩,
     ⟨(blockIndex 141), (blockIndex 260), mark141, mark260, template396, [
       (EN.Certificate.SharedKeys.v44207, maskMove577), (EN.Certificate.SharedKeys.v44432,
       maskMove1341)]⟩] (by checked_rfl)

end Representatives17024

namespace Representatives17056


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0012

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 141), (blockIndex 261), mark141, mark261, template396, [
      (EN.Certificate.SharedKeys.v44215, maskMove577), (EN.Certificate.SharedKeys.v44440,
      maskMove1341)]⟩,
     ⟨(blockIndex 141), (blockIndex 281), mark141, mark281, template399, [
       (EN.Certificate.SharedKeys.v41527, maskMove612), (EN.Certificate.SharedKeys.v44504,
       maskMove1390)]⟩,
     ⟨(blockIndex 141), (blockIndex 283), mark141, mark283, template399, [
       (EN.Certificate.SharedKeys.v41542, maskMove612), (EN.Certificate.SharedKeys.v44508,
       maskMove1390)]⟩,
     ⟨(blockIndex 141), (blockIndex 284), mark141, mark284, template399, [
       (EN.Certificate.SharedKeys.v41497, maskMove612), (EN.Certificate.SharedKeys.v44511,
       maskMove1390)]⟩,
     ⟨(blockIndex 141), (blockIndex 285), mark141, mark285, template399, [
       (EN.Certificate.SharedKeys.v41509, maskMove612), (EN.Certificate.SharedKeys.v44516,
       maskMove1390)]⟩,
     ⟨(blockIndex 141), (blockIndex 286), mark141, mark286, template399, [
       (EN.Certificate.SharedKeys.v41519, maskMove612), (EN.Certificate.SharedKeys.v44482,
       maskMove1390)]⟩,
     ⟨(blockIndex 141), (blockIndex 289), mark141, mark289, template399, [
       (EN.Certificate.SharedKeys.v41537, maskMove612), (EN.Certificate.SharedKeys.v44491,
       maskMove1390)]⟩,
     ⟨(blockIndex 141), (blockIndex 290), mark141, mark290, template399, [
       (EN.Certificate.SharedKeys.v41541, maskMove612), (EN.Certificate.SharedKeys.v44497,
       maskMove1390)]⟩,
     ⟨(blockIndex 141), (blockIndex 291), mark141, mark291, template400, [
       (EN.Certificate.SharedKeys.v44275, maskMove618), (EN.Certificate.SharedKeys.v44559,
       maskMove1398)]⟩,
     ⟨(blockIndex 141), (blockIndex 293), mark141, mark293, template400, [
       (EN.Certificate.SharedKeys.v44280, maskMove618), (EN.Certificate.SharedKeys.v44563,
       maskMove1398)]⟩,
     ⟨(blockIndex 141), (blockIndex 294), mark141, mark294, template400, [
       (EN.Certificate.SharedKeys.v44238, maskMove618), (EN.Certificate.SharedKeys.v44526,
       maskMove1398)]⟩,
     ⟨(blockIndex 141), (blockIndex 295), mark141, mark295, template400, [
       (EN.Certificate.SharedKeys.v44284, maskMove618), (EN.Certificate.SharedKeys.v44566,
       maskMove1398)]⟩,
     ⟨(blockIndex 141), (blockIndex 296), mark141, mark296, template400, [
       (EN.Certificate.SharedKeys.v44289, maskMove618), (EN.Certificate.SharedKeys.v44571,
       maskMove1398)]⟩,
     ⟨(blockIndex 141), (blockIndex 297), mark141, mark297, template400, [
       (EN.Certificate.SharedKeys.v44251, maskMove618), (EN.Certificate.SharedKeys.v44537,
       maskMove1398)]⟩,
     ⟨(blockIndex 141), (blockIndex 300), mark141, mark300, template400, [
       (EN.Certificate.SharedKeys.v44259, maskMove618), (EN.Certificate.SharedKeys.v44546,
       maskMove1398)]⟩,
     ⟨(blockIndex 141), (blockIndex 301), mark141, mark301, template400, [
       (EN.Certificate.SharedKeys.v44266, maskMove618), (EN.Certificate.SharedKeys.v44552,
       maskMove1398)]⟩,
     ⟨(blockIndex 142), (blockIndex 142), mark142, mark142, template401, [
       (EN.Certificate.SharedKeys.v38065, maskMove274), (EN.Certificate.SharedKeys.v43703,
       maskMove1023)]⟩,
     ⟨(blockIndex 142), (blockIndex 143), mark142, mark143, template401, [
       (EN.Certificate.SharedKeys.v38066, maskMove274), (EN.Certificate.SharedKeys.v43704,
       maskMove1023)]⟩,
     ⟨(blockIndex 142), (blockIndex 144), mark142, mark144, template401, [
       (EN.Certificate.SharedKeys.v38068, maskMove274), (EN.Certificate.SharedKeys.v43705,
       maskMove1023)]⟩,
     ⟨(blockIndex 142), (blockIndex 145), mark142, mark145, template401, [
       (EN.Certificate.SharedKeys.v38067, maskMove275), (EN.Certificate.SharedKeys.v43704,
       maskMove1026)]⟩,
     ⟨(blockIndex 142), (blockIndex 146), mark142, mark146, template401, [
       (EN.Certificate.SharedKeys.v38069, maskMove274), (EN.Certificate.SharedKeys.v43706,
       maskMove1023)]⟩,
     ⟨(blockIndex 142), (blockIndex 147), mark142, mark147, template401, [
       (EN.Certificate.SharedKeys.v38070, maskMove274), (EN.Certificate.SharedKeys.v43707,
       maskMove1023)]⟩,
     ⟨(blockIndex 142), (blockIndex 148), mark142, mark148, template401, [
       (EN.Certificate.SharedKeys.v38071, maskMove275), (EN.Certificate.SharedKeys.v43706,
       maskMove1026)]⟩,
     ⟨(blockIndex 142), (blockIndex 149), mark142, mark149, template401, [
       (EN.Certificate.SharedKeys.v38072, maskMove274), (EN.Certificate.SharedKeys.v43709,
       maskMove1023)]⟩,
     ⟨(blockIndex 142), (blockIndex 150), mark142, mark150, template401, [
       (EN.Certificate.SharedKeys.v38073, maskMove275), (EN.Certificate.SharedKeys.v43708,
       maskMove1024)]⟩,
     ⟨(blockIndex 142), (blockIndex 151), mark142, mark151, template401, [
       (EN.Certificate.SharedKeys.v38074, maskMove275), (EN.Certificate.SharedKeys.v43709,
       maskMove1026)]⟩,
     ⟨(blockIndex 142), (blockIndex 152), mark142, mark152, template402, [
       (EN.Certificate.SharedKeys.v12138, maskMove32)]⟩,
     ⟨(blockIndex 142), (blockIndex 153), mark142, mark153, template403, [
       (EN.Certificate.SharedKeys.v37867, maskMove391), (EN.Certificate.SharedKeys.v38655,
       maskMove1140)]⟩,
     ⟨(blockIndex 142), (blockIndex 154), mark142, mark154, template402, [
       (EN.Certificate.SharedKeys.v12144, maskMove32)]⟩,
     ⟨(blockIndex 142), (blockIndex 155), mark142, mark155, template403, [
       (EN.Certificate.SharedKeys.v37869, maskMove391), (EN.Certificate.SharedKeys.v38657,
       maskMove1140)]⟩,
     ⟨(blockIndex 142), (blockIndex 156), mark142, mark156, template402, [
       (EN.Certificate.SharedKeys.v12150, maskMove32)]⟩,
     ⟨(blockIndex 142), (blockIndex 157), mark142, mark157, template403, [
       (EN.Certificate.SharedKeys.v37855, maskMove391), (EN.Certificate.SharedKeys.v38646,
       maskMove1140)]⟩] (by checked_rfl)

end Representatives17056

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives17088


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0012

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 142), (blockIndex 158), mark142, mark158, template402, [
      (EN.Certificate.SharedKeys.v12156, maskMove32)]⟩,
     ⟨(blockIndex 142), (blockIndex 159), mark142, mark159, template403, [
       (EN.Certificate.SharedKeys.v37863, maskMove391), (EN.Certificate.SharedKeys.v38653,
       maskMove1140)]⟩,
     ⟨(blockIndex 142), (blockIndex 160), mark142, mark160, template402, [
       (EN.Certificate.SharedKeys.v12163, maskMove32)]⟩,
     ⟨(blockIndex 142), (blockIndex 161), mark142, mark161, template403, [
       (EN.Certificate.SharedKeys.v37868, maskMove391), (EN.Certificate.SharedKeys.v38656,
       maskMove1140)]⟩,
     ⟨(blockIndex 142), (blockIndex 162), mark142, mark162, template402, [
       (EN.Certificate.SharedKeys.v12175, maskMove32)]⟩,
     ⟨(blockIndex 142), (blockIndex 163), mark142, mark163, template403, [
       (EN.Certificate.SharedKeys.v37870, maskMove391), (EN.Certificate.SharedKeys.v38658,
       maskMove1140)]⟩,
     ⟨(blockIndex 142), (blockIndex 164), mark142, mark164, template403, [
       (EN.Certificate.SharedKeys.v37859, maskMove391), (EN.Certificate.SharedKeys.v38650,
       maskMove1140)]⟩,
     ⟨(blockIndex 142), (blockIndex 165), mark142, mark165, template404, [
       (EN.Certificate.SharedKeys.v43782, maskMove401), (EN.Certificate.SharedKeys.v43991,
       maskMove1144)]⟩,
     ⟨(blockIndex 142), (blockIndex 166), mark142, mark166, template404, [
       (EN.Certificate.SharedKeys.v43783, maskMove401), (EN.Certificate.SharedKeys.v43992,
       maskMove1144)]⟩,
     ⟨(blockIndex 142), (blockIndex 167), mark142, mark167, template404, [
       (EN.Certificate.SharedKeys.v43777, maskMove401), (EN.Certificate.SharedKeys.v43993,
       maskMove1144)]⟩,
     ⟨(blockIndex 142), (blockIndex 168), mark142, mark168, template404, [
       (EN.Certificate.SharedKeys.v43777, maskMove402), (EN.Certificate.SharedKeys.v43974,
       maskMove1144)]⟩,
     ⟨(blockIndex 142), (blockIndex 169), mark142, mark169, template404, [
       (EN.Certificate.SharedKeys.v43785, maskMove401), (EN.Certificate.SharedKeys.v43999,
       maskMove1144)]⟩,
     ⟨(blockIndex 142), (blockIndex 170), mark142, mark170, template404, [
       (EN.Certificate.SharedKeys.v43786, maskMove401), (EN.Certificate.SharedKeys.v44000,
       maskMove1144)]⟩,
     ⟨(blockIndex 142), (blockIndex 171), mark142, mark171, template404, [
       (EN.Certificate.SharedKeys.v43788, maskMove401), (EN.Certificate.SharedKeys.v44001,
       maskMove1144)]⟩,
     ⟨(blockIndex 142), (blockIndex 172), mark142, mark172, template404, [
       (EN.Certificate.SharedKeys.v43784, maskMove401), (EN.Certificate.SharedKeys.v43995,
       maskMove1144)]⟩,
     ⟨(blockIndex 142), (blockIndex 173), mark142, mark173, template405, [
       (EN.Certificate.SharedKeys.v38622, maskMove410), (EN.Certificate.SharedKeys.v41512,
       maskMove1148)]⟩,
     ⟨(blockIndex 142), (blockIndex 174), mark142, mark174, template405, [
       (EN.Certificate.SharedKeys.v38628, maskMove410), (EN.Certificate.SharedKeys.v41518,
       maskMove1148)]⟩,
     ⟨(blockIndex 142), (blockIndex 175), mark142, mark175, template405, [
       (EN.Certificate.SharedKeys.v38625, maskMove410), (EN.Certificate.SharedKeys.v41520,
       maskMove1148)]⟩,
     ⟨(blockIndex 142), (blockIndex 176), mark142, mark176, template405, [
       (EN.Certificate.SharedKeys.v38612, maskMove410), (EN.Certificate.SharedKeys.v41501,
       maskMove1148)]⟩,
     ⟨(blockIndex 142), (blockIndex 177), mark142, mark177, template405, [
       (EN.Certificate.SharedKeys.v38623, maskMove410), (EN.Certificate.SharedKeys.v41514,
       maskMove1148)]⟩,
     ⟨(blockIndex 142), (blockIndex 178), mark142, mark178, template405, [
       (EN.Certificate.SharedKeys.v38624, maskMove410), (EN.Certificate.SharedKeys.v41513,
       maskMove1148)]⟩,
     ⟨(blockIndex 142), (blockIndex 179), mark142, mark179, template405, [
       (EN.Certificate.SharedKeys.v38629, maskMove410), (EN.Certificate.SharedKeys.v41519,
       maskMove1148)]⟩,
     ⟨(blockIndex 142), (blockIndex 180), mark142, mark180, template405, [
       (EN.Certificate.SharedKeys.v38626, maskMove410), (EN.Certificate.SharedKeys.v41521,
       maskMove1148)]⟩,
     ⟨(blockIndex 142), (blockIndex 181), mark142, mark181, template406, [
       (EN.Certificate.SharedKeys.v43982, maskMove414), (EN.Certificate.SharedKeys.v44239,
       maskMove1152)]⟩,
     ⟨(blockIndex 142), (blockIndex 182), mark142, mark182, template406, [
       (EN.Certificate.SharedKeys.v43983, maskMove414), (EN.Certificate.SharedKeys.v44241,
       maskMove1152)]⟩,
     ⟨(blockIndex 142), (blockIndex 183), mark142, mark183, template406, [
       (EN.Certificate.SharedKeys.v43984, maskMove414), (EN.Certificate.SharedKeys.v44242,
       maskMove1152)]⟩,
     ⟨(blockIndex 142), (blockIndex 184), mark142, mark184, template406, [
       (EN.Certificate.SharedKeys.v43973, maskMove414), (EN.Certificate.SharedKeys.v44230,
       maskMove1152)]⟩,
     ⟨(blockIndex 142), (blockIndex 185), mark142, mark185, template406, [
       (EN.Certificate.SharedKeys.v43987, maskMove414), (EN.Certificate.SharedKeys.v44247,
       maskMove1152)]⟩,
     ⟨(blockIndex 142), (blockIndex 186), mark142, mark186, template406, [
       (EN.Certificate.SharedKeys.v43988, maskMove414), (EN.Certificate.SharedKeys.v44248,
       maskMove1152)]⟩,
     ⟨(blockIndex 142), (blockIndex 187), mark142, mark187, template406, [
       (EN.Certificate.SharedKeys.v43985, maskMove414), (EN.Certificate.SharedKeys.v44243,
       maskMove1152)]⟩,
     ⟨(blockIndex 142), (blockIndex 188), mark142, mark188, template406, [
       (EN.Certificate.SharedKeys.v43990, maskMove414), (EN.Certificate.SharedKeys.v44251,
       maskMove1152)]⟩,
     ⟨(blockIndex 142), (blockIndex 189), mark142, mark189, template406, [
       (EN.Certificate.SharedKeys.v43986, maskMove414), (EN.Certificate.SharedKeys.v44245,
       maskMove1152)]⟩] (by checked_rfl)

end Representatives17088

namespace Representatives17120


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0012

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 142), (blockIndex 190), mark142, mark190, template407, [
      (EN.Certificate.SharedKeys.v38655, maskMove445), (EN.Certificate.SharedKeys.v41536,
      maskMove1191)]⟩,
     ⟨(blockIndex 142), (blockIndex 191), mark142, mark191, template407, [
       (EN.Certificate.SharedKeys.v38628, maskMove445), (EN.Certificate.SharedKeys.v41518,
       maskMove1191)]⟩,
     ⟨(blockIndex 142), (blockIndex 192), mark142, mark192, template407, [
       (EN.Certificate.SharedKeys.v38646, maskMove445), (EN.Certificate.SharedKeys.v41538,
       maskMove1191)]⟩,
     ⟨(blockIndex 142), (blockIndex 193), mark142, mark193, template407, [
       (EN.Certificate.SharedKeys.v38618, maskMove445), (EN.Certificate.SharedKeys.v41508,
       maskMove1191)]⟩,
     ⟨(blockIndex 142), (blockIndex 194), mark142, mark194, template407, [
       (EN.Certificate.SharedKeys.v38656, maskMove445), (EN.Certificate.SharedKeys.v41537,
       maskMove1191)]⟩,
     ⟨(blockIndex 142), (blockIndex 195), mark142, mark195, template407, [
       (EN.Certificate.SharedKeys.v38635, maskMove445), (EN.Certificate.SharedKeys.v41532,
       maskMove1191)]⟩,
     ⟨(blockIndex 142), (blockIndex 196), mark142, mark196, template407, [
       (EN.Certificate.SharedKeys.v38641, maskMove445), (EN.Certificate.SharedKeys.v41526,
       maskMove1191)]⟩,
     ⟨(blockIndex 142), (blockIndex 197), mark142, mark197, template407, [
       (EN.Certificate.SharedKeys.v38650, maskMove445), (EN.Certificate.SharedKeys.v41539,
       maskMove1191)]⟩,
     ⟨(blockIndex 142), (blockIndex 198), mark142, mark198, template408, [
       (EN.Certificate.SharedKeys.v43991, maskMove448), (EN.Certificate.SharedKeys.v44252,
       maskMove1195)]⟩,
     ⟨(blockIndex 142), (blockIndex 199), mark142, mark199, template408, [
       (EN.Certificate.SharedKeys.v43983, maskMove448), (EN.Certificate.SharedKeys.v44241,
       maskMove1195)]⟩,
     ⟨(blockIndex 142), (blockIndex 200), mark142, mark200, template408, [
       (EN.Certificate.SharedKeys.v43993, maskMove448), (EN.Certificate.SharedKeys.v44253,
       maskMove1195)]⟩,
     ⟨(blockIndex 142), (blockIndex 201), mark142, mark201, template408, [
       (EN.Certificate.SharedKeys.v43974, maskMove448), (EN.Certificate.SharedKeys.v44231,
       maskMove1195)]⟩,
     ⟨(blockIndex 142), (blockIndex 202), mark142, mark202, template408, [
       (EN.Certificate.SharedKeys.v43996, maskMove448), (EN.Certificate.SharedKeys.v44257,
       maskMove1195)]⟩,
     ⟨(blockIndex 142), (blockIndex 203), mark142, mark203, template408, [
       (EN.Certificate.SharedKeys.v44000, maskMove448), (EN.Certificate.SharedKeys.v44259,
       maskMove1195)]⟩,
     ⟨(blockIndex 142), (blockIndex 204), mark142, mark204, template408, [
       (EN.Certificate.SharedKeys.v43998, maskMove448), (EN.Certificate.SharedKeys.v44258,
       maskMove1195)]⟩,
     ⟨(blockIndex 142), (blockIndex 205), mark142, mark205, template408, [
       (EN.Certificate.SharedKeys.v43994, maskMove448), (EN.Certificate.SharedKeys.v44254,
       maskMove1195)]⟩,
     ⟨(blockIndex 142), (blockIndex 206), mark142, mark206, template408, [
       (EN.Certificate.SharedKeys.v43995, maskMove448), (EN.Certificate.SharedKeys.v44255,
       maskMove1195)]⟩,
     ⟨(blockIndex 142), (blockIndex 207), mark142, mark207, template409, [
       (EN.Certificate.SharedKeys.v41512, maskMove454), (EN.Certificate.SharedKeys.v42902,
       maskMove1199)]⟩,
     ⟨(blockIndex 142), (blockIndex 208), mark142, mark208, template409, [
       (EN.Certificate.SharedKeys.v41515, maskMove454), (EN.Certificate.SharedKeys.v42905,
       maskMove1199)]⟩,
     ⟨(blockIndex 142), (blockIndex 209), mark142, mark209, template409, [
       (EN.Certificate.SharedKeys.v41520, maskMove454), (EN.Certificate.SharedKeys.v42908,
       maskMove1199)]⟩,
     ⟨(blockIndex 142), (blockIndex 210), mark142, mark210, template409, [
       (EN.Certificate.SharedKeys.v41493, maskMove454), (EN.Certificate.SharedKeys.v42897,
       maskMove1199)]⟩,
     ⟨(blockIndex 142), (blockIndex 211), mark142, mark211, template409, [
       (EN.Certificate.SharedKeys.v41514, maskMove454), (EN.Certificate.SharedKeys.v42904,
       maskMove1199)]⟩,
     ⟨(blockIndex 142), (blockIndex 212), mark142, mark212, template409, [
       (EN.Certificate.SharedKeys.v41513, maskMove454), (EN.Certificate.SharedKeys.v42903,
       maskMove1199)]⟩,
     ⟨(blockIndex 142), (blockIndex 213), mark142, mark213, template409, [
       (EN.Certificate.SharedKeys.v41517, maskMove454), (EN.Certificate.SharedKeys.v42907,
       maskMove1199)]⟩,
     ⟨(blockIndex 142), (blockIndex 214), mark142, mark214, template409, [
       (EN.Certificate.SharedKeys.v41516, maskMove454), (EN.Certificate.SharedKeys.v42906,
       maskMove1199)]⟩,
     ⟨(blockIndex 142), (blockIndex 215), mark142, mark215, template409, [
       (EN.Certificate.SharedKeys.v41521, maskMove454), (EN.Certificate.SharedKeys.v42909,
       maskMove1199)]⟩,
     ⟨(blockIndex 142), (blockIndex 216), mark142, mark216, template410, [
       (EN.Certificate.SharedKeys.v44239, maskMove464), (EN.Certificate.SharedKeys.v44578,
       maskMove1209)]⟩,
     ⟨(blockIndex 142), (blockIndex 217), mark142, mark217, template410, [
       (EN.Certificate.SharedKeys.v44240, maskMove464), (EN.Certificate.SharedKeys.v44579,
       maskMove1209)]⟩,
     ⟨(blockIndex 142), (blockIndex 218), mark142, mark218, template410, [
       (EN.Certificate.SharedKeys.v44242, maskMove464), (EN.Certificate.SharedKeys.v44580,
       maskMove1209)]⟩,
     ⟨(blockIndex 142), (blockIndex 219), mark142, mark219, template410, [
       (EN.Certificate.SharedKeys.v44230, maskMove464), (EN.Certificate.SharedKeys.v44574,
       maskMove1209)]⟩,
     ⟨(blockIndex 142), (blockIndex 220), mark142, mark220, template410, [
       (EN.Certificate.SharedKeys.v44246, maskMove464), (EN.Certificate.SharedKeys.v44584,
       maskMove1209)]⟩,
     ⟨(blockIndex 142), (blockIndex 221), mark142, mark221, template410, [
       (EN.Certificate.SharedKeys.v44248, maskMove464), (EN.Certificate.SharedKeys.v44585,
       maskMove1209)]⟩] (by checked_rfl)

end Representatives17120

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives17152


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0012

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 142), (blockIndex 222), mark142, mark222, template410, [
      (EN.Certificate.SharedKeys.v44243, maskMove464), (EN.Certificate.SharedKeys.v44581,
      maskMove1209)]⟩,
     ⟨(blockIndex 142), (blockIndex 223), mark142, mark223, template410, [
       (EN.Certificate.SharedKeys.v44250, maskMove464), (EN.Certificate.SharedKeys.v44587,
       maskMove1209)]⟩,
     ⟨(blockIndex 142), (blockIndex 224), mark142, mark224, template410, [
       (EN.Certificate.SharedKeys.v44244, maskMove464), (EN.Certificate.SharedKeys.v44582,
       maskMove1209)]⟩,
     ⟨(blockIndex 142), (blockIndex 225), mark142, mark225, template410, [
       (EN.Certificate.SharedKeys.v44245, maskMove464), (EN.Certificate.SharedKeys.v44583,
       maskMove1209)]⟩,
     ⟨(blockIndex 142), (blockIndex 226), mark142, mark226, template411, [
       (EN.Certificate.SharedKeys.v44033, maskMove558), (EN.Certificate.SharedKeys.v44349,
       maskMove1325)]⟩,
     ⟨(blockIndex 142), (blockIndex 227), mark142, mark227, template411, [
       (EN.Certificate.SharedKeys.v44034, maskMove558), (EN.Certificate.SharedKeys.v44350,
       maskMove1325)]⟩,
     ⟨(blockIndex 142), (blockIndex 228), mark142, mark228, template411, [
       (EN.Certificate.SharedKeys.v44035, maskMove558), (EN.Certificate.SharedKeys.v44351,
       maskMove1325)]⟩,
     ⟨(blockIndex 142), (blockIndex 229), mark142, mark229, template411, [
       (EN.Certificate.SharedKeys.v44040, maskMove558), (EN.Certificate.SharedKeys.v44360,
       maskMove1325)]⟩,
     ⟨(blockIndex 142), (blockIndex 230), mark142, mark230, template411, [
       (EN.Certificate.SharedKeys.v44038, maskMove562), (EN.Certificate.SharedKeys.v44358,
       maskMove1325)]⟩,
     ⟨(blockIndex 142), (blockIndex 231), mark142, mark231, template411, [
       (EN.Certificate.SharedKeys.v44039, maskMove564), (EN.Certificate.SharedKeys.v44359,
       maskMove1325)]⟩,
     ⟨(blockIndex 142), (blockIndex 232), mark142, mark232, template411, [
       (EN.Certificate.SharedKeys.v44036, maskMove558), (EN.Certificate.SharedKeys.v44353,
       maskMove1325)]⟩,
     ⟨(blockIndex 142), (blockIndex 233), mark142, mark233, template411, [
       (EN.Certificate.SharedKeys.v44037, maskMove558), (EN.Certificate.SharedKeys.v44354,
       maskMove1325)]⟩,
     ⟨(blockIndex 142), (blockIndex 234), mark142, mark234, template412, [
       (EN.Certificate.SharedKeys.v44057, maskMove568), (EN.Certificate.SharedKeys.v44421,
       maskMove1333)]⟩,
     ⟨(blockIndex 142), (blockIndex 235), mark142, mark235, template412, [
       (EN.Certificate.SharedKeys.v44058, maskMove568), (EN.Certificate.SharedKeys.v44422,
       maskMove1333)]⟩,
     ⟨(blockIndex 142), (blockIndex 236), mark142, mark236, template412, [
       (EN.Certificate.SharedKeys.v44059, maskMove568), (EN.Certificate.SharedKeys.v44423,
       maskMove1333)]⟩,
     ⟨(blockIndex 142), (blockIndex 237), mark142, mark237, template412, [
       (EN.Certificate.SharedKeys.v44051, maskMove568), (EN.Certificate.SharedKeys.v44402,
       maskMove1333)]⟩,
     ⟨(blockIndex 142), (blockIndex 238), mark142, mark238, template412, [
       (EN.Certificate.SharedKeys.v44064, maskMove568), (EN.Certificate.SharedKeys.v44432,
       maskMove1333)]⟩,
     ⟨(blockIndex 142), (blockIndex 239), mark142, mark239, template412, [
       (EN.Certificate.SharedKeys.v44062, maskMove568), (EN.Certificate.SharedKeys.v44430,
       maskMove1333)]⟩,
     ⟨(blockIndex 142), (blockIndex 240), mark142, mark240, template412, [
       (EN.Certificate.SharedKeys.v44063, maskMove568), (EN.Certificate.SharedKeys.v44431,
       maskMove1333)]⟩,
     ⟨(blockIndex 142), (blockIndex 241), mark142, mark241, template412, [
       (EN.Certificate.SharedKeys.v44060, maskMove568), (EN.Certificate.SharedKeys.v44425,
       maskMove1333)]⟩,
     ⟨(blockIndex 142), (blockIndex 242), mark142, mark242, template412, [
       (EN.Certificate.SharedKeys.v44061, maskMove568), (EN.Certificate.SharedKeys.v44426,
       maskMove1333)]⟩,
     ⟨(blockIndex 142), (blockIndex 243), mark142, mark243, template413, [
       (EN.Certificate.SharedKeys.v44339, maskMove574), (EN.Certificate.SharedKeys.v44598,
       maskMove1337)]⟩,
     ⟨(blockIndex 142), (blockIndex 244), mark142, mark244, template413, [
       (EN.Certificate.SharedKeys.v44340, maskMove574), (EN.Certificate.SharedKeys.v44600,
       maskMove1337)]⟩,
     ⟨(blockIndex 142), (blockIndex 245), mark142, mark245, template413, [
       (EN.Certificate.SharedKeys.v44341, maskMove574), (EN.Certificate.SharedKeys.v44601,
       maskMove1337)]⟩,
     ⟨(blockIndex 142), (blockIndex 246), mark142, mark246, template413, [
       (EN.Certificate.SharedKeys.v44346, maskMove574), (EN.Certificate.SharedKeys.v44608,
       maskMove1337)]⟩,
     ⟨(blockIndex 142), (blockIndex 247), mark142, mark247, template413, [
       (EN.Certificate.SharedKeys.v44345, maskMove574), (EN.Certificate.SharedKeys.v44607,
       maskMove1337)]⟩,
     ⟨(blockIndex 142), (blockIndex 248), mark142, mark248, template413, [
       (EN.Certificate.SharedKeys.v44342, maskMove574), (EN.Certificate.SharedKeys.v44602,
       maskMove1337)]⟩,
     ⟨(blockIndex 142), (blockIndex 249), mark142, mark249, template413, [
       (EN.Certificate.SharedKeys.v44347, maskMove574), (EN.Certificate.SharedKeys.v44611,
       maskMove1337)]⟩,
     ⟨(blockIndex 142), (blockIndex 250), mark142, mark250, template413, [
       (EN.Certificate.SharedKeys.v44343, maskMove574), (EN.Certificate.SharedKeys.v44604,
       maskMove1337)]⟩,
     ⟨(blockIndex 142), (blockIndex 251), mark142, mark251, template413, [
       (EN.Certificate.SharedKeys.v44344, maskMove574), (EN.Certificate.SharedKeys.v44605,
       maskMove1337)]⟩,
     ⟨(blockIndex 142), (blockIndex 252), mark142, mark252, template414, [
       (EN.Certificate.SharedKeys.v44411, maskMove578), (EN.Certificate.SharedKeys.v44642,
       maskMove1343)]⟩,
     ⟨(blockIndex 142), (blockIndex 253), mark142, mark253, template414, [
       (EN.Certificate.SharedKeys.v44412, maskMove578), (EN.Certificate.SharedKeys.v44644,
       maskMove1343)]⟩] (by checked_rfl)

end Representatives17152

namespace Representatives17184


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0012

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0013

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 142), (blockIndex 254), mark142, mark254, template414, [
      (EN.Certificate.SharedKeys.v44413, maskMove578), (EN.Certificate.SharedKeys.v44645,
      maskMove1343)]⟩,
     ⟨(blockIndex 142), (blockIndex 255), mark142, mark255, template414, [
       (EN.Certificate.SharedKeys.v44401, maskMove578), (EN.Certificate.SharedKeys.v44636,
       maskMove1343)]⟩,
     ⟨(blockIndex 142), (blockIndex 256), mark142, mark256, template414, [
       (EN.Certificate.SharedKeys.v44418, maskMove578), (EN.Certificate.SharedKeys.v44652,
       maskMove1343)]⟩,
     ⟨(blockIndex 142), (blockIndex 257), mark142, mark257, template414, [
       (EN.Certificate.SharedKeys.v44417, maskMove578), (EN.Certificate.SharedKeys.v44651,
       maskMove1343)]⟩,
     ⟨(blockIndex 142), (blockIndex 258), mark142, mark258, template414, [
       (EN.Certificate.SharedKeys.v44414, maskMove578), (EN.Certificate.SharedKeys.v44646,
       maskMove1343)]⟩,
     ⟨(blockIndex 142), (blockIndex 259), mark142, mark259, template414, [
       (EN.Certificate.SharedKeys.v44419, maskMove578), (EN.Certificate.SharedKeys.v44655,
       maskMove1343)]⟩,
     ⟨(blockIndex 142), (blockIndex 260), mark142, mark260, template414, [
       (EN.Certificate.SharedKeys.v44415, maskMove578), (EN.Certificate.SharedKeys.v44648,
       maskMove1343)]⟩,
     ⟨(blockIndex 142), (blockIndex 261), mark142, mark261, template414, [
       (EN.Certificate.SharedKeys.v44416, maskMove578), (EN.Certificate.SharedKeys.v44649,
       maskMove1343)]⟩,
     ⟨(blockIndex 142), (blockIndex 262), mark142, mark262, template415, [
       (EN.Certificate.SharedKeys.v44349, maskMove608), (EN.Certificate.SharedKeys.v44612,
       maskMove1380)]⟩,
     ⟨(blockIndex 142), (blockIndex 263), mark142, mark263, template415, [
       (EN.Certificate.SharedKeys.v44340, maskMove608), (EN.Certificate.SharedKeys.v44600,
       maskMove1380)]⟩,
     ⟨(blockIndex 142), (blockIndex 264), mark142, mark264, template415, [
       (EN.Certificate.SharedKeys.v44351, maskMove608), (EN.Certificate.SharedKeys.v44613,
       maskMove1380)]⟩,
     ⟨(blockIndex 142), (blockIndex 265), mark142, mark265, template415, [
       (EN.Certificate.SharedKeys.v44356, maskMove608), (EN.Certificate.SharedKeys.v44618,
       maskMove1380)]⟩,
     ⟨(blockIndex 142), (blockIndex 266), mark142, mark266, template415, [
       (EN.Certificate.SharedKeys.v44358, maskMove608), (EN.Certificate.SharedKeys.v44619,
       maskMove1380)]⟩,
     ⟨(blockIndex 142), (blockIndex 267), mark142, mark267, template415, [
       (EN.Certificate.SharedKeys.v44355, maskMove608), (EN.Certificate.SharedKeys.v44617,
       maskMove1380)]⟩,
     ⟨(blockIndex 142), (blockIndex 268), mark142, mark268, template415, [
       (EN.Certificate.SharedKeys.v44352, maskMove608), (EN.Certificate.SharedKeys.v44604,
       maskMove1382)]⟩,
     ⟨(blockIndex 142), (blockIndex 269), mark142, mark269, template415, [
       (EN.Certificate.SharedKeys.v44353, maskMove608), (EN.Certificate.SharedKeys.v44614,
       maskMove1380)]⟩,
     ⟨(blockIndex 142), (blockIndex 270), mark142, mark270, template415, [
       (EN.Certificate.SharedKeys.v44354, maskMove608), (EN.Certificate.SharedKeys.v44615,
       maskMove1380)]⟩,
     ⟨(blockIndex 142), (blockIndex 271), mark142, mark271, template416, [
       (EN.Certificate.SharedKeys.v44421, maskMove611), (EN.Certificate.SharedKeys.v44656,
       maskMove1386)]⟩,
     ⟨(blockIndex 142), (blockIndex 272), mark142, mark272, template416, [
       (EN.Certificate.SharedKeys.v44412, maskMove611), (EN.Certificate.SharedKeys.v44644,
       maskMove1386)]⟩,
     ⟨(blockIndex 142), (blockIndex 273), mark142, mark273, template416, [
       (EN.Certificate.SharedKeys.v44423, maskMove611), (EN.Certificate.SharedKeys.v44657,
       maskMove1386)]⟩,
     ⟨(blockIndex 142), (blockIndex 274), mark142, mark274, template416, [
       (EN.Certificate.SharedKeys.v44402, maskMove611), (EN.Certificate.SharedKeys.v44637,
       maskMove1386)]⟩,
     ⟨(blockIndex 142), (blockIndex 275), mark142, mark275, template416, [
       (EN.Certificate.SharedKeys.v44428, maskMove611), (EN.Certificate.SharedKeys.v44662,
       maskMove1386)]⟩,
     ⟨(blockIndex 142), (blockIndex 276), mark142, mark276, template416, [
       (EN.Certificate.SharedKeys.v44430, maskMove611), (EN.Certificate.SharedKeys.v44663,
       maskMove1386)]⟩,
     ⟨(blockIndex 142), (blockIndex 277), mark142, mark277, template416, [
       (EN.Certificate.SharedKeys.v44427, maskMove611), (EN.Certificate.SharedKeys.v44661,
       maskMove1386)]⟩,
     ⟨(blockIndex 142), (blockIndex 278), mark142, mark278, template416, [
       (EN.Certificate.SharedKeys.v44424, maskMove611), (EN.Certificate.SharedKeys.v44648,
       maskMove1388)]⟩,
     ⟨(blockIndex 142), (blockIndex 279), mark142, mark279, template416, [
       (EN.Certificate.SharedKeys.v44425, maskMove611), (EN.Certificate.SharedKeys.v44658,
       maskMove1386)]⟩,
     ⟨(blockIndex 142), (blockIndex 280), mark142, mark280, template416, [
       (EN.Certificate.SharedKeys.v44426, maskMove611), (EN.Certificate.SharedKeys.v44659,
       maskMove1386)]⟩,
     ⟨(blockIndex 142), (blockIndex 281), mark142, mark281, template417, [
       (EN.Certificate.SharedKeys.v44598, maskMove614), (EN.Certificate.SharedKeys.v44701,
       maskMove1394)]⟩,
     ⟨(blockIndex 142), (blockIndex 282), mark142, mark282, template417, [
       (EN.Certificate.SharedKeys.v44599, maskMove614), (EN.Certificate.SharedKeys.v44702,
       maskMove1394)]⟩,
     ⟨(blockIndex 142), (blockIndex 283), mark142, mark283, template417, [
       (EN.Certificate.SharedKeys.v44601, maskMove614), (EN.Certificate.SharedKeys.v44703,
       maskMove1394)]⟩,
     ⟨(blockIndex 142), (blockIndex 284), mark142, mark284, template417, [
       (EN.Certificate.SharedKeys.v44606, maskMove614), (EN.Certificate.SharedKeys.v44704,
       maskMove1394)]⟩,
     ⟨(blockIndex 142), (blockIndex 285), mark142, mark285, template417, [
       (EN.Certificate.SharedKeys.v44607, maskMove614), (EN.Certificate.SharedKeys.v44705,
       maskMove1394)]⟩] (by checked_rfl)

end Representatives17184

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives17216


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0012

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0013

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 142), (blockIndex 286), mark142, mark286, template417, [
      (EN.Certificate.SharedKeys.v44602, maskMove614), (EN.Certificate.SharedKeys.v44683,
      maskMove1394)]⟩,
     ⟨(blockIndex 142), (blockIndex 287), mark142, mark287, template417, [
       (EN.Certificate.SharedKeys.v44609, maskMove614), (EN.Certificate.SharedKeys.v44707,
       maskMove1394)]⟩,
     ⟨(blockIndex 142), (blockIndex 288), mark142, mark288, template417, [
       (EN.Certificate.SharedKeys.v44603, maskMove614), (EN.Certificate.SharedKeys.v44684,
       maskMove1396)]⟩,
     ⟨(blockIndex 142), (blockIndex 289), mark142, mark289, template417, [
       (EN.Certificate.SharedKeys.v44604, maskMove614), (EN.Certificate.SharedKeys.v44692,
       maskMove1394)]⟩,
     ⟨(blockIndex 142), (blockIndex 290), mark142, mark290, template417, [
       (EN.Certificate.SharedKeys.v44605, maskMove614), (EN.Certificate.SharedKeys.v44697,
       maskMove1394)]⟩,
     ⟨(blockIndex 142), (blockIndex 291), mark142, mark291, template418, [
       (EN.Certificate.SharedKeys.v44642, maskMove620), (EN.Certificate.SharedKeys.v44747,
       maskMove1402)]⟩,
     ⟨(blockIndex 142), (blockIndex 292), mark142, mark292, template418, [
       (EN.Certificate.SharedKeys.v44643, maskMove620), (EN.Certificate.SharedKeys.v44748,
       maskMove1402)]⟩,
     ⟨(blockIndex 142), (blockIndex 293), mark142, mark293, template418, [
       (EN.Certificate.SharedKeys.v44645, maskMove620), (EN.Certificate.SharedKeys.v44749,
       maskMove1402)]⟩,
     ⟨(blockIndex 142), (blockIndex 294), mark142, mark294, template418, [
       (EN.Certificate.SharedKeys.v44636, maskMove620), (EN.Certificate.SharedKeys.v44721,
       maskMove1402)]⟩,
     ⟨(blockIndex 142), (blockIndex 295), mark142, mark295, template418, [
       (EN.Certificate.SharedKeys.v44650, maskMove620), (EN.Certificate.SharedKeys.v44750,
       maskMove1402)]⟩,
     ⟨(blockIndex 142), (blockIndex 296), mark142, mark296, template418, [
       (EN.Certificate.SharedKeys.v44651, maskMove620), (EN.Certificate.SharedKeys.v44751,
       maskMove1402)]⟩,
     ⟨(blockIndex 142), (blockIndex 297), mark142, mark297, template418, [
       (EN.Certificate.SharedKeys.v44646, maskMove620), (EN.Certificate.SharedKeys.v44729,
       maskMove1402)]⟩,
     ⟨(blockIndex 142), (blockIndex 298), mark142, mark298, template418, [
       (EN.Certificate.SharedKeys.v44653, maskMove620), (EN.Certificate.SharedKeys.v44753,
       maskMove1402)]⟩,
     ⟨(blockIndex 142), (blockIndex 299), mark142, mark299, template418, [
       (EN.Certificate.SharedKeys.v44647, maskMove620), (EN.Certificate.SharedKeys.v44730,
       maskMove1404)]⟩,
     ⟨(blockIndex 142), (blockIndex 300), mark142, mark300, template418, [
       (EN.Certificate.SharedKeys.v44648, maskMove620), (EN.Certificate.SharedKeys.v44738,
       maskMove1402)]⟩,
     ⟨(blockIndex 142), (blockIndex 301), mark142, mark301, template418, [
       (EN.Certificate.SharedKeys.v44649, maskMove620), (EN.Certificate.SharedKeys.v44743,
       maskMove1402)]⟩,
     ⟨(blockIndex 144), (blockIndex 144), mark144, mark144, template401, [
       (EN.Certificate.SharedKeys.v38084, maskMove274), (EN.Certificate.SharedKeys.v43710,
       maskMove1023)]⟩,
     ⟨(blockIndex 144), (blockIndex 145), mark144, mark145, template401, [
       (EN.Certificate.SharedKeys.v38077, maskMove275), (EN.Certificate.SharedKeys.v43705,
       maskMove1030)]⟩,
     ⟨(blockIndex 144), (blockIndex 146), mark144, mark146, template401, [
       (EN.Certificate.SharedKeys.v38085, maskMove274), (EN.Certificate.SharedKeys.v43711,
       maskMove1023)]⟩,
     ⟨(blockIndex 144), (blockIndex 147), mark144, mark147, template401, [
       (EN.Certificate.SharedKeys.v38086, maskMove274), (EN.Certificate.SharedKeys.v43712,
       maskMove1023)]⟩,
     ⟨(blockIndex 144), (blockIndex 148), mark144, mark148, template401, [
       (EN.Certificate.SharedKeys.v38087, maskMove275), (EN.Certificate.SharedKeys.v43711,
       maskMove1026)]⟩,
     ⟨(blockIndex 144), (blockIndex 151), mark144, mark151, template401, [
       (EN.Certificate.SharedKeys.v38088, maskMove275), (EN.Certificate.SharedKeys.v43712,
       maskMove1030)]⟩,
     ⟨(blockIndex 144), (blockIndex 152), mark144, mark152, template402, [
       (EN.Certificate.SharedKeys.v12150, maskMove32)]⟩,
     ⟨(blockIndex 144), (blockIndex 153), mark144, mark153, template403, [
       (EN.Certificate.SharedKeys.v37855, maskMove391), (EN.Certificate.SharedKeys.v38646,
       maskMove1140)]⟩,
     ⟨(blockIndex 144), (blockIndex 156), mark144, mark156, template402, [
       (EN.Certificate.SharedKeys.v12182, maskMove32)]⟩,
     ⟨(blockIndex 144), (blockIndex 157), mark144, mark157, template403, [
       (EN.Certificate.SharedKeys.v37852, maskMove391), (EN.Certificate.SharedKeys.v38643,
       maskMove1140)]⟩,
     ⟨(blockIndex 144), (blockIndex 158), mark144, mark158, template402, [
       (EN.Certificate.SharedKeys.v12187, maskMove32)]⟩,
     ⟨(blockIndex 144), (blockIndex 159), mark144, mark159, template403, [
       (EN.Certificate.SharedKeys.v37854, maskMove391), (EN.Certificate.SharedKeys.v38645,
       maskMove1140)]⟩,
     ⟨(blockIndex 144), (blockIndex 160), mark144, mark160, template402, [
       (EN.Certificate.SharedKeys.v12193, maskMove32)]⟩,
     ⟨(blockIndex 144), (blockIndex 161), mark144, mark161, template403, [
       (EN.Certificate.SharedKeys.v37856, maskMove391), (EN.Certificate.SharedKeys.v38647,
       maskMove1140)]⟩,
     ⟨(blockIndex 144), (blockIndex 164), mark144, mark164, template403, [
       (EN.Certificate.SharedKeys.v37853, maskMove391), (EN.Certificate.SharedKeys.v38644,
       maskMove1140)]⟩,
     ⟨(blockIndex 144), (blockIndex 165), mark144, mark165, template404, [
       (EN.Certificate.SharedKeys.v43777, maskMove401), (EN.Certificate.SharedKeys.v43993,
       maskMove1144)]⟩] (by checked_rfl)

end Representatives17216

namespace Representatives17248


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0012

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 144), (blockIndex 167), mark144, mark167, template404, [
      (EN.Certificate.SharedKeys.v43776, maskMove401), (EN.Certificate.SharedKeys.v44002,
      maskMove1144)]⟩,
     ⟨(blockIndex 144), (blockIndex 168), mark144, mark168, template404, [
       (EN.Certificate.SharedKeys.v43778, maskMove401), (EN.Certificate.SharedKeys.v43975,
       maskMove1144)]⟩,
     ⟨(blockIndex 144), (blockIndex 169), mark144, mark169, template404, [
       (EN.Certificate.SharedKeys.v43780, maskMove401), (EN.Certificate.SharedKeys.v44007,
       maskMove1144)]⟩,
     ⟨(blockIndex 144), (blockIndex 170), mark144, mark170, template404, [
       (EN.Certificate.SharedKeys.v43781, maskMove401), (EN.Certificate.SharedKeys.v44008,
       maskMove1144)]⟩,
     ⟨(blockIndex 144), (blockIndex 172), mark144, mark172, template404, [
       (EN.Certificate.SharedKeys.v43779, maskMove401), (EN.Certificate.SharedKeys.v44004,
       maskMove1144)]⟩,
     ⟨(blockIndex 144), (blockIndex 173), mark144, mark173, template405, [
       (EN.Certificate.SharedKeys.v38625, maskMove410), (EN.Certificate.SharedKeys.v41520,
       maskMove1148)]⟩,
     ⟨(blockIndex 144), (blockIndex 174), mark144, mark174, template405, [
       (EN.Certificate.SharedKeys.v38646, maskMove410), (EN.Certificate.SharedKeys.v41538,
       maskMove1148)]⟩,
     ⟨(blockIndex 144), (blockIndex 175), mark144, mark175, template405, [
       (EN.Certificate.SharedKeys.v38643, maskMove410), (EN.Certificate.SharedKeys.v41543,
       maskMove1148)]⟩,
     ⟨(blockIndex 144), (blockIndex 176), mark144, mark176, template405, [
       (EN.Certificate.SharedKeys.v38615, maskMove410), (EN.Certificate.SharedKeys.v41510,
       maskMove1148)]⟩,
     ⟨(blockIndex 144), (blockIndex 177), mark144, mark177, template405, [
       (EN.Certificate.SharedKeys.v38632, maskMove410), (EN.Certificate.SharedKeys.v41534,
       maskMove1148)]⟩,
     ⟨(blockIndex 144), (blockIndex 178), mark144, mark178, template405, [
       (EN.Certificate.SharedKeys.v38638, maskMove410), (EN.Certificate.SharedKeys.v41528,
       maskMove1148)]⟩,
     ⟨(blockIndex 144), (blockIndex 179), mark144, mark179, template405, [
       (EN.Certificate.SharedKeys.v38647, maskMove410), (EN.Certificate.SharedKeys.v41541,
       maskMove1148)]⟩,
     ⟨(blockIndex 144), (blockIndex 180), mark144, mark180, template405, [
       (EN.Certificate.SharedKeys.v38644, maskMove410), (EN.Certificate.SharedKeys.v41544,
       maskMove1148)]⟩,
     ⟨(blockIndex 144), (blockIndex 181), mark144, mark181, template406, [
       (EN.Certificate.SharedKeys.v43984, maskMove414), (EN.Certificate.SharedKeys.v44242,
       maskMove1152)]⟩,
     ⟨(blockIndex 144), (blockIndex 182), mark144, mark182, template406, [
       (EN.Certificate.SharedKeys.v43993, maskMove414), (EN.Certificate.SharedKeys.v44253,
       maskMove1152)]⟩,
     ⟨(blockIndex 144), (blockIndex 183), mark144, mark183, template406, [
       (EN.Certificate.SharedKeys.v44002, maskMove414), (EN.Certificate.SharedKeys.v44260,
       maskMove1152)]⟩,
     ⟨(blockIndex 144), (blockIndex 184), mark144, mark184, template406, [
       (EN.Certificate.SharedKeys.v43975, maskMove414), (EN.Certificate.SharedKeys.v44232,
       maskMove1152)]⟩,
     ⟨(blockIndex 144), (blockIndex 185), mark144, mark185, template406, [
       (EN.Certificate.SharedKeys.v44005, maskMove414), (EN.Certificate.SharedKeys.v44264,
       maskMove1152)]⟩,
     ⟨(blockIndex 144), (blockIndex 186), mark144, mark186, template406, [
       (EN.Certificate.SharedKeys.v44006, maskMove414), (EN.Certificate.SharedKeys.v44265,
       maskMove1152)]⟩,
     ⟨(blockIndex 144), (blockIndex 187), mark144, mark187, template406, [
       (EN.Certificate.SharedKeys.v44003, maskMove414), (EN.Certificate.SharedKeys.v44261,
       maskMove1152)]⟩,
     ⟨(blockIndex 144), (blockIndex 188), mark144, mark188, template406, [
       (EN.Certificate.SharedKeys.v44008, maskMove414), (EN.Certificate.SharedKeys.v44266,
       maskMove1152)]⟩,
     ⟨(blockIndex 144), (blockIndex 189), mark144, mark189, template406, [
       (EN.Certificate.SharedKeys.v44004, maskMove414), (EN.Certificate.SharedKeys.v44262,
       maskMove1152)]⟩,
     ⟨(blockIndex 144), (blockIndex 207), mark144, mark207, template409, [
       (EN.Certificate.SharedKeys.v41520, maskMove454), (EN.Certificate.SharedKeys.v42908,
       maskMove1199)]⟩,
     ⟨(blockIndex 144), (blockIndex 209), mark144, mark209, template409, [
       (EN.Certificate.SharedKeys.v41543, maskMove454), (EN.Certificate.SharedKeys.v42913,
       maskMove1199)]⟩,
     ⟨(blockIndex 144), (blockIndex 210), mark144, mark210, template409, [
       (EN.Certificate.SharedKeys.v41498, maskMove454), (EN.Certificate.SharedKeys.v42901,
       maskMove1199)]⟩,
     ⟨(blockIndex 144), (blockIndex 211), mark144, mark211, template409, [
       (EN.Certificate.SharedKeys.v41534, maskMove454), (EN.Certificate.SharedKeys.v42912,
       maskMove1199)]⟩,
     ⟨(blockIndex 144), (blockIndex 212), mark144, mark212, template409, [
       (EN.Certificate.SharedKeys.v41528, maskMove454), (EN.Certificate.SharedKeys.v42909,
       maskMove1203)]⟩,
     ⟨(blockIndex 144), (blockIndex 215), mark144, mark215, template409, [
       (EN.Certificate.SharedKeys.v41544, maskMove454), (EN.Certificate.SharedKeys.v42914,
       maskMove1199)]⟩,
     ⟨(blockIndex 144), (blockIndex 216), mark144, mark216, template410, [
       (EN.Certificate.SharedKeys.v44242, maskMove464), (EN.Certificate.SharedKeys.v44580,
       maskMove1209)]⟩,
     ⟨(blockIndex 144), (blockIndex 218), mark144, mark218, template410, [
       (EN.Certificate.SharedKeys.v44260, maskMove464), (EN.Certificate.SharedKeys.v44588,
       maskMove1209)]⟩,
     ⟨(blockIndex 144), (blockIndex 219), mark144, mark219, template410, [
       (EN.Certificate.SharedKeys.v44232, maskMove464), (EN.Certificate.SharedKeys.v44575,
       maskMove1209)]⟩,
     ⟨(blockIndex 144), (blockIndex 220), mark144, mark220, template410, [
       (EN.Certificate.SharedKeys.v44263, maskMove464), (EN.Certificate.SharedKeys.v44590,
       maskMove1209)]⟩] (by checked_rfl)

end Representatives17248

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives1728


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0002

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 11), (blockIndex 12), mark11, mark12, template73, [
      (EN.Certificate.SharedKeys.v16159, maskMove81), (EN.Certificate.SharedKeys.v21711,
      maskMove831)]⟩,
     ⟨(blockIndex 11), (blockIndex 13), mark11, mark13, template74, [
       (EN.Certificate.SharedKeys.v04612, maskMove2)]⟩,
     ⟨(blockIndex 11), (blockIndex 14), mark11, mark14, template73, [
       (EN.Certificate.SharedKeys.v16160, maskMove80), (EN.Certificate.SharedKeys.v21724,
       maskMove830)]⟩,
     ⟨(blockIndex 11), (blockIndex 15), mark11, mark15, template74, [
       (EN.Certificate.SharedKeys.v04619, maskMove2)]⟩,
     ⟨(blockIndex 11), (blockIndex 16), mark11, mark16, template73, [
       (EN.Certificate.SharedKeys.v16161, maskMove80), (EN.Certificate.SharedKeys.v21725,
       maskMove830)]⟩,
     ⟨(blockIndex 11), (blockIndex 19), mark11, mark19, template75, [
       (EN.Certificate.SharedKeys.v04576, maskMove2)]⟩,
     ⟨(blockIndex 11), (blockIndex 20), mark11, mark20, template76, [
       (EN.Certificate.SharedKeys.v16439, maskMove85), (EN.Certificate.SharedKeys.v22229,
       maskMove832)]⟩,
     ⟨(blockIndex 11), (blockIndex 21), mark11, mark21, template75, [
       (EN.Certificate.SharedKeys.v04575, maskMove4)]⟩,
     ⟨(blockIndex 11), (blockIndex 22), mark11, mark22, template76, [
       (EN.Certificate.SharedKeys.v16445, maskMove85), (EN.Certificate.SharedKeys.v22237,
       maskMove832)]⟩,
     ⟨(blockIndex 11), (blockIndex 23), mark11, mark23, template75, [
       (EN.Certificate.SharedKeys.v04600, maskMove4)]⟩,
     ⟨(blockIndex 11), (blockIndex 24), mark11, mark24, template76, [
       (EN.Certificate.SharedKeys.v16450, maskMove85), (EN.Certificate.SharedKeys.v22250,
       maskMove832)]⟩,
     ⟨(blockIndex 11), (blockIndex 25), mark11, mark25, template75, [
       (EN.Certificate.SharedKeys.v04611, maskMove4)]⟩,
     ⟨(blockIndex 11), (blockIndex 26), mark11, mark26, template76, [
       (EN.Certificate.SharedKeys.v16452, maskMove85), (EN.Certificate.SharedKeys.v22253,
       maskMove832)]⟩,
     ⟨(blockIndex 11), (blockIndex 27), mark11, mark27, template75, [
       (EN.Certificate.SharedKeys.v04618, maskMove2)]⟩,
     ⟨(blockIndex 11), (blockIndex 28), mark11, mark28, template76, [
       (EN.Certificate.SharedKeys.v16453, maskMove85), (EN.Certificate.SharedKeys.v22254,
       maskMove832)]⟩,
     ⟨(blockIndex 11), (blockIndex 29), mark11, mark29, template76, [
       (EN.Certificate.SharedKeys.v16454, maskMove85), (EN.Certificate.SharedKeys.v22251,
       maskMove832)]⟩,
     ⟨(blockIndex 11), (blockIndex 30), mark11, mark30, template75, [
       (EN.Certificate.SharedKeys.v04617, maskMove4)]⟩,
     ⟨(blockIndex 11), (blockIndex 31), mark11, mark31, template76, [
       (EN.Certificate.SharedKeys.v16455, maskMove85), (EN.Certificate.SharedKeys.v22255,
       maskMove832)]⟩,
     ⟨(blockIndex 11), (blockIndex 32), mark11, mark32, template77, [
       (EN.Certificate.SharedKeys.v16582, maskMove87), (EN.Certificate.SharedKeys.v22284,
       maskMove833)]⟩,
     ⟨(blockIndex 11), (blockIndex 33), mark11, mark33, template77, [
       (EN.Certificate.SharedKeys.v16589, maskMove87), (EN.Certificate.SharedKeys.v22292,
       maskMove833)]⟩,
     ⟨(blockIndex 11), (blockIndex 34), mark11, mark34, template77, [
       (EN.Certificate.SharedKeys.v16600, maskMove87), (EN.Certificate.SharedKeys.v22305,
       maskMove833)]⟩,
     ⟨(blockIndex 11), (blockIndex 35), mark11, mark35, template77, [
       (EN.Certificate.SharedKeys.v16595, maskMove87), (EN.Certificate.SharedKeys.v22275,
       maskMove833)]⟩,
     ⟨(blockIndex 11), (blockIndex 36), mark11, mark36, template77, [
       (EN.Certificate.SharedKeys.v16602, maskMove87), (EN.Certificate.SharedKeys.v22308,
       maskMove833)]⟩,
     ⟨(blockIndex 11), (blockIndex 37), mark11, mark37, template77, [
       (EN.Certificate.SharedKeys.v16603, maskMove87), (EN.Certificate.SharedKeys.v22309,
       maskMove833)]⟩,
     ⟨(blockIndex 11), (blockIndex 38), mark11, mark38, template77, [
       (EN.Certificate.SharedKeys.v16604, maskMove87), (EN.Certificate.SharedKeys.v22306,
       maskMove833)]⟩,
     ⟨(blockIndex 11), (blockIndex 39), mark11, mark39, template77, [
       (EN.Certificate.SharedKeys.v16605, maskMove87), (EN.Certificate.SharedKeys.v22310,
       maskMove833)]⟩,
     ⟨(blockIndex 11), (blockIndex 61), mark11, mark61, template81, [
       (EN.Certificate.SharedKeys.v17753, maskMove102), (EN.Certificate.SharedKeys.v22812,
       maskMove847)]⟩,
     ⟨(blockIndex 11), (blockIndex 63), mark11, mark63, template81, [
       (EN.Certificate.SharedKeys.v17757, maskMove102), (EN.Certificate.SharedKeys.v22825,
       maskMove847)]⟩,
     ⟨(blockIndex 11), (blockIndex 64), mark11, mark64, template81, [
       (EN.Certificate.SharedKeys.v17759, maskMove102), (EN.Certificate.SharedKeys.v22828,
       maskMove847)]⟩,
     ⟨(blockIndex 11), (blockIndex 65), mark11, mark65, template81, [
       (EN.Certificate.SharedKeys.v17760, maskMove102), (EN.Certificate.SharedKeys.v22829,
       maskMove847)]⟩,
     ⟨(blockIndex 11), (blockIndex 66), mark11, mark66, template81, [
       (EN.Certificate.SharedKeys.v17760, maskMove104), (EN.Certificate.SharedKeys.v22826,
       maskMove847)]⟩,
     ⟨(blockIndex 11), (blockIndex 69), mark11, mark69, template82, [
       (EN.Certificate.SharedKeys.v17826, maskMove107), (EN.Certificate.SharedKeys.v22854,
       maskMove849)]⟩] (by checked_rfl)

end Representatives1728

namespace Representatives1760


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part000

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
    [⟨(blockIndex 11), (blockIndex 71), mark11, mark71, template82, [
      (EN.Certificate.SharedKeys.v17837, maskMove107), (EN.Certificate.SharedKeys.v22867,
      maskMove849)]⟩,
     ⟨(blockIndex 11), (blockIndex 72), mark11, mark72, template82, [
       (EN.Certificate.SharedKeys.v17833, maskMove107), (EN.Certificate.SharedKeys.v22846,
       maskMove849)]⟩,
     ⟨(blockIndex 11), (blockIndex 73), mark11, mark73, template82, [
       (EN.Certificate.SharedKeys.v17839, maskMove107), (EN.Certificate.SharedKeys.v22870,
       maskMove849)]⟩,
     ⟨(blockIndex 11), (blockIndex 74), mark11, mark74, template82, [
       (EN.Certificate.SharedKeys.v17841, maskMove107), (EN.Certificate.SharedKeys.v22871,
       maskMove849)]⟩,
     ⟨(blockIndex 11), (blockIndex 75), mark11, mark75, template82, [
       (EN.Certificate.SharedKeys.v17840, maskMove107), (EN.Certificate.SharedKeys.v22868,
       maskMove849)]⟩,
     ⟨(blockIndex 11), (blockIndex 78), mark11, mark78, template83, [
       (EN.Certificate.SharedKeys.v04574, maskMove2)]⟩,
     ⟨(blockIndex 11), (blockIndex 79), mark11, mark79, template84, [
       (EN.Certificate.SharedKeys.v16468, maskMove128), (EN.Certificate.SharedKeys.v22329,
       maskMove864)]⟩,
     ⟨(blockIndex 11), (blockIndex 82), mark11, mark82, template83, [
       (EN.Certificate.SharedKeys.v04599, maskMove2)]⟩,
     ⟨(blockIndex 11), (blockIndex 83), mark11, mark83, template84, [
       (EN.Certificate.SharedKeys.v16473, maskMove128), (EN.Certificate.SharedKeys.v22341,
       maskMove864)]⟩,
     ⟨(blockIndex 11), (blockIndex 84), mark11, mark84, template83, [
       (EN.Certificate.SharedKeys.v04610, maskMove2)]⟩,
     ⟨(blockIndex 11), (blockIndex 85), mark11, mark85, template84, [
       (EN.Certificate.SharedKeys.v16477, maskMove128), (EN.Certificate.SharedKeys.v22345,
       maskMove864)]⟩,
     ⟨(blockIndex 11), (blockIndex 86), mark11, mark86, template83, [
       (EN.Certificate.SharedKeys.v04616, maskMove2)]⟩,
     ⟨(blockIndex 11), (blockIndex 87), mark11, mark87, template84, [
       (EN.Certificate.SharedKeys.v16475, maskMove128), (EN.Certificate.SharedKeys.v22344,
       maskMove864)]⟩,
     ⟨(blockIndex 11), (blockIndex 90), mark11, mark90, template84, [
       (EN.Certificate.SharedKeys.v16476, maskMove128), (EN.Certificate.SharedKeys.v22342,
       maskMove864)]⟩,
     ⟨(blockIndex 11), (blockIndex 91), mark11, mark91, template85, [
       (EN.Certificate.SharedKeys.v16619, maskMove131), (EN.Certificate.SharedKeys.v22368,
       maskMove866)]⟩,
     ⟨(blockIndex 11), (blockIndex 93), mark11, mark93, template85, [
       (EN.Certificate.SharedKeys.v16629, maskMove131), (EN.Certificate.SharedKeys.v22380,
       maskMove866)]⟩,
     ⟨(blockIndex 11), (blockIndex 94), mark11, mark94, template85, [
       (EN.Certificate.SharedKeys.v16625, maskMove131), (EN.Certificate.SharedKeys.v22360,
       maskMove866)]⟩,
     ⟨(blockIndex 11), (blockIndex 95), mark11, mark95, template85, [
       (EN.Certificate.SharedKeys.v16633, maskMove131), (EN.Certificate.SharedKeys.v22384,
       maskMove866)]⟩,
     ⟨(blockIndex 11), (blockIndex 96), mark11, mark96, template85, [
       (EN.Certificate.SharedKeys.v16631, maskMove131), (EN.Certificate.SharedKeys.v22383,
       maskMove866)]⟩,
     ⟨(blockIndex 11), (blockIndex 98), mark11, mark98, template85, [
       (EN.Certificate.SharedKeys.v16632, maskMove131), (EN.Certificate.SharedKeys.v22381,
       maskMove866)]⟩,
     ⟨(blockIndex 11), (blockIndex 99), mark11, mark99, template86, [
       (EN.Certificate.SharedKeys.v17788, maskMove139), (EN.Certificate.SharedKeys.v22958,
       maskMove872)]⟩,
     ⟨(blockIndex 11), (blockIndex 100), mark11, mark100, template86, [
       (EN.Certificate.SharedKeys.v17795, maskMove139), (EN.Certificate.SharedKeys.v22967,
       maskMove872)]⟩,
     ⟨(blockIndex 11), (blockIndex 101), mark11, mark101, template86, [
       (EN.Certificate.SharedKeys.v17801, maskMove139), (EN.Certificate.SharedKeys.v22982,
       maskMove872)]⟩,
     ⟨(blockIndex 11), (blockIndex 102), mark11, mark102, template86, [
       (EN.Certificate.SharedKeys.v17804, maskMove139), (EN.Certificate.SharedKeys.v22987,
       maskMove872)]⟩,
     ⟨(blockIndex 11), (blockIndex 103), mark11, mark103, template86, [
       (EN.Certificate.SharedKeys.v17803, maskMove139), (EN.Certificate.SharedKeys.v22986,
       maskMove872)]⟩,
     ⟨(blockIndex 11), (blockIndex 104), mark11, mark104, template86, [
       (EN.Certificate.SharedKeys.v17805, maskMove139), (EN.Certificate.SharedKeys.v22983,
       maskMove872)]⟩,
     ⟨(blockIndex 11), (blockIndex 105), mark11, mark105, template86, [
       (EN.Certificate.SharedKeys.v17806, maskMove139), (EN.Certificate.SharedKeys.v22988,
       maskMove872)]⟩,
     ⟨(blockIndex 11), (blockIndex 106), mark11, mark106, template86, [
       (EN.Certificate.SharedKeys.v17807, maskMove139), (EN.Certificate.SharedKeys.v22984,
       maskMove872)]⟩,
     ⟨(blockIndex 11), (blockIndex 107), mark11, mark107, template87, [
       (EN.Certificate.SharedKeys.v17869, maskMove141), (EN.Certificate.SharedKeys.v23024,
       maskMove873)]⟩,
     ⟨(blockIndex 11), (blockIndex 108), mark11, mark108, template87, [
       (EN.Certificate.SharedKeys.v17875, maskMove141), (EN.Certificate.SharedKeys.v23033,
       maskMove873)]⟩,
     ⟨(blockIndex 11), (blockIndex 109), mark11, mark109, template87, [
       (EN.Certificate.SharedKeys.v17881, maskMove141), (EN.Certificate.SharedKeys.v23048,
       maskMove873)]⟩,
     ⟨(blockIndex 11), (blockIndex 110), mark11, mark110, template87, [
       (EN.Certificate.SharedKeys.v17875, maskMove143), (EN.Certificate.SharedKeys.v23014,
       maskMove873)]⟩] (by checked_rfl)

end Representatives1760

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives17280


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0012

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 144), (blockIndex 221), mark144, mark221, template410, [
      (EN.Certificate.SharedKeys.v44265, maskMove464), (EN.Certificate.SharedKeys.v44591,
      maskMove1209)]⟩,
     ⟨(blockIndex 144), (blockIndex 222), mark144, mark222, template410, [
       (EN.Certificate.SharedKeys.v44261, maskMove464), (EN.Certificate.SharedKeys.v44583,
       maskMove1213)]⟩,
     ⟨(blockIndex 144), (blockIndex 225), mark144, mark225, template410, [
       (EN.Certificate.SharedKeys.v44262, maskMove464), (EN.Certificate.SharedKeys.v44589,
       maskMove1209)]⟩,
     ⟨(blockIndex 144), (blockIndex 226), mark144, mark226, template411, [
       (EN.Certificate.SharedKeys.v44035, maskMove558), (EN.Certificate.SharedKeys.v44351,
       maskMove1325)]⟩,
     ⟨(blockIndex 144), (blockIndex 228), mark144, mark228, template411, [
       (EN.Certificate.SharedKeys.v44042, maskMove558), (EN.Certificate.SharedKeys.v44361,
       maskMove1325)]⟩,
     ⟨(blockIndex 144), (blockIndex 229), mark144, mark229, template411, [
       (EN.Certificate.SharedKeys.v44045, maskMove558), (EN.Certificate.SharedKeys.v44368,
       maskMove1325)]⟩,
     ⟨(blockIndex 144), (blockIndex 230), mark144, mark230, template411, [
       (EN.Certificate.SharedKeys.v44036, maskMove562), (EN.Certificate.SharedKeys.v44367,
       maskMove1325)]⟩,
     ⟨(blockIndex 144), (blockIndex 232), mark144, mark232, template411, [
       (EN.Certificate.SharedKeys.v44043, maskMove562), (EN.Certificate.SharedKeys.v44363,
       maskMove1325)]⟩,
     ⟨(blockIndex 144), (blockIndex 233), mark144, mark233, template411, [
       (EN.Certificate.SharedKeys.v44044, maskMove558), (EN.Certificate.SharedKeys.v44364,
       maskMove1325)]⟩,
     ⟨(blockIndex 144), (blockIndex 234), mark144, mark234, template412, [
       (EN.Certificate.SharedKeys.v44059, maskMove568), (EN.Certificate.SharedKeys.v44423,
       maskMove1333)]⟩,
     ⟨(blockIndex 144), (blockIndex 236), mark144, mark236, template412, [
       (EN.Certificate.SharedKeys.v44066, maskMove568), (EN.Certificate.SharedKeys.v44433,
       maskMove1333)]⟩,
     ⟨(blockIndex 144), (blockIndex 237), mark144, mark237, template412, [
       (EN.Certificate.SharedKeys.v44052, maskMove568), (EN.Certificate.SharedKeys.v44403,
       maskMove1333)]⟩,
     ⟨(blockIndex 144), (blockIndex 238), mark144, mark238, template412, [
       (EN.Certificate.SharedKeys.v44070, maskMove568), (EN.Certificate.SharedKeys.v44440,
       maskMove1333)]⟩,
     ⟨(blockIndex 144), (blockIndex 239), mark144, mark239, template412, [
       (EN.Certificate.SharedKeys.v44069, maskMove568), (EN.Certificate.SharedKeys.v44439,
       maskMove1333)]⟩,
     ⟨(blockIndex 144), (blockIndex 241), mark144, mark241, template412, [
       (EN.Certificate.SharedKeys.v44067, maskMove568), (EN.Certificate.SharedKeys.v44435,
       maskMove1333)]⟩,
     ⟨(blockIndex 144), (blockIndex 242), mark144, mark242, template412, [
       (EN.Certificate.SharedKeys.v44068, maskMove568), (EN.Certificate.SharedKeys.v44436,
       maskMove1333)]⟩,
     ⟨(blockIndex 144), (blockIndex 243), mark144, mark243, template413, [
       (EN.Certificate.SharedKeys.v44341, maskMove574), (EN.Certificate.SharedKeys.v44601,
       maskMove1337)]⟩,
     ⟨(blockIndex 144), (blockIndex 244), mark144, mark244, template413, [
       (EN.Certificate.SharedKeys.v44351, maskMove574), (EN.Certificate.SharedKeys.v44613,
       maskMove1337)]⟩,
     ⟨(blockIndex 144), (blockIndex 245), mark144, mark245, template413, [
       (EN.Certificate.SharedKeys.v44361, maskMove574), (EN.Certificate.SharedKeys.v44620,
       maskMove1337)]⟩,
     ⟨(blockIndex 144), (blockIndex 246), mark144, mark246, template413, [
       (EN.Certificate.SharedKeys.v44366, maskMove574), (EN.Certificate.SharedKeys.v44624,
       maskMove1337)]⟩,
     ⟨(blockIndex 144), (blockIndex 247), mark144, mark247, template413, [
       (EN.Certificate.SharedKeys.v44365, maskMove574), (EN.Certificate.SharedKeys.v44623,
       maskMove1337)]⟩,
     ⟨(blockIndex 144), (blockIndex 248), mark144, mark248, template413, [
       (EN.Certificate.SharedKeys.v44362, maskMove574), (EN.Certificate.SharedKeys.v44605,
       maskMove1339)]⟩,
     ⟨(blockIndex 144), (blockIndex 249), mark144, mark249, template413, [
       (EN.Certificate.SharedKeys.v44367, maskMove574), (EN.Certificate.SharedKeys.v44625,
       maskMove1337)]⟩,
     ⟨(blockIndex 144), (blockIndex 250), mark144, mark250, template413, [
       (EN.Certificate.SharedKeys.v44363, maskMove574), (EN.Certificate.SharedKeys.v44615,
       maskMove1339)]⟩,
     ⟨(blockIndex 144), (blockIndex 251), mark144, mark251, template413, [
       (EN.Certificate.SharedKeys.v44364, maskMove574), (EN.Certificate.SharedKeys.v44621,
       maskMove1337)]⟩,
     ⟨(blockIndex 144), (blockIndex 252), mark144, mark252, template414, [
       (EN.Certificate.SharedKeys.v44413, maskMove578), (EN.Certificate.SharedKeys.v44645,
       maskMove1343)]⟩,
     ⟨(blockIndex 144), (blockIndex 253), mark144, mark253, template414, [
       (EN.Certificate.SharedKeys.v44423, maskMove578), (EN.Certificate.SharedKeys.v44657,
       maskMove1343)]⟩,
     ⟨(blockIndex 144), (blockIndex 254), mark144, mark254, template414, [
       (EN.Certificate.SharedKeys.v44433, maskMove578), (EN.Certificate.SharedKeys.v44664,
       maskMove1343)]⟩,
     ⟨(blockIndex 144), (blockIndex 255), mark144, mark255, template414, [
       (EN.Certificate.SharedKeys.v44403, maskMove578), (EN.Certificate.SharedKeys.v44638,
       maskMove1343)]⟩,
     ⟨(blockIndex 144), (blockIndex 256), mark144, mark256, template414, [
       (EN.Certificate.SharedKeys.v44438, maskMove578), (EN.Certificate.SharedKeys.v44668,
       maskMove1343)]⟩,
     ⟨(blockIndex 144), (blockIndex 257), mark144, mark257, template414, [
       (EN.Certificate.SharedKeys.v44437, maskMove578), (EN.Certificate.SharedKeys.v44667,
       maskMove1343)]⟩,
     ⟨(blockIndex 144), (blockIndex 258), mark144, mark258, template414, [
       (EN.Certificate.SharedKeys.v44434, maskMove578), (EN.Certificate.SharedKeys.v44649,
       maskMove1345)]⟩] (by checked_rfl)

end Representatives17280

namespace Representatives17312


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0012

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0013

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 144), (blockIndex 259), mark144, mark259, template414, [
      (EN.Certificate.SharedKeys.v44439, maskMove578), (EN.Certificate.SharedKeys.v44669,
      maskMove1343)]⟩,
     ⟨(blockIndex 144), (blockIndex 260), mark144, mark260, template414, [
       (EN.Certificate.SharedKeys.v44435, maskMove578), (EN.Certificate.SharedKeys.v44659,
       maskMove1345)]⟩,
     ⟨(blockIndex 144), (blockIndex 261), mark144, mark261, template414, [
       (EN.Certificate.SharedKeys.v44436, maskMove578), (EN.Certificate.SharedKeys.v44665,
       maskMove1343)]⟩,
     ⟨(blockIndex 144), (blockIndex 281), mark144, mark281, template417, [
       (EN.Certificate.SharedKeys.v44601, maskMove614), (EN.Certificate.SharedKeys.v44703,
       maskMove1394)]⟩,
     ⟨(blockIndex 144), (blockIndex 283), mark144, mark283, template417, [
       (EN.Certificate.SharedKeys.v44620, maskMove614), (EN.Certificate.SharedKeys.v44708,
       maskMove1394)]⟩,
     ⟨(blockIndex 144), (blockIndex 284), mark144, mark284, template417, [
       (EN.Certificate.SharedKeys.v44622, maskMove614), (EN.Certificate.SharedKeys.v44709,
       maskMove1394)]⟩,
     ⟨(blockIndex 144), (blockIndex 285), mark144, mark285, template417, [
       (EN.Certificate.SharedKeys.v44623, maskMove614), (EN.Certificate.SharedKeys.v44710,
       maskMove1394)]⟩,
     ⟨(blockIndex 144), (blockIndex 286), mark144, mark286, template417, [
       (EN.Certificate.SharedKeys.v44605, maskMove616), (EN.Certificate.SharedKeys.v44685,
       maskMove1394)]⟩,
     ⟨(blockIndex 144), (blockIndex 289), mark144, mark289, template417, [
       (EN.Certificate.SharedKeys.v44615, maskMove616), (EN.Certificate.SharedKeys.v44693,
       maskMove1394)]⟩,
     ⟨(blockIndex 144), (blockIndex 290), mark144, mark290, template417, [
       (EN.Certificate.SharedKeys.v44621, maskMove614), (EN.Certificate.SharedKeys.v44698,
       maskMove1394)]⟩,
     ⟨(blockIndex 144), (blockIndex 291), mark144, mark291, template418, [
       (EN.Certificate.SharedKeys.v44645, maskMove620), (EN.Certificate.SharedKeys.v44749,
       maskMove1402)]⟩,
     ⟨(blockIndex 144), (blockIndex 293), mark144, mark293, template418, [
       (EN.Certificate.SharedKeys.v44664, maskMove620), (EN.Certificate.SharedKeys.v44754,
       maskMove1402)]⟩,
     ⟨(blockIndex 144), (blockIndex 294), mark144, mark294, template418, [
       (EN.Certificate.SharedKeys.v44638, maskMove620), (EN.Certificate.SharedKeys.v44722,
       maskMove1402)]⟩,
     ⟨(blockIndex 144), (blockIndex 295), mark144, mark295, template418, [
       (EN.Certificate.SharedKeys.v44666, maskMove620), (EN.Certificate.SharedKeys.v44755,
       maskMove1402)]⟩,
     ⟨(blockIndex 144), (blockIndex 296), mark144, mark296, template418, [
       (EN.Certificate.SharedKeys.v44667, maskMove620), (EN.Certificate.SharedKeys.v44756,
       maskMove1402)]⟩,
     ⟨(blockIndex 144), (blockIndex 297), mark144, mark297, template418, [
       (EN.Certificate.SharedKeys.v44649, maskMove622), (EN.Certificate.SharedKeys.v44731,
       maskMove1402)]⟩,
     ⟨(blockIndex 144), (blockIndex 300), mark144, mark300, template418, [
       (EN.Certificate.SharedKeys.v44659, maskMove622), (EN.Certificate.SharedKeys.v44739,
       maskMove1402)]⟩,
     ⟨(blockIndex 144), (blockIndex 301), mark144, mark301, template418, [
       (EN.Certificate.SharedKeys.v44665, maskMove620), (EN.Certificate.SharedKeys.v44744,
       maskMove1402)]⟩,
     ⟨(blockIndex 145), (blockIndex 145), mark145, mark145, template401, [
       (EN.Certificate.SharedKeys.v38076, maskMove274), (EN.Certificate.SharedKeys.v43704,
       maskMove1033)]⟩,
     ⟨(blockIndex 145), (blockIndex 146), mark145, mark146, template401, [
       (EN.Certificate.SharedKeys.v38078, maskMove274), (EN.Certificate.SharedKeys.v43708,
       maskMove1029)]⟩,
     ⟨(blockIndex 145), (blockIndex 147), mark145, mark147, template401, [
       (EN.Certificate.SharedKeys.v38079, maskMove274), (EN.Certificate.SharedKeys.v43709,
       maskMove1029)]⟩,
     ⟨(blockIndex 145), (blockIndex 148), mark145, mark148, template401, [
       (EN.Certificate.SharedKeys.v38081, maskMove274), (EN.Certificate.SharedKeys.v43708,
       maskMove1031)]⟩,
     ⟨(blockIndex 145), (blockIndex 151), mark145, mark151, template401, [
       (EN.Certificate.SharedKeys.v38083, maskMove274), (EN.Certificate.SharedKeys.v43709,
       maskMove1033)]⟩,
     ⟨(blockIndex 145), (blockIndex 152), mark145, mark152, template402, [
       (EN.Certificate.SharedKeys.v12144, maskMove33)]⟩,
     ⟨(blockIndex 145), (blockIndex 153), mark145, mark153, template403, [
       (EN.Certificate.SharedKeys.v37869, maskMove392), (EN.Certificate.SharedKeys.v38628,
       maskMove1140)]⟩,
     ⟨(blockIndex 145), (blockIndex 156), mark145, mark156, template402, [
       (EN.Certificate.SharedKeys.v12150, maskMove35)]⟩,
     ⟨(blockIndex 145), (blockIndex 157), mark145, mark157, template403, [
       (EN.Certificate.SharedKeys.v37855, maskMove394), (EN.Certificate.SharedKeys.v38625,
       maskMove1140)]⟩,
     ⟨(blockIndex 145), (blockIndex 158), mark145, mark158, template402, [
       (EN.Certificate.SharedKeys.v12169, maskMove35)]⟩,
     ⟨(blockIndex 145), (blockIndex 159), mark145, mark159, template403, [
       (EN.Certificate.SharedKeys.v37865, maskMove391), (EN.Certificate.SharedKeys.v38627,
       maskMove1140)]⟩,
     ⟨(blockIndex 145), (blockIndex 160), mark145, mark160, template402, [
       (EN.Certificate.SharedKeys.v12175, maskMove35)]⟩,
     ⟨(blockIndex 145), (blockIndex 161), mark145, mark161, template403, [
       (EN.Certificate.SharedKeys.v37870, maskMove394), (EN.Certificate.SharedKeys.v38629,
       maskMove1140)]⟩,
     ⟨(blockIndex 145), (blockIndex 164), mark145, mark164, template403, [
       (EN.Certificate.SharedKeys.v37859, maskMove394), (EN.Certificate.SharedKeys.v38626,
       maskMove1140)]⟩] (by checked_rfl)

end Representatives17312

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives17344


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0012

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 145), (blockIndex 165), mark145, mark165, template404, [
      (EN.Certificate.SharedKeys.v43783, maskMove403), (EN.Certificate.SharedKeys.v43983,
      maskMove1144)]⟩,
     ⟨(blockIndex 145), (blockIndex 167), mark145, mark167, template404, [
       (EN.Certificate.SharedKeys.v43777, maskMove406), (EN.Certificate.SharedKeys.v43984,
       maskMove1144)]⟩,
     ⟨(blockIndex 145), (blockIndex 168), mark145, mark168, template404, [
       (EN.Certificate.SharedKeys.v43777, maskMove407), (EN.Certificate.SharedKeys.v43973,
       maskMove1144)]⟩,
     ⟨(blockIndex 145), (blockIndex 169), mark145, mark169, template404, [
       (EN.Certificate.SharedKeys.v43787, maskMove406), (EN.Certificate.SharedKeys.v43989,
       maskMove1144)]⟩,
     ⟨(blockIndex 145), (blockIndex 170), mark145, mark170, template404, [
       (EN.Certificate.SharedKeys.v43788, maskMove406), (EN.Certificate.SharedKeys.v43990,
       maskMove1144)]⟩,
     ⟨(blockIndex 145), (blockIndex 172), mark145, mark172, template404, [
       (EN.Certificate.SharedKeys.v43784, maskMove406), (EN.Certificate.SharedKeys.v43986,
       maskMove1144)]⟩,
     ⟨(blockIndex 145), (blockIndex 173), mark145, mark173, template405, [
       (EN.Certificate.SharedKeys.v38628, maskMove411), (EN.Certificate.SharedKeys.v41515,
       maskMove1148)]⟩,
     ⟨(blockIndex 145), (blockIndex 174), mark145, mark174, template405, [
       (EN.Certificate.SharedKeys.v38657, maskMove410), (EN.Certificate.SharedKeys.v41518,
       maskMove1149)]⟩,
     ⟨(blockIndex 145), (blockIndex 175), mark145, mark175, template405, [
       (EN.Certificate.SharedKeys.v38646, maskMove411), (EN.Certificate.SharedKeys.v41520,
       maskMove1149)]⟩,
     ⟨(blockIndex 145), (blockIndex 176), mark145, mark176, template405, [
       (EN.Certificate.SharedKeys.v38620, maskMove410), (EN.Certificate.SharedKeys.v41505,
       maskMove1148)]⟩,
     ⟨(blockIndex 145), (blockIndex 177), mark145, mark177, template405, [
       (EN.Certificate.SharedKeys.v38635, maskMove411), (EN.Certificate.SharedKeys.v41517,
       maskMove1149)]⟩,
     ⟨(blockIndex 145), (blockIndex 178), mark145, mark178, template405, [
       (EN.Certificate.SharedKeys.v38641, maskMove411), (EN.Certificate.SharedKeys.v41516,
       maskMove1149)]⟩,
     ⟨(blockIndex 145), (blockIndex 179), mark145, mark179, template405, [
       (EN.Certificate.SharedKeys.v38658, maskMove411), (EN.Certificate.SharedKeys.v41519,
       maskMove1149)]⟩,
     ⟨(blockIndex 145), (blockIndex 180), mark145, mark180, template405, [
       (EN.Certificate.SharedKeys.v38650, maskMove411), (EN.Certificate.SharedKeys.v41521,
       maskMove1149)]⟩,
     ⟨(blockIndex 145), (blockIndex 181), mark145, mark181, template406, [
       (EN.Certificate.SharedKeys.v43983, maskMove415), (EN.Certificate.SharedKeys.v44240,
       maskMove1152)]⟩,
     ⟨(blockIndex 145), (blockIndex 182), mark145, mark182, template406, [
       (EN.Certificate.SharedKeys.v43992, maskMove414), (EN.Certificate.SharedKeys.v44241,
       maskMove1153)]⟩,
     ⟨(blockIndex 145), (blockIndex 183), mark145, mark183, template406, [
       (EN.Certificate.SharedKeys.v43993, maskMove415), (EN.Certificate.SharedKeys.v44242,
       maskMove1153)]⟩,
     ⟨(blockIndex 145), (blockIndex 184), mark145, mark184, template406, [
       (EN.Certificate.SharedKeys.v43974, maskMove415), (EN.Certificate.SharedKeys.v44230,
       maskMove1153)]⟩,
     ⟨(blockIndex 145), (blockIndex 185), mark145, mark185, template406, [
       (EN.Certificate.SharedKeys.v43997, maskMove415), (EN.Certificate.SharedKeys.v44249,
       maskMove1153)]⟩,
     ⟨(blockIndex 145), (blockIndex 186), mark145, mark186, template406, [
       (EN.Certificate.SharedKeys.v43998, maskMove415), (EN.Certificate.SharedKeys.v44250,
       maskMove1153)]⟩,
     ⟨(blockIndex 145), (blockIndex 187), mark145, mark187, template406, [
       (EN.Certificate.SharedKeys.v43994, maskMove415), (EN.Certificate.SharedKeys.v44244,
       maskMove1153)]⟩,
     ⟨(blockIndex 145), (blockIndex 188), mark145, mark188, template406, [
       (EN.Certificate.SharedKeys.v44001, maskMove415), (EN.Certificate.SharedKeys.v44251,
       maskMove1153)]⟩,
     ⟨(blockIndex 145), (blockIndex 189), mark145, mark189, template406, [
       (EN.Certificate.SharedKeys.v43995, maskMove415), (EN.Certificate.SharedKeys.v44245,
       maskMove1153)]⟩,
     ⟨(blockIndex 145), (blockIndex 207), mark145, mark207, template409, [
       (EN.Certificate.SharedKeys.v41518, maskMove454), (EN.Certificate.SharedKeys.v42905,
       maskMove1200)]⟩,
     ⟨(blockIndex 145), (blockIndex 209), mark145, mark209, template409, [
       (EN.Certificate.SharedKeys.v41538, maskMove454), (EN.Certificate.SharedKeys.v42908,
       maskMove1202)]⟩,
     ⟨(blockIndex 145), (blockIndex 210), mark145, mark210, template409, [
       (EN.Certificate.SharedKeys.v41496, maskMove454), (EN.Certificate.SharedKeys.v42899,
       maskMove1199)]⟩,
     ⟨(blockIndex 145), (blockIndex 211), mark145, mark211, template409, [
       (EN.Certificate.SharedKeys.v41532, maskMove454), (EN.Certificate.SharedKeys.v42907,
       maskMove1202)]⟩,
     ⟨(blockIndex 145), (blockIndex 212), mark145, mark212, template409, [
       (EN.Certificate.SharedKeys.v41526, maskMove454), (EN.Certificate.SharedKeys.v42906,
       maskMove1204)]⟩,
     ⟨(blockIndex 145), (blockIndex 215), mark145, mark215, template409, [
       (EN.Certificate.SharedKeys.v41539, maskMove454), (EN.Certificate.SharedKeys.v42909,
       maskMove1202)]⟩,
     ⟨(blockIndex 145), (blockIndex 216), mark145, mark216, template410, [
       (EN.Certificate.SharedKeys.v44241, maskMove464), (EN.Certificate.SharedKeys.v44579,
       maskMove1210)]⟩,
     ⟨(blockIndex 145), (blockIndex 218), mark145, mark218, template410, [
       (EN.Certificate.SharedKeys.v44253, maskMove464), (EN.Certificate.SharedKeys.v44580,
       maskMove1212)]⟩,
     ⟨(blockIndex 145), (blockIndex 219), mark145, mark219, template410, [
       (EN.Certificate.SharedKeys.v44231, maskMove464), (EN.Certificate.SharedKeys.v44574,
       maskMove1212)]⟩] (by checked_rfl)

end Representatives17344

namespace Representatives17376


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0012

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 145), (blockIndex 220), mark145, mark220, template410, [
      (EN.Certificate.SharedKeys.v44256, maskMove464), (EN.Certificate.SharedKeys.v44586,
      maskMove1212)]⟩,
     ⟨(blockIndex 145), (blockIndex 221), mark145, mark221, template410, [
       (EN.Certificate.SharedKeys.v44258, maskMove464), (EN.Certificate.SharedKeys.v44587,
       maskMove1212)]⟩,
     ⟨(blockIndex 145), (blockIndex 222), mark145, mark222, template410, [
       (EN.Certificate.SharedKeys.v44254, maskMove464), (EN.Certificate.SharedKeys.v44582,
       maskMove1212)]⟩,
     ⟨(blockIndex 145), (blockIndex 225), mark145, mark225, template410, [
       (EN.Certificate.SharedKeys.v44255, maskMove464), (EN.Certificate.SharedKeys.v44583,
       maskMove1212)]⟩,
     ⟨(blockIndex 145), (blockIndex 226), mark145, mark226, template411, [
       (EN.Certificate.SharedKeys.v44034, maskMove559), (EN.Certificate.SharedKeys.v44340,
       maskMove1325)]⟩,
     ⟨(blockIndex 145), (blockIndex 228), mark145, mark228, template411, [
       (EN.Certificate.SharedKeys.v44035, maskMove561), (EN.Certificate.SharedKeys.v44341,
       maskMove1325)]⟩,
     ⟨(blockIndex 145), (blockIndex 229), mark145, mark229, template411, [
       (EN.Certificate.SharedKeys.v44041, maskMove561), (EN.Certificate.SharedKeys.v44348,
       maskMove1325)]⟩,
     ⟨(blockIndex 145), (blockIndex 230), mark145, mark230, template411, [
       (EN.Certificate.SharedKeys.v44039, maskMove563), (EN.Certificate.SharedKeys.v44347,
       maskMove1325)]⟩,
     ⟨(blockIndex 145), (blockIndex 232), mark145, mark232, template411, [
       (EN.Certificate.SharedKeys.v44036, maskMove561), (EN.Certificate.SharedKeys.v44343,
       maskMove1325)]⟩,
     ⟨(blockIndex 145), (blockIndex 233), mark145, mark233, template411, [
       (EN.Certificate.SharedKeys.v44037, maskMove561), (EN.Certificate.SharedKeys.v44344,
       maskMove1325)]⟩,
     ⟨(blockIndex 145), (blockIndex 234), mark145, mark234, template412, [
       (EN.Certificate.SharedKeys.v44058, maskMove569), (EN.Certificate.SharedKeys.v44412,
       maskMove1333)]⟩,
     ⟨(blockIndex 145), (blockIndex 236), mark145, mark236, template412, [
       (EN.Certificate.SharedKeys.v44059, maskMove571), (EN.Certificate.SharedKeys.v44413,
       maskMove1333)]⟩,
     ⟨(blockIndex 145), (blockIndex 237), mark145, mark237, template412, [
       (EN.Certificate.SharedKeys.v44051, maskMove571), (EN.Certificate.SharedKeys.v44401,
       maskMove1333)]⟩,
     ⟨(blockIndex 145), (blockIndex 238), mark145, mark238, template412, [
       (EN.Certificate.SharedKeys.v44065, maskMove571), (EN.Certificate.SharedKeys.v44420,
       maskMove1333)]⟩,
     ⟨(blockIndex 145), (blockIndex 239), mark145, mark239, template412, [
       (EN.Certificate.SharedKeys.v44063, maskMove571), (EN.Certificate.SharedKeys.v44419,
       maskMove1333)]⟩,
     ⟨(blockIndex 145), (blockIndex 241), mark145, mark241, template412, [
       (EN.Certificate.SharedKeys.v44060, maskMove571), (EN.Certificate.SharedKeys.v44415,
       maskMove1333)]⟩,
     ⟨(blockIndex 145), (blockIndex 242), mark145, mark242, template412, [
       (EN.Certificate.SharedKeys.v44061, maskMove571), (EN.Certificate.SharedKeys.v44416,
       maskMove1333)]⟩,
     ⟨(blockIndex 145), (blockIndex 243), mark145, mark243, template413, [
       (EN.Certificate.SharedKeys.v44340, maskMove575), (EN.Certificate.SharedKeys.v44599,
       maskMove1337)]⟩,
     ⟨(blockIndex 145), (blockIndex 244), mark145, mark244, template413, [
       (EN.Certificate.SharedKeys.v44350, maskMove574), (EN.Certificate.SharedKeys.v44600,
       maskMove1338)]⟩,
     ⟨(blockIndex 145), (blockIndex 245), mark145, mark245, template413, [
       (EN.Certificate.SharedKeys.v44351, maskMove575), (EN.Certificate.SharedKeys.v44601,
       maskMove1338)]⟩,
     ⟨(blockIndex 145), (blockIndex 246), mark145, mark246, template413, [
       (EN.Certificate.SharedKeys.v44357, maskMove575), (EN.Certificate.SharedKeys.v44610,
       maskMove1338)]⟩,
     ⟨(blockIndex 145), (blockIndex 247), mark145, mark247, template413, [
       (EN.Certificate.SharedKeys.v44355, maskMove575), (EN.Certificate.SharedKeys.v44609,
       maskMove1338)]⟩,
     ⟨(blockIndex 145), (blockIndex 248), mark145, mark248, template413, [
       (EN.Certificate.SharedKeys.v44352, maskMove575), (EN.Certificate.SharedKeys.v44603,
       maskMove1338)]⟩,
     ⟨(blockIndex 145), (blockIndex 249), mark145, mark249, template413, [
       (EN.Certificate.SharedKeys.v44359, maskMove575), (EN.Certificate.SharedKeys.v44611,
       maskMove1338)]⟩,
     ⟨(blockIndex 145), (blockIndex 250), mark145, mark250, template413, [
       (EN.Certificate.SharedKeys.v44353, maskMove575), (EN.Certificate.SharedKeys.v44604,
       maskMove1338)]⟩,
     ⟨(blockIndex 145), (blockIndex 251), mark145, mark251, template413, [
       (EN.Certificate.SharedKeys.v44354, maskMove575), (EN.Certificate.SharedKeys.v44605,
       maskMove1338)]⟩,
     ⟨(blockIndex 145), (blockIndex 252), mark145, mark252, template414, [
       (EN.Certificate.SharedKeys.v44412, maskMove579), (EN.Certificate.SharedKeys.v44643,
       maskMove1343)]⟩,
     ⟨(blockIndex 145), (blockIndex 253), mark145, mark253, template414, [
       (EN.Certificate.SharedKeys.v44422, maskMove578), (EN.Certificate.SharedKeys.v44644,
       maskMove1344)]⟩,
     ⟨(blockIndex 145), (blockIndex 254), mark145, mark254, template414, [
       (EN.Certificate.SharedKeys.v44423, maskMove579), (EN.Certificate.SharedKeys.v44645,
       maskMove1344)]⟩,
     ⟨(blockIndex 145), (blockIndex 255), mark145, mark255, template414, [
       (EN.Certificate.SharedKeys.v44402, maskMove579), (EN.Certificate.SharedKeys.v44636,
       maskMove1344)]⟩,
     ⟨(blockIndex 145), (blockIndex 256), mark145, mark256, template414, [
       (EN.Certificate.SharedKeys.v44429, maskMove579), (EN.Certificate.SharedKeys.v44654,
       maskMove1344)]⟩,
     ⟨(blockIndex 145), (blockIndex 257), mark145, mark257, template414, [
       (EN.Certificate.SharedKeys.v44427, maskMove579), (EN.Certificate.SharedKeys.v44653,
       maskMove1344)]⟩] (by checked_rfl)

end Representatives17376

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives17408


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0012

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0013

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 145), (blockIndex 258), mark145, mark258, template414, [
      (EN.Certificate.SharedKeys.v44424, maskMove579), (EN.Certificate.SharedKeys.v44647,
      maskMove1344)]⟩,
     ⟨(blockIndex 145), (blockIndex 259), mark145, mark259, template414, [
       (EN.Certificate.SharedKeys.v44431, maskMove579), (EN.Certificate.SharedKeys.v44655,
       maskMove1344)]⟩,
     ⟨(blockIndex 145), (blockIndex 260), mark145, mark260, template414, [
       (EN.Certificate.SharedKeys.v44425, maskMove579), (EN.Certificate.SharedKeys.v44648,
       maskMove1344)]⟩,
     ⟨(blockIndex 145), (blockIndex 261), mark145, mark261, template414, [
       (EN.Certificate.SharedKeys.v44426, maskMove579), (EN.Certificate.SharedKeys.v44649,
       maskMove1344)]⟩,
     ⟨(blockIndex 145), (blockIndex 281), mark145, mark281, template417, [
       (EN.Certificate.SharedKeys.v44600, maskMove614), (EN.Certificate.SharedKeys.v44702,
       maskMove1395)]⟩,
     ⟨(blockIndex 145), (blockIndex 283), mark145, mark283, template417, [
       (EN.Certificate.SharedKeys.v44613, maskMove614), (EN.Certificate.SharedKeys.v44703,
       maskMove1397)]⟩,
     ⟨(blockIndex 145), (blockIndex 284), mark145, mark284, template417, [
       (EN.Certificate.SharedKeys.v44616, maskMove614), (EN.Certificate.SharedKeys.v44706,
       maskMove1397)]⟩,
     ⟨(blockIndex 145), (blockIndex 285), mark145, mark285, template417, [
       (EN.Certificate.SharedKeys.v44617, maskMove614), (EN.Certificate.SharedKeys.v44707,
       maskMove1397)]⟩,
     ⟨(blockIndex 145), (blockIndex 286), mark145, mark286, template417, [
       (EN.Certificate.SharedKeys.v44604, maskMove616), (EN.Certificate.SharedKeys.v44684,
       maskMove1395)]⟩,
     ⟨(blockIndex 145), (blockIndex 289), mark145, mark289, template417, [
       (EN.Certificate.SharedKeys.v44614, maskMove614), (EN.Certificate.SharedKeys.v44692,
       maskMove1397)]⟩,
     ⟨(blockIndex 145), (blockIndex 290), mark145, mark290, template417, [
       (EN.Certificate.SharedKeys.v44615, maskMove614), (EN.Certificate.SharedKeys.v44697,
       maskMove1397)]⟩,
     ⟨(blockIndex 145), (blockIndex 291), mark145, mark291, template418, [
       (EN.Certificate.SharedKeys.v44644, maskMove620), (EN.Certificate.SharedKeys.v44748,
       maskMove1403)]⟩,
     ⟨(blockIndex 145), (blockIndex 293), mark145, mark293, template418, [
       (EN.Certificate.SharedKeys.v44657, maskMove620), (EN.Certificate.SharedKeys.v44749,
       maskMove1405)]⟩,
     ⟨(blockIndex 145), (blockIndex 294), mark145, mark294, template418, [
       (EN.Certificate.SharedKeys.v44637, maskMove620), (EN.Certificate.SharedKeys.v44721,
       maskMove1405)]⟩,
     ⟨(blockIndex 145), (blockIndex 295), mark145, mark295, template418, [
       (EN.Certificate.SharedKeys.v44660, maskMove620), (EN.Certificate.SharedKeys.v44752,
       maskMove1405)]⟩,
     ⟨(blockIndex 145), (blockIndex 296), mark145, mark296, template418, [
       (EN.Certificate.SharedKeys.v44661, maskMove620), (EN.Certificate.SharedKeys.v44753,
       maskMove1405)]⟩,
     ⟨(blockIndex 145), (blockIndex 297), mark145, mark297, template418, [
       (EN.Certificate.SharedKeys.v44648, maskMove622), (EN.Certificate.SharedKeys.v44730,
       maskMove1403)]⟩,
     ⟨(blockIndex 145), (blockIndex 300), mark145, mark300, template418, [
       (EN.Certificate.SharedKeys.v44658, maskMove620), (EN.Certificate.SharedKeys.v44738,
       maskMove1405)]⟩,
     ⟨(blockIndex 145), (blockIndex 301), mark145, mark301, template418, [
       (EN.Certificate.SharedKeys.v44659, maskMove620), (EN.Certificate.SharedKeys.v44743,
       maskMove1405)]⟩,
     ⟨(blockIndex 146), (blockIndex 146), mark146, mark146, template401, [
       (EN.Certificate.SharedKeys.v38089, maskMove274), (EN.Certificate.SharedKeys.v43713,
       maskMove1023)]⟩,
     ⟨(blockIndex 146), (blockIndex 147), mark146, mark147, template401, [
       (EN.Certificate.SharedKeys.v38090, maskMove274), (EN.Certificate.SharedKeys.v43715,
       maskMove1023)]⟩,
     ⟨(blockIndex 146), (blockIndex 148), mark146, mark148, template401, [
       (EN.Certificate.SharedKeys.v38091, maskMove275), (EN.Certificate.SharedKeys.v43714,
       maskMove1024)]⟩,
     ⟨(blockIndex 146), (blockIndex 151), mark146, mark151, template401, [
       (EN.Certificate.SharedKeys.v38092, maskMove275), (EN.Certificate.SharedKeys.v43717,
       maskMove1024)]⟩,
     ⟨(blockIndex 146), (blockIndex 152), mark146, mark152, template402, [
       (EN.Certificate.SharedKeys.v12156, maskMove32)]⟩,
     ⟨(blockIndex 146), (blockIndex 153), mark146, mark153, template403, [
       (EN.Certificate.SharedKeys.v37863, maskMove391), (EN.Certificate.SharedKeys.v38653,
       maskMove1140)]⟩,
     ⟨(blockIndex 146), (blockIndex 156), mark146, mark156, template402, [
       (EN.Certificate.SharedKeys.v12187, maskMove32)]⟩,
     ⟨(blockIndex 146), (blockIndex 157), mark146, mark157, template403, [
       (EN.Certificate.SharedKeys.v37854, maskMove391), (EN.Certificate.SharedKeys.v38645,
       maskMove1140)]⟩,
     ⟨(blockIndex 146), (blockIndex 158), mark146, mark158, template402, [
       (EN.Certificate.SharedKeys.v12199, maskMove32)]⟩,
     ⟨(blockIndex 146), (blockIndex 159), mark146, mark159, template403, [
       (EN.Certificate.SharedKeys.v37861, maskMove391), (EN.Certificate.SharedKeys.v38652,
       maskMove1140)]⟩,
     ⟨(blockIndex 146), (blockIndex 160), mark146, mark160, template402, [
       (EN.Certificate.SharedKeys.v12211, maskMove32)]⟩,
     ⟨(blockIndex 146), (blockIndex 161), mark146, mark161, template403, [
       (EN.Certificate.SharedKeys.v37864, maskMove391), (EN.Certificate.SharedKeys.v38654,
       maskMove1140)]⟩,
     ⟨(blockIndex 146), (blockIndex 164), mark146, mark164, template403, [
       (EN.Certificate.SharedKeys.v37858, maskMove391), (EN.Certificate.SharedKeys.v38649,
       maskMove1140)]⟩] (by checked_rfl)

end Representatives17408

namespace Representatives17440


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0012

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 146), (blockIndex 165), mark146, mark165, template404, [
      (EN.Certificate.SharedKeys.v43785, maskMove401), (EN.Certificate.SharedKeys.v43999,
      maskMove1144)]⟩,
     ⟨(blockIndex 146), (blockIndex 167), mark146, mark167, template404, [
       (EN.Certificate.SharedKeys.v43780, maskMove401), (EN.Certificate.SharedKeys.v44007,
       maskMove1144)]⟩,
     ⟨(blockIndex 146), (blockIndex 168), mark146, mark168, template404, [
       (EN.Certificate.SharedKeys.v43780, maskMove402), (EN.Certificate.SharedKeys.v43980,
       maskMove1144)]⟩,
     ⟨(blockIndex 146), (blockIndex 169), mark146, mark169, template404, [
       (EN.Certificate.SharedKeys.v43792, maskMove401), (EN.Certificate.SharedKeys.v44029,
       maskMove1144)]⟩,
     ⟨(blockIndex 146), (blockIndex 170), mark146, mark170, template404, [
       (EN.Certificate.SharedKeys.v43794, maskMove401), (EN.Certificate.SharedKeys.v44030,
       maskMove1144)]⟩,
     ⟨(blockIndex 146), (blockIndex 172), mark146, mark172, template404, [
       (EN.Certificate.SharedKeys.v43790, maskMove401), (EN.Certificate.SharedKeys.v44018,
       maskMove1144)]⟩,
     ⟨(blockIndex 146), (blockIndex 173), mark146, mark173, template405, [
       (EN.Certificate.SharedKeys.v38612, maskMove410), (EN.Certificate.SharedKeys.v41501,
       maskMove1148)]⟩,
     ⟨(blockIndex 146), (blockIndex 174), mark146, mark174, template405, [
       (EN.Certificate.SharedKeys.v38618, maskMove410), (EN.Certificate.SharedKeys.v41508,
       maskMove1148)]⟩,
     ⟨(blockIndex 146), (blockIndex 175), mark146, mark175, template405, [
       (EN.Certificate.SharedKeys.v38615, maskMove410), (EN.Certificate.SharedKeys.v41510,
       maskMove1148)]⟩,
     ⟨(blockIndex 146), (blockIndex 176), mark146, mark176, template405, [
       (EN.Certificate.SharedKeys.v38610, maskMove410), (EN.Certificate.SharedKeys.v41500,
       maskMove1148)]⟩,
     ⟨(blockIndex 146), (blockIndex 177), mark146, mark177, template405, [
       (EN.Certificate.SharedKeys.v38613, maskMove410), (EN.Certificate.SharedKeys.v41503,
       maskMove1148)]⟩,
     ⟨(blockIndex 146), (blockIndex 178), mark146, mark178, template405, [
       (EN.Certificate.SharedKeys.v38614, maskMove410), (EN.Certificate.SharedKeys.v41502,
       maskMove1148)]⟩,
     ⟨(blockIndex 146), (blockIndex 179), mark146, mark179, template405, [
       (EN.Certificate.SharedKeys.v38619, maskMove410), (EN.Certificate.SharedKeys.v41509,
       maskMove1148)]⟩,
     ⟨(blockIndex 146), (blockIndex 180), mark146, mark180, template405, [
       (EN.Certificate.SharedKeys.v38616, maskMove410), (EN.Certificate.SharedKeys.v41511,
       maskMove1148)]⟩,
     ⟨(blockIndex 146), (blockIndex 181), mark146, mark181, template406, [
       (EN.Certificate.SharedKeys.v43987, maskMove414), (EN.Certificate.SharedKeys.v44247,
       maskMove1152)]⟩,
     ⟨(blockIndex 146), (blockIndex 182), mark146, mark182, template406, [
       (EN.Certificate.SharedKeys.v43996, maskMove414), (EN.Certificate.SharedKeys.v44257,
       maskMove1152)]⟩,
     ⟨(blockIndex 146), (blockIndex 183), mark146, mark183, template406, [
       (EN.Certificate.SharedKeys.v44005, maskMove414), (EN.Certificate.SharedKeys.v44264,
       maskMove1152)]⟩,
     ⟨(blockIndex 146), (blockIndex 184), mark146, mark184, template406, [
       (EN.Certificate.SharedKeys.v43978, maskMove414), (EN.Certificate.SharedKeys.v44236,
       maskMove1152)]⟩,
     ⟨(blockIndex 146), (blockIndex 185), mark146, mark185, template406, [
       (EN.Certificate.SharedKeys.v44020, maskMove414), (EN.Certificate.SharedKeys.v44285,
       maskMove1152)]⟩,
     ⟨(blockIndex 146), (blockIndex 186), mark146, mark186, template406, [
       (EN.Certificate.SharedKeys.v44022, maskMove414), (EN.Certificate.SharedKeys.v44286,
       maskMove1152)]⟩,
     ⟨(blockIndex 146), (blockIndex 187), mark146, mark187, template406, [
       (EN.Certificate.SharedKeys.v44011, maskMove414), (EN.Certificate.SharedKeys.v44271,
       maskMove1152)]⟩,
     ⟨(blockIndex 146), (blockIndex 188), mark146, mark188, template406, [
       (EN.Certificate.SharedKeys.v44024, maskMove414), (EN.Certificate.SharedKeys.v44289,
       maskMove1152)]⟩,
     ⟨(blockIndex 146), (blockIndex 189), mark146, mark189, template406, [
       (EN.Certificate.SharedKeys.v44016, maskMove414), (EN.Certificate.SharedKeys.v44278,
       maskMove1152)]⟩,
     ⟨(blockIndex 146), (blockIndex 207), mark146, mark207, template409, [
       (EN.Certificate.SharedKeys.v41493, maskMove454), (EN.Certificate.SharedKeys.v42897,
       maskMove1199)]⟩,
     ⟨(blockIndex 146), (blockIndex 209), mark146, mark209, template409, [
       (EN.Certificate.SharedKeys.v41498, maskMove454), (EN.Certificate.SharedKeys.v42901,
       maskMove1199)]⟩,
     ⟨(blockIndex 146), (blockIndex 210), mark146, mark210, template409, [
       (EN.Certificate.SharedKeys.v41491, maskMove454), (EN.Certificate.SharedKeys.v42895,
       maskMove1199)]⟩,
     ⟨(blockIndex 146), (blockIndex 211), mark146, mark211, template409, [
       (EN.Certificate.SharedKeys.v41495, maskMove454), (EN.Certificate.SharedKeys.v42898,
       maskMove1199)]⟩,
     ⟨(blockIndex 146), (blockIndex 212), mark146, mark212, template409, [
       (EN.Certificate.SharedKeys.v41494, maskMove454), (EN.Certificate.SharedKeys.v42897,
       maskMove1203)]⟩,
     ⟨(blockIndex 146), (blockIndex 215), mark146, mark215, template409, [
       (EN.Certificate.SharedKeys.v41499, maskMove454), (EN.Certificate.SharedKeys.v42901,
       maskMove1203)]⟩,
     ⟨(blockIndex 146), (blockIndex 216), mark146, mark216, template410, [
       (EN.Certificate.SharedKeys.v44246, maskMove464), (EN.Certificate.SharedKeys.v44584,
       maskMove1209)]⟩,
     ⟨(blockIndex 146), (blockIndex 218), mark146, mark218, template410, [
       (EN.Certificate.SharedKeys.v44263, maskMove464), (EN.Certificate.SharedKeys.v44590,
       maskMove1209)]⟩,
     ⟨(blockIndex 146), (blockIndex 219), mark146, mark219, template410, [
       (EN.Certificate.SharedKeys.v44235, maskMove464), (EN.Certificate.SharedKeys.v44576,
       maskMove1209)]⟩] (by checked_rfl)

end Representatives17440

end EN.Certificate.ReplayFlagActions.Block339
end
end
end
end
