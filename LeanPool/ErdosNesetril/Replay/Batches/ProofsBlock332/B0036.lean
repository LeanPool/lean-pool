/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Replay.FlagShapes.ShapePage326337
meta import LeanPool.ErdosNesetril.Replay.KernelRfl
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block332.Flags
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions
public import LeanPool.ErdosNesetril.Certificate.ReplayObjectiveWitness
public import LeanPool.ErdosNesetril.Certificate.ReplayDirectWitness
public import LeanPool.ErdosNesetril.Certificate.ReplayCompactTargets
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum7
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0113657
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0114034
public import LeanPool.ErdosNesetril.Certificate.ReplayFastTargetImages
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0114040
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0114169
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0120383
public import LeanPool.ErdosNesetril.Certificate.ReplayRepresentativeBuilders
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock332FlagMarksPart.B0000
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock332MaskMovesPart.B0000
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock332MaskMovesPart.B0001
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock332TemplatesPart.B0000
public import LeanPool.ErdosNesetril.Replay.Keys.P063
public import LeanPool.ErdosNesetril.Replay.Keys.P064
public import LeanPool.ErdosNesetril.Replay.Keys.P065
public import LeanPool.ErdosNesetril.Replay.Keys.P066
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum6
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part009
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part010
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part011
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part012
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0048828
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0058935
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0059132
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0065468
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0111991
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0111981
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions.Block332.FlagMarks.Part012
public import LeanPool.ErdosNesetril.Replay.Keys.P018
public import LeanPool.ErdosNesetril.Replay.Keys.P057
public import LeanPool.ErdosNesetril.Replay.Keys.P058
public import LeanPool.ErdosNesetril.Replay.Keys.P060
public import LeanPool.ErdosNesetril.Replay.Keys.P062
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0061176
public import LeanPool.ErdosNesetril.Replay.Keys.P059
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum5
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part002
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part003
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part004
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part007
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part008
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part010
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part018
public import LeanPool.ErdosNesetril.Certificate.ReplayPreparedTargets
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part025
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part032
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part039
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0007931
public import LeanPool.ErdosNesetril.Replay.Keys.P009
public import LeanPool.ErdosNesetril.Replay.Keys.P030
public import LeanPool.ErdosNesetril.Replay.Keys.P032
public import LeanPool.ErdosNesetril.Replay.Keys.P034
public import LeanPool.ErdosNesetril.Replay.Keys.P035
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0007095
public import LeanPool.ErdosNesetril.Replay.Keys.P033
public import LeanPool.ErdosNesetril.Replay.Keys.P036
public import LeanPool.ErdosNesetril.Replay.Keys.P004
public import LeanPool.ErdosNesetril.Replay.Keys.P014
public import LeanPool.ErdosNesetril.Replay.Keys.P015
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part013
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part008
public import LeanPool.ErdosNesetril.Replay.Keys.P019
public import LeanPool.ErdosNesetril.Replay.Keys.P020
public import LeanPool.ErdosNesetril.Replay.Keys.P021
public import LeanPool.ErdosNesetril.Replay.Keys.P022
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part053
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0048627
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0048754
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0048694
public import LeanPool.ErdosNesetril.Replay.Keys.P031
public import LeanPool.ErdosNesetril.Replay.Keys.P039
public import LeanPool.ErdosNesetril.Replay.Keys.P040
public import LeanPool.ErdosNesetril.Replay.Keys.P053
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part067
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0044539
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0045055
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0048756
public import LeanPool.ErdosNesetril.Replay.Keys.P045
public import LeanPool.ErdosNesetril.Replay.Keys.P047
public import LeanPool.ErdosNesetril.Replay.Keys.P050
public import LeanPool.ErdosNesetril.Replay.Keys.P054
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part060
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0044287
public import LeanPool.ErdosNesetril.Replay.Keys.P046
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part075
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0044470
public import LeanPool.ErdosNesetril.Replay.Keys.P048
public import LeanPool.ErdosNesetril.Replay.Keys.P011
public import LeanPool.ErdosNesetril.Replay.Keys.P012
public import LeanPool.ErdosNesetril.Replay.Keys.P013
public import LeanPool.ErdosNesetril.Replay.Keys.P016
public import LeanPool.ErdosNesetril.Replay.Keys.P041
public import LeanPool.ErdosNesetril.Replay.Keys.P055

/-! Check a batch of rooted flag data and its contribution to the gluing sum. -/

@[expose] public section

/- ENReplay.Batches.ProofsBlock332.B0036 -/
section
section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives17472


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0012

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0013

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 146), (blockIndex 203), mark146, mark203, template413, [
      (EN.Certificate.SharedKeys.v38681, maskMove476), (EN.Certificate.SharedKeys.v39721,
      maskMove1209)]⟩,
     ⟨(blockIndex 146), (blockIndex 204), mark146, mark204, template413, [
       (EN.Certificate.SharedKeys.v38682, maskMove476), (EN.Certificate.SharedKeys.v39722,
       maskMove1209)]⟩,
     ⟨(blockIndex 146), (blockIndex 205), mark146, mark205, template413, [
       (EN.Certificate.SharedKeys.v38676, maskMove476), (EN.Certificate.SharedKeys.v39716,
       maskMove1209)]⟩,
     ⟨(blockIndex 146), (blockIndex 206), mark146, mark206, template413, [
       (EN.Certificate.SharedKeys.v38677, maskMove476), (EN.Certificate.SharedKeys.v39717,
       maskMove1209)]⟩,
     ⟨(blockIndex 146), (blockIndex 207), mark146, mark207, template414, [
       (EN.Certificate.SharedKeys.v39606, maskMove485), (EN.Certificate.SharedKeys.v40201,
       maskMove1219)]⟩,
     ⟨(blockIndex 146), (blockIndex 208), mark146, mark208, template414, [
       (EN.Certificate.SharedKeys.v39619, maskMove485), (EN.Certificate.SharedKeys.v40202,
       maskMove1220)]⟩,
     ⟨(blockIndex 146), (blockIndex 209), mark146, mark209, template414, [
       (EN.Certificate.SharedKeys.v39620, maskMove485), (EN.Certificate.SharedKeys.v40203,
       maskMove1220)]⟩,
     ⟨(blockIndex 146), (blockIndex 210), mark146, mark210, template414, [
       (EN.Certificate.SharedKeys.v39621, maskMove485), (EN.Certificate.SharedKeys.v40204,
       maskMove1220)]⟩,
     ⟨(blockIndex 146), (blockIndex 211), mark146, mark211, template414, [
       (EN.Certificate.SharedKeys.v39626, maskMove485), (EN.Certificate.SharedKeys.v40212,
       maskMove1220)]⟩,
     ⟨(blockIndex 146), (blockIndex 212), mark146, mark212, template414, [
       (EN.Certificate.SharedKeys.v39627, maskMove485), (EN.Certificate.SharedKeys.v40213,
       maskMove1220)]⟩,
     ⟨(blockIndex 146), (blockIndex 213), mark146, mark213, template414, [
       (EN.Certificate.SharedKeys.v39622, maskMove485), (EN.Certificate.SharedKeys.v40206,
       maskMove1220)]⟩,
     ⟨(blockIndex 146), (blockIndex 214), mark146, mark214, template414, [
       (EN.Certificate.SharedKeys.v39623, maskMove485), (EN.Certificate.SharedKeys.v40207,
       maskMove1220)]⟩,
     ⟨(blockIndex 146), (blockIndex 215), mark146, mark215, template414, [
       (EN.Certificate.SharedKeys.v39624, maskMove485), (EN.Certificate.SharedKeys.v40208,
       maskMove1220)]⟩,
     ⟨(blockIndex 146), (blockIndex 216), mark146, mark216, template415, [
       (EN.Certificate.SharedKeys.v39711, maskMove487), (EN.Certificate.SharedKeys.v40277,
       maskMove1222)]⟩,
     ⟨(blockIndex 146), (blockIndex 217), mark146, mark217, template415, [
       (EN.Certificate.SharedKeys.v39724, maskMove487), (EN.Certificate.SharedKeys.v40278,
       maskMove1223)]⟩,
     ⟨(blockIndex 146), (blockIndex 218), mark146, mark218, template415, [
       (EN.Certificate.SharedKeys.v39725, maskMove487), (EN.Certificate.SharedKeys.v40279,
       maskMove1223)]⟩,
     ⟨(blockIndex 146), (blockIndex 219), mark146, mark219, template415, [
       (EN.Certificate.SharedKeys.v39726, maskMove487), (EN.Certificate.SharedKeys.v40280,
       maskMove1223)]⟩,
     ⟨(blockIndex 146), (blockIndex 220), mark146, mark220, template415, [
       (EN.Certificate.SharedKeys.v39698, maskMove487), (EN.Certificate.SharedKeys.v40266,
       maskMove1223)]⟩,
     ⟨(blockIndex 146), (blockIndex 221), mark146, mark221, template415, [
       (EN.Certificate.SharedKeys.v39731, maskMove487), (EN.Certificate.SharedKeys.v40288,
       maskMove1223)]⟩,
     ⟨(blockIndex 146), (blockIndex 222), mark146, mark222, template415, [
       (EN.Certificate.SharedKeys.v39732, maskMove487), (EN.Certificate.SharedKeys.v40289,
       maskMove1223)]⟩,
     ⟨(blockIndex 146), (blockIndex 223), mark146, mark223, template415, [
       (EN.Certificate.SharedKeys.v39727, maskMove487), (EN.Certificate.SharedKeys.v40282,
       maskMove1223)]⟩,
     ⟨(blockIndex 146), (blockIndex 224), mark146, mark224, template415, [
       (EN.Certificate.SharedKeys.v39728, maskMove487), (EN.Certificate.SharedKeys.v40283,
       maskMove1223)]⟩,
     ⟨(blockIndex 146), (blockIndex 225), mark146, mark225, template415, [
       (EN.Certificate.SharedKeys.v39729, maskMove487), (EN.Certificate.SharedKeys.v40284,
       maskMove1223)]⟩,
     ⟨(blockIndex 146), (blockIndex 262), mark146, mark262, template416, [
       (EN.Certificate.SharedKeys.v40467, maskMove610), (EN.Certificate.SharedKeys.v40694,
       maskMove1390)]⟩,
     ⟨(blockIndex 146), (blockIndex 263), mark146, mark263, template416, [
       (EN.Certificate.SharedKeys.v40468, maskMove612), (EN.Certificate.SharedKeys.v40695,
       maskMove1390)]⟩,
     ⟨(blockIndex 146), (blockIndex 265), mark146, mark265, template416, [
       (EN.Certificate.SharedKeys.v40469, maskMove612), (EN.Certificate.SharedKeys.v40696,
       maskMove1390)]⟩,
     ⟨(blockIndex 146), (blockIndex 266), mark146, mark266, template416, [
       (EN.Certificate.SharedKeys.v40474, maskMove612), (EN.Certificate.SharedKeys.v40702,
       maskMove1390)]⟩,
     ⟨(blockIndex 146), (blockIndex 268), mark146, mark268, template416, [
       (EN.Certificate.SharedKeys.v40470, maskMove612), (EN.Certificate.SharedKeys.v40698,
       maskMove1390)]⟩,
     ⟨(blockIndex 146), (blockIndex 270), mark146, mark270, template416, [
       (EN.Certificate.SharedKeys.v40471, maskMove612), (EN.Certificate.SharedKeys.v40699,
       maskMove1390)]⟩,
     ⟨(blockIndex 146), (blockIndex 271), mark146, mark271, template417, [
       (EN.Certificate.SharedKeys.v40513, maskMove616), (EN.Certificate.SharedKeys.v40770,
       maskMove1396)]⟩,
     ⟨(blockIndex 146), (blockIndex 272), mark146, mark272, template417, [
       (EN.Certificate.SharedKeys.v40514, maskMove618), (EN.Certificate.SharedKeys.v40771,
       maskMove1396)]⟩,
     ⟨(blockIndex 146), (blockIndex 274), mark146, mark274, template417, [
       (EN.Certificate.SharedKeys.v40515, maskMove618), (EN.Certificate.SharedKeys.v40772,
       maskMove1396)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives17472
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives17504


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0011

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0012

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0013

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 146), (blockIndex 275), mark146, mark275, template417, [
      (EN.Certificate.SharedKeys.v40505, maskMove618), (EN.Certificate.SharedKeys.v40759,
      maskMove1396)]⟩,
     ⟨(blockIndex 146), (blockIndex 276), mark146, mark276, template417, [
       (EN.Certificate.SharedKeys.v40520, maskMove618), (EN.Certificate.SharedKeys.v40778,
       maskMove1396)]⟩,
     ⟨(blockIndex 146), (blockIndex 278), mark146, mark278, template417, [
       (EN.Certificate.SharedKeys.v40516, maskMove618), (EN.Certificate.SharedKeys.v40774,
       maskMove1396)]⟩,
     ⟨(blockIndex 146), (blockIndex 280), mark146, mark280, template417, [
       (EN.Certificate.SharedKeys.v40517, maskMove618), (EN.Certificate.SharedKeys.v40775,
       maskMove1396)]⟩,
     ⟨(blockIndex 146), (blockIndex 281), mark146, mark281, template418, [
       (EN.Certificate.SharedKeys.v40694, maskMove638), (EN.Certificate.SharedKeys.v40835,
       maskMove1426)]⟩,
     ⟨(blockIndex 146), (blockIndex 282), mark146, mark282, template418, [
       (EN.Certificate.SharedKeys.v40704, maskMove638), (EN.Certificate.SharedKeys.v40836,
       maskMove1428)]⟩,
     ⟨(blockIndex 146), (blockIndex 284), mark146, mark284, template418, [
       (EN.Certificate.SharedKeys.v40705, maskMove638), (EN.Certificate.SharedKeys.v40837,
       maskMove1428)]⟩,
     ⟨(blockIndex 146), (blockIndex 285), mark146, mark285, template418, [
       (EN.Certificate.SharedKeys.v40710, maskMove638), (EN.Certificate.SharedKeys.v40844,
       maskMove1428)]⟩,
     ⟨(blockIndex 146), (blockIndex 287), mark146, mark287, template418, [
       (EN.Certificate.SharedKeys.v40706, maskMove638), (EN.Certificate.SharedKeys.v40839,
       maskMove1428)]⟩,
     ⟨(blockIndex 146), (blockIndex 288), mark146, mark288, template418, [
       (EN.Certificate.SharedKeys.v40707, maskMove638), (EN.Certificate.SharedKeys.v40840,
       maskMove1428)]⟩,
     ⟨(blockIndex 146), (blockIndex 290), mark146, mark290, template418, [
       (EN.Certificate.SharedKeys.v40708, maskMove638), (EN.Certificate.SharedKeys.v40841,
       maskMove1428)]⟩,
     ⟨(blockIndex 146), (blockIndex 291), mark146, mark291, template419, [
       (EN.Certificate.SharedKeys.v40770, maskMove644), (EN.Certificate.SharedKeys.v40871,
       maskMove1436)]⟩,
     ⟨(blockIndex 146), (blockIndex 292), mark146, mark292, template419, [
       (EN.Certificate.SharedKeys.v40780, maskMove644), (EN.Certificate.SharedKeys.v40872,
       maskMove1438)]⟩,
     ⟨(blockIndex 146), (blockIndex 294), mark146, mark294, template419, [
       (EN.Certificate.SharedKeys.v40781, maskMove644), (EN.Certificate.SharedKeys.v40873,
       maskMove1438)]⟩,
     ⟨(blockIndex 146), (blockIndex 295), mark146, mark295, template419, [
       (EN.Certificate.SharedKeys.v40760, maskMove644), (EN.Certificate.SharedKeys.v40865,
       maskMove1438)]⟩,
     ⟨(blockIndex 146), (blockIndex 296), mark146, mark296, template419, [
       (EN.Certificate.SharedKeys.v40786, maskMove644), (EN.Certificate.SharedKeys.v40880,
       maskMove1438)]⟩,
     ⟨(blockIndex 146), (blockIndex 298), mark146, mark298, template419, [
       (EN.Certificate.SharedKeys.v40782, maskMove644), (EN.Certificate.SharedKeys.v40875,
       maskMove1438)]⟩,
     ⟨(blockIndex 146), (blockIndex 299), mark146, mark299, template419, [
       (EN.Certificate.SharedKeys.v40783, maskMove644), (EN.Certificate.SharedKeys.v40876,
       maskMove1438)]⟩,
     ⟨(blockIndex 146), (blockIndex 301), mark146, mark301, template419, [
       (EN.Certificate.SharedKeys.v40784, maskMove644), (EN.Certificate.SharedKeys.v40877,
       maskMove1438)]⟩,
     ⟨(blockIndex 147), (blockIndex 147), mark147, mark147, template406, [
       (EN.Certificate.SharedKeys.v37001, maskMove287), (EN.Certificate.SharedKeys.v38127,
       maskMove1039)]⟩,
     ⟨(blockIndex 147), (blockIndex 148), mark147, mark148, template406, [
       (EN.Certificate.SharedKeys.v37002, maskMove287), (EN.Certificate.SharedKeys.v38128,
       maskMove1039)]⟩,
     ⟨(blockIndex 147), (blockIndex 149), mark147, mark149, template406, [
       (EN.Certificate.SharedKeys.v37003, maskMove288), (EN.Certificate.SharedKeys.v38125,
       maskMove1040)]⟩,
     ⟨(blockIndex 147), (blockIndex 150), mark147, mark150, template406, [
       (EN.Certificate.SharedKeys.v37004, maskMove288), (EN.Certificate.SharedKeys.v38129,
       maskMove1040)]⟩,
     ⟨(blockIndex 147), (blockIndex 151), mark147, mark151, template406, [
       (EN.Certificate.SharedKeys.v37005, maskMove288), (EN.Certificate.SharedKeys.v38130,
       maskMove1040)]⟩,
     ⟨(blockIndex 147), (blockIndex 152), mark147, mark152, template407, [
       (EN.Certificate.SharedKeys.v09389, maskMove40)]⟩,
     ⟨(blockIndex 147), (blockIndex 153), mark147, mark153, template408, [
       (EN.Certificate.SharedKeys.v34755, maskMove431), (EN.Certificate.SharedKeys.v35231,
       maskMove1169)]⟩,
     ⟨(blockIndex 147), (blockIndex 154), mark147, mark154, template407, [
       (EN.Certificate.SharedKeys.v09426, maskMove40)]⟩,
     ⟨(blockIndex 147), (blockIndex 155), mark147, mark155, template408, [
       (EN.Certificate.SharedKeys.v34766, maskMove431), (EN.Certificate.SharedKeys.v35243,
       maskMove1169)]⟩,
     ⟨(blockIndex 147), (blockIndex 156), mark147, mark156, template407, [
       (EN.Certificate.SharedKeys.v09433, maskMove41)]⟩,
     ⟨(blockIndex 147), (blockIndex 157), mark147, mark157, template408, [
       (EN.Certificate.SharedKeys.v34767, maskMove432), (EN.Certificate.SharedKeys.v35244,
       maskMove1170)]⟩,
     ⟨(blockIndex 147), (blockIndex 158), mark147, mark158, template407, [
       (EN.Certificate.SharedKeys.v09450, maskMove40)]⟩,
     ⟨(blockIndex 147), (blockIndex 159), mark147, mark159, template408, [
       (EN.Certificate.SharedKeys.v34761, maskMove431), (EN.Certificate.SharedKeys.v35237,
       maskMove1169)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives17504
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives17536


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0012

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 147), (blockIndex 160), mark147, mark160, template407, [
      (EN.Certificate.SharedKeys.v09469, maskMove40)]⟩,
     ⟨(blockIndex 147), (blockIndex 161), mark147, mark161, template408, [
       (EN.Certificate.SharedKeys.v34772, maskMove431), (EN.Certificate.SharedKeys.v35246,
       maskMove1169)]⟩,
     ⟨(blockIndex 147), (blockIndex 162), mark147, mark162, template407, [
       (EN.Certificate.SharedKeys.v09476, maskMove40)]⟩,
     ⟨(blockIndex 147), (blockIndex 163), mark147, mark163, template408, [
       (EN.Certificate.SharedKeys.v34773, maskMove431), (EN.Certificate.SharedKeys.v35247,
       maskMove1169)]⟩,
     ⟨(blockIndex 147), (blockIndex 164), mark147, mark164, template408, [
       (EN.Certificate.SharedKeys.v34776, maskMove431), (EN.Certificate.SharedKeys.v35248,
       maskMove1169)]⟩,
     ⟨(blockIndex 147), (blockIndex 165), mark147, mark165, template409, [
       (EN.Certificate.SharedKeys.v34839, maskMove438), (EN.Certificate.SharedKeys.v35411,
       maskMove1174)]⟩,
     ⟨(blockIndex 147), (blockIndex 166), mark147, mark166, template409, [
       (EN.Certificate.SharedKeys.v34851, maskMove438), (EN.Certificate.SharedKeys.v35434,
       maskMove1174)]⟩,
     ⟨(blockIndex 147), (blockIndex 167), mark147, mark167, template409, [
       (EN.Certificate.SharedKeys.v34852, maskMove440), (EN.Certificate.SharedKeys.v35435,
       maskMove1175)]⟩,
     ⟨(blockIndex 147), (blockIndex 168), mark147, mark168, template409, [
       (EN.Certificate.SharedKeys.v34846, maskMove438), (EN.Certificate.SharedKeys.v35426,
       maskMove1174)]⟩,
     ⟨(blockIndex 147), (blockIndex 169), mark147, mark169, template409, [
       (EN.Certificate.SharedKeys.v34846, maskMove439), (EN.Certificate.SharedKeys.v35419,
       maskMove1174)]⟩,
     ⟨(blockIndex 147), (blockIndex 170), mark147, mark170, template409, [
       (EN.Certificate.SharedKeys.v34857, maskMove438), (EN.Certificate.SharedKeys.v35451,
       maskMove1174)]⟩,
     ⟨(blockIndex 147), (blockIndex 171), mark147, mark171, template409, [
       (EN.Certificate.SharedKeys.v34858, maskMove438), (EN.Certificate.SharedKeys.v35452,
       maskMove1174)]⟩,
     ⟨(blockIndex 147), (blockIndex 172), mark147, mark172, template409, [
       (EN.Certificate.SharedKeys.v34861, maskMove438), (EN.Certificate.SharedKeys.v35453,
       maskMove1174)]⟩,
     ⟨(blockIndex 147), (blockIndex 173), mark147, mark173, template410, [
       (EN.Certificate.SharedKeys.v35222, maskMove458), (EN.Certificate.SharedKeys.v35966,
       maskMove1190)]⟩,
     ⟨(blockIndex 147), (blockIndex 174), mark147, mark174, template410, [
       (EN.Certificate.SharedKeys.v35241, maskMove456), (EN.Certificate.SharedKeys.v35980,
       maskMove1190)]⟩,
     ⟨(blockIndex 147), (blockIndex 175), mark147, mark175, template410, [
       (EN.Certificate.SharedKeys.v35242, maskMove457), (EN.Certificate.SharedKeys.v35981,
       maskMove1191)]⟩,
     ⟨(blockIndex 147), (blockIndex 176), mark147, mark176, template410, [
       (EN.Certificate.SharedKeys.v35236, maskMove456), (EN.Certificate.SharedKeys.v35974,
       maskMove1190)]⟩,
     ⟨(blockIndex 147), (blockIndex 177), mark147, mark177, template410, [
       (EN.Certificate.SharedKeys.v35239, maskMove458), (EN.Certificate.SharedKeys.v35992,
       maskMove1190)]⟩,
     ⟨(blockIndex 147), (blockIndex 178), mark147, mark178, template410, [
       (EN.Certificate.SharedKeys.v35240, maskMove458), (EN.Certificate.SharedKeys.v35993,
       maskMove1190)]⟩,
     ⟨(blockIndex 147), (blockIndex 179), mark147, mark179, template410, [
       (EN.Certificate.SharedKeys.v35234, maskMove458), (EN.Certificate.SharedKeys.v35988,
       maskMove1190)]⟩,
     ⟨(blockIndex 147), (blockIndex 180), mark147, mark180, template410, [
       (EN.Certificate.SharedKeys.v35245, maskMove458), (EN.Certificate.SharedKeys.v35996,
       maskMove1190)]⟩,
     ⟨(blockIndex 147), (blockIndex 181), mark147, mark181, template411, [
       (EN.Certificate.SharedKeys.v35401, maskMove462), (EN.Certificate.SharedKeys.v36101,
       maskMove1196)]⟩,
     ⟨(blockIndex 147), (blockIndex 182), mark147, mark182, template411, [
       (EN.Certificate.SharedKeys.v35432, maskMove462), (EN.Certificate.SharedKeys.v36122,
       maskMove1196)]⟩,
     ⟨(blockIndex 147), (blockIndex 183), mark147, mark183, template411, [
       (EN.Certificate.SharedKeys.v35433, maskMove463), (EN.Certificate.SharedKeys.v36123,
       maskMove1197)]⟩,
     ⟨(blockIndex 147), (blockIndex 184), mark147, mark184, template411, [
       (EN.Certificate.SharedKeys.v35425, maskMove462), (EN.Certificate.SharedKeys.v36116,
       maskMove1196)]⟩,
     ⟨(blockIndex 147), (blockIndex 185), mark147, mark185, template411, [
       (EN.Certificate.SharedKeys.v35418, maskMove462), (EN.Certificate.SharedKeys.v36110,
       maskMove1196)]⟩,
     ⟨(blockIndex 147), (blockIndex 186), mark147, mark186, template411, [
       (EN.Certificate.SharedKeys.v35446, maskMove462), (EN.Certificate.SharedKeys.v36134,
       maskMove1196)]⟩,
     ⟨(blockIndex 147), (blockIndex 187), mark147, mark187, template411, [
       (EN.Certificate.SharedKeys.v35447, maskMove462), (EN.Certificate.SharedKeys.v36135,
       maskMove1196)]⟩,
     ⟨(blockIndex 147), (blockIndex 188), mark147, mark188, template411, [
       (EN.Certificate.SharedKeys.v35443, maskMove462), (EN.Certificate.SharedKeys.v36130,
       maskMove1196)]⟩,
     ⟨(blockIndex 147), (blockIndex 189), mark147, mark189, template411, [
       (EN.Certificate.SharedKeys.v35450, maskMove462), (EN.Certificate.SharedKeys.v36138,
       maskMove1196)]⟩,
     ⟨(blockIndex 147), (blockIndex 190), mark147, mark190, template412, [
       (EN.Certificate.SharedKeys.v38618, maskMove472), (EN.Certificate.SharedKeys.v39628,
       maskMove1207)]⟩,
     ⟨(blockIndex 147), (blockIndex 191), mark147, mark191, template412, [
       (EN.Certificate.SharedKeys.v38628, maskMove472), (EN.Certificate.SharedKeys.v39639,
       maskMove1207)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives17536
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives17568


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0012

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 147), (blockIndex 192), mark147, mark192, template412, [
      (EN.Certificate.SharedKeys.v38635, maskMove472), (EN.Certificate.SharedKeys.v39649,
      maskMove1207)]⟩,
     ⟨(blockIndex 147), (blockIndex 193), mark147, mark193, template412, [
       (EN.Certificate.SharedKeys.v38641, maskMove472), (EN.Certificate.SharedKeys.v39658,
       maskMove1207)]⟩,
     ⟨(blockIndex 147), (blockIndex 194), mark147, mark194, template412, [
       (EN.Certificate.SharedKeys.v38655, maskMove472), (EN.Certificate.SharedKeys.v39693,
       maskMove1207)]⟩,
     ⟨(blockIndex 147), (blockIndex 195), mark147, mark195, template412, [
       (EN.Certificate.SharedKeys.v38656, maskMove472), (EN.Certificate.SharedKeys.v39694,
       maskMove1207)]⟩,
     ⟨(blockIndex 147), (blockIndex 196), mark147, mark196, template412, [
       (EN.Certificate.SharedKeys.v38646, maskMove472), (EN.Certificate.SharedKeys.v39673,
       maskMove1207)]⟩,
     ⟨(blockIndex 147), (blockIndex 197), mark147, mark197, template412, [
       (EN.Certificate.SharedKeys.v38650, maskMove472), (EN.Certificate.SharedKeys.v39679,
       maskMove1207)]⟩,
     ⟨(blockIndex 147), (blockIndex 198), mark147, mark198, template413, [
       (EN.Certificate.SharedKeys.v38679, maskMove475), (EN.Certificate.SharedKeys.v39733,
       maskMove1209)]⟩,
     ⟨(blockIndex 147), (blockIndex 199), mark147, mark199, template413, [
       (EN.Certificate.SharedKeys.v38689, maskMove475), (EN.Certificate.SharedKeys.v39744,
       maskMove1209)]⟩,
     ⟨(blockIndex 147), (blockIndex 200), mark147, mark200, template413, [
       (EN.Certificate.SharedKeys.v38696, maskMove475), (EN.Certificate.SharedKeys.v39754,
       maskMove1209)]⟩,
     ⟨(blockIndex 147), (blockIndex 201), mark147, mark201, template413, [
       (EN.Certificate.SharedKeys.v38702, maskMove475), (EN.Certificate.SharedKeys.v39763,
       maskMove1209)]⟩,
     ⟨(blockIndex 147), (blockIndex 202), mark147, mark202, template413, [
       (EN.Certificate.SharedKeys.v38669, maskMove475), (EN.Certificate.SharedKeys.v39708,
       maskMove1209)]⟩,
     ⟨(blockIndex 147), (blockIndex 203), mark147, mark203, template413, [
       (EN.Certificate.SharedKeys.v38716, maskMove475), (EN.Certificate.SharedKeys.v39798,
       maskMove1209)]⟩,
     ⟨(blockIndex 147), (blockIndex 204), mark147, mark204, template413, [
       (EN.Certificate.SharedKeys.v38717, maskMove475), (EN.Certificate.SharedKeys.v39799,
       maskMove1209)]⟩,
     ⟨(blockIndex 147), (blockIndex 205), mark147, mark205, template413, [
       (EN.Certificate.SharedKeys.v38707, maskMove475), (EN.Certificate.SharedKeys.v39778,
       maskMove1209)]⟩,
     ⟨(blockIndex 147), (blockIndex 206), mark147, mark206, template413, [
       (EN.Certificate.SharedKeys.v38711, maskMove475), (EN.Certificate.SharedKeys.v39784,
       maskMove1209)]⟩,
     ⟨(blockIndex 147), (blockIndex 207), mark147, mark207, template414, [
       (EN.Certificate.SharedKeys.v39614, maskMove485), (EN.Certificate.SharedKeys.v40210,
       maskMove1219)]⟩,
     ⟨(blockIndex 147), (blockIndex 208), mark147, mark208, template414, [
       (EN.Certificate.SharedKeys.v39637, maskMove485), (EN.Certificate.SharedKeys.v40221,
       maskMove1219)]⟩,
     ⟨(blockIndex 147), (blockIndex 209), mark147, mark209, template414, [
       (EN.Certificate.SharedKeys.v39647, maskMove485), (EN.Certificate.SharedKeys.v40229,
       maskMove1219)]⟩,
     ⟨(blockIndex 147), (blockIndex 210), mark147, mark210, template414, [
       (EN.Certificate.SharedKeys.v39656, maskMove485), (EN.Certificate.SharedKeys.v40236,
       maskMove1219)]⟩,
     ⟨(blockIndex 147), (blockIndex 211), mark147, mark211, template414, [
       (EN.Certificate.SharedKeys.v39686, maskMove485), (EN.Certificate.SharedKeys.v40259,
       maskMove1219)]⟩,
     ⟨(blockIndex 147), (blockIndex 212), mark147, mark212, template414, [
       (EN.Certificate.SharedKeys.v39687, maskMove485), (EN.Certificate.SharedKeys.v40260,
       maskMove1219)]⟩,
     ⟨(blockIndex 147), (blockIndex 213), mark147, mark213, template414, [
       (EN.Certificate.SharedKeys.v39664, maskMove485), (EN.Certificate.SharedKeys.v40243,
       maskMove1219)]⟩,
     ⟨(blockIndex 147), (blockIndex 214), mark147, mark214, template414, [
       (EN.Certificate.SharedKeys.v39671, maskMove485), (EN.Certificate.SharedKeys.v40250,
       maskMove1219)]⟩,
     ⟨(blockIndex 147), (blockIndex 215), mark147, mark215, template414, [
       (EN.Certificate.SharedKeys.v39677, maskMove485), (EN.Certificate.SharedKeys.v40254,
       maskMove1219)]⟩,
     ⟨(blockIndex 147), (blockIndex 216), mark147, mark216, template415, [
       (EN.Certificate.SharedKeys.v39719, maskMove487), (EN.Certificate.SharedKeys.v40286,
       maskMove1222)]⟩,
     ⟨(blockIndex 147), (blockIndex 217), mark147, mark217, template415, [
       (EN.Certificate.SharedKeys.v39742, maskMove487), (EN.Certificate.SharedKeys.v40297,
       maskMove1222)]⟩,
     ⟨(blockIndex 147), (blockIndex 218), mark147, mark218, template415, [
       (EN.Certificate.SharedKeys.v39752, maskMove487), (EN.Certificate.SharedKeys.v40305,
       maskMove1222)]⟩,
     ⟨(blockIndex 147), (blockIndex 219), mark147, mark219, template415, [
       (EN.Certificate.SharedKeys.v39761, maskMove487), (EN.Certificate.SharedKeys.v40312,
       maskMove1222)]⟩,
     ⟨(blockIndex 147), (blockIndex 220), mark147, mark220, template415, [
       (EN.Certificate.SharedKeys.v39706, maskMove487), (EN.Certificate.SharedKeys.v40274,
       maskMove1222)]⟩,
     ⟨(blockIndex 147), (blockIndex 221), mark147, mark221, template415, [
       (EN.Certificate.SharedKeys.v39791, maskMove487), (EN.Certificate.SharedKeys.v40335,
       maskMove1222)]⟩,
     ⟨(blockIndex 147), (blockIndex 222), mark147, mark222, template415, [
       (EN.Certificate.SharedKeys.v39792, maskMove487), (EN.Certificate.SharedKeys.v40336,
       maskMove1222)]⟩,
     ⟨(blockIndex 147), (blockIndex 223), mark147, mark223, template415, [
       (EN.Certificate.SharedKeys.v39769, maskMove487), (EN.Certificate.SharedKeys.v40319,
       maskMove1222)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives17568
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives1760


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0002

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 9), (blockIndex 160), mark9, mark160, template78, [
      (EN.Certificate.SharedKeys.v04169, maskMove3)]⟩,
     ⟨(blockIndex 9), (blockIndex 161), mark9, mark161, template79, [
       (EN.Certificate.SharedKeys.v16805, maskMove291), (EN.Certificate.SharedKeys.v19917,
       maskMove1046)]⟩,
     ⟨(blockIndex 9), (blockIndex 162), mark9, mark162, template78, [
       (EN.Certificate.SharedKeys.v04175, maskMove3)]⟩,
     ⟨(blockIndex 9), (blockIndex 163), mark9, mark163, template79, [
       (EN.Certificate.SharedKeys.v16806, maskMove291), (EN.Certificate.SharedKeys.v19918,
       maskMove1046)]⟩,
     ⟨(blockIndex 9), (blockIndex 164), mark9, mark164, template79, [
       (EN.Certificate.SharedKeys.v16807, maskMove291), (EN.Certificate.SharedKeys.v19919,
       maskMove1046)]⟩,
     ⟨(blockIndex 9), (blockIndex 165), mark9, mark165, template80, [
       (EN.Certificate.SharedKeys.v16836, maskMove293), (EN.Certificate.SharedKeys.v19928,
       maskMove1049)]⟩,
     ⟨(blockIndex 9), (blockIndex 166), mark9, mark166, template80, [
       (EN.Certificate.SharedKeys.v16846, maskMove293), (EN.Certificate.SharedKeys.v19931,
       maskMove1051)]⟩,
     ⟨(blockIndex 9), (blockIndex 167), mark9, mark167, template80, [
       (EN.Certificate.SharedKeys.v16847, maskMove293), (EN.Certificate.SharedKeys.v19932,
       maskMove1051)]⟩,
     ⟨(blockIndex 9), (blockIndex 168), mark9, mark168, template80, [
       (EN.Certificate.SharedKeys.v16842, maskMove293), (EN.Certificate.SharedKeys.v19933,
       maskMove1049)]⟩,
     ⟨(blockIndex 9), (blockIndex 169), mark9, mark169, template80, [
       (EN.Certificate.SharedKeys.v16842, maskMove294), (EN.Certificate.SharedKeys.v19927,
       maskMove1051)]⟩,
     ⟨(blockIndex 9), (blockIndex 170), mark9, mark170, template80, [
       (EN.Certificate.SharedKeys.v16849, maskMove293), (EN.Certificate.SharedKeys.v19935,
       maskMove1051)]⟩,
     ⟨(blockIndex 9), (blockIndex 171), mark9, mark171, template80, [
       (EN.Certificate.SharedKeys.v16850, maskMove293), (EN.Certificate.SharedKeys.v19936,
       maskMove1051)]⟩,
     ⟨(blockIndex 9), (blockIndex 172), mark9, mark172, template80, [
       (EN.Certificate.SharedKeys.v16851, maskMove293), (EN.Certificate.SharedKeys.v19934,
       maskMove1051)]⟩,
     ⟨(blockIndex 9), (blockIndex 173), mark9, mark173, template81, [
       (EN.Certificate.SharedKeys.v17137, maskMove311), (EN.Certificate.SharedKeys.v19954,
       maskMove1063)]⟩,
     ⟨(blockIndex 9), (blockIndex 174), mark9, mark174, template81, [
       (EN.Certificate.SharedKeys.v17148, maskMove311), (EN.Certificate.SharedKeys.v19965,
       maskMove1063)]⟩,
     ⟨(blockIndex 9), (blockIndex 175), mark9, mark175, template81, [
       (EN.Certificate.SharedKeys.v17149, maskMove311), (EN.Certificate.SharedKeys.v19966,
       maskMove1063)]⟩,
     ⟨(blockIndex 9), (blockIndex 176), mark9, mark176, template81, [
       (EN.Certificate.SharedKeys.v17143, maskMove311), (EN.Certificate.SharedKeys.v19960,
       maskMove1063)]⟩,
     ⟨(blockIndex 9), (blockIndex 177), mark9, mark177, template81, [
       (EN.Certificate.SharedKeys.v17152, maskMove311), (EN.Certificate.SharedKeys.v19968,
       maskMove1063)]⟩,
     ⟨(blockIndex 9), (blockIndex 178), mark9, mark178, template81, [
       (EN.Certificate.SharedKeys.v17153, maskMove311), (EN.Certificate.SharedKeys.v19969,
       maskMove1063)]⟩,
     ⟨(blockIndex 9), (blockIndex 179), mark9, mark179, template81, [
       (EN.Certificate.SharedKeys.v17151, maskMove311), (EN.Certificate.SharedKeys.v19967,
       maskMove1063)]⟩,
     ⟨(blockIndex 9), (blockIndex 180), mark9, mark180, template81, [
       (EN.Certificate.SharedKeys.v17154, maskMove311), (EN.Certificate.SharedKeys.v19970,
       maskMove1063)]⟩,
     ⟨(blockIndex 9), (blockIndex 181), mark9, mark181, template82, [
       (EN.Certificate.SharedKeys.v17200, maskMove313), (EN.Certificate.SharedKeys.v19982,
       maskMove1066)]⟩,
     ⟨(blockIndex 9), (blockIndex 182), mark9, mark182, template82, [
       (EN.Certificate.SharedKeys.v17218, maskMove313), (EN.Certificate.SharedKeys.v19986,
       maskMove1068)]⟩,
     ⟨(blockIndex 9), (blockIndex 183), mark9, mark183, template82, [
       (EN.Certificate.SharedKeys.v17219, maskMove313), (EN.Certificate.SharedKeys.v19987,
       maskMove1068)]⟩,
     ⟨(blockIndex 9), (blockIndex 184), mark9, mark184, template82, [
       (EN.Certificate.SharedKeys.v17213, maskMove313), (EN.Certificate.SharedKeys.v19988,
       maskMove1066)]⟩,
     ⟨(blockIndex 9), (blockIndex 185), mark9, mark185, template82, [
       (EN.Certificate.SharedKeys.v17207, maskMove313), (EN.Certificate.SharedKeys.v19981,
       maskMove1068)]⟩,
     ⟨(blockIndex 9), (blockIndex 186), mark9, mark186, template82, [
       (EN.Certificate.SharedKeys.v17222, maskMove313), (EN.Certificate.SharedKeys.v19991,
       maskMove1068)]⟩,
     ⟨(blockIndex 9), (blockIndex 187), mark9, mark187, template82, [
       (EN.Certificate.SharedKeys.v17223, maskMove313), (EN.Certificate.SharedKeys.v19992,
       maskMove1068)]⟩,
     ⟨(blockIndex 9), (blockIndex 188), mark9, mark188, template82, [
       (EN.Certificate.SharedKeys.v17221, maskMove313), (EN.Certificate.SharedKeys.v19989,
       maskMove1068)]⟩,
     ⟨(blockIndex 9), (blockIndex 189), mark9, mark189, template82, [
       (EN.Certificate.SharedKeys.v17224, maskMove313), (EN.Certificate.SharedKeys.v19990,
       maskMove1068)]⟩,
     ⟨(blockIndex 9), (blockIndex 190), mark9, mark190, template83, [
       (EN.Certificate.SharedKeys.v18299, maskMove363), (EN.Certificate.SharedKeys.v20276,
       maskMove1098)]⟩,
     ⟨(blockIndex 9), (blockIndex 191), mark9, mark191, template83, [
       (EN.Certificate.SharedKeys.v18307, maskMove363), (EN.Certificate.SharedKeys.v20283,
       maskMove1098)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives1760
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives17600


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0012

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0013

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 147), (blockIndex 224), mark147, mark224, template415, [
      (EN.Certificate.SharedKeys.v39776, maskMove487), (EN.Certificate.SharedKeys.v40326,
      maskMove1222)]⟩,
     ⟨(blockIndex 147), (blockIndex 225), mark147, mark225, template415, [
       (EN.Certificate.SharedKeys.v39782, maskMove487), (EN.Certificate.SharedKeys.v40330,
       maskMove1222)]⟩,
     ⟨(blockIndex 147), (blockIndex 226), mark147, mark226, template420, [
       (EN.Certificate.SharedKeys.v38619, maskMove580), (EN.Certificate.SharedKeys.v39629,
       maskMove1357)]⟩,
     ⟨(blockIndex 147), (blockIndex 227), mark147, mark227, template420, [
       (EN.Certificate.SharedKeys.v38636, maskMove580), (EN.Certificate.SharedKeys.v39650,
       maskMove1357)]⟩,
     ⟨(blockIndex 147), (blockIndex 228), mark147, mark228, template420, [
       (EN.Certificate.SharedKeys.v38629, maskMove580), (EN.Certificate.SharedKeys.v39640,
       maskMove1357)]⟩,
     ⟨(blockIndex 147), (blockIndex 229), mark147, mark229, template420, [
       (EN.Certificate.SharedKeys.v38642, maskMove580), (EN.Certificate.SharedKeys.v39659,
       maskMove1357)]⟩,
     ⟨(blockIndex 147), (blockIndex 230), mark147, mark230, template420, [
       (EN.Certificate.SharedKeys.v38659, maskMove580), (EN.Certificate.SharedKeys.v39695,
       maskMove1357)]⟩,
     ⟨(blockIndex 147), (blockIndex 231), mark147, mark231, template420, [
       (EN.Certificate.SharedKeys.v38656, maskMove580), (EN.Certificate.SharedKeys.v39694,
       maskMove1357)]⟩,
     ⟨(blockIndex 147), (blockIndex 232), mark147, mark232, template420, [
       (EN.Certificate.SharedKeys.v38647, maskMove580), (EN.Certificate.SharedKeys.v39674,
       maskMove1357)]⟩,
     ⟨(blockIndex 147), (blockIndex 233), mark147, mark233, template420, [
       (EN.Certificate.SharedKeys.v38651, maskMove580), (EN.Certificate.SharedKeys.v39680,
       maskMove1357)]⟩,
     ⟨(blockIndex 147), (blockIndex 234), mark147, mark234, template421, [
       (EN.Certificate.SharedKeys.v38680, maskMove583), (EN.Certificate.SharedKeys.v39734,
       maskMove1359)]⟩,
     ⟨(blockIndex 147), (blockIndex 235), mark147, mark235, template421, [
       (EN.Certificate.SharedKeys.v38697, maskMove583), (EN.Certificate.SharedKeys.v39755,
       maskMove1359)]⟩,
     ⟨(blockIndex 147), (blockIndex 236), mark147, mark236, template421, [
       (EN.Certificate.SharedKeys.v38690, maskMove583), (EN.Certificate.SharedKeys.v39745,
       maskMove1359)]⟩,
     ⟨(blockIndex 147), (blockIndex 237), mark147, mark237, template421, [
       (EN.Certificate.SharedKeys.v38703, maskMove583), (EN.Certificate.SharedKeys.v39764,
       maskMove1359)]⟩,
     ⟨(blockIndex 147), (blockIndex 238), mark147, mark238, template421, [
       (EN.Certificate.SharedKeys.v38670, maskMove583), (EN.Certificate.SharedKeys.v39709,
       maskMove1359)]⟩,
     ⟨(blockIndex 147), (blockIndex 239), mark147, mark239, template421, [
       (EN.Certificate.SharedKeys.v38720, maskMove583), (EN.Certificate.SharedKeys.v39800,
       maskMove1359)]⟩,
     ⟨(blockIndex 147), (blockIndex 240), mark147, mark240, template421, [
       (EN.Certificate.SharedKeys.v38717, maskMove583), (EN.Certificate.SharedKeys.v39799,
       maskMove1359)]⟩,
     ⟨(blockIndex 147), (blockIndex 241), mark147, mark241, template421, [
       (EN.Certificate.SharedKeys.v38708, maskMove583), (EN.Certificate.SharedKeys.v39779,
       maskMove1359)]⟩,
     ⟨(blockIndex 147), (blockIndex 242), mark147, mark242, template421, [
       (EN.Certificate.SharedKeys.v38712, maskMove583), (EN.Certificate.SharedKeys.v39785,
       maskMove1359)]⟩,
     ⟨(blockIndex 147), (blockIndex 243), mark147, mark243, template422, [
       (EN.Certificate.SharedKeys.v39615, maskMove593), (EN.Certificate.SharedKeys.v40211,
       maskMove1369)]⟩,
     ⟨(blockIndex 147), (blockIndex 244), mark147, mark244, template422, [
       (EN.Certificate.SharedKeys.v39648, maskMove593), (EN.Certificate.SharedKeys.v40230,
       maskMove1369)]⟩,
     ⟨(blockIndex 147), (blockIndex 245), mark147, mark245, template422, [
       (EN.Certificate.SharedKeys.v39638, maskMove593), (EN.Certificate.SharedKeys.v40222,
       maskMove1369)]⟩,
     ⟨(blockIndex 147), (blockIndex 246), mark147, mark246, template422, [
       (EN.Certificate.SharedKeys.v39657, maskMove593), (EN.Certificate.SharedKeys.v40237,
       maskMove1369)]⟩,
     ⟨(blockIndex 147), (blockIndex 247), mark147, mark247, template422, [
       (EN.Certificate.SharedKeys.v39690, maskMove593), (EN.Certificate.SharedKeys.v40263,
       maskMove1369)]⟩,
     ⟨(blockIndex 147), (blockIndex 248), mark147, mark248, template422, [
       (EN.Certificate.SharedKeys.v39687, maskMove593), (EN.Certificate.SharedKeys.v40260,
       maskMove1369)]⟩,
     ⟨(blockIndex 147), (blockIndex 249), mark147, mark249, template422, [
       (EN.Certificate.SharedKeys.v39665, maskMove593), (EN.Certificate.SharedKeys.v40244,
       maskMove1369)]⟩,
     ⟨(blockIndex 147), (blockIndex 250), mark147, mark250, template422, [
       (EN.Certificate.SharedKeys.v39672, maskMove593), (EN.Certificate.SharedKeys.v40251,
       maskMove1369)]⟩,
     ⟨(blockIndex 147), (blockIndex 251), mark147, mark251, template422, [
       (EN.Certificate.SharedKeys.v39678, maskMove593), (EN.Certificate.SharedKeys.v40255,
       maskMove1369)]⟩,
     ⟨(blockIndex 147), (blockIndex 252), mark147, mark252, template423, [
       (EN.Certificate.SharedKeys.v39720, maskMove595), (EN.Certificate.SharedKeys.v40287,
       maskMove1372)]⟩,
     ⟨(blockIndex 147), (blockIndex 253), mark147, mark253, template423, [
       (EN.Certificate.SharedKeys.v39753, maskMove595), (EN.Certificate.SharedKeys.v40306,
       maskMove1372)]⟩,
     ⟨(blockIndex 147), (blockIndex 254), mark147, mark254, template423, [
       (EN.Certificate.SharedKeys.v39743, maskMove595), (EN.Certificate.SharedKeys.v40298,
       maskMove1372)]⟩,
     ⟨(blockIndex 147), (blockIndex 255), mark147, mark255, template423, [
       (EN.Certificate.SharedKeys.v39762, maskMove595), (EN.Certificate.SharedKeys.v40313,
       maskMove1372)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives17600
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives17632


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0011

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0013

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 147), (blockIndex 256), mark147, mark256, template423, [
      (EN.Certificate.SharedKeys.v39707, maskMove595), (EN.Certificate.SharedKeys.v40275,
      maskMove1372)]⟩,
     ⟨(blockIndex 147), (blockIndex 257), mark147, mark257, template423, [
       (EN.Certificate.SharedKeys.v39795, maskMove595), (EN.Certificate.SharedKeys.v40339,
       maskMove1372)]⟩,
     ⟨(blockIndex 147), (blockIndex 258), mark147, mark258, template423, [
       (EN.Certificate.SharedKeys.v39792, maskMove595), (EN.Certificate.SharedKeys.v40336,
       maskMove1372)]⟩,
     ⟨(blockIndex 147), (blockIndex 259), mark147, mark259, template423, [
       (EN.Certificate.SharedKeys.v39770, maskMove595), (EN.Certificate.SharedKeys.v40320,
       maskMove1372)]⟩,
     ⟨(blockIndex 147), (blockIndex 260), mark147, mark260, template423, [
       (EN.Certificate.SharedKeys.v39777, maskMove595), (EN.Certificate.SharedKeys.v40327,
       maskMove1372)]⟩,
     ⟨(blockIndex 147), (blockIndex 261), mark147, mark261, template423, [
       (EN.Certificate.SharedKeys.v39783, maskMove595), (EN.Certificate.SharedKeys.v40331,
       maskMove1372)]⟩,
     ⟨(blockIndex 147), (blockIndex 262), mark147, mark262, template416, [
       (EN.Certificate.SharedKeys.v40473, maskMove610), (EN.Certificate.SharedKeys.v40711,
       maskMove1390)]⟩,
     ⟨(blockIndex 147), (blockIndex 263), mark147, mark263, template416, [
       (EN.Certificate.SharedKeys.v40482, maskMove610), (EN.Certificate.SharedKeys.v40722,
       maskMove1390)]⟩,
     ⟨(blockIndex 147), (blockIndex 264), mark147, mark264, template416, [
       (EN.Certificate.SharedKeys.v40483, maskMove611), (EN.Certificate.SharedKeys.v40723,
       maskMove1391)]⟩,
     ⟨(blockIndex 147), (blockIndex 265), mark147, mark265, template416, [
       (EN.Certificate.SharedKeys.v40488, maskMove610), (EN.Certificate.SharedKeys.v40730,
       maskMove1390)]⟩,
     ⟨(blockIndex 147), (blockIndex 266), mark147, mark266, template416, [
       (EN.Certificate.SharedKeys.v40500, maskMove610), (EN.Certificate.SharedKeys.v40756,
       maskMove1390)]⟩,
     ⟨(blockIndex 147), (blockIndex 267), mark147, mark267, template416, [
       (EN.Certificate.SharedKeys.v40501, maskMove610), (EN.Certificate.SharedKeys.v40757,
       maskMove1390)]⟩,
     ⟨(blockIndex 147), (blockIndex 268), mark147, mark268, template416, [
       (EN.Certificate.SharedKeys.v40493, maskMove610), (EN.Certificate.SharedKeys.v40743,
       maskMove1390)]⟩,
     ⟨(blockIndex 147), (blockIndex 269), mark147, mark269, template416, [
       (EN.Certificate.SharedKeys.v40494, maskMove611), (EN.Certificate.SharedKeys.v40744,
       maskMove1391)]⟩,
     ⟨(blockIndex 147), (blockIndex 270), mark147, mark270, template416, [
       (EN.Certificate.SharedKeys.v40497, maskMove610), (EN.Certificate.SharedKeys.v40748,
       maskMove1390)]⟩,
     ⟨(blockIndex 147), (blockIndex 271), mark147, mark271, template417, [
       (EN.Certificate.SharedKeys.v40519, maskMove616), (EN.Certificate.SharedKeys.v40787,
       maskMove1396)]⟩,
     ⟨(blockIndex 147), (blockIndex 272), mark147, mark272, template417, [
       (EN.Certificate.SharedKeys.v40528, maskMove616), (EN.Certificate.SharedKeys.v40798,
       maskMove1396)]⟩,
     ⟨(blockIndex 147), (blockIndex 273), mark147, mark273, template417, [
       (EN.Certificate.SharedKeys.v40529, maskMove617), (EN.Certificate.SharedKeys.v40799,
       maskMove1397)]⟩,
     ⟨(blockIndex 147), (blockIndex 274), mark147, mark274, template417, [
       (EN.Certificate.SharedKeys.v40534, maskMove616), (EN.Certificate.SharedKeys.v40806,
       maskMove1396)]⟩,
     ⟨(blockIndex 147), (blockIndex 275), mark147, mark275, template417, [
       (EN.Certificate.SharedKeys.v40511, maskMove616), (EN.Certificate.SharedKeys.v40768,
       maskMove1396)]⟩,
     ⟨(blockIndex 147), (blockIndex 276), mark147, mark276, template417, [
       (EN.Certificate.SharedKeys.v40546, maskMove616), (EN.Certificate.SharedKeys.v40832,
       maskMove1396)]⟩,
     ⟨(blockIndex 147), (blockIndex 277), mark147, mark277, template417, [
       (EN.Certificate.SharedKeys.v40547, maskMove616), (EN.Certificate.SharedKeys.v40833,
       maskMove1396)]⟩,
     ⟨(blockIndex 147), (blockIndex 278), mark147, mark278, template417, [
       (EN.Certificate.SharedKeys.v40539, maskMove616), (EN.Certificate.SharedKeys.v40819,
       maskMove1396)]⟩,
     ⟨(blockIndex 147), (blockIndex 279), mark147, mark279, template417, [
       (EN.Certificate.SharedKeys.v40540, maskMove617), (EN.Certificate.SharedKeys.v40820,
       maskMove1397)]⟩,
     ⟨(blockIndex 147), (blockIndex 280), mark147, mark280, template417, [
       (EN.Certificate.SharedKeys.v40543, maskMove616), (EN.Certificate.SharedKeys.v40824,
       maskMove1396)]⟩,
     ⟨(blockIndex 147), (blockIndex 281), mark147, mark281, template418, [
       (EN.Certificate.SharedKeys.v40701, maskMove638), (EN.Certificate.SharedKeys.v40843,
       maskMove1426)]⟩,
     ⟨(blockIndex 147), (blockIndex 282), mark147, mark282, template418, [
       (EN.Certificate.SharedKeys.v40720, maskMove638), (EN.Certificate.SharedKeys.v40852,
       maskMove1426)]⟩,
     ⟨(blockIndex 147), (blockIndex 283), mark147, mark283, template418, [
       (EN.Certificate.SharedKeys.v40721, maskMove639), (EN.Certificate.SharedKeys.v40853,
       maskMove1427)]⟩,
     ⟨(blockIndex 147), (blockIndex 284), mark147, mark284, template418, [
       (EN.Certificate.SharedKeys.v40729, maskMove638), (EN.Certificate.SharedKeys.v40857,
       maskMove1426)]⟩,
     ⟨(blockIndex 147), (blockIndex 285), mark147, mark285, template418, [
       (EN.Certificate.SharedKeys.v40752, maskMove638), (EN.Certificate.SharedKeys.v40860,
       maskMove1426)]⟩,
     ⟨(blockIndex 147), (blockIndex 286), mark147, mark286, template418, [
       (EN.Certificate.SharedKeys.v40753, maskMove638), (EN.Certificate.SharedKeys.v40861,
       maskMove1426)]⟩,
     ⟨(blockIndex 147), (blockIndex 287), mark147, mark287, template418, [
       (EN.Certificate.SharedKeys.v40735, maskMove638), (EN.Certificate.SharedKeys.v40843,
       maskMove1430)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives17632
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives17664


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0011

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0012

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0013

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 147), (blockIndex 288), mark147, mark288, template418, [
      (EN.Certificate.SharedKeys.v40741, maskMove638), (EN.Certificate.SharedKeys.v40852,
      maskMove1430)]⟩,
     ⟨(blockIndex 147), (blockIndex 289), mark147, mark289, template418, [
       (EN.Certificate.SharedKeys.v40742, maskMove639), (EN.Certificate.SharedKeys.v40853,
       maskMove1431)]⟩,
     ⟨(blockIndex 147), (blockIndex 290), mark147, mark290, template418, [
       (EN.Certificate.SharedKeys.v40747, maskMove638), (EN.Certificate.SharedKeys.v40857,
       maskMove1430)]⟩,
     ⟨(blockIndex 147), (blockIndex 291), mark147, mark291, template419, [
       (EN.Certificate.SharedKeys.v40777, maskMove644), (EN.Certificate.SharedKeys.v40879,
       maskMove1436)]⟩,
     ⟨(blockIndex 147), (blockIndex 292), mark147, mark292, template419, [
       (EN.Certificate.SharedKeys.v40796, maskMove644), (EN.Certificate.SharedKeys.v40888,
       maskMove1436)]⟩,
     ⟨(blockIndex 147), (blockIndex 293), mark147, mark293, template419, [
       (EN.Certificate.SharedKeys.v40797, maskMove645), (EN.Certificate.SharedKeys.v40889,
       maskMove1437)]⟩,
     ⟨(blockIndex 147), (blockIndex 294), mark147, mark294, template419, [
       (EN.Certificate.SharedKeys.v40805, maskMove644), (EN.Certificate.SharedKeys.v40893,
       maskMove1436)]⟩,
     ⟨(blockIndex 147), (blockIndex 295), mark147, mark295, template419, [
       (EN.Certificate.SharedKeys.v40767, maskMove644), (EN.Certificate.SharedKeys.v40869,
       maskMove1436)]⟩,
     ⟨(blockIndex 147), (blockIndex 296), mark147, mark296, template419, [
       (EN.Certificate.SharedKeys.v40828, maskMove644), (EN.Certificate.SharedKeys.v40896,
       maskMove1436)]⟩,
     ⟨(blockIndex 147), (blockIndex 297), mark147, mark297, template419, [
       (EN.Certificate.SharedKeys.v40829, maskMove644), (EN.Certificate.SharedKeys.v40897,
       maskMove1436)]⟩,
     ⟨(blockIndex 147), (blockIndex 298), mark147, mark298, template419, [
       (EN.Certificate.SharedKeys.v40811, maskMove644), (EN.Certificate.SharedKeys.v40879,
       maskMove1440)]⟩,
     ⟨(blockIndex 147), (blockIndex 299), mark147, mark299, template419, [
       (EN.Certificate.SharedKeys.v40817, maskMove644), (EN.Certificate.SharedKeys.v40888,
       maskMove1440)]⟩,
     ⟨(blockIndex 147), (blockIndex 300), mark147, mark300, template419, [
       (EN.Certificate.SharedKeys.v40818, maskMove645), (EN.Certificate.SharedKeys.v40889,
       maskMove1441)]⟩,
     ⟨(blockIndex 147), (blockIndex 301), mark147, mark301, template419, [
       (EN.Certificate.SharedKeys.v40823, maskMove644), (EN.Certificate.SharedKeys.v40893,
       maskMove1440)]⟩,
     ⟨(blockIndex 149), (blockIndex 149), mark149, mark149, template406, [
       (EN.Certificate.SharedKeys.v37002, maskMove289), (EN.Certificate.SharedKeys.v38124,
       maskMove1039)]⟩,
     ⟨(blockIndex 149), (blockIndex 150), mark149, mark150, template406, [
       (EN.Certificate.SharedKeys.v37005, maskMove289), (EN.Certificate.SharedKeys.v38126,
       maskMove1039)]⟩,
     ⟨(blockIndex 149), (blockIndex 152), mark149, mark152, template407, [
       (EN.Certificate.SharedKeys.v09383, maskMove40)]⟩,
     ⟨(blockIndex 149), (blockIndex 153), mark149, mark153, template408, [
       (EN.Certificate.SharedKeys.v34754, maskMove431), (EN.Certificate.SharedKeys.v35228,
       maskMove1169)]⟩,
     ⟨(blockIndex 149), (blockIndex 154), mark149, mark154, template407, [
       (EN.Certificate.SharedKeys.v09420, maskMove40)]⟩,
     ⟨(blockIndex 149), (blockIndex 155), mark149, mark155, template408, [
       (EN.Certificate.SharedKeys.v34765, maskMove431), (EN.Certificate.SharedKeys.v35230,
       maskMove1171)]⟩,
     ⟨(blockIndex 149), (blockIndex 158), mark149, mark158, template407, [
       (EN.Certificate.SharedKeys.v09445, maskMove40)]⟩,
     ⟨(blockIndex 149), (blockIndex 159), mark149, mark159, template408, [
       (EN.Certificate.SharedKeys.v34760, maskMove431), (EN.Certificate.SharedKeys.v35229,
       maskMove1171)]⟩,
     ⟨(blockIndex 149), (blockIndex 160), mark149, mark160, template407, [
       (EN.Certificate.SharedKeys.v09462, maskMove40)]⟩,
     ⟨(blockIndex 149), (blockIndex 161), mark149, mark161, template408, [
       (EN.Certificate.SharedKeys.v34770, maskMove431), (EN.Certificate.SharedKeys.v35231,
       maskMove1171)]⟩,
     ⟨(blockIndex 149), (blockIndex 164), mark149, mark164, template408, [
       (EN.Certificate.SharedKeys.v34771, maskMove431), (EN.Certificate.SharedKeys.v35232,
       maskMove1171)]⟩,
     ⟨(blockIndex 149), (blockIndex 165), mark149, mark165, template409, [
       (EN.Certificate.SharedKeys.v34838, maskMove438), (EN.Certificate.SharedKeys.v35408,
       maskMove1174)]⟩,
     ⟨(blockIndex 149), (blockIndex 166), mark149, mark166, template409, [
       (EN.Certificate.SharedKeys.v34850, maskMove438), (EN.Certificate.SharedKeys.v35430,
       maskMove1174)]⟩,
     ⟨(blockIndex 149), (blockIndex 168), mark149, mark168, template409, [
       (EN.Certificate.SharedKeys.v34845, maskMove438), (EN.Certificate.SharedKeys.v35423,
       maskMove1174)]⟩,
     ⟨(blockIndex 149), (blockIndex 169), mark149, mark169, template409, [
       (EN.Certificate.SharedKeys.v34845, maskMove439), (EN.Certificate.SharedKeys.v35416,
       maskMove1174)]⟩,
     ⟨(blockIndex 149), (blockIndex 170), mark149, mark170, template409, [
       (EN.Certificate.SharedKeys.v34855, maskMove438), (EN.Certificate.SharedKeys.v35440,
       maskMove1174)]⟩,
     ⟨(blockIndex 149), (blockIndex 172), mark149, mark172, template409, [
       (EN.Certificate.SharedKeys.v34856, maskMove438), (EN.Certificate.SharedKeys.v35441,
       maskMove1174)]⟩,
     ⟨(blockIndex 149), (blockIndex 173), mark149, mark173, template410, [
       (EN.Certificate.SharedKeys.v35220, maskMove458), (EN.Certificate.SharedKeys.v35964,
       maskMove1190)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives17664
end
end
end

section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives17696


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0012

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 149), (blockIndex 174), mark149, mark174, template410, [
      (EN.Certificate.SharedKeys.v35230, maskMove458), (EN.Certificate.SharedKeys.v35978,
      maskMove1190)]⟩,
     ⟨(blockIndex 149), (blockIndex 176), mark149, mark176, template410, [
       (EN.Certificate.SharedKeys.v35229, maskMove458), (EN.Certificate.SharedKeys.v35972,
       maskMove1190)]⟩,
     ⟨(blockIndex 149), (blockIndex 177), mark149, mark177, template410, [
       (EN.Certificate.SharedKeys.v35227, maskMove458), (EN.Certificate.SharedKeys.v35985,
       maskMove1190)]⟩,
     ⟨(blockIndex 149), (blockIndex 179), mark149, mark179, template410, [
       (EN.Certificate.SharedKeys.v35226, maskMove458), (EN.Certificate.SharedKeys.v35984,
       maskMove1190)]⟩,
     ⟨(blockIndex 149), (blockIndex 180), mark149, mark180, template410, [
       (EN.Certificate.SharedKeys.v35232, maskMove458), (EN.Certificate.SharedKeys.v35986,
       maskMove1190)]⟩,
     ⟨(blockIndex 149), (blockIndex 181), mark149, mark181, template411, [
       (EN.Certificate.SharedKeys.v35399, maskMove462), (EN.Certificate.SharedKeys.v36099,
       maskMove1196)]⟩,
     ⟨(blockIndex 149), (blockIndex 182), mark149, mark182, template411, [
       (EN.Certificate.SharedKeys.v35430, maskMove462), (EN.Certificate.SharedKeys.v36120,
       maskMove1196)]⟩,
     ⟨(blockIndex 149), (blockIndex 184), mark149, mark184, template411, [
       (EN.Certificate.SharedKeys.v35423, maskMove462), (EN.Certificate.SharedKeys.v36114,
       maskMove1196)]⟩,
     ⟨(blockIndex 149), (blockIndex 185), mark149, mark185, template411, [
       (EN.Certificate.SharedKeys.v35416, maskMove462), (EN.Certificate.SharedKeys.v36108,
       maskMove1196)]⟩,
     ⟨(blockIndex 149), (blockIndex 186), mark149, mark186, template411, [
       (EN.Certificate.SharedKeys.v35439, maskMove462), (EN.Certificate.SharedKeys.v36127,
       maskMove1196)]⟩,
     ⟨(blockIndex 149), (blockIndex 188), mark149, mark188, template411, [
       (EN.Certificate.SharedKeys.v35438, maskMove462), (EN.Certificate.SharedKeys.v36126,
       maskMove1196)]⟩,
     ⟨(blockIndex 149), (blockIndex 189), mark149, mark189, template411, [
       (EN.Certificate.SharedKeys.v35441, maskMove462), (EN.Certificate.SharedKeys.v36128,
       maskMove1196)]⟩,
     ⟨(blockIndex 149), (blockIndex 190), mark149, mark190, template412, [
       (EN.Certificate.SharedKeys.v38617, maskMove472), (EN.Certificate.SharedKeys.v39625,
       maskMove1207)]⟩,
     ⟨(blockIndex 149), (blockIndex 191), mark149, mark191, template412, [
       (EN.Certificate.SharedKeys.v38627, maskMove472), (EN.Certificate.SharedKeys.v39636,
       maskMove1207)]⟩,
     ⟨(blockIndex 149), (blockIndex 192), mark149, mark192, template412, [
       (EN.Certificate.SharedKeys.v38634, maskMove472), (EN.Certificate.SharedKeys.v39646,
       maskMove1207)]⟩,
     ⟨(blockIndex 149), (blockIndex 193), mark149, mark193, template412, [
       (EN.Certificate.SharedKeys.v38640, maskMove472), (EN.Certificate.SharedKeys.v39655,
       maskMove1207)]⟩,
     ⟨(blockIndex 149), (blockIndex 194), mark149, mark194, template412, [
       (EN.Certificate.SharedKeys.v38653, maskMove472), (EN.Certificate.SharedKeys.v39684,
       maskMove1207)]⟩,
     ⟨(blockIndex 149), (blockIndex 195), mark149, mark195, template412, [
       (EN.Certificate.SharedKeys.v38654, maskMove472), (EN.Certificate.SharedKeys.v39685,
       maskMove1207)]⟩,
     ⟨(blockIndex 149), (blockIndex 196), mark149, mark196, template412, [
       (EN.Certificate.SharedKeys.v38645, maskMove472), (EN.Certificate.SharedKeys.v39670,
       maskMove1207)]⟩,
     ⟨(blockIndex 149), (blockIndex 197), mark149, mark197, template412, [
       (EN.Certificate.SharedKeys.v38649, maskMove472), (EN.Certificate.SharedKeys.v39676,
       maskMove1207)]⟩,
     ⟨(blockIndex 149), (blockIndex 198), mark149, mark198, template413, [
       (EN.Certificate.SharedKeys.v38678, maskMove475), (EN.Certificate.SharedKeys.v39730,
       maskMove1209)]⟩,
     ⟨(blockIndex 149), (blockIndex 199), mark149, mark199, template413, [
       (EN.Certificate.SharedKeys.v38688, maskMove475), (EN.Certificate.SharedKeys.v39741,
       maskMove1209)]⟩,
     ⟨(blockIndex 149), (blockIndex 200), mark149, mark200, template413, [
       (EN.Certificate.SharedKeys.v38695, maskMove475), (EN.Certificate.SharedKeys.v39751,
       maskMove1209)]⟩,
     ⟨(blockIndex 149), (blockIndex 201), mark149, mark201, template413, [
       (EN.Certificate.SharedKeys.v38701, maskMove475), (EN.Certificate.SharedKeys.v39760,
       maskMove1209)]⟩,
     ⟨(blockIndex 149), (blockIndex 202), mark149, mark202, template413, [
       (EN.Certificate.SharedKeys.v38668, maskMove475), (EN.Certificate.SharedKeys.v39705,
       maskMove1209)]⟩,
     ⟨(blockIndex 149), (blockIndex 203), mark149, mark203, template413, [
       (EN.Certificate.SharedKeys.v38714, maskMove475), (EN.Certificate.SharedKeys.v39789,
       maskMove1209)]⟩,
     ⟨(blockIndex 149), (blockIndex 204), mark149, mark204, template413, [
       (EN.Certificate.SharedKeys.v38715, maskMove475), (EN.Certificate.SharedKeys.v39790,
       maskMove1209)]⟩,
     ⟨(blockIndex 149), (blockIndex 205), mark149, mark205, template413, [
       (EN.Certificate.SharedKeys.v38706, maskMove475), (EN.Certificate.SharedKeys.v39775,
       maskMove1209)]⟩,
     ⟨(blockIndex 149), (blockIndex 206), mark149, mark206, template413, [
       (EN.Certificate.SharedKeys.v38710, maskMove475), (EN.Certificate.SharedKeys.v39781,
       maskMove1209)]⟩,
     ⟨(blockIndex 149), (blockIndex 207), mark149, mark207, template414, [
       (EN.Certificate.SharedKeys.v39613, maskMove485), (EN.Certificate.SharedKeys.v40209,
       maskMove1219)]⟩,
     ⟨(blockIndex 149), (blockIndex 208), mark149, mark208, template414, [
       (EN.Certificate.SharedKeys.v39636, maskMove485), (EN.Certificate.SharedKeys.v40220,
       maskMove1219)]⟩,
     ⟨(blockIndex 149), (blockIndex 209), mark149, mark209, template414, [
       (EN.Certificate.SharedKeys.v39646, maskMove485), (EN.Certificate.SharedKeys.v40228,
       maskMove1219)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives17696
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives17728


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0011

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0012

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0013

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 149), (blockIndex 210), mark149, mark210, template414, [
      (EN.Certificate.SharedKeys.v39655, maskMove485), (EN.Certificate.SharedKeys.v40235,
      maskMove1219)]⟩,
     ⟨(blockIndex 149), (blockIndex 211), mark149, mark211, template414, [
       (EN.Certificate.SharedKeys.v39682, maskMove485), (EN.Certificate.SharedKeys.v40257,
       maskMove1219)]⟩,
     ⟨(blockIndex 149), (blockIndex 212), mark149, mark212, template414, [
       (EN.Certificate.SharedKeys.v39683, maskMove485), (EN.Certificate.SharedKeys.v40258,
       maskMove1219)]⟩,
     ⟨(blockIndex 149), (blockIndex 213), mark149, mark213, template414, [
       (EN.Certificate.SharedKeys.v39663, maskMove485), (EN.Certificate.SharedKeys.v40242,
       maskMove1219)]⟩,
     ⟨(blockIndex 149), (blockIndex 214), mark149, mark214, template414, [
       (EN.Certificate.SharedKeys.v39670, maskMove485), (EN.Certificate.SharedKeys.v40249,
       maskMove1219)]⟩,
     ⟨(blockIndex 149), (blockIndex 215), mark149, mark215, template414, [
       (EN.Certificate.SharedKeys.v39676, maskMove485), (EN.Certificate.SharedKeys.v40253,
       maskMove1219)]⟩,
     ⟨(blockIndex 149), (blockIndex 216), mark149, mark216, template415, [
       (EN.Certificate.SharedKeys.v39718, maskMove487), (EN.Certificate.SharedKeys.v40285,
       maskMove1222)]⟩,
     ⟨(blockIndex 149), (blockIndex 217), mark149, mark217, template415, [
       (EN.Certificate.SharedKeys.v39741, maskMove487), (EN.Certificate.SharedKeys.v40296,
       maskMove1222)]⟩,
     ⟨(blockIndex 149), (blockIndex 218), mark149, mark218, template415, [
       (EN.Certificate.SharedKeys.v39751, maskMove487), (EN.Certificate.SharedKeys.v40304,
       maskMove1222)]⟩,
     ⟨(blockIndex 149), (blockIndex 219), mark149, mark219, template415, [
       (EN.Certificate.SharedKeys.v39760, maskMove487), (EN.Certificate.SharedKeys.v40311,
       maskMove1222)]⟩,
     ⟨(blockIndex 149), (blockIndex 220), mark149, mark220, template415, [
       (EN.Certificate.SharedKeys.v39705, maskMove487), (EN.Certificate.SharedKeys.v40273,
       maskMove1222)]⟩,
     ⟨(blockIndex 149), (blockIndex 221), mark149, mark221, template415, [
       (EN.Certificate.SharedKeys.v39787, maskMove487), (EN.Certificate.SharedKeys.v40333,
       maskMove1222)]⟩,
     ⟨(blockIndex 149), (blockIndex 222), mark149, mark222, template415, [
       (EN.Certificate.SharedKeys.v39788, maskMove487), (EN.Certificate.SharedKeys.v40334,
       maskMove1222)]⟩,
     ⟨(blockIndex 149), (blockIndex 223), mark149, mark223, template415, [
       (EN.Certificate.SharedKeys.v39768, maskMove487), (EN.Certificate.SharedKeys.v40318,
       maskMove1222)]⟩,
     ⟨(blockIndex 149), (blockIndex 224), mark149, mark224, template415, [
       (EN.Certificate.SharedKeys.v39775, maskMove487), (EN.Certificate.SharedKeys.v40325,
       maskMove1222)]⟩,
     ⟨(blockIndex 149), (blockIndex 225), mark149, mark225, template415, [
       (EN.Certificate.SharedKeys.v39781, maskMove487), (EN.Certificate.SharedKeys.v40329,
       maskMove1222)]⟩,
     ⟨(blockIndex 149), (blockIndex 262), mark149, mark262, template416, [
       (EN.Certificate.SharedKeys.v40472, maskMove610), (EN.Certificate.SharedKeys.v40709,
       maskMove1390)]⟩,
     ⟨(blockIndex 149), (blockIndex 263), mark149, mark263, template416, [
       (EN.Certificate.SharedKeys.v40481, maskMove610), (EN.Certificate.SharedKeys.v40719,
       maskMove1390)]⟩,
     ⟨(blockIndex 149), (blockIndex 265), mark149, mark265, template416, [
       (EN.Certificate.SharedKeys.v40487, maskMove610), (EN.Certificate.SharedKeys.v40728,
       maskMove1390)]⟩,
     ⟨(blockIndex 149), (blockIndex 266), mark149, mark266, template416, [
       (EN.Certificate.SharedKeys.v40499, maskMove610), (EN.Certificate.SharedKeys.v40751,
       maskMove1390)]⟩,
     ⟨(blockIndex 149), (blockIndex 268), mark149, mark268, template416, [
       (EN.Certificate.SharedKeys.v40492, maskMove610), (EN.Certificate.SharedKeys.v40740,
       maskMove1390)]⟩,
     ⟨(blockIndex 149), (blockIndex 270), mark149, mark270, template416, [
       (EN.Certificate.SharedKeys.v40496, maskMove610), (EN.Certificate.SharedKeys.v40746,
       maskMove1390)]⟩,
     ⟨(blockIndex 149), (blockIndex 271), mark149, mark271, template417, [
       (EN.Certificate.SharedKeys.v40518, maskMove616), (EN.Certificate.SharedKeys.v40785,
       maskMove1396)]⟩,
     ⟨(blockIndex 149), (blockIndex 272), mark149, mark272, template417, [
       (EN.Certificate.SharedKeys.v40527, maskMove616), (EN.Certificate.SharedKeys.v40795,
       maskMove1396)]⟩,
     ⟨(blockIndex 149), (blockIndex 274), mark149, mark274, template417, [
       (EN.Certificate.SharedKeys.v40533, maskMove616), (EN.Certificate.SharedKeys.v40804,
       maskMove1396)]⟩,
     ⟨(blockIndex 149), (blockIndex 275), mark149, mark275, template417, [
       (EN.Certificate.SharedKeys.v40510, maskMove616), (EN.Certificate.SharedKeys.v40766,
       maskMove1396)]⟩,
     ⟨(blockIndex 149), (blockIndex 276), mark149, mark276, template417, [
       (EN.Certificate.SharedKeys.v40545, maskMove616), (EN.Certificate.SharedKeys.v40827,
       maskMove1396)]⟩,
     ⟨(blockIndex 149), (blockIndex 278), mark149, mark278, template417, [
       (EN.Certificate.SharedKeys.v40538, maskMove616), (EN.Certificate.SharedKeys.v40816,
       maskMove1396)]⟩,
     ⟨(blockIndex 149), (blockIndex 280), mark149, mark280, template417, [
       (EN.Certificate.SharedKeys.v40542, maskMove616), (EN.Certificate.SharedKeys.v40822,
       maskMove1396)]⟩,
     ⟨(blockIndex 149), (blockIndex 281), mark149, mark281, template418, [
       (EN.Certificate.SharedKeys.v40700, maskMove638), (EN.Certificate.SharedKeys.v40842,
       maskMove1426)]⟩,
     ⟨(blockIndex 149), (blockIndex 282), mark149, mark282, template418, [
       (EN.Certificate.SharedKeys.v40719, maskMove638), (EN.Certificate.SharedKeys.v40851,
       maskMove1426)]⟩,
     ⟨(blockIndex 149), (blockIndex 284), mark149, mark284, template418, [
       (EN.Certificate.SharedKeys.v40728, maskMove638), (EN.Certificate.SharedKeys.v40856,
       maskMove1426)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives17728
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives17760


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0011

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0012

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0013

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 149), (blockIndex 285), mark149, mark285, template418, [
      (EN.Certificate.SharedKeys.v40750, maskMove638), (EN.Certificate.SharedKeys.v40859,
      maskMove1426)]⟩,
     ⟨(blockIndex 149), (blockIndex 287), mark149, mark287, template418, [
       (EN.Certificate.SharedKeys.v40734, maskMove638), (EN.Certificate.SharedKeys.v40842,
       maskMove1430)]⟩,
     ⟨(blockIndex 149), (blockIndex 288), mark149, mark288, template418, [
       (EN.Certificate.SharedKeys.v40740, maskMove638), (EN.Certificate.SharedKeys.v40851,
       maskMove1430)]⟩,
     ⟨(blockIndex 149), (blockIndex 290), mark149, mark290, template418, [
       (EN.Certificate.SharedKeys.v40746, maskMove638), (EN.Certificate.SharedKeys.v40856,
       maskMove1430)]⟩,
     ⟨(blockIndex 149), (blockIndex 291), mark149, mark291, template419, [
       (EN.Certificate.SharedKeys.v40776, maskMove644), (EN.Certificate.SharedKeys.v40878,
       maskMove1436)]⟩,
     ⟨(blockIndex 149), (blockIndex 292), mark149, mark292, template419, [
       (EN.Certificate.SharedKeys.v40795, maskMove644), (EN.Certificate.SharedKeys.v40887,
       maskMove1436)]⟩,
     ⟨(blockIndex 149), (blockIndex 294), mark149, mark294, template419, [
       (EN.Certificate.SharedKeys.v40804, maskMove644), (EN.Certificate.SharedKeys.v40892,
       maskMove1436)]⟩,
     ⟨(blockIndex 149), (blockIndex 295), mark149, mark295, template419, [
       (EN.Certificate.SharedKeys.v40766, maskMove644), (EN.Certificate.SharedKeys.v40868,
       maskMove1436)]⟩,
     ⟨(blockIndex 149), (blockIndex 296), mark149, mark296, template419, [
       (EN.Certificate.SharedKeys.v40826, maskMove644), (EN.Certificate.SharedKeys.v40895,
       maskMove1436)]⟩,
     ⟨(blockIndex 149), (blockIndex 298), mark149, mark298, template419, [
       (EN.Certificate.SharedKeys.v40810, maskMove644), (EN.Certificate.SharedKeys.v40878,
       maskMove1440)]⟩,
     ⟨(blockIndex 149), (blockIndex 299), mark149, mark299, template419, [
       (EN.Certificate.SharedKeys.v40816, maskMove644), (EN.Certificate.SharedKeys.v40887,
       maskMove1440)]⟩,
     ⟨(blockIndex 149), (blockIndex 301), mark149, mark301, template419, [
       (EN.Certificate.SharedKeys.v40822, maskMove644), (EN.Certificate.SharedKeys.v40892,
       maskMove1440)]⟩,
     ⟨(blockIndex 150), (blockIndex 150), mark150, mark150, template406, [
       (EN.Certificate.SharedKeys.v37007, maskMove287), (EN.Certificate.SharedKeys.v38129,
       maskMove1044)]⟩,
     ⟨(blockIndex 150), (blockIndex 151), mark150, mark151, template406, [
       (EN.Certificate.SharedKeys.v37008, maskMove287), (EN.Certificate.SharedKeys.v38130,
       maskMove1045)]⟩,
     ⟨(blockIndex 150), (blockIndex 152), mark150, mark152, template407, [
       (EN.Certificate.SharedKeys.v09396, maskMove40)]⟩,
     ⟨(blockIndex 150), (blockIndex 153), mark150, mark153, template408, [
       (EN.Certificate.SharedKeys.v34756, maskMove431), (EN.Certificate.SharedKeys.v35230,
       maskMove1169)]⟩,
     ⟨(blockIndex 150), (blockIndex 154), mark150, mark154, template407, [
       (EN.Certificate.SharedKeys.v09426, maskMove42)]⟩,
     ⟨(blockIndex 150), (blockIndex 155), mark150, mark155, template408, [
       (EN.Certificate.SharedKeys.v34766, maskMove433), (EN.Certificate.SharedKeys.v35241,
       maskMove1169)]⟩,
     ⟨(blockIndex 150), (blockIndex 156), mark150, mark156, template407, [
       (EN.Certificate.SharedKeys.v09433, maskMove43)]⟩,
     ⟨(blockIndex 150), (blockIndex 157), mark150, mark157, template408, [
       (EN.Certificate.SharedKeys.v34767, maskMove434), (EN.Certificate.SharedKeys.v35242,
       maskMove1170)]⟩,
     ⟨(blockIndex 150), (blockIndex 158), mark150, mark158, template407, [
       (EN.Certificate.SharedKeys.v09450, maskMove42)]⟩,
     ⟨(blockIndex 150), (blockIndex 159), mark150, mark159, template408, [
       (EN.Certificate.SharedKeys.v34761, maskMove433), (EN.Certificate.SharedKeys.v35236,
       maskMove1169)]⟩,
     ⟨(blockIndex 150), (blockIndex 160), mark150, mark160, template407, [
       (EN.Certificate.SharedKeys.v09482, maskMove40)]⟩,
     ⟨(blockIndex 150), (blockIndex 161), mark150, mark161, template408, [
       (EN.Certificate.SharedKeys.v34774, maskMove431), (EN.Certificate.SharedKeys.v35243,
       maskMove1171)]⟩,
     ⟨(blockIndex 150), (blockIndex 162), mark150, mark162, template407, [
       (EN.Certificate.SharedKeys.v09488, maskMove41)]⟩,
     ⟨(blockIndex 150), (blockIndex 163), mark150, mark163, template408, [
       (EN.Certificate.SharedKeys.v34775, maskMove432), (EN.Certificate.SharedKeys.v35244,
       maskMove1171)]⟩,
     ⟨(blockIndex 150), (blockIndex 164), mark150, mark164, template408, [
       (EN.Certificate.SharedKeys.v34776, maskMove433), (EN.Certificate.SharedKeys.v35245,
       maskMove1171)]⟩,
     ⟨(blockIndex 150), (blockIndex 165), mark150, mark165, template409, [
       (EN.Certificate.SharedKeys.v34840, maskMove438), (EN.Certificate.SharedKeys.v35410,
       maskMove1174)]⟩,
     ⟨(blockIndex 150), (blockIndex 166), mark150, mark166, template409, [
       (EN.Certificate.SharedKeys.v34851, maskMove441), (EN.Certificate.SharedKeys.v35432,
       maskMove1174)]⟩,
     ⟨(blockIndex 150), (blockIndex 167), mark150, mark167, template409, [
       (EN.Certificate.SharedKeys.v34852, maskMove443), (EN.Certificate.SharedKeys.v35433,
       maskMove1175)]⟩,
     ⟨(blockIndex 150), (blockIndex 168), mark150, mark168, template409, [
       (EN.Certificate.SharedKeys.v34846, maskMove441), (EN.Certificate.SharedKeys.v35425,
       maskMove1174)]⟩,
     ⟨(blockIndex 150), (blockIndex 169), mark150, mark169, template409, [
       (EN.Certificate.SharedKeys.v34846, maskMove442), (EN.Certificate.SharedKeys.v35418,
       maskMove1174)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives17760
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives17792


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0012

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 150), (blockIndex 170), mark150, mark170, template409, [
      (EN.Certificate.SharedKeys.v34859, maskMove438), (EN.Certificate.SharedKeys.v35448,
      maskMove1174)]⟩,
     ⟨(blockIndex 150), (blockIndex 171), mark150, mark171, template409, [
       (EN.Certificate.SharedKeys.v34860, maskMove440), (EN.Certificate.SharedKeys.v35449,
       maskMove1174)]⟩,
     ⟨(blockIndex 150), (blockIndex 172), mark150, mark172, template409, [
       (EN.Certificate.SharedKeys.v34861, maskMove441), (EN.Certificate.SharedKeys.v35450,
       maskMove1174)]⟩,
     ⟨(blockIndex 150), (blockIndex 173), mark150, mark173, template410, [
       (EN.Certificate.SharedKeys.v35223, maskMove456), (EN.Certificate.SharedKeys.v35968,
       maskMove1190)]⟩,
     ⟨(blockIndex 150), (blockIndex 174), mark150, mark174, template410, [
       (EN.Certificate.SharedKeys.v35243, maskMove456), (EN.Certificate.SharedKeys.v35980,
       maskMove1192)]⟩,
     ⟨(blockIndex 150), (blockIndex 175), mark150, mark175, template410, [
       (EN.Certificate.SharedKeys.v35244, maskMove457), (EN.Certificate.SharedKeys.v35981,
       maskMove1193)]⟩,
     ⟨(blockIndex 150), (blockIndex 176), mark150, mark176, template410, [
       (EN.Certificate.SharedKeys.v35237, maskMove456), (EN.Certificate.SharedKeys.v35974,
       maskMove1192)]⟩,
     ⟨(blockIndex 150), (blockIndex 177), mark150, mark177, template410, [
       (EN.Certificate.SharedKeys.v35243, maskMove458), (EN.Certificate.SharedKeys.v35994,
       maskMove1190)]⟩,
     ⟨(blockIndex 150), (blockIndex 178), mark150, mark178, template410, [
       (EN.Certificate.SharedKeys.v35244, maskMove459), (EN.Certificate.SharedKeys.v35995,
       maskMove1191)]⟩,
     ⟨(blockIndex 150), (blockIndex 179), mark150, mark179, template410, [
       (EN.Certificate.SharedKeys.v35237, maskMove458), (EN.Certificate.SharedKeys.v35990,
       maskMove1190)]⟩,
     ⟨(blockIndex 150), (blockIndex 180), mark150, mark180, template410, [
       (EN.Certificate.SharedKeys.v35248, maskMove456), (EN.Certificate.SharedKeys.v35996,
       maskMove1192)]⟩,
     ⟨(blockIndex 150), (blockIndex 181), mark150, mark181, template411, [
       (EN.Certificate.SharedKeys.v35402, maskMove462), (EN.Certificate.SharedKeys.v36103,
       maskMove1196)]⟩,
     ⟨(blockIndex 150), (blockIndex 182), mark150, mark182, template411, [
       (EN.Certificate.SharedKeys.v35434, maskMove462), (EN.Certificate.SharedKeys.v36122,
       maskMove1198)]⟩,
     ⟨(blockIndex 150), (blockIndex 183), mark150, mark183, template411, [
       (EN.Certificate.SharedKeys.v35435, maskMove463), (EN.Certificate.SharedKeys.v36123,
       maskMove1199)]⟩,
     ⟨(blockIndex 150), (blockIndex 184), mark150, mark184, template411, [
       (EN.Certificate.SharedKeys.v35426, maskMove462), (EN.Certificate.SharedKeys.v36116,
       maskMove1198)]⟩,
     ⟨(blockIndex 150), (blockIndex 185), mark150, mark185, template411, [
       (EN.Certificate.SharedKeys.v35419, maskMove462), (EN.Certificate.SharedKeys.v36110,
       maskMove1198)]⟩,
     ⟨(blockIndex 150), (blockIndex 186), mark150, mark186, template411, [
       (EN.Certificate.SharedKeys.v35448, maskMove462), (EN.Certificate.SharedKeys.v36136,
       maskMove1196)]⟩,
     ⟨(blockIndex 150), (blockIndex 187), mark150, mark187, template411, [
       (EN.Certificate.SharedKeys.v35449, maskMove463), (EN.Certificate.SharedKeys.v36137,
       maskMove1197)]⟩,
     ⟨(blockIndex 150), (blockIndex 188), mark150, mark188, template411, [
       (EN.Certificate.SharedKeys.v35444, maskMove462), (EN.Certificate.SharedKeys.v36132,
       maskMove1196)]⟩,
     ⟨(blockIndex 150), (blockIndex 189), mark150, mark189, template411, [
       (EN.Certificate.SharedKeys.v35453, maskMove462), (EN.Certificate.SharedKeys.v36138,
       maskMove1198)]⟩,
     ⟨(blockIndex 150), (blockIndex 190), mark150, mark190, template412, [
       (EN.Certificate.SharedKeys.v38620, maskMove472), (EN.Certificate.SharedKeys.v39626,
       maskMove1207)]⟩,
     ⟨(blockIndex 150), (blockIndex 191), mark150, mark191, template412, [
       (EN.Certificate.SharedKeys.v38628, maskMove473), (EN.Certificate.SharedKeys.v39637,
       maskMove1207)]⟩,
     ⟨(blockIndex 150), (blockIndex 192), mark150, mark192, template412, [
       (EN.Certificate.SharedKeys.v38635, maskMove473), (EN.Certificate.SharedKeys.v39647,
       maskMove1207)]⟩,
     ⟨(blockIndex 150), (blockIndex 193), mark150, mark193, template412, [
       (EN.Certificate.SharedKeys.v38641, maskMove473), (EN.Certificate.SharedKeys.v39656,
       maskMove1207)]⟩,
     ⟨(blockIndex 150), (blockIndex 194), mark150, mark194, template412, [
       (EN.Certificate.SharedKeys.v38657, maskMove472), (EN.Certificate.SharedKeys.v39688,
       maskMove1207)]⟩,
     ⟨(blockIndex 150), (blockIndex 195), mark150, mark195, template412, [
       (EN.Certificate.SharedKeys.v38658, maskMove473), (EN.Certificate.SharedKeys.v39689,
       maskMove1207)]⟩,
     ⟨(blockIndex 150), (blockIndex 196), mark150, mark196, template412, [
       (EN.Certificate.SharedKeys.v38646, maskMove473), (EN.Certificate.SharedKeys.v39671,
       maskMove1207)]⟩,
     ⟨(blockIndex 150), (blockIndex 197), mark150, mark197, template412, [
       (EN.Certificate.SharedKeys.v38650, maskMove473), (EN.Certificate.SharedKeys.v39677,
       maskMove1207)]⟩,
     ⟨(blockIndex 150), (blockIndex 198), mark150, mark198, template413, [
       (EN.Certificate.SharedKeys.v38681, maskMove475), (EN.Certificate.SharedKeys.v39731,
       maskMove1209)]⟩,
     ⟨(blockIndex 150), (blockIndex 199), mark150, mark199, template413, [
       (EN.Certificate.SharedKeys.v38689, maskMove476), (EN.Certificate.SharedKeys.v39742,
       maskMove1209)]⟩,
     ⟨(blockIndex 150), (blockIndex 200), mark150, mark200, template413, [
       (EN.Certificate.SharedKeys.v38696, maskMove476), (EN.Certificate.SharedKeys.v39752,
       maskMove1209)]⟩,
     ⟨(blockIndex 150), (blockIndex 201), mark150, mark201, template413, [
       (EN.Certificate.SharedKeys.v38702, maskMove476), (EN.Certificate.SharedKeys.v39761,
       maskMove1209)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives17792
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives17824


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0012

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0013

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 150), (blockIndex 202), mark150, mark202, template413, [
      (EN.Certificate.SharedKeys.v38669, maskMove476), (EN.Certificate.SharedKeys.v39706,
      maskMove1209)]⟩,
     ⟨(blockIndex 150), (blockIndex 203), mark150, mark203, template413, [
       (EN.Certificate.SharedKeys.v38718, maskMove475), (EN.Certificate.SharedKeys.v39793,
       maskMove1209)]⟩,
     ⟨(blockIndex 150), (blockIndex 204), mark150, mark204, template413, [
       (EN.Certificate.SharedKeys.v38719, maskMove476), (EN.Certificate.SharedKeys.v39794,
       maskMove1209)]⟩,
     ⟨(blockIndex 150), (blockIndex 205), mark150, mark205, template413, [
       (EN.Certificate.SharedKeys.v38707, maskMove476), (EN.Certificate.SharedKeys.v39776,
       maskMove1209)]⟩,
     ⟨(blockIndex 150), (blockIndex 206), mark150, mark206, template413, [
       (EN.Certificate.SharedKeys.v38711, maskMove476), (EN.Certificate.SharedKeys.v39782,
       maskMove1209)]⟩,
     ⟨(blockIndex 150), (blockIndex 207), mark150, mark207, template414, [
       (EN.Certificate.SharedKeys.v39616, maskMove485), (EN.Certificate.SharedKeys.v40212,
       maskMove1219)]⟩,
     ⟨(blockIndex 150), (blockIndex 208), mark150, mark208, template414, [
       (EN.Certificate.SharedKeys.v39639, maskMove485), (EN.Certificate.SharedKeys.v40221,
       maskMove1220)]⟩,
     ⟨(blockIndex 150), (blockIndex 209), mark150, mark209, template414, [
       (EN.Certificate.SharedKeys.v39649, maskMove485), (EN.Certificate.SharedKeys.v40229,
       maskMove1220)]⟩,
     ⟨(blockIndex 150), (blockIndex 210), mark150, mark210, template414, [
       (EN.Certificate.SharedKeys.v39658, maskMove485), (EN.Certificate.SharedKeys.v40236,
       maskMove1220)]⟩,
     ⟨(blockIndex 150), (blockIndex 211), mark150, mark211, template414, [
       (EN.Certificate.SharedKeys.v39688, maskMove485), (EN.Certificate.SharedKeys.v40261,
       maskMove1219)]⟩,
     ⟨(blockIndex 150), (blockIndex 212), mark150, mark212, template414, [
       (EN.Certificate.SharedKeys.v39691, maskMove485), (EN.Certificate.SharedKeys.v40262,
       maskMove1220)]⟩,
     ⟨(blockIndex 150), (blockIndex 213), mark150, mark213, template414, [
       (EN.Certificate.SharedKeys.v39666, maskMove485), (EN.Certificate.SharedKeys.v40245,
       maskMove1219)]⟩,
     ⟨(blockIndex 150), (blockIndex 214), mark150, mark214, template414, [
       (EN.Certificate.SharedKeys.v39673, maskMove485), (EN.Certificate.SharedKeys.v40250,
       maskMove1220)]⟩,
     ⟨(blockIndex 150), (blockIndex 215), mark150, mark215, template414, [
       (EN.Certificate.SharedKeys.v39679, maskMove485), (EN.Certificate.SharedKeys.v40254,
       maskMove1220)]⟩,
     ⟨(blockIndex 150), (blockIndex 216), mark150, mark216, template415, [
       (EN.Certificate.SharedKeys.v39721, maskMove487), (EN.Certificate.SharedKeys.v40288,
       maskMove1222)]⟩,
     ⟨(blockIndex 150), (blockIndex 217), mark150, mark217, template415, [
       (EN.Certificate.SharedKeys.v39744, maskMove487), (EN.Certificate.SharedKeys.v40297,
       maskMove1223)]⟩,
     ⟨(blockIndex 150), (blockIndex 218), mark150, mark218, template415, [
       (EN.Certificate.SharedKeys.v39754, maskMove487), (EN.Certificate.SharedKeys.v40305,
       maskMove1223)]⟩,
     ⟨(blockIndex 150), (blockIndex 219), mark150, mark219, template415, [
       (EN.Certificate.SharedKeys.v39763, maskMove487), (EN.Certificate.SharedKeys.v40312,
       maskMove1223)]⟩,
     ⟨(blockIndex 150), (blockIndex 220), mark150, mark220, template415, [
       (EN.Certificate.SharedKeys.v39708, maskMove487), (EN.Certificate.SharedKeys.v40274,
       maskMove1223)]⟩,
     ⟨(blockIndex 150), (blockIndex 221), mark150, mark221, template415, [
       (EN.Certificate.SharedKeys.v39793, maskMove487), (EN.Certificate.SharedKeys.v40337,
       maskMove1222)]⟩,
     ⟨(blockIndex 150), (blockIndex 222), mark150, mark222, template415, [
       (EN.Certificate.SharedKeys.v39796, maskMove487), (EN.Certificate.SharedKeys.v40338,
       maskMove1223)]⟩,
     ⟨(blockIndex 150), (blockIndex 223), mark150, mark223, template415, [
       (EN.Certificate.SharedKeys.v39771, maskMove487), (EN.Certificate.SharedKeys.v40321,
       maskMove1222)]⟩,
     ⟨(blockIndex 150), (blockIndex 224), mark150, mark224, template415, [
       (EN.Certificate.SharedKeys.v39778, maskMove487), (EN.Certificate.SharedKeys.v40326,
       maskMove1223)]⟩,
     ⟨(blockIndex 150), (blockIndex 225), mark150, mark225, template415, [
       (EN.Certificate.SharedKeys.v39784, maskMove487), (EN.Certificate.SharedKeys.v40330,
       maskMove1223)]⟩,
     ⟨(blockIndex 150), (blockIndex 226), mark150, mark226, template420, [
       (EN.Certificate.SharedKeys.v38621, maskMove580), (EN.Certificate.SharedKeys.v39627,
       maskMove1357)]⟩,
     ⟨(blockIndex 150), (blockIndex 227), mark150, mark227, template420, [
       (EN.Certificate.SharedKeys.v38636, maskMove581), (EN.Certificate.SharedKeys.v39648,
       maskMove1357)]⟩,
     ⟨(blockIndex 150), (blockIndex 228), mark150, mark228, template420, [
       (EN.Certificate.SharedKeys.v38629, maskMove581), (EN.Certificate.SharedKeys.v39638,
       maskMove1357)]⟩,
     ⟨(blockIndex 150), (blockIndex 229), mark150, mark229, template420, [
       (EN.Certificate.SharedKeys.v38642, maskMove581), (EN.Certificate.SharedKeys.v39657,
       maskMove1357)]⟩,
     ⟨(blockIndex 150), (blockIndex 230), mark150, mark230, template420, [
       (EN.Certificate.SharedKeys.v38660, maskMove580), (EN.Certificate.SharedKeys.v39692,
       maskMove1357)]⟩,
     ⟨(blockIndex 150), (blockIndex 231), mark150, mark231, template420, [
       (EN.Certificate.SharedKeys.v38658, maskMove580), (EN.Certificate.SharedKeys.v39691,
       maskMove1357)]⟩,
     ⟨(blockIndex 150), (blockIndex 232), mark150, mark232, template420, [
       (EN.Certificate.SharedKeys.v38647, maskMove581), (EN.Certificate.SharedKeys.v39672,
       maskMove1357)]⟩,
     ⟨(blockIndex 150), (blockIndex 233), mark150, mark233, template420, [
       (EN.Certificate.SharedKeys.v38651, maskMove581), (EN.Certificate.SharedKeys.v39678,
       maskMove1357)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives17824
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives17856


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0013

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 150), (blockIndex 234), mark150, mark234, template421, [
      (EN.Certificate.SharedKeys.v38682, maskMove583), (EN.Certificate.SharedKeys.v39732,
      maskMove1359)]⟩,
     ⟨(blockIndex 150), (blockIndex 235), mark150, mark235, template421, [
       (EN.Certificate.SharedKeys.v38697, maskMove584), (EN.Certificate.SharedKeys.v39753,
       maskMove1359)]⟩,
     ⟨(blockIndex 150), (blockIndex 236), mark150, mark236, template421, [
       (EN.Certificate.SharedKeys.v38690, maskMove584), (EN.Certificate.SharedKeys.v39743,
       maskMove1359)]⟩,
     ⟨(blockIndex 150), (blockIndex 237), mark150, mark237, template421, [
       (EN.Certificate.SharedKeys.v38703, maskMove584), (EN.Certificate.SharedKeys.v39762,
       maskMove1359)]⟩,
     ⟨(blockIndex 150), (blockIndex 238), mark150, mark238, template421, [
       (EN.Certificate.SharedKeys.v38670, maskMove584), (EN.Certificate.SharedKeys.v39707,
       maskMove1359)]⟩,
     ⟨(blockIndex 150), (blockIndex 239), mark150, mark239, template421, [
       (EN.Certificate.SharedKeys.v38721, maskMove583), (EN.Certificate.SharedKeys.v39797,
       maskMove1359)]⟩,
     ⟨(blockIndex 150), (blockIndex 240), mark150, mark240, template421, [
       (EN.Certificate.SharedKeys.v38719, maskMove583), (EN.Certificate.SharedKeys.v39796,
       maskMove1359)]⟩,
     ⟨(blockIndex 150), (blockIndex 241), mark150, mark241, template421, [
       (EN.Certificate.SharedKeys.v38708, maskMove584), (EN.Certificate.SharedKeys.v39777,
       maskMove1359)]⟩,
     ⟨(blockIndex 150), (blockIndex 242), mark150, mark242, template421, [
       (EN.Certificate.SharedKeys.v38712, maskMove584), (EN.Certificate.SharedKeys.v39783,
       maskMove1359)]⟩,
     ⟨(blockIndex 150), (blockIndex 243), mark150, mark243, template422, [
       (EN.Certificate.SharedKeys.v39617, maskMove593), (EN.Certificate.SharedKeys.v40213,
       maskMove1369)]⟩,
     ⟨(blockIndex 150), (blockIndex 244), mark150, mark244, template422, [
       (EN.Certificate.SharedKeys.v39650, maskMove593), (EN.Certificate.SharedKeys.v40230,
       maskMove1370)]⟩,
     ⟨(blockIndex 150), (blockIndex 245), mark150, mark245, template422, [
       (EN.Certificate.SharedKeys.v39640, maskMove593), (EN.Certificate.SharedKeys.v40222,
       maskMove1370)]⟩,
     ⟨(blockIndex 150), (blockIndex 246), mark150, mark246, template422, [
       (EN.Certificate.SharedKeys.v39659, maskMove593), (EN.Certificate.SharedKeys.v40237,
       maskMove1370)]⟩,
     ⟨(blockIndex 150), (blockIndex 247), mark150, mark247, template422, [
       (EN.Certificate.SharedKeys.v39692, maskMove593), (EN.Certificate.SharedKeys.v40264,
       maskMove1369)]⟩,
     ⟨(blockIndex 150), (blockIndex 248), mark150, mark248, template422, [
       (EN.Certificate.SharedKeys.v39689, maskMove593), (EN.Certificate.SharedKeys.v40262,
       maskMove1369)]⟩,
     ⟨(blockIndex 150), (blockIndex 249), mark150, mark249, template422, [
       (EN.Certificate.SharedKeys.v39667, maskMove593), (EN.Certificate.SharedKeys.v40246,
       maskMove1369)]⟩,
     ⟨(blockIndex 150), (blockIndex 250), mark150, mark250, template422, [
       (EN.Certificate.SharedKeys.v39674, maskMove593), (EN.Certificate.SharedKeys.v40251,
       maskMove1370)]⟩,
     ⟨(blockIndex 150), (blockIndex 251), mark150, mark251, template422, [
       (EN.Certificate.SharedKeys.v39680, maskMove593), (EN.Certificate.SharedKeys.v40255,
       maskMove1370)]⟩,
     ⟨(blockIndex 150), (blockIndex 252), mark150, mark252, template423, [
       (EN.Certificate.SharedKeys.v39722, maskMove595), (EN.Certificate.SharedKeys.v40289,
       maskMove1372)]⟩,
     ⟨(blockIndex 150), (blockIndex 253), mark150, mark253, template423, [
       (EN.Certificate.SharedKeys.v39755, maskMove595), (EN.Certificate.SharedKeys.v40306,
       maskMove1373)]⟩,
     ⟨(blockIndex 150), (blockIndex 254), mark150, mark254, template423, [
       (EN.Certificate.SharedKeys.v39745, maskMove595), (EN.Certificate.SharedKeys.v40298,
       maskMove1373)]⟩,
     ⟨(blockIndex 150), (blockIndex 255), mark150, mark255, template423, [
       (EN.Certificate.SharedKeys.v39764, maskMove595), (EN.Certificate.SharedKeys.v40313,
       maskMove1373)]⟩,
     ⟨(blockIndex 150), (blockIndex 256), mark150, mark256, template423, [
       (EN.Certificate.SharedKeys.v39709, maskMove595), (EN.Certificate.SharedKeys.v40275,
       maskMove1373)]⟩,
     ⟨(blockIndex 150), (blockIndex 257), mark150, mark257, template423, [
       (EN.Certificate.SharedKeys.v39797, maskMove595), (EN.Certificate.SharedKeys.v40340,
       maskMove1372)]⟩,
     ⟨(blockIndex 150), (blockIndex 258), mark150, mark258, template423, [
       (EN.Certificate.SharedKeys.v39794, maskMove595), (EN.Certificate.SharedKeys.v40338,
       maskMove1372)]⟩,
     ⟨(blockIndex 150), (blockIndex 259), mark150, mark259, template423, [
       (EN.Certificate.SharedKeys.v39772, maskMove595), (EN.Certificate.SharedKeys.v40322,
       maskMove1372)]⟩,
     ⟨(blockIndex 150), (blockIndex 260), mark150, mark260, template423, [
       (EN.Certificate.SharedKeys.v39779, maskMove595), (EN.Certificate.SharedKeys.v40327,
       maskMove1373)]⟩,
     ⟨(blockIndex 150), (blockIndex 261), mark150, mark261, template423, [
       (EN.Certificate.SharedKeys.v39785, maskMove595), (EN.Certificate.SharedKeys.v40331,
       maskMove1373)]⟩,
     ⟨(blockIndex 150), (blockIndex 262), mark150, mark262, template416, [
       (EN.Certificate.SharedKeys.v40474, maskMove610), (EN.Certificate.SharedKeys.v40710,
       maskMove1390)]⟩,
     ⟨(blockIndex 150), (blockIndex 263), mark150, mark263, template416, [
       (EN.Certificate.SharedKeys.v40482, maskMove612), (EN.Certificate.SharedKeys.v40720,
       maskMove1390)]⟩,
     ⟨(blockIndex 150), (blockIndex 264), mark150, mark264, template416, [
       (EN.Certificate.SharedKeys.v40483, maskMove613), (EN.Certificate.SharedKeys.v40721,
       maskMove1391)]⟩,
     ⟨(blockIndex 150), (blockIndex 265), mark150, mark265, template416, [
       (EN.Certificate.SharedKeys.v40488, maskMove612), (EN.Certificate.SharedKeys.v40729,
       maskMove1390)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives17856
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives17888


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0011

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0013

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 150), (blockIndex 266), mark150, mark266, template416, [
      (EN.Certificate.SharedKeys.v40502, maskMove610), (EN.Certificate.SharedKeys.v40754,
      maskMove1390)]⟩,
     ⟨(blockIndex 150), (blockIndex 267), mark150, mark267, template416, [
       (EN.Certificate.SharedKeys.v40503, maskMove611), (EN.Certificate.SharedKeys.v40755,
       maskMove1390)]⟩,
     ⟨(blockIndex 150), (blockIndex 268), mark150, mark268, template416, [
       (EN.Certificate.SharedKeys.v40493, maskMove612), (EN.Certificate.SharedKeys.v40741,
       maskMove1390)]⟩,
     ⟨(blockIndex 150), (blockIndex 269), mark150, mark269, template416, [
       (EN.Certificate.SharedKeys.v40494, maskMove613), (EN.Certificate.SharedKeys.v40742,
       maskMove1391)]⟩,
     ⟨(blockIndex 150), (blockIndex 270), mark150, mark270, template416, [
       (EN.Certificate.SharedKeys.v40497, maskMove612), (EN.Certificate.SharedKeys.v40747,
       maskMove1390)]⟩,
     ⟨(blockIndex 150), (blockIndex 271), mark150, mark271, template417, [
       (EN.Certificate.SharedKeys.v40520, maskMove616), (EN.Certificate.SharedKeys.v40786,
       maskMove1396)]⟩,
     ⟨(blockIndex 150), (blockIndex 272), mark150, mark272, template417, [
       (EN.Certificate.SharedKeys.v40528, maskMove618), (EN.Certificate.SharedKeys.v40796,
       maskMove1396)]⟩,
     ⟨(blockIndex 150), (blockIndex 273), mark150, mark273, template417, [
       (EN.Certificate.SharedKeys.v40529, maskMove619), (EN.Certificate.SharedKeys.v40797,
       maskMove1397)]⟩,
     ⟨(blockIndex 150), (blockIndex 274), mark150, mark274, template417, [
       (EN.Certificate.SharedKeys.v40534, maskMove618), (EN.Certificate.SharedKeys.v40805,
       maskMove1396)]⟩,
     ⟨(blockIndex 150), (blockIndex 275), mark150, mark275, template417, [
       (EN.Certificate.SharedKeys.v40511, maskMove618), (EN.Certificate.SharedKeys.v40767,
       maskMove1396)]⟩,
     ⟨(blockIndex 150), (blockIndex 276), mark150, mark276, template417, [
       (EN.Certificate.SharedKeys.v40548, maskMove616), (EN.Certificate.SharedKeys.v40830,
       maskMove1396)]⟩,
     ⟨(blockIndex 150), (blockIndex 277), mark150, mark277, template417, [
       (EN.Certificate.SharedKeys.v40549, maskMove617), (EN.Certificate.SharedKeys.v40831,
       maskMove1396)]⟩,
     ⟨(blockIndex 150), (blockIndex 278), mark150, mark278, template417, [
       (EN.Certificate.SharedKeys.v40539, maskMove618), (EN.Certificate.SharedKeys.v40817,
       maskMove1396)]⟩,
     ⟨(blockIndex 150), (blockIndex 279), mark150, mark279, template417, [
       (EN.Certificate.SharedKeys.v40540, maskMove619), (EN.Certificate.SharedKeys.v40818,
       maskMove1397)]⟩,
     ⟨(blockIndex 150), (blockIndex 280), mark150, mark280, template417, [
       (EN.Certificate.SharedKeys.v40543, maskMove618), (EN.Certificate.SharedKeys.v40823,
       maskMove1396)]⟩,
     ⟨(blockIndex 150), (blockIndex 281), mark150, mark281, template418, [
       (EN.Certificate.SharedKeys.v40702, maskMove638), (EN.Certificate.SharedKeys.v40844,
       maskMove1426)]⟩,
     ⟨(blockIndex 150), (blockIndex 282), mark150, mark282, template418, [
       (EN.Certificate.SharedKeys.v40722, maskMove638), (EN.Certificate.SharedKeys.v40852,
       maskMove1428)]⟩,
     ⟨(blockIndex 150), (blockIndex 283), mark150, mark283, template418, [
       (EN.Certificate.SharedKeys.v40723, maskMove639), (EN.Certificate.SharedKeys.v40853,
       maskMove1429)]⟩,
     ⟨(blockIndex 150), (blockIndex 284), mark150, mark284, template418, [
       (EN.Certificate.SharedKeys.v40730, maskMove638), (EN.Certificate.SharedKeys.v40857,
       maskMove1428)]⟩,
     ⟨(blockIndex 150), (blockIndex 285), mark150, mark285, template418, [
       (EN.Certificate.SharedKeys.v40754, maskMove638), (EN.Certificate.SharedKeys.v40862,
       maskMove1426)]⟩,
     ⟨(blockIndex 150), (blockIndex 286), mark150, mark286, template418, [
       (EN.Certificate.SharedKeys.v40755, maskMove639), (EN.Certificate.SharedKeys.v40863,
       maskMove1427)]⟩,
     ⟨(blockIndex 150), (blockIndex 287), mark150, mark287, template418, [
       (EN.Certificate.SharedKeys.v40736, maskMove638), (EN.Certificate.SharedKeys.v40844,
       maskMove1430)]⟩,
     ⟨(blockIndex 150), (blockIndex 288), mark150, mark288, template418, [
       (EN.Certificate.SharedKeys.v40743, maskMove638), (EN.Certificate.SharedKeys.v40852,
       maskMove1432)]⟩,
     ⟨(blockIndex 150), (blockIndex 289), mark150, mark289, template418, [
       (EN.Certificate.SharedKeys.v40744, maskMove639), (EN.Certificate.SharedKeys.v40853,
       maskMove1433)]⟩,
     ⟨(blockIndex 150), (blockIndex 290), mark150, mark290, template418, [
       (EN.Certificate.SharedKeys.v40748, maskMove638), (EN.Certificate.SharedKeys.v40857,
       maskMove1432)]⟩,
     ⟨(blockIndex 150), (blockIndex 291), mark150, mark291, template419, [
       (EN.Certificate.SharedKeys.v40778, maskMove644), (EN.Certificate.SharedKeys.v40880,
       maskMove1436)]⟩,
     ⟨(blockIndex 150), (blockIndex 292), mark150, mark292, template419, [
       (EN.Certificate.SharedKeys.v40798, maskMove644), (EN.Certificate.SharedKeys.v40888,
       maskMove1438)]⟩,
     ⟨(blockIndex 150), (blockIndex 293), mark150, mark293, template419, [
       (EN.Certificate.SharedKeys.v40799, maskMove645), (EN.Certificate.SharedKeys.v40889,
       maskMove1439)]⟩,
     ⟨(blockIndex 150), (blockIndex 294), mark150, mark294, template419, [
       (EN.Certificate.SharedKeys.v40806, maskMove644), (EN.Certificate.SharedKeys.v40893,
       maskMove1438)]⟩,
     ⟨(blockIndex 150), (blockIndex 295), mark150, mark295, template419, [
       (EN.Certificate.SharedKeys.v40768, maskMove644), (EN.Certificate.SharedKeys.v40869,
       maskMove1438)]⟩,
     ⟨(blockIndex 150), (blockIndex 296), mark150, mark296, template419, [
       (EN.Certificate.SharedKeys.v40830, maskMove644), (EN.Certificate.SharedKeys.v40898,
       maskMove1436)]⟩,
     ⟨(blockIndex 150), (blockIndex 297), mark150, mark297, template419, [
       (EN.Certificate.SharedKeys.v40831, maskMove645), (EN.Certificate.SharedKeys.v40899,
       maskMove1437)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives17888
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives1792


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0002

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 9), (blockIndex 192), mark9, mark192, template83, [
      (EN.Certificate.SharedKeys.v18309, maskMove363), (EN.Certificate.SharedKeys.v20284,
      maskMove1098)]⟩,
     ⟨(blockIndex 9), (blockIndex 193), mark9, mark193, template83, [
       (EN.Certificate.SharedKeys.v18308, maskMove363), (EN.Certificate.SharedKeys.v20285,
       maskMove1098)]⟩,
     ⟨(blockIndex 9), (blockIndex 194), mark9, mark194, template83, [
       (EN.Certificate.SharedKeys.v18311, maskMove363), (EN.Certificate.SharedKeys.v20288,
       maskMove1098)]⟩,
     ⟨(blockIndex 9), (blockIndex 195), mark9, mark195, template83, [
       (EN.Certificate.SharedKeys.v18312, maskMove363), (EN.Certificate.SharedKeys.v20289,
       maskMove1098)]⟩,
     ⟨(blockIndex 9), (blockIndex 196), mark9, mark196, template83, [
       (EN.Certificate.SharedKeys.v18313, maskMove363), (EN.Certificate.SharedKeys.v20286,
       maskMove1098)]⟩,
     ⟨(blockIndex 9), (blockIndex 197), mark9, mark197, template83, [
       (EN.Certificate.SharedKeys.v18314, maskMove363), (EN.Certificate.SharedKeys.v20287,
       maskMove1098)]⟩,
     ⟨(blockIndex 9), (blockIndex 198), mark9, mark198, template84, [
       (EN.Certificate.SharedKeys.v18345, maskMove364), (EN.Certificate.SharedKeys.v20324,
       maskMove1100)]⟩,
     ⟨(blockIndex 9), (blockIndex 199), mark9, mark199, template84, [
       (EN.Certificate.SharedKeys.v18353, maskMove364), (EN.Certificate.SharedKeys.v20331,
       maskMove1100)]⟩,
     ⟨(blockIndex 9), (blockIndex 200), mark9, mark200, template84, [
       (EN.Certificate.SharedKeys.v18354, maskMove365), (EN.Certificate.SharedKeys.v20332,
       maskMove1100)]⟩,
     ⟨(blockIndex 9), (blockIndex 201), mark9, mark201, template84, [
       (EN.Certificate.SharedKeys.v18354, maskMove364), (EN.Certificate.SharedKeys.v20333,
       maskMove1100)]⟩,
     ⟨(blockIndex 9), (blockIndex 202), mark9, mark202, template84, [
       (EN.Certificate.SharedKeys.v18345, maskMove365), (EN.Certificate.SharedKeys.v20316,
       maskMove1100)]⟩,
     ⟨(blockIndex 9), (blockIndex 203), mark9, mark203, template84, [
       (EN.Certificate.SharedKeys.v18356, maskMove364), (EN.Certificate.SharedKeys.v20336,
       maskMove1100)]⟩,
     ⟨(blockIndex 9), (blockIndex 204), mark9, mark204, template84, [
       (EN.Certificate.SharedKeys.v18357, maskMove364), (EN.Certificate.SharedKeys.v20337,
       maskMove1100)]⟩,
     ⟨(blockIndex 9), (blockIndex 205), mark9, mark205, template84, [
       (EN.Certificate.SharedKeys.v18356, maskMove365), (EN.Certificate.SharedKeys.v20334,
       maskMove1100)]⟩,
     ⟨(blockIndex 9), (blockIndex 206), mark9, mark206, template84, [
       (EN.Certificate.SharedKeys.v18357, maskMove365), (EN.Certificate.SharedKeys.v20335,
       maskMove1100)]⟩,
     ⟨(blockIndex 9), (blockIndex 207), mark9, mark207, template85, [
       (EN.Certificate.SharedKeys.v18737, maskMove372), (EN.Certificate.SharedKeys.v20551,
       maskMove1112)]⟩,
     ⟨(blockIndex 9), (blockIndex 208), mark9, mark208, template85, [
       (EN.Certificate.SharedKeys.v18746, maskMove372), (EN.Certificate.SharedKeys.v20559,
       maskMove1112)]⟩,
     ⟨(blockIndex 9), (blockIndex 209), mark9, mark209, template85, [
       (EN.Certificate.SharedKeys.v18748, maskMove372), (EN.Certificate.SharedKeys.v20560,
       maskMove1112)]⟩,
     ⟨(blockIndex 9), (blockIndex 210), mark9, mark210, template85, [
       (EN.Certificate.SharedKeys.v18747, maskMove372), (EN.Certificate.SharedKeys.v20561,
       maskMove1112)]⟩,
     ⟨(blockIndex 9), (blockIndex 211), mark9, mark211, template85, [
       (EN.Certificate.SharedKeys.v18751, maskMove372), (EN.Certificate.SharedKeys.v20565,
       maskMove1112)]⟩,
     ⟨(blockIndex 9), (blockIndex 212), mark9, mark212, template85, [
       (EN.Certificate.SharedKeys.v18752, maskMove372), (EN.Certificate.SharedKeys.v20566,
       maskMove1112)]⟩,
     ⟨(blockIndex 9), (blockIndex 213), mark9, mark213, template85, [
       (EN.Certificate.SharedKeys.v18750, maskMove372), (EN.Certificate.SharedKeys.v20562,
       maskMove1112)]⟩,
     ⟨(blockIndex 9), (blockIndex 214), mark9, mark214, template85, [
       (EN.Certificate.SharedKeys.v18753, maskMove372), (EN.Certificate.SharedKeys.v20563,
       maskMove1112)]⟩,
     ⟨(blockIndex 9), (blockIndex 215), mark9, mark215, template85, [
       (EN.Certificate.SharedKeys.v18754, maskMove372), (EN.Certificate.SharedKeys.v20564,
       maskMove1112)]⟩,
     ⟨(blockIndex 9), (blockIndex 216), mark9, mark216, template86, [
       (EN.Certificate.SharedKeys.v18793, maskMove373), (EN.Certificate.SharedKeys.v20609,
       maskMove1114)]⟩,
     ⟨(blockIndex 9), (blockIndex 217), mark9, mark217, template86, [
       (EN.Certificate.SharedKeys.v18802, maskMove373), (EN.Certificate.SharedKeys.v20617,
       maskMove1114)]⟩,
     ⟨(blockIndex 9), (blockIndex 218), mark9, mark218, template86, [
       (EN.Certificate.SharedKeys.v18803, maskMove374), (EN.Certificate.SharedKeys.v20618,
       maskMove1114)]⟩,
     ⟨(blockIndex 9), (blockIndex 219), mark9, mark219, template86, [
       (EN.Certificate.SharedKeys.v18803, maskMove373), (EN.Certificate.SharedKeys.v20619,
       maskMove1114)]⟩,
     ⟨(blockIndex 9), (blockIndex 220), mark9, mark220, template86, [
       (EN.Certificate.SharedKeys.v18793, maskMove374), (EN.Certificate.SharedKeys.v20600,
       maskMove1114)]⟩,
     ⟨(blockIndex 9), (blockIndex 221), mark9, mark221, template86, [
       (EN.Certificate.SharedKeys.v18806, maskMove373), (EN.Certificate.SharedKeys.v20623,
       maskMove1114)]⟩,
     ⟨(blockIndex 9), (blockIndex 222), mark9, mark222, template86, [
       (EN.Certificate.SharedKeys.v18807, maskMove373), (EN.Certificate.SharedKeys.v20624,
       maskMove1114)]⟩,
     ⟨(blockIndex 9), (blockIndex 223), mark9, mark223, template86, [
       (EN.Certificate.SharedKeys.v18805, maskMove373), (EN.Certificate.SharedKeys.v20620,
       maskMove1114)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives1792
end
end
end

section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives17920


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0011

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0013

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 150), (blockIndex 298), mark150, mark298, template419, [
      (EN.Certificate.SharedKeys.v40812, maskMove644), (EN.Certificate.SharedKeys.v40880,
      maskMove1440)]⟩,
     ⟨(blockIndex 150), (blockIndex 299), mark150, mark299, template419, [
       (EN.Certificate.SharedKeys.v40819, maskMove644), (EN.Certificate.SharedKeys.v40888,
       maskMove1442)]⟩,
     ⟨(blockIndex 150), (blockIndex 300), mark150, mark300, template419, [
       (EN.Certificate.SharedKeys.v40820, maskMove645), (EN.Certificate.SharedKeys.v40889,
       maskMove1443)]⟩,
     ⟨(blockIndex 150), (blockIndex 301), mark150, mark301, template419, [
       (EN.Certificate.SharedKeys.v40824, maskMove644), (EN.Certificate.SharedKeys.v40893,
       maskMove1442)]⟩,
     ⟨(blockIndex 152), (blockIndex 152), mark152, mark152, template424, [
       (EN.Certificate.SharedKeys.v01448, maskMove0)]⟩,
     ⟨(blockIndex 152), (blockIndex 153), mark152, mark153, template425, [
       (EN.Certificate.SharedKeys.v07100, maskMove44)]⟩,
     ⟨(blockIndex 152), (blockIndex 154), mark152, mark154, template424, [
       (EN.Certificate.SharedKeys.v01464, maskMove0)]⟩,
     ⟨(blockIndex 152), (blockIndex 155), mark152, mark155, template425, [
       (EN.Certificate.SharedKeys.v07113, maskMove44)]⟩,
     ⟨(blockIndex 152), (blockIndex 158), mark152, mark158, template424, [
       (EN.Certificate.SharedKeys.v01485, maskMove0)]⟩,
     ⟨(blockIndex 152), (blockIndex 159), mark152, mark159, template425, [
       (EN.Certificate.SharedKeys.v07106, maskMove44)]⟩,
     ⟨(blockIndex 152), (blockIndex 160), mark152, mark160, template424, [
       (EN.Certificate.SharedKeys.v01501, maskMove0)]⟩,
     ⟨(blockIndex 152), (blockIndex 161), mark152, mark161, template425, [
       (EN.Certificate.SharedKeys.v07120, maskMove44)]⟩,
     ⟨(blockIndex 152), (blockIndex 164), mark152, mark164, template425, [
       (EN.Certificate.SharedKeys.v07126, maskMove44)]⟩,
     ⟨(blockIndex 152), (blockIndex 165), mark152, mark165, template426, [
       (EN.Certificate.SharedKeys.v07299, maskMove47)]⟩,
     ⟨(blockIndex 152), (blockIndex 166), mark152, mark166, template426, [
       (EN.Certificate.SharedKeys.v07311, maskMove47)]⟩,
     ⟨(blockIndex 152), (blockIndex 168), mark152, mark168, template426, [
       (EN.Certificate.SharedKeys.v07305, maskMove46)]⟩,
     ⟨(blockIndex 152), (blockIndex 169), mark152, mark169, template426, [
       (EN.Certificate.SharedKeys.v07304, maskMove47)]⟩,
     ⟨(blockIndex 152), (blockIndex 170), mark152, mark170, template426, [
       (EN.Certificate.SharedKeys.v07317, maskMove47)]⟩,
     ⟨(blockIndex 152), (blockIndex 172), mark152, mark172, template426, [
       (EN.Certificate.SharedKeys.v07322, maskMove47)]⟩,
     ⟨(blockIndex 152), (blockIndex 173), mark152, mark173, template427, [
       (EN.Certificate.SharedKeys.v07629, maskMove50)]⟩,
     ⟨(blockIndex 152), (blockIndex 174), mark152, mark174, template427, [
       (EN.Certificate.SharedKeys.v07640, maskMove50)]⟩,
     ⟨(blockIndex 152), (blockIndex 176), mark152, mark176, template427, [
       (EN.Certificate.SharedKeys.v07633, maskMove50)]⟩,
     ⟨(blockIndex 152), (blockIndex 177), mark152, mark177, template427, [
       (EN.Certificate.SharedKeys.v07641, maskMove52)]⟩,
     ⟨(blockIndex 152), (blockIndex 179), mark152, mark179, template427, [
       (EN.Certificate.SharedKeys.v07634, maskMove52)]⟩,
     ⟨(blockIndex 152), (blockIndex 180), mark152, mark180, template427, [
       (EN.Certificate.SharedKeys.v07646, maskMove50)]⟩,
     ⟨(blockIndex 152), (blockIndex 181), mark152, mark181, template428, [
       (EN.Certificate.SharedKeys.v07869, maskMove54)]⟩,
     ⟨(blockIndex 152), (blockIndex 182), mark152, mark182, template428, [
       (EN.Certificate.SharedKeys.v07888, maskMove54)]⟩,
     ⟨(blockIndex 152), (blockIndex 184), mark152, mark184, template428, [
       (EN.Certificate.SharedKeys.v07881, maskMove54)]⟩,
     ⟨(blockIndex 152), (blockIndex 185), mark152, mark185, template428, [
       (EN.Certificate.SharedKeys.v07875, maskMove54)]⟩,
     ⟨(blockIndex 152), (blockIndex 186), mark152, mark186, template428, [
       (EN.Certificate.SharedKeys.v07901, maskMove54)]⟩,
     ⟨(blockIndex 152), (blockIndex 188), mark152, mark188, template428, [
       (EN.Certificate.SharedKeys.v07894, maskMove54)]⟩,
     ⟨(blockIndex 152), (blockIndex 189), mark152, mark189, template428, [
       (EN.Certificate.SharedKeys.v07907, maskMove54)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives17920
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives17952


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0013

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 152), (blockIndex 190), mark152, mark190, template429, [
      (EN.Certificate.SharedKeys.v09801, maskMove56)]⟩,
     ⟨(blockIndex 152), (blockIndex 191), mark152, mark191, template429, [
       (EN.Certificate.SharedKeys.v09808, maskMove56)]⟩,
     ⟨(blockIndex 152), (blockIndex 192), mark152, mark192, template429, [
       (EN.Certificate.SharedKeys.v09822, maskMove56)]⟩,
     ⟨(blockIndex 152), (blockIndex 193), mark152, mark193, template429, [
       (EN.Certificate.SharedKeys.v09815, maskMove56)]⟩,
     ⟨(blockIndex 152), (blockIndex 194), mark152, mark194, template429, [
       (EN.Certificate.SharedKeys.v09829, maskMove56)]⟩,
     ⟨(blockIndex 152), (blockIndex 195), mark152, mark195, template429, [
       (EN.Certificate.SharedKeys.v09836, maskMove56)]⟩,
     ⟨(blockIndex 152), (blockIndex 196), mark152, mark196, template429, [
       (EN.Certificate.SharedKeys.v09843, maskMove56)]⟩,
     ⟨(blockIndex 152), (blockIndex 197), mark152, mark197, template429, [
       (EN.Certificate.SharedKeys.v09850, maskMove56)]⟩,
     ⟨(blockIndex 152), (blockIndex 198), mark152, mark198, template430, [
       (EN.Certificate.SharedKeys.v10053, maskMove57)]⟩,
     ⟨(blockIndex 152), (blockIndex 199), mark152, mark199, template430, [
       (EN.Certificate.SharedKeys.v10065, maskMove57)]⟩,
     ⟨(blockIndex 152), (blockIndex 200), mark152, mark200, template430, [
       (EN.Certificate.SharedKeys.v10079, maskMove57)]⟩,
     ⟨(blockIndex 152), (blockIndex 201), mark152, mark201, template430, [
       (EN.Certificate.SharedKeys.v10072, maskMove57)]⟩,
     ⟨(blockIndex 152), (blockIndex 202), mark152, mark202, template430, [
       (EN.Certificate.SharedKeys.v10059, maskMove58)]⟩,
     ⟨(blockIndex 152), (blockIndex 203), mark152, mark203, template430, [
       (EN.Certificate.SharedKeys.v10086, maskMove57)]⟩,
     ⟨(blockIndex 152), (blockIndex 204), mark152, mark204, template430, [
       (EN.Certificate.SharedKeys.v10093, maskMove57)]⟩,
     ⟨(blockIndex 152), (blockIndex 205), mark152, mark205, template430, [
       (EN.Certificate.SharedKeys.v10100, maskMove57)]⟩,
     ⟨(blockIndex 152), (blockIndex 206), mark152, mark206, template430, [
       (EN.Certificate.SharedKeys.v10107, maskMove57)]⟩,
     ⟨(blockIndex 152), (blockIndex 207), mark152, mark207, template431, [
       (EN.Certificate.SharedKeys.v10413, maskMove59)]⟩,
     ⟨(blockIndex 152), (blockIndex 208), mark152, mark208, template431, [
       (EN.Certificate.SharedKeys.v10420, maskMove59)]⟩,
     ⟨(blockIndex 152), (blockIndex 209), mark152, mark209, template431, [
       (EN.Certificate.SharedKeys.v10434, maskMove59)]⟩,
     ⟨(blockIndex 152), (blockIndex 210), mark152, mark210, template431, [
       (EN.Certificate.SharedKeys.v10427, maskMove59)]⟩,
     ⟨(blockIndex 152), (blockIndex 211), mark152, mark211, template431, [
       (EN.Certificate.SharedKeys.v10448, maskMove59)]⟩,
     ⟨(blockIndex 152), (blockIndex 212), mark152, mark212, template431, [
       (EN.Certificate.SharedKeys.v10455, maskMove59)]⟩,
     ⟨(blockIndex 152), (blockIndex 213), mark152, mark213, template431, [
       (EN.Certificate.SharedKeys.v10441, maskMove59)]⟩,
     ⟨(blockIndex 152), (blockIndex 214), mark152, mark214, template431, [
       (EN.Certificate.SharedKeys.v10462, maskMove59)]⟩,
     ⟨(blockIndex 152), (blockIndex 215), mark152, mark215, template431, [
       (EN.Certificate.SharedKeys.v10469, maskMove59)]⟩,
     ⟨(blockIndex 152), (blockIndex 216), mark152, mark216, template432, [
       (EN.Certificate.SharedKeys.v10728, maskMove60)]⟩,
     ⟨(blockIndex 152), (blockIndex 217), mark152, mark217, template432, [
       (EN.Certificate.SharedKeys.v10740, maskMove60)]⟩,
     ⟨(blockIndex 152), (blockIndex 218), mark152, mark218, template432, [
       (EN.Certificate.SharedKeys.v10754, maskMove60)]⟩,
     ⟨(blockIndex 152), (blockIndex 219), mark152, mark219, template432, [
       (EN.Certificate.SharedKeys.v10747, maskMove60)]⟩,
     ⟨(blockIndex 152), (blockIndex 220), mark152, mark220, template432, [
       (EN.Certificate.SharedKeys.v10734, maskMove61)]⟩,
     ⟨(blockIndex 152), (blockIndex 221), mark152, mark221, template432, [
       (EN.Certificate.SharedKeys.v10768, maskMove60)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives17952
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives17984


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0013

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 152), (blockIndex 222), mark152, mark222, template432, [
      (EN.Certificate.SharedKeys.v10775, maskMove60)]⟩,
     ⟨(blockIndex 152), (blockIndex 223), mark152, mark223, template432, [
       (EN.Certificate.SharedKeys.v10761, maskMove60)]⟩,
     ⟨(blockIndex 152), (blockIndex 224), mark152, mark224, template432, [
       (EN.Certificate.SharedKeys.v10782, maskMove60)]⟩,
     ⟨(blockIndex 152), (blockIndex 225), mark152, mark225, template432, [
       (EN.Certificate.SharedKeys.v10789, maskMove60)]⟩,
     ⟨(blockIndex 152), (blockIndex 262), mark152, mark262, template433, [
       (EN.Certificate.SharedKeys.v11077, maskMove68)]⟩,
     ⟨(blockIndex 152), (blockIndex 263), mark152, mark263, template433, [
       (EN.Certificate.SharedKeys.v11083, maskMove68)]⟩,
     ⟨(blockIndex 152), (blockIndex 265), mark152, mark265, template433, [
       (EN.Certificate.SharedKeys.v11090, maskMove68)]⟩,
     ⟨(blockIndex 152), (blockIndex 266), mark152, mark266, template433, [
       (EN.Certificate.SharedKeys.v11109, maskMove68)]⟩,
     ⟨(blockIndex 152), (blockIndex 268), mark152, mark268, template433, [
       (EN.Certificate.SharedKeys.v11096, maskMove68)]⟩,
     ⟨(blockIndex 152), (blockIndex 270), mark152, mark270, template433, [
       (EN.Certificate.SharedKeys.v11103, maskMove68)]⟩,
     ⟨(blockIndex 152), (blockIndex 271), mark152, mark271, template434, [
       (EN.Certificate.SharedKeys.v11302, maskMove70)]⟩,
     ⟨(blockIndex 152), (blockIndex 272), mark152, mark272, template434, [
       (EN.Certificate.SharedKeys.v11308, maskMove70)]⟩,
     ⟨(blockIndex 152), (blockIndex 274), mark152, mark274, template434, [
       (EN.Certificate.SharedKeys.v11315, maskMove70)]⟩,
     ⟨(blockIndex 152), (blockIndex 275), mark152, mark275, template434, [
       (EN.Certificate.SharedKeys.v11263, maskMove70)]⟩,
     ⟨(blockIndex 152), (blockIndex 276), mark152, mark276, template434, [
       (EN.Certificate.SharedKeys.v11334, maskMove70)]⟩,
     ⟨(blockIndex 152), (blockIndex 278), mark152, mark278, template434, [
       (EN.Certificate.SharedKeys.v11321, maskMove70)]⟩,
     ⟨(blockIndex 152), (blockIndex 280), mark152, mark280, template434, [
       (EN.Certificate.SharedKeys.v11328, maskMove70)]⟩,
     ⟨(blockIndex 152), (blockIndex 281), mark152, mark281, template435, [
       (EN.Certificate.SharedKeys.v11482, maskMove72)]⟩,
     ⟨(blockIndex 152), (blockIndex 282), mark152, mark282, template435, [
       (EN.Certificate.SharedKeys.v11488, maskMove72)]⟩,
     ⟨(blockIndex 152), (blockIndex 284), mark152, mark284, template435, [
       (EN.Certificate.SharedKeys.v11495, maskMove72)]⟩,
     ⟨(blockIndex 152), (blockIndex 285), mark152, mark285, template435, [
       (EN.Certificate.SharedKeys.v11519, maskMove72)]⟩,
     ⟨(blockIndex 152), (blockIndex 287), mark152, mark287, template435, [
       (EN.Certificate.SharedKeys.v11501, maskMove72)]⟩,
     ⟨(blockIndex 152), (blockIndex 288), mark152, mark288, template435, [
       (EN.Certificate.SharedKeys.v11506, maskMove72)]⟩,
     ⟨(blockIndex 152), (blockIndex 290), mark152, mark290, template435, [
       (EN.Certificate.SharedKeys.v11513, maskMove72)]⟩,
     ⟨(blockIndex 152), (blockIndex 291), mark152, mark291, template436, [
       (EN.Certificate.SharedKeys.v11637, maskMove76)]⟩,
     ⟨(blockIndex 152), (blockIndex 292), mark152, mark292, template436, [
       (EN.Certificate.SharedKeys.v11643, maskMove76)]⟩,
     ⟨(blockIndex 152), (blockIndex 294), mark152, mark294, template436, [
       (EN.Certificate.SharedKeys.v11650, maskMove76)]⟩,
     ⟨(blockIndex 152), (blockIndex 295), mark152, mark295, template436, [
       (EN.Certificate.SharedKeys.v11612, maskMove76)]⟩,
     ⟨(blockIndex 152), (blockIndex 296), mark152, mark296, template436, [
       (EN.Certificate.SharedKeys.v11674, maskMove76)]⟩,
     ⟨(blockIndex 152), (blockIndex 298), mark152, mark298, template436, [
       (EN.Certificate.SharedKeys.v11656, maskMove76)]⟩,
     ⟨(blockIndex 152), (blockIndex 299), mark152, mark299, template436, [
       (EN.Certificate.SharedKeys.v11661, maskMove76)]⟩,
     ⟨(blockIndex 152), (blockIndex 301), mark152, mark301, template436, [
       (EN.Certificate.SharedKeys.v11668, maskMove76)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives17984
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives18016


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0011

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0013

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 153), (blockIndex 153), mark153, mark153, template437, [
      (EN.Certificate.SharedKeys.v17742, maskMove646), (EN.Certificate.SharedKeys.v23501,
      maskMove1444)]⟩,
     ⟨(blockIndex 153), (blockIndex 154), mark153, mark154, template438, [
       (EN.Certificate.SharedKeys.v07113, maskMove44)]⟩,
     ⟨(blockIndex 153), (blockIndex 155), mark153, mark155, template437, [
       (EN.Certificate.SharedKeys.v17743, maskMove646), (EN.Certificate.SharedKeys.v23503,
       maskMove1444)]⟩,
     ⟨(blockIndex 153), (blockIndex 158), mark153, mark158, template438, [
       (EN.Certificate.SharedKeys.v07106, maskMove44)]⟩,
     ⟨(blockIndex 153), (blockIndex 159), mark153, mark159, template437, [
       (EN.Certificate.SharedKeys.v17734, maskMove646), (EN.Certificate.SharedKeys.v23502,
       maskMove1444)]⟩,
     ⟨(blockIndex 153), (blockIndex 160), mark153, mark160, template438, [
       (EN.Certificate.SharedKeys.v07120, maskMove44)]⟩,
     ⟨(blockIndex 153), (blockIndex 161), mark153, mark161, template437, [
       (EN.Certificate.SharedKeys.v17744, maskMove646), (EN.Certificate.SharedKeys.v23504,
       maskMove1444)]⟩,
     ⟨(blockIndex 153), (blockIndex 164), mark153, mark164, template437, [
       (EN.Certificate.SharedKeys.v17739, maskMove647), (EN.Certificate.SharedKeys.v23505,
       maskMove1445)]⟩,
     ⟨(blockIndex 153), (blockIndex 165), mark153, mark165, template439, [
       (EN.Certificate.SharedKeys.v19422, maskMove648), (EN.Certificate.SharedKeys.v23547,
       maskMove1446)]⟩,
     ⟨(blockIndex 153), (blockIndex 166), mark153, mark166, template439, [
       (EN.Certificate.SharedKeys.v19423, maskMove648), (EN.Certificate.SharedKeys.v23549,
       maskMove1446)]⟩,
     ⟨(blockIndex 153), (blockIndex 168), mark153, mark168, template439, [
       (EN.Certificate.SharedKeys.v19407, maskMove648), (EN.Certificate.SharedKeys.v23548,
       maskMove1446)]⟩,
     ⟨(blockIndex 153), (blockIndex 169), mark153, mark169, template439, [
       (EN.Certificate.SharedKeys.v19424, maskMove648), (EN.Certificate.SharedKeys.v23548,
       maskMove1447)]⟩,
     ⟨(blockIndex 153), (blockIndex 170), mark153, mark170, template439, [
       (EN.Certificate.SharedKeys.v19425, maskMove648), (EN.Certificate.SharedKeys.v23550,
       maskMove1446)]⟩,
     ⟨(blockIndex 153), (blockIndex 172), mark153, mark172, template439, [
       (EN.Certificate.SharedKeys.v19413, maskMove648), (EN.Certificate.SharedKeys.v23551,
       maskMove1446)]⟩,
     ⟨(blockIndex 153), (blockIndex 173), mark153, mark173, template440, [
       (EN.Certificate.SharedKeys.v19453, maskMove655), (EN.Certificate.SharedKeys.v23666,
       maskMove1454)]⟩,
     ⟨(blockIndex 153), (blockIndex 174), mark153, mark174, template440, [
       (EN.Certificate.SharedKeys.v19456, maskMove655), (EN.Certificate.SharedKeys.v23668,
       maskMove1454)]⟩,
     ⟨(blockIndex 153), (blockIndex 176), mark153, mark176, template440, [
       (EN.Certificate.SharedKeys.v19438, maskMove655), (EN.Certificate.SharedKeys.v23667,
       maskMove1454)]⟩,
     ⟨(blockIndex 153), (blockIndex 177), mark153, mark177, template440, [
       (EN.Certificate.SharedKeys.v19454, maskMove655), (EN.Certificate.SharedKeys.v23668,
       maskMove1456)]⟩,
     ⟨(blockIndex 153), (blockIndex 179), mark153, mark179, template440, [
       (EN.Certificate.SharedKeys.v19455, maskMove655), (EN.Certificate.SharedKeys.v23667,
       maskMove1456)]⟩,
     ⟨(blockIndex 153), (blockIndex 180), mark153, mark180, template440, [
       (EN.Certificate.SharedKeys.v19444, maskMove655), (EN.Certificate.SharedKeys.v23669,
       maskMove1454)]⟩,
     ⟨(blockIndex 153), (blockIndex 181), mark153, mark181, template441, [
       (EN.Certificate.SharedKeys.v20064, maskMove659), (EN.Certificate.SharedKeys.v23728,
       maskMove1460)]⟩,
     ⟨(blockIndex 153), (blockIndex 182), mark153, mark182, template441, [
       (EN.Certificate.SharedKeys.v20067, maskMove659), (EN.Certificate.SharedKeys.v23731,
       maskMove1460)]⟩,
     ⟨(blockIndex 153), (blockIndex 184), mark153, mark184, template441, [
       (EN.Certificate.SharedKeys.v20065, maskMove659), (EN.Certificate.SharedKeys.v23730,
       maskMove1460)]⟩,
     ⟨(blockIndex 153), (blockIndex 185), mark153, mark185, template441, [
       (EN.Certificate.SharedKeys.v20066, maskMove659), (EN.Certificate.SharedKeys.v23729,
       maskMove1460)]⟩,
     ⟨(blockIndex 153), (blockIndex 186), mark153, mark186, template441, [
       (EN.Certificate.SharedKeys.v20069, maskMove659), (EN.Certificate.SharedKeys.v23733,
       maskMove1460)]⟩,
     ⟨(blockIndex 153), (blockIndex 188), mark153, mark188, template441, [
       (EN.Certificate.SharedKeys.v20068, maskMove659), (EN.Certificate.SharedKeys.v23732,
       maskMove1460)]⟩,
     ⟨(blockIndex 153), (blockIndex 189), mark153, mark189, template441, [
       (EN.Certificate.SharedKeys.v20070, maskMove659), (EN.Certificate.SharedKeys.v23734,
       maskMove1460)]⟩,
     ⟨(blockIndex 153), (blockIndex 190), mark153, mark190, template442, [
       (EN.Certificate.SharedKeys.v22748, maskMove670), (EN.Certificate.SharedKeys.v32155,
       maskMove1473)]⟩,
     ⟨(blockIndex 153), (blockIndex 191), mark153, mark191, template442, [
       (EN.Certificate.SharedKeys.v22736, maskMove670), (EN.Certificate.SharedKeys.v32157,
       maskMove1473)]⟩,
     ⟨(blockIndex 153), (blockIndex 192), mark153, mark192, template442, [
       (EN.Certificate.SharedKeys.v22749, maskMove670), (EN.Certificate.SharedKeys.v32158,
       maskMove1473)]⟩,
     ⟨(blockIndex 153), (blockIndex 193), mark153, mark193, template442, [
       (EN.Certificate.SharedKeys.v22715, maskMove670), (EN.Certificate.SharedKeys.v32156,
       maskMove1473)]⟩,
     ⟨(blockIndex 153), (blockIndex 194), mark153, mark194, template442, [
       (EN.Certificate.SharedKeys.v22741, maskMove670), (EN.Certificate.SharedKeys.v32159,
       maskMove1473)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives18016
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives18048


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0011

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0012

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0013

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 153), (blockIndex 195), mark153, mark195, template442, [
      (EN.Certificate.SharedKeys.v22750, maskMove670), (EN.Certificate.SharedKeys.v32160,
      maskMove1473)]⟩,
     ⟨(blockIndex 153), (blockIndex 196), mark153, mark196, template442, [
       (EN.Certificate.SharedKeys.v22745, maskMove670), (EN.Certificate.SharedKeys.v32163,
       maskMove1473)]⟩,
     ⟨(blockIndex 153), (blockIndex 197), mark153, mark197, template442, [
       (EN.Certificate.SharedKeys.v22723, maskMove670), (EN.Certificate.SharedKeys.v32161,
       maskMove1473)]⟩,
     ⟨(blockIndex 153), (blockIndex 198), mark153, mark198, template443, [
       (EN.Certificate.SharedKeys.v26569, maskMove672), (EN.Certificate.SharedKeys.v32265,
       maskMove1476)]⟩,
     ⟨(blockIndex 153), (blockIndex 199), mark153, mark199, template443, [
       (EN.Certificate.SharedKeys.v26570, maskMove672), (EN.Certificate.SharedKeys.v32268,
       maskMove1476)]⟩,
     ⟨(blockIndex 153), (blockIndex 200), mark153, mark200, template443, [
       (EN.Certificate.SharedKeys.v26572, maskMove672), (EN.Certificate.SharedKeys.v32269,
       maskMove1476)]⟩,
     ⟨(blockIndex 153), (blockIndex 201), mark153, mark201, template443, [
       (EN.Certificate.SharedKeys.v26545, maskMove672), (EN.Certificate.SharedKeys.v32267,
       maskMove1476)]⟩,
     ⟨(blockIndex 153), (blockIndex 202), mark153, mark202, template443, [
       (EN.Certificate.SharedKeys.v26571, maskMove672), (EN.Certificate.SharedKeys.v32266,
       maskMove1476)]⟩,
     ⟨(blockIndex 153), (blockIndex 203), mark153, mark203, template443, [
       (EN.Certificate.SharedKeys.v26573, maskMove672), (EN.Certificate.SharedKeys.v32270,
       maskMove1476)]⟩,
     ⟨(blockIndex 153), (blockIndex 204), mark153, mark204, template443, [
       (EN.Certificate.SharedKeys.v26574, maskMove672), (EN.Certificate.SharedKeys.v32271,
       maskMove1476)]⟩,
     ⟨(blockIndex 153), (blockIndex 205), mark153, mark205, template443, [
       (EN.Certificate.SharedKeys.v26575, maskMove672), (EN.Certificate.SharedKeys.v32274,
       maskMove1476)]⟩,
     ⟨(blockIndex 153), (blockIndex 206), mark153, mark206, template443, [
       (EN.Certificate.SharedKeys.v26554, maskMove672), (EN.Certificate.SharedKeys.v32272,
       maskMove1476)]⟩,
     ⟨(blockIndex 153), (blockIndex 207), mark153, mark207, template444, [
       (EN.Certificate.SharedKeys.v26624, maskMove680), (EN.Certificate.SharedKeys.v32642,
       maskMove1484)]⟩,
     ⟨(blockIndex 153), (blockIndex 208), mark153, mark208, template444, [
       (EN.Certificate.SharedKeys.v26628, maskMove680), (EN.Certificate.SharedKeys.v32644,
       maskMove1484)]⟩,
     ⟨(blockIndex 153), (blockIndex 209), mark153, mark209, template444, [
       (EN.Certificate.SharedKeys.v26629, maskMove680), (EN.Certificate.SharedKeys.v32645,
       maskMove1484)]⟩,
     ⟨(blockIndex 153), (blockIndex 210), mark153, mark210, template444, [
       (EN.Certificate.SharedKeys.v26600, maskMove680), (EN.Certificate.SharedKeys.v32643,
       maskMove1484)]⟩,
     ⟨(blockIndex 153), (blockIndex 211), mark153, mark211, template444, [
       (EN.Certificate.SharedKeys.v26625, maskMove680), (EN.Certificate.SharedKeys.v32647,
       maskMove1484)]⟩,
     ⟨(blockIndex 153), (blockIndex 212), mark153, mark212, template444, [
       (EN.Certificate.SharedKeys.v26627, maskMove680), (EN.Certificate.SharedKeys.v32648,
       maskMove1484)]⟩,
     ⟨(blockIndex 153), (blockIndex 213), mark153, mark213, template444, [
       (EN.Certificate.SharedKeys.v26626, maskMove680), (EN.Certificate.SharedKeys.v32646,
       maskMove1484)]⟩,
     ⟨(blockIndex 153), (blockIndex 214), mark153, mark214, template444, [
       (EN.Certificate.SharedKeys.v26630, maskMove680), (EN.Certificate.SharedKeys.v32651,
       maskMove1484)]⟩,
     ⟨(blockIndex 153), (blockIndex 215), mark153, mark215, template444, [
       (EN.Certificate.SharedKeys.v26609, maskMove680), (EN.Certificate.SharedKeys.v32649,
       maskMove1484)]⟩,
     ⟨(blockIndex 153), (blockIndex 216), mark153, mark216, template445, [
       (EN.Certificate.SharedKeys.v28190, maskMove682), (EN.Certificate.SharedKeys.v32774,
       maskMove1487)]⟩,
     ⟨(blockIndex 153), (blockIndex 217), mark153, mark217, template445, [
       (EN.Certificate.SharedKeys.v28193, maskMove682), (EN.Certificate.SharedKeys.v32777,
       maskMove1487)]⟩,
     ⟨(blockIndex 153), (blockIndex 218), mark153, mark218, template445, [
       (EN.Certificate.SharedKeys.v28194, maskMove682), (EN.Certificate.SharedKeys.v32778,
       maskMove1487)]⟩,
     ⟨(blockIndex 153), (blockIndex 219), mark153, mark219, template445, [
       (EN.Certificate.SharedKeys.v28191, maskMove682), (EN.Certificate.SharedKeys.v32776,
       maskMove1487)]⟩,
     ⟨(blockIndex 153), (blockIndex 220), mark153, mark220, template445, [
       (EN.Certificate.SharedKeys.v28192, maskMove682), (EN.Certificate.SharedKeys.v32775,
       maskMove1487)]⟩,
     ⟨(blockIndex 153), (blockIndex 221), mark153, mark221, template445, [
       (EN.Certificate.SharedKeys.v28196, maskMove682), (EN.Certificate.SharedKeys.v32780,
       maskMove1487)]⟩,
     ⟨(blockIndex 153), (blockIndex 222), mark153, mark222, template445, [
       (EN.Certificate.SharedKeys.v28197, maskMove682), (EN.Certificate.SharedKeys.v32781,
       maskMove1487)]⟩,
     ⟨(blockIndex 153), (blockIndex 223), mark153, mark223, template445, [
       (EN.Certificate.SharedKeys.v28195, maskMove682), (EN.Certificate.SharedKeys.v32779,
       maskMove1487)]⟩,
     ⟨(blockIndex 153), (blockIndex 224), mark153, mark224, template445, [
       (EN.Certificate.SharedKeys.v28200, maskMove682), (EN.Certificate.SharedKeys.v32784,
       maskMove1487)]⟩,
     ⟨(blockIndex 153), (blockIndex 225), mark153, mark225, template445, [
       (EN.Certificate.SharedKeys.v28198, maskMove682), (EN.Certificate.SharedKeys.v32782,
       maskMove1487)]⟩,
     ⟨(blockIndex 153), (blockIndex 262), mark153, mark262, template446, [
       (EN.Certificate.SharedKeys.v30518, maskMove749), (EN.Certificate.SharedKeys.v35274,
       maskMove1548)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives18048
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives18080


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0012

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0013

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0014

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 153), (blockIndex 263), mark153, mark263, template446, [
      (EN.Certificate.SharedKeys.v30509, maskMove749), (EN.Certificate.SharedKeys.v35276,
      maskMove1548)]⟩,
     ⟨(blockIndex 153), (blockIndex 265), mark153, mark265, template446, [
       (EN.Certificate.SharedKeys.v30491, maskMove749), (EN.Certificate.SharedKeys.v35275,
       maskMove1548)]⟩,
     ⟨(blockIndex 153), (blockIndex 266), mark153, mark266, template446, [
       (EN.Certificate.SharedKeys.v30514, maskMove749), (EN.Certificate.SharedKeys.v35277,
       maskMove1548)]⟩,
     ⟨(blockIndex 153), (blockIndex 268), mark153, mark268, template446, [
       (EN.Certificate.SharedKeys.v30517, maskMove749), (EN.Certificate.SharedKeys.v35267,
       maskMove1548)]⟩,
     ⟨(blockIndex 153), (blockIndex 270), mark153, mark270, template446, [
       (EN.Certificate.SharedKeys.v30497, maskMove749), (EN.Certificate.SharedKeys.v35253,
       maskMove1548)]⟩,
     ⟨(blockIndex 153), (blockIndex 271), mark153, mark271, template447, [
       (EN.Certificate.SharedKeys.v34871, maskMove753), (EN.Certificate.SharedKeys.v35325,
       maskMove1553)]⟩,
     ⟨(blockIndex 153), (blockIndex 272), mark153, mark272, template447, [
       (EN.Certificate.SharedKeys.v34873, maskMove753), (EN.Certificate.SharedKeys.v35327,
       maskMove1553)]⟩,
     ⟨(blockIndex 153), (blockIndex 274), mark153, mark274, template447, [
       (EN.Certificate.SharedKeys.v34872, maskMove753), (EN.Certificate.SharedKeys.v35326,
       maskMove1553)]⟩,
     ⟨(blockIndex 153), (blockIndex 275), mark153, mark275, template447, [
       (EN.Certificate.SharedKeys.v34864, maskMove753), (EN.Certificate.SharedKeys.v35296,
       maskMove1553)]⟩,
     ⟨(blockIndex 153), (blockIndex 276), mark153, mark276, template447, [
       (EN.Certificate.SharedKeys.v34876, maskMove753), (EN.Certificate.SharedKeys.v35328,
       maskMove1553)]⟩,
     ⟨(blockIndex 153), (blockIndex 278), mark153, mark278, template447, [
       (EN.Certificate.SharedKeys.v34875, maskMove753), (EN.Certificate.SharedKeys.v35318,
       maskMove1553)]⟩,
     ⟨(blockIndex 153), (blockIndex 280), mark153, mark280, template447, [
       (EN.Certificate.SharedKeys.v34874, maskMove753), (EN.Certificate.SharedKeys.v35304,
       maskMove1553)]⟩,
     ⟨(blockIndex 153), (blockIndex 281), mark153, mark281, template448, [
       (EN.Certificate.SharedKeys.v35138, maskMove766), (EN.Certificate.SharedKeys.v35376,
       maskMove1568)]⟩,
     ⟨(blockIndex 153), (blockIndex 282), mark153, mark282, template448, [
       (EN.Certificate.SharedKeys.v35140, maskMove766), (EN.Certificate.SharedKeys.v35378,
       maskMove1568)]⟩,
     ⟨(blockIndex 153), (blockIndex 284), mark153, mark284, template448, [
       (EN.Certificate.SharedKeys.v35139, maskMove766), (EN.Certificate.SharedKeys.v35377,
       maskMove1568)]⟩,
     ⟨(blockIndex 153), (blockIndex 285), mark153, mark285, template448, [
       (EN.Certificate.SharedKeys.v35144, maskMove766), (EN.Certificate.SharedKeys.v35379,
       maskMove1568)]⟩,
     ⟨(blockIndex 153), (blockIndex 287), mark153, mark287, template448, [
       (EN.Certificate.SharedKeys.v35141, maskMove766), (EN.Certificate.SharedKeys.v35347,
       maskMove1568)]⟩,
     ⟨(blockIndex 153), (blockIndex 288), mark153, mark288, template448, [
       (EN.Certificate.SharedKeys.v35143, maskMove766), (EN.Certificate.SharedKeys.v35369,
       maskMove1568)]⟩,
     ⟨(blockIndex 153), (blockIndex 290), mark153, mark290, template448, [
       (EN.Certificate.SharedKeys.v35142, maskMove766), (EN.Certificate.SharedKeys.v35355,
       maskMove1568)]⟩,
     ⟨(blockIndex 153), (blockIndex 291), mark153, mark291, template449, [
       (EN.Certificate.SharedKeys.v35169, maskMove772), (EN.Certificate.SharedKeys.v35437,
       maskMove1576)]⟩,
     ⟨(blockIndex 153), (blockIndex 292), mark153, mark292, template449, [
       (EN.Certificate.SharedKeys.v35171, maskMove772), (EN.Certificate.SharedKeys.v35439,
       maskMove1576)]⟩,
     ⟨(blockIndex 153), (blockIndex 294), mark153, mark294, template449, [
       (EN.Certificate.SharedKeys.v35170, maskMove772), (EN.Certificate.SharedKeys.v35438,
       maskMove1576)]⟩,
     ⟨(blockIndex 153), (blockIndex 295), mark153, mark295, template449, [
       (EN.Certificate.SharedKeys.v35164, maskMove772), (EN.Certificate.SharedKeys.v35399,
       maskMove1576)]⟩,
     ⟨(blockIndex 153), (blockIndex 296), mark153, mark296, template449, [
       (EN.Certificate.SharedKeys.v35175, maskMove772), (EN.Certificate.SharedKeys.v35440,
       maskMove1576)]⟩,
     ⟨(blockIndex 153), (blockIndex 298), mark153, mark298, template449, [
       (EN.Certificate.SharedKeys.v35172, maskMove772), (EN.Certificate.SharedKeys.v35408,
       maskMove1576)]⟩,
     ⟨(blockIndex 153), (blockIndex 299), mark153, mark299, template449, [
       (EN.Certificate.SharedKeys.v35174, maskMove772), (EN.Certificate.SharedKeys.v35430,
       maskMove1576)]⟩,
     ⟨(blockIndex 153), (blockIndex 301), mark153, mark301, template449, [
       (EN.Certificate.SharedKeys.v35173, maskMove772), (EN.Certificate.SharedKeys.v35416,
       maskMove1576)]⟩,
     ⟨(blockIndex 154), (blockIndex 154), mark154, mark154, template424, [
       (EN.Certificate.SharedKeys.v01522, maskMove0)]⟩,
     ⟨(blockIndex 154), (blockIndex 155), mark154, mark155, template425, [
       (EN.Certificate.SharedKeys.v07159, maskMove44)]⟩,
     ⟨(blockIndex 154), (blockIndex 156), mark154, mark156, template424, [
       (EN.Certificate.SharedKeys.v01543, maskMove0)]⟩,
     ⟨(blockIndex 154), (blockIndex 157), mark154, mark157, template425, [
       (EN.Certificate.SharedKeys.v07165, maskMove44)]⟩,
     ⟨(blockIndex 154), (blockIndex 158), mark154, mark158, template424, [
       (EN.Certificate.SharedKeys.v01559, maskMove0)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives18080
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives18112


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0013

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 154), (blockIndex 159), mark154, mark159, template425, [
      (EN.Certificate.SharedKeys.v07139, maskMove44)]⟩,
     ⟨(blockIndex 154), (blockIndex 160), mark154, mark160, template424, [
       (EN.Certificate.SharedKeys.v01580, maskMove0)]⟩,
     ⟨(blockIndex 154), (blockIndex 161), mark154, mark161, template425, [
       (EN.Certificate.SharedKeys.v07172, maskMove44)]⟩,
     ⟨(blockIndex 154), (blockIndex 162), mark154, mark162, template424, [
       (EN.Certificate.SharedKeys.v01601, maskMove0)]⟩,
     ⟨(blockIndex 154), (blockIndex 163), mark154, mark163, template425, [
       (EN.Certificate.SharedKeys.v07179, maskMove44)]⟩,
     ⟨(blockIndex 154), (blockIndex 164), mark154, mark164, template425, [
       (EN.Certificate.SharedKeys.v07186, maskMove44)]⟩,
     ⟨(blockIndex 154), (blockIndex 165), mark154, mark165, template426, [
       (EN.Certificate.SharedKeys.v07311, maskMove47)]⟩,
     ⟨(blockIndex 154), (blockIndex 166), mark154, mark166, template426, [
       (EN.Certificate.SharedKeys.v07359, maskMove47)]⟩,
     ⟨(blockIndex 154), (blockIndex 167), mark154, mark167, template426, [
       (EN.Certificate.SharedKeys.v07364, maskMove47)]⟩,
     ⟨(blockIndex 154), (blockIndex 168), mark154, mark168, template426, [
       (EN.Certificate.SharedKeys.v07340, maskMove46)]⟩,
     ⟨(blockIndex 154), (blockIndex 169), mark154, mark169, template426, [
       (EN.Certificate.SharedKeys.v07339, maskMove47)]⟩,
     ⟨(blockIndex 154), (blockIndex 170), mark154, mark170, template426, [
       (EN.Certificate.SharedKeys.v07370, maskMove47)]⟩,
     ⟨(blockIndex 154), (blockIndex 171), mark154, mark171, template426, [
       (EN.Certificate.SharedKeys.v07376, maskMove47)]⟩,
     ⟨(blockIndex 154), (blockIndex 172), mark154, mark172, template426, [
       (EN.Certificate.SharedKeys.v07382, maskMove47)]⟩,
     ⟨(blockIndex 154), (blockIndex 173), mark154, mark173, template427, [
       (EN.Certificate.SharedKeys.v07640, maskMove50)]⟩,
     ⟨(blockIndex 154), (blockIndex 174), mark154, mark174, template427, [
       (EN.Certificate.SharedKeys.v07681, maskMove50)]⟩,
     ⟨(blockIndex 154), (blockIndex 175), mark154, mark175, template427, [
       (EN.Certificate.SharedKeys.v07687, maskMove50)]⟩,
     ⟨(blockIndex 154), (blockIndex 176), mark154, mark176, template427, [
       (EN.Certificate.SharedKeys.v07657, maskMove50)]⟩,
     ⟨(blockIndex 154), (blockIndex 177), mark154, mark177, template427, [
       (EN.Certificate.SharedKeys.v07694, maskMove50)]⟩,
     ⟨(blockIndex 154), (blockIndex 178), mark154, mark178, template427, [
       (EN.Certificate.SharedKeys.v07698, maskMove50)]⟩,
     ⟨(blockIndex 154), (blockIndex 179), mark154, mark179, template427, [
       (EN.Certificate.SharedKeys.v07669, maskMove52)]⟩,
     ⟨(blockIndex 154), (blockIndex 180), mark154, mark180, template427, [
       (EN.Certificate.SharedKeys.v07703, maskMove50)]⟩,
     ⟨(blockIndex 154), (blockIndex 181), mark154, mark181, template428, [
       (EN.Certificate.SharedKeys.v07888, maskMove54)]⟩,
     ⟨(blockIndex 154), (blockIndex 182), mark154, mark182, template428, [
       (EN.Certificate.SharedKeys.v07984, maskMove54)]⟩,
     ⟨(blockIndex 154), (blockIndex 183), mark154, mark183, template428, [
       (EN.Certificate.SharedKeys.v07990, maskMove54)]⟩,
     ⟨(blockIndex 154), (blockIndex 184), mark154, mark184, template428, [
       (EN.Certificate.SharedKeys.v07958, maskMove54)]⟩,
     ⟨(blockIndex 154), (blockIndex 185), mark154, mark185, template428, [
       (EN.Certificate.SharedKeys.v07926, maskMove54)]⟩,
     ⟨(blockIndex 154), (blockIndex 186), mark154, mark186, template428, [
       (EN.Certificate.SharedKeys.v08004, maskMove54)]⟩,
     ⟨(blockIndex 154), (blockIndex 187), mark154, mark187, template428, [
       (EN.Certificate.SharedKeys.v08011, maskMove54)]⟩,
     ⟨(blockIndex 154), (blockIndex 188), mark154, mark188, template428, [
       (EN.Certificate.SharedKeys.v07997, maskMove54)]⟩,
     ⟨(blockIndex 154), (blockIndex 189), mark154, mark189, template428, [
       (EN.Certificate.SharedKeys.v08018, maskMove54)]⟩,
     ⟨(blockIndex 154), (blockIndex 190), mark154, mark190, template429, [
       (EN.Certificate.SharedKeys.v09808, maskMove56)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives18112
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives18144


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0013

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 154), (blockIndex 191), mark154, mark191, template429, [
      (EN.Certificate.SharedKeys.v09857, maskMove56)]⟩,
     ⟨(blockIndex 154), (blockIndex 192), mark154, mark192, template429, [
       (EN.Certificate.SharedKeys.v09871, maskMove56)]⟩,
     ⟨(blockIndex 154), (blockIndex 193), mark154, mark193, template429, [
       (EN.Certificate.SharedKeys.v09864, maskMove56)]⟩,
     ⟨(blockIndex 154), (blockIndex 194), mark154, mark194, template429, [
       (EN.Certificate.SharedKeys.v09878, maskMove56)]⟩,
     ⟨(blockIndex 154), (blockIndex 195), mark154, mark195, template429, [
       (EN.Certificate.SharedKeys.v09885, maskMove56)]⟩,
     ⟨(blockIndex 154), (blockIndex 196), mark154, mark196, template429, [
       (EN.Certificate.SharedKeys.v09892, maskMove56)]⟩,
     ⟨(blockIndex 154), (blockIndex 197), mark154, mark197, template429, [
       (EN.Certificate.SharedKeys.v09899, maskMove56)]⟩,
     ⟨(blockIndex 154), (blockIndex 198), mark154, mark198, template430, [
       (EN.Certificate.SharedKeys.v10065, maskMove57)]⟩,
     ⟨(blockIndex 154), (blockIndex 199), mark154, mark199, template430, [
       (EN.Certificate.SharedKeys.v10113, maskMove58)]⟩,
     ⟨(blockIndex 154), (blockIndex 200), mark154, mark200, template430, [
       (EN.Certificate.SharedKeys.v10118, maskMove58)]⟩,
     ⟨(blockIndex 154), (blockIndex 201), mark154, mark201, template430, [
       (EN.Certificate.SharedKeys.v10119, maskMove57)]⟩,
     ⟨(blockIndex 154), (blockIndex 202), mark154, mark202, template430, [
       (EN.Certificate.SharedKeys.v10064, maskMove58)]⟩,
     ⟨(blockIndex 154), (blockIndex 203), mark154, mark203, template430, [
       (EN.Certificate.SharedKeys.v10126, maskMove57)]⟩,
     ⟨(blockIndex 154), (blockIndex 204), mark154, mark204, template430, [
       (EN.Certificate.SharedKeys.v10133, maskMove57)]⟩,
     ⟨(blockIndex 154), (blockIndex 205), mark154, mark205, template430, [
       (EN.Certificate.SharedKeys.v10125, maskMove58)]⟩,
     ⟨(blockIndex 154), (blockIndex 206), mark154, mark206, template430, [
       (EN.Certificate.SharedKeys.v10132, maskMove58)]⟩,
     ⟨(blockIndex 154), (blockIndex 207), mark154, mark207, template431, [
       (EN.Certificate.SharedKeys.v10420, maskMove59)]⟩,
     ⟨(blockIndex 154), (blockIndex 208), mark154, mark208, template431, [
       (EN.Certificate.SharedKeys.v10476, maskMove59)]⟩,
     ⟨(blockIndex 154), (blockIndex 209), mark154, mark209, template431, [
       (EN.Certificate.SharedKeys.v10490, maskMove59)]⟩,
     ⟨(blockIndex 154), (blockIndex 210), mark154, mark210, template431, [
       (EN.Certificate.SharedKeys.v10483, maskMove59)]⟩,
     ⟨(blockIndex 154), (blockIndex 211), mark154, mark211, template431, [
       (EN.Certificate.SharedKeys.v10504, maskMove59)]⟩,
     ⟨(blockIndex 154), (blockIndex 212), mark154, mark212, template431, [
       (EN.Certificate.SharedKeys.v10511, maskMove59)]⟩,
     ⟨(blockIndex 154), (blockIndex 213), mark154, mark213, template431, [
       (EN.Certificate.SharedKeys.v10497, maskMove59)]⟩,
     ⟨(blockIndex 154), (blockIndex 214), mark154, mark214, template431, [
       (EN.Certificate.SharedKeys.v10518, maskMove59)]⟩,
     ⟨(blockIndex 154), (blockIndex 215), mark154, mark215, template431, [
       (EN.Certificate.SharedKeys.v10525, maskMove59)]⟩,
     ⟨(blockIndex 154), (blockIndex 216), mark154, mark216, template432, [
       (EN.Certificate.SharedKeys.v10740, maskMove60)]⟩,
     ⟨(blockIndex 154), (blockIndex 217), mark154, mark217, template432, [
       (EN.Certificate.SharedKeys.v10795, maskMove61)]⟩,
     ⟨(blockIndex 154), (blockIndex 218), mark154, mark218, template432, [
       (EN.Certificate.SharedKeys.v10800, maskMove61)]⟩,
     ⟨(blockIndex 154), (blockIndex 219), mark154, mark219, template432, [
       (EN.Certificate.SharedKeys.v10801, maskMove60)]⟩,
     ⟨(blockIndex 154), (blockIndex 220), mark154, mark220, template432, [
       (EN.Certificate.SharedKeys.v10739, maskMove61)]⟩,
     ⟨(blockIndex 154), (blockIndex 221), mark154, mark221, template432, [
       (EN.Certificate.SharedKeys.v10813, maskMove60)]⟩,
     ⟨(blockIndex 154), (blockIndex 222), mark154, mark222, template432, [
       (EN.Certificate.SharedKeys.v10820, maskMove60)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives18144
end
end
end
end

/- ENReplay.Batches.ProofsBlock332.B0039 -/
section
section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives18176


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0013

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0014

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 154), (blockIndex 223), mark154, mark223, template432, [
      (EN.Certificate.SharedKeys.v10807, maskMove61)]⟩,
     ⟨(blockIndex 154), (blockIndex 224), mark154, mark224, template432, [
       (EN.Certificate.SharedKeys.v10812, maskMove61)]⟩,
     ⟨(blockIndex 154), (blockIndex 225), mark154, mark225, template432, [
       (EN.Certificate.SharedKeys.v10819, maskMove61)]⟩,
     ⟨(blockIndex 154), (blockIndex 226), mark154, mark226, template450, [
       (EN.Certificate.SharedKeys.v09822, maskMove62)]⟩,
     ⟨(blockIndex 154), (blockIndex 227), mark154, mark227, template450, [
       (EN.Certificate.SharedKeys.v09948, maskMove62)]⟩,
     ⟨(blockIndex 154), (blockIndex 228), mark154, mark228, template450, [
       (EN.Certificate.SharedKeys.v09871, maskMove62)]⟩,
     ⟨(blockIndex 154), (blockIndex 229), mark154, mark229, template450, [
       (EN.Certificate.SharedKeys.v09913, maskMove62)]⟩,
     ⟨(blockIndex 154), (blockIndex 230), mark154, mark230, template450, [
       (EN.Certificate.SharedKeys.v09962, maskMove62)]⟩,
     ⟨(blockIndex 154), (blockIndex 231), mark154, mark231, template450, [
       (EN.Certificate.SharedKeys.v09955, maskMove62)]⟩,
     ⟨(blockIndex 154), (blockIndex 232), mark154, mark232, template450, [
       (EN.Certificate.SharedKeys.v09969, maskMove62)]⟩,
     ⟨(blockIndex 154), (blockIndex 233), mark154, mark233, template450, [
       (EN.Certificate.SharedKeys.v09976, maskMove62)]⟩,
     ⟨(blockIndex 154), (blockIndex 234), mark154, mark234, template451, [
       (EN.Certificate.SharedKeys.v10079, maskMove63)]⟩,
     ⟨(blockIndex 154), (blockIndex 235), mark154, mark235, template451, [
       (EN.Certificate.SharedKeys.v10139, maskMove64)]⟩,
     ⟨(blockIndex 154), (blockIndex 236), mark154, mark236, template451, [
       (EN.Certificate.SharedKeys.v10118, maskMove64)]⟩,
     ⟨(blockIndex 154), (blockIndex 237), mark154, mark237, template451, [
       (EN.Certificate.SharedKeys.v10146, maskMove64)]⟩,
     ⟨(blockIndex 154), (blockIndex 238), mark154, mark238, template451, [
       (EN.Certificate.SharedKeys.v10071, maskMove64)]⟩,
     ⟨(blockIndex 154), (blockIndex 239), mark154, mark239, template451, [
       (EN.Certificate.SharedKeys.v10172, maskMove64)]⟩,
     ⟨(blockIndex 154), (blockIndex 240), mark154, mark240, template451, [
       (EN.Certificate.SharedKeys.v10165, maskMove64)]⟩,
     ⟨(blockIndex 154), (blockIndex 241), mark154, mark241, template451, [
       (EN.Certificate.SharedKeys.v10151, maskMove64)]⟩,
     ⟨(blockIndex 154), (blockIndex 242), mark154, mark242, template451, [
       (EN.Certificate.SharedKeys.v10158, maskMove64)]⟩,
     ⟨(blockIndex 154), (blockIndex 243), mark154, mark243, template452, [
       (EN.Certificate.SharedKeys.v10434, maskMove65)]⟩,
     ⟨(blockIndex 154), (blockIndex 244), mark154, mark244, template452, [
       (EN.Certificate.SharedKeys.v10581, maskMove65)]⟩,
     ⟨(blockIndex 154), (blockIndex 245), mark154, mark245, template452, [
       (EN.Certificate.SharedKeys.v10490, maskMove65)]⟩,
     ⟨(blockIndex 154), (blockIndex 246), mark154, mark246, template452, [
       (EN.Certificate.SharedKeys.v10539, maskMove65)]⟩,
     ⟨(blockIndex 154), (blockIndex 247), mark154, mark247, template452, [
       (EN.Certificate.SharedKeys.v10602, maskMove65)]⟩,
     ⟨(blockIndex 154), (blockIndex 248), mark154, mark248, template452, [
       (EN.Certificate.SharedKeys.v10595, maskMove65)]⟩,
     ⟨(blockIndex 154), (blockIndex 249), mark154, mark249, template452, [
       (EN.Certificate.SharedKeys.v10588, maskMove65)]⟩,
     ⟨(blockIndex 154), (blockIndex 250), mark154, mark250, template452, [
       (EN.Certificate.SharedKeys.v10609, maskMove65)]⟩,
     ⟨(blockIndex 154), (blockIndex 251), mark154, mark251, template452, [
       (EN.Certificate.SharedKeys.v10616, maskMove65)]⟩,
     ⟨(blockIndex 154), (blockIndex 252), mark154, mark252, template453, [
       (EN.Certificate.SharedKeys.v10754, maskMove66)]⟩,
     ⟨(blockIndex 154), (blockIndex 253), mark154, mark253, template453, [
       (EN.Certificate.SharedKeys.v10826, maskMove67)]⟩,
     ⟨(blockIndex 154), (blockIndex 254), mark154, mark254, template453, [
       (EN.Certificate.SharedKeys.v10800, maskMove67)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives18176
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives18208


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0013

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0014

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 154), (blockIndex 255), mark154, mark255, template453, [
      (EN.Certificate.SharedKeys.v10833, maskMove67)]⟩,
     ⟨(blockIndex 154), (blockIndex 256), mark154, mark256, template453, [
       (EN.Certificate.SharedKeys.v10746, maskMove67)]⟩,
     ⟨(blockIndex 154), (blockIndex 257), mark154, mark257, template453, [
       (EN.Certificate.SharedKeys.v10866, maskMove67)]⟩,
     ⟨(blockIndex 154), (blockIndex 258), mark154, mark258, template453, [
       (EN.Certificate.SharedKeys.v10859, maskMove67)]⟩,
     ⟨(blockIndex 154), (blockIndex 259), mark154, mark259, template453, [
       (EN.Certificate.SharedKeys.v10838, maskMove67)]⟩,
     ⟨(blockIndex 154), (blockIndex 260), mark154, mark260, template453, [
       (EN.Certificate.SharedKeys.v10845, maskMove67)]⟩,
     ⟨(blockIndex 154), (blockIndex 261), mark154, mark261, template453, [
       (EN.Certificate.SharedKeys.v10852, maskMove67)]⟩,
     ⟨(blockIndex 154), (blockIndex 262), mark154, mark262, template433, [
       (EN.Certificate.SharedKeys.v11083, maskMove68)]⟩,
     ⟨(blockIndex 154), (blockIndex 263), mark154, mark263, template433, [
       (EN.Certificate.SharedKeys.v11116, maskMove68)]⟩,
     ⟨(blockIndex 154), (blockIndex 264), mark154, mark264, template433, [
       (EN.Certificate.SharedKeys.v11123, maskMove68)]⟩,
     ⟨(blockIndex 154), (blockIndex 265), mark154, mark265, template433, [
       (EN.Certificate.SharedKeys.v11129, maskMove68)]⟩,
     ⟨(blockIndex 154), (blockIndex 266), mark154, mark266, template433, [
       (EN.Certificate.SharedKeys.v11157, maskMove68)]⟩,
     ⟨(blockIndex 154), (blockIndex 267), mark154, mark267, template433, [
       (EN.Certificate.SharedKeys.v11164, maskMove68)]⟩,
     ⟨(blockIndex 154), (blockIndex 268), mark154, mark268, template433, [
       (EN.Certificate.SharedKeys.v11136, maskMove68)]⟩,
     ⟨(blockIndex 154), (blockIndex 269), mark154, mark269, template433, [
       (EN.Certificate.SharedKeys.v11143, maskMove68)]⟩,
     ⟨(blockIndex 154), (blockIndex 270), mark154, mark270, template433, [
       (EN.Certificate.SharedKeys.v11150, maskMove68)]⟩,
     ⟨(blockIndex 154), (blockIndex 271), mark154, mark271, template434, [
       (EN.Certificate.SharedKeys.v11308, maskMove70)]⟩,
     ⟨(blockIndex 154), (blockIndex 272), mark154, mark272, template434, [
       (EN.Certificate.SharedKeys.v11341, maskMove70)]⟩,
     ⟨(blockIndex 154), (blockIndex 273), mark154, mark273, template434, [
       (EN.Certificate.SharedKeys.v11348, maskMove70)]⟩,
     ⟨(blockIndex 154), (blockIndex 274), mark154, mark274, template434, [
       (EN.Certificate.SharedKeys.v11354, maskMove70)]⟩,
     ⟨(blockIndex 154), (blockIndex 275), mark154, mark275, template434, [
       (EN.Certificate.SharedKeys.v11269, maskMove70)]⟩,
     ⟨(blockIndex 154), (blockIndex 276), mark154, mark276, template434, [
       (EN.Certificate.SharedKeys.v11382, maskMove70)]⟩,
     ⟨(blockIndex 154), (blockIndex 277), mark154, mark277, template434, [
       (EN.Certificate.SharedKeys.v11389, maskMove70)]⟩,
     ⟨(blockIndex 154), (blockIndex 278), mark154, mark278, template434, [
       (EN.Certificate.SharedKeys.v11361, maskMove70)]⟩,
     ⟨(blockIndex 154), (blockIndex 279), mark154, mark279, template434, [
       (EN.Certificate.SharedKeys.v11368, maskMove70)]⟩,
     ⟨(blockIndex 154), (blockIndex 280), mark154, mark280, template434, [
       (EN.Certificate.SharedKeys.v11375, maskMove70)]⟩,
     ⟨(blockIndex 154), (blockIndex 281), mark154, mark281, template435, [
       (EN.Certificate.SharedKeys.v11488, maskMove72)]⟩,
     ⟨(blockIndex 154), (blockIndex 282), mark154, mark282, template435, [
       (EN.Certificate.SharedKeys.v11526, maskMove72)]⟩,
     ⟨(blockIndex 154), (blockIndex 283), mark154, mark283, template435, [
       (EN.Certificate.SharedKeys.v11533, maskMove72)]⟩,
     ⟨(blockIndex 154), (blockIndex 284), mark154, mark284, template435, [
       (EN.Certificate.SharedKeys.v11539, maskMove72)]⟩,
     ⟨(blockIndex 154), (blockIndex 285), mark154, mark285, template435, [
       (EN.Certificate.SharedKeys.v11564, maskMove72)]⟩,
     ⟨(blockIndex 154), (blockIndex 286), mark154, mark286, template435, [
       (EN.Certificate.SharedKeys.v11571, maskMove72)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives18208
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives1824


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0002

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0003

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 9), (blockIndex 224), mark9, mark224, template86, [
      (EN.Certificate.SharedKeys.v18806, maskMove374), (EN.Certificate.SharedKeys.v20621,
      maskMove1114)]⟩,
     ⟨(blockIndex 9), (blockIndex 225), mark9, mark225, template86, [
       (EN.Certificate.SharedKeys.v18807, maskMove374), (EN.Certificate.SharedKeys.v20622,
       maskMove1114)]⟩,
     ⟨(blockIndex 9), (blockIndex 226), mark9, mark226, template105, [
       (EN.Certificate.SharedKeys.v18301, maskMove488), (EN.Certificate.SharedKeys.v20277,
       maskMove1224)]⟩,
     ⟨(blockIndex 9), (blockIndex 227), mark9, mark227, template105, [
       (EN.Certificate.SharedKeys.v18322, maskMove488), (EN.Certificate.SharedKeys.v20290,
       maskMove1224)]⟩,
     ⟨(blockIndex 9), (blockIndex 228), mark9, mark228, template105, [
       (EN.Certificate.SharedKeys.v18309, maskMove488), (EN.Certificate.SharedKeys.v20284,
       maskMove1224)]⟩,
     ⟨(blockIndex 9), (blockIndex 229), mark9, mark229, template105, [
       (EN.Certificate.SharedKeys.v18316, maskMove488), (EN.Certificate.SharedKeys.v20291,
       maskMove1224)]⟩,
     ⟨(blockIndex 9), (blockIndex 230), mark9, mark230, template105, [
       (EN.Certificate.SharedKeys.v18325, maskMove488), (EN.Certificate.SharedKeys.v20295,
       maskMove1224)]⟩,
     ⟨(blockIndex 9), (blockIndex 231), mark9, mark231, template105, [
       (EN.Certificate.SharedKeys.v18324, maskMove488), (EN.Certificate.SharedKeys.v20294,
       maskMove1224)]⟩,
     ⟨(blockIndex 9), (blockIndex 232), mark9, mark232, template105, [
       (EN.Certificate.SharedKeys.v18326, maskMove488), (EN.Certificate.SharedKeys.v20292,
       maskMove1224)]⟩,
     ⟨(blockIndex 9), (blockIndex 233), mark9, mark233, template105, [
       (EN.Certificate.SharedKeys.v18327, maskMove488), (EN.Certificate.SharedKeys.v20293,
       maskMove1224)]⟩,
     ⟨(blockIndex 9), (blockIndex 234), mark9, mark234, template106, [
       (EN.Certificate.SharedKeys.v18347, maskMove489), (EN.Certificate.SharedKeys.v20325,
       maskMove1225)]⟩,
     ⟨(blockIndex 9), (blockIndex 235), mark9, mark235, template106, [
       (EN.Certificate.SharedKeys.v18358, maskMove490), (EN.Certificate.SharedKeys.v20338,
       maskMove1225)]⟩,
     ⟨(blockIndex 9), (blockIndex 236), mark9, mark236, template106, [
       (EN.Certificate.SharedKeys.v18354, maskMove490), (EN.Certificate.SharedKeys.v20332,
       maskMove1225)]⟩,
     ⟨(blockIndex 9), (blockIndex 237), mark9, mark237, template106, [
       (EN.Certificate.SharedKeys.v18359, maskMove489), (EN.Certificate.SharedKeys.v20339,
       maskMove1225)]⟩,
     ⟨(blockIndex 9), (blockIndex 238), mark9, mark238, template106, [
       (EN.Certificate.SharedKeys.v18346, maskMove490), (EN.Certificate.SharedKeys.v20317,
       maskMove1225)]⟩,
     ⟨(blockIndex 9), (blockIndex 239), mark9, mark239, template106, [
       (EN.Certificate.SharedKeys.v18364, maskMove490), (EN.Certificate.SharedKeys.v20343,
       maskMove1225)]⟩,
     ⟨(blockIndex 9), (blockIndex 240), mark9, mark240, template106, [
       (EN.Certificate.SharedKeys.v18363, maskMove490), (EN.Certificate.SharedKeys.v20342,
       maskMove1225)]⟩,
     ⟨(blockIndex 9), (blockIndex 241), mark9, mark241, template106, [
       (EN.Certificate.SharedKeys.v18361, maskMove490), (EN.Certificate.SharedKeys.v20340,
       maskMove1225)]⟩,
     ⟨(blockIndex 9), (blockIndex 242), mark9, mark242, template106, [
       (EN.Certificate.SharedKeys.v18362, maskMove490), (EN.Certificate.SharedKeys.v20341,
       maskMove1225)]⟩,
     ⟨(blockIndex 9), (blockIndex 243), mark9, mark243, template107, [
       (EN.Certificate.SharedKeys.v18739, maskMove495), (EN.Certificate.SharedKeys.v20552,
       maskMove1233)]⟩,
     ⟨(blockIndex 9), (blockIndex 244), mark9, mark244, template107, [
       (EN.Certificate.SharedKeys.v18763, maskMove495), (EN.Certificate.SharedKeys.v20567,
       maskMove1233)]⟩,
     ⟨(blockIndex 9), (blockIndex 245), mark9, mark245, template107, [
       (EN.Certificate.SharedKeys.v18748, maskMove495), (EN.Certificate.SharedKeys.v20560,
       maskMove1233)]⟩,
     ⟨(blockIndex 9), (blockIndex 246), mark9, mark246, template107, [
       (EN.Certificate.SharedKeys.v18756, maskMove495), (EN.Certificate.SharedKeys.v20568,
       maskMove1233)]⟩,
     ⟨(blockIndex 9), (blockIndex 247), mark9, mark247, template107, [
       (EN.Certificate.SharedKeys.v18767, maskMove495), (EN.Certificate.SharedKeys.v20573,
       maskMove1233)]⟩,
     ⟨(blockIndex 9), (blockIndex 248), mark9, mark248, template107, [
       (EN.Certificate.SharedKeys.v18766, maskMove495), (EN.Certificate.SharedKeys.v20572,
       maskMove1233)]⟩,
     ⟨(blockIndex 9), (blockIndex 249), mark9, mark249, template107, [
       (EN.Certificate.SharedKeys.v18765, maskMove495), (EN.Certificate.SharedKeys.v20569,
       maskMove1233)]⟩,
     ⟨(blockIndex 9), (blockIndex 250), mark9, mark250, template107, [
       (EN.Certificate.SharedKeys.v18768, maskMove495), (EN.Certificate.SharedKeys.v20570,
       maskMove1233)]⟩,
     ⟨(blockIndex 9), (blockIndex 251), mark9, mark251, template107, [
       (EN.Certificate.SharedKeys.v18769, maskMove495), (EN.Certificate.SharedKeys.v20571,
       maskMove1233)]⟩,
     ⟨(blockIndex 9), (blockIndex 252), mark9, mark252, template108, [
       (EN.Certificate.SharedKeys.v18795, maskMove496), (EN.Certificate.SharedKeys.v20610,
       maskMove1234)]⟩,
     ⟨(blockIndex 9), (blockIndex 253), mark9, mark253, template108, [
       (EN.Certificate.SharedKeys.v18808, maskMove497), (EN.Certificate.SharedKeys.v20625,
       maskMove1234)]⟩,
     ⟨(blockIndex 9), (blockIndex 254), mark9, mark254, template108, [
       (EN.Certificate.SharedKeys.v18803, maskMove497), (EN.Certificate.SharedKeys.v20618,
       maskMove1234)]⟩,
     ⟨(blockIndex 9), (blockIndex 255), mark9, mark255, template108, [
       (EN.Certificate.SharedKeys.v18809, maskMove496), (EN.Certificate.SharedKeys.v20626,
       maskMove1234)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives1824
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives18240


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0011

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0013

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 154), (blockIndex 287), mark154, mark287, template435, [
      (EN.Certificate.SharedKeys.v11506, maskMove74)]⟩,
     ⟨(blockIndex 154), (blockIndex 288), mark154, mark288, template435, [
       (EN.Certificate.SharedKeys.v11546, maskMove72)]⟩,
     ⟨(blockIndex 154), (blockIndex 289), mark154, mark289, template435, [
       (EN.Certificate.SharedKeys.v11552, maskMove72)]⟩,
     ⟨(blockIndex 154), (blockIndex 290), mark154, mark290, template435, [
       (EN.Certificate.SharedKeys.v11557, maskMove72)]⟩,
     ⟨(blockIndex 154), (blockIndex 291), mark154, mark291, template436, [
       (EN.Certificate.SharedKeys.v11643, maskMove76)]⟩,
     ⟨(blockIndex 154), (blockIndex 292), mark154, mark292, template436, [
       (EN.Certificate.SharedKeys.v11681, maskMove76)]⟩,
     ⟨(blockIndex 154), (blockIndex 293), mark154, mark293, template436, [
       (EN.Certificate.SharedKeys.v11688, maskMove76)]⟩,
     ⟨(blockIndex 154), (blockIndex 294), mark154, mark294, template436, [
       (EN.Certificate.SharedKeys.v11694, maskMove76)]⟩,
     ⟨(blockIndex 154), (blockIndex 295), mark154, mark295, template436, [
       (EN.Certificate.SharedKeys.v11618, maskMove76)]⟩,
     ⟨(blockIndex 154), (blockIndex 296), mark154, mark296, template436, [
       (EN.Certificate.SharedKeys.v11719, maskMove76)]⟩,
     ⟨(blockIndex 154), (blockIndex 297), mark154, mark297, template436, [
       (EN.Certificate.SharedKeys.v11726, maskMove76)]⟩,
     ⟨(blockIndex 154), (blockIndex 298), mark154, mark298, template436, [
       (EN.Certificate.SharedKeys.v11661, maskMove78)]⟩,
     ⟨(blockIndex 154), (blockIndex 299), mark154, mark299, template436, [
       (EN.Certificate.SharedKeys.v11701, maskMove76)]⟩,
     ⟨(blockIndex 154), (blockIndex 300), mark154, mark300, template436, [
       (EN.Certificate.SharedKeys.v11707, maskMove76)]⟩,
     ⟨(blockIndex 154), (blockIndex 301), mark154, mark301, template436, [
       (EN.Certificate.SharedKeys.v11712, maskMove76)]⟩,
     ⟨(blockIndex 155), (blockIndex 155), mark155, mark155, template437, [
       (EN.Certificate.SharedKeys.v17745, maskMove646), (EN.Certificate.SharedKeys.v23512,
       maskMove1444)]⟩,
     ⟨(blockIndex 155), (blockIndex 157), mark155, mark157, template437, [
       (EN.Certificate.SharedKeys.v17746, maskMove646), (EN.Certificate.SharedKeys.v23513,
       maskMove1444)]⟩,
     ⟨(blockIndex 155), (blockIndex 158), mark155, mark158, template438, [
       (EN.Certificate.SharedKeys.v07139, maskMove44)]⟩,
     ⟨(blockIndex 155), (blockIndex 159), mark155, mark159, template437, [
       (EN.Certificate.SharedKeys.v17735, maskMove646), (EN.Certificate.SharedKeys.v23508,
       maskMove1444)]⟩,
     ⟨(blockIndex 155), (blockIndex 160), mark155, mark160, template438, [
       (EN.Certificate.SharedKeys.v07172, maskMove44)]⟩,
     ⟨(blockIndex 155), (blockIndex 161), mark155, mark161, template437, [
       (EN.Certificate.SharedKeys.v17747, maskMove646), (EN.Certificate.SharedKeys.v23514,
       maskMove1444)]⟩,
     ⟨(blockIndex 155), (blockIndex 162), mark155, mark162, template438, [
       (EN.Certificate.SharedKeys.v07179, maskMove44)]⟩,
     ⟨(blockIndex 155), (blockIndex 163), mark155, mark163, template437, [
       (EN.Certificate.SharedKeys.v17748, maskMove646), (EN.Certificate.SharedKeys.v23515,
       maskMove1444)]⟩,
     ⟨(blockIndex 155), (blockIndex 164), mark155, mark164, template437, [
       (EN.Certificate.SharedKeys.v17740, maskMove647), (EN.Certificate.SharedKeys.v23516,
       maskMove1445)]⟩,
     ⟨(blockIndex 155), (blockIndex 165), mark155, mark165, template439, [
       (EN.Certificate.SharedKeys.v19423, maskMove648), (EN.Certificate.SharedKeys.v23549,
       maskMove1446)]⟩,
     ⟨(blockIndex 155), (blockIndex 166), mark155, mark166, template439, [
       (EN.Certificate.SharedKeys.v19426, maskMove648), (EN.Certificate.SharedKeys.v23560,
       maskMove1446)]⟩,
     ⟨(blockIndex 155), (blockIndex 167), mark155, mark167, template439, [
       (EN.Certificate.SharedKeys.v19427, maskMove648), (EN.Certificate.SharedKeys.v23561,
       maskMove1446)]⟩,
     ⟨(blockIndex 155), (blockIndex 168), mark155, mark168, template439, [
       (EN.Certificate.SharedKeys.v19408, maskMove648), (EN.Certificate.SharedKeys.v23555,
       maskMove1446)]⟩,
     ⟨(blockIndex 155), (blockIndex 169), mark155, mark169, template439, [
       (EN.Certificate.SharedKeys.v19428, maskMove648), (EN.Certificate.SharedKeys.v23555,
       maskMove1447)]⟩,
     ⟨(blockIndex 155), (blockIndex 170), mark155, mark170, template439, [
       (EN.Certificate.SharedKeys.v19429, maskMove648), (EN.Certificate.SharedKeys.v23562,
       maskMove1446)]⟩,
     ⟨(blockIndex 155), (blockIndex 171), mark155, mark171, template439, [
       (EN.Certificate.SharedKeys.v19430, maskMove648), (EN.Certificate.SharedKeys.v23563,
       maskMove1446)]⟩,
     ⟨(blockIndex 155), (blockIndex 172), mark155, mark172, template439, [
       (EN.Certificate.SharedKeys.v19414, maskMove648), (EN.Certificate.SharedKeys.v23564,
       maskMove1446)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives18240
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives18272


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0011

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0013

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 155), (blockIndex 173), mark155, mark173, template440, [
      (EN.Certificate.SharedKeys.v19456, maskMove655), (EN.Certificate.SharedKeys.v23668,
      maskMove1454)]⟩,
     ⟨(blockIndex 155), (blockIndex 174), mark155, mark174, template440, [
       (EN.Certificate.SharedKeys.v19464, maskMove655), (EN.Certificate.SharedKeys.v23678,
       maskMove1454)]⟩,
     ⟨(blockIndex 155), (blockIndex 175), mark155, mark175, template440, [
       (EN.Certificate.SharedKeys.v19465, maskMove655), (EN.Certificate.SharedKeys.v23679,
       maskMove1454)]⟩,
     ⟨(blockIndex 155), (blockIndex 176), mark155, mark176, template440, [
       (EN.Certificate.SharedKeys.v19441, maskMove655), (EN.Certificate.SharedKeys.v23672,
       maskMove1454)]⟩,
     ⟨(blockIndex 155), (blockIndex 177), mark155, mark177, template440, [
       (EN.Certificate.SharedKeys.v19460, maskMove655), (EN.Certificate.SharedKeys.v23680,
       maskMove1454)]⟩,
     ⟨(blockIndex 155), (blockIndex 178), mark155, mark178, template440, [
       (EN.Certificate.SharedKeys.v19461, maskMove656), (EN.Certificate.SharedKeys.v23681,
       maskMove1454)]⟩,
     ⟨(blockIndex 155), (blockIndex 179), mark155, mark179, template440, [
       (EN.Certificate.SharedKeys.v19463, maskMove655), (EN.Certificate.SharedKeys.v23674,
       maskMove1456)]⟩,
     ⟨(blockIndex 155), (blockIndex 180), mark155, mark180, template440, [
       (EN.Certificate.SharedKeys.v19447, maskMove655), (EN.Certificate.SharedKeys.v23682,
       maskMove1454)]⟩,
     ⟨(blockIndex 155), (blockIndex 181), mark155, mark181, template441, [
       (EN.Certificate.SharedKeys.v20067, maskMove659), (EN.Certificate.SharedKeys.v23731,
       maskMove1460)]⟩,
     ⟨(blockIndex 155), (blockIndex 182), mark155, mark182, template441, [
       (EN.Certificate.SharedKeys.v20085, maskMove659), (EN.Certificate.SharedKeys.v23752,
       maskMove1460)]⟩,
     ⟨(blockIndex 155), (blockIndex 183), mark155, mark183, template441, [
       (EN.Certificate.SharedKeys.v20086, maskMove659), (EN.Certificate.SharedKeys.v23753,
       maskMove1460)]⟩,
     ⟨(blockIndex 155), (blockIndex 184), mark155, mark184, template441, [
       (EN.Certificate.SharedKeys.v20074, maskMove659), (EN.Certificate.SharedKeys.v23746,
       maskMove1460)]⟩,
     ⟨(blockIndex 155), (blockIndex 185), mark155, mark185, template441, [
       (EN.Certificate.SharedKeys.v20080, maskMove659), (EN.Certificate.SharedKeys.v23739,
       maskMove1460)]⟩,
     ⟨(blockIndex 155), (blockIndex 186), mark155, mark186, template441, [
       (EN.Certificate.SharedKeys.v20088, maskMove659), (EN.Certificate.SharedKeys.v23755,
       maskMove1460)]⟩,
     ⟨(blockIndex 155), (blockIndex 187), mark155, mark187, template441, [
       (EN.Certificate.SharedKeys.v20089, maskMove659), (EN.Certificate.SharedKeys.v23756,
       maskMove1460)]⟩,
     ⟨(blockIndex 155), (blockIndex 188), mark155, mark188, template441, [
       (EN.Certificate.SharedKeys.v20087, maskMove659), (EN.Certificate.SharedKeys.v23754,
       maskMove1460)]⟩,
     ⟨(blockIndex 155), (blockIndex 189), mark155, mark189, template441, [
       (EN.Certificate.SharedKeys.v20090, maskMove659), (EN.Certificate.SharedKeys.v23757,
       maskMove1460)]⟩,
     ⟨(blockIndex 155), (blockIndex 190), mark155, mark190, template442, [
       (EN.Certificate.SharedKeys.v22736, maskMove670), (EN.Certificate.SharedKeys.v32157,
       maskMove1473)]⟩,
     ⟨(blockIndex 155), (blockIndex 191), mark155, mark191, template442, [
       (EN.Certificate.SharedKeys.v22733, maskMove670), (EN.Certificate.SharedKeys.v32174,
       maskMove1473)]⟩,
     ⟨(blockIndex 155), (blockIndex 192), mark155, mark192, template442, [
       (EN.Certificate.SharedKeys.v22737, maskMove670), (EN.Certificate.SharedKeys.v32175,
       maskMove1473)]⟩,
     ⟨(blockIndex 155), (blockIndex 193), mark155, mark193, template442, [
       (EN.Certificate.SharedKeys.v22712, maskMove670), (EN.Certificate.SharedKeys.v32166,
       maskMove1473)]⟩,
     ⟨(blockIndex 155), (blockIndex 194), mark155, mark194, template442, [
       (EN.Certificate.SharedKeys.v22734, maskMove670), (EN.Certificate.SharedKeys.v32176,
       maskMove1473)]⟩,
     ⟨(blockIndex 155), (blockIndex 195), mark155, mark195, template442, [
       (EN.Certificate.SharedKeys.v22738, maskMove670), (EN.Certificate.SharedKeys.v32177,
       maskMove1473)]⟩,
     ⟨(blockIndex 155), (blockIndex 196), mark155, mark196, template442, [
       (EN.Certificate.SharedKeys.v22735, maskMove670), (EN.Certificate.SharedKeys.v32180,
       maskMove1473)]⟩,
     ⟨(blockIndex 155), (blockIndex 197), mark155, mark197, template442, [
       (EN.Certificate.SharedKeys.v22720, maskMove670), (EN.Certificate.SharedKeys.v32178,
       maskMove1473)]⟩,
     ⟨(blockIndex 155), (blockIndex 198), mark155, mark198, template443, [
       (EN.Certificate.SharedKeys.v26570, maskMove672), (EN.Certificate.SharedKeys.v32268,
       maskMove1476)]⟩,
     ⟨(blockIndex 155), (blockIndex 199), mark155, mark199, template443, [
       (EN.Certificate.SharedKeys.v26576, maskMove672), (EN.Certificate.SharedKeys.v32295,
       maskMove1476)]⟩,
     ⟨(blockIndex 155), (blockIndex 200), mark155, mark200, template443, [
       (EN.Certificate.SharedKeys.v26578, maskMove672), (EN.Certificate.SharedKeys.v32296,
       maskMove1476)]⟩,
     ⟨(blockIndex 155), (blockIndex 201), mark155, mark201, template443, [
       (EN.Certificate.SharedKeys.v26546, maskMove672), (EN.Certificate.SharedKeys.v32287,
       maskMove1476)]⟩,
     ⟨(blockIndex 155), (blockIndex 202), mark155, mark202, template443, [
       (EN.Certificate.SharedKeys.v26577, maskMove672), (EN.Certificate.SharedKeys.v32278,
       maskMove1476)]⟩,
     ⟨(blockIndex 155), (blockIndex 203), mark155, mark203, template443, [
       (EN.Certificate.SharedKeys.v26579, maskMove672), (EN.Certificate.SharedKeys.v32297,
       maskMove1476)]⟩,
     ⟨(blockIndex 155), (blockIndex 204), mark155, mark204, template443, [
       (EN.Certificate.SharedKeys.v26580, maskMove672), (EN.Certificate.SharedKeys.v32298,
       maskMove1476)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives18272
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives18304


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0011

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0013

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0014

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 155), (blockIndex 205), mark155, mark205, template443, [
      (EN.Certificate.SharedKeys.v26581, maskMove672), (EN.Certificate.SharedKeys.v32301,
      maskMove1476)]⟩,
     ⟨(blockIndex 155), (blockIndex 206), mark155, mark206, template443, [
       (EN.Certificate.SharedKeys.v26555, maskMove672), (EN.Certificate.SharedKeys.v32299,
       maskMove1476)]⟩,
     ⟨(blockIndex 155), (blockIndex 207), mark155, mark207, template444, [
       (EN.Certificate.SharedKeys.v26628, maskMove680), (EN.Certificate.SharedKeys.v32644,
       maskMove1484)]⟩,
     ⟨(blockIndex 155), (blockIndex 208), mark155, mark208, template444, [
       (EN.Certificate.SharedKeys.v26646, maskMove680), (EN.Certificate.SharedKeys.v32663,
       maskMove1484)]⟩,
     ⟨(blockIndex 155), (blockIndex 209), mark155, mark209, template444, [
       (EN.Certificate.SharedKeys.v26647, maskMove680), (EN.Certificate.SharedKeys.v32664,
       maskMove1484)]⟩,
     ⟨(blockIndex 155), (blockIndex 210), mark155, mark210, template444, [
       (EN.Certificate.SharedKeys.v26604, maskMove680), (EN.Certificate.SharedKeys.v32654,
       maskMove1484)]⟩,
     ⟨(blockIndex 155), (blockIndex 211), mark155, mark211, template444, [
       (EN.Certificate.SharedKeys.v26634, maskMove680), (EN.Certificate.SharedKeys.v32666,
       maskMove1484)]⟩,
     ⟨(blockIndex 155), (blockIndex 212), mark155, mark212, template444, [
       (EN.Certificate.SharedKeys.v26643, maskMove680), (EN.Certificate.SharedKeys.v32667,
       maskMove1484)]⟩,
     ⟨(blockIndex 155), (blockIndex 213), mark155, mark213, template444, [
       (EN.Certificate.SharedKeys.v26639, maskMove680), (EN.Certificate.SharedKeys.v32665,
       maskMove1484)]⟩,
     ⟨(blockIndex 155), (blockIndex 214), mark155, mark214, template444, [
       (EN.Certificate.SharedKeys.v26648, maskMove680), (EN.Certificate.SharedKeys.v32670,
       maskMove1484)]⟩,
     ⟨(blockIndex 155), (blockIndex 215), mark155, mark215, template444, [
       (EN.Certificate.SharedKeys.v26613, maskMove680), (EN.Certificate.SharedKeys.v32668,
       maskMove1484)]⟩,
     ⟨(blockIndex 155), (blockIndex 216), mark155, mark216, template445, [
       (EN.Certificate.SharedKeys.v28193, maskMove682), (EN.Certificate.SharedKeys.v32777,
       maskMove1487)]⟩,
     ⟨(blockIndex 155), (blockIndex 217), mark155, mark217, template445, [
       (EN.Certificate.SharedKeys.v28220, maskMove682), (EN.Certificate.SharedKeys.v32807,
       maskMove1487)]⟩,
     ⟨(blockIndex 155), (blockIndex 218), mark155, mark218, template445, [
       (EN.Certificate.SharedKeys.v28221, maskMove682), (EN.Certificate.SharedKeys.v32808,
       maskMove1487)]⟩,
     ⟨(blockIndex 155), (blockIndex 219), mark155, mark219, template445, [
       (EN.Certificate.SharedKeys.v28203, maskMove682), (EN.Certificate.SharedKeys.v32798,
       maskMove1487)]⟩,
     ⟨(blockIndex 155), (blockIndex 220), mark155, mark220, template445, [
       (EN.Certificate.SharedKeys.v28212, maskMove682), (EN.Certificate.SharedKeys.v32788,
       maskMove1487)]⟩,
     ⟨(blockIndex 155), (blockIndex 221), mark155, mark221, template445, [
       (EN.Certificate.SharedKeys.v28223, maskMove682), (EN.Certificate.SharedKeys.v32810,
       maskMove1487)]⟩,
     ⟨(blockIndex 155), (blockIndex 222), mark155, mark222, template445, [
       (EN.Certificate.SharedKeys.v28224, maskMove682), (EN.Certificate.SharedKeys.v32811,
       maskMove1487)]⟩,
     ⟨(blockIndex 155), (blockIndex 223), mark155, mark223, template445, [
       (EN.Certificate.SharedKeys.v28222, maskMove682), (EN.Certificate.SharedKeys.v32809,
       maskMove1487)]⟩,
     ⟨(blockIndex 155), (blockIndex 224), mark155, mark224, template445, [
       (EN.Certificate.SharedKeys.v28227, maskMove682), (EN.Certificate.SharedKeys.v32814,
       maskMove1487)]⟩,
     ⟨(blockIndex 155), (blockIndex 225), mark155, mark225, template445, [
       (EN.Certificate.SharedKeys.v28225, maskMove682), (EN.Certificate.SharedKeys.v32812,
       maskMove1487)]⟩,
     ⟨(blockIndex 155), (blockIndex 226), mark155, mark226, template454, [
       (EN.Certificate.SharedKeys.v22749, maskMove705), (EN.Certificate.SharedKeys.v32158,
       maskMove1509)]⟩,
     ⟨(blockIndex 155), (blockIndex 227), mark155, mark227, template454, [
       (EN.Certificate.SharedKeys.v22751, maskMove705), (EN.Certificate.SharedKeys.v32182,
       maskMove1509)]⟩,
     ⟨(blockIndex 155), (blockIndex 228), mark155, mark228, template454, [
       (EN.Certificate.SharedKeys.v22737, maskMove705), (EN.Certificate.SharedKeys.v32175,
       maskMove1509)]⟩,
     ⟨(blockIndex 155), (blockIndex 229), mark155, mark229, template454, [
       (EN.Certificate.SharedKeys.v22716, maskMove705), (EN.Certificate.SharedKeys.v32167,
       maskMove1509)]⟩,
     ⟨(blockIndex 155), (blockIndex 230), mark155, mark230, template454, [
       (EN.Certificate.SharedKeys.v22752, maskMove705), (EN.Certificate.SharedKeys.v32184,
       maskMove1509)]⟩,
     ⟨(blockIndex 155), (blockIndex 231), mark155, mark231, template454, [
       (EN.Certificate.SharedKeys.v22742, maskMove705), (EN.Certificate.SharedKeys.v32183,
       maskMove1509)]⟩,
     ⟨(blockIndex 155), (blockIndex 232), mark155, mark232, template454, [
       (EN.Certificate.SharedKeys.v22746, maskMove705), (EN.Certificate.SharedKeys.v32187,
       maskMove1509)]⟩,
     ⟨(blockIndex 155), (blockIndex 233), mark155, mark233, template454, [
       (EN.Certificate.SharedKeys.v22724, maskMove705), (EN.Certificate.SharedKeys.v32185,
       maskMove1509)]⟩,
     ⟨(blockIndex 155), (blockIndex 234), mark155, mark234, template455, [
       (EN.Certificate.SharedKeys.v26572, maskMove707), (EN.Certificate.SharedKeys.v32269,
       maskMove1511)]⟩,
     ⟨(blockIndex 155), (blockIndex 235), mark155, mark235, template455, [
       (EN.Certificate.SharedKeys.v26587, maskMove707), (EN.Certificate.SharedKeys.v32303,
       maskMove1511)]⟩,
     ⟨(blockIndex 155), (blockIndex 236), mark155, mark236, template455, [
       (EN.Certificate.SharedKeys.v26578, maskMove707), (EN.Certificate.SharedKeys.v32296,
       maskMove1511)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives18304
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives18336


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0011

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0012

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0013

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0014

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 155), (blockIndex 237), mark155, mark237, template455, [
      (EN.Certificate.SharedKeys.v26548, maskMove707), (EN.Certificate.SharedKeys.v32288,
      maskMove1511)]⟩,
     ⟨(blockIndex 155), (blockIndex 238), mark155, mark238, template455, [
       (EN.Certificate.SharedKeys.v26583, maskMove707), (EN.Certificate.SharedKeys.v32279,
       maskMove1511)]⟩,
     ⟨(blockIndex 155), (blockIndex 239), mark155, mark239, template455, [
       (EN.Certificate.SharedKeys.v26589, maskMove707), (EN.Certificate.SharedKeys.v32305,
       maskMove1511)]⟩,
     ⟨(blockIndex 155), (blockIndex 240), mark155, mark240, template455, [
       (EN.Certificate.SharedKeys.v26588, maskMove707), (EN.Certificate.SharedKeys.v32304,
       maskMove1511)]⟩,
     ⟨(blockIndex 155), (blockIndex 241), mark155, mark241, template455, [
       (EN.Certificate.SharedKeys.v26590, maskMove707), (EN.Certificate.SharedKeys.v32308,
       maskMove1511)]⟩,
     ⟨(blockIndex 155), (blockIndex 242), mark155, mark242, template455, [
       (EN.Certificate.SharedKeys.v26557, maskMove707), (EN.Certificate.SharedKeys.v32306,
       maskMove1511)]⟩,
     ⟨(blockIndex 155), (blockIndex 243), mark155, mark243, template456, [
       (EN.Certificate.SharedKeys.v26629, maskMove715), (EN.Certificate.SharedKeys.v32645,
       maskMove1518)]⟩,
     ⟨(blockIndex 155), (blockIndex 244), mark155, mark244, template456, [
       (EN.Certificate.SharedKeys.v26649, maskMove715), (EN.Certificate.SharedKeys.v32672,
       maskMove1518)]⟩,
     ⟨(blockIndex 155), (blockIndex 245), mark155, mark245, template456, [
       (EN.Certificate.SharedKeys.v26647, maskMove715), (EN.Certificate.SharedKeys.v32664,
       maskMove1518)]⟩,
     ⟨(blockIndex 155), (blockIndex 246), mark155, mark246, template456, [
       (EN.Certificate.SharedKeys.v26605, maskMove715), (EN.Certificate.SharedKeys.v32655,
       maskMove1518)]⟩,
     ⟨(blockIndex 155), (blockIndex 247), mark155, mark247, template456, [
       (EN.Certificate.SharedKeys.v26644, maskMove715), (EN.Certificate.SharedKeys.v32675,
       maskMove1518)]⟩,
     ⟨(blockIndex 155), (blockIndex 248), mark155, mark248, template456, [
       (EN.Certificate.SharedKeys.v26635, maskMove715), (EN.Certificate.SharedKeys.v32674,
       maskMove1518)]⟩,
     ⟨(blockIndex 155), (blockIndex 249), mark155, mark249, template456, [
       (EN.Certificate.SharedKeys.v26640, maskMove715), (EN.Certificate.SharedKeys.v32673,
       maskMove1518)]⟩,
     ⟨(blockIndex 155), (blockIndex 250), mark155, mark250, template456, [
       (EN.Certificate.SharedKeys.v26650, maskMove715), (EN.Certificate.SharedKeys.v32678,
       maskMove1518)]⟩,
     ⟨(blockIndex 155), (blockIndex 251), mark155, mark251, template456, [
       (EN.Certificate.SharedKeys.v26614, maskMove715), (EN.Certificate.SharedKeys.v32676,
       maskMove1518)]⟩,
     ⟨(blockIndex 155), (blockIndex 252), mark155, mark252, template457, [
       (EN.Certificate.SharedKeys.v28194, maskMove717), (EN.Certificate.SharedKeys.v32778,
       maskMove1520)]⟩,
     ⟨(blockIndex 155), (blockIndex 253), mark155, mark253, template457, [
       (EN.Certificate.SharedKeys.v28228, maskMove717), (EN.Certificate.SharedKeys.v32816,
       maskMove1520)]⟩,
     ⟨(blockIndex 155), (blockIndex 254), mark155, mark254, template457, [
       (EN.Certificate.SharedKeys.v28221, maskMove717), (EN.Certificate.SharedKeys.v32808,
       maskMove1520)]⟩,
     ⟨(blockIndex 155), (blockIndex 255), mark155, mark255, template457, [
       (EN.Certificate.SharedKeys.v28204, maskMove717), (EN.Certificate.SharedKeys.v32799,
       maskMove1520)]⟩,
     ⟨(blockIndex 155), (blockIndex 256), mark155, mark256, template457, [
       (EN.Certificate.SharedKeys.v28213, maskMove717), (EN.Certificate.SharedKeys.v32789,
       maskMove1520)]⟩,
     ⟨(blockIndex 155), (blockIndex 257), mark155, mark257, template457, [
       (EN.Certificate.SharedKeys.v28231, maskMove717), (EN.Certificate.SharedKeys.v32819,
       maskMove1520)]⟩,
     ⟨(blockIndex 155), (blockIndex 258), mark155, mark258, template457, [
       (EN.Certificate.SharedKeys.v28230, maskMove717), (EN.Certificate.SharedKeys.v32818,
       maskMove1520)]⟩,
     ⟨(blockIndex 155), (blockIndex 259), mark155, mark259, template457, [
       (EN.Certificate.SharedKeys.v28229, maskMove717), (EN.Certificate.SharedKeys.v32817,
       maskMove1520)]⟩,
     ⟨(blockIndex 155), (blockIndex 260), mark155, mark260, template457, [
       (EN.Certificate.SharedKeys.v28234, maskMove717), (EN.Certificate.SharedKeys.v32822,
       maskMove1520)]⟩,
     ⟨(blockIndex 155), (blockIndex 261), mark155, mark261, template457, [
       (EN.Certificate.SharedKeys.v28232, maskMove717), (EN.Certificate.SharedKeys.v32820,
       maskMove1520)]⟩,
     ⟨(blockIndex 155), (blockIndex 262), mark155, mark262, template446, [
       (EN.Certificate.SharedKeys.v30509, maskMove749), (EN.Certificate.SharedKeys.v35276,
       maskMove1548)]⟩,
     ⟨(blockIndex 155), (blockIndex 263), mark155, mark263, template446, [
       (EN.Certificate.SharedKeys.v30503, maskMove749), (EN.Certificate.SharedKeys.v35283,
       maskMove1548)]⟩,
     ⟨(blockIndex 155), (blockIndex 264), mark155, mark264, template446, [
       (EN.Certificate.SharedKeys.v30506, maskMove749), (EN.Certificate.SharedKeys.v35284,
       maskMove1548)]⟩,
     ⟨(blockIndex 155), (blockIndex 265), mark155, mark265, template446, [
       (EN.Certificate.SharedKeys.v30488, maskMove749), (EN.Certificate.SharedKeys.v35280,
       maskMove1548)]⟩,
     ⟨(blockIndex 155), (blockIndex 266), mark155, mark266, template446, [
       (EN.Certificate.SharedKeys.v30504, maskMove749), (EN.Certificate.SharedKeys.v35285,
       maskMove1548)]⟩,
     ⟨(blockIndex 155), (blockIndex 267), mark155, mark267, template446, [
       (EN.Certificate.SharedKeys.v30507, maskMove749), (EN.Certificate.SharedKeys.v35286,
       maskMove1548)]⟩,
     ⟨(blockIndex 155), (blockIndex 268), mark155, mark268, template446, [
       (EN.Certificate.SharedKeys.v30505, maskMove749), (EN.Certificate.SharedKeys.v35269,
       maskMove1548)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives18336
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives18368


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0012

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0013

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0014

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 155), (blockIndex 269), mark155, mark269, template446, [
      (EN.Certificate.SharedKeys.v30508, maskMove749), (EN.Certificate.SharedKeys.v35270,
      maskMove1549)]⟩,
     ⟨(blockIndex 155), (blockIndex 270), mark155, mark270, template446, [
       (EN.Certificate.SharedKeys.v30494, maskMove749), (EN.Certificate.SharedKeys.v35255,
       maskMove1548)]⟩,
     ⟨(blockIndex 155), (blockIndex 271), mark155, mark271, template447, [
       (EN.Certificate.SharedKeys.v34873, maskMove753), (EN.Certificate.SharedKeys.v35327,
       maskMove1553)]⟩,
     ⟨(blockIndex 155), (blockIndex 272), mark155, mark272, template447, [
       (EN.Certificate.SharedKeys.v34884, maskMove753), (EN.Certificate.SharedKeys.v35334,
       maskMove1553)]⟩,
     ⟨(blockIndex 155), (blockIndex 273), mark155, mark273, template447, [
       (EN.Certificate.SharedKeys.v34885, maskMove753), (EN.Certificate.SharedKeys.v35335,
       maskMove1553)]⟩,
     ⟨(blockIndex 155), (blockIndex 274), mark155, mark274, template447, [
       (EN.Certificate.SharedKeys.v34879, maskMove753), (EN.Certificate.SharedKeys.v35331,
       maskMove1553)]⟩,
     ⟨(blockIndex 155), (blockIndex 275), mark155, mark275, template447, [
       (EN.Certificate.SharedKeys.v34866, maskMove753), (EN.Certificate.SharedKeys.v35298,
       maskMove1553)]⟩,
     ⟨(blockIndex 155), (blockIndex 276), mark155, mark276, template447, [
       (EN.Certificate.SharedKeys.v34889, maskMove753), (EN.Certificate.SharedKeys.v35336,
       maskMove1553)]⟩,
     ⟨(blockIndex 155), (blockIndex 277), mark155, mark277, template447, [
       (EN.Certificate.SharedKeys.v34890, maskMove753), (EN.Certificate.SharedKeys.v35337,
       maskMove1553)]⟩,
     ⟨(blockIndex 155), (blockIndex 278), mark155, mark278, template447, [
       (EN.Certificate.SharedKeys.v34887, maskMove753), (EN.Certificate.SharedKeys.v35320,
       maskMove1553)]⟩,
     ⟨(blockIndex 155), (blockIndex 279), mark155, mark279, template447, [
       (EN.Certificate.SharedKeys.v34888, maskMove753), (EN.Certificate.SharedKeys.v35321,
       maskMove1554)]⟩,
     ⟨(blockIndex 155), (blockIndex 280), mark155, mark280, template447, [
       (EN.Certificate.SharedKeys.v34886, maskMove753), (EN.Certificate.SharedKeys.v35306,
       maskMove1553)]⟩,
     ⟨(blockIndex 155), (blockIndex 281), mark155, mark281, template448, [
       (EN.Certificate.SharedKeys.v35140, maskMove766), (EN.Certificate.SharedKeys.v35378,
       maskMove1568)]⟩,
     ⟨(blockIndex 155), (blockIndex 282), mark155, mark282, template448, [
       (EN.Certificate.SharedKeys.v35152, maskMove766), (EN.Certificate.SharedKeys.v35385,
       maskMove1568)]⟩,
     ⟨(blockIndex 155), (blockIndex 283), mark155, mark283, template448, [
       (EN.Certificate.SharedKeys.v35153, maskMove766), (EN.Certificate.SharedKeys.v35386,
       maskMove1568)]⟩,
     ⟨(blockIndex 155), (blockIndex 284), mark155, mark284, template448, [
       (EN.Certificate.SharedKeys.v35147, maskMove766), (EN.Certificate.SharedKeys.v35382,
       maskMove1568)]⟩,
     ⟨(blockIndex 155), (blockIndex 285), mark155, mark285, template448, [
       (EN.Certificate.SharedKeys.v35156, maskMove766), (EN.Certificate.SharedKeys.v35387,
       maskMove1568)]⟩,
     ⟨(blockIndex 155), (blockIndex 286), mark155, mark286, template448, [
       (EN.Certificate.SharedKeys.v35157, maskMove766), (EN.Certificate.SharedKeys.v35388,
       maskMove1568)]⟩,
     ⟨(blockIndex 155), (blockIndex 287), mark155, mark287, template448, [
       (EN.Certificate.SharedKeys.v35143, maskMove768), (EN.Certificate.SharedKeys.v35349,
       maskMove1568)]⟩,
     ⟨(blockIndex 155), (blockIndex 288), mark155, mark288, template448, [
       (EN.Certificate.SharedKeys.v35154, maskMove766), (EN.Certificate.SharedKeys.v35371,
       maskMove1568)]⟩,
     ⟨(blockIndex 155), (blockIndex 289), mark155, mark289, template448, [
       (EN.Certificate.SharedKeys.v35155, maskMove766), (EN.Certificate.SharedKeys.v35372,
       maskMove1569)]⟩,
     ⟨(blockIndex 155), (blockIndex 290), mark155, mark290, template448, [
       (EN.Certificate.SharedKeys.v35149, maskMove768), (EN.Certificate.SharedKeys.v35357,
       maskMove1568)]⟩,
     ⟨(blockIndex 155), (blockIndex 291), mark155, mark291, template449, [
       (EN.Certificate.SharedKeys.v35171, maskMove772), (EN.Certificate.SharedKeys.v35439,
       maskMove1576)]⟩,
     ⟨(blockIndex 155), (blockIndex 292), mark155, mark292, template449, [
       (EN.Certificate.SharedKeys.v35183, maskMove772), (EN.Certificate.SharedKeys.v35446,
       maskMove1576)]⟩,
     ⟨(blockIndex 155), (blockIndex 293), mark155, mark293, template449, [
       (EN.Certificate.SharedKeys.v35184, maskMove772), (EN.Certificate.SharedKeys.v35447,
       maskMove1576)]⟩,
     ⟨(blockIndex 155), (blockIndex 294), mark155, mark294, template449, [
       (EN.Certificate.SharedKeys.v35178, maskMove772), (EN.Certificate.SharedKeys.v35443,
       maskMove1576)]⟩,
     ⟨(blockIndex 155), (blockIndex 295), mark155, mark295, template449, [
       (EN.Certificate.SharedKeys.v35166, maskMove772), (EN.Certificate.SharedKeys.v35401,
       maskMove1576)]⟩,
     ⟨(blockIndex 155), (blockIndex 296), mark155, mark296, template449, [
       (EN.Certificate.SharedKeys.v35187, maskMove772), (EN.Certificate.SharedKeys.v35448,
       maskMove1576)]⟩,
     ⟨(blockIndex 155), (blockIndex 297), mark155, mark297, template449, [
       (EN.Certificate.SharedKeys.v35188, maskMove772), (EN.Certificate.SharedKeys.v35449,
       maskMove1576)]⟩,
     ⟨(blockIndex 155), (blockIndex 298), mark155, mark298, template449, [
       (EN.Certificate.SharedKeys.v35174, maskMove774), (EN.Certificate.SharedKeys.v35410,
       maskMove1576)]⟩,
     ⟨(blockIndex 155), (blockIndex 299), mark155, mark299, template449, [
       (EN.Certificate.SharedKeys.v35185, maskMove772), (EN.Certificate.SharedKeys.v35432,
       maskMove1576)]⟩,
     ⟨(blockIndex 155), (blockIndex 300), mark155, mark300, template449, [
       (EN.Certificate.SharedKeys.v35186, maskMove772), (EN.Certificate.SharedKeys.v35433,
       maskMove1577)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives18368
end
end
end

section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives18400


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0012

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0013

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0014

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 155), (blockIndex 301), mark155, mark301, template449, [
      (EN.Certificate.SharedKeys.v35180, maskMove774), (EN.Certificate.SharedKeys.v35418,
      maskMove1576)]⟩,
     ⟨(blockIndex 158), (blockIndex 158), mark158, mark158, template424, [
       (EN.Certificate.SharedKeys.v01622, maskMove0)]⟩,
     ⟨(blockIndex 158), (blockIndex 159), mark158, mark159, template425, [
       (EN.Certificate.SharedKeys.v07132, maskMove44)]⟩,
     ⟨(blockIndex 158), (blockIndex 160), mark158, mark160, template424, [
       (EN.Certificate.SharedKeys.v01638, maskMove0)]⟩,
     ⟨(blockIndex 158), (blockIndex 161), mark158, mark161, template425, [
       (EN.Certificate.SharedKeys.v07146, maskMove44)]⟩,
     ⟨(blockIndex 158), (blockIndex 164), mark158, mark164, template425, [
       (EN.Certificate.SharedKeys.v07152, maskMove44)]⟩,
     ⟨(blockIndex 158), (blockIndex 165), mark158, mark165, template426, [
       (EN.Certificate.SharedKeys.v07305, maskMove46)]⟩,
     ⟨(blockIndex 158), (blockIndex 166), mark158, mark166, template426, [
       (EN.Certificate.SharedKeys.v07340, maskMove46)]⟩,
     ⟨(blockIndex 158), (blockIndex 168), mark158, mark168, template426, [
       (EN.Certificate.SharedKeys.v07328, maskMove46)]⟩,
     ⟨(blockIndex 158), (blockIndex 169), mark158, mark169, template426, [
       (EN.Certificate.SharedKeys.v07333, maskMove47)]⟩,
     ⟨(blockIndex 158), (blockIndex 170), mark158, mark170, template426, [
       (EN.Certificate.SharedKeys.v07347, maskMove46)]⟩,
     ⟨(blockIndex 158), (blockIndex 172), mark158, mark172, template426, [
       (EN.Certificate.SharedKeys.v07353, maskMove46)]⟩,
     ⟨(blockIndex 158), (blockIndex 173), mark158, mark173, template427, [
       (EN.Certificate.SharedKeys.v07633, maskMove50)]⟩,
     ⟨(blockIndex 158), (blockIndex 174), mark158, mark174, template427, [
       (EN.Certificate.SharedKeys.v07657, maskMove50)]⟩,
     ⟨(blockIndex 158), (blockIndex 176), mark158, mark176, template427, [
       (EN.Certificate.SharedKeys.v07650, maskMove50)]⟩,
     ⟨(blockIndex 158), (blockIndex 177), mark158, mark177, template427, [
       (EN.Certificate.SharedKeys.v07668, maskMove50)]⟩,
     ⟨(blockIndex 158), (blockIndex 179), mark158, mark179, template427, [
       (EN.Certificate.SharedKeys.v07663, maskMove50)]⟩,
     ⟨(blockIndex 158), (blockIndex 180), mark158, mark180, template427, [
       (EN.Certificate.SharedKeys.v07674, maskMove50)]⟩,
     ⟨(blockIndex 158), (blockIndex 181), mark158, mark181, template428, [
       (EN.Certificate.SharedKeys.v07881, maskMove54)]⟩,
     ⟨(blockIndex 158), (blockIndex 182), mark158, mark182, template428, [
       (EN.Certificate.SharedKeys.v07958, maskMove54)]⟩,
     ⟨(blockIndex 158), (blockIndex 184), mark158, mark184, template428, [
       (EN.Certificate.SharedKeys.v07951, maskMove54)]⟩,
     ⟨(blockIndex 158), (blockIndex 185), mark158, mark185, template428, [
       (EN.Certificate.SharedKeys.v07919, maskMove54)]⟩,
     ⟨(blockIndex 158), (blockIndex 186), mark158, mark186, template428, [
       (EN.Certificate.SharedKeys.v07971, maskMove54)]⟩,
     ⟨(blockIndex 158), (blockIndex 188), mark158, mark188, template428, [
       (EN.Certificate.SharedKeys.v07964, maskMove54)]⟩,
     ⟨(blockIndex 158), (blockIndex 189), mark158, mark189, template428, [
       (EN.Certificate.SharedKeys.v07977, maskMove54)]⟩,
     ⟨(blockIndex 158), (blockIndex 190), mark158, mark190, template429, [
       (EN.Certificate.SharedKeys.v09815, maskMove56)]⟩,
     ⟨(blockIndex 158), (blockIndex 191), mark158, mark191, template429, [
       (EN.Certificate.SharedKeys.v09864, maskMove56)]⟩,
     ⟨(blockIndex 158), (blockIndex 192), mark158, mark192, template429, [
       (EN.Certificate.SharedKeys.v09913, maskMove56)]⟩,
     ⟨(blockIndex 158), (blockIndex 193), mark158, mark193, template429, [
       (EN.Certificate.SharedKeys.v09906, maskMove56)]⟩,
     ⟨(blockIndex 158), (blockIndex 194), mark158, mark194, template429, [
       (EN.Certificate.SharedKeys.v09920, maskMove56)]⟩,
     ⟨(blockIndex 158), (blockIndex 195), mark158, mark195, template429, [
       (EN.Certificate.SharedKeys.v09927, maskMove56)]⟩,
     ⟨(blockIndex 158), (blockIndex 196), mark158, mark196, template429, [
       (EN.Certificate.SharedKeys.v09934, maskMove56)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives18400
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives18432


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0013

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 158), (blockIndex 197), mark158, mark197, template429, [
      (EN.Certificate.SharedKeys.v09941, maskMove56)]⟩,
     ⟨(blockIndex 158), (blockIndex 198), mark158, mark198, template430, [
       (EN.Certificate.SharedKeys.v10072, maskMove57)]⟩,
     ⟨(blockIndex 158), (blockIndex 199), mark158, mark199, template430, [
       (EN.Certificate.SharedKeys.v10119, maskMove57)]⟩,
     ⟨(blockIndex 158), (blockIndex 200), mark158, mark200, template430, [
       (EN.Certificate.SharedKeys.v10146, maskMove58)]⟩,
     ⟨(blockIndex 158), (blockIndex 201), mark158, mark201, template430, [
       (EN.Certificate.SharedKeys.v10140, maskMove57)]⟩,
     ⟨(blockIndex 158), (blockIndex 202), mark158, mark202, template430, [
       (EN.Certificate.SharedKeys.v10078, maskMove58)]⟩,
     ⟨(blockIndex 158), (blockIndex 203), mark158, mark203, template430, [
       (EN.Certificate.SharedKeys.v10152, maskMove57)]⟩,
     ⟨(blockIndex 158), (blockIndex 204), mark158, mark204, template430, [
       (EN.Certificate.SharedKeys.v10159, maskMove57)]⟩,
     ⟨(blockIndex 158), (blockIndex 205), mark158, mark205, template430, [
       (EN.Certificate.SharedKeys.v10166, maskMove57)]⟩,
     ⟨(blockIndex 158), (blockIndex 206), mark158, mark206, template430, [
       (EN.Certificate.SharedKeys.v10173, maskMove57)]⟩,
     ⟨(blockIndex 158), (blockIndex 207), mark158, mark207, template431, [
       (EN.Certificate.SharedKeys.v10427, maskMove59)]⟩,
     ⟨(blockIndex 158), (blockIndex 208), mark158, mark208, template431, [
       (EN.Certificate.SharedKeys.v10483, maskMove59)]⟩,
     ⟨(blockIndex 158), (blockIndex 209), mark158, mark209, template431, [
       (EN.Certificate.SharedKeys.v10539, maskMove59)]⟩,
     ⟨(blockIndex 158), (blockIndex 210), mark158, mark210, template431, [
       (EN.Certificate.SharedKeys.v10532, maskMove59)]⟩,
     ⟨(blockIndex 158), (blockIndex 211), mark158, mark211, template431, [
       (EN.Certificate.SharedKeys.v10553, maskMove59)]⟩,
     ⟨(blockIndex 158), (blockIndex 212), mark158, mark212, template431, [
       (EN.Certificate.SharedKeys.v10560, maskMove59)]⟩,
     ⟨(blockIndex 158), (blockIndex 213), mark158, mark213, template431, [
       (EN.Certificate.SharedKeys.v10546, maskMove59)]⟩,
     ⟨(blockIndex 158), (blockIndex 214), mark158, mark214, template431, [
       (EN.Certificate.SharedKeys.v10567, maskMove59)]⟩,
     ⟨(blockIndex 158), (blockIndex 215), mark158, mark215, template431, [
       (EN.Certificate.SharedKeys.v10574, maskMove59)]⟩,
     ⟨(blockIndex 158), (blockIndex 216), mark158, mark216, template432, [
       (EN.Certificate.SharedKeys.v10747, maskMove60)]⟩,
     ⟨(blockIndex 158), (blockIndex 217), mark158, mark217, template432, [
       (EN.Certificate.SharedKeys.v10801, maskMove60)]⟩,
     ⟨(blockIndex 158), (blockIndex 218), mark158, mark218, template432, [
       (EN.Certificate.SharedKeys.v10833, maskMove61)]⟩,
     ⟨(blockIndex 158), (blockIndex 219), mark158, mark219, template432, [
       (EN.Certificate.SharedKeys.v10827, maskMove60)]⟩,
     ⟨(blockIndex 158), (blockIndex 220), mark158, mark220, template432, [
       (EN.Certificate.SharedKeys.v10753, maskMove61)]⟩,
     ⟨(blockIndex 158), (blockIndex 221), mark158, mark221, template432, [
       (EN.Certificate.SharedKeys.v10846, maskMove60)]⟩,
     ⟨(blockIndex 158), (blockIndex 222), mark158, mark222, template432, [
       (EN.Certificate.SharedKeys.v10853, maskMove60)]⟩,
     ⟨(blockIndex 158), (blockIndex 223), mark158, mark223, template432, [
       (EN.Certificate.SharedKeys.v10839, maskMove60)]⟩,
     ⟨(blockIndex 158), (blockIndex 224), mark158, mark224, template432, [
       (EN.Certificate.SharedKeys.v10860, maskMove60)]⟩,
     ⟨(blockIndex 158), (blockIndex 225), mark158, mark225, template432, [
       (EN.Certificate.SharedKeys.v10867, maskMove60)]⟩,
     ⟨(blockIndex 158), (blockIndex 262), mark158, mark262, template433, [
       (EN.Certificate.SharedKeys.v11090, maskMove68)]⟩,
     ⟨(blockIndex 158), (blockIndex 263), mark158, mark263, template433, [
       (EN.Certificate.SharedKeys.v11129, maskMove68)]⟩,
     ⟨(blockIndex 158), (blockIndex 265), mark158, mark265, template433, [
       (EN.Certificate.SharedKeys.v11171, maskMove68)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives18432
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives18464


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0011

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0013

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 158), (blockIndex 266), mark158, mark266, template433, [
      (EN.Certificate.SharedKeys.v11190, maskMove68)]⟩,
     ⟨(blockIndex 158), (blockIndex 268), mark158, mark268, template433, [
       (EN.Certificate.SharedKeys.v11177, maskMove68)]⟩,
     ⟨(blockIndex 158), (blockIndex 270), mark158, mark270, template433, [
       (EN.Certificate.SharedKeys.v11184, maskMove68)]⟩,
     ⟨(blockIndex 158), (blockIndex 271), mark158, mark271, template434, [
       (EN.Certificate.SharedKeys.v11315, maskMove70)]⟩,
     ⟨(blockIndex 158), (blockIndex 272), mark158, mark272, template434, [
       (EN.Certificate.SharedKeys.v11354, maskMove70)]⟩,
     ⟨(blockIndex 158), (blockIndex 274), mark158, mark274, template434, [
       (EN.Certificate.SharedKeys.v11396, maskMove70)]⟩,
     ⟨(blockIndex 158), (blockIndex 275), mark158, mark275, template434, [
       (EN.Certificate.SharedKeys.v11276, maskMove70)]⟩,
     ⟨(blockIndex 158), (blockIndex 276), mark158, mark276, template434, [
       (EN.Certificate.SharedKeys.v11415, maskMove70)]⟩,
     ⟨(blockIndex 158), (blockIndex 278), mark158, mark278, template434, [
       (EN.Certificate.SharedKeys.v11402, maskMove70)]⟩,
     ⟨(blockIndex 158), (blockIndex 280), mark158, mark280, template434, [
       (EN.Certificate.SharedKeys.v11409, maskMove70)]⟩,
     ⟨(blockIndex 158), (blockIndex 281), mark158, mark281, template435, [
       (EN.Certificate.SharedKeys.v11495, maskMove72)]⟩,
     ⟨(blockIndex 158), (blockIndex 282), mark158, mark282, template435, [
       (EN.Certificate.SharedKeys.v11539, maskMove72)]⟩,
     ⟨(blockIndex 158), (blockIndex 284), mark158, mark284, template435, [
       (EN.Certificate.SharedKeys.v11578, maskMove72)]⟩,
     ⟨(blockIndex 158), (blockIndex 285), mark158, mark285, template435, [
       (EN.Certificate.SharedKeys.v11589, maskMove72)]⟩,
     ⟨(blockIndex 158), (blockIndex 287), mark158, mark287, template435, [
       (EN.Certificate.SharedKeys.v11513, maskMove74)]⟩,
     ⟨(blockIndex 158), (blockIndex 288), mark158, mark288, template435, [
       (EN.Certificate.SharedKeys.v11557, maskMove74)]⟩,
     ⟨(blockIndex 158), (blockIndex 290), mark158, mark290, template435, [
       (EN.Certificate.SharedKeys.v11584, maskMove72)]⟩,
     ⟨(blockIndex 158), (blockIndex 291), mark158, mark291, template436, [
       (EN.Certificate.SharedKeys.v11650, maskMove76)]⟩,
     ⟨(blockIndex 158), (blockIndex 292), mark158, mark292, template436, [
       (EN.Certificate.SharedKeys.v11694, maskMove76)]⟩,
     ⟨(blockIndex 158), (blockIndex 294), mark158, mark294, template436, [
       (EN.Certificate.SharedKeys.v11733, maskMove76)]⟩,
     ⟨(blockIndex 158), (blockIndex 295), mark158, mark295, template436, [
       (EN.Certificate.SharedKeys.v11625, maskMove76)]⟩,
     ⟨(blockIndex 158), (blockIndex 296), mark158, mark296, template436, [
       (EN.Certificate.SharedKeys.v11744, maskMove76)]⟩,
     ⟨(blockIndex 158), (blockIndex 298), mark158, mark298, template436, [
       (EN.Certificate.SharedKeys.v11668, maskMove78)]⟩,
     ⟨(blockIndex 158), (blockIndex 299), mark158, mark299, template436, [
       (EN.Certificate.SharedKeys.v11712, maskMove78)]⟩,
     ⟨(blockIndex 158), (blockIndex 301), mark158, mark301, template436, [
       (EN.Certificate.SharedKeys.v11739, maskMove76)]⟩,
     ⟨(blockIndex 159), (blockIndex 159), mark159, mark159, template437, [
       (EN.Certificate.SharedKeys.v17732, maskMove646), (EN.Certificate.SharedKeys.v23507,
       maskMove1444)]⟩,
     ⟨(blockIndex 159), (blockIndex 160), mark159, mark160, template438, [
       (EN.Certificate.SharedKeys.v07146, maskMove44)]⟩,
     ⟨(blockIndex 159), (blockIndex 161), mark159, mark161, template437, [
       (EN.Certificate.SharedKeys.v17736, maskMove646), (EN.Certificate.SharedKeys.v23509,
       maskMove1444)]⟩,
     ⟨(blockIndex 159), (blockIndex 164), mark159, mark164, template437, [
       (EN.Certificate.SharedKeys.v17733, maskMove647), (EN.Certificate.SharedKeys.v23510,
       maskMove1445)]⟩,
     ⟨(blockIndex 159), (blockIndex 165), mark159, mark165, template439, [
       (EN.Certificate.SharedKeys.v19407, maskMove648), (EN.Certificate.SharedKeys.v23548,
       maskMove1446)]⟩,
     ⟨(blockIndex 159), (blockIndex 166), mark159, mark166, template439, [
       (EN.Certificate.SharedKeys.v19408, maskMove648), (EN.Certificate.SharedKeys.v23555,
       maskMove1446)]⟩,
     ⟨(blockIndex 159), (blockIndex 168), mark159, mark168, template439, [
       (EN.Certificate.SharedKeys.v19404, maskMove648), (EN.Certificate.SharedKeys.v23553,
       maskMove1446)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives18464
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives18496


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0011

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0013

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 159), (blockIndex 169), mark159, mark169, template439, [
      (EN.Certificate.SharedKeys.v19409, maskMove648), (EN.Certificate.SharedKeys.v23554,
      maskMove1446)]⟩,
     ⟨(blockIndex 159), (blockIndex 170), mark159, mark170, template439, [
       (EN.Certificate.SharedKeys.v19410, maskMove648), (EN.Certificate.SharedKeys.v23556,
       maskMove1446)]⟩,
     ⟨(blockIndex 159), (blockIndex 172), mark159, mark172, template439, [
       (EN.Certificate.SharedKeys.v19405, maskMove648), (EN.Certificate.SharedKeys.v23557,
       maskMove1446)]⟩,
     ⟨(blockIndex 159), (blockIndex 173), mark159, mark173, template440, [
       (EN.Certificate.SharedKeys.v19438, maskMove655), (EN.Certificate.SharedKeys.v23667,
       maskMove1454)]⟩,
     ⟨(blockIndex 159), (blockIndex 174), mark159, mark174, template440, [
       (EN.Certificate.SharedKeys.v19441, maskMove655), (EN.Certificate.SharedKeys.v23672,
       maskMove1454)]⟩,
     ⟨(blockIndex 159), (blockIndex 176), mark159, mark176, template440, [
       (EN.Certificate.SharedKeys.v19435, maskMove655), (EN.Certificate.SharedKeys.v23671,
       maskMove1454)]⟩,
     ⟨(blockIndex 159), (blockIndex 177), mark159, mark177, template440, [
       (EN.Certificate.SharedKeys.v19439, maskMove655), (EN.Certificate.SharedKeys.v23674,
       maskMove1454)]⟩,
     ⟨(blockIndex 159), (blockIndex 179), mark159, mark179, template440, [
       (EN.Certificate.SharedKeys.v19440, maskMove655), (EN.Certificate.SharedKeys.v23673,
       maskMove1454)]⟩,
     ⟨(blockIndex 159), (blockIndex 180), mark159, mark180, template440, [
       (EN.Certificate.SharedKeys.v19436, maskMove655), (EN.Certificate.SharedKeys.v23675,
       maskMove1454)]⟩,
     ⟨(blockIndex 159), (blockIndex 181), mark159, mark181, template441, [
       (EN.Certificate.SharedKeys.v20065, maskMove659), (EN.Certificate.SharedKeys.v23730,
       maskMove1460)]⟩,
     ⟨(blockIndex 159), (blockIndex 182), mark159, mark182, template441, [
       (EN.Certificate.SharedKeys.v20074, maskMove659), (EN.Certificate.SharedKeys.v23746,
       maskMove1460)]⟩,
     ⟨(blockIndex 159), (blockIndex 184), mark159, mark184, template441, [
       (EN.Certificate.SharedKeys.v20072, maskMove659), (EN.Certificate.SharedKeys.v23745,
       maskMove1460)]⟩,
     ⟨(blockIndex 159), (blockIndex 185), mark159, mark185, template441, [
       (EN.Certificate.SharedKeys.v20073, maskMove659), (EN.Certificate.SharedKeys.v23738,
       maskMove1460)]⟩,
     ⟨(blockIndex 159), (blockIndex 186), mark159, mark186, template441, [
       (EN.Certificate.SharedKeys.v20076, maskMove659), (EN.Certificate.SharedKeys.v23748,
       maskMove1460)]⟩,
     ⟨(blockIndex 159), (blockIndex 188), mark159, mark188, template441, [
       (EN.Certificate.SharedKeys.v20075, maskMove659), (EN.Certificate.SharedKeys.v23747,
       maskMove1460)]⟩,
     ⟨(blockIndex 159), (blockIndex 189), mark159, mark189, template441, [
       (EN.Certificate.SharedKeys.v20077, maskMove659), (EN.Certificate.SharedKeys.v23749,
       maskMove1460)]⟩,
     ⟨(blockIndex 159), (blockIndex 190), mark159, mark190, template442, [
       (EN.Certificate.SharedKeys.v22715, maskMove670), (EN.Certificate.SharedKeys.v32156,
       maskMove1473)]⟩,
     ⟨(blockIndex 159), (blockIndex 191), mark159, mark191, template442, [
       (EN.Certificate.SharedKeys.v22712, maskMove670), (EN.Certificate.SharedKeys.v32166,
       maskMove1473)]⟩,
     ⟨(blockIndex 159), (blockIndex 192), mark159, mark192, template442, [
       (EN.Certificate.SharedKeys.v22716, maskMove670), (EN.Certificate.SharedKeys.v32167,
       maskMove1473)]⟩,
     ⟨(blockIndex 159), (blockIndex 193), mark159, mark193, template442, [
       (EN.Certificate.SharedKeys.v22709, maskMove670), (EN.Certificate.SharedKeys.v32165,
       maskMove1473)]⟩,
     ⟨(blockIndex 159), (blockIndex 194), mark159, mark194, template442, [
       (EN.Certificate.SharedKeys.v22713, maskMove670), (EN.Certificate.SharedKeys.v32168,
       maskMove1473)]⟩,
     ⟨(blockIndex 159), (blockIndex 195), mark159, mark195, template442, [
       (EN.Certificate.SharedKeys.v22717, maskMove670), (EN.Certificate.SharedKeys.v32169,
       maskMove1473)]⟩,
     ⟨(blockIndex 159), (blockIndex 196), mark159, mark196, template442, [
       (EN.Certificate.SharedKeys.v22714, maskMove670), (EN.Certificate.SharedKeys.v32172,
       maskMove1473)]⟩,
     ⟨(blockIndex 159), (blockIndex 197), mark159, mark197, template442, [
       (EN.Certificate.SharedKeys.v22710, maskMove670), (EN.Certificate.SharedKeys.v32170,
       maskMove1473)]⟩,
     ⟨(blockIndex 159), (blockIndex 198), mark159, mark198, template443, [
       (EN.Certificate.SharedKeys.v26545, maskMove672), (EN.Certificate.SharedKeys.v32267,
       maskMove1476)]⟩,
     ⟨(blockIndex 159), (blockIndex 199), mark159, mark199, template443, [
       (EN.Certificate.SharedKeys.v26546, maskMove672), (EN.Certificate.SharedKeys.v32287,
       maskMove1476)]⟩,
     ⟨(blockIndex 159), (blockIndex 200), mark159, mark200, template443, [
       (EN.Certificate.SharedKeys.v26548, maskMove672), (EN.Certificate.SharedKeys.v32288,
       maskMove1476)]⟩,
     ⟨(blockIndex 159), (blockIndex 201), mark159, mark201, template443, [
       (EN.Certificate.SharedKeys.v26542, maskMove672), (EN.Certificate.SharedKeys.v32286,
       maskMove1476)]⟩,
     ⟨(blockIndex 159), (blockIndex 202), mark159, mark202, template443, [
       (EN.Certificate.SharedKeys.v26547, maskMove672), (EN.Certificate.SharedKeys.v32277,
       maskMove1476)]⟩,
     ⟨(blockIndex 159), (blockIndex 203), mark159, mark203, template443, [
       (EN.Certificate.SharedKeys.v26549, maskMove672), (EN.Certificate.SharedKeys.v32289,
       maskMove1476)]⟩,
     ⟨(blockIndex 159), (blockIndex 204), mark159, mark204, template443, [
       (EN.Certificate.SharedKeys.v26550, maskMove672), (EN.Certificate.SharedKeys.v32290,
       maskMove1476)]⟩,
     ⟨(blockIndex 159), (blockIndex 205), mark159, mark205, template443, [
       (EN.Certificate.SharedKeys.v26551, maskMove672), (EN.Certificate.SharedKeys.v32293,
       maskMove1476)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives18496
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives18528


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0011

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0012

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0013

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 159), (blockIndex 206), mark159, mark206, template443, [
      (EN.Certificate.SharedKeys.v26543, maskMove672), (EN.Certificate.SharedKeys.v32291,
      maskMove1476)]⟩,
     ⟨(blockIndex 159), (blockIndex 207), mark159, mark207, template444, [
       (EN.Certificate.SharedKeys.v26600, maskMove680), (EN.Certificate.SharedKeys.v32643,
       maskMove1484)]⟩,
     ⟨(blockIndex 159), (blockIndex 208), mark159, mark208, template444, [
       (EN.Certificate.SharedKeys.v26604, maskMove680), (EN.Certificate.SharedKeys.v32654,
       maskMove1484)]⟩,
     ⟨(blockIndex 159), (blockIndex 209), mark159, mark209, template444, [
       (EN.Certificate.SharedKeys.v26605, maskMove680), (EN.Certificate.SharedKeys.v32655,
       maskMove1484)]⟩,
     ⟨(blockIndex 159), (blockIndex 210), mark159, mark210, template444, [
       (EN.Certificate.SharedKeys.v26597, maskMove680), (EN.Certificate.SharedKeys.v32653,
       maskMove1484)]⟩,
     ⟨(blockIndex 159), (blockIndex 211), mark159, mark211, template444, [
       (EN.Certificate.SharedKeys.v26601, maskMove680), (EN.Certificate.SharedKeys.v32657,
       maskMove1484)]⟩,
     ⟨(blockIndex 159), (blockIndex 212), mark159, mark212, template444, [
       (EN.Certificate.SharedKeys.v26603, maskMove680), (EN.Certificate.SharedKeys.v32658,
       maskMove1484)]⟩,
     ⟨(blockIndex 159), (blockIndex 213), mark159, mark213, template444, [
       (EN.Certificate.SharedKeys.v26602, maskMove680), (EN.Certificate.SharedKeys.v32656,
       maskMove1484)]⟩,
     ⟨(blockIndex 159), (blockIndex 214), mark159, mark214, template444, [
       (EN.Certificate.SharedKeys.v26606, maskMove680), (EN.Certificate.SharedKeys.v32661,
       maskMove1484)]⟩,
     ⟨(blockIndex 159), (blockIndex 215), mark159, mark215, template444, [
       (EN.Certificate.SharedKeys.v26598, maskMove680), (EN.Certificate.SharedKeys.v32659,
       maskMove1484)]⟩,
     ⟨(blockIndex 159), (blockIndex 216), mark159, mark216, template445, [
       (EN.Certificate.SharedKeys.v28191, maskMove682), (EN.Certificate.SharedKeys.v32776,
       maskMove1487)]⟩,
     ⟨(blockIndex 159), (blockIndex 217), mark159, mark217, template445, [
       (EN.Certificate.SharedKeys.v28203, maskMove682), (EN.Certificate.SharedKeys.v32798,
       maskMove1487)]⟩,
     ⟨(blockIndex 159), (blockIndex 218), mark159, mark218, template445, [
       (EN.Certificate.SharedKeys.v28204, maskMove682), (EN.Certificate.SharedKeys.v32799,
       maskMove1487)]⟩,
     ⟨(blockIndex 159), (blockIndex 219), mark159, mark219, template445, [
       (EN.Certificate.SharedKeys.v28201, maskMove682), (EN.Certificate.SharedKeys.v32797,
       maskMove1487)]⟩,
     ⟨(blockIndex 159), (blockIndex 220), mark159, mark220, template445, [
       (EN.Certificate.SharedKeys.v28202, maskMove682), (EN.Certificate.SharedKeys.v32787,
       maskMove1487)]⟩,
     ⟨(blockIndex 159), (blockIndex 221), mark159, mark221, template445, [
       (EN.Certificate.SharedKeys.v28206, maskMove682), (EN.Certificate.SharedKeys.v32801,
       maskMove1487)]⟩,
     ⟨(blockIndex 159), (blockIndex 222), mark159, mark222, template445, [
       (EN.Certificate.SharedKeys.v28207, maskMove682), (EN.Certificate.SharedKeys.v32802,
       maskMove1487)]⟩,
     ⟨(blockIndex 159), (blockIndex 223), mark159, mark223, template445, [
       (EN.Certificate.SharedKeys.v28205, maskMove682), (EN.Certificate.SharedKeys.v32800,
       maskMove1487)]⟩,
     ⟨(blockIndex 159), (blockIndex 224), mark159, mark224, template445, [
       (EN.Certificate.SharedKeys.v28210, maskMove682), (EN.Certificate.SharedKeys.v32805,
       maskMove1487)]⟩,
     ⟨(blockIndex 159), (blockIndex 225), mark159, mark225, template445, [
       (EN.Certificate.SharedKeys.v28208, maskMove682), (EN.Certificate.SharedKeys.v32803,
       maskMove1487)]⟩,
     ⟨(blockIndex 159), (blockIndex 262), mark159, mark262, template446, [
       (EN.Certificate.SharedKeys.v30491, maskMove749), (EN.Certificate.SharedKeys.v35275,
       maskMove1548)]⟩,
     ⟨(blockIndex 159), (blockIndex 263), mark159, mark263, template446, [
       (EN.Certificate.SharedKeys.v30488, maskMove749), (EN.Certificate.SharedKeys.v35280,
       maskMove1548)]⟩,
     ⟨(blockIndex 159), (blockIndex 265), mark159, mark265, template446, [
       (EN.Certificate.SharedKeys.v30485, maskMove749), (EN.Certificate.SharedKeys.v35279,
       maskMove1548)]⟩,
     ⟨(blockIndex 159), (blockIndex 266), mark159, mark266, template446, [
       (EN.Certificate.SharedKeys.v30489, maskMove749), (EN.Certificate.SharedKeys.v35281,
       maskMove1548)]⟩,
     ⟨(blockIndex 159), (blockIndex 268), mark159, mark268, template446, [
       (EN.Certificate.SharedKeys.v30490, maskMove749), (EN.Certificate.SharedKeys.v35268,
       maskMove1548)]⟩,
     ⟨(blockIndex 159), (blockIndex 270), mark159, mark270, template446, [
       (EN.Certificate.SharedKeys.v30486, maskMove749), (EN.Certificate.SharedKeys.v35254,
       maskMove1548)]⟩,
     ⟨(blockIndex 159), (blockIndex 271), mark159, mark271, template447, [
       (EN.Certificate.SharedKeys.v34872, maskMove753), (EN.Certificate.SharedKeys.v35326,
       maskMove1553)]⟩,
     ⟨(blockIndex 159), (blockIndex 272), mark159, mark272, template447, [
       (EN.Certificate.SharedKeys.v34879, maskMove753), (EN.Certificate.SharedKeys.v35331,
       maskMove1553)]⟩,
     ⟨(blockIndex 159), (blockIndex 274), mark159, mark274, template447, [
       (EN.Certificate.SharedKeys.v34878, maskMove753), (EN.Certificate.SharedKeys.v35330,
       maskMove1553)]⟩,
     ⟨(blockIndex 159), (blockIndex 275), mark159, mark275, template447, [
       (EN.Certificate.SharedKeys.v34865, maskMove753), (EN.Certificate.SharedKeys.v35297,
       maskMove1553)]⟩,
     ⟨(blockIndex 159), (blockIndex 276), mark159, mark276, template447, [
       (EN.Certificate.SharedKeys.v34882, maskMove753), (EN.Certificate.SharedKeys.v35332,
       maskMove1553)]⟩,
     ⟨(blockIndex 159), (blockIndex 278), mark159, mark278, template447, [
       (EN.Certificate.SharedKeys.v34881, maskMove753), (EN.Certificate.SharedKeys.v35319,
       maskMove1553)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives18528
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives1856


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0002

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0003

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 9), (blockIndex 256), mark9, mark256, template108, [
      (EN.Certificate.SharedKeys.v18794, maskMove497), (EN.Certificate.SharedKeys.v20601,
      maskMove1234)]⟩,
     ⟨(blockIndex 9), (blockIndex 257), mark9, mark257, template108, [
       (EN.Certificate.SharedKeys.v18815, maskMove497), (EN.Certificate.SharedKeys.v20631,
       maskMove1234)]⟩,
     ⟨(blockIndex 9), (blockIndex 258), mark9, mark258, template108, [
       (EN.Certificate.SharedKeys.v18814, maskMove497), (EN.Certificate.SharedKeys.v20630,
       maskMove1234)]⟩,
     ⟨(blockIndex 9), (blockIndex 259), mark9, mark259, template108, [
       (EN.Certificate.SharedKeys.v18811, maskMove497), (EN.Certificate.SharedKeys.v20627,
       maskMove1234)]⟩,
     ⟨(blockIndex 9), (blockIndex 260), mark9, mark260, template108, [
       (EN.Certificate.SharedKeys.v18812, maskMove497), (EN.Certificate.SharedKeys.v20628,
       maskMove1234)]⟩,
     ⟨(blockIndex 9), (blockIndex 261), mark9, mark261, template108, [
       (EN.Certificate.SharedKeys.v18813, maskMove497), (EN.Certificate.SharedKeys.v20629,
       maskMove1234)]⟩,
     ⟨(blockIndex 9), (blockIndex 262), mark9, mark262, template87, [
       (EN.Certificate.SharedKeys.v19260, maskMove523), (EN.Certificate.SharedKeys.v20691,
       maskMove1266)]⟩,
     ⟨(blockIndex 9), (blockIndex 263), mark9, mark263, template87, [
       (EN.Certificate.SharedKeys.v19266, maskMove523), (EN.Certificate.SharedKeys.v20696,
       maskMove1266)]⟩,
     ⟨(blockIndex 9), (blockIndex 264), mark9, mark264, template87, [
       (EN.Certificate.SharedKeys.v19267, maskMove523), (EN.Certificate.SharedKeys.v20697,
       maskMove1266)]⟩,
     ⟨(blockIndex 9), (blockIndex 265), mark9, mark265, template87, [
       (EN.Certificate.SharedKeys.v19268, maskMove523), (EN.Certificate.SharedKeys.v20698,
       maskMove1266)]⟩,
     ⟨(blockIndex 9), (blockIndex 266), mark9, mark266, template87, [
       (EN.Certificate.SharedKeys.v19273, maskMove523), (EN.Certificate.SharedKeys.v20702,
       maskMove1266)]⟩,
     ⟨(blockIndex 9), (blockIndex 267), mark9, mark267, template87, [
       (EN.Certificate.SharedKeys.v19274, maskMove523), (EN.Certificate.SharedKeys.v20703,
       maskMove1266)]⟩,
     ⟨(blockIndex 9), (blockIndex 268), mark9, mark268, template87, [
       (EN.Certificate.SharedKeys.v19270, maskMove523), (EN.Certificate.SharedKeys.v20699,
       maskMove1266)]⟩,
     ⟨(blockIndex 9), (blockIndex 269), mark9, mark269, template87, [
       (EN.Certificate.SharedKeys.v19271, maskMove523), (EN.Certificate.SharedKeys.v20700,
       maskMove1266)]⟩,
     ⟨(blockIndex 9), (blockIndex 270), mark9, mark270, template87, [
       (EN.Certificate.SharedKeys.v19272, maskMove523), (EN.Certificate.SharedKeys.v20701,
       maskMove1266)]⟩,
     ⟨(blockIndex 9), (blockIndex 271), mark9, mark271, template88, [
       (EN.Certificate.SharedKeys.v19302, maskMove525), (EN.Certificate.SharedKeys.v20728,
       maskMove1269)]⟩,
     ⟨(blockIndex 9), (blockIndex 272), mark9, mark272, template88, [
       (EN.Certificate.SharedKeys.v19308, maskMove525), (EN.Certificate.SharedKeys.v20733,
       maskMove1269)]⟩,
     ⟨(blockIndex 9), (blockIndex 273), mark9, mark273, template88, [
       (EN.Certificate.SharedKeys.v19309, maskMove525), (EN.Certificate.SharedKeys.v20734,
       maskMove1269)]⟩,
     ⟨(blockIndex 9), (blockIndex 274), mark9, mark274, template88, [
       (EN.Certificate.SharedKeys.v19310, maskMove525), (EN.Certificate.SharedKeys.v20735,
       maskMove1269)]⟩,
     ⟨(blockIndex 9), (blockIndex 275), mark9, mark275, template88, [
       (EN.Certificate.SharedKeys.v19295, maskMove525), (EN.Certificate.SharedKeys.v20722,
       maskMove1269)]⟩,
     ⟨(blockIndex 9), (blockIndex 276), mark9, mark276, template88, [
       (EN.Certificate.SharedKeys.v19315, maskMove525), (EN.Certificate.SharedKeys.v20739,
       maskMove1269)]⟩,
     ⟨(blockIndex 9), (blockIndex 277), mark9, mark277, template88, [
       (EN.Certificate.SharedKeys.v19316, maskMove525), (EN.Certificate.SharedKeys.v20740,
       maskMove1269)]⟩,
     ⟨(blockIndex 9), (blockIndex 278), mark9, mark278, template88, [
       (EN.Certificate.SharedKeys.v19312, maskMove525), (EN.Certificate.SharedKeys.v20736,
       maskMove1269)]⟩,
     ⟨(blockIndex 9), (blockIndex 279), mark9, mark279, template88, [
       (EN.Certificate.SharedKeys.v19313, maskMove525), (EN.Certificate.SharedKeys.v20737,
       maskMove1269)]⟩,
     ⟨(blockIndex 9), (blockIndex 280), mark9, mark280, template88, [
       (EN.Certificate.SharedKeys.v19314, maskMove525), (EN.Certificate.SharedKeys.v20738,
       maskMove1269)]⟩,
     ⟨(blockIndex 9), (blockIndex 281), mark9, mark281, template89, [
       (EN.Certificate.SharedKeys.v19803, maskMove536), (EN.Certificate.SharedKeys.v20758,
       maskMove1286)]⟩,
     ⟨(blockIndex 9), (blockIndex 282), mark9, mark282, template89, [
       (EN.Certificate.SharedKeys.v19810, maskMove536), (EN.Certificate.SharedKeys.v20764,
       maskMove1286)]⟩,
     ⟨(blockIndex 9), (blockIndex 283), mark9, mark283, template89, [
       (EN.Certificate.SharedKeys.v19811, maskMove536), (EN.Certificate.SharedKeys.v20765,
       maskMove1286)]⟩,
     ⟨(blockIndex 9), (blockIndex 284), mark9, mark284, template89, [
       (EN.Certificate.SharedKeys.v19812, maskMove536), (EN.Certificate.SharedKeys.v20766,
       maskMove1286)]⟩,
     ⟨(blockIndex 9), (blockIndex 285), mark9, mark285, template89, [
       (EN.Certificate.SharedKeys.v19818, maskMove536), (EN.Certificate.SharedKeys.v20770,
       maskMove1286)]⟩,
     ⟨(blockIndex 9), (blockIndex 286), mark9, mark286, template89, [
       (EN.Certificate.SharedKeys.v19819, maskMove536), (EN.Certificate.SharedKeys.v20771,
       maskMove1286)]⟩,
     ⟨(blockIndex 9), (blockIndex 287), mark9, mark287, template89, [
       (EN.Certificate.SharedKeys.v19814, maskMove536), (EN.Certificate.SharedKeys.v20761,
       maskMove1289)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives1856
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives18560


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0012

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0013

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0014

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 159), (blockIndex 280), mark159, mark280, template447, [
      (EN.Certificate.SharedKeys.v34880, maskMove753), (EN.Certificate.SharedKeys.v35305,
      maskMove1553)]⟩,
     ⟨(blockIndex 159), (blockIndex 281), mark159, mark281, template448, [
       (EN.Certificate.SharedKeys.v35139, maskMove766), (EN.Certificate.SharedKeys.v35377,
       maskMove1568)]⟩,
     ⟨(blockIndex 159), (blockIndex 282), mark159, mark282, template448, [
       (EN.Certificate.SharedKeys.v35147, maskMove766), (EN.Certificate.SharedKeys.v35382,
       maskMove1568)]⟩,
     ⟨(blockIndex 159), (blockIndex 284), mark159, mark284, template448, [
       (EN.Certificate.SharedKeys.v35146, maskMove766), (EN.Certificate.SharedKeys.v35381,
       maskMove1568)]⟩,
     ⟨(blockIndex 159), (blockIndex 285), mark159, mark285, template448, [
       (EN.Certificate.SharedKeys.v35150, maskMove766), (EN.Certificate.SharedKeys.v35383,
       maskMove1568)]⟩,
     ⟨(blockIndex 159), (blockIndex 287), mark159, mark287, template448, [
       (EN.Certificate.SharedKeys.v35142, maskMove768), (EN.Certificate.SharedKeys.v35348,
       maskMove1568)]⟩,
     ⟨(blockIndex 159), (blockIndex 288), mark159, mark288, template448, [
       (EN.Certificate.SharedKeys.v35149, maskMove766), (EN.Certificate.SharedKeys.v35370,
       maskMove1568)]⟩,
     ⟨(blockIndex 159), (blockIndex 290), mark159, mark290, template448, [
       (EN.Certificate.SharedKeys.v35148, maskMove766), (EN.Certificate.SharedKeys.v35356,
       maskMove1568)]⟩,
     ⟨(blockIndex 159), (blockIndex 291), mark159, mark291, template449, [
       (EN.Certificate.SharedKeys.v35170, maskMove772), (EN.Certificate.SharedKeys.v35438,
       maskMove1576)]⟩,
     ⟨(blockIndex 159), (blockIndex 292), mark159, mark292, template449, [
       (EN.Certificate.SharedKeys.v35178, maskMove772), (EN.Certificate.SharedKeys.v35443,
       maskMove1576)]⟩,
     ⟨(blockIndex 159), (blockIndex 294), mark159, mark294, template449, [
       (EN.Certificate.SharedKeys.v35177, maskMove772), (EN.Certificate.SharedKeys.v35442,
       maskMove1576)]⟩,
     ⟨(blockIndex 159), (blockIndex 295), mark159, mark295, template449, [
       (EN.Certificate.SharedKeys.v35165, maskMove772), (EN.Certificate.SharedKeys.v35400,
       maskMove1576)]⟩,
     ⟨(blockIndex 159), (blockIndex 296), mark159, mark296, template449, [
       (EN.Certificate.SharedKeys.v35181, maskMove772), (EN.Certificate.SharedKeys.v35444,
       maskMove1576)]⟩,
     ⟨(blockIndex 159), (blockIndex 298), mark159, mark298, template449, [
       (EN.Certificate.SharedKeys.v35173, maskMove774), (EN.Certificate.SharedKeys.v35409,
       maskMove1576)]⟩,
     ⟨(blockIndex 159), (blockIndex 299), mark159, mark299, template449, [
       (EN.Certificate.SharedKeys.v35180, maskMove772), (EN.Certificate.SharedKeys.v35431,
       maskMove1576)]⟩,
     ⟨(blockIndex 159), (blockIndex 301), mark159, mark301, template449, [
       (EN.Certificate.SharedKeys.v35179, maskMove772), (EN.Certificate.SharedKeys.v35417,
       maskMove1576)]⟩,
     ⟨(blockIndex 160), (blockIndex 160), mark160, mark160, template424, [
       (EN.Certificate.SharedKeys.v01659, maskMove0)]⟩,
     ⟨(blockIndex 160), (blockIndex 161), mark160, mark161, template425, [
       (EN.Certificate.SharedKeys.v07193, maskMove44)]⟩,
     ⟨(blockIndex 160), (blockIndex 162), mark160, mark162, template424, [
       (EN.Certificate.SharedKeys.v01680, maskMove0)]⟩,
     ⟨(blockIndex 160), (blockIndex 163), mark160, mark163, template425, [
       (EN.Certificate.SharedKeys.v07199, maskMove44)]⟩,
     ⟨(blockIndex 160), (blockIndex 164), mark160, mark164, template425, [
       (EN.Certificate.SharedKeys.v07206, maskMove44)]⟩,
     ⟨(blockIndex 160), (blockIndex 165), mark160, mark165, template426, [
       (EN.Certificate.SharedKeys.v07317, maskMove47)]⟩,
     ⟨(blockIndex 160), (blockIndex 166), mark160, mark166, template426, [
       (EN.Certificate.SharedKeys.v07370, maskMove47)]⟩,
     ⟨(blockIndex 160), (blockIndex 167), mark160, mark167, template426, [
       (EN.Certificate.SharedKeys.v07376, maskMove49)]⟩,
     ⟨(blockIndex 160), (blockIndex 168), mark160, mark168, template426, [
       (EN.Certificate.SharedKeys.v07347, maskMove46)]⟩,
     ⟨(blockIndex 160), (blockIndex 169), mark160, mark169, template426, [
       (EN.Certificate.SharedKeys.v07346, maskMove47)]⟩,
     ⟨(blockIndex 160), (blockIndex 170), mark160, mark170, template426, [
       (EN.Certificate.SharedKeys.v07388, maskMove47)]⟩,
     ⟨(blockIndex 160), (blockIndex 171), mark160, mark171, template426, [
       (EN.Certificate.SharedKeys.v07393, maskMove47)]⟩,
     ⟨(blockIndex 160), (blockIndex 172), mark160, mark172, template426, [
       (EN.Certificate.SharedKeys.v07399, maskMove47)]⟩,
     ⟨(blockIndex 160), (blockIndex 173), mark160, mark173, template427, [
       (EN.Certificate.SharedKeys.v07641, maskMove52)]⟩,
     ⟨(blockIndex 160), (blockIndex 174), mark160, mark174, template427, [
       (EN.Certificate.SharedKeys.v07694, maskMove50)]⟩,
     ⟨(blockIndex 160), (blockIndex 175), mark160, mark175, template427, [
       (EN.Certificate.SharedKeys.v07698, maskMove51)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives18560
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives18592


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0013

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 160), (blockIndex 176), mark160, mark176, template427, [
      (EN.Certificate.SharedKeys.v07668, maskMove50)]⟩,
     ⟨(blockIndex 160), (blockIndex 177), mark160, mark177, template427, [
       (EN.Certificate.SharedKeys.v07682, maskMove52)]⟩,
     ⟨(blockIndex 160), (blockIndex 178), mark160, mark178, template427, [
       (EN.Certificate.SharedKeys.v07688, maskMove52)]⟩,
     ⟨(blockIndex 160), (blockIndex 179), mark160, mark179, template427, [
       (EN.Certificate.SharedKeys.v07658, maskMove52)]⟩,
     ⟨(blockIndex 160), (blockIndex 180), mark160, mark180, template427, [
       (EN.Certificate.SharedKeys.v07704, maskMove52)]⟩,
     ⟨(blockIndex 160), (blockIndex 181), mark160, mark181, template428, [
       (EN.Certificate.SharedKeys.v07901, maskMove54)]⟩,
     ⟨(blockIndex 160), (blockIndex 182), mark160, mark182, template428, [
       (EN.Certificate.SharedKeys.v08004, maskMove54)]⟩,
     ⟨(blockIndex 160), (blockIndex 183), mark160, mark183, template428, [
       (EN.Certificate.SharedKeys.v08011, maskMove55)]⟩,
     ⟨(blockIndex 160), (blockIndex 184), mark160, mark184, template428, [
       (EN.Certificate.SharedKeys.v07971, maskMove54)]⟩,
     ⟨(blockIndex 160), (blockIndex 185), mark160, mark185, template428, [
       (EN.Certificate.SharedKeys.v07939, maskMove54)]⟩,
     ⟨(blockIndex 160), (blockIndex 186), mark160, mark186, template428, [
       (EN.Certificate.SharedKeys.v08044, maskMove54)]⟩,
     ⟨(blockIndex 160), (blockIndex 187), mark160, mark187, template428, [
       (EN.Certificate.SharedKeys.v08050, maskMove54)]⟩,
     ⟨(blockIndex 160), (blockIndex 188), mark160, mark188, template428, [
       (EN.Certificate.SharedKeys.v08031, maskMove54)]⟩,
     ⟨(blockIndex 160), (blockIndex 189), mark160, mark189, template428, [
       (EN.Certificate.SharedKeys.v08057, maskMove54)]⟩,
     ⟨(blockIndex 160), (blockIndex 190), mark160, mark190, template429, [
       (EN.Certificate.SharedKeys.v09829, maskMove56)]⟩,
     ⟨(blockIndex 160), (blockIndex 191), mark160, mark191, template429, [
       (EN.Certificate.SharedKeys.v09878, maskMove56)]⟩,
     ⟨(blockIndex 160), (blockIndex 192), mark160, mark192, template429, [
       (EN.Certificate.SharedKeys.v09955, maskMove56)]⟩,
     ⟨(blockIndex 160), (blockIndex 193), mark160, mark193, template429, [
       (EN.Certificate.SharedKeys.v09920, maskMove56)]⟩,
     ⟨(blockIndex 160), (blockIndex 194), mark160, mark194, template429, [
       (EN.Certificate.SharedKeys.v09983, maskMove56)]⟩,
     ⟨(blockIndex 160), (blockIndex 195), mark160, mark195, template429, [
       (EN.Certificate.SharedKeys.v09990, maskMove56)]⟩,
     ⟨(blockIndex 160), (blockIndex 196), mark160, mark196, template429, [
       (EN.Certificate.SharedKeys.v09997, maskMove56)]⟩,
     ⟨(blockIndex 160), (blockIndex 197), mark160, mark197, template429, [
       (EN.Certificate.SharedKeys.v10004, maskMove56)]⟩,
     ⟨(blockIndex 160), (blockIndex 198), mark160, mark198, template430, [
       (EN.Certificate.SharedKeys.v10086, maskMove57)]⟩,
     ⟨(blockIndex 160), (blockIndex 199), mark160, mark199, template430, [
       (EN.Certificate.SharedKeys.v10126, maskMove57)]⟩,
     ⟨(blockIndex 160), (blockIndex 200), mark160, mark200, template430, [
       (EN.Certificate.SharedKeys.v10165, maskMove58)]⟩,
     ⟨(blockIndex 160), (blockIndex 201), mark160, mark201, template430, [
       (EN.Certificate.SharedKeys.v10152, maskMove57)]⟩,
     ⟨(blockIndex 160), (blockIndex 202), mark160, mark202, template430, [
       (EN.Certificate.SharedKeys.v10099, maskMove58)]⟩,
     ⟨(blockIndex 160), (blockIndex 203), mark160, mark203, template430, [
       (EN.Certificate.SharedKeys.v10180, maskMove57)]⟩,
     ⟨(blockIndex 160), (blockIndex 204), mark160, mark204, template430, [
       (EN.Certificate.SharedKeys.v10187, maskMove57)]⟩,
     ⟨(blockIndex 160), (blockIndex 205), mark160, mark205, template430, [
       (EN.Certificate.SharedKeys.v10193, maskMove58)]⟩,
     ⟨(blockIndex 160), (blockIndex 206), mark160, mark206, template430, [
       (EN.Certificate.SharedKeys.v10199, maskMove57)]⟩,
     ⟨(blockIndex 160), (blockIndex 207), mark160, mark207, template431, [
       (EN.Certificate.SharedKeys.v10448, maskMove59)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives18592
end
end
end

section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives18624


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0013

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0014

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 160), (blockIndex 208), mark160, mark208, template431, [
      (EN.Certificate.SharedKeys.v10504, maskMove59)]⟩,
     ⟨(blockIndex 160), (blockIndex 209), mark160, mark209, template431, [
       (EN.Certificate.SharedKeys.v10595, maskMove59)]⟩,
     ⟨(blockIndex 160), (blockIndex 210), mark160, mark210, template431, [
       (EN.Certificate.SharedKeys.v10553, maskMove59)]⟩,
     ⟨(blockIndex 160), (blockIndex 211), mark160, mark211, template431, [
       (EN.Certificate.SharedKeys.v10658, maskMove59)]⟩,
     ⟨(blockIndex 160), (blockIndex 212), mark160, mark212, template431, [
       (EN.Certificate.SharedKeys.v10665, maskMove59)]⟩,
     ⟨(blockIndex 160), (blockIndex 213), mark160, mark213, template431, [
       (EN.Certificate.SharedKeys.v10630, maskMove59)]⟩,
     ⟨(blockIndex 160), (blockIndex 214), mark160, mark214, template431, [
       (EN.Certificate.SharedKeys.v10672, maskMove59)]⟩,
     ⟨(blockIndex 160), (blockIndex 215), mark160, mark215, template431, [
       (EN.Certificate.SharedKeys.v10679, maskMove59)]⟩,
     ⟨(blockIndex 160), (blockIndex 216), mark160, mark216, template432, [
       (EN.Certificate.SharedKeys.v10768, maskMove60)]⟩,
     ⟨(blockIndex 160), (blockIndex 217), mark160, mark217, template432, [
       (EN.Certificate.SharedKeys.v10813, maskMove60)]⟩,
     ⟨(blockIndex 160), (blockIndex 218), mark160, mark218, template432, [
       (EN.Certificate.SharedKeys.v10859, maskMove61)]⟩,
     ⟨(blockIndex 160), (blockIndex 219), mark160, mark219, template432, [
       (EN.Certificate.SharedKeys.v10846, maskMove60)]⟩,
     ⟨(blockIndex 160), (blockIndex 220), mark160, mark220, template432, [
       (EN.Certificate.SharedKeys.v10781, maskMove61)]⟩,
     ⟨(blockIndex 160), (blockIndex 221), mark160, mark221, template432, [
       (EN.Certificate.SharedKeys.v10893, maskMove60)]⟩,
     ⟨(blockIndex 160), (blockIndex 222), mark160, mark222, template432, [
       (EN.Certificate.SharedKeys.v10900, maskMove60)]⟩,
     ⟨(blockIndex 160), (blockIndex 223), mark160, mark223, template432, [
       (EN.Certificate.SharedKeys.v10879, maskMove60)]⟩,
     ⟨(blockIndex 160), (blockIndex 224), mark160, mark224, template432, [
       (EN.Certificate.SharedKeys.v10906, maskMove61)]⟩,
     ⟨(blockIndex 160), (blockIndex 225), mark160, mark225, template432, [
       (EN.Certificate.SharedKeys.v10912, maskMove60)]⟩,
     ⟨(blockIndex 160), (blockIndex 226), mark160, mark226, template450, [
       (EN.Certificate.SharedKeys.v09836, maskMove62)]⟩,
     ⟨(blockIndex 160), (blockIndex 227), mark160, mark227, template450, [
       (EN.Certificate.SharedKeys.v09962, maskMove62)]⟩,
     ⟨(blockIndex 160), (blockIndex 228), mark160, mark228, template450, [
       (EN.Certificate.SharedKeys.v09885, maskMove62)]⟩,
     ⟨(blockIndex 160), (blockIndex 229), mark160, mark229, template450, [
       (EN.Certificate.SharedKeys.v09927, maskMove62)]⟩,
     ⟨(blockIndex 160), (blockIndex 230), mark160, mark230, template450, [
       (EN.Certificate.SharedKeys.v10011, maskMove62)]⟩,
     ⟨(blockIndex 160), (blockIndex 231), mark160, mark231, template450, [
       (EN.Certificate.SharedKeys.v09990, maskMove62)]⟩,
     ⟨(blockIndex 160), (blockIndex 232), mark160, mark232, template450, [
       (EN.Certificate.SharedKeys.v10018, maskMove62)]⟩,
     ⟨(blockIndex 160), (blockIndex 233), mark160, mark233, template450, [
       (EN.Certificate.SharedKeys.v10025, maskMove62)]⟩,
     ⟨(blockIndex 160), (blockIndex 234), mark160, mark234, template451, [
       (EN.Certificate.SharedKeys.v10093, maskMove63)]⟩,
     ⟨(blockIndex 160), (blockIndex 235), mark160, mark235, template451, [
       (EN.Certificate.SharedKeys.v10172, maskMove64)]⟩,
     ⟨(blockIndex 160), (blockIndex 236), mark160, mark236, template451, [
       (EN.Certificate.SharedKeys.v10133, maskMove63)]⟩,
     ⟨(blockIndex 160), (blockIndex 237), mark160, mark237, template451, [
       (EN.Certificate.SharedKeys.v10159, maskMove63)]⟩,
     ⟨(blockIndex 160), (blockIndex 238), mark160, mark238, template451, [
       (EN.Certificate.SharedKeys.v10106, maskMove64)]⟩,
     ⟨(blockIndex 160), (blockIndex 239), mark160, mark239, template451, [
       (EN.Certificate.SharedKeys.v10206, maskMove63)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives18624
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives18656


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0013

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0014

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 160), (blockIndex 240), mark160, mark240, template451, [
      (EN.Certificate.SharedKeys.v10187, maskMove63)]⟩,
     ⟨(blockIndex 160), (blockIndex 241), mark160, mark241, template451, [
       (EN.Certificate.SharedKeys.v10198, maskMove64)]⟩,
     ⟨(blockIndex 160), (blockIndex 242), mark160, mark242, template451, [
       (EN.Certificate.SharedKeys.v10212, maskMove64)]⟩,
     ⟨(blockIndex 160), (blockIndex 243), mark160, mark243, template452, [
       (EN.Certificate.SharedKeys.v10455, maskMove65)]⟩,
     ⟨(blockIndex 160), (blockIndex 244), mark160, mark244, template452, [
       (EN.Certificate.SharedKeys.v10602, maskMove65)]⟩,
     ⟨(blockIndex 160), (blockIndex 245), mark160, mark245, template452, [
       (EN.Certificate.SharedKeys.v10511, maskMove65)]⟩,
     ⟨(blockIndex 160), (blockIndex 246), mark160, mark246, template452, [
       (EN.Certificate.SharedKeys.v10560, maskMove65)]⟩,
     ⟨(blockIndex 160), (blockIndex 247), mark160, mark247, template452, [
       (EN.Certificate.SharedKeys.v10686, maskMove65)]⟩,
     ⟨(blockIndex 160), (blockIndex 248), mark160, mark248, template452, [
       (EN.Certificate.SharedKeys.v10665, maskMove65)]⟩,
     ⟨(blockIndex 160), (blockIndex 249), mark160, mark249, template452, [
       (EN.Certificate.SharedKeys.v10637, maskMove65)]⟩,
     ⟨(blockIndex 160), (blockIndex 250), mark160, mark250, template452, [
       (EN.Certificate.SharedKeys.v10693, maskMove65)]⟩,
     ⟨(blockIndex 160), (blockIndex 251), mark160, mark251, template452, [
       (EN.Certificate.SharedKeys.v10700, maskMove65)]⟩,
     ⟨(blockIndex 160), (blockIndex 252), mark160, mark252, template453, [
       (EN.Certificate.SharedKeys.v10775, maskMove66)]⟩,
     ⟨(blockIndex 160), (blockIndex 253), mark160, mark253, template453, [
       (EN.Certificate.SharedKeys.v10866, maskMove67)]⟩,
     ⟨(blockIndex 160), (blockIndex 254), mark160, mark254, template453, [
       (EN.Certificate.SharedKeys.v10820, maskMove66)]⟩,
     ⟨(blockIndex 160), (blockIndex 255), mark160, mark255, template453, [
       (EN.Certificate.SharedKeys.v10853, maskMove66)]⟩,
     ⟨(blockIndex 160), (blockIndex 256), mark160, mark256, template453, [
       (EN.Certificate.SharedKeys.v10788, maskMove67)]⟩,
     ⟨(blockIndex 160), (blockIndex 257), mark160, mark257, template453, [
       (EN.Certificate.SharedKeys.v10919, maskMove66)]⟩,
     ⟨(blockIndex 160), (blockIndex 258), mark160, mark258, template453, [
       (EN.Certificate.SharedKeys.v10900, maskMove66)]⟩,
     ⟨(blockIndex 160), (blockIndex 259), mark160, mark259, template453, [
       (EN.Certificate.SharedKeys.v10886, maskMove66)]⟩,
     ⟨(blockIndex 160), (blockIndex 260), mark160, mark260, template453, [
       (EN.Certificate.SharedKeys.v10911, maskMove67)]⟩,
     ⟨(blockIndex 160), (blockIndex 261), mark160, mark261, template453, [
       (EN.Certificate.SharedKeys.v10925, maskMove67)]⟩,
     ⟨(blockIndex 160), (blockIndex 262), mark160, mark262, template433, [
       (EN.Certificate.SharedKeys.v11109, maskMove68)]⟩,
     ⟨(blockIndex 160), (blockIndex 263), mark160, mark263, template433, [
       (EN.Certificate.SharedKeys.v11157, maskMove68)]⟩,
     ⟨(blockIndex 160), (blockIndex 264), mark160, mark264, template433, [
       (EN.Certificate.SharedKeys.v11164, maskMove69)]⟩,
     ⟨(blockIndex 160), (blockIndex 265), mark160, mark265, template433, [
       (EN.Certificate.SharedKeys.v11190, maskMove68)]⟩,
     ⟨(blockIndex 160), (blockIndex 266), mark160, mark266, template433, [
       (EN.Certificate.SharedKeys.v11244, maskMove68)]⟩,
     ⟨(blockIndex 160), (blockIndex 267), mark160, mark267, template433, [
       (EN.Certificate.SharedKeys.v11251, maskMove68)]⟩,
     ⟨(blockIndex 160), (blockIndex 268), mark160, mark268, template433, [
       (EN.Certificate.SharedKeys.v11217, maskMove68)]⟩,
     ⟨(blockIndex 160), (blockIndex 269), mark160, mark269, template433, [
       (EN.Certificate.SharedKeys.v11224, maskMove69)]⟩,
     ⟨(blockIndex 160), (blockIndex 270), mark160, mark270, template433, [
       (EN.Certificate.SharedKeys.v11237, maskMove68)]⟩,
     ⟨(blockIndex 160), (blockIndex 271), mark160, mark271, template434, [
       (EN.Certificate.SharedKeys.v11334, maskMove70)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives18656
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives18688


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0011

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0013

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 160), (blockIndex 272), mark160, mark272, template434, [
      (EN.Certificate.SharedKeys.v11382, maskMove70)]⟩,
     ⟨(blockIndex 160), (blockIndex 273), mark160, mark273, template434, [
       (EN.Certificate.SharedKeys.v11389, maskMove71)]⟩,
     ⟨(blockIndex 160), (blockIndex 274), mark160, mark274, template434, [
       (EN.Certificate.SharedKeys.v11415, maskMove70)]⟩,
     ⟨(blockIndex 160), (blockIndex 275), mark160, mark275, template434, [
       (EN.Certificate.SharedKeys.v11295, maskMove70)]⟩,
     ⟨(blockIndex 160), (blockIndex 276), mark160, mark276, template434, [
       (EN.Certificate.SharedKeys.v11469, maskMove70)]⟩,
     ⟨(blockIndex 160), (blockIndex 277), mark160, mark277, template434, [
       (EN.Certificate.SharedKeys.v11476, maskMove70)]⟩,
     ⟨(blockIndex 160), (blockIndex 278), mark160, mark278, template434, [
       (EN.Certificate.SharedKeys.v11442, maskMove70)]⟩,
     ⟨(blockIndex 160), (blockIndex 279), mark160, mark279, template434, [
       (EN.Certificate.SharedKeys.v11449, maskMove71)]⟩,
     ⟨(blockIndex 160), (blockIndex 280), mark160, mark280, template434, [
       (EN.Certificate.SharedKeys.v11462, maskMove70)]⟩,
     ⟨(blockIndex 160), (blockIndex 281), mark160, mark281, template435, [
       (EN.Certificate.SharedKeys.v11519, maskMove72)]⟩,
     ⟨(blockIndex 160), (blockIndex 282), mark160, mark282, template435, [
       (EN.Certificate.SharedKeys.v11564, maskMove72)]⟩,
     ⟨(blockIndex 160), (blockIndex 283), mark160, mark283, template435, [
       (EN.Certificate.SharedKeys.v11571, maskMove73)]⟩,
     ⟨(blockIndex 160), (blockIndex 284), mark160, mark284, template435, [
       (EN.Certificate.SharedKeys.v11589, maskMove72)]⟩,
     ⟨(blockIndex 160), (blockIndex 285), mark160, mark285, template435, [
       (EN.Certificate.SharedKeys.v11596, maskMove72)]⟩,
     ⟨(blockIndex 160), (blockIndex 286), mark160, mark286, template435, [
       (EN.Certificate.SharedKeys.v11602, maskMove72)]⟩,
     ⟨(blockIndex 160), (blockIndex 287), mark160, mark287, template435, [
       (EN.Certificate.SharedKeys.v11519, maskMove74)]⟩,
     ⟨(blockIndex 160), (blockIndex 288), mark160, mark288, template435, [
       (EN.Certificate.SharedKeys.v11564, maskMove74)]⟩,
     ⟨(blockIndex 160), (blockIndex 289), mark160, mark289, template435, [
       (EN.Certificate.SharedKeys.v11571, maskMove75)]⟩,
     ⟨(blockIndex 160), (blockIndex 290), mark160, mark290, template435, [
       (EN.Certificate.SharedKeys.v11589, maskMove74)]⟩,
     ⟨(blockIndex 160), (blockIndex 291), mark160, mark291, template436, [
       (EN.Certificate.SharedKeys.v11674, maskMove76)]⟩,
     ⟨(blockIndex 160), (blockIndex 292), mark160, mark292, template436, [
       (EN.Certificate.SharedKeys.v11719, maskMove76)]⟩,
     ⟨(blockIndex 160), (blockIndex 293), mark160, mark293, template436, [
       (EN.Certificate.SharedKeys.v11726, maskMove77)]⟩,
     ⟨(blockIndex 160), (blockIndex 294), mark160, mark294, template436, [
       (EN.Certificate.SharedKeys.v11744, maskMove76)]⟩,
     ⟨(blockIndex 160), (blockIndex 295), mark160, mark295, template436, [
       (EN.Certificate.SharedKeys.v11631, maskMove76)]⟩,
     ⟨(blockIndex 160), (blockIndex 296), mark160, mark296, template436, [
       (EN.Certificate.SharedKeys.v11751, maskMove76)]⟩,
     ⟨(blockIndex 160), (blockIndex 297), mark160, mark297, template436, [
       (EN.Certificate.SharedKeys.v11757, maskMove76)]⟩,
     ⟨(blockIndex 160), (blockIndex 298), mark160, mark298, template436, [
       (EN.Certificate.SharedKeys.v11674, maskMove78)]⟩,
     ⟨(blockIndex 160), (blockIndex 299), mark160, mark299, template436, [
       (EN.Certificate.SharedKeys.v11719, maskMove78)]⟩,
     ⟨(blockIndex 160), (blockIndex 300), mark160, mark300, template436, [
       (EN.Certificate.SharedKeys.v11726, maskMove79)]⟩,
     ⟨(blockIndex 160), (blockIndex 301), mark160, mark301, template436, [
       (EN.Certificate.SharedKeys.v11744, maskMove78)]⟩,
     ⟨(blockIndex 161), (blockIndex 161), mark161, mark161, template437, [
       (EN.Certificate.SharedKeys.v17749, maskMove646), (EN.Certificate.SharedKeys.v23518,
       maskMove1444)]⟩,
     ⟨(blockIndex 161), (blockIndex 163), mark161, mark163, template437, [
       (EN.Certificate.SharedKeys.v17750, maskMove646), (EN.Certificate.SharedKeys.v23519,
       maskMove1444)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives18688
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives18720


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0011

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0013

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 161), (blockIndex 164), mark161, mark164, template437, [
      (EN.Certificate.SharedKeys.v17741, maskMove647), (EN.Certificate.SharedKeys.v23520,
      maskMove1445)]⟩,
     ⟨(blockIndex 161), (blockIndex 165), mark161, mark165, template439, [
       (EN.Certificate.SharedKeys.v19425, maskMove648), (EN.Certificate.SharedKeys.v23550,
       maskMove1446)]⟩,
     ⟨(blockIndex 161), (blockIndex 166), mark161, mark166, template439, [
       (EN.Certificate.SharedKeys.v19429, maskMove648), (EN.Certificate.SharedKeys.v23562,
       maskMove1446)]⟩,
     ⟨(blockIndex 161), (blockIndex 167), mark161, mark167, template439, [
       (EN.Certificate.SharedKeys.v19430, maskMove649), (EN.Certificate.SharedKeys.v23563,
       maskMove1448)]⟩,
     ⟨(blockIndex 161), (blockIndex 168), mark161, mark168, template439, [
       (EN.Certificate.SharedKeys.v19410, maskMove648), (EN.Certificate.SharedKeys.v23556,
       maskMove1446)]⟩,
     ⟨(blockIndex 161), (blockIndex 169), mark161, mark169, template439, [
       (EN.Certificate.SharedKeys.v19432, maskMove648), (EN.Certificate.SharedKeys.v23556,
       maskMove1447)]⟩,
     ⟨(blockIndex 161), (blockIndex 170), mark161, mark170, template439, [
       (EN.Certificate.SharedKeys.v19433, maskMove648), (EN.Certificate.SharedKeys.v23566,
       maskMove1446)]⟩,
     ⟨(blockIndex 161), (blockIndex 171), mark161, mark171, template439, [
       (EN.Certificate.SharedKeys.v19434, maskMove648), (EN.Certificate.SharedKeys.v23567,
       maskMove1446)]⟩,
     ⟨(blockIndex 161), (blockIndex 172), mark161, mark172, template439, [
       (EN.Certificate.SharedKeys.v19416, maskMove648), (EN.Certificate.SharedKeys.v23568,
       maskMove1446)]⟩,
     ⟨(blockIndex 161), (blockIndex 173), mark161, mark173, template440, [
       (EN.Certificate.SharedKeys.v19454, maskMove655), (EN.Certificate.SharedKeys.v23668,
       maskMove1456)]⟩,
     ⟨(blockIndex 161), (blockIndex 174), mark161, mark174, template440, [
       (EN.Certificate.SharedKeys.v19460, maskMove655), (EN.Certificate.SharedKeys.v23680,
       maskMove1454)]⟩,
     ⟨(blockIndex 161), (blockIndex 175), mark161, mark175, template440, [
       (EN.Certificate.SharedKeys.v19461, maskMove655), (EN.Certificate.SharedKeys.v23681,
       maskMove1455)]⟩,
     ⟨(blockIndex 161), (blockIndex 176), mark161, mark176, template440, [
       (EN.Certificate.SharedKeys.v19439, maskMove655), (EN.Certificate.SharedKeys.v23674,
       maskMove1454)]⟩,
     ⟨(blockIndex 161), (blockIndex 177), mark161, mark177, template440, [
       (EN.Certificate.SharedKeys.v19457, maskMove655), (EN.Certificate.SharedKeys.v23678,
       maskMove1456)]⟩,
     ⟨(blockIndex 161), (blockIndex 178), mark161, mark178, template440, [
       (EN.Certificate.SharedKeys.v19458, maskMove655), (EN.Certificate.SharedKeys.v23679,
       maskMove1456)]⟩,
     ⟨(blockIndex 161), (blockIndex 179), mark161, mark179, template440, [
       (EN.Certificate.SharedKeys.v19459, maskMove655), (EN.Certificate.SharedKeys.v23672,
       maskMove1456)]⟩,
     ⟨(blockIndex 161), (blockIndex 180), mark161, mark180, template440, [
       (EN.Certificate.SharedKeys.v19445, maskMove655), (EN.Certificate.SharedKeys.v23682,
       maskMove1456)]⟩,
     ⟨(blockIndex 161), (blockIndex 181), mark161, mark181, template441, [
       (EN.Certificate.SharedKeys.v20069, maskMove659), (EN.Certificate.SharedKeys.v23733,
       maskMove1460)]⟩,
     ⟨(blockIndex 161), (blockIndex 182), mark161, mark182, template441, [
       (EN.Certificate.SharedKeys.v20088, maskMove659), (EN.Certificate.SharedKeys.v23755,
       maskMove1460)]⟩,
     ⟨(blockIndex 161), (blockIndex 183), mark161, mark183, template441, [
       (EN.Certificate.SharedKeys.v20089, maskMove660), (EN.Certificate.SharedKeys.v23756,
       maskMove1461)]⟩,
     ⟨(blockIndex 161), (blockIndex 184), mark161, mark184, template441, [
       (EN.Certificate.SharedKeys.v20076, maskMove659), (EN.Certificate.SharedKeys.v23748,
       maskMove1460)]⟩,
     ⟨(blockIndex 161), (blockIndex 185), mark161, mark185, template441, [
       (EN.Certificate.SharedKeys.v20082, maskMove659), (EN.Certificate.SharedKeys.v23741,
       maskMove1460)]⟩,
     ⟨(blockIndex 161), (blockIndex 186), mark161, mark186, template441, [
       (EN.Certificate.SharedKeys.v20096, maskMove659), (EN.Certificate.SharedKeys.v23765,
       maskMove1460)]⟩,
     ⟨(blockIndex 161), (blockIndex 187), mark161, mark187, template441, [
       (EN.Certificate.SharedKeys.v20097, maskMove659), (EN.Certificate.SharedKeys.v23766,
       maskMove1460)]⟩,
     ⟨(blockIndex 161), (blockIndex 188), mark161, mark188, template441, [
       (EN.Certificate.SharedKeys.v20093, maskMove659), (EN.Certificate.SharedKeys.v23761,
       maskMove1460)]⟩,
     ⟨(blockIndex 161), (blockIndex 189), mark161, mark189, template441, [
       (EN.Certificate.SharedKeys.v20098, maskMove659), (EN.Certificate.SharedKeys.v23767,
       maskMove1460)]⟩,
     ⟨(blockIndex 161), (blockIndex 190), mark161, mark190, template442, [
       (EN.Certificate.SharedKeys.v22741, maskMove670), (EN.Certificate.SharedKeys.v32159,
       maskMove1473)]⟩,
     ⟨(blockIndex 161), (blockIndex 191), mark161, mark191, template442, [
       (EN.Certificate.SharedKeys.v22734, maskMove670), (EN.Certificate.SharedKeys.v32176,
       maskMove1473)]⟩,
     ⟨(blockIndex 161), (blockIndex 192), mark161, mark192, template442, [
       (EN.Certificate.SharedKeys.v22742, maskMove670), (EN.Certificate.SharedKeys.v32183,
       maskMove1473)]⟩,
     ⟨(blockIndex 161), (blockIndex 193), mark161, mark193, template442, [
       (EN.Certificate.SharedKeys.v22713, maskMove670), (EN.Certificate.SharedKeys.v32168,
       maskMove1473)]⟩,
     ⟨(blockIndex 161), (blockIndex 194), mark161, mark194, template442, [
       (EN.Certificate.SharedKeys.v22739, maskMove670), (EN.Certificate.SharedKeys.v32189,
       maskMove1473)]⟩,
     ⟨(blockIndex 161), (blockIndex 195), mark161, mark195, template442, [
       (EN.Certificate.SharedKeys.v22743, maskMove670), (EN.Certificate.SharedKeys.v32190,
       maskMove1473)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives18720
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives18752


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0011

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0013

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0014

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 161), (blockIndex 196), mark161, mark196, template442, [
      (EN.Certificate.SharedKeys.v22740, maskMove670), (EN.Certificate.SharedKeys.v32193,
      maskMove1473)]⟩,
     ⟨(blockIndex 161), (blockIndex 197), mark161, mark197, template442, [
       (EN.Certificate.SharedKeys.v22721, maskMove670), (EN.Certificate.SharedKeys.v32191,
       maskMove1473)]⟩,
     ⟨(blockIndex 161), (blockIndex 198), mark161, mark198, template443, [
       (EN.Certificate.SharedKeys.v26573, maskMove672), (EN.Certificate.SharedKeys.v32270,
       maskMove1476)]⟩,
     ⟨(blockIndex 161), (blockIndex 199), mark161, mark199, template443, [
       (EN.Certificate.SharedKeys.v26579, maskMove672), (EN.Certificate.SharedKeys.v32297,
       maskMove1476)]⟩,
     ⟨(blockIndex 161), (blockIndex 200), mark161, mark200, template443, [
       (EN.Certificate.SharedKeys.v26588, maskMove672), (EN.Certificate.SharedKeys.v32304,
       maskMove1476)]⟩,
     ⟨(blockIndex 161), (blockIndex 201), mark161, mark201, template443, [
       (EN.Certificate.SharedKeys.v26549, maskMove672), (EN.Certificate.SharedKeys.v32289,
       maskMove1476)]⟩,
     ⟨(blockIndex 161), (blockIndex 202), mark161, mark202, template443, [
       (EN.Certificate.SharedKeys.v26584, maskMove672), (EN.Certificate.SharedKeys.v32280,
       maskMove1476)]⟩,
     ⟨(blockIndex 161), (blockIndex 203), mark161, mark203, template443, [
       (EN.Certificate.SharedKeys.v26591, maskMove672), (EN.Certificate.SharedKeys.v32310,
       maskMove1476)]⟩,
     ⟨(blockIndex 161), (blockIndex 204), mark161, mark204, template443, [
       (EN.Certificate.SharedKeys.v26592, maskMove672), (EN.Certificate.SharedKeys.v32311,
       maskMove1476)]⟩,
     ⟨(blockIndex 161), (blockIndex 205), mark161, mark205, template443, [
       (EN.Certificate.SharedKeys.v26593, maskMove672), (EN.Certificate.SharedKeys.v32314,
       maskMove1476)]⟩,
     ⟨(blockIndex 161), (blockIndex 206), mark161, mark206, template443, [
       (EN.Certificate.SharedKeys.v26558, maskMove672), (EN.Certificate.SharedKeys.v32312,
       maskMove1476)]⟩,
     ⟨(blockIndex 161), (blockIndex 207), mark161, mark207, template444, [
       (EN.Certificate.SharedKeys.v26625, maskMove680), (EN.Certificate.SharedKeys.v32647,
       maskMove1484)]⟩,
     ⟨(blockIndex 161), (blockIndex 208), mark161, mark208, template444, [
       (EN.Certificate.SharedKeys.v26634, maskMove680), (EN.Certificate.SharedKeys.v32666,
       maskMove1484)]⟩,
     ⟨(blockIndex 161), (blockIndex 209), mark161, mark209, template444, [
       (EN.Certificate.SharedKeys.v26635, maskMove680), (EN.Certificate.SharedKeys.v32674,
       maskMove1484)]⟩,
     ⟨(blockIndex 161), (blockIndex 210), mark161, mark210, template444, [
       (EN.Certificate.SharedKeys.v26601, maskMove680), (EN.Certificate.SharedKeys.v32657,
       maskMove1484)]⟩,
     ⟨(blockIndex 161), (blockIndex 211), mark161, mark211, template444, [
       (EN.Certificate.SharedKeys.v26631, maskMove680), (EN.Certificate.SharedKeys.v32687,
       maskMove1484)]⟩,
     ⟨(blockIndex 161), (blockIndex 212), mark161, mark212, template444, [
       (EN.Certificate.SharedKeys.v26633, maskMove680), (EN.Certificate.SharedKeys.v32688,
       maskMove1484)]⟩,
     ⟨(blockIndex 161), (blockIndex 213), mark161, mark213, template444, [
       (EN.Certificate.SharedKeys.v26632, maskMove680), (EN.Certificate.SharedKeys.v32681,
       maskMove1484)]⟩,
     ⟨(blockIndex 161), (blockIndex 214), mark161, mark214, template444, [
       (EN.Certificate.SharedKeys.v26636, maskMove680), (EN.Certificate.SharedKeys.v32691,
       maskMove1484)]⟩,
     ⟨(blockIndex 161), (blockIndex 215), mark161, mark215, template444, [
       (EN.Certificate.SharedKeys.v26610, maskMove680), (EN.Certificate.SharedKeys.v32689,
       maskMove1484)]⟩,
     ⟨(blockIndex 161), (blockIndex 216), mark161, mark216, template445, [
       (EN.Certificate.SharedKeys.v28196, maskMove682), (EN.Certificate.SharedKeys.v32780,
       maskMove1487)]⟩,
     ⟨(blockIndex 161), (blockIndex 217), mark161, mark217, template445, [
       (EN.Certificate.SharedKeys.v28223, maskMove682), (EN.Certificate.SharedKeys.v32810,
       maskMove1487)]⟩,
     ⟨(blockIndex 161), (blockIndex 218), mark161, mark218, template445, [
       (EN.Certificate.SharedKeys.v28230, maskMove682), (EN.Certificate.SharedKeys.v32818,
       maskMove1487)]⟩,
     ⟨(blockIndex 161), (blockIndex 219), mark161, mark219, template445, [
       (EN.Certificate.SharedKeys.v28206, maskMove682), (EN.Certificate.SharedKeys.v32801,
       maskMove1487)]⟩,
     ⟨(blockIndex 161), (blockIndex 220), mark161, mark220, template445, [
       (EN.Certificate.SharedKeys.v28215, maskMove682), (EN.Certificate.SharedKeys.v32791,
       maskMove1487)]⟩,
     ⟨(blockIndex 161), (blockIndex 221), mark161, mark221, template445, [
       (EN.Certificate.SharedKeys.v28241, maskMove682), (EN.Certificate.SharedKeys.v32831,
       maskMove1487)]⟩,
     ⟨(blockIndex 161), (blockIndex 222), mark161, mark222, template445, [
       (EN.Certificate.SharedKeys.v28242, maskMove682), (EN.Certificate.SharedKeys.v32832,
       maskMove1487)]⟩,
     ⟨(blockIndex 161), (blockIndex 223), mark161, mark223, template445, [
       (EN.Certificate.SharedKeys.v28236, maskMove682), (EN.Certificate.SharedKeys.v32825,
       maskMove1487)]⟩,
     ⟨(blockIndex 161), (blockIndex 224), mark161, mark224, template445, [
       (EN.Certificate.SharedKeys.v28245, maskMove682), (EN.Certificate.SharedKeys.v32835,
       maskMove1487)]⟩,
     ⟨(blockIndex 161), (blockIndex 225), mark161, mark225, template445, [
       (EN.Certificate.SharedKeys.v28243, maskMove682), (EN.Certificate.SharedKeys.v32833,
       maskMove1487)]⟩,
     ⟨(blockIndex 161), (blockIndex 226), mark161, mark226, template454, [
       (EN.Certificate.SharedKeys.v22750, maskMove705), (EN.Certificate.SharedKeys.v32160,
       maskMove1509)]⟩,
     ⟨(blockIndex 161), (blockIndex 227), mark161, mark227, template454, [
       (EN.Certificate.SharedKeys.v22752, maskMove705), (EN.Certificate.SharedKeys.v32184,
       maskMove1509)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives18752
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives18784


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0011

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0014

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 161), (blockIndex 228), mark161, mark228, template454, [
      (EN.Certificate.SharedKeys.v22738, maskMove705), (EN.Certificate.SharedKeys.v32177,
      maskMove1509)]⟩,
     ⟨(blockIndex 161), (blockIndex 229), mark161, mark229, template454, [
       (EN.Certificate.SharedKeys.v22717, maskMove705), (EN.Certificate.SharedKeys.v32169,
       maskMove1509)]⟩,
     ⟨(blockIndex 161), (blockIndex 230), mark161, mark230, template454, [
       (EN.Certificate.SharedKeys.v22753, maskMove705), (EN.Certificate.SharedKeys.v32195,
       maskMove1509)]⟩,
     ⟨(blockIndex 161), (blockIndex 231), mark161, mark231, template454, [
       (EN.Certificate.SharedKeys.v22743, maskMove705), (EN.Certificate.SharedKeys.v32190,
       maskMove1509)]⟩,
     ⟨(blockIndex 161), (blockIndex 232), mark161, mark232, template454, [
       (EN.Certificate.SharedKeys.v22747, maskMove705), (EN.Certificate.SharedKeys.v32198,
       maskMove1509)]⟩,
     ⟨(blockIndex 161), (blockIndex 233), mark161, mark233, template454, [
       (EN.Certificate.SharedKeys.v22725, maskMove705), (EN.Certificate.SharedKeys.v32196,
       maskMove1509)]⟩,
     ⟨(blockIndex 161), (blockIndex 234), mark161, mark234, template455, [
       (EN.Certificate.SharedKeys.v26574, maskMove707), (EN.Certificate.SharedKeys.v32271,
       maskMove1511)]⟩,
     ⟨(blockIndex 161), (blockIndex 235), mark161, mark235, template455, [
       (EN.Certificate.SharedKeys.v26589, maskMove707), (EN.Certificate.SharedKeys.v32305,
       maskMove1511)]⟩,
     ⟨(blockIndex 161), (blockIndex 236), mark161, mark236, template455, [
       (EN.Certificate.SharedKeys.v26580, maskMove707), (EN.Certificate.SharedKeys.v32298,
       maskMove1511)]⟩,
     ⟨(blockIndex 161), (blockIndex 237), mark161, mark237, template455, [
       (EN.Certificate.SharedKeys.v26550, maskMove707), (EN.Certificate.SharedKeys.v32290,
       maskMove1511)]⟩,
     ⟨(blockIndex 161), (blockIndex 238), mark161, mark238, template455, [
       (EN.Certificate.SharedKeys.v26585, maskMove707), (EN.Certificate.SharedKeys.v32281,
       maskMove1511)]⟩,
     ⟨(blockIndex 161), (blockIndex 239), mark161, mark239, template455, [
       (EN.Certificate.SharedKeys.v26594, maskMove707), (EN.Certificate.SharedKeys.v32316,
       maskMove1511)]⟩,
     ⟨(blockIndex 161), (blockIndex 240), mark161, mark240, template455, [
       (EN.Certificate.SharedKeys.v26592, maskMove707), (EN.Certificate.SharedKeys.v32311,
       maskMove1511)]⟩,
     ⟨(blockIndex 161), (blockIndex 241), mark161, mark241, template455, [
       (EN.Certificate.SharedKeys.v26595, maskMove707), (EN.Certificate.SharedKeys.v32319,
       maskMove1511)]⟩,
     ⟨(blockIndex 161), (blockIndex 242), mark161, mark242, template455, [
       (EN.Certificate.SharedKeys.v26559, maskMove707), (EN.Certificate.SharedKeys.v32317,
       maskMove1511)]⟩,
     ⟨(blockIndex 161), (blockIndex 243), mark161, mark243, template456, [
       (EN.Certificate.SharedKeys.v26627, maskMove715), (EN.Certificate.SharedKeys.v32648,
       maskMove1518)]⟩,
     ⟨(blockIndex 161), (blockIndex 244), mark161, mark244, template456, [
       (EN.Certificate.SharedKeys.v26644, maskMove715), (EN.Certificate.SharedKeys.v32675,
       maskMove1518)]⟩,
     ⟨(blockIndex 161), (blockIndex 245), mark161, mark245, template456, [
       (EN.Certificate.SharedKeys.v26643, maskMove715), (EN.Certificate.SharedKeys.v32667,
       maskMove1518)]⟩,
     ⟨(blockIndex 161), (blockIndex 246), mark161, mark246, template456, [
       (EN.Certificate.SharedKeys.v26603, maskMove715), (EN.Certificate.SharedKeys.v32658,
       maskMove1518)]⟩,
     ⟨(blockIndex 161), (blockIndex 247), mark161, mark247, template456, [
       (EN.Certificate.SharedKeys.v26642, maskMove715), (EN.Certificate.SharedKeys.v32693,
       maskMove1518)]⟩,
     ⟨(blockIndex 161), (blockIndex 248), mark161, mark248, template456, [
       (EN.Certificate.SharedKeys.v26633, maskMove715), (EN.Certificate.SharedKeys.v32688,
       maskMove1518)]⟩,
     ⟨(blockIndex 161), (blockIndex 249), mark161, mark249, template456, [
       (EN.Certificate.SharedKeys.v26638, maskMove715), (EN.Certificate.SharedKeys.v32682,
       maskMove1518)]⟩,
     ⟨(blockIndex 161), (blockIndex 250), mark161, mark250, template456, [
       (EN.Certificate.SharedKeys.v26645, maskMove715), (EN.Certificate.SharedKeys.v32696,
       maskMove1518)]⟩,
     ⟨(blockIndex 161), (blockIndex 251), mark161, mark251, template456, [
       (EN.Certificate.SharedKeys.v26612, maskMove715), (EN.Certificate.SharedKeys.v32694,
       maskMove1518)]⟩,
     ⟨(blockIndex 161), (blockIndex 252), mark161, mark252, template457, [
       (EN.Certificate.SharedKeys.v28197, maskMove717), (EN.Certificate.SharedKeys.v32781,
       maskMove1520)]⟩,
     ⟨(blockIndex 161), (blockIndex 253), mark161, mark253, template457, [
       (EN.Certificate.SharedKeys.v28231, maskMove717), (EN.Certificate.SharedKeys.v32819,
       maskMove1520)]⟩,
     ⟨(blockIndex 161), (blockIndex 254), mark161, mark254, template457, [
       (EN.Certificate.SharedKeys.v28224, maskMove717), (EN.Certificate.SharedKeys.v32811,
       maskMove1520)]⟩,
     ⟨(blockIndex 161), (blockIndex 255), mark161, mark255, template457, [
       (EN.Certificate.SharedKeys.v28207, maskMove717), (EN.Certificate.SharedKeys.v32802,
       maskMove1520)]⟩,
     ⟨(blockIndex 161), (blockIndex 256), mark161, mark256, template457, [
       (EN.Certificate.SharedKeys.v28216, maskMove717), (EN.Certificate.SharedKeys.v32792,
       maskMove1520)]⟩,
     ⟨(blockIndex 161), (blockIndex 257), mark161, mark257, template457, [
       (EN.Certificate.SharedKeys.v28246, maskMove717), (EN.Certificate.SharedKeys.v32837,
       maskMove1520)]⟩,
     ⟨(blockIndex 161), (blockIndex 258), mark161, mark258, template457, [
       (EN.Certificate.SharedKeys.v28242, maskMove717), (EN.Certificate.SharedKeys.v32832,
       maskMove1520)]⟩,
     ⟨(blockIndex 161), (blockIndex 259), mark161, mark259, template457, [
       (EN.Certificate.SharedKeys.v28237, maskMove717), (EN.Certificate.SharedKeys.v32826,
       maskMove1520)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives18784
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives18816


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0011

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0012

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0013

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0014

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 161), (blockIndex 260), mark161, mark260, template457, [
      (EN.Certificate.SharedKeys.v28249, maskMove717), (EN.Certificate.SharedKeys.v32840,
      maskMove1520)]⟩,
     ⟨(blockIndex 161), (blockIndex 261), mark161, mark261, template457, [
       (EN.Certificate.SharedKeys.v28247, maskMove717), (EN.Certificate.SharedKeys.v32838,
       maskMove1520)]⟩,
     ⟨(blockIndex 161), (blockIndex 262), mark161, mark262, template446, [
       (EN.Certificate.SharedKeys.v30514, maskMove749), (EN.Certificate.SharedKeys.v35277,
       maskMove1548)]⟩,
     ⟨(blockIndex 161), (blockIndex 263), mark161, mark263, template446, [
       (EN.Certificate.SharedKeys.v30504, maskMove749), (EN.Certificate.SharedKeys.v35285,
       maskMove1548)]⟩,
     ⟨(blockIndex 161), (blockIndex 264), mark161, mark264, template446, [
       (EN.Certificate.SharedKeys.v30507, maskMove750), (EN.Certificate.SharedKeys.v35286,
       maskMove1549)]⟩,
     ⟨(blockIndex 161), (blockIndex 265), mark161, mark265, template446, [
       (EN.Certificate.SharedKeys.v30489, maskMove749), (EN.Certificate.SharedKeys.v35281,
       maskMove1548)]⟩,
     ⟨(blockIndex 161), (blockIndex 266), mark161, mark266, template446, [
       (EN.Certificate.SharedKeys.v30510, maskMove749), (EN.Certificate.SharedKeys.v35288,
       maskMove1548)]⟩,
     ⟨(blockIndex 161), (blockIndex 267), mark161, mark267, template446, [
       (EN.Certificate.SharedKeys.v30512, maskMove749), (EN.Certificate.SharedKeys.v35289,
       maskMove1548)]⟩,
     ⟨(blockIndex 161), (blockIndex 268), mark161, mark268, template446, [
       (EN.Certificate.SharedKeys.v30511, maskMove749), (EN.Certificate.SharedKeys.v35271,
       maskMove1548)]⟩,
     ⟨(blockIndex 161), (blockIndex 269), mark161, mark269, template446, [
       (EN.Certificate.SharedKeys.v30513, maskMove749), (EN.Certificate.SharedKeys.v35272,
       maskMove1549)]⟩,
     ⟨(blockIndex 161), (blockIndex 270), mark161, mark270, template446, [
       (EN.Certificate.SharedKeys.v30495, maskMove749), (EN.Certificate.SharedKeys.v35256,
       maskMove1548)]⟩,
     ⟨(blockIndex 161), (blockIndex 271), mark161, mark271, template447, [
       (EN.Certificate.SharedKeys.v34876, maskMove753), (EN.Certificate.SharedKeys.v35328,
       maskMove1553)]⟩,
     ⟨(blockIndex 161), (blockIndex 272), mark161, mark272, template447, [
       (EN.Certificate.SharedKeys.v34889, maskMove753), (EN.Certificate.SharedKeys.v35336,
       maskMove1553)]⟩,
     ⟨(blockIndex 161), (blockIndex 273), mark161, mark273, template447, [
       (EN.Certificate.SharedKeys.v34890, maskMove754), (EN.Certificate.SharedKeys.v35337,
       maskMove1554)]⟩,
     ⟨(blockIndex 161), (blockIndex 274), mark161, mark274, template447, [
       (EN.Certificate.SharedKeys.v34882, maskMove753), (EN.Certificate.SharedKeys.v35332,
       maskMove1553)]⟩,
     ⟨(blockIndex 161), (blockIndex 275), mark161, mark275, template447, [
       (EN.Certificate.SharedKeys.v34869, maskMove753), (EN.Certificate.SharedKeys.v35299,
       maskMove1553)]⟩,
     ⟨(blockIndex 161), (blockIndex 276), mark161, mark276, template447, [
       (EN.Certificate.SharedKeys.v34901, maskMove753), (EN.Certificate.SharedKeys.v35339,
       maskMove1553)]⟩,
     ⟨(blockIndex 161), (blockIndex 277), mark161, mark277, template447, [
       (EN.Certificate.SharedKeys.v34902, maskMove753), (EN.Certificate.SharedKeys.v35340,
       maskMove1553)]⟩,
     ⟨(blockIndex 161), (blockIndex 278), mark161, mark278, template447, [
       (EN.Certificate.SharedKeys.v34898, maskMove753), (EN.Certificate.SharedKeys.v35322,
       maskMove1553)]⟩,
     ⟨(blockIndex 161), (blockIndex 279), mark161, mark279, template447, [
       (EN.Certificate.SharedKeys.v34899, maskMove754), (EN.Certificate.SharedKeys.v35323,
       maskMove1554)]⟩,
     ⟨(blockIndex 161), (blockIndex 280), mark161, mark280, template447, [
       (EN.Certificate.SharedKeys.v34894, maskMove753), (EN.Certificate.SharedKeys.v35307,
       maskMove1553)]⟩,
     ⟨(blockIndex 161), (blockIndex 281), mark161, mark281, template448, [
       (EN.Certificate.SharedKeys.v35144, maskMove766), (EN.Certificate.SharedKeys.v35379,
       maskMove1568)]⟩,
     ⟨(blockIndex 161), (blockIndex 282), mark161, mark282, template448, [
       (EN.Certificate.SharedKeys.v35156, maskMove766), (EN.Certificate.SharedKeys.v35387,
       maskMove1568)]⟩,
     ⟨(blockIndex 161), (blockIndex 283), mark161, mark283, template448, [
       (EN.Certificate.SharedKeys.v35157, maskMove767), (EN.Certificate.SharedKeys.v35388,
       maskMove1569)]⟩,
     ⟨(blockIndex 161), (blockIndex 284), mark161, mark284, template448, [
       (EN.Certificate.SharedKeys.v35150, maskMove766), (EN.Certificate.SharedKeys.v35383,
       maskMove1568)]⟩,
     ⟨(blockIndex 161), (blockIndex 285), mark161, mark285, template448, [
       (EN.Certificate.SharedKeys.v35159, maskMove766), (EN.Certificate.SharedKeys.v35390,
       maskMove1568)]⟩,
     ⟨(blockIndex 161), (blockIndex 286), mark161, mark286, template448, [
       (EN.Certificate.SharedKeys.v35160, maskMove766), (EN.Certificate.SharedKeys.v35391,
       maskMove1568)]⟩,
     ⟨(blockIndex 161), (blockIndex 287), mark161, mark287, template448, [
       (EN.Certificate.SharedKeys.v35144, maskMove768), (EN.Certificate.SharedKeys.v35350,
       maskMove1568)]⟩,
     ⟨(blockIndex 161), (blockIndex 288), mark161, mark288, template448, [
       (EN.Certificate.SharedKeys.v35156, maskMove768), (EN.Certificate.SharedKeys.v35373,
       maskMove1568)]⟩,
     ⟨(blockIndex 161), (blockIndex 289), mark161, mark289, template448, [
       (EN.Certificate.SharedKeys.v35157, maskMove769), (EN.Certificate.SharedKeys.v35374,
       maskMove1569)]⟩,
     ⟨(blockIndex 161), (blockIndex 290), mark161, mark290, template448, [
       (EN.Certificate.SharedKeys.v35150, maskMove768), (EN.Certificate.SharedKeys.v35358,
       maskMove1568)]⟩,
     ⟨(blockIndex 161), (blockIndex 291), mark161, mark291, template449, [
       (EN.Certificate.SharedKeys.v35175, maskMove772), (EN.Certificate.SharedKeys.v35440,
       maskMove1576)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives18816
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives18848


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0011

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0012

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0013

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0014

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 161), (blockIndex 292), mark161, mark292, template449, [
      (EN.Certificate.SharedKeys.v35187, maskMove772), (EN.Certificate.SharedKeys.v35448,
      maskMove1576)]⟩,
     ⟨(blockIndex 161), (blockIndex 293), mark161, mark293, template449, [
       (EN.Certificate.SharedKeys.v35188, maskMove773), (EN.Certificate.SharedKeys.v35449,
       maskMove1577)]⟩,
     ⟨(blockIndex 161), (blockIndex 294), mark161, mark294, template449, [
       (EN.Certificate.SharedKeys.v35181, maskMove772), (EN.Certificate.SharedKeys.v35444,
       maskMove1576)]⟩,
     ⟨(blockIndex 161), (blockIndex 295), mark161, mark295, template449, [
       (EN.Certificate.SharedKeys.v35167, maskMove772), (EN.Certificate.SharedKeys.v35402,
       maskMove1576)]⟩,
     ⟨(blockIndex 161), (blockIndex 296), mark161, mark296, template449, [
       (EN.Certificate.SharedKeys.v35190, maskMove772), (EN.Certificate.SharedKeys.v35451,
       maskMove1576)]⟩,
     ⟨(blockIndex 161), (blockIndex 297), mark161, mark297, template449, [
       (EN.Certificate.SharedKeys.v35191, maskMove772), (EN.Certificate.SharedKeys.v35452,
       maskMove1576)]⟩,
     ⟨(blockIndex 161), (blockIndex 298), mark161, mark298, template449, [
       (EN.Certificate.SharedKeys.v35175, maskMove774), (EN.Certificate.SharedKeys.v35411,
       maskMove1576)]⟩,
     ⟨(blockIndex 161), (blockIndex 299), mark161, mark299, template449, [
       (EN.Certificate.SharedKeys.v35187, maskMove774), (EN.Certificate.SharedKeys.v35434,
       maskMove1576)]⟩,
     ⟨(blockIndex 161), (blockIndex 300), mark161, mark300, template449, [
       (EN.Certificate.SharedKeys.v35188, maskMove775), (EN.Certificate.SharedKeys.v35435,
       maskMove1577)]⟩,
     ⟨(blockIndex 161), (blockIndex 301), mark161, mark301, template449, [
       (EN.Certificate.SharedKeys.v35181, maskMove774), (EN.Certificate.SharedKeys.v35419,
       maskMove1576)]⟩,
     ⟨(blockIndex 164), (blockIndex 164), mark164, mark164, template437, [
       (EN.Certificate.SharedKeys.v17738, maskMove646), (EN.Certificate.SharedKeys.v23523,
       maskMove1444)]⟩,
     ⟨(blockIndex 164), (blockIndex 165), mark164, mark165, template439, [
       (EN.Certificate.SharedKeys.v19418, maskMove648), (EN.Certificate.SharedKeys.v23552,
       maskMove1446)]⟩,
     ⟨(blockIndex 164), (blockIndex 166), mark164, mark166, template439, [
       (EN.Certificate.SharedKeys.v19419, maskMove648), (EN.Certificate.SharedKeys.v23565,
       maskMove1446)]⟩,
     ⟨(blockIndex 164), (blockIndex 168), mark164, mark168, template439, [
       (EN.Certificate.SharedKeys.v19406, maskMove648), (EN.Certificate.SharedKeys.v23558,
       maskMove1446)]⟩,
     ⟨(blockIndex 164), (blockIndex 169), mark164, mark169, template439, [
       (EN.Certificate.SharedKeys.v19420, maskMove648), (EN.Certificate.SharedKeys.v23559,
       maskMove1447)]⟩,
     ⟨(blockIndex 164), (blockIndex 170), mark164, mark170, template439, [
       (EN.Certificate.SharedKeys.v19421, maskMove648), (EN.Certificate.SharedKeys.v23569,
       maskMove1446)]⟩,
     ⟨(blockIndex 164), (blockIndex 172), mark164, mark172, template439, [
       (EN.Certificate.SharedKeys.v19412, maskMove648), (EN.Certificate.SharedKeys.v23571,
       maskMove1446)]⟩,
     ⟨(blockIndex 164), (blockIndex 173), mark164, mark173, template440, [
       (EN.Certificate.SharedKeys.v19449, maskMove655), (EN.Certificate.SharedKeys.v23670,
       maskMove1456)]⟩,
     ⟨(blockIndex 164), (blockIndex 174), mark164, mark174, template440, [
       (EN.Certificate.SharedKeys.v19452, maskMove655), (EN.Certificate.SharedKeys.v23684,
       maskMove1454)]⟩,
     ⟨(blockIndex 164), (blockIndex 176), mark164, mark176, template440, [
       (EN.Certificate.SharedKeys.v19437, maskMove655), (EN.Certificate.SharedKeys.v23677,
       maskMove1454)]⟩,
     ⟨(blockIndex 164), (blockIndex 177), mark164, mark177, template440, [
       (EN.Certificate.SharedKeys.v19450, maskMove655), (EN.Certificate.SharedKeys.v23683,
       maskMove1456)]⟩,
     ⟨(blockIndex 164), (blockIndex 179), mark164, mark179, template440, [
       (EN.Certificate.SharedKeys.v19451, maskMove655), (EN.Certificate.SharedKeys.v23676,
       maskMove1456)]⟩,
     ⟨(blockIndex 164), (blockIndex 180), mark164, mark180, template440, [
       (EN.Certificate.SharedKeys.v19443, maskMove655), (EN.Certificate.SharedKeys.v23686,
       maskMove1456)]⟩,
     ⟨(blockIndex 164), (blockIndex 181), mark164, mark181, template441, [
       (EN.Certificate.SharedKeys.v20071, maskMove659), (EN.Certificate.SharedKeys.v23736,
       maskMove1460)]⟩,
     ⟨(blockIndex 164), (blockIndex 182), mark164, mark182, template441, [
       (EN.Certificate.SharedKeys.v20091, maskMove659), (EN.Certificate.SharedKeys.v23759,
       maskMove1460)]⟩,
     ⟨(blockIndex 164), (blockIndex 184), mark164, mark184, template441, [
       (EN.Certificate.SharedKeys.v20078, maskMove659), (EN.Certificate.SharedKeys.v23751,
       maskMove1460)]⟩,
     ⟨(blockIndex 164), (blockIndex 185), mark164, mark185, template441, [
       (EN.Certificate.SharedKeys.v20084, maskMove659), (EN.Certificate.SharedKeys.v23744,
       maskMove1460)]⟩,
     ⟨(blockIndex 164), (blockIndex 186), mark164, mark186, template441, [
       (EN.Certificate.SharedKeys.v20099, maskMove659), (EN.Certificate.SharedKeys.v23769,
       maskMove1460)]⟩,
     ⟨(blockIndex 164), (blockIndex 188), mark164, mark188, template441, [
       (EN.Certificate.SharedKeys.v20095, maskMove659), (EN.Certificate.SharedKeys.v23764,
       maskMove1460)]⟩,
     ⟨(blockIndex 164), (blockIndex 189), mark164, mark189, template441, [
       (EN.Certificate.SharedKeys.v20101, maskMove659), (EN.Certificate.SharedKeys.v23772,
       maskMove1460)]⟩,
     ⟨(blockIndex 164), (blockIndex 190), mark164, mark190, template442, [
       (EN.Certificate.SharedKeys.v22730, maskMove670), (EN.Certificate.SharedKeys.v32164,
       maskMove1473)]⟩,
     ⟨(blockIndex 164), (blockIndex 191), mark164, mark191, template442, [
       (EN.Certificate.SharedKeys.v22727, maskMove670), (EN.Certificate.SharedKeys.v32181,
       maskMove1473)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives18848
end
end
end
end

/- ENReplay.Batches.ProofsBlock332.B0042 -/
section
section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives1888


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0001

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0002

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 9), (blockIndex 288), mark9, mark288, template89, [
      (EN.Certificate.SharedKeys.v19815, maskMove536), (EN.Certificate.SharedKeys.v20767,
      maskMove1286)]⟩,
     ⟨(blockIndex 9), (blockIndex 289), mark9, mark289, template89, [
       (EN.Certificate.SharedKeys.v19816, maskMove536), (EN.Certificate.SharedKeys.v20768,
       maskMove1286)]⟩,
     ⟨(blockIndex 9), (blockIndex 290), mark9, mark290, template89, [
       (EN.Certificate.SharedKeys.v19817, maskMove536), (EN.Certificate.SharedKeys.v20769,
       maskMove1286)]⟩,
     ⟨(blockIndex 9), (blockIndex 291), mark9, mark291, template90, [
       (EN.Certificate.SharedKeys.v19854, maskMove538), (EN.Certificate.SharedKeys.v20785,
       maskMove1292)]⟩,
     ⟨(blockIndex 9), (blockIndex 292), mark9, mark292, template90, [
       (EN.Certificate.SharedKeys.v19861, maskMove538), (EN.Certificate.SharedKeys.v20791,
       maskMove1292)]⟩,
     ⟨(blockIndex 9), (blockIndex 293), mark9, mark293, template90, [
       (EN.Certificate.SharedKeys.v19862, maskMove538), (EN.Certificate.SharedKeys.v20792,
       maskMove1292)]⟩,
     ⟨(blockIndex 9), (blockIndex 294), mark9, mark294, template90, [
       (EN.Certificate.SharedKeys.v19863, maskMove538), (EN.Certificate.SharedKeys.v20793,
       maskMove1292)]⟩,
     ⟨(blockIndex 9), (blockIndex 295), mark9, mark295, template90, [
       (EN.Certificate.SharedKeys.v19846, maskMove538), (EN.Certificate.SharedKeys.v20781,
       maskMove1292)]⟩,
     ⟨(blockIndex 9), (blockIndex 296), mark9, mark296, template90, [
       (EN.Certificate.SharedKeys.v19869, maskMove538), (EN.Certificate.SharedKeys.v20797,
       maskMove1292)]⟩,
     ⟨(blockIndex 9), (blockIndex 297), mark9, mark297, template90, [
       (EN.Certificate.SharedKeys.v19870, maskMove538), (EN.Certificate.SharedKeys.v20798,
       maskMove1292)]⟩,
     ⟨(blockIndex 9), (blockIndex 298), mark9, mark298, template90, [
       (EN.Certificate.SharedKeys.v19865, maskMove538), (EN.Certificate.SharedKeys.v20788,
       maskMove1295)]⟩,
     ⟨(blockIndex 9), (blockIndex 299), mark9, mark299, template90, [
       (EN.Certificate.SharedKeys.v19866, maskMove538), (EN.Certificate.SharedKeys.v20794,
       maskMove1292)]⟩,
     ⟨(blockIndex 9), (blockIndex 300), mark9, mark300, template90, [
       (EN.Certificate.SharedKeys.v19867, maskMove538), (EN.Certificate.SharedKeys.v20795,
       maskMove1292)]⟩,
     ⟨(blockIndex 9), (blockIndex 301), mark9, mark301, template90, [
       (EN.Certificate.SharedKeys.v19868, maskMove538), (EN.Certificate.SharedKeys.v20796,
       maskMove1292)]⟩,
     ⟨(blockIndex 12), (blockIndex 12), mark12, mark12, template37, [
       (EN.Certificate.SharedKeys.v01635, maskMove0)]⟩,
     ⟨(blockIndex 12), (blockIndex 13), mark12, mark13, template38, [
       (EN.Certificate.SharedKeys.v04185, maskMove2)]⟩,
     ⟨(blockIndex 12), (blockIndex 14), mark12, mark14, template38, [
       (EN.Certificate.SharedKeys.v04190, maskMove2)]⟩,
     ⟨(blockIndex 12), (blockIndex 15), mark12, mark15, template37, [
       (EN.Certificate.SharedKeys.v01656, maskMove0)]⟩,
     ⟨(blockIndex 12), (blockIndex 16), mark12, mark16, template38, [
       (EN.Certificate.SharedKeys.v04197, maskMove2)]⟩,
     ⟨(blockIndex 12), (blockIndex 19), mark12, mark19, template39, [
       (EN.Certificate.SharedKeys.v01497, maskMove0)]⟩,
     ⟨(blockIndex 12), (blockIndex 20), mark12, mark20, template40, [
       (EN.Certificate.SharedKeys.v04271, maskMove6)]⟩,
     ⟨(blockIndex 12), (blockIndex 21), mark12, mark21, template39, [
       (EN.Certificate.SharedKeys.v01576, maskMove0)]⟩,
     ⟨(blockIndex 12), (blockIndex 22), mark12, mark22, template40, [
       (EN.Certificate.SharedKeys.v04291, maskMove6)]⟩,
     ⟨(blockIndex 12), (blockIndex 25), mark12, mark25, template39, [
       (EN.Certificate.SharedKeys.v01634, maskMove0)]⟩,
     ⟨(blockIndex 12), (blockIndex 26), mark12, mark26, template40, [
       (EN.Certificate.SharedKeys.v04313, maskMove6)]⟩,
     ⟨(blockIndex 12), (blockIndex 27), mark12, mark27, template39, [
       (EN.Certificate.SharedKeys.v01655, maskMove0)]⟩,
     ⟨(blockIndex 12), (blockIndex 28), mark12, mark28, template40, [
       (EN.Certificate.SharedKeys.v04306, maskMove8)]⟩,
     ⟨(blockIndex 12), (blockIndex 31), mark12, mark31, template40, [
       (EN.Certificate.SharedKeys.v04317, maskMove8)]⟩,
     ⟨(blockIndex 12), (blockIndex 32), mark12, mark32, template41, [
       (EN.Certificate.SharedKeys.v04387, maskMove10)]⟩,
     ⟨(blockIndex 12), (blockIndex 33), mark12, mark33, template41, [
       (EN.Certificate.SharedKeys.v04411, maskMove10)]⟩,
     ⟨(blockIndex 12), (blockIndex 35), mark12, mark35, template41, [
       (EN.Certificate.SharedKeys.v04429, maskMove10)]⟩,
     ⟨(blockIndex 12), (blockIndex 36), mark12, mark36, template41, [
       (EN.Certificate.SharedKeys.v04411, maskMove13)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives1888
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives18880


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0011

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0013

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 164), (blockIndex 192), mark164, mark192, template442, [
      (EN.Certificate.SharedKeys.v22731, maskMove670), (EN.Certificate.SharedKeys.v32188,
      maskMove1473)]⟩,
     ⟨(blockIndex 164), (blockIndex 193), mark164, mark193, template442, [
       (EN.Certificate.SharedKeys.v22711, maskMove670), (EN.Certificate.SharedKeys.v32173,
       maskMove1473)]⟩,
     ⟨(blockIndex 164), (blockIndex 194), mark164, mark194, template442, [
       (EN.Certificate.SharedKeys.v22728, maskMove670), (EN.Certificate.SharedKeys.v32194,
       maskMove1473)]⟩,
     ⟨(blockIndex 164), (blockIndex 195), mark164, mark195, template442, [
       (EN.Certificate.SharedKeys.v22732, maskMove670), (EN.Certificate.SharedKeys.v32199,
       maskMove1473)]⟩,
     ⟨(blockIndex 164), (blockIndex 196), mark164, mark196, template442, [
       (EN.Certificate.SharedKeys.v22729, maskMove670), (EN.Certificate.SharedKeys.v32208,
       maskMove1473)]⟩,
     ⟨(blockIndex 164), (blockIndex 197), mark164, mark197, template442, [
       (EN.Certificate.SharedKeys.v22719, maskMove670), (EN.Certificate.SharedKeys.v32203,
       maskMove1473)]⟩,
     ⟨(blockIndex 164), (blockIndex 198), mark164, mark198, template443, [
       (EN.Certificate.SharedKeys.v26562, maskMove672), (EN.Certificate.SharedKeys.v32275,
       maskMove1476)]⟩,
     ⟨(blockIndex 164), (blockIndex 199), mark164, mark199, template443, [
       (EN.Certificate.SharedKeys.v26563, maskMove672), (EN.Certificate.SharedKeys.v32302,
       maskMove1476)]⟩,
     ⟨(blockIndex 164), (blockIndex 200), mark164, mark200, template443, [
       (EN.Certificate.SharedKeys.v26565, maskMove672), (EN.Certificate.SharedKeys.v32309,
       maskMove1476)]⟩,
     ⟨(blockIndex 164), (blockIndex 201), mark164, mark201, template443, [
       (EN.Certificate.SharedKeys.v26544, maskMove672), (EN.Certificate.SharedKeys.v32294,
       maskMove1476)]⟩,
     ⟨(blockIndex 164), (blockIndex 202), mark164, mark202, template443, [
       (EN.Certificate.SharedKeys.v26564, maskMove672), (EN.Certificate.SharedKeys.v32285,
       maskMove1476)]⟩,
     ⟨(blockIndex 164), (blockIndex 203), mark164, mark203, template443, [
       (EN.Certificate.SharedKeys.v26566, maskMove672), (EN.Certificate.SharedKeys.v32315,
       maskMove1476)]⟩,
     ⟨(blockIndex 164), (blockIndex 204), mark164, mark204, template443, [
       (EN.Certificate.SharedKeys.v26567, maskMove672), (EN.Certificate.SharedKeys.v32320,
       maskMove1476)]⟩,
     ⟨(blockIndex 164), (blockIndex 205), mark164, mark205, template443, [
       (EN.Certificate.SharedKeys.v26568, maskMove672), (EN.Certificate.SharedKeys.v32329,
       maskMove1476)]⟩,
     ⟨(blockIndex 164), (blockIndex 206), mark164, mark206, template443, [
       (EN.Certificate.SharedKeys.v26553, maskMove672), (EN.Certificate.SharedKeys.v32324,
       maskMove1476)]⟩,
     ⟨(blockIndex 164), (blockIndex 207), mark164, mark207, template444, [
       (EN.Certificate.SharedKeys.v26617, maskMove680), (EN.Certificate.SharedKeys.v32652,
       maskMove1484)]⟩,
     ⟨(blockIndex 164), (blockIndex 208), mark164, mark208, template444, [
       (EN.Certificate.SharedKeys.v26621, maskMove680), (EN.Certificate.SharedKeys.v32671,
       maskMove1484)]⟩,
     ⟨(blockIndex 164), (blockIndex 209), mark164, mark209, template444, [
       (EN.Certificate.SharedKeys.v26622, maskMove680), (EN.Certificate.SharedKeys.v32679,
       maskMove1484)]⟩,
     ⟨(blockIndex 164), (blockIndex 210), mark164, mark210, template444, [
       (EN.Certificate.SharedKeys.v26599, maskMove680), (EN.Certificate.SharedKeys.v32662,
       maskMove1484)]⟩,
     ⟨(blockIndex 164), (blockIndex 211), mark164, mark211, template444, [
       (EN.Certificate.SharedKeys.v26618, maskMove680), (EN.Certificate.SharedKeys.v32692,
       maskMove1484)]⟩,
     ⟨(blockIndex 164), (blockIndex 212), mark164, mark212, template444, [
       (EN.Certificate.SharedKeys.v26620, maskMove680), (EN.Certificate.SharedKeys.v32697,
       maskMove1484)]⟩,
     ⟨(blockIndex 164), (blockIndex 213), mark164, mark213, template444, [
       (EN.Certificate.SharedKeys.v26619, maskMove680), (EN.Certificate.SharedKeys.v32686,
       maskMove1484)]⟩,
     ⟨(blockIndex 164), (blockIndex 214), mark164, mark214, template444, [
       (EN.Certificate.SharedKeys.v26623, maskMove680), (EN.Certificate.SharedKeys.v32706,
       maskMove1484)]⟩,
     ⟨(blockIndex 164), (blockIndex 215), mark164, mark215, template444, [
       (EN.Certificate.SharedKeys.v26608, maskMove680), (EN.Certificate.SharedKeys.v32701,
       maskMove1484)]⟩,
     ⟨(blockIndex 164), (blockIndex 216), mark164, mark216, template445, [
       (EN.Certificate.SharedKeys.v28199, maskMove682), (EN.Certificate.SharedKeys.v32785,
       maskMove1487)]⟩,
     ⟨(blockIndex 164), (blockIndex 217), mark164, mark217, template445, [
       (EN.Certificate.SharedKeys.v28226, maskMove682), (EN.Certificate.SharedKeys.v32815,
       maskMove1487)]⟩,
     ⟨(blockIndex 164), (blockIndex 218), mark164, mark218, template445, [
       (EN.Certificate.SharedKeys.v28233, maskMove682), (EN.Certificate.SharedKeys.v32823,
       maskMove1487)]⟩,
     ⟨(blockIndex 164), (blockIndex 219), mark164, mark219, template445, [
       (EN.Certificate.SharedKeys.v28209, maskMove682), (EN.Certificate.SharedKeys.v32806,
       maskMove1487)]⟩,
     ⟨(blockIndex 164), (blockIndex 220), mark164, mark220, template445, [
       (EN.Certificate.SharedKeys.v28218, maskMove682), (EN.Certificate.SharedKeys.v32796,
       maskMove1487)]⟩,
     ⟨(blockIndex 164), (blockIndex 221), mark164, mark221, template445, [
       (EN.Certificate.SharedKeys.v28244, maskMove682), (EN.Certificate.SharedKeys.v32836,
       maskMove1487)]⟩,
     ⟨(blockIndex 164), (blockIndex 222), mark164, mark222, template445, [
       (EN.Certificate.SharedKeys.v28248, maskMove682), (EN.Certificate.SharedKeys.v32841,
       maskMove1487)]⟩,
     ⟨(blockIndex 164), (blockIndex 223), mark164, mark223, template445, [
       (EN.Certificate.SharedKeys.v28239, maskMove682), (EN.Certificate.SharedKeys.v32830,
       maskMove1487)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives18880
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives18912


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0011

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0012

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0013

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0014

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 164), (blockIndex 224), mark164, mark224, template445, [
      (EN.Certificate.SharedKeys.v28254, maskMove682), (EN.Certificate.SharedKeys.v32850,
      maskMove1487)]⟩,
     ⟨(blockIndex 164), (blockIndex 225), mark164, mark225, template445, [
       (EN.Certificate.SharedKeys.v28251, maskMove682), (EN.Certificate.SharedKeys.v32845,
       maskMove1487)]⟩,
     ⟨(blockIndex 164), (blockIndex 262), mark164, mark262, template446, [
       (EN.Certificate.SharedKeys.v30502, maskMove749), (EN.Certificate.SharedKeys.v35278,
       maskMove1548)]⟩,
     ⟨(blockIndex 164), (blockIndex 263), mark164, mark263, template446, [
       (EN.Certificate.SharedKeys.v30499, maskMove749), (EN.Certificate.SharedKeys.v35287,
       maskMove1548)]⟩,
     ⟨(blockIndex 164), (blockIndex 265), mark164, mark265, template446, [
       (EN.Certificate.SharedKeys.v30487, maskMove749), (EN.Certificate.SharedKeys.v35282,
       maskMove1548)]⟩,
     ⟨(blockIndex 164), (blockIndex 266), mark164, mark266, template446, [
       (EN.Certificate.SharedKeys.v30500, maskMove749), (EN.Certificate.SharedKeys.v35290,
       maskMove1548)]⟩,
     ⟨(blockIndex 164), (blockIndex 268), mark164, mark268, template446, [
       (EN.Certificate.SharedKeys.v30501, maskMove749), (EN.Certificate.SharedKeys.v35273,
       maskMove1548)]⟩,
     ⟨(blockIndex 164), (blockIndex 270), mark164, mark270, template446, [
       (EN.Certificate.SharedKeys.v30493, maskMove749), (EN.Certificate.SharedKeys.v35257,
       maskMove1548)]⟩,
     ⟨(blockIndex 164), (blockIndex 271), mark164, mark271, template447, [
       (EN.Certificate.SharedKeys.v34877, maskMove753), (EN.Certificate.SharedKeys.v35329,
       maskMove1553)]⟩,
     ⟨(blockIndex 164), (blockIndex 272), mark164, mark272, template447, [
       (EN.Certificate.SharedKeys.v34891, maskMove753), (EN.Certificate.SharedKeys.v35338,
       maskMove1553)]⟩,
     ⟨(blockIndex 164), (blockIndex 274), mark164, mark274, template447, [
       (EN.Certificate.SharedKeys.v34883, maskMove753), (EN.Certificate.SharedKeys.v35333,
       maskMove1553)]⟩,
     ⟨(blockIndex 164), (blockIndex 275), mark164, mark275, template447, [
       (EN.Certificate.SharedKeys.v34870, maskMove753), (EN.Certificate.SharedKeys.v35300,
       maskMove1553)]⟩,
     ⟨(blockIndex 164), (blockIndex 276), mark164, mark276, template447, [
       (EN.Certificate.SharedKeys.v34903, maskMove753), (EN.Certificate.SharedKeys.v35341,
       maskMove1553)]⟩,
     ⟨(blockIndex 164), (blockIndex 278), mark164, mark278, template447, [
       (EN.Certificate.SharedKeys.v34900, maskMove753), (EN.Certificate.SharedKeys.v35324,
       maskMove1553)]⟩,
     ⟨(blockIndex 164), (blockIndex 280), mark164, mark280, template447, [
       (EN.Certificate.SharedKeys.v34895, maskMove753), (EN.Certificate.SharedKeys.v35308,
       maskMove1553)]⟩,
     ⟨(blockIndex 164), (blockIndex 281), mark164, mark281, template448, [
       (EN.Certificate.SharedKeys.v35145, maskMove766), (EN.Certificate.SharedKeys.v35380,
       maskMove1568)]⟩,
     ⟨(blockIndex 164), (blockIndex 282), mark164, mark282, template448, [
       (EN.Certificate.SharedKeys.v35158, maskMove766), (EN.Certificate.SharedKeys.v35389,
       maskMove1568)]⟩,
     ⟨(blockIndex 164), (blockIndex 284), mark164, mark284, template448, [
       (EN.Certificate.SharedKeys.v35151, maskMove766), (EN.Certificate.SharedKeys.v35384,
       maskMove1568)]⟩,
     ⟨(blockIndex 164), (blockIndex 285), mark164, mark285, template448, [
       (EN.Certificate.SharedKeys.v35161, maskMove766), (EN.Certificate.SharedKeys.v35392,
       maskMove1568)]⟩,
     ⟨(blockIndex 164), (blockIndex 287), mark164, mark287, template448, [
       (EN.Certificate.SharedKeys.v35145, maskMove768), (EN.Certificate.SharedKeys.v35351,
       maskMove1568)]⟩,
     ⟨(blockIndex 164), (blockIndex 288), mark164, mark288, template448, [
       (EN.Certificate.SharedKeys.v35158, maskMove768), (EN.Certificate.SharedKeys.v35375,
       maskMove1568)]⟩,
     ⟨(blockIndex 164), (blockIndex 290), mark164, mark290, template448, [
       (EN.Certificate.SharedKeys.v35151, maskMove768), (EN.Certificate.SharedKeys.v35359,
       maskMove1568)]⟩,
     ⟨(blockIndex 164), (blockIndex 291), mark164, mark291, template449, [
       (EN.Certificate.SharedKeys.v35176, maskMove772), (EN.Certificate.SharedKeys.v35441,
       maskMove1576)]⟩,
     ⟨(blockIndex 164), (blockIndex 292), mark164, mark292, template449, [
       (EN.Certificate.SharedKeys.v35189, maskMove772), (EN.Certificate.SharedKeys.v35450,
       maskMove1576)]⟩,
     ⟨(blockIndex 164), (blockIndex 294), mark164, mark294, template449, [
       (EN.Certificate.SharedKeys.v35182, maskMove772), (EN.Certificate.SharedKeys.v35445,
       maskMove1576)]⟩,
     ⟨(blockIndex 164), (blockIndex 295), mark164, mark295, template449, [
       (EN.Certificate.SharedKeys.v35168, maskMove772), (EN.Certificate.SharedKeys.v35403,
       maskMove1576)]⟩,
     ⟨(blockIndex 164), (blockIndex 296), mark164, mark296, template449, [
       (EN.Certificate.SharedKeys.v35192, maskMove772), (EN.Certificate.SharedKeys.v35453,
       maskMove1576)]⟩,
     ⟨(blockIndex 164), (blockIndex 298), mark164, mark298, template449, [
       (EN.Certificate.SharedKeys.v35176, maskMove774), (EN.Certificate.SharedKeys.v35412,
       maskMove1576)]⟩,
     ⟨(blockIndex 164), (blockIndex 299), mark164, mark299, template449, [
       (EN.Certificate.SharedKeys.v35189, maskMove774), (EN.Certificate.SharedKeys.v35436,
       maskMove1576)]⟩,
     ⟨(blockIndex 164), (blockIndex 301), mark164, mark301, template449, [
       (EN.Certificate.SharedKeys.v35182, maskMove774), (EN.Certificate.SharedKeys.v35420,
       maskMove1576)]⟩,
     ⟨(blockIndex 165), (blockIndex 165), mark165, mark165, template458, [
       (EN.Certificate.SharedKeys.v19925, maskMove650), (EN.Certificate.SharedKeys.v23590,
       maskMove1449)]⟩,
     ⟨(blockIndex 165), (blockIndex 166), mark165, mark166, template458, [
       (EN.Certificate.SharedKeys.v19928, maskMove650), (EN.Certificate.SharedKeys.v23592,
       maskMove1449)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives18912
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives18944


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0011

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0014

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 165), (blockIndex 168), mark165, mark168, template458, [
      (EN.Certificate.SharedKeys.v19926, maskMove650), (EN.Certificate.SharedKeys.v23591,
      maskMove1449)]⟩,
     ⟨(blockIndex 165), (blockIndex 169), mark165, mark169, template458, [
       (EN.Certificate.SharedKeys.v19927, maskMove651), (EN.Certificate.SharedKeys.v23591,
       maskMove1452)]⟩,
     ⟨(blockIndex 165), (blockIndex 170), mark165, mark170, template458, [
       (EN.Certificate.SharedKeys.v19929, maskMove650), (EN.Certificate.SharedKeys.v23593,
       maskMove1449)]⟩,
     ⟨(blockIndex 165), (blockIndex 172), mark165, mark172, template458, [
       (EN.Certificate.SharedKeys.v19930, maskMove651), (EN.Certificate.SharedKeys.v23594,
       maskMove1450)]⟩,
     ⟨(blockIndex 165), (blockIndex 173), mark165, mark173, template459, [
       (EN.Certificate.SharedKeys.v20166, maskMove657), (EN.Certificate.SharedKeys.v23803,
       maskMove1457)]⟩,
     ⟨(blockIndex 165), (blockIndex 174), mark165, mark174, template459, [
       (EN.Certificate.SharedKeys.v20169, maskMove657), (EN.Certificate.SharedKeys.v23805,
       maskMove1457)]⟩,
     ⟨(blockIndex 165), (blockIndex 176), mark165, mark176, template459, [
       (EN.Certificate.SharedKeys.v20167, maskMove657), (EN.Certificate.SharedKeys.v23804,
       maskMove1457)]⟩,
     ⟨(blockIndex 165), (blockIndex 177), mark165, mark177, template459, [
       (EN.Certificate.SharedKeys.v20171, maskMove657), (EN.Certificate.SharedKeys.v23807,
       maskMove1457)]⟩,
     ⟨(blockIndex 165), (blockIndex 179), mark165, mark179, template459, [
       (EN.Certificate.SharedKeys.v20170, maskMove657), (EN.Certificate.SharedKeys.v23806,
       maskMove1457)]⟩,
     ⟨(blockIndex 165), (blockIndex 180), mark165, mark180, template459, [
       (EN.Certificate.SharedKeys.v20172, maskMove657), (EN.Certificate.SharedKeys.v23808,
       maskMove1457)]⟩,
     ⟨(blockIndex 165), (blockIndex 181), mark165, mark181, template460, [
       (EN.Certificate.SharedKeys.v20314, maskMove661), (EN.Certificate.SharedKeys.v23871,
       maskMove1462)]⟩,
     ⟨(blockIndex 165), (blockIndex 182), mark165, mark182, template460, [
       (EN.Certificate.SharedKeys.v20318, maskMove661), (EN.Certificate.SharedKeys.v23874,
       maskMove1462)]⟩,
     ⟨(blockIndex 165), (blockIndex 184), mark165, mark184, template460, [
       (EN.Certificate.SharedKeys.v20315, maskMove661), (EN.Certificate.SharedKeys.v23873,
       maskMove1462)]⟩,
     ⟨(blockIndex 165), (blockIndex 185), mark165, mark185, template460, [
       (EN.Certificate.SharedKeys.v20316, maskMove661), (EN.Certificate.SharedKeys.v23872,
       maskMove1462)]⟩,
     ⟨(blockIndex 165), (blockIndex 186), mark165, mark186, template460, [
       (EN.Certificate.SharedKeys.v20320, maskMove661), (EN.Certificate.SharedKeys.v23876,
       maskMove1462)]⟩,
     ⟨(blockIndex 165), (blockIndex 188), mark165, mark188, template460, [
       (EN.Certificate.SharedKeys.v20319, maskMove661), (EN.Certificate.SharedKeys.v23875,
       maskMove1462)]⟩,
     ⟨(blockIndex 165), (blockIndex 189), mark165, mark189, template460, [
       (EN.Certificate.SharedKeys.v20321, maskMove661), (EN.Certificate.SharedKeys.v23877,
       maskMove1462)]⟩,
     ⟨(blockIndex 165), (blockIndex 190), mark165, mark190, template461, [
       (EN.Certificate.SharedKeys.v27565, maskMove671), (EN.Certificate.SharedKeys.v32370,
       maskMove1474)]⟩,
     ⟨(blockIndex 165), (blockIndex 191), mark165, mark191, template461, [
       (EN.Certificate.SharedKeys.v27566, maskMove671), (EN.Certificate.SharedKeys.v32372,
       maskMove1474)]⟩,
     ⟨(blockIndex 165), (blockIndex 192), mark165, mark192, template461, [
       (EN.Certificate.SharedKeys.v27567, maskMove671), (EN.Certificate.SharedKeys.v32373,
       maskMove1474)]⟩,
     ⟨(blockIndex 165), (blockIndex 193), mark165, mark193, template461, [
       (EN.Certificate.SharedKeys.v27556, maskMove671), (EN.Certificate.SharedKeys.v32371,
       maskMove1474)]⟩,
     ⟨(blockIndex 165), (blockIndex 194), mark165, mark194, template461, [
       (EN.Certificate.SharedKeys.v27571, maskMove671), (EN.Certificate.SharedKeys.v32374,
       maskMove1474)]⟩,
     ⟨(blockIndex 165), (blockIndex 195), mark165, mark195, template461, [
       (EN.Certificate.SharedKeys.v27572, maskMove671), (EN.Certificate.SharedKeys.v32375,
       maskMove1474)]⟩,
     ⟨(blockIndex 165), (blockIndex 196), mark165, mark196, template461, [
       (EN.Certificate.SharedKeys.v27573, maskMove671), (EN.Certificate.SharedKeys.v32377,
       maskMove1474)]⟩,
     ⟨(blockIndex 165), (blockIndex 197), mark165, mark197, template461, [
       (EN.Certificate.SharedKeys.v27569, maskMove671), (EN.Certificate.SharedKeys.v32376,
       maskMove1474)]⟩,
     ⟨(blockIndex 165), (blockIndex 198), mark165, mark198, template462, [
       (EN.Certificate.SharedKeys.v27690, maskMove673), (EN.Certificate.SharedKeys.v32466,
       maskMove1477)]⟩,
     ⟨(blockIndex 165), (blockIndex 199), mark165, mark199, template462, [
       (EN.Certificate.SharedKeys.v27693, maskMove673), (EN.Certificate.SharedKeys.v32469,
       maskMove1477)]⟩,
     ⟨(blockIndex 165), (blockIndex 200), mark165, mark200, template462, [
       (EN.Certificate.SharedKeys.v27695, maskMove673), (EN.Certificate.SharedKeys.v32470,
       maskMove1477)]⟩,
     ⟨(blockIndex 165), (blockIndex 201), mark165, mark201, template462, [
       (EN.Certificate.SharedKeys.v27691, maskMove673), (EN.Certificate.SharedKeys.v32468,
       maskMove1477)]⟩,
     ⟨(blockIndex 165), (blockIndex 202), mark165, mark202, template462, [
       (EN.Certificate.SharedKeys.v27692, maskMove673), (EN.Certificate.SharedKeys.v32467,
       maskMove1477)]⟩,
     ⟨(blockIndex 165), (blockIndex 203), mark165, mark203, template462, [
       (EN.Certificate.SharedKeys.v27696, maskMove673), (EN.Certificate.SharedKeys.v32471,
       maskMove1477)]⟩,
     ⟨(blockIndex 165), (blockIndex 204), mark165, mark204, template462, [
       (EN.Certificate.SharedKeys.v27697, maskMove673), (EN.Certificate.SharedKeys.v32472,
       maskMove1477)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives18944
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives18976


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0011

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0012

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0014

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 165), (blockIndex 205), mark165, mark205, template462, [
      (EN.Certificate.SharedKeys.v27700, maskMove673), (EN.Certificate.SharedKeys.v32474,
      maskMove1477)]⟩,
     ⟨(blockIndex 165), (blockIndex 206), mark165, mark206, template462, [
       (EN.Certificate.SharedKeys.v27698, maskMove673), (EN.Certificate.SharedKeys.v32473,
       maskMove1477)]⟩,
     ⟨(blockIndex 165), (blockIndex 207), mark165, mark207, template463, [
       (EN.Certificate.SharedKeys.v28588, maskMove681), (EN.Certificate.SharedKeys.v32900,
       maskMove1485)]⟩,
     ⟨(blockIndex 165), (blockIndex 208), mark165, mark208, template463, [
       (EN.Certificate.SharedKeys.v28590, maskMove681), (EN.Certificate.SharedKeys.v32902,
       maskMove1485)]⟩,
     ⟨(blockIndex 165), (blockIndex 209), mark165, mark209, template463, [
       (EN.Certificate.SharedKeys.v28592, maskMove681), (EN.Certificate.SharedKeys.v32903,
       maskMove1485)]⟩,
     ⟨(blockIndex 165), (blockIndex 210), mark165, mark210, template463, [
       (EN.Certificate.SharedKeys.v28589, maskMove681), (EN.Certificate.SharedKeys.v32901,
       maskMove1485)]⟩,
     ⟨(blockIndex 165), (blockIndex 211), mark165, mark211, template463, [
       (EN.Certificate.SharedKeys.v28594, maskMove681), (EN.Certificate.SharedKeys.v32905,
       maskMove1485)]⟩,
     ⟨(blockIndex 165), (blockIndex 212), mark165, mark212, template463, [
       (EN.Certificate.SharedKeys.v28595, maskMove681), (EN.Certificate.SharedKeys.v32906,
       maskMove1485)]⟩,
     ⟨(blockIndex 165), (blockIndex 213), mark165, mark213, template463, [
       (EN.Certificate.SharedKeys.v28593, maskMove681), (EN.Certificate.SharedKeys.v32904,
       maskMove1485)]⟩,
     ⟨(blockIndex 165), (blockIndex 214), mark165, mark214, template463, [
       (EN.Certificate.SharedKeys.v28598, maskMove681), (EN.Certificate.SharedKeys.v32908,
       maskMove1485)]⟩,
     ⟨(blockIndex 165), (blockIndex 215), mark165, mark215, template463, [
       (EN.Certificate.SharedKeys.v28596, maskMove681), (EN.Certificate.SharedKeys.v32907,
       maskMove1485)]⟩,
     ⟨(blockIndex 165), (blockIndex 216), mark165, mark216, template464, [
       (EN.Certificate.SharedKeys.v28841, maskMove683), (EN.Certificate.SharedKeys.v33016,
       maskMove1488)]⟩,
     ⟨(blockIndex 165), (blockIndex 217), mark165, mark217, template464, [
       (EN.Certificate.SharedKeys.v28844, maskMove683), (EN.Certificate.SharedKeys.v33019,
       maskMove1488)]⟩,
     ⟨(blockIndex 165), (blockIndex 218), mark165, mark218, template464, [
       (EN.Certificate.SharedKeys.v28846, maskMove683), (EN.Certificate.SharedKeys.v33020,
       maskMove1488)]⟩,
     ⟨(blockIndex 165), (blockIndex 219), mark165, mark219, template464, [
       (EN.Certificate.SharedKeys.v28842, maskMove683), (EN.Certificate.SharedKeys.v33018,
       maskMove1488)]⟩,
     ⟨(blockIndex 165), (blockIndex 220), mark165, mark220, template464, [
       (EN.Certificate.SharedKeys.v28843, maskMove683), (EN.Certificate.SharedKeys.v33017,
       maskMove1488)]⟩,
     ⟨(blockIndex 165), (blockIndex 221), mark165, mark221, template464, [
       (EN.Certificate.SharedKeys.v28848, maskMove683), (EN.Certificate.SharedKeys.v33022,
       maskMove1488)]⟩,
     ⟨(blockIndex 165), (blockIndex 222), mark165, mark222, template464, [
       (EN.Certificate.SharedKeys.v28849, maskMove683), (EN.Certificate.SharedKeys.v33023,
       maskMove1488)]⟩,
     ⟨(blockIndex 165), (blockIndex 223), mark165, mark223, template464, [
       (EN.Certificate.SharedKeys.v28847, maskMove683), (EN.Certificate.SharedKeys.v33021,
       maskMove1488)]⟩,
     ⟨(blockIndex 165), (blockIndex 224), mark165, mark224, template464, [
       (EN.Certificate.SharedKeys.v28852, maskMove683), (EN.Certificate.SharedKeys.v33025,
       maskMove1488)]⟩,
     ⟨(blockIndex 165), (blockIndex 225), mark165, mark225, template464, [
       (EN.Certificate.SharedKeys.v28850, maskMove683), (EN.Certificate.SharedKeys.v33024,
       maskMove1488)]⟩,
     ⟨(blockIndex 165), (blockIndex 262), mark165, mark262, template465, [
       (EN.Certificate.SharedKeys.v35045, maskMove751), (EN.Certificate.SharedKeys.v35498,
       maskMove1550)]⟩,
     ⟨(blockIndex 165), (blockIndex 263), mark165, mark263, template465, [
       (EN.Certificate.SharedKeys.v35048, maskMove751), (EN.Certificate.SharedKeys.v35500,
       maskMove1550)]⟩,
     ⟨(blockIndex 165), (blockIndex 265), mark165, mark265, template465, [
       (EN.Certificate.SharedKeys.v35046, maskMove751), (EN.Certificate.SharedKeys.v35499,
       maskMove1550)]⟩,
     ⟨(blockIndex 165), (blockIndex 266), mark165, mark266, template465, [
       (EN.Certificate.SharedKeys.v35051, maskMove751), (EN.Certificate.SharedKeys.v35503,
       maskMove1550)]⟩,
     ⟨(blockIndex 165), (blockIndex 268), mark165, mark268, template465, [
       (EN.Certificate.SharedKeys.v35050, maskMove751), (EN.Certificate.SharedKeys.v35502,
       maskMove1550)]⟩,
     ⟨(blockIndex 165), (blockIndex 270), mark165, mark270, template465, [
       (EN.Certificate.SharedKeys.v35049, maskMove751), (EN.Certificate.SharedKeys.v35501,
       maskMove1550)]⟩,
     ⟨(blockIndex 165), (blockIndex 271), mark165, mark271, template466, [
       (EN.Certificate.SharedKeys.v35096, maskMove755), (EN.Certificate.SharedKeys.v35543,
       maskMove1555)]⟩,
     ⟨(blockIndex 165), (blockIndex 272), mark165, mark272, template466, [
       (EN.Certificate.SharedKeys.v35099, maskMove755), (EN.Certificate.SharedKeys.v35545,
       maskMove1555)]⟩,
     ⟨(blockIndex 165), (blockIndex 274), mark165, mark274, template466, [
       (EN.Certificate.SharedKeys.v35097, maskMove755), (EN.Certificate.SharedKeys.v35544,
       maskMove1555)]⟩,
     ⟨(blockIndex 165), (blockIndex 275), mark165, mark275, template466, [
       (EN.Certificate.SharedKeys.v35088, maskMove755), (EN.Certificate.SharedKeys.v35536,
       maskMove1555)]⟩,
     ⟨(blockIndex 165), (blockIndex 276), mark165, mark276, template466, [
       (EN.Certificate.SharedKeys.v35102, maskMove755), (EN.Certificate.SharedKeys.v35548,
       maskMove1555)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives18976
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives19008


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0011

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0012

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0014

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 165), (blockIndex 278), mark165, mark278, template466, [
      (EN.Certificate.SharedKeys.v35101, maskMove755), (EN.Certificate.SharedKeys.v35547,
      maskMove1555)]⟩,
     ⟨(blockIndex 165), (blockIndex 280), mark165, mark280, template466, [
       (EN.Certificate.SharedKeys.v35100, maskMove755), (EN.Certificate.SharedKeys.v35546,
       maskMove1555)]⟩,
     ⟨(blockIndex 165), (blockIndex 281), mark165, mark281, template467, [
       (EN.Certificate.SharedKeys.v35343, maskMove770), (EN.Certificate.SharedKeys.v35580,
       maskMove1570)]⟩,
     ⟨(blockIndex 165), (blockIndex 282), mark165, mark282, template467, [
       (EN.Certificate.SharedKeys.v35346, maskMove770), (EN.Certificate.SharedKeys.v35582,
       maskMove1570)]⟩,
     ⟨(blockIndex 165), (blockIndex 284), mark165, mark284, template467, [
       (EN.Certificate.SharedKeys.v35344, maskMove770), (EN.Certificate.SharedKeys.v35581,
       maskMove1570)]⟩,
     ⟨(blockIndex 165), (blockIndex 285), mark165, mark285, template467, [
       (EN.Certificate.SharedKeys.v35350, maskMove770), (EN.Certificate.SharedKeys.v35586,
       maskMove1570)]⟩,
     ⟨(blockIndex 165), (blockIndex 287), mark165, mark287, template467, [
       (EN.Certificate.SharedKeys.v35347, maskMove770), (EN.Certificate.SharedKeys.v35583,
       maskMove1570)]⟩,
     ⟨(blockIndex 165), (blockIndex 288), mark165, mark288, template467, [
       (EN.Certificate.SharedKeys.v35349, maskMove770), (EN.Certificate.SharedKeys.v35585,
       maskMove1570)]⟩,
     ⟨(blockIndex 165), (blockIndex 290), mark165, mark290, template467, [
       (EN.Certificate.SharedKeys.v35348, maskMove770), (EN.Certificate.SharedKeys.v35584,
       maskMove1570)]⟩,
     ⟨(blockIndex 165), (blockIndex 291), mark165, mark291, template468, [
       (EN.Certificate.SharedKeys.v35404, maskMove776), (EN.Certificate.SharedKeys.v35613,
       maskMove1578)]⟩,
     ⟨(blockIndex 165), (blockIndex 292), mark165, mark292, template468, [
       (EN.Certificate.SharedKeys.v35407, maskMove776), (EN.Certificate.SharedKeys.v35615,
       maskMove1578)]⟩,
     ⟨(blockIndex 165), (blockIndex 294), mark165, mark294, template468, [
       (EN.Certificate.SharedKeys.v35405, maskMove776), (EN.Certificate.SharedKeys.v35614,
       maskMove1578)]⟩,
     ⟨(blockIndex 165), (blockIndex 295), mark165, mark295, template468, [
       (EN.Certificate.SharedKeys.v35395, maskMove776), (EN.Certificate.SharedKeys.v35608,
       maskMove1578)]⟩,
     ⟨(blockIndex 165), (blockIndex 296), mark165, mark296, template468, [
       (EN.Certificate.SharedKeys.v35411, maskMove776), (EN.Certificate.SharedKeys.v35619,
       maskMove1578)]⟩,
     ⟨(blockIndex 165), (blockIndex 298), mark165, mark298, template468, [
       (EN.Certificate.SharedKeys.v35408, maskMove776), (EN.Certificate.SharedKeys.v35616,
       maskMove1578)]⟩,
     ⟨(blockIndex 165), (blockIndex 299), mark165, mark299, template468, [
       (EN.Certificate.SharedKeys.v35410, maskMove776), (EN.Certificate.SharedKeys.v35618,
       maskMove1578)]⟩,
     ⟨(blockIndex 165), (blockIndex 301), mark165, mark301, template468, [
       (EN.Certificate.SharedKeys.v35409, maskMove776), (EN.Certificate.SharedKeys.v35617,
       maskMove1578)]⟩,
     ⟨(blockIndex 166), (blockIndex 166), mark166, mark166, template458, [
       (EN.Certificate.SharedKeys.v19931, maskMove652), (EN.Certificate.SharedKeys.v23601,
       maskMove1449)]⟩,
     ⟨(blockIndex 166), (blockIndex 167), mark166, mark167, template458, [
       (EN.Certificate.SharedKeys.v19932, maskMove652), (EN.Certificate.SharedKeys.v23602,
       maskMove1449)]⟩,
     ⟨(blockIndex 166), (blockIndex 168), mark166, mark168, template458, [
       (EN.Certificate.SharedKeys.v19927, maskMove652), (EN.Certificate.SharedKeys.v23597,
       maskMove1449)]⟩,
     ⟨(blockIndex 166), (blockIndex 169), mark166, mark169, template458, [
       (EN.Certificate.SharedKeys.v19933, maskMove651), (EN.Certificate.SharedKeys.v23597,
       maskMove1452)]⟩,
     ⟨(blockIndex 166), (blockIndex 170), mark166, mark170, template458, [
       (EN.Certificate.SharedKeys.v19935, maskMove652), (EN.Certificate.SharedKeys.v23603,
       maskMove1449)]⟩,
     ⟨(blockIndex 166), (blockIndex 171), mark166, mark171, template458, [
       (EN.Certificate.SharedKeys.v19936, maskMove652), (EN.Certificate.SharedKeys.v23604,
       maskMove1449)]⟩,
     ⟨(blockIndex 166), (blockIndex 172), mark166, mark172, template458, [
       (EN.Certificate.SharedKeys.v19934, maskMove653), (EN.Certificate.SharedKeys.v23605,
       maskMove1450)]⟩,
     ⟨(blockIndex 166), (blockIndex 173), mark166, mark173, template459, [
       (EN.Certificate.SharedKeys.v20169, maskMove657), (EN.Certificate.SharedKeys.v23805,
       maskMove1457)]⟩,
     ⟨(blockIndex 166), (blockIndex 174), mark166, mark174, template459, [
       (EN.Certificate.SharedKeys.v20187, maskMove657), (EN.Certificate.SharedKeys.v23818,
       maskMove1457)]⟩,
     ⟨(blockIndex 166), (blockIndex 175), mark166, mark175, template459, [
       (EN.Certificate.SharedKeys.v20188, maskMove657), (EN.Certificate.SharedKeys.v23819,
       maskMove1457)]⟩,
     ⟨(blockIndex 166), (blockIndex 176), mark166, mark176, template459, [
       (EN.Certificate.SharedKeys.v20176, maskMove657), (EN.Certificate.SharedKeys.v23812,
       maskMove1457)]⟩,
     ⟨(blockIndex 166), (blockIndex 177), mark166, mark177, template459, [
       (EN.Certificate.SharedKeys.v20190, maskMove657), (EN.Certificate.SharedKeys.v23821,
       maskMove1457)]⟩,
     ⟨(blockIndex 166), (blockIndex 178), mark166, mark178, template459, [
       (EN.Certificate.SharedKeys.v20191, maskMove657), (EN.Certificate.SharedKeys.v23822,
       maskMove1457)]⟩,
     ⟨(blockIndex 166), (blockIndex 179), mark166, mark179, template459, [
       (EN.Certificate.SharedKeys.v20189, maskMove657), (EN.Certificate.SharedKeys.v23820,
       maskMove1457)]⟩,
     ⟨(blockIndex 166), (blockIndex 180), mark166, mark180, template459, [
       (EN.Certificate.SharedKeys.v20192, maskMove657), (EN.Certificate.SharedKeys.v23823,
       maskMove1457)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives19008
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives19040


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0011

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0014

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 166), (blockIndex 181), mark166, mark181, template460, [
      (EN.Certificate.SharedKeys.v20318, maskMove661), (EN.Certificate.SharedKeys.v23874,
      maskMove1462)]⟩,
     ⟨(blockIndex 166), (blockIndex 182), mark166, mark182, template460, [
       (EN.Certificate.SharedKeys.v20344, maskMove661), (EN.Certificate.SharedKeys.v23894,
       maskMove1462)]⟩,
     ⟨(blockIndex 166), (blockIndex 183), mark166, mark183, template460, [
       (EN.Certificate.SharedKeys.v20345, maskMove661), (EN.Certificate.SharedKeys.v23895,
       maskMove1462)]⟩,
     ⟨(blockIndex 166), (blockIndex 184), mark166, mark184, template460, [
       (EN.Certificate.SharedKeys.v20326, maskMove661), (EN.Certificate.SharedKeys.v23888,
       maskMove1462)]⟩,
     ⟨(blockIndex 166), (blockIndex 185), mark166, mark185, template460, [
       (EN.Certificate.SharedKeys.v20333, maskMove661), (EN.Certificate.SharedKeys.v23881,
       maskMove1462)]⟩,
     ⟨(blockIndex 166), (blockIndex 186), mark166, mark186, template460, [
       (EN.Certificate.SharedKeys.v20347, maskMove661), (EN.Certificate.SharedKeys.v23897,
       maskMove1462)]⟩,
     ⟨(blockIndex 166), (blockIndex 187), mark166, mark187, template460, [
       (EN.Certificate.SharedKeys.v20348, maskMove661), (EN.Certificate.SharedKeys.v23898,
       maskMove1462)]⟩,
     ⟨(blockIndex 166), (blockIndex 188), mark166, mark188, template460, [
       (EN.Certificate.SharedKeys.v20346, maskMove661), (EN.Certificate.SharedKeys.v23896,
       maskMove1462)]⟩,
     ⟨(blockIndex 166), (blockIndex 189), mark166, mark189, template460, [
       (EN.Certificate.SharedKeys.v20349, maskMove661), (EN.Certificate.SharedKeys.v23899,
       maskMove1462)]⟩,
     ⟨(blockIndex 166), (blockIndex 190), mark166, mark190, template461, [
       (EN.Certificate.SharedKeys.v27566, maskMove671), (EN.Certificate.SharedKeys.v32372,
       maskMove1474)]⟩,
     ⟨(blockIndex 166), (blockIndex 191), mark166, mark191, template461, [
       (EN.Certificate.SharedKeys.v27574, maskMove671), (EN.Certificate.SharedKeys.v32389,
       maskMove1474)]⟩,
     ⟨(blockIndex 166), (blockIndex 192), mark166, mark192, template461, [
       (EN.Certificate.SharedKeys.v27575, maskMove671), (EN.Certificate.SharedKeys.v32390,
       maskMove1474)]⟩,
     ⟨(blockIndex 166), (blockIndex 193), mark166, mark193, template461, [
       (EN.Certificate.SharedKeys.v27557, maskMove671), (EN.Certificate.SharedKeys.v32381,
       maskMove1474)]⟩,
     ⟨(blockIndex 166), (blockIndex 194), mark166, mark194, template461, [
       (EN.Certificate.SharedKeys.v27579, maskMove671), (EN.Certificate.SharedKeys.v32391,
       maskMove1474)]⟩,
     ⟨(blockIndex 166), (blockIndex 195), mark166, mark195, template461, [
       (EN.Certificate.SharedKeys.v27580, maskMove671), (EN.Certificate.SharedKeys.v32392,
       maskMove1474)]⟩,
     ⟨(blockIndex 166), (blockIndex 196), mark166, mark196, template461, [
       (EN.Certificate.SharedKeys.v27581, maskMove671), (EN.Certificate.SharedKeys.v32394,
       maskMove1474)]⟩,
     ⟨(blockIndex 166), (blockIndex 197), mark166, mark197, template461, [
       (EN.Certificate.SharedKeys.v27577, maskMove671), (EN.Certificate.SharedKeys.v32393,
       maskMove1474)]⟩,
     ⟨(blockIndex 166), (blockIndex 198), mark166, mark198, template462, [
       (EN.Certificate.SharedKeys.v27693, maskMove673), (EN.Certificate.SharedKeys.v32469,
       maskMove1477)]⟩,
     ⟨(blockIndex 166), (blockIndex 199), mark166, mark199, template462, [
       (EN.Certificate.SharedKeys.v27701, maskMove674), (EN.Certificate.SharedKeys.v32495,
       maskMove1477)]⟩,
     ⟨(blockIndex 166), (blockIndex 200), mark166, mark200, template462, [
       (EN.Certificate.SharedKeys.v27703, maskMove674), (EN.Certificate.SharedKeys.v32496,
       maskMove1477)]⟩,
     ⟨(blockIndex 166), (blockIndex 201), mark166, mark201, template462, [
       (EN.Certificate.SharedKeys.v27692, maskMove674), (EN.Certificate.SharedKeys.v32487,
       maskMove1477)]⟩,
     ⟨(blockIndex 166), (blockIndex 202), mark166, mark202, template462, [
       (EN.Certificate.SharedKeys.v27702, maskMove673), (EN.Certificate.SharedKeys.v32478,
       maskMove1477)]⟩,
     ⟨(blockIndex 166), (blockIndex 203), mark166, mark203, template462, [
       (EN.Certificate.SharedKeys.v27707, maskMove674), (EN.Certificate.SharedKeys.v32497,
       maskMove1477)]⟩,
     ⟨(blockIndex 166), (blockIndex 204), mark166, mark204, template462, [
       (EN.Certificate.SharedKeys.v27708, maskMove674), (EN.Certificate.SharedKeys.v32498,
       maskMove1477)]⟩,
     ⟨(blockIndex 166), (blockIndex 205), mark166, mark205, template462, [
       (EN.Certificate.SharedKeys.v27709, maskMove674), (EN.Certificate.SharedKeys.v32500,
       maskMove1477)]⟩,
     ⟨(blockIndex 166), (blockIndex 206), mark166, mark206, template462, [
       (EN.Certificate.SharedKeys.v27705, maskMove674), (EN.Certificate.SharedKeys.v32499,
       maskMove1477)]⟩,
     ⟨(blockIndex 166), (blockIndex 207), mark166, mark207, template463, [
       (EN.Certificate.SharedKeys.v28590, maskMove681), (EN.Certificate.SharedKeys.v32902,
       maskMove1485)]⟩,
     ⟨(blockIndex 166), (blockIndex 208), mark166, mark208, template463, [
       (EN.Certificate.SharedKeys.v28609, maskMove681), (EN.Certificate.SharedKeys.v32921,
       maskMove1485)]⟩,
     ⟨(blockIndex 166), (blockIndex 209), mark166, mark209, template463, [
       (EN.Certificate.SharedKeys.v28611, maskMove681), (EN.Certificate.SharedKeys.v32922,
       maskMove1485)]⟩,
     ⟨(blockIndex 166), (blockIndex 210), mark166, mark210, template463, [
       (EN.Certificate.SharedKeys.v28600, maskMove681), (EN.Certificate.SharedKeys.v32912,
       maskMove1485)]⟩,
     ⟨(blockIndex 166), (blockIndex 211), mark166, mark211, template463, [
       (EN.Certificate.SharedKeys.v28613, maskMove681), (EN.Certificate.SharedKeys.v32924,
       maskMove1485)]⟩,
     ⟨(blockIndex 166), (blockIndex 212), mark166, mark212, template463, [
       (EN.Certificate.SharedKeys.v28614, maskMove681), (EN.Certificate.SharedKeys.v32925,
       maskMove1485)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives19040
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives19072


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0011

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0014

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 166), (blockIndex 213), mark166, mark213, template463, [
      (EN.Certificate.SharedKeys.v28612, maskMove681), (EN.Certificate.SharedKeys.v32923,
      maskMove1485)]⟩,
     ⟨(blockIndex 166), (blockIndex 214), mark166, mark214, template463, [
       (EN.Certificate.SharedKeys.v28617, maskMove681), (EN.Certificate.SharedKeys.v32927,
       maskMove1485)]⟩,
     ⟨(blockIndex 166), (blockIndex 215), mark166, mark215, template463, [
       (EN.Certificate.SharedKeys.v28615, maskMove681), (EN.Certificate.SharedKeys.v32926,
       maskMove1485)]⟩,
     ⟨(blockIndex 166), (blockIndex 216), mark166, mark216, template464, [
       (EN.Certificate.SharedKeys.v28844, maskMove683), (EN.Certificate.SharedKeys.v33019,
       maskMove1488)]⟩,
     ⟨(blockIndex 166), (blockIndex 217), mark166, mark217, template464, [
       (EN.Certificate.SharedKeys.v28874, maskMove683), (EN.Certificate.SharedKeys.v33048,
       maskMove1488)]⟩,
     ⟨(blockIndex 166), (blockIndex 218), mark166, mark218, template464, [
       (EN.Certificate.SharedKeys.v28876, maskMove683), (EN.Certificate.SharedKeys.v33049,
       maskMove1488)]⟩,
     ⟨(blockIndex 166), (blockIndex 219), mark166, mark219, template464, [
       (EN.Certificate.SharedKeys.v28855, maskMove683), (EN.Certificate.SharedKeys.v33039,
       maskMove1488)]⟩,
     ⟨(blockIndex 166), (blockIndex 220), mark166, mark220, template464, [
       (EN.Certificate.SharedKeys.v28865, maskMove683), (EN.Certificate.SharedKeys.v33029,
       maskMove1488)]⟩,
     ⟨(blockIndex 166), (blockIndex 221), mark166, mark221, template464, [
       (EN.Certificate.SharedKeys.v28878, maskMove683), (EN.Certificate.SharedKeys.v33051,
       maskMove1488)]⟩,
     ⟨(blockIndex 166), (blockIndex 222), mark166, mark222, template464, [
       (EN.Certificate.SharedKeys.v28879, maskMove683), (EN.Certificate.SharedKeys.v33052,
       maskMove1488)]⟩,
     ⟨(blockIndex 166), (blockIndex 223), mark166, mark223, template464, [
       (EN.Certificate.SharedKeys.v28877, maskMove683), (EN.Certificate.SharedKeys.v33050,
       maskMove1488)]⟩,
     ⟨(blockIndex 166), (blockIndex 224), mark166, mark224, template464, [
       (EN.Certificate.SharedKeys.v28882, maskMove683), (EN.Certificate.SharedKeys.v33054,
       maskMove1488)]⟩,
     ⟨(blockIndex 166), (blockIndex 225), mark166, mark225, template464, [
       (EN.Certificate.SharedKeys.v28880, maskMove683), (EN.Certificate.SharedKeys.v33053,
       maskMove1488)]⟩,
     ⟨(blockIndex 166), (blockIndex 226), mark166, mark226, template469, [
       (EN.Certificate.SharedKeys.v27567, maskMove706), (EN.Certificate.SharedKeys.v32373,
       maskMove1510)]⟩,
     ⟨(blockIndex 166), (blockIndex 227), mark166, mark227, template469, [
       (EN.Certificate.SharedKeys.v27582, maskMove706), (EN.Certificate.SharedKeys.v32396,
       maskMove1510)]⟩,
     ⟨(blockIndex 166), (blockIndex 228), mark166, mark228, template469, [
       (EN.Certificate.SharedKeys.v27575, maskMove706), (EN.Certificate.SharedKeys.v32390,
       maskMove1510)]⟩,
     ⟨(blockIndex 166), (blockIndex 229), mark166, mark229, template469, [
       (EN.Certificate.SharedKeys.v27558, maskMove706), (EN.Certificate.SharedKeys.v32382,
       maskMove1510)]⟩,
     ⟨(blockIndex 166), (blockIndex 230), mark166, mark230, template469, [
       (EN.Certificate.SharedKeys.v27587, maskMove706), (EN.Certificate.SharedKeys.v32398,
       maskMove1510)]⟩,
     ⟨(blockIndex 166), (blockIndex 231), mark166, mark231, template469, [
       (EN.Certificate.SharedKeys.v27586, maskMove706), (EN.Certificate.SharedKeys.v32397,
       maskMove1510)]⟩,
     ⟨(blockIndex 166), (blockIndex 232), mark166, mark232, template469, [
       (EN.Certificate.SharedKeys.v27588, maskMove706), (EN.Certificate.SharedKeys.v32400,
       maskMove1510)]⟩,
     ⟨(blockIndex 166), (blockIndex 233), mark166, mark233, template469, [
       (EN.Certificate.SharedKeys.v27584, maskMove706), (EN.Certificate.SharedKeys.v32399,
       maskMove1510)]⟩,
     ⟨(blockIndex 166), (blockIndex 234), mark166, mark234, template470, [
       (EN.Certificate.SharedKeys.v27695, maskMove708), (EN.Certificate.SharedKeys.v32470,
       maskMove1512)]⟩,
     ⟨(blockIndex 166), (blockIndex 235), mark166, mark235, template470, [
       (EN.Certificate.SharedKeys.v27710, maskMove709), (EN.Certificate.SharedKeys.v32502,
       maskMove1512)]⟩,
     ⟨(blockIndex 166), (blockIndex 236), mark166, mark236, template470, [
       (EN.Certificate.SharedKeys.v27703, maskMove709), (EN.Certificate.SharedKeys.v32496,
       maskMove1512)]⟩,
     ⟨(blockIndex 166), (blockIndex 237), mark166, mark237, template470, [
       (EN.Certificate.SharedKeys.v27694, maskMove709), (EN.Certificate.SharedKeys.v32488,
       maskMove1512)]⟩,
     ⟨(blockIndex 166), (blockIndex 238), mark166, mark238, template470, [
       (EN.Certificate.SharedKeys.v27704, maskMove708), (EN.Certificate.SharedKeys.v32479,
       maskMove1512)]⟩,
     ⟨(blockIndex 166), (blockIndex 239), mark166, mark239, template470, [
       (EN.Certificate.SharedKeys.v27715, maskMove709), (EN.Certificate.SharedKeys.v32504,
       maskMove1512)]⟩,
     ⟨(blockIndex 166), (blockIndex 240), mark166, mark240, template470, [
       (EN.Certificate.SharedKeys.v27714, maskMove709), (EN.Certificate.SharedKeys.v32503,
       maskMove1512)]⟩,
     ⟨(blockIndex 166), (blockIndex 241), mark166, mark241, template470, [
       (EN.Certificate.SharedKeys.v27716, maskMove709), (EN.Certificate.SharedKeys.v32506,
       maskMove1512)]⟩,
     ⟨(blockIndex 166), (blockIndex 242), mark166, mark242, template470, [
       (EN.Certificate.SharedKeys.v27712, maskMove709), (EN.Certificate.SharedKeys.v32505,
       maskMove1512)]⟩,
     ⟨(blockIndex 166), (blockIndex 243), mark166, mark243, template471, [
       (EN.Certificate.SharedKeys.v28592, maskMove716), (EN.Certificate.SharedKeys.v32903,
       maskMove1519)]⟩,
     ⟨(blockIndex 166), (blockIndex 244), mark166, mark244, template471, [
       (EN.Certificate.SharedKeys.v28626, maskMove716), (EN.Certificate.SharedKeys.v32929,
       maskMove1519)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives19072
end
end
end

section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives19104


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0011

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0012

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0014

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 166), (blockIndex 245), mark166, mark245, template471, [
      (EN.Certificate.SharedKeys.v28611, maskMove716), (EN.Certificate.SharedKeys.v32922,
      maskMove1519)]⟩,
     ⟨(blockIndex 166), (blockIndex 246), mark166, mark246, template471, [
       (EN.Certificate.SharedKeys.v28602, maskMove716), (EN.Certificate.SharedKeys.v32913,
       maskMove1519)]⟩,
     ⟨(blockIndex 166), (blockIndex 247), mark166, mark247, template471, [
       (EN.Certificate.SharedKeys.v28629, maskMove716), (EN.Certificate.SharedKeys.v32932,
       maskMove1519)]⟩,
     ⟨(blockIndex 166), (blockIndex 248), mark166, mark248, template471, [
       (EN.Certificate.SharedKeys.v28628, maskMove716), (EN.Certificate.SharedKeys.v32931,
       maskMove1519)]⟩,
     ⟨(blockIndex 166), (blockIndex 249), mark166, mark249, template471, [
       (EN.Certificate.SharedKeys.v28627, maskMove716), (EN.Certificate.SharedKeys.v32930,
       maskMove1519)]⟩,
     ⟨(blockIndex 166), (blockIndex 250), mark166, mark250, template471, [
       (EN.Certificate.SharedKeys.v28632, maskMove716), (EN.Certificate.SharedKeys.v32934,
       maskMove1519)]⟩,
     ⟨(blockIndex 166), (blockIndex 251), mark166, mark251, template471, [
       (EN.Certificate.SharedKeys.v28630, maskMove716), (EN.Certificate.SharedKeys.v32933,
       maskMove1519)]⟩,
     ⟨(blockIndex 166), (blockIndex 252), mark166, mark252, template472, [
       (EN.Certificate.SharedKeys.v28846, maskMove718), (EN.Certificate.SharedKeys.v33020,
       maskMove1521)]⟩,
     ⟨(blockIndex 166), (blockIndex 253), mark166, mark253, template472, [
       (EN.Certificate.SharedKeys.v28891, maskMove718), (EN.Certificate.SharedKeys.v33056,
       maskMove1521)]⟩,
     ⟨(blockIndex 166), (blockIndex 254), mark166, mark254, template472, [
       (EN.Certificate.SharedKeys.v28876, maskMove718), (EN.Certificate.SharedKeys.v33049,
       maskMove1521)]⟩,
     ⟨(blockIndex 166), (blockIndex 255), mark166, mark255, template472, [
       (EN.Certificate.SharedKeys.v28857, maskMove718), (EN.Certificate.SharedKeys.v33040,
       maskMove1521)]⟩,
     ⟨(blockIndex 166), (blockIndex 256), mark166, mark256, template472, [
       (EN.Certificate.SharedKeys.v28867, maskMove718), (EN.Certificate.SharedKeys.v33030,
       maskMove1521)]⟩,
     ⟨(blockIndex 166), (blockIndex 257), mark166, mark257, template472, [
       (EN.Certificate.SharedKeys.v28894, maskMove718), (EN.Certificate.SharedKeys.v33059,
       maskMove1521)]⟩,
     ⟨(blockIndex 166), (blockIndex 258), mark166, mark258, template472, [
       (EN.Certificate.SharedKeys.v28893, maskMove718), (EN.Certificate.SharedKeys.v33058,
       maskMove1521)]⟩,
     ⟨(blockIndex 166), (blockIndex 259), mark166, mark259, template472, [
       (EN.Certificate.SharedKeys.v28892, maskMove718), (EN.Certificate.SharedKeys.v33057,
       maskMove1521)]⟩,
     ⟨(blockIndex 166), (blockIndex 260), mark166, mark260, template472, [
       (EN.Certificate.SharedKeys.v28897, maskMove718), (EN.Certificate.SharedKeys.v33061,
       maskMove1521)]⟩,
     ⟨(blockIndex 166), (blockIndex 261), mark166, mark261, template472, [
       (EN.Certificate.SharedKeys.v28895, maskMove718), (EN.Certificate.SharedKeys.v33060,
       maskMove1521)]⟩,
     ⟨(blockIndex 166), (blockIndex 262), mark166, mark262, template465, [
       (EN.Certificate.SharedKeys.v35048, maskMove751), (EN.Certificate.SharedKeys.v35500,
       maskMove1550)]⟩,
     ⟨(blockIndex 166), (blockIndex 263), mark166, mark263, template465, [
       (EN.Certificate.SharedKeys.v35066, maskMove751), (EN.Certificate.SharedKeys.v35513,
       maskMove1550)]⟩,
     ⟨(blockIndex 166), (blockIndex 264), mark166, mark264, template465, [
       (EN.Certificate.SharedKeys.v35067, maskMove751), (EN.Certificate.SharedKeys.v35514,
       maskMove1550)]⟩,
     ⟨(blockIndex 166), (blockIndex 265), mark166, mark265, template465, [
       (EN.Certificate.SharedKeys.v35055, maskMove751), (EN.Certificate.SharedKeys.v35507,
       maskMove1550)]⟩,
     ⟨(blockIndex 166), (blockIndex 266), mark166, mark266, template465, [
       (EN.Certificate.SharedKeys.v35071, maskMove751), (EN.Certificate.SharedKeys.v35518,
       maskMove1550)]⟩,
     ⟨(blockIndex 166), (blockIndex 267), mark166, mark267, template465, [
       (EN.Certificate.SharedKeys.v35072, maskMove751), (EN.Certificate.SharedKeys.v35519,
       maskMove1550)]⟩,
     ⟨(blockIndex 166), (blockIndex 268), mark166, mark268, template465, [
       (EN.Certificate.SharedKeys.v35069, maskMove751), (EN.Certificate.SharedKeys.v35516,
       maskMove1550)]⟩,
     ⟨(blockIndex 166), (blockIndex 269), mark166, mark269, template465, [
       (EN.Certificate.SharedKeys.v35070, maskMove751), (EN.Certificate.SharedKeys.v35517,
       maskMove1550)]⟩,
     ⟨(blockIndex 166), (blockIndex 270), mark166, mark270, template465, [
       (EN.Certificate.SharedKeys.v35068, maskMove751), (EN.Certificate.SharedKeys.v35515,
       maskMove1550)]⟩,
     ⟨(blockIndex 166), (blockIndex 271), mark166, mark271, template466, [
       (EN.Certificate.SharedKeys.v35099, maskMove755), (EN.Certificate.SharedKeys.v35545,
       maskMove1555)]⟩,
     ⟨(blockIndex 166), (blockIndex 272), mark166, mark272, template466, [
       (EN.Certificate.SharedKeys.v35117, maskMove755), (EN.Certificate.SharedKeys.v35558,
       maskMove1555)]⟩,
     ⟨(blockIndex 166), (blockIndex 273), mark166, mark273, template466, [
       (EN.Certificate.SharedKeys.v35118, maskMove755), (EN.Certificate.SharedKeys.v35559,
       maskMove1555)]⟩,
     ⟨(blockIndex 166), (blockIndex 274), mark166, mark274, template466, [
       (EN.Certificate.SharedKeys.v35106, maskMove755), (EN.Certificate.SharedKeys.v35552,
       maskMove1555)]⟩,
     ⟨(blockIndex 166), (blockIndex 275), mark166, mark275, template466, [
       (EN.Certificate.SharedKeys.v35091, maskMove755), (EN.Certificate.SharedKeys.v35538,
       maskMove1555)]⟩,
     ⟨(blockIndex 166), (blockIndex 276), mark166, mark276, template466, [
       (EN.Certificate.SharedKeys.v35122, maskMove755), (EN.Certificate.SharedKeys.v35563,
       maskMove1555)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives19104
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives19136


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0011

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0012

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0014

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 166), (blockIndex 277), mark166, mark277, template466, [
      (EN.Certificate.SharedKeys.v35123, maskMove755), (EN.Certificate.SharedKeys.v35564,
      maskMove1555)]⟩,
     ⟨(blockIndex 166), (blockIndex 278), mark166, mark278, template466, [
       (EN.Certificate.SharedKeys.v35120, maskMove755), (EN.Certificate.SharedKeys.v35561,
       maskMove1555)]⟩,
     ⟨(blockIndex 166), (blockIndex 279), mark166, mark279, template466, [
       (EN.Certificate.SharedKeys.v35121, maskMove755), (EN.Certificate.SharedKeys.v35562,
       maskMove1555)]⟩,
     ⟨(blockIndex 166), (blockIndex 280), mark166, mark280, template466, [
       (EN.Certificate.SharedKeys.v35119, maskMove755), (EN.Certificate.SharedKeys.v35560,
       maskMove1555)]⟩,
     ⟨(blockIndex 166), (blockIndex 281), mark166, mark281, template467, [
       (EN.Certificate.SharedKeys.v35346, maskMove770), (EN.Certificate.SharedKeys.v35582,
       maskMove1570)]⟩,
     ⟨(blockIndex 166), (blockIndex 282), mark166, mark282, template467, [
       (EN.Certificate.SharedKeys.v35367, maskMove770), (EN.Certificate.SharedKeys.v35596,
       maskMove1570)]⟩,
     ⟨(blockIndex 166), (blockIndex 283), mark166, mark283, template467, [
       (EN.Certificate.SharedKeys.v35368, maskMove770), (EN.Certificate.SharedKeys.v35597,
       maskMove1570)]⟩,
     ⟨(blockIndex 166), (blockIndex 284), mark166, mark284, template467, [
       (EN.Certificate.SharedKeys.v35354, maskMove770), (EN.Certificate.SharedKeys.v35590,
       maskMove1570)]⟩,
     ⟨(blockIndex 166), (blockIndex 285), mark166, mark285, template467, [
       (EN.Certificate.SharedKeys.v35373, maskMove770), (EN.Certificate.SharedKeys.v35600,
       maskMove1570)]⟩,
     ⟨(blockIndex 166), (blockIndex 286), mark166, mark286, template467, [
       (EN.Certificate.SharedKeys.v35374, maskMove770), (EN.Certificate.SharedKeys.v35601,
       maskMove1570)]⟩,
     ⟨(blockIndex 166), (blockIndex 287), mark166, mark287, template467, [
       (EN.Certificate.SharedKeys.v35369, maskMove770), (EN.Certificate.SharedKeys.v35585,
       maskMove1573)]⟩,
     ⟨(blockIndex 166), (blockIndex 288), mark166, mark288, template467, [
       (EN.Certificate.SharedKeys.v35371, maskMove770), (EN.Certificate.SharedKeys.v35598,
       maskMove1570)]⟩,
     ⟨(blockIndex 166), (blockIndex 289), mark166, mark289, template467, [
       (EN.Certificate.SharedKeys.v35372, maskMove770), (EN.Certificate.SharedKeys.v35599,
       maskMove1570)]⟩,
     ⟨(blockIndex 166), (blockIndex 290), mark166, mark290, template467, [
       (EN.Certificate.SharedKeys.v35370, maskMove770), (EN.Certificate.SharedKeys.v35593,
       maskMove1573)]⟩,
     ⟨(blockIndex 166), (blockIndex 291), mark166, mark291, template468, [
       (EN.Certificate.SharedKeys.v35407, maskMove776), (EN.Certificate.SharedKeys.v35615,
       maskMove1578)]⟩,
     ⟨(blockIndex 166), (blockIndex 292), mark166, mark292, template468, [
       (EN.Certificate.SharedKeys.v35428, maskMove776), (EN.Certificate.SharedKeys.v35629,
       maskMove1578)]⟩,
     ⟨(blockIndex 166), (blockIndex 293), mark166, mark293, template468, [
       (EN.Certificate.SharedKeys.v35429, maskMove776), (EN.Certificate.SharedKeys.v35630,
       maskMove1578)]⟩,
     ⟨(blockIndex 166), (blockIndex 294), mark166, mark294, template468, [
       (EN.Certificate.SharedKeys.v35415, maskMove776), (EN.Certificate.SharedKeys.v35623,
       maskMove1578)]⟩,
     ⟨(blockIndex 166), (blockIndex 295), mark166, mark295, template468, [
       (EN.Certificate.SharedKeys.v35398, maskMove776), (EN.Certificate.SharedKeys.v35610,
       maskMove1578)]⟩,
     ⟨(blockIndex 166), (blockIndex 296), mark166, mark296, template468, [
       (EN.Certificate.SharedKeys.v35434, maskMove776), (EN.Certificate.SharedKeys.v35633,
       maskMove1578)]⟩,
     ⟨(blockIndex 166), (blockIndex 297), mark166, mark297, template468, [
       (EN.Certificate.SharedKeys.v35435, maskMove776), (EN.Certificate.SharedKeys.v35634,
       maskMove1578)]⟩,
     ⟨(blockIndex 166), (blockIndex 298), mark166, mark298, template468, [
       (EN.Certificate.SharedKeys.v35430, maskMove776), (EN.Certificate.SharedKeys.v35618,
       maskMove1581)]⟩,
     ⟨(blockIndex 166), (blockIndex 299), mark166, mark299, template468, [
       (EN.Certificate.SharedKeys.v35432, maskMove776), (EN.Certificate.SharedKeys.v35631,
       maskMove1578)]⟩,
     ⟨(blockIndex 166), (blockIndex 300), mark166, mark300, template468, [
       (EN.Certificate.SharedKeys.v35433, maskMove776), (EN.Certificate.SharedKeys.v35632,
       maskMove1578)]⟩,
     ⟨(blockIndex 166), (blockIndex 301), mark166, mark301, template468, [
       (EN.Certificate.SharedKeys.v35431, maskMove776), (EN.Certificate.SharedKeys.v35626,
       maskMove1581)]⟩,
     ⟨(blockIndex 168), (blockIndex 168), mark168, mark168, template458, [
       (EN.Certificate.SharedKeys.v19925, maskMove652), (EN.Certificate.SharedKeys.v23595,
       maskMove1449)]⟩,
     ⟨(blockIndex 168), (blockIndex 169), mark168, mark169, template458, [
       (EN.Certificate.SharedKeys.v19928, maskMove654), (EN.Certificate.SharedKeys.v23596,
       maskMove1450)]⟩,
     ⟨(blockIndex 168), (blockIndex 170), mark168, mark170, template458, [
       (EN.Certificate.SharedKeys.v19930, maskMove652), (EN.Certificate.SharedKeys.v23598,
       maskMove1449)]⟩,
     ⟨(blockIndex 168), (blockIndex 172), mark168, mark172, template458, [
       (EN.Certificate.SharedKeys.v19929, maskMove654), (EN.Certificate.SharedKeys.v23599,
       maskMove1450)]⟩,
     ⟨(blockIndex 168), (blockIndex 173), mark168, mark173, template459, [
       (EN.Certificate.SharedKeys.v20167, maskMove657), (EN.Certificate.SharedKeys.v23804,
       maskMove1457)]⟩,
     ⟨(blockIndex 168), (blockIndex 174), mark168, mark174, template459, [
       (EN.Certificate.SharedKeys.v20176, maskMove657), (EN.Certificate.SharedKeys.v23812,
       maskMove1457)]⟩,
     ⟨(blockIndex 168), (blockIndex 176), mark168, mark176, template459, [
       (EN.Certificate.SharedKeys.v20174, maskMove657), (EN.Certificate.SharedKeys.v23810,
       maskMove1457)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives19136
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives19168


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0011

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0014

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 168), (blockIndex 177), mark168, mark177, template459, [
      (EN.Certificate.SharedKeys.v20178, maskMove657), (EN.Certificate.SharedKeys.v23814,
      maskMove1457)]⟩,
     ⟨(blockIndex 168), (blockIndex 179), mark168, mark179, template459, [
       (EN.Certificate.SharedKeys.v20177, maskMove657), (EN.Certificate.SharedKeys.v23813,
       maskMove1457)]⟩,
     ⟨(blockIndex 168), (blockIndex 180), mark168, mark180, template459, [
       (EN.Certificate.SharedKeys.v20179, maskMove657), (EN.Certificate.SharedKeys.v23815,
       maskMove1457)]⟩,
     ⟨(blockIndex 168), (blockIndex 181), mark168, mark181, template460, [
       (EN.Certificate.SharedKeys.v20315, maskMove661), (EN.Certificate.SharedKeys.v23873,
       maskMove1462)]⟩,
     ⟨(blockIndex 168), (blockIndex 182), mark168, mark182, template460, [
       (EN.Certificate.SharedKeys.v20326, maskMove661), (EN.Certificate.SharedKeys.v23888,
       maskMove1462)]⟩,
     ⟨(blockIndex 168), (blockIndex 184), mark168, mark184, template460, [
       (EN.Certificate.SharedKeys.v20323, maskMove661), (EN.Certificate.SharedKeys.v23886,
       maskMove1462)]⟩,
     ⟨(blockIndex 168), (blockIndex 185), mark168, mark185, template460, [
       (EN.Certificate.SharedKeys.v20324, maskMove661), (EN.Certificate.SharedKeys.v23880,
       maskMove1462)]⟩,
     ⟨(blockIndex 168), (blockIndex 186), mark168, mark186, template460, [
       (EN.Certificate.SharedKeys.v20328, maskMove661), (EN.Certificate.SharedKeys.v23890,
       maskMove1462)]⟩,
     ⟨(blockIndex 168), (blockIndex 188), mark168, mark188, template460, [
       (EN.Certificate.SharedKeys.v20327, maskMove661), (EN.Certificate.SharedKeys.v23889,
       maskMove1462)]⟩,
     ⟨(blockIndex 168), (blockIndex 189), mark168, mark189, template460, [
       (EN.Certificate.SharedKeys.v20329, maskMove661), (EN.Certificate.SharedKeys.v23891,
       maskMove1462)]⟩,
     ⟨(blockIndex 168), (blockIndex 190), mark168, mark190, template461, [
       (EN.Certificate.SharedKeys.v27556, maskMove671), (EN.Certificate.SharedKeys.v32371,
       maskMove1474)]⟩,
     ⟨(blockIndex 168), (blockIndex 191), mark168, mark191, template461, [
       (EN.Certificate.SharedKeys.v27557, maskMove671), (EN.Certificate.SharedKeys.v32381,
       maskMove1474)]⟩,
     ⟨(blockIndex 168), (blockIndex 192), mark168, mark192, template461, [
       (EN.Certificate.SharedKeys.v27558, maskMove671), (EN.Certificate.SharedKeys.v32382,
       maskMove1474)]⟩,
     ⟨(blockIndex 168), (blockIndex 193), mark168, mark193, template461, [
       (EN.Certificate.SharedKeys.v27555, maskMove671), (EN.Certificate.SharedKeys.v32379,
       maskMove1474)]⟩,
     ⟨(blockIndex 168), (blockIndex 194), mark168, mark194, template461, [
       (EN.Certificate.SharedKeys.v27562, maskMove671), (EN.Certificate.SharedKeys.v32383,
       maskMove1474)]⟩,
     ⟨(blockIndex 168), (blockIndex 195), mark168, mark195, template461, [
       (EN.Certificate.SharedKeys.v27563, maskMove671), (EN.Certificate.SharedKeys.v32384,
       maskMove1474)]⟩,
     ⟨(blockIndex 168), (blockIndex 196), mark168, mark196, template461, [
       (EN.Certificate.SharedKeys.v27564, maskMove671), (EN.Certificate.SharedKeys.v32387,
       maskMove1474)]⟩,
     ⟨(blockIndex 168), (blockIndex 197), mark168, mark197, template461, [
       (EN.Certificate.SharedKeys.v27560, maskMove671), (EN.Certificate.SharedKeys.v32385,
       maskMove1474)]⟩,
     ⟨(blockIndex 168), (blockIndex 198), mark168, mark198, template462, [
       (EN.Certificate.SharedKeys.v27691, maskMove673), (EN.Certificate.SharedKeys.v32468,
       maskMove1477)]⟩,
     ⟨(blockIndex 168), (blockIndex 199), mark168, mark199, template462, [
       (EN.Certificate.SharedKeys.v27692, maskMove674), (EN.Certificate.SharedKeys.v32487,
       maskMove1477)]⟩,
     ⟨(blockIndex 168), (blockIndex 200), mark168, mark200, template462, [
       (EN.Certificate.SharedKeys.v27694, maskMove674), (EN.Certificate.SharedKeys.v32488,
       maskMove1477)]⟩,
     ⟨(blockIndex 168), (blockIndex 201), mark168, mark201, template462, [
       (EN.Certificate.SharedKeys.v27690, maskMove674), (EN.Certificate.SharedKeys.v32485,
       maskMove1477)]⟩,
     ⟨(blockIndex 168), (blockIndex 202), mark168, mark202, template462, [
       (EN.Certificate.SharedKeys.v27693, maskMove674), (EN.Certificate.SharedKeys.v32477,
       maskMove1477)]⟩,
     ⟨(blockIndex 168), (blockIndex 203), mark168, mark203, template462, [
       (EN.Certificate.SharedKeys.v27698, maskMove674), (EN.Certificate.SharedKeys.v32489,
       maskMove1477)]⟩,
     ⟨(blockIndex 168), (blockIndex 204), mark168, mark204, template462, [
       (EN.Certificate.SharedKeys.v27699, maskMove674), (EN.Certificate.SharedKeys.v32490,
       maskMove1477)]⟩,
     ⟨(blockIndex 168), (blockIndex 205), mark168, mark205, template462, [
       (EN.Certificate.SharedKeys.v27700, maskMove674), (EN.Certificate.SharedKeys.v32493,
       maskMove1477)]⟩,
     ⟨(blockIndex 168), (blockIndex 206), mark168, mark206, template462, [
       (EN.Certificate.SharedKeys.v27696, maskMove674), (EN.Certificate.SharedKeys.v32491,
       maskMove1477)]⟩,
     ⟨(blockIndex 168), (blockIndex 207), mark168, mark207, template463, [
       (EN.Certificate.SharedKeys.v28589, maskMove681), (EN.Certificate.SharedKeys.v32901,
       maskMove1485)]⟩,
     ⟨(blockIndex 168), (blockIndex 208), mark168, mark208, template463, [
       (EN.Certificate.SharedKeys.v28600, maskMove681), (EN.Certificate.SharedKeys.v32912,
       maskMove1485)]⟩,
     ⟨(blockIndex 168), (blockIndex 209), mark168, mark209, template463, [
       (EN.Certificate.SharedKeys.v28602, maskMove681), (EN.Certificate.SharedKeys.v32913,
       maskMove1485)]⟩,
     ⟨(blockIndex 168), (blockIndex 210), mark168, mark210, template463, [
       (EN.Certificate.SharedKeys.v28599, maskMove681), (EN.Certificate.SharedKeys.v32910,
       maskMove1485)]⟩,
     ⟨(blockIndex 168), (blockIndex 211), mark168, mark211, template463, [
       (EN.Certificate.SharedKeys.v28604, maskMove681), (EN.Certificate.SharedKeys.v32915,
       maskMove1485)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives19168
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives1920


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0001

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 12), (blockIndex 37), mark12, mark37, template41, [
      (EN.Certificate.SharedKeys.v04435, maskMove10)]⟩,
     ⟨(blockIndex 12), (blockIndex 39), mark12, mark39, template41, [
       (EN.Certificate.SharedKeys.v04435, maskMove13)]⟩,
     ⟨(blockIndex 12), (blockIndex 40), mark12, mark40, template42, [
       (EN.Certificate.SharedKeys.v01496, maskMove1)]⟩,
     ⟨(blockIndex 12), (blockIndex 41), mark12, mark41, template43, [
       (EN.Certificate.SharedKeys.v05282, maskMove16)]⟩,
     ⟨(blockIndex 12), (blockIndex 42), mark12, mark42, template42, [
       (EN.Certificate.SharedKeys.v01575, maskMove0)]⟩,
     ⟨(blockIndex 12), (blockIndex 43), mark12, mark43, template43, [
       (EN.Certificate.SharedKeys.v05240, maskMove16)]⟩,
     ⟨(blockIndex 12), (blockIndex 44), mark12, mark44, template42, [
       (EN.Certificate.SharedKeys.v01574, maskMove1)]⟩,
     ⟨(blockIndex 12), (blockIndex 45), mark12, mark45, template43, [
       (EN.Certificate.SharedKeys.v05317, maskMove16)]⟩,
     ⟨(blockIndex 12), (blockIndex 46), mark12, mark46, template42, [
       (EN.Certificate.SharedKeys.v01633, maskMove1)]⟩,
     ⟨(blockIndex 12), (blockIndex 47), mark12, mark47, template43, [
       (EN.Certificate.SharedKeys.v05345, maskMove16)]⟩,
     ⟨(blockIndex 12), (blockIndex 48), mark12, mark48, template42, [
       (EN.Certificate.SharedKeys.v01654, maskMove0)]⟩,
     ⟨(blockIndex 12), (blockIndex 49), mark12, mark49, template43, [
       (EN.Certificate.SharedKeys.v05352, maskMove16)]⟩,
     ⟨(blockIndex 12), (blockIndex 50), mark12, mark50, template42, [
       (EN.Certificate.SharedKeys.v01653, maskMove1)]⟩,
     ⟨(blockIndex 12), (blockIndex 51), mark12, mark51, template43, [
       (EN.Certificate.SharedKeys.v05366, maskMove16)]⟩,
     ⟨(blockIndex 12), (blockIndex 52), mark12, mark52, template43, [
       (EN.Certificate.SharedKeys.v05359, maskMove16)]⟩,
     ⟨(blockIndex 12), (blockIndex 53), mark12, mark53, template44, [
       (EN.Certificate.SharedKeys.v05718, maskMove17)]⟩,
     ⟨(blockIndex 12), (blockIndex 54), mark12, mark54, template44, [
       (EN.Certificate.SharedKeys.v05718, maskMove18)]⟩,
     ⟨(blockIndex 12), (blockIndex 55), mark12, mark55, template44, [
       (EN.Certificate.SharedKeys.v05758, maskMove18)]⟩,
     ⟨(blockIndex 12), (blockIndex 56), mark12, mark56, template44, [
       (EN.Certificate.SharedKeys.v05784, maskMove17)]⟩,
     ⟨(blockIndex 12), (blockIndex 57), mark12, mark57, template44, [
       (EN.Certificate.SharedKeys.v05758, maskMove17)]⟩,
     ⟨(blockIndex 12), (blockIndex 58), mark12, mark58, template44, [
       (EN.Certificate.SharedKeys.v05789, maskMove17)]⟩,
     ⟨(blockIndex 12), (blockIndex 59), mark12, mark59, template44, [
       (EN.Certificate.SharedKeys.v05796, maskMove17)]⟩,
     ⟨(blockIndex 12), (blockIndex 60), mark12, mark60, template44, [
       (EN.Certificate.SharedKeys.v05796, maskMove18)]⟩,
     ⟨(blockIndex 12), (blockIndex 61), mark12, mark61, template45, [
       (EN.Certificate.SharedKeys.v06430, maskMove19)]⟩,
     ⟨(blockIndex 12), (blockIndex 62), mark12, mark62, template45, [
       (EN.Certificate.SharedKeys.v06479, maskMove19)]⟩,
     ⟨(blockIndex 12), (blockIndex 63), mark12, mark63, template45, [
       (EN.Certificate.SharedKeys.v06521, maskMove19)]⟩,
     ⟨(blockIndex 12), (blockIndex 64), mark12, mark64, template45, [
       (EN.Certificate.SharedKeys.v06556, maskMove19)]⟩,
     ⟨(blockIndex 12), (blockIndex 65), mark12, mark65, template45, [
       (EN.Certificate.SharedKeys.v06563, maskMove19)]⟩,
     ⟨(blockIndex 12), (blockIndex 66), mark12, mark66, template45, [
       (EN.Certificate.SharedKeys.v06577, maskMove19)]⟩,
     ⟨(blockIndex 12), (blockIndex 67), mark12, mark67, template45, [
       (EN.Certificate.SharedKeys.v06570, maskMove19)]⟩,
     ⟨(blockIndex 12), (blockIndex 68), mark12, mark68, template45, [
       (EN.Certificate.SharedKeys.v06584, maskMove19)]⟩,
     ⟨(blockIndex 12), (blockIndex 69), mark12, mark69, template46, [
       (EN.Certificate.SharedKeys.v06835, maskMove20)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives1920
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives19200


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0011

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0012

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0014

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 168), (blockIndex 212), mark168, mark212, template463, [
      (EN.Certificate.SharedKeys.v28605, maskMove681), (EN.Certificate.SharedKeys.v32916,
      maskMove1485)]⟩,
     ⟨(blockIndex 168), (blockIndex 213), mark168, mark213, template463, [
       (EN.Certificate.SharedKeys.v28603, maskMove681), (EN.Certificate.SharedKeys.v32914,
       maskMove1485)]⟩,
     ⟨(blockIndex 168), (blockIndex 214), mark168, mark214, template463, [
       (EN.Certificate.SharedKeys.v28608, maskMove681), (EN.Certificate.SharedKeys.v32919,
       maskMove1485)]⟩,
     ⟨(blockIndex 168), (blockIndex 215), mark168, mark215, template463, [
       (EN.Certificate.SharedKeys.v28606, maskMove681), (EN.Certificate.SharedKeys.v32917,
       maskMove1485)]⟩,
     ⟨(blockIndex 168), (blockIndex 216), mark168, mark216, template464, [
       (EN.Certificate.SharedKeys.v28842, maskMove683), (EN.Certificate.SharedKeys.v33018,
       maskMove1488)]⟩,
     ⟨(blockIndex 168), (blockIndex 217), mark168, mark217, template464, [
       (EN.Certificate.SharedKeys.v28855, maskMove683), (EN.Certificate.SharedKeys.v33039,
       maskMove1488)]⟩,
     ⟨(blockIndex 168), (blockIndex 218), mark168, mark218, template464, [
       (EN.Certificate.SharedKeys.v28857, maskMove683), (EN.Certificate.SharedKeys.v33040,
       maskMove1488)]⟩,
     ⟨(blockIndex 168), (blockIndex 219), mark168, mark219, template464, [
       (EN.Certificate.SharedKeys.v28853, maskMove683), (EN.Certificate.SharedKeys.v33037,
       maskMove1488)]⟩,
     ⟨(blockIndex 168), (blockIndex 220), mark168, mark220, template464, [
       (EN.Certificate.SharedKeys.v28854, maskMove683), (EN.Certificate.SharedKeys.v33028,
       maskMove1488)]⟩,
     ⟨(blockIndex 168), (blockIndex 221), mark168, mark221, template464, [
       (EN.Certificate.SharedKeys.v28859, maskMove683), (EN.Certificate.SharedKeys.v33042,
       maskMove1488)]⟩,
     ⟨(blockIndex 168), (blockIndex 222), mark168, mark222, template464, [
       (EN.Certificate.SharedKeys.v28860, maskMove683), (EN.Certificate.SharedKeys.v33043,
       maskMove1488)]⟩,
     ⟨(blockIndex 168), (blockIndex 223), mark168, mark223, template464, [
       (EN.Certificate.SharedKeys.v28858, maskMove683), (EN.Certificate.SharedKeys.v33041,
       maskMove1488)]⟩,
     ⟨(blockIndex 168), (blockIndex 224), mark168, mark224, template464, [
       (EN.Certificate.SharedKeys.v28863, maskMove683), (EN.Certificate.SharedKeys.v33046,
       maskMove1488)]⟩,
     ⟨(blockIndex 168), (blockIndex 225), mark168, mark225, template464, [
       (EN.Certificate.SharedKeys.v28861, maskMove683), (EN.Certificate.SharedKeys.v33044,
       maskMove1488)]⟩,
     ⟨(blockIndex 168), (blockIndex 262), mark168, mark262, template465, [
       (EN.Certificate.SharedKeys.v35046, maskMove751), (EN.Certificate.SharedKeys.v35499,
       maskMove1550)]⟩,
     ⟨(blockIndex 168), (blockIndex 263), mark168, mark263, template465, [
       (EN.Certificate.SharedKeys.v35055, maskMove751), (EN.Certificate.SharedKeys.v35507,
       maskMove1550)]⟩,
     ⟨(blockIndex 168), (blockIndex 265), mark168, mark265, template465, [
       (EN.Certificate.SharedKeys.v35053, maskMove751), (EN.Certificate.SharedKeys.v35505,
       maskMove1550)]⟩,
     ⟨(blockIndex 168), (blockIndex 266), mark168, mark266, template465, [
       (EN.Certificate.SharedKeys.v35058, maskMove751), (EN.Certificate.SharedKeys.v35511,
       maskMove1550)]⟩,
     ⟨(blockIndex 168), (blockIndex 268), mark168, mark268, template465, [
       (EN.Certificate.SharedKeys.v35057, maskMove751), (EN.Certificate.SharedKeys.v35510,
       maskMove1550)]⟩,
     ⟨(blockIndex 168), (blockIndex 270), mark168, mark270, template465, [
       (EN.Certificate.SharedKeys.v35056, maskMove751), (EN.Certificate.SharedKeys.v35508,
       maskMove1550)]⟩,
     ⟨(blockIndex 168), (blockIndex 271), mark168, mark271, template466, [
       (EN.Certificate.SharedKeys.v35097, maskMove755), (EN.Certificate.SharedKeys.v35544,
       maskMove1555)]⟩,
     ⟨(blockIndex 168), (blockIndex 272), mark168, mark272, template466, [
       (EN.Certificate.SharedKeys.v35106, maskMove755), (EN.Certificate.SharedKeys.v35552,
       maskMove1555)]⟩,
     ⟨(blockIndex 168), (blockIndex 274), mark168, mark274, template466, [
       (EN.Certificate.SharedKeys.v35104, maskMove755), (EN.Certificate.SharedKeys.v35550,
       maskMove1555)]⟩,
     ⟨(blockIndex 168), (blockIndex 275), mark168, mark275, template466, [
       (EN.Certificate.SharedKeys.v35089, maskMove755), (EN.Certificate.SharedKeys.v35537,
       maskMove1555)]⟩,
     ⟨(blockIndex 168), (blockIndex 276), mark168, mark276, template466, [
       (EN.Certificate.SharedKeys.v35109, maskMove755), (EN.Certificate.SharedKeys.v35556,
       maskMove1555)]⟩,
     ⟨(blockIndex 168), (blockIndex 278), mark168, mark278, template466, [
       (EN.Certificate.SharedKeys.v35108, maskMove755), (EN.Certificate.SharedKeys.v35555,
       maskMove1555)]⟩,
     ⟨(blockIndex 168), (blockIndex 280), mark168, mark280, template466, [
       (EN.Certificate.SharedKeys.v35107, maskMove755), (EN.Certificate.SharedKeys.v35553,
       maskMove1555)]⟩,
     ⟨(blockIndex 168), (blockIndex 281), mark168, mark281, template467, [
       (EN.Certificate.SharedKeys.v35344, maskMove770), (EN.Certificate.SharedKeys.v35581,
       maskMove1570)]⟩,
     ⟨(blockIndex 168), (blockIndex 282), mark168, mark282, template467, [
       (EN.Certificate.SharedKeys.v35354, maskMove770), (EN.Certificate.SharedKeys.v35590,
       maskMove1570)]⟩,
     ⟨(blockIndex 168), (blockIndex 284), mark168, mark284, template467, [
       (EN.Certificate.SharedKeys.v35352, maskMove770), (EN.Certificate.SharedKeys.v35588,
       maskMove1570)]⟩,
     ⟨(blockIndex 168), (blockIndex 285), mark168, mark285, template467, [
       (EN.Certificate.SharedKeys.v35358, maskMove770), (EN.Certificate.SharedKeys.v35594,
       maskMove1570)]⟩,
     ⟨(blockIndex 168), (blockIndex 287), mark168, mark287, template467, [
       (EN.Certificate.SharedKeys.v35355, maskMove770), (EN.Certificate.SharedKeys.v35584,
       maskMove1573)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives19200
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives19232


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0011

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0012

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0014

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 168), (blockIndex 288), mark168, mark288, template467, [
      (EN.Certificate.SharedKeys.v35357, maskMove770), (EN.Certificate.SharedKeys.v35593,
      maskMove1570)]⟩,
     ⟨(blockIndex 168), (blockIndex 290), mark168, mark290, template467, [
       (EN.Certificate.SharedKeys.v35356, maskMove770), (EN.Certificate.SharedKeys.v35591,
       maskMove1570)]⟩,
     ⟨(blockIndex 168), (blockIndex 291), mark168, mark291, template468, [
       (EN.Certificate.SharedKeys.v35405, maskMove776), (EN.Certificate.SharedKeys.v35614,
       maskMove1578)]⟩,
     ⟨(blockIndex 168), (blockIndex 292), mark168, mark292, template468, [
       (EN.Certificate.SharedKeys.v35415, maskMove776), (EN.Certificate.SharedKeys.v35623,
       maskMove1578)]⟩,
     ⟨(blockIndex 168), (blockIndex 294), mark168, mark294, template468, [
       (EN.Certificate.SharedKeys.v35413, maskMove776), (EN.Certificate.SharedKeys.v35621,
       maskMove1578)]⟩,
     ⟨(blockIndex 168), (blockIndex 295), mark168, mark295, template468, [
       (EN.Certificate.SharedKeys.v35396, maskMove776), (EN.Certificate.SharedKeys.v35609,
       maskMove1578)]⟩,
     ⟨(blockIndex 168), (blockIndex 296), mark168, mark296, template468, [
       (EN.Certificate.SharedKeys.v35419, maskMove776), (EN.Certificate.SharedKeys.v35627,
       maskMove1578)]⟩,
     ⟨(blockIndex 168), (blockIndex 298), mark168, mark298, template468, [
       (EN.Certificate.SharedKeys.v35416, maskMove776), (EN.Certificate.SharedKeys.v35617,
       maskMove1581)]⟩,
     ⟨(blockIndex 168), (blockIndex 299), mark168, mark299, template468, [
       (EN.Certificate.SharedKeys.v35418, maskMove776), (EN.Certificate.SharedKeys.v35626,
       maskMove1578)]⟩,
     ⟨(blockIndex 168), (blockIndex 301), mark168, mark301, template468, [
       (EN.Certificate.SharedKeys.v35417, maskMove776), (EN.Certificate.SharedKeys.v35624,
       maskMove1578)]⟩,
     ⟨(blockIndex 169), (blockIndex 169), mark169, mark169, template458, [
       (EN.Certificate.SharedKeys.v19932, maskMove650), (EN.Certificate.SharedKeys.v23596,
       maskMove1453)]⟩,
     ⟨(blockIndex 169), (blockIndex 170), mark169, mark170, template458, [
       (EN.Certificate.SharedKeys.v19934, maskMove650), (EN.Certificate.SharedKeys.v23598,
       maskMove1451)]⟩,
     ⟨(blockIndex 169), (blockIndex 172), mark169, mark172, template458, [
       (EN.Certificate.SharedKeys.v19936, maskMove650), (EN.Certificate.SharedKeys.v23600,
       maskMove1451)]⟩,
     ⟨(blockIndex 169), (blockIndex 173), mark169, mark173, template459, [
       (EN.Certificate.SharedKeys.v20168, maskMove657), (EN.Certificate.SharedKeys.v23804,
       maskMove1458)]⟩,
     ⟨(blockIndex 169), (blockIndex 174), mark169, mark174, template459, [
       (EN.Certificate.SharedKeys.v20182, maskMove657), (EN.Certificate.SharedKeys.v23812,
       maskMove1458)]⟩,
     ⟨(blockIndex 169), (blockIndex 176), mark169, mark176, template459, [
       (EN.Certificate.SharedKeys.v20175, maskMove657), (EN.Certificate.SharedKeys.v23811,
       maskMove1457)]⟩,
     ⟨(blockIndex 169), (blockIndex 177), mark169, mark177, template459, [
       (EN.Certificate.SharedKeys.v20184, maskMove657), (EN.Certificate.SharedKeys.v23814,
       maskMove1458)]⟩,
     ⟨(blockIndex 169), (blockIndex 179), mark169, mark179, template459, [
       (EN.Certificate.SharedKeys.v20183, maskMove657), (EN.Certificate.SharedKeys.v23813,
       maskMove1458)]⟩,
     ⟨(blockIndex 169), (blockIndex 180), mark169, mark180, template459, [
       (EN.Certificate.SharedKeys.v20185, maskMove657), (EN.Certificate.SharedKeys.v23816,
       maskMove1458)]⟩,
     ⟨(blockIndex 169), (blockIndex 181), mark169, mark181, template460, [
       (EN.Certificate.SharedKeys.v20317, maskMove661), (EN.Certificate.SharedKeys.v23873,
       maskMove1463)]⟩,
     ⟨(blockIndex 169), (blockIndex 182), mark169, mark182, template460, [
       (EN.Certificate.SharedKeys.v20339, maskMove661), (EN.Certificate.SharedKeys.v23888,
       maskMove1463)]⟩,
     ⟨(blockIndex 169), (blockIndex 184), mark169, mark184, template460, [
       (EN.Certificate.SharedKeys.v20325, maskMove661), (EN.Certificate.SharedKeys.v23887,
       maskMove1462)]⟩,
     ⟨(blockIndex 169), (blockIndex 185), mark169, mark185, template460, [
       (EN.Certificate.SharedKeys.v20332, maskMove661), (EN.Certificate.SharedKeys.v23880,
       maskMove1463)]⟩,
     ⟨(blockIndex 169), (blockIndex 186), mark169, mark186, template460, [
       (EN.Certificate.SharedKeys.v20341, maskMove661), (EN.Certificate.SharedKeys.v23890,
       maskMove1463)]⟩,
     ⟨(blockIndex 169), (blockIndex 188), mark169, mark188, template460, [
       (EN.Certificate.SharedKeys.v20340, maskMove661), (EN.Certificate.SharedKeys.v23889,
       maskMove1463)]⟩,
     ⟨(blockIndex 169), (blockIndex 189), mark169, mark189, template460, [
       (EN.Certificate.SharedKeys.v20342, maskMove661), (EN.Certificate.SharedKeys.v23892,
       maskMove1463)]⟩,
     ⟨(blockIndex 169), (blockIndex 190), mark169, mark190, template461, [
       (EN.Certificate.SharedKeys.v27568, maskMove671), (EN.Certificate.SharedKeys.v32371,
       maskMove1475)]⟩,
     ⟨(blockIndex 169), (blockIndex 191), mark169, mark191, template461, [
       (EN.Certificate.SharedKeys.v27576, maskMove671), (EN.Certificate.SharedKeys.v32381,
       maskMove1475)]⟩,
     ⟨(blockIndex 169), (blockIndex 192), mark169, mark192, template461, [
       (EN.Certificate.SharedKeys.v27583, maskMove671), (EN.Certificate.SharedKeys.v32382,
       maskMove1475)]⟩,
     ⟨(blockIndex 169), (blockIndex 193), mark169, mark193, template461, [
       (EN.Certificate.SharedKeys.v27559, maskMove671), (EN.Certificate.SharedKeys.v32380,
       maskMove1474)]⟩,
     ⟨(blockIndex 169), (blockIndex 194), mark169, mark194, template461, [
       (EN.Certificate.SharedKeys.v27592, maskMove671), (EN.Certificate.SharedKeys.v32383,
       maskMove1475)]⟩,
     ⟨(blockIndex 169), (blockIndex 195), mark169, mark195, template461, [
       (EN.Certificate.SharedKeys.v27593, maskMove671), (EN.Certificate.SharedKeys.v32384,
       maskMove1475)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives19232
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives19264


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0011

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0012

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0014

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 169), (blockIndex 196), mark169, mark196, template461, [
      (EN.Certificate.SharedKeys.v27594, maskMove671), (EN.Certificate.SharedKeys.v32387,
      maskMove1475)]⟩,
     ⟨(blockIndex 169), (blockIndex 197), mark169, mark197, template461, [
       (EN.Certificate.SharedKeys.v27590, maskMove671), (EN.Certificate.SharedKeys.v32386,
       maskMove1475)]⟩,
     ⟨(blockIndex 169), (blockIndex 198), mark169, mark198, template462, [
       (EN.Certificate.SharedKeys.v27694, maskMove673), (EN.Certificate.SharedKeys.v32468,
       maskMove1478)]⟩,
     ⟨(blockIndex 169), (blockIndex 199), mark169, mark199, template462, [
       (EN.Certificate.SharedKeys.v27704, maskMove674), (EN.Certificate.SharedKeys.v32487,
       maskMove1478)]⟩,
     ⟨(blockIndex 169), (blockIndex 200), mark169, mark200, template462, [
       (EN.Certificate.SharedKeys.v27711, maskMove673), (EN.Certificate.SharedKeys.v32488,
       maskMove1478)]⟩,
     ⟨(blockIndex 169), (blockIndex 201), mark169, mark201, template462, [
       (EN.Certificate.SharedKeys.v27695, maskMove674), (EN.Certificate.SharedKeys.v32486,
       maskMove1477)]⟩,
     ⟨(blockIndex 169), (blockIndex 202), mark169, mark202, template462, [
       (EN.Certificate.SharedKeys.v27703, maskMove673), (EN.Certificate.SharedKeys.v32477,
       maskMove1478)]⟩,
     ⟨(blockIndex 169), (blockIndex 203), mark169, mark203, template462, [
       (EN.Certificate.SharedKeys.v27712, maskMove673), (EN.Certificate.SharedKeys.v32489,
       maskMove1478)]⟩,
     ⟨(blockIndex 169), (blockIndex 204), mark169, mark204, template462, [
       (EN.Certificate.SharedKeys.v27713, maskMove673), (EN.Certificate.SharedKeys.v32490,
       maskMove1478)]⟩,
     ⟨(blockIndex 169), (blockIndex 205), mark169, mark205, template462, [
       (EN.Certificate.SharedKeys.v27716, maskMove673), (EN.Certificate.SharedKeys.v32493,
       maskMove1478)]⟩,
     ⟨(blockIndex 169), (blockIndex 206), mark169, mark206, template462, [
       (EN.Certificate.SharedKeys.v27714, maskMove673), (EN.Certificate.SharedKeys.v32492,
       maskMove1478)]⟩,
     ⟨(blockIndex 169), (blockIndex 207), mark169, mark207, template463, [
       (EN.Certificate.SharedKeys.v28591, maskMove681), (EN.Certificate.SharedKeys.v32901,
       maskMove1486)]⟩,
     ⟨(blockIndex 169), (blockIndex 208), mark169, mark208, template463, [
       (EN.Certificate.SharedKeys.v28610, maskMove681), (EN.Certificate.SharedKeys.v32912,
       maskMove1486)]⟩,
     ⟨(blockIndex 169), (blockIndex 209), mark169, mark209, template463, [
       (EN.Certificate.SharedKeys.v28619, maskMove681), (EN.Certificate.SharedKeys.v32913,
       maskMove1486)]⟩,
     ⟨(blockIndex 169), (blockIndex 210), mark169, mark210, template463, [
       (EN.Certificate.SharedKeys.v28601, maskMove681), (EN.Certificate.SharedKeys.v32911,
       maskMove1485)]⟩,
     ⟨(blockIndex 169), (blockIndex 211), mark169, mark211, template463, [
       (EN.Certificate.SharedKeys.v28621, maskMove681), (EN.Certificate.SharedKeys.v32915,
       maskMove1486)]⟩,
     ⟨(blockIndex 169), (blockIndex 212), mark169, mark212, template463, [
       (EN.Certificate.SharedKeys.v28622, maskMove681), (EN.Certificate.SharedKeys.v32916,
       maskMove1486)]⟩,
     ⟨(blockIndex 169), (blockIndex 213), mark169, mark213, template463, [
       (EN.Certificate.SharedKeys.v28620, maskMove681), (EN.Certificate.SharedKeys.v32914,
       maskMove1486)]⟩,
     ⟨(blockIndex 169), (blockIndex 214), mark169, mark214, template463, [
       (EN.Certificate.SharedKeys.v28625, maskMove681), (EN.Certificate.SharedKeys.v32919,
       maskMove1486)]⟩,
     ⟨(blockIndex 169), (blockIndex 215), mark169, mark215, template463, [
       (EN.Certificate.SharedKeys.v28623, maskMove681), (EN.Certificate.SharedKeys.v32918,
       maskMove1486)]⟩,
     ⟨(blockIndex 169), (blockIndex 216), mark169, mark216, template464, [
       (EN.Certificate.SharedKeys.v28845, maskMove683), (EN.Certificate.SharedKeys.v33018,
       maskMove1489)]⟩,
     ⟨(blockIndex 169), (blockIndex 217), mark169, mark217, template464, [
       (EN.Certificate.SharedKeys.v28875, maskMove683), (EN.Certificate.SharedKeys.v33039,
       maskMove1489)]⟩,
     ⟨(blockIndex 169), (blockIndex 218), mark169, mark218, template464, [
       (EN.Certificate.SharedKeys.v28884, maskMove683), (EN.Certificate.SharedKeys.v33040,
       maskMove1489)]⟩,
     ⟨(blockIndex 169), (blockIndex 219), mark169, mark219, template464, [
       (EN.Certificate.SharedKeys.v28856, maskMove683), (EN.Certificate.SharedKeys.v33038,
       maskMove1488)]⟩,
     ⟨(blockIndex 169), (blockIndex 220), mark169, mark220, template464, [
       (EN.Certificate.SharedKeys.v28866, maskMove683), (EN.Certificate.SharedKeys.v33028,
       maskMove1489)]⟩,
     ⟨(blockIndex 169), (blockIndex 221), mark169, mark221, template464, [
       (EN.Certificate.SharedKeys.v28886, maskMove683), (EN.Certificate.SharedKeys.v33042,
       maskMove1489)]⟩,
     ⟨(blockIndex 169), (blockIndex 222), mark169, mark222, template464, [
       (EN.Certificate.SharedKeys.v28887, maskMove683), (EN.Certificate.SharedKeys.v33043,
       maskMove1489)]⟩,
     ⟨(blockIndex 169), (blockIndex 223), mark169, mark223, template464, [
       (EN.Certificate.SharedKeys.v28885, maskMove683), (EN.Certificate.SharedKeys.v33041,
       maskMove1489)]⟩,
     ⟨(blockIndex 169), (blockIndex 224), mark169, mark224, template464, [
       (EN.Certificate.SharedKeys.v28890, maskMove683), (EN.Certificate.SharedKeys.v33046,
       maskMove1489)]⟩,
     ⟨(blockIndex 169), (blockIndex 225), mark169, mark225, template464, [
       (EN.Certificate.SharedKeys.v28888, maskMove683), (EN.Certificate.SharedKeys.v33045,
       maskMove1489)]⟩,
     ⟨(blockIndex 169), (blockIndex 262), mark169, mark262, template465, [
       (EN.Certificate.SharedKeys.v35047, maskMove751), (EN.Certificate.SharedKeys.v35499,
       maskMove1551)]⟩,
     ⟨(blockIndex 169), (blockIndex 263), mark169, mark263, template465, [
       (EN.Certificate.SharedKeys.v35061, maskMove751), (EN.Certificate.SharedKeys.v35507,
       maskMove1551)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives19264
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives19296


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0011

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0012

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0014

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 169), (blockIndex 265), mark169, mark265, template465, [
      (EN.Certificate.SharedKeys.v35054, maskMove751), (EN.Certificate.SharedKeys.v35506,
      maskMove1550)]⟩,
     ⟨(blockIndex 169), (blockIndex 266), mark169, mark266, template465, [
       (EN.Certificate.SharedKeys.v35064, maskMove751), (EN.Certificate.SharedKeys.v35511,
       maskMove1551)]⟩,
     ⟨(blockIndex 169), (blockIndex 268), mark169, mark268, template465, [
       (EN.Certificate.SharedKeys.v35063, maskMove751), (EN.Certificate.SharedKeys.v35510,
       maskMove1551)]⟩,
     ⟨(blockIndex 169), (blockIndex 270), mark169, mark270, template465, [
       (EN.Certificate.SharedKeys.v35062, maskMove751), (EN.Certificate.SharedKeys.v35509,
       maskMove1551)]⟩,
     ⟨(blockIndex 169), (blockIndex 271), mark169, mark271, template466, [
       (EN.Certificate.SharedKeys.v35098, maskMove755), (EN.Certificate.SharedKeys.v35544,
       maskMove1556)]⟩,
     ⟨(blockIndex 169), (blockIndex 272), mark169, mark272, template466, [
       (EN.Certificate.SharedKeys.v35112, maskMove755), (EN.Certificate.SharedKeys.v35552,
       maskMove1556)]⟩,
     ⟨(blockIndex 169), (blockIndex 274), mark169, mark274, template466, [
       (EN.Certificate.SharedKeys.v35105, maskMove755), (EN.Certificate.SharedKeys.v35551,
       maskMove1555)]⟩,
     ⟨(blockIndex 169), (blockIndex 275), mark169, mark275, template466, [
       (EN.Certificate.SharedKeys.v35090, maskMove755), (EN.Certificate.SharedKeys.v35537,
       maskMove1556)]⟩,
     ⟨(blockIndex 169), (blockIndex 276), mark169, mark276, template466, [
       (EN.Certificate.SharedKeys.v35115, maskMove755), (EN.Certificate.SharedKeys.v35556,
       maskMove1556)]⟩,
     ⟨(blockIndex 169), (blockIndex 278), mark169, mark278, template466, [
       (EN.Certificate.SharedKeys.v35114, maskMove755), (EN.Certificate.SharedKeys.v35555,
       maskMove1556)]⟩,
     ⟨(blockIndex 169), (blockIndex 280), mark169, mark280, template466, [
       (EN.Certificate.SharedKeys.v35113, maskMove755), (EN.Certificate.SharedKeys.v35554,
       maskMove1556)]⟩,
     ⟨(blockIndex 169), (blockIndex 281), mark169, mark281, template467, [
       (EN.Certificate.SharedKeys.v35345, maskMove770), (EN.Certificate.SharedKeys.v35581,
       maskMove1571)]⟩,
     ⟨(blockIndex 169), (blockIndex 282), mark169, mark282, template467, [
       (EN.Certificate.SharedKeys.v35361, maskMove770), (EN.Certificate.SharedKeys.v35590,
       maskMove1571)]⟩,
     ⟨(blockIndex 169), (blockIndex 284), mark169, mark284, template467, [
       (EN.Certificate.SharedKeys.v35353, maskMove770), (EN.Certificate.SharedKeys.v35589,
       maskMove1570)]⟩,
     ⟨(blockIndex 169), (blockIndex 285), mark169, mark285, template467, [
       (EN.Certificate.SharedKeys.v35365, maskMove770), (EN.Certificate.SharedKeys.v35594,
       maskMove1571)]⟩,
     ⟨(blockIndex 169), (blockIndex 287), mark169, mark287, template467, [
       (EN.Certificate.SharedKeys.v35362, maskMove770), (EN.Certificate.SharedKeys.v35584,
       maskMove1574)]⟩,
     ⟨(blockIndex 169), (blockIndex 288), mark169, mark288, template467, [
       (EN.Certificate.SharedKeys.v35364, maskMove770), (EN.Certificate.SharedKeys.v35593,
       maskMove1571)]⟩,
     ⟨(blockIndex 169), (blockIndex 290), mark169, mark290, template467, [
       (EN.Certificate.SharedKeys.v35363, maskMove770), (EN.Certificate.SharedKeys.v35592,
       maskMove1571)]⟩,
     ⟨(blockIndex 169), (blockIndex 291), mark169, mark291, template468, [
       (EN.Certificate.SharedKeys.v35406, maskMove776), (EN.Certificate.SharedKeys.v35614,
       maskMove1579)]⟩,
     ⟨(blockIndex 169), (blockIndex 292), mark169, mark292, template468, [
       (EN.Certificate.SharedKeys.v35422, maskMove776), (EN.Certificate.SharedKeys.v35623,
       maskMove1579)]⟩,
     ⟨(blockIndex 169), (blockIndex 294), mark169, mark294, template468, [
       (EN.Certificate.SharedKeys.v35414, maskMove776), (EN.Certificate.SharedKeys.v35622,
       maskMove1578)]⟩,
     ⟨(blockIndex 169), (blockIndex 295), mark169, mark295, template468, [
       (EN.Certificate.SharedKeys.v35397, maskMove776), (EN.Certificate.SharedKeys.v35609,
       maskMove1579)]⟩,
     ⟨(blockIndex 169), (blockIndex 296), mark169, mark296, template468, [
       (EN.Certificate.SharedKeys.v35426, maskMove776), (EN.Certificate.SharedKeys.v35627,
       maskMove1579)]⟩,
     ⟨(blockIndex 169), (blockIndex 298), mark169, mark298, template468, [
       (EN.Certificate.SharedKeys.v35423, maskMove776), (EN.Certificate.SharedKeys.v35617,
       maskMove1582)]⟩,
     ⟨(blockIndex 169), (blockIndex 299), mark169, mark299, template468, [
       (EN.Certificate.SharedKeys.v35425, maskMove776), (EN.Certificate.SharedKeys.v35626,
       maskMove1579)]⟩,
     ⟨(blockIndex 169), (blockIndex 301), mark169, mark301, template468, [
       (EN.Certificate.SharedKeys.v35424, maskMove776), (EN.Certificate.SharedKeys.v35625,
       maskMove1579)]⟩,
     ⟨(blockIndex 170), (blockIndex 170), mark170, mark170, template458, [
       (EN.Certificate.SharedKeys.v19937, maskMove650), (EN.Certificate.SharedKeys.v23606,
       maskMove1449)]⟩,
     ⟨(blockIndex 170), (blockIndex 171), mark170, mark171, template458, [
       (EN.Certificate.SharedKeys.v19938, maskMove650), (EN.Certificate.SharedKeys.v23607,
       maskMove1449)]⟩,
     ⟨(blockIndex 170), (blockIndex 172), mark170, mark172, template458, [
       (EN.Certificate.SharedKeys.v19939, maskMove651), (EN.Certificate.SharedKeys.v23608,
       maskMove1450)]⟩,
     ⟨(blockIndex 170), (blockIndex 173), mark170, mark173, template459, [
       (EN.Certificate.SharedKeys.v20171, maskMove657), (EN.Certificate.SharedKeys.v23807,
       maskMove1457)]⟩,
     ⟨(blockIndex 170), (blockIndex 174), mark170, mark174, template459, [
       (EN.Certificate.SharedKeys.v20190, maskMove657), (EN.Certificate.SharedKeys.v23821,
       maskMove1457)]⟩,
     ⟨(blockIndex 170), (blockIndex 175), mark170, mark175, template459, [
       (EN.Certificate.SharedKeys.v20191, maskMove658), (EN.Certificate.SharedKeys.v23822,
       maskMove1459)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives19296
end
end
end

section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives19328


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0011

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0014

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 170), (blockIndex 176), mark170, mark176, template459, [
      (EN.Certificate.SharedKeys.v20178, maskMove657), (EN.Certificate.SharedKeys.v23814,
      maskMove1457)]⟩,
     ⟨(blockIndex 170), (blockIndex 177), mark170, mark177, template459, [
       (EN.Certificate.SharedKeys.v20198, maskMove657), (EN.Certificate.SharedKeys.v23829,
       maskMove1457)]⟩,
     ⟨(blockIndex 170), (blockIndex 178), mark170, mark178, template459, [
       (EN.Certificate.SharedKeys.v20199, maskMove657), (EN.Certificate.SharedKeys.v23830,
       maskMove1457)]⟩,
     ⟨(blockIndex 170), (blockIndex 179), mark170, mark179, template459, [
       (EN.Certificate.SharedKeys.v20195, maskMove657), (EN.Certificate.SharedKeys.v23826,
       maskMove1457)]⟩,
     ⟨(blockIndex 170), (blockIndex 180), mark170, mark180, template459, [
       (EN.Certificate.SharedKeys.v20200, maskMove657), (EN.Certificate.SharedKeys.v23831,
       maskMove1457)]⟩,
     ⟨(blockIndex 170), (blockIndex 181), mark170, mark181, template460, [
       (EN.Certificate.SharedKeys.v20320, maskMove661), (EN.Certificate.SharedKeys.v23876,
       maskMove1462)]⟩,
     ⟨(blockIndex 170), (blockIndex 182), mark170, mark182, template460, [
       (EN.Certificate.SharedKeys.v20347, maskMove661), (EN.Certificate.SharedKeys.v23897,
       maskMove1462)]⟩,
     ⟨(blockIndex 170), (blockIndex 183), mark170, mark183, template460, [
       (EN.Certificate.SharedKeys.v20348, maskMove662), (EN.Certificate.SharedKeys.v23898,
       maskMove1464)]⟩,
     ⟨(blockIndex 170), (blockIndex 184), mark170, mark184, template460, [
       (EN.Certificate.SharedKeys.v20328, maskMove661), (EN.Certificate.SharedKeys.v23890,
       maskMove1462)]⟩,
     ⟨(blockIndex 170), (blockIndex 185), mark170, mark185, template460, [
       (EN.Certificate.SharedKeys.v20335, maskMove661), (EN.Certificate.SharedKeys.v23883,
       maskMove1462)]⟩,
     ⟨(blockIndex 170), (blockIndex 186), mark170, mark186, template460, [
       (EN.Certificate.SharedKeys.v20355, maskMove661), (EN.Certificate.SharedKeys.v23905,
       maskMove1462)]⟩,
     ⟨(blockIndex 170), (blockIndex 187), mark170, mark187, template460, [
       (EN.Certificate.SharedKeys.v20356, maskMove661), (EN.Certificate.SharedKeys.v23906,
       maskMove1462)]⟩,
     ⟨(blockIndex 170), (blockIndex 188), mark170, mark188, template460, [
       (EN.Certificate.SharedKeys.v20352, maskMove661), (EN.Certificate.SharedKeys.v23902,
       maskMove1462)]⟩,
     ⟨(blockIndex 170), (blockIndex 189), mark170, mark189, template460, [
       (EN.Certificate.SharedKeys.v20357, maskMove661), (EN.Certificate.SharedKeys.v23907,
       maskMove1462)]⟩,
     ⟨(blockIndex 170), (blockIndex 190), mark170, mark190, template461, [
       (EN.Certificate.SharedKeys.v27571, maskMove671), (EN.Certificate.SharedKeys.v32374,
       maskMove1474)]⟩,
     ⟨(blockIndex 170), (blockIndex 191), mark170, mark191, template461, [
       (EN.Certificate.SharedKeys.v27579, maskMove671), (EN.Certificate.SharedKeys.v32391,
       maskMove1474)]⟩,
     ⟨(blockIndex 170), (blockIndex 192), mark170, mark192, template461, [
       (EN.Certificate.SharedKeys.v27586, maskMove671), (EN.Certificate.SharedKeys.v32397,
       maskMove1474)]⟩,
     ⟨(blockIndex 170), (blockIndex 193), mark170, mark193, template461, [
       (EN.Certificate.SharedKeys.v27562, maskMove671), (EN.Certificate.SharedKeys.v32383,
       maskMove1474)]⟩,
     ⟨(blockIndex 170), (blockIndex 194), mark170, mark194, template461, [
       (EN.Certificate.SharedKeys.v27604, maskMove671), (EN.Certificate.SharedKeys.v32402,
       maskMove1474)]⟩,
     ⟨(blockIndex 170), (blockIndex 195), mark170, mark195, template461, [
       (EN.Certificate.SharedKeys.v27605, maskMove671), (EN.Certificate.SharedKeys.v32403,
       maskMove1474)]⟩,
     ⟨(blockIndex 170), (blockIndex 196), mark170, mark196, template461, [
       (EN.Certificate.SharedKeys.v27606, maskMove671), (EN.Certificate.SharedKeys.v32405,
       maskMove1474)]⟩,
     ⟨(blockIndex 170), (blockIndex 197), mark170, mark197, template461, [
       (EN.Certificate.SharedKeys.v27597, maskMove671), (EN.Certificate.SharedKeys.v32404,
       maskMove1474)]⟩,
     ⟨(blockIndex 170), (blockIndex 198), mark170, mark198, template462, [
       (EN.Certificate.SharedKeys.v27696, maskMove673), (EN.Certificate.SharedKeys.v32471,
       maskMove1477)]⟩,
     ⟨(blockIndex 170), (blockIndex 199), mark170, mark199, template462, [
       (EN.Certificate.SharedKeys.v27707, maskMove674), (EN.Certificate.SharedKeys.v32497,
       maskMove1477)]⟩,
     ⟨(blockIndex 170), (blockIndex 200), mark170, mark200, template462, [
       (EN.Certificate.SharedKeys.v27714, maskMove674), (EN.Certificate.SharedKeys.v32503,
       maskMove1477)]⟩,
     ⟨(blockIndex 170), (blockIndex 201), mark170, mark201, template462, [
       (EN.Certificate.SharedKeys.v27698, maskMove674), (EN.Certificate.SharedKeys.v32489,
       maskMove1477)]⟩,
     ⟨(blockIndex 170), (blockIndex 202), mark170, mark202, template462, [
       (EN.Certificate.SharedKeys.v27705, maskMove673), (EN.Certificate.SharedKeys.v32480,
       maskMove1477)]⟩,
     ⟨(blockIndex 170), (blockIndex 203), mark170, mark203, template462, [
       (EN.Certificate.SharedKeys.v27717, maskMove673), (EN.Certificate.SharedKeys.v32508,
       maskMove1477)]⟩,
     ⟨(blockIndex 170), (blockIndex 204), mark170, mark204, template462, [
       (EN.Certificate.SharedKeys.v27718, maskMove673), (EN.Certificate.SharedKeys.v32509,
       maskMove1477)]⟩,
     ⟨(blockIndex 170), (blockIndex 205), mark170, mark205, template462, [
       (EN.Certificate.SharedKeys.v27721, maskMove673), (EN.Certificate.SharedKeys.v32511,
       maskMove1477)]⟩,
     ⟨(blockIndex 170), (blockIndex 206), mark170, mark206, template462, [
       (EN.Certificate.SharedKeys.v27719, maskMove673), (EN.Certificate.SharedKeys.v32510,
       maskMove1477)]⟩,
     ⟨(blockIndex 170), (blockIndex 207), mark170, mark207, template463, [
       (EN.Certificate.SharedKeys.v28594, maskMove681), (EN.Certificate.SharedKeys.v32905,
       maskMove1485)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives19328
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives19360


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0011

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0014

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 170), (blockIndex 208), mark170, mark208, template463, [
      (EN.Certificate.SharedKeys.v28613, maskMove681), (EN.Certificate.SharedKeys.v32924,
      maskMove1485)]⟩,
     ⟨(blockIndex 170), (blockIndex 209), mark170, mark209, template463, [
       (EN.Certificate.SharedKeys.v28628, maskMove681), (EN.Certificate.SharedKeys.v32931,
       maskMove1485)]⟩,
     ⟨(blockIndex 170), (blockIndex 210), mark170, mark210, template463, [
       (EN.Certificate.SharedKeys.v28604, maskMove681), (EN.Certificate.SharedKeys.v32915,
       maskMove1485)]⟩,
     ⟨(blockIndex 170), (blockIndex 211), mark170, mark211, template463, [
       (EN.Certificate.SharedKeys.v28639, maskMove681), (EN.Certificate.SharedKeys.v32942,
       maskMove1485)]⟩,
     ⟨(blockIndex 170), (blockIndex 212), mark170, mark212, template463, [
       (EN.Certificate.SharedKeys.v28640, maskMove681), (EN.Certificate.SharedKeys.v32943,
       maskMove1485)]⟩,
     ⟨(blockIndex 170), (blockIndex 213), mark170, mark213, template463, [
       (EN.Certificate.SharedKeys.v28634, maskMove681), (EN.Certificate.SharedKeys.v32937,
       maskMove1485)]⟩,
     ⟨(blockIndex 170), (blockIndex 214), mark170, mark214, template463, [
       (EN.Certificate.SharedKeys.v28643, maskMove681), (EN.Certificate.SharedKeys.v32945,
       maskMove1485)]⟩,
     ⟨(blockIndex 170), (blockIndex 215), mark170, mark215, template463, [
       (EN.Certificate.SharedKeys.v28641, maskMove681), (EN.Certificate.SharedKeys.v32944,
       maskMove1485)]⟩,
     ⟨(blockIndex 170), (blockIndex 216), mark170, mark216, template464, [
       (EN.Certificate.SharedKeys.v28848, maskMove683), (EN.Certificate.SharedKeys.v33022,
       maskMove1488)]⟩,
     ⟨(blockIndex 170), (blockIndex 217), mark170, mark217, template464, [
       (EN.Certificate.SharedKeys.v28878, maskMove683), (EN.Certificate.SharedKeys.v33051,
       maskMove1488)]⟩,
     ⟨(blockIndex 170), (blockIndex 218), mark170, mark218, template464, [
       (EN.Certificate.SharedKeys.v28893, maskMove683), (EN.Certificate.SharedKeys.v33058,
       maskMove1488)]⟩,
     ⟨(blockIndex 170), (blockIndex 219), mark170, mark219, template464, [
       (EN.Certificate.SharedKeys.v28859, maskMove683), (EN.Certificate.SharedKeys.v33042,
       maskMove1488)]⟩,
     ⟨(blockIndex 170), (blockIndex 220), mark170, mark220, template464, [
       (EN.Certificate.SharedKeys.v28869, maskMove683), (EN.Certificate.SharedKeys.v33032,
       maskMove1488)]⟩,
     ⟨(blockIndex 170), (blockIndex 221), mark170, mark221, template464, [
       (EN.Certificate.SharedKeys.v28904, maskMove683), (EN.Certificate.SharedKeys.v33069,
       maskMove1488)]⟩,
     ⟨(blockIndex 170), (blockIndex 222), mark170, mark222, template464, [
       (EN.Certificate.SharedKeys.v28905, maskMove683), (EN.Certificate.SharedKeys.v33070,
       maskMove1488)]⟩,
     ⟨(blockIndex 170), (blockIndex 223), mark170, mark223, template464, [
       (EN.Certificate.SharedKeys.v28899, maskMove683), (EN.Certificate.SharedKeys.v33064,
       maskMove1488)]⟩,
     ⟨(blockIndex 170), (blockIndex 224), mark170, mark224, template464, [
       (EN.Certificate.SharedKeys.v28908, maskMove683), (EN.Certificate.SharedKeys.v33072,
       maskMove1488)]⟩,
     ⟨(blockIndex 170), (blockIndex 225), mark170, mark225, template464, [
       (EN.Certificate.SharedKeys.v28906, maskMove683), (EN.Certificate.SharedKeys.v33071,
       maskMove1488)]⟩,
     ⟨(blockIndex 170), (blockIndex 226), mark170, mark226, template469, [
       (EN.Certificate.SharedKeys.v27572, maskMove706), (EN.Certificate.SharedKeys.v32375,
       maskMove1510)]⟩,
     ⟨(blockIndex 170), (blockIndex 227), mark170, mark227, template469, [
       (EN.Certificate.SharedKeys.v27587, maskMove706), (EN.Certificate.SharedKeys.v32398,
       maskMove1510)]⟩,
     ⟨(blockIndex 170), (blockIndex 228), mark170, mark228, template469, [
       (EN.Certificate.SharedKeys.v27580, maskMove706), (EN.Certificate.SharedKeys.v32392,
       maskMove1510)]⟩,
     ⟨(blockIndex 170), (blockIndex 229), mark170, mark229, template469, [
       (EN.Certificate.SharedKeys.v27563, maskMove706), (EN.Certificate.SharedKeys.v32384,
       maskMove1510)]⟩,
     ⟨(blockIndex 170), (blockIndex 230), mark170, mark230, template469, [
       (EN.Certificate.SharedKeys.v27607, maskMove706), (EN.Certificate.SharedKeys.v32407,
       maskMove1510)]⟩,
     ⟨(blockIndex 170), (blockIndex 231), mark170, mark231, template469, [
       (EN.Certificate.SharedKeys.v27605, maskMove706), (EN.Certificate.SharedKeys.v32403,
       maskMove1510)]⟩,
     ⟨(blockIndex 170), (blockIndex 232), mark170, mark232, template469, [
       (EN.Certificate.SharedKeys.v27608, maskMove706), (EN.Certificate.SharedKeys.v32409,
       maskMove1510)]⟩,
     ⟨(blockIndex 170), (blockIndex 233), mark170, mark233, template469, [
       (EN.Certificate.SharedKeys.v27598, maskMove706), (EN.Certificate.SharedKeys.v32408,
       maskMove1510)]⟩,
     ⟨(blockIndex 170), (blockIndex 234), mark170, mark234, template470, [
       (EN.Certificate.SharedKeys.v27697, maskMove708), (EN.Certificate.SharedKeys.v32472,
       maskMove1512)]⟩,
     ⟨(blockIndex 170), (blockIndex 235), mark170, mark235, template470, [
       (EN.Certificate.SharedKeys.v27715, maskMove709), (EN.Certificate.SharedKeys.v32504,
       maskMove1512)]⟩,
     ⟨(blockIndex 170), (blockIndex 236), mark170, mark236, template470, [
       (EN.Certificate.SharedKeys.v27708, maskMove709), (EN.Certificate.SharedKeys.v32498,
       maskMove1512)]⟩,
     ⟨(blockIndex 170), (blockIndex 237), mark170, mark237, template470, [
       (EN.Certificate.SharedKeys.v27699, maskMove709), (EN.Certificate.SharedKeys.v32490,
       maskMove1512)]⟩,
     ⟨(blockIndex 170), (blockIndex 238), mark170, mark238, template470, [
       (EN.Certificate.SharedKeys.v27706, maskMove708), (EN.Certificate.SharedKeys.v32481,
       maskMove1512)]⟩,
     ⟨(blockIndex 170), (blockIndex 239), mark170, mark239, template470, [
       (EN.Certificate.SharedKeys.v27722, maskMove708), (EN.Certificate.SharedKeys.v32513,
       maskMove1512)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives19360
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives19392


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0011

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0012

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0014

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 170), (blockIndex 240), mark170, mark240, template470, [
      (EN.Certificate.SharedKeys.v27718, maskMove708), (EN.Certificate.SharedKeys.v32509,
      maskMove1512)]⟩,
     ⟨(blockIndex 170), (blockIndex 241), mark170, mark241, template470, [
       (EN.Certificate.SharedKeys.v27724, maskMove708), (EN.Certificate.SharedKeys.v32515,
       maskMove1512)]⟩,
     ⟨(blockIndex 170), (blockIndex 242), mark170, mark242, template470, [
       (EN.Certificate.SharedKeys.v27720, maskMove709), (EN.Certificate.SharedKeys.v32514,
       maskMove1512)]⟩,
     ⟨(blockIndex 170), (blockIndex 243), mark170, mark243, template471, [
       (EN.Certificate.SharedKeys.v28595, maskMove716), (EN.Certificate.SharedKeys.v32906,
       maskMove1519)]⟩,
     ⟨(blockIndex 170), (blockIndex 244), mark170, mark244, template471, [
       (EN.Certificate.SharedKeys.v28629, maskMove716), (EN.Certificate.SharedKeys.v32932,
       maskMove1519)]⟩,
     ⟨(blockIndex 170), (blockIndex 245), mark170, mark245, template471, [
       (EN.Certificate.SharedKeys.v28614, maskMove716), (EN.Certificate.SharedKeys.v32925,
       maskMove1519)]⟩,
     ⟨(blockIndex 170), (blockIndex 246), mark170, mark246, template471, [
       (EN.Certificate.SharedKeys.v28605, maskMove716), (EN.Certificate.SharedKeys.v32916,
       maskMove1519)]⟩,
     ⟨(blockIndex 170), (blockIndex 247), mark170, mark247, template471, [
       (EN.Certificate.SharedKeys.v28644, maskMove716), (EN.Certificate.SharedKeys.v32947,
       maskMove1519)]⟩,
     ⟨(blockIndex 170), (blockIndex 248), mark170, mark248, template471, [
       (EN.Certificate.SharedKeys.v28640, maskMove716), (EN.Certificate.SharedKeys.v32943,
       maskMove1519)]⟩,
     ⟨(blockIndex 170), (blockIndex 249), mark170, mark249, template471, [
       (EN.Certificate.SharedKeys.v28635, maskMove716), (EN.Certificate.SharedKeys.v32938,
       maskMove1519)]⟩,
     ⟨(blockIndex 170), (blockIndex 250), mark170, mark250, template471, [
       (EN.Certificate.SharedKeys.v28647, maskMove716), (EN.Certificate.SharedKeys.v32949,
       maskMove1519)]⟩,
     ⟨(blockIndex 170), (blockIndex 251), mark170, mark251, template471, [
       (EN.Certificate.SharedKeys.v28645, maskMove716), (EN.Certificate.SharedKeys.v32948,
       maskMove1519)]⟩,
     ⟨(blockIndex 170), (blockIndex 252), mark170, mark252, template472, [
       (EN.Certificate.SharedKeys.v28849, maskMove718), (EN.Certificate.SharedKeys.v33023,
       maskMove1521)]⟩,
     ⟨(blockIndex 170), (blockIndex 253), mark170, mark253, template472, [
       (EN.Certificate.SharedKeys.v28894, maskMove718), (EN.Certificate.SharedKeys.v33059,
       maskMove1521)]⟩,
     ⟨(blockIndex 170), (blockIndex 254), mark170, mark254, template472, [
       (EN.Certificate.SharedKeys.v28879, maskMove718), (EN.Certificate.SharedKeys.v33052,
       maskMove1521)]⟩,
     ⟨(blockIndex 170), (blockIndex 255), mark170, mark255, template472, [
       (EN.Certificate.SharedKeys.v28860, maskMove718), (EN.Certificate.SharedKeys.v33043,
       maskMove1521)]⟩,
     ⟨(blockIndex 170), (blockIndex 256), mark170, mark256, template472, [
       (EN.Certificate.SharedKeys.v28870, maskMove718), (EN.Certificate.SharedKeys.v33033,
       maskMove1521)]⟩,
     ⟨(blockIndex 170), (blockIndex 257), mark170, mark257, template472, [
       (EN.Certificate.SharedKeys.v28909, maskMove718), (EN.Certificate.SharedKeys.v33074,
       maskMove1521)]⟩,
     ⟨(blockIndex 170), (blockIndex 258), mark170, mark258, template472, [
       (EN.Certificate.SharedKeys.v28905, maskMove718), (EN.Certificate.SharedKeys.v33070,
       maskMove1521)]⟩,
     ⟨(blockIndex 170), (blockIndex 259), mark170, mark259, template472, [
       (EN.Certificate.SharedKeys.v28900, maskMove718), (EN.Certificate.SharedKeys.v33065,
       maskMove1521)]⟩,
     ⟨(blockIndex 170), (blockIndex 260), mark170, mark260, template472, [
       (EN.Certificate.SharedKeys.v28912, maskMove718), (EN.Certificate.SharedKeys.v33076,
       maskMove1521)]⟩,
     ⟨(blockIndex 170), (blockIndex 261), mark170, mark261, template472, [
       (EN.Certificate.SharedKeys.v28910, maskMove718), (EN.Certificate.SharedKeys.v33075,
       maskMove1521)]⟩,
     ⟨(blockIndex 170), (blockIndex 262), mark170, mark262, template465, [
       (EN.Certificate.SharedKeys.v35051, maskMove751), (EN.Certificate.SharedKeys.v35503,
       maskMove1550)]⟩,
     ⟨(blockIndex 170), (blockIndex 263), mark170, mark263, template465, [
       (EN.Certificate.SharedKeys.v35071, maskMove751), (EN.Certificate.SharedKeys.v35518,
       maskMove1550)]⟩,
     ⟨(blockIndex 170), (blockIndex 264), mark170, mark264, template465, [
       (EN.Certificate.SharedKeys.v35072, maskMove752), (EN.Certificate.SharedKeys.v35519,
       maskMove1552)]⟩,
     ⟨(blockIndex 170), (blockIndex 265), mark170, mark265, template465, [
       (EN.Certificate.SharedKeys.v35058, maskMove751), (EN.Certificate.SharedKeys.v35511,
       maskMove1550)]⟩,
     ⟨(blockIndex 170), (blockIndex 266), mark170, mark266, template465, [
       (EN.Certificate.SharedKeys.v35083, maskMove751), (EN.Certificate.SharedKeys.v35531,
       maskMove1550)]⟩,
     ⟨(blockIndex 170), (blockIndex 267), mark170, mark267, template465, [
       (EN.Certificate.SharedKeys.v35084, maskMove751), (EN.Certificate.SharedKeys.v35532,
       maskMove1550)]⟩,
     ⟨(blockIndex 170), (blockIndex 268), mark170, mark268, template465, [
       (EN.Certificate.SharedKeys.v35080, maskMove751), (EN.Certificate.SharedKeys.v35528,
       maskMove1550)]⟩,
     ⟨(blockIndex 170), (blockIndex 269), mark170, mark269, template465, [
       (EN.Certificate.SharedKeys.v35081, maskMove752), (EN.Certificate.SharedKeys.v35529,
       maskMove1552)]⟩,
     ⟨(blockIndex 170), (blockIndex 270), mark170, mark270, template465, [
       (EN.Certificate.SharedKeys.v35076, maskMove751), (EN.Certificate.SharedKeys.v35524,
       maskMove1550)]⟩,
     ⟨(blockIndex 170), (blockIndex 271), mark170, mark271, template466, [
       (EN.Certificate.SharedKeys.v35102, maskMove755), (EN.Certificate.SharedKeys.v35548,
       maskMove1555)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives19392
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives19424


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0011

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0012

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0014

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 170), (blockIndex 272), mark170, mark272, template466, [
      (EN.Certificate.SharedKeys.v35122, maskMove755), (EN.Certificate.SharedKeys.v35563,
      maskMove1555)]⟩,
     ⟨(blockIndex 170), (blockIndex 273), mark170, mark273, template466, [
       (EN.Certificate.SharedKeys.v35123, maskMove756), (EN.Certificate.SharedKeys.v35564,
       maskMove1557)]⟩,
     ⟨(blockIndex 170), (blockIndex 274), mark170, mark274, template466, [
       (EN.Certificate.SharedKeys.v35109, maskMove755), (EN.Certificate.SharedKeys.v35556,
       maskMove1555)]⟩,
     ⟨(blockIndex 170), (blockIndex 275), mark170, mark275, template466, [
       (EN.Certificate.SharedKeys.v35094, maskMove755), (EN.Certificate.SharedKeys.v35541,
       maskMove1555)]⟩,
     ⟨(blockIndex 170), (blockIndex 276), mark170, mark276, template466, [
       (EN.Certificate.SharedKeys.v35134, maskMove755), (EN.Certificate.SharedKeys.v35576,
       maskMove1555)]⟩,
     ⟨(blockIndex 170), (blockIndex 277), mark170, mark277, template466, [
       (EN.Certificate.SharedKeys.v35135, maskMove755), (EN.Certificate.SharedKeys.v35577,
       maskMove1555)]⟩,
     ⟨(blockIndex 170), (blockIndex 278), mark170, mark278, template466, [
       (EN.Certificate.SharedKeys.v35131, maskMove755), (EN.Certificate.SharedKeys.v35573,
       maskMove1555)]⟩,
     ⟨(blockIndex 170), (blockIndex 279), mark170, mark279, template466, [
       (EN.Certificate.SharedKeys.v35132, maskMove756), (EN.Certificate.SharedKeys.v35574,
       maskMove1557)]⟩,
     ⟨(blockIndex 170), (blockIndex 280), mark170, mark280, template466, [
       (EN.Certificate.SharedKeys.v35127, maskMove755), (EN.Certificate.SharedKeys.v35569,
       maskMove1555)]⟩,
     ⟨(blockIndex 170), (blockIndex 281), mark170, mark281, template467, [
       (EN.Certificate.SharedKeys.v35350, maskMove770), (EN.Certificate.SharedKeys.v35586,
       maskMove1570)]⟩,
     ⟨(blockIndex 170), (blockIndex 282), mark170, mark282, template467, [
       (EN.Certificate.SharedKeys.v35373, maskMove770), (EN.Certificate.SharedKeys.v35600,
       maskMove1570)]⟩,
     ⟨(blockIndex 170), (blockIndex 283), mark170, mark283, template467, [
       (EN.Certificate.SharedKeys.v35374, maskMove771), (EN.Certificate.SharedKeys.v35601,
       maskMove1572)]⟩,
     ⟨(blockIndex 170), (blockIndex 284), mark170, mark284, template467, [
       (EN.Certificate.SharedKeys.v35358, maskMove770), (EN.Certificate.SharedKeys.v35594,
       maskMove1570)]⟩,
     ⟨(blockIndex 170), (blockIndex 285), mark170, mark285, template467, [
       (EN.Certificate.SharedKeys.v35390, maskMove770), (EN.Certificate.SharedKeys.v35603,
       maskMove1570)]⟩,
     ⟨(blockIndex 170), (blockIndex 286), mark170, mark286, template467, [
       (EN.Certificate.SharedKeys.v35391, maskMove770), (EN.Certificate.SharedKeys.v35604,
       maskMove1570)]⟩,
     ⟨(blockIndex 170), (blockIndex 287), mark170, mark287, template467, [
       (EN.Certificate.SharedKeys.v35379, maskMove770), (EN.Certificate.SharedKeys.v35586,
       maskMove1573)]⟩,
     ⟨(blockIndex 170), (blockIndex 288), mark170, mark288, template467, [
       (EN.Certificate.SharedKeys.v35387, maskMove770), (EN.Certificate.SharedKeys.v35600,
       maskMove1573)]⟩,
     ⟨(blockIndex 170), (blockIndex 289), mark170, mark289, template467, [
       (EN.Certificate.SharedKeys.v35388, maskMove771), (EN.Certificate.SharedKeys.v35601,
       maskMove1575)]⟩,
     ⟨(blockIndex 170), (blockIndex 290), mark170, mark290, template467, [
       (EN.Certificate.SharedKeys.v35383, maskMove770), (EN.Certificate.SharedKeys.v35594,
       maskMove1573)]⟩,
     ⟨(blockIndex 170), (blockIndex 291), mark170, mark291, template468, [
       (EN.Certificate.SharedKeys.v35411, maskMove776), (EN.Certificate.SharedKeys.v35619,
       maskMove1578)]⟩,
     ⟨(blockIndex 170), (blockIndex 292), mark170, mark292, template468, [
       (EN.Certificate.SharedKeys.v35434, maskMove776), (EN.Certificate.SharedKeys.v35633,
       maskMove1578)]⟩,
     ⟨(blockIndex 170), (blockIndex 293), mark170, mark293, template468, [
       (EN.Certificate.SharedKeys.v35435, maskMove777), (EN.Certificate.SharedKeys.v35634,
       maskMove1580)]⟩,
     ⟨(blockIndex 170), (blockIndex 294), mark170, mark294, template468, [
       (EN.Certificate.SharedKeys.v35419, maskMove776), (EN.Certificate.SharedKeys.v35627,
       maskMove1578)]⟩,
     ⟨(blockIndex 170), (blockIndex 295), mark170, mark295, template468, [
       (EN.Certificate.SharedKeys.v35402, maskMove776), (EN.Certificate.SharedKeys.v35611,
       maskMove1578)]⟩,
     ⟨(blockIndex 170), (blockIndex 296), mark170, mark296, template468, [
       (EN.Certificate.SharedKeys.v35451, maskMove776), (EN.Certificate.SharedKeys.v35636,
       maskMove1578)]⟩,
     ⟨(blockIndex 170), (blockIndex 297), mark170, mark297, template468, [
       (EN.Certificate.SharedKeys.v35452, maskMove776), (EN.Certificate.SharedKeys.v35637,
       maskMove1578)]⟩,
     ⟨(blockIndex 170), (blockIndex 298), mark170, mark298, template468, [
       (EN.Certificate.SharedKeys.v35440, maskMove776), (EN.Certificate.SharedKeys.v35619,
       maskMove1581)]⟩,
     ⟨(blockIndex 170), (blockIndex 299), mark170, mark299, template468, [
       (EN.Certificate.SharedKeys.v35448, maskMove776), (EN.Certificate.SharedKeys.v35633,
       maskMove1581)]⟩,
     ⟨(blockIndex 170), (blockIndex 300), mark170, mark300, template468, [
       (EN.Certificate.SharedKeys.v35449, maskMove777), (EN.Certificate.SharedKeys.v35634,
       maskMove1583)]⟩,
     ⟨(blockIndex 170), (blockIndex 301), mark170, mark301, template468, [
       (EN.Certificate.SharedKeys.v35444, maskMove776), (EN.Certificate.SharedKeys.v35627,
       maskMove1581)]⟩,
     ⟨(blockIndex 172), (blockIndex 172), mark172, mark172, template458, [
       (EN.Certificate.SharedKeys.v19938, maskMove652), (EN.Certificate.SharedKeys.v23610,
       maskMove1449)]⟩,
     ⟨(blockIndex 172), (blockIndex 173), mark172, mark173, template459, [
       (EN.Certificate.SharedKeys.v20173, maskMove657), (EN.Certificate.SharedKeys.v23809,
       maskMove1457)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives19424
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives19456


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0011

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0014

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 172), (blockIndex 174), mark172, mark174, template459, [
      (EN.Certificate.SharedKeys.v20193, maskMove657), (EN.Certificate.SharedKeys.v23824,
      maskMove1457)]⟩,
     ⟨(blockIndex 172), (blockIndex 176), mark172, mark176, template459, [
       (EN.Certificate.SharedKeys.v20180, maskMove657), (EN.Certificate.SharedKeys.v23817,
       maskMove1457)]⟩,
     ⟨(blockIndex 172), (blockIndex 177), mark172, mark177, template459, [
       (EN.Certificate.SharedKeys.v20201, maskMove657), (EN.Certificate.SharedKeys.v23832,
       maskMove1457)]⟩,
     ⟨(blockIndex 172), (blockIndex 179), mark172, mark179, template459, [
       (EN.Certificate.SharedKeys.v20197, maskMove657), (EN.Certificate.SharedKeys.v23828,
       maskMove1457)]⟩,
     ⟨(blockIndex 172), (blockIndex 180), mark172, mark180, template459, [
       (EN.Certificate.SharedKeys.v20203, maskMove657), (EN.Certificate.SharedKeys.v23835,
       maskMove1457)]⟩,
     ⟨(blockIndex 172), (blockIndex 181), mark172, mark181, template460, [
       (EN.Certificate.SharedKeys.v20322, maskMove661), (EN.Certificate.SharedKeys.v23878,
       maskMove1462)]⟩,
     ⟨(blockIndex 172), (blockIndex 182), mark172, mark182, template460, [
       (EN.Certificate.SharedKeys.v20350, maskMove661), (EN.Certificate.SharedKeys.v23900,
       maskMove1462)]⟩,
     ⟨(blockIndex 172), (blockIndex 184), mark172, mark184, template460, [
       (EN.Certificate.SharedKeys.v20330, maskMove661), (EN.Certificate.SharedKeys.v23893,
       maskMove1462)]⟩,
     ⟨(blockIndex 172), (blockIndex 185), mark172, mark185, template460, [
       (EN.Certificate.SharedKeys.v20337, maskMove661), (EN.Certificate.SharedKeys.v23885,
       maskMove1462)]⟩,
     ⟨(blockIndex 172), (blockIndex 186), mark172, mark186, template460, [
       (EN.Certificate.SharedKeys.v20358, maskMove661), (EN.Certificate.SharedKeys.v23908,
       maskMove1462)]⟩,
     ⟨(blockIndex 172), (blockIndex 188), mark172, mark188, template460, [
       (EN.Certificate.SharedKeys.v20354, maskMove661), (EN.Certificate.SharedKeys.v23904,
       maskMove1462)]⟩,
     ⟨(blockIndex 172), (blockIndex 189), mark172, mark189, template460, [
       (EN.Certificate.SharedKeys.v20360, maskMove661), (EN.Certificate.SharedKeys.v23911,
       maskMove1462)]⟩,
     ⟨(blockIndex 172), (blockIndex 190), mark172, mark190, template461, [
       (EN.Certificate.SharedKeys.v27570, maskMove671), (EN.Certificate.SharedKeys.v32378,
       maskMove1474)]⟩,
     ⟨(blockIndex 172), (blockIndex 191), mark172, mark191, template461, [
       (EN.Certificate.SharedKeys.v27578, maskMove671), (EN.Certificate.SharedKeys.v32395,
       maskMove1474)]⟩,
     ⟨(blockIndex 172), (blockIndex 192), mark172, mark192, template461, [
       (EN.Certificate.SharedKeys.v27585, maskMove671), (EN.Certificate.SharedKeys.v32401,
       maskMove1474)]⟩,
     ⟨(blockIndex 172), (blockIndex 193), mark172, mark193, template461, [
       (EN.Certificate.SharedKeys.v27561, maskMove671), (EN.Certificate.SharedKeys.v32388,
       maskMove1474)]⟩,
     ⟨(blockIndex 172), (blockIndex 194), mark172, mark194, template461, [
       (EN.Certificate.SharedKeys.v27601, maskMove671), (EN.Certificate.SharedKeys.v32406,
       maskMove1474)]⟩,
     ⟨(blockIndex 172), (blockIndex 195), mark172, mark195, template461, [
       (EN.Certificate.SharedKeys.v27602, maskMove671), (EN.Certificate.SharedKeys.v32410,
       maskMove1474)]⟩,
     ⟨(blockIndex 172), (blockIndex 196), mark172, mark196, template461, [
       (EN.Certificate.SharedKeys.v27603, maskMove671), (EN.Certificate.SharedKeys.v32416,
       maskMove1474)]⟩,
     ⟨(blockIndex 172), (blockIndex 197), mark172, mark197, template461, [
       (EN.Certificate.SharedKeys.v27596, maskMove671), (EN.Certificate.SharedKeys.v32414,
       maskMove1474)]⟩,
     ⟨(blockIndex 172), (blockIndex 198), mark172, mark198, template462, [
       (EN.Certificate.SharedKeys.v27699, maskMove673), (EN.Certificate.SharedKeys.v32475,
       maskMove1477)]⟩,
     ⟨(blockIndex 172), (blockIndex 199), mark172, mark199, template462, [
       (EN.Certificate.SharedKeys.v27706, maskMove674), (EN.Certificate.SharedKeys.v32501,
       maskMove1477)]⟩,
     ⟨(blockIndex 172), (blockIndex 200), mark172, mark200, template462, [
       (EN.Certificate.SharedKeys.v27713, maskMove674), (EN.Certificate.SharedKeys.v32507,
       maskMove1477)]⟩,
     ⟨(blockIndex 172), (blockIndex 201), mark172, mark201, template462, [
       (EN.Certificate.SharedKeys.v27697, maskMove674), (EN.Certificate.SharedKeys.v32494,
       maskMove1477)]⟩,
     ⟨(blockIndex 172), (blockIndex 202), mark172, mark202, template462, [
       (EN.Certificate.SharedKeys.v27708, maskMove673), (EN.Certificate.SharedKeys.v32484,
       maskMove1477)]⟩,
     ⟨(blockIndex 172), (blockIndex 203), mark172, mark203, template462, [
       (EN.Certificate.SharedKeys.v27720, maskMove673), (EN.Certificate.SharedKeys.v32512,
       maskMove1477)]⟩,
     ⟨(blockIndex 172), (blockIndex 204), mark172, mark204, template462, [
       (EN.Certificate.SharedKeys.v27723, maskMove673), (EN.Certificate.SharedKeys.v32516,
       maskMove1477)]⟩,
     ⟨(blockIndex 172), (blockIndex 205), mark172, mark205, template462, [
       (EN.Certificate.SharedKeys.v27724, maskMove674), (EN.Certificate.SharedKeys.v32522,
       maskMove1477)]⟩,
     ⟨(blockIndex 172), (blockIndex 206), mark172, mark206, template462, [
       (EN.Certificate.SharedKeys.v27718, maskMove674), (EN.Certificate.SharedKeys.v32520,
       maskMove1477)]⟩,
     ⟨(blockIndex 172), (blockIndex 207), mark172, mark207, template463, [
       (EN.Certificate.SharedKeys.v28597, maskMove681), (EN.Certificate.SharedKeys.v32909,
       maskMove1485)]⟩,
     ⟨(blockIndex 172), (blockIndex 208), mark172, mark208, template463, [
       (EN.Certificate.SharedKeys.v28616, maskMove681), (EN.Certificate.SharedKeys.v32928,
       maskMove1485)]⟩,
     ⟨(blockIndex 172), (blockIndex 209), mark172, mark209, template463, [
       (EN.Certificate.SharedKeys.v28631, maskMove681), (EN.Certificate.SharedKeys.v32935,
       maskMove1485)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives19456
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives19488


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0011

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0012

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0014

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 172), (blockIndex 210), mark172, mark210, template463, [
      (EN.Certificate.SharedKeys.v28607, maskMove681), (EN.Certificate.SharedKeys.v32920,
      maskMove1485)]⟩,
     ⟨(blockIndex 172), (blockIndex 211), mark172, mark211, template463, [
       (EN.Certificate.SharedKeys.v28642, maskMove681), (EN.Certificate.SharedKeys.v32946,
       maskMove1485)]⟩,
     ⟨(blockIndex 172), (blockIndex 212), mark172, mark212, template463, [
       (EN.Certificate.SharedKeys.v28646, maskMove681), (EN.Certificate.SharedKeys.v32950,
       maskMove1485)]⟩,
     ⟨(blockIndex 172), (blockIndex 213), mark172, mark213, template463, [
       (EN.Certificate.SharedKeys.v28637, maskMove681), (EN.Certificate.SharedKeys.v32941,
       maskMove1485)]⟩,
     ⟨(blockIndex 172), (blockIndex 214), mark172, mark214, template463, [
       (EN.Certificate.SharedKeys.v28652, maskMove681), (EN.Certificate.SharedKeys.v32956,
       maskMove1485)]⟩,
     ⟨(blockIndex 172), (blockIndex 215), mark172, mark215, template463, [
       (EN.Certificate.SharedKeys.v28649, maskMove681), (EN.Certificate.SharedKeys.v32954,
       maskMove1485)]⟩,
     ⟨(blockIndex 172), (blockIndex 216), mark172, mark216, template464, [
       (EN.Certificate.SharedKeys.v28851, maskMove683), (EN.Certificate.SharedKeys.v33026,
       maskMove1488)]⟩,
     ⟨(blockIndex 172), (blockIndex 217), mark172, mark217, template464, [
       (EN.Certificate.SharedKeys.v28881, maskMove683), (EN.Certificate.SharedKeys.v33055,
       maskMove1488)]⟩,
     ⟨(blockIndex 172), (blockIndex 218), mark172, mark218, template464, [
       (EN.Certificate.SharedKeys.v28896, maskMove683), (EN.Certificate.SharedKeys.v33062,
       maskMove1488)]⟩,
     ⟨(blockIndex 172), (blockIndex 219), mark172, mark219, template464, [
       (EN.Certificate.SharedKeys.v28862, maskMove683), (EN.Certificate.SharedKeys.v33047,
       maskMove1488)]⟩,
     ⟨(blockIndex 172), (blockIndex 220), mark172, mark220, template464, [
       (EN.Certificate.SharedKeys.v28872, maskMove683), (EN.Certificate.SharedKeys.v33036,
       maskMove1488)]⟩,
     ⟨(blockIndex 172), (blockIndex 221), mark172, mark221, template464, [
       (EN.Certificate.SharedKeys.v28907, maskMove683), (EN.Certificate.SharedKeys.v33073,
       maskMove1488)]⟩,
     ⟨(blockIndex 172), (blockIndex 222), mark172, mark222, template464, [
       (EN.Certificate.SharedKeys.v28911, maskMove683), (EN.Certificate.SharedKeys.v33077,
       maskMove1488)]⟩,
     ⟨(blockIndex 172), (blockIndex 223), mark172, mark223, template464, [
       (EN.Certificate.SharedKeys.v28902, maskMove683), (EN.Certificate.SharedKeys.v33068,
       maskMove1488)]⟩,
     ⟨(blockIndex 172), (blockIndex 224), mark172, mark224, template464, [
       (EN.Certificate.SharedKeys.v28917, maskMove683), (EN.Certificate.SharedKeys.v33083,
       maskMove1488)]⟩,
     ⟨(blockIndex 172), (blockIndex 225), mark172, mark225, template464, [
       (EN.Certificate.SharedKeys.v28914, maskMove683), (EN.Certificate.SharedKeys.v33081,
       maskMove1488)]⟩,
     ⟨(blockIndex 172), (blockIndex 262), mark172, mark262, template465, [
       (EN.Certificate.SharedKeys.v35052, maskMove751), (EN.Certificate.SharedKeys.v35504,
       maskMove1550)]⟩,
     ⟨(blockIndex 172), (blockIndex 263), mark172, mark263, template465, [
       (EN.Certificate.SharedKeys.v35073, maskMove751), (EN.Certificate.SharedKeys.v35520,
       maskMove1550)]⟩,
     ⟨(blockIndex 172), (blockIndex 265), mark172, mark265, template465, [
       (EN.Certificate.SharedKeys.v35059, maskMove751), (EN.Certificate.SharedKeys.v35512,
       maskMove1550)]⟩,
     ⟨(blockIndex 172), (blockIndex 266), mark172, mark266, template465, [
       (EN.Certificate.SharedKeys.v35085, maskMove751), (EN.Certificate.SharedKeys.v35533,
       maskMove1550)]⟩,
     ⟨(blockIndex 172), (blockIndex 268), mark172, mark268, template465, [
       (EN.Certificate.SharedKeys.v35082, maskMove751), (EN.Certificate.SharedKeys.v35530,
       maskMove1550)]⟩,
     ⟨(blockIndex 172), (blockIndex 270), mark172, mark270, template465, [
       (EN.Certificate.SharedKeys.v35077, maskMove751), (EN.Certificate.SharedKeys.v35525,
       maskMove1550)]⟩,
     ⟨(blockIndex 172), (blockIndex 271), mark172, mark271, template466, [
       (EN.Certificate.SharedKeys.v35103, maskMove755), (EN.Certificate.SharedKeys.v35549,
       maskMove1555)]⟩,
     ⟨(blockIndex 172), (blockIndex 272), mark172, mark272, template466, [
       (EN.Certificate.SharedKeys.v35124, maskMove755), (EN.Certificate.SharedKeys.v35565,
       maskMove1555)]⟩,
     ⟨(blockIndex 172), (blockIndex 274), mark172, mark274, template466, [
       (EN.Certificate.SharedKeys.v35110, maskMove755), (EN.Certificate.SharedKeys.v35557,
       maskMove1555)]⟩,
     ⟨(blockIndex 172), (blockIndex 275), mark172, mark275, template466, [
       (EN.Certificate.SharedKeys.v35095, maskMove755), (EN.Certificate.SharedKeys.v35542,
       maskMove1555)]⟩,
     ⟨(blockIndex 172), (blockIndex 276), mark172, mark276, template466, [
       (EN.Certificate.SharedKeys.v35136, maskMove755), (EN.Certificate.SharedKeys.v35578,
       maskMove1555)]⟩,
     ⟨(blockIndex 172), (blockIndex 278), mark172, mark278, template466, [
       (EN.Certificate.SharedKeys.v35133, maskMove755), (EN.Certificate.SharedKeys.v35575,
       maskMove1555)]⟩,
     ⟨(blockIndex 172), (blockIndex 280), mark172, mark280, template466, [
       (EN.Certificate.SharedKeys.v35128, maskMove755), (EN.Certificate.SharedKeys.v35570,
       maskMove1555)]⟩,
     ⟨(blockIndex 172), (blockIndex 281), mark172, mark281, template467, [
       (EN.Certificate.SharedKeys.v35351, maskMove770), (EN.Certificate.SharedKeys.v35587,
       maskMove1570)]⟩,
     ⟨(blockIndex 172), (blockIndex 282), mark172, mark282, template467, [
       (EN.Certificate.SharedKeys.v35375, maskMove770), (EN.Certificate.SharedKeys.v35602,
       maskMove1570)]⟩,
     ⟨(blockIndex 172), (blockIndex 284), mark172, mark284, template467, [
       (EN.Certificate.SharedKeys.v35359, maskMove770), (EN.Certificate.SharedKeys.v35595,
       maskMove1570)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives19488
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives1952


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0001

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 12), (blockIndex 70), mark12, mark70, template46, [
      (EN.Certificate.SharedKeys.v06881, maskMove20)]⟩,
     ⟨(blockIndex 12), (blockIndex 71), mark12, mark71, template46, [
       (EN.Certificate.SharedKeys.v06921, maskMove20)]⟩,
     ⟨(blockIndex 12), (blockIndex 72), mark12, mark72, template46, [
       (EN.Certificate.SharedKeys.v06946, maskMove20)]⟩,
     ⟨(blockIndex 12), (blockIndex 73), mark12, mark73, template46, [
       (EN.Certificate.SharedKeys.v06881, maskMove21)]⟩,
     ⟨(blockIndex 12), (blockIndex 74), mark12, mark74, template46, [
       (EN.Certificate.SharedKeys.v06953, maskMove20)]⟩,
     ⟨(blockIndex 12), (blockIndex 75), mark12, mark75, template46, [
       (EN.Certificate.SharedKeys.v06959, maskMove20)]⟩,
     ⟨(blockIndex 12), (blockIndex 76), mark12, mark76, template46, [
       (EN.Certificate.SharedKeys.v06953, maskMove21)]⟩,
     ⟨(blockIndex 12), (blockIndex 77), mark12, mark77, template46, [
       (EN.Certificate.SharedKeys.v06965, maskMove20)]⟩,
     ⟨(blockIndex 12), (blockIndex 116), mark12, mark116, template47, [
       (EN.Certificate.SharedKeys.v08403, maskMove28)]⟩,
     ⟨(blockIndex 12), (blockIndex 117), mark12, mark117, template47, [
       (EN.Certificate.SharedKeys.v08363, maskMove28)]⟩,
     ⟨(blockIndex 12), (blockIndex 119), mark12, mark119, template47, [
       (EN.Certificate.SharedKeys.v08423, maskMove28)]⟩,
     ⟨(blockIndex 12), (blockIndex 120), mark12, mark120, template47, [
       (EN.Certificate.SharedKeys.v08430, maskMove28)]⟩,
     ⟨(blockIndex 12), (blockIndex 122), mark12, mark122, template47, [
       (EN.Certificate.SharedKeys.v08437, maskMove28)]⟩,
     ⟨(blockIndex 12), (blockIndex 124), mark12, mark124, template48, [
       (EN.Certificate.SharedKeys.v08499, maskMove30)]⟩,
     ⟨(blockIndex 12), (blockIndex 125), mark12, mark125, template48, [
       (EN.Certificate.SharedKeys.v08499, maskMove34)]⟩,
     ⟨(blockIndex 12), (blockIndex 127), mark12, mark127, template48, [
       (EN.Certificate.SharedKeys.v08517, maskMove34)]⟩,
     ⟨(blockIndex 12), (blockIndex 128), mark12, mark128, template48, [
       (EN.Certificate.SharedKeys.v08499, maskMove32)]⟩,
     ⟨(blockIndex 12), (blockIndex 129), mark12, mark129, template48, [
       (EN.Certificate.SharedKeys.v08522, maskMove34)]⟩,
     ⟨(blockIndex 12), (blockIndex 131), mark12, mark131, template48, [
       (EN.Certificate.SharedKeys.v08522, maskMove36)]⟩,
     ⟨(blockIndex 12), (blockIndex 133), mark12, mark133, template49, [
       (EN.Certificate.SharedKeys.v09196, maskMove38)]⟩,
     ⟨(blockIndex 12), (blockIndex 134), mark12, mark134, template49, [
       (EN.Certificate.SharedKeys.v09236, maskMove38)]⟩,
     ⟨(blockIndex 12), (blockIndex 136), mark12, mark136, template49, [
       (EN.Certificate.SharedKeys.v09277, maskMove38)]⟩,
     ⟨(blockIndex 12), (blockIndex 137), mark12, mark137, template49, [
       (EN.Certificate.SharedKeys.v09290, maskMove38)]⟩,
     ⟨(blockIndex 12), (blockIndex 139), mark12, mark139, template49, [
       (EN.Certificate.SharedKeys.v09283, maskMove38)]⟩,
     ⟨(blockIndex 12), (blockIndex 140), mark12, mark140, template49, [
       (EN.Certificate.SharedKeys.v09297, maskMove38)]⟩,
     ⟨(blockIndex 12), (blockIndex 142), mark12, mark142, template50, [
       (EN.Certificate.SharedKeys.v09381, maskMove40)]⟩,
     ⟨(blockIndex 12), (blockIndex 143), mark12, mark143, template50, [
       (EN.Certificate.SharedKeys.v09418, maskMove40)]⟩,
     ⟨(blockIndex 12), (blockIndex 145), mark12, mark145, template50, [
       (EN.Certificate.SharedKeys.v09443, maskMove40)]⟩,
     ⟨(blockIndex 12), (blockIndex 146), mark12, mark146, template50, [
       (EN.Certificate.SharedKeys.v09381, maskMove42)]⟩,
     ⟨(blockIndex 12), (blockIndex 147), mark12, mark147, template50, [
       (EN.Certificate.SharedKeys.v09455, maskMove40)]⟩,
     ⟨(blockIndex 12), (blockIndex 149), mark12, mark149, template50, [
       (EN.Certificate.SharedKeys.v09448, maskMove40)]⟩,
     ⟨(blockIndex 12), (blockIndex 150), mark12, mark150, template50, [
       (EN.Certificate.SharedKeys.v09455, maskMove42)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives1952
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives19520


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0011

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0012

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0014

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 172), (blockIndex 285), mark172, mark285, template467, [
      (EN.Certificate.SharedKeys.v35392, maskMove770), (EN.Certificate.SharedKeys.v35605,
      maskMove1570)]⟩,
     ⟨(blockIndex 172), (blockIndex 287), mark172, mark287, template467, [
       (EN.Certificate.SharedKeys.v35380, maskMove770), (EN.Certificate.SharedKeys.v35587,
       maskMove1573)]⟩,
     ⟨(blockIndex 172), (blockIndex 288), mark172, mark288, template467, [
       (EN.Certificate.SharedKeys.v35389, maskMove770), (EN.Certificate.SharedKeys.v35602,
       maskMove1573)]⟩,
     ⟨(blockIndex 172), (blockIndex 290), mark172, mark290, template467, [
       (EN.Certificate.SharedKeys.v35384, maskMove770), (EN.Certificate.SharedKeys.v35595,
       maskMove1573)]⟩,
     ⟨(blockIndex 172), (blockIndex 291), mark172, mark291, template468, [
       (EN.Certificate.SharedKeys.v35412, maskMove776), (EN.Certificate.SharedKeys.v35620,
       maskMove1578)]⟩,
     ⟨(blockIndex 172), (blockIndex 292), mark172, mark292, template468, [
       (EN.Certificate.SharedKeys.v35436, maskMove776), (EN.Certificate.SharedKeys.v35635,
       maskMove1578)]⟩,
     ⟨(blockIndex 172), (blockIndex 294), mark172, mark294, template468, [
       (EN.Certificate.SharedKeys.v35420, maskMove776), (EN.Certificate.SharedKeys.v35628,
       maskMove1578)]⟩,
     ⟨(blockIndex 172), (blockIndex 295), mark172, mark295, template468, [
       (EN.Certificate.SharedKeys.v35403, maskMove776), (EN.Certificate.SharedKeys.v35612,
       maskMove1578)]⟩,
     ⟨(blockIndex 172), (blockIndex 296), mark172, mark296, template468, [
       (EN.Certificate.SharedKeys.v35453, maskMove776), (EN.Certificate.SharedKeys.v35638,
       maskMove1578)]⟩,
     ⟨(blockIndex 172), (blockIndex 298), mark172, mark298, template468, [
       (EN.Certificate.SharedKeys.v35441, maskMove776), (EN.Certificate.SharedKeys.v35620,
       maskMove1581)]⟩,
     ⟨(blockIndex 172), (blockIndex 299), mark172, mark299, template468, [
       (EN.Certificate.SharedKeys.v35450, maskMove776), (EN.Certificate.SharedKeys.v35635,
       maskMove1581)]⟩,
     ⟨(blockIndex 172), (blockIndex 301), mark172, mark301, template468, [
       (EN.Certificate.SharedKeys.v35445, maskMove776), (EN.Certificate.SharedKeys.v35628,
       maskMove1581)]⟩,
     ⟨(blockIndex 173), (blockIndex 173), mark173, mark173, template473, [
       (EN.Certificate.SharedKeys.v19952, maskMove663), (EN.Certificate.SharedKeys.v23803,
       maskMove1465)]⟩,
     ⟨(blockIndex 173), (blockIndex 174), mark173, mark174, template473, [
       (EN.Certificate.SharedKeys.v19956, maskMove663), (EN.Certificate.SharedKeys.v23807,
       maskMove1465)]⟩,
     ⟨(blockIndex 173), (blockIndex 176), mark173, mark176, template473, [
       (EN.Certificate.SharedKeys.v19955, maskMove663), (EN.Certificate.SharedKeys.v23806,
       maskMove1465)]⟩,
     ⟨(blockIndex 173), (blockIndex 177), mark173, mark177, template473, [
       (EN.Certificate.SharedKeys.v19954, maskMove663), (EN.Certificate.SharedKeys.v23805,
       maskMove1465)]⟩,
     ⟨(blockIndex 173), (blockIndex 179), mark173, mark179, template473, [
       (EN.Certificate.SharedKeys.v19953, maskMove664), (EN.Certificate.SharedKeys.v23804,
       maskMove1466)]⟩,
     ⟨(blockIndex 173), (blockIndex 180), mark173, mark180, template473, [
       (EN.Certificate.SharedKeys.v19957, maskMove664), (EN.Certificate.SharedKeys.v23808,
       maskMove1466)]⟩,
     ⟨(blockIndex 173), (blockIndex 181), mark173, mark181, template474, [
       (EN.Certificate.SharedKeys.v20502, maskMove666), (EN.Certificate.SharedKeys.v23983,
       maskMove1468)]⟩,
     ⟨(blockIndex 173), (blockIndex 182), mark173, mark182, template474, [
       (EN.Certificate.SharedKeys.v20508, maskMove666), (EN.Certificate.SharedKeys.v23986,
       maskMove1468)]⟩,
     ⟨(blockIndex 173), (blockIndex 184), mark173, mark184, template474, [
       (EN.Certificate.SharedKeys.v20506, maskMove666), (EN.Certificate.SharedKeys.v23985,
       maskMove1468)]⟩,
     ⟨(blockIndex 173), (blockIndex 185), mark173, mark185, template474, [
       (EN.Certificate.SharedKeys.v20507, maskMove666), (EN.Certificate.SharedKeys.v23984,
       maskMove1468)]⟩,
     ⟨(blockIndex 173), (blockIndex 186), mark173, mark186, template474, [
       (EN.Certificate.SharedKeys.v20505, maskMove666), (EN.Certificate.SharedKeys.v23986,
       maskMove1470)]⟩,
     ⟨(blockIndex 173), (blockIndex 188), mark173, mark188, template474, [
       (EN.Certificate.SharedKeys.v20503, maskMove666), (EN.Certificate.SharedKeys.v23984,
       maskMove1470)]⟩,
     ⟨(blockIndex 173), (blockIndex 189), mark173, mark189, template474, [
       (EN.Certificate.SharedKeys.v20509, maskMove666), (EN.Certificate.SharedKeys.v23987,
       maskMove1470)]⟩,
     ⟨(blockIndex 173), (blockIndex 190), mark173, mark190, template475, [
       (EN.Certificate.SharedKeys.v27813, maskMove675), (EN.Certificate.SharedKeys.v33336,
       maskMove1479)]⟩,
     ⟨(blockIndex 173), (blockIndex 191), mark173, mark191, template475, [
       (EN.Certificate.SharedKeys.v27820, maskMove675), (EN.Certificate.SharedKeys.v33338,
       maskMove1479)]⟩,
     ⟨(blockIndex 173), (blockIndex 192), mark173, mark192, template475, [
       (EN.Certificate.SharedKeys.v27821, maskMove675), (EN.Certificate.SharedKeys.v33339,
       maskMove1479)]⟩,
     ⟨(blockIndex 173), (blockIndex 193), mark173, mark193, template475, [
       (EN.Certificate.SharedKeys.v27817, maskMove675), (EN.Certificate.SharedKeys.v33337,
       maskMove1479)]⟩,
     ⟨(blockIndex 173), (blockIndex 194), mark173, mark194, template475, [
       (EN.Certificate.SharedKeys.v27814, maskMove675), (EN.Certificate.SharedKeys.v33338,
       maskMove1480)]⟩,
     ⟨(blockIndex 173), (blockIndex 195), mark173, mark195, template475, [
       (EN.Certificate.SharedKeys.v27815, maskMove675), (EN.Certificate.SharedKeys.v33339,
       maskMove1480)]⟩,
     ⟨(blockIndex 173), (blockIndex 196), mark173, mark196, template475, [
       (EN.Certificate.SharedKeys.v27822, maskMove675), (EN.Certificate.SharedKeys.v33341,
       maskMove1479)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives19520
end
end
end
end
