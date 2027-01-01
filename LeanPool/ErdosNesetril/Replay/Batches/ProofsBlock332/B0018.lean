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
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part032
public import LeanPool.ErdosNesetril.Certificate.ReplayPreparedTargets
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part053
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part060
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part067
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0044287
public import LeanPool.ErdosNesetril.Certificate.ReplayFastTargetImages
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0045055
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0048115
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0048828
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0048892
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0058935
public import LeanPool.ErdosNesetril.Certificate.ReplayRepresentativeBuilders
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock332FlagMarksPart.B0000
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions.Block332.FlagMarks.Part012
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock332MaskMovesPart.B0000
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock332MaskMovesPart.B0001
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock332TemplatesPart.B0000
public import LeanPool.ErdosNesetril.Replay.Keys.P034
public import LeanPool.ErdosNesetril.Replay.Keys.P040
public import LeanPool.ErdosNesetril.Replay.Keys.P041
public import LeanPool.ErdosNesetril.Replay.Keys.P044
public import LeanPool.ErdosNesetril.Replay.Keys.P046
public import LeanPool.ErdosNesetril.Replay.Keys.P051
public import LeanPool.ErdosNesetril.Replay.Keys.P056
public import LeanPool.ErdosNesetril.Replay.Keys.P057
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum5
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum6
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part002
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part003
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part004
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part007
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part008
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part009
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part075
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0044470
public import LeanPool.ErdosNesetril.Replay.Keys.P014
public import LeanPool.ErdosNesetril.Replay.Keys.P042
public import LeanPool.ErdosNesetril.Replay.Keys.P045
public import LeanPool.ErdosNesetril.Replay.Keys.P048
public import LeanPool.ErdosNesetril.Replay.Keys.P052
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0044539
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0048627
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0048565
public import LeanPool.ErdosNesetril.Replay.Keys.P043
public import LeanPool.ErdosNesetril.Replay.Keys.P049
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0048754
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0048694
public import LeanPool.ErdosNesetril.Replay.Keys.P053
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0048756
public import LeanPool.ErdosNesetril.Replay.Keys.P054
public import LeanPool.ErdosNesetril.Replay.Keys.P055
public import LeanPool.ErdosNesetril.Replay.Keys.P004
public import LeanPool.ErdosNesetril.Replay.Keys.P009
public import LeanPool.ErdosNesetril.Replay.Keys.P011
public import LeanPool.ErdosNesetril.Replay.Keys.P012
public import LeanPool.ErdosNesetril.Replay.Keys.P013
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part010
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part011
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part012
public import LeanPool.ErdosNesetril.Replay.Keys.P016
public import LeanPool.ErdosNesetril.Replay.Keys.P018
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part039
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0007931
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0044536
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0044539
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0061176
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0065468
public import LeanPool.ErdosNesetril.Replay.Keys.P035
public import LeanPool.ErdosNesetril.Replay.Keys.P036
public import LeanPool.ErdosNesetril.Replay.Keys.P050
public import LeanPool.ErdosNesetril.Replay.Keys.P060
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0059132
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0111991
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0111981
public import LeanPool.ErdosNesetril.Replay.Keys.P047
public import LeanPool.ErdosNesetril.Replay.Keys.P058
public import LeanPool.ErdosNesetril.Replay.Keys.P059
public import LeanPool.ErdosNesetril.Replay.Keys.P061
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part013
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part008
public import LeanPool.ErdosNesetril.Replay.Keys.P015
public import LeanPool.ErdosNesetril.Replay.Keys.P019
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0113657
public import LeanPool.ErdosNesetril.Replay.Keys.P062
public import LeanPool.ErdosNesetril.Replay.Keys.P020

/-! Check a batch of rooted flag data and its contribution to the gluing sum. -/

@[expose] public section

/- ENReplay.Batches.ProofsBlock332.B0018 -/
section
section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives13280


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0010

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 70), (blockIndex 298), mark70, mark298, template345, [
      (EN.Certificate.SharedKeys.v34317, maskMove571), (EN.Certificate.SharedKeys.v34648,
      maskMove1348)]⟩,
     ⟨(blockIndex 70), (blockIndex 299), mark70, mark299, template345, [
       (EN.Certificate.SharedKeys.v34318, maskMove571), (EN.Certificate.SharedKeys.v34658,
       maskMove1346)]⟩,
     ⟨(blockIndex 70), (blockIndex 300), mark70, mark300, template345, [
       (EN.Certificate.SharedKeys.v34319, maskMove571), (EN.Certificate.SharedKeys.v34660,
       maskMove1346)]⟩,
     ⟨(blockIndex 70), (blockIndex 301), mark70, mark301, template345, [
       (EN.Certificate.SharedKeys.v34320, maskMove571), (EN.Certificate.SharedKeys.v34661,
       maskMove1346)]⟩,
     ⟨(blockIndex 71), (blockIndex 71), mark71, mark71, template323, [
       (EN.Certificate.SharedKeys.v19871, maskMove154), (EN.Certificate.SharedKeys.v23464,
       maskMove898)]⟩,
     ⟨(blockIndex 71), (blockIndex 72), mark71, mark72, template323, [
       (EN.Certificate.SharedKeys.v19872, maskMove154), (EN.Certificate.SharedKeys.v23465,
       maskMove898)]⟩,
     ⟨(blockIndex 71), (blockIndex 73), mark71, mark73, template323, [
       (EN.Certificate.SharedKeys.v19863, maskMove155), (EN.Certificate.SharedKeys.v23457,
       maskMove901)]⟩,
     ⟨(blockIndex 71), (blockIndex 74), mark71, mark74, template323, [
       (EN.Certificate.SharedKeys.v19873, maskMove154), (EN.Certificate.SharedKeys.v23466,
       maskMove898)]⟩,
     ⟨(blockIndex 71), (blockIndex 75), mark71, mark75, template323, [
       (EN.Certificate.SharedKeys.v19875, maskMove154), (EN.Certificate.SharedKeys.v23467,
       maskMove898)]⟩,
     ⟨(blockIndex 71), (blockIndex 76), mark71, mark76, template323, [
       (EN.Certificate.SharedKeys.v19874, maskMove155), (EN.Certificate.SharedKeys.v23466,
       maskMove901)]⟩,
     ⟨(blockIndex 71), (blockIndex 77), mark71, mark77, template323, [
       (EN.Certificate.SharedKeys.v19876, maskMove155), (EN.Certificate.SharedKeys.v23468,
       maskMove899)]⟩,
     ⟨(blockIndex 71), (blockIndex 108), mark71, mark108, template324, [
       (EN.Certificate.SharedKeys.v24437, maskMove192), (EN.Certificate.SharedKeys.v27260,
       maskMove940)]⟩,
     ⟨(blockIndex 71), (blockIndex 110), mark71, mark110, template324, [
       (EN.Certificate.SharedKeys.v24439, maskMove192), (EN.Certificate.SharedKeys.v27261,
       maskMove940)]⟩,
     ⟨(blockIndex 71), (blockIndex 111), mark71, mark111, template324, [
       (EN.Certificate.SharedKeys.v24438, maskMove192), (EN.Certificate.SharedKeys.v27250,
       maskMove939)]⟩,
     ⟨(blockIndex 71), (blockIndex 112), mark71, mark112, template324, [
       (EN.Certificate.SharedKeys.v24441, maskMove192), (EN.Certificate.SharedKeys.v27265,
       maskMove940)]⟩,
     ⟨(blockIndex 71), (blockIndex 113), mark71, mark113, template324, [
       (EN.Certificate.SharedKeys.v24440, maskMove192), (EN.Certificate.SharedKeys.v27264,
       maskMove940)]⟩,
     ⟨(blockIndex 71), (blockIndex 114), mark71, mark114, template324, [
       (EN.Certificate.SharedKeys.v24442, maskMove192), (EN.Certificate.SharedKeys.v27263,
       maskMove940)]⟩,
     ⟨(blockIndex 71), (blockIndex 115), mark71, mark115, template324, [
       (EN.Certificate.SharedKeys.v24443, maskMove192), (EN.Certificate.SharedKeys.v27268,
       maskMove940)]⟩,
     ⟨(blockIndex 71), (blockIndex 116), mark71, mark116, template325, [
       (EN.Certificate.SharedKeys.v26228, maskMove241), (EN.Certificate.SharedKeys.v30661,
       maskMove986)]⟩,
     ⟨(blockIndex 71), (blockIndex 117), mark71, mark117, template325, [
       (EN.Certificate.SharedKeys.v26218, maskMove241), (EN.Certificate.SharedKeys.v30670,
       maskMove986)]⟩,
     ⟨(blockIndex 71), (blockIndex 118), mark71, mark118, template325, [
       (EN.Certificate.SharedKeys.v26237, maskMove241), (EN.Certificate.SharedKeys.v30679,
       maskMove986)]⟩,
     ⟨(blockIndex 71), (blockIndex 119), mark71, mark119, template325, [
       (EN.Certificate.SharedKeys.v26239, maskMove241), (EN.Certificate.SharedKeys.v30680,
       maskMove986)]⟩,
     ⟨(blockIndex 71), (blockIndex 120), mark71, mark120, template325, [
       (EN.Certificate.SharedKeys.v26240, maskMove241), (EN.Certificate.SharedKeys.v30681,
       maskMove986)]⟩,
     ⟨(blockIndex 71), (blockIndex 121), mark71, mark121, template325, [
       (EN.Certificate.SharedKeys.v26243, maskMove241), (EN.Certificate.SharedKeys.v30682,
       maskMove986)]⟩,
     ⟨(blockIndex 71), (blockIndex 122), mark71, mark122, template325, [
       (EN.Certificate.SharedKeys.v26241, maskMove241), (EN.Certificate.SharedKeys.v30683,
       maskMove986)]⟩,
     ⟨(blockIndex 71), (blockIndex 123), mark71, mark123, template325, [
       (EN.Certificate.SharedKeys.v26245, maskMove241), (EN.Certificate.SharedKeys.v30684,
       maskMove986)]⟩,
     ⟨(blockIndex 71), (blockIndex 124), mark71, mark124, template326, [
       (EN.Certificate.SharedKeys.v26385, maskMove244), (EN.Certificate.SharedKeys.v30713,
       maskMove990)]⟩,
     ⟨(blockIndex 71), (blockIndex 125), mark71, mark125, template326, [
       (EN.Certificate.SharedKeys.v26384, maskMove245), (EN.Certificate.SharedKeys.v30722,
       maskMove990)]⟩,
     ⟨(blockIndex 71), (blockIndex 126), mark71, mark126, template326, [
       (EN.Certificate.SharedKeys.v26394, maskMove245), (EN.Certificate.SharedKeys.v30728,
       maskMove990)]⟩,
     ⟨(blockIndex 71), (blockIndex 127), mark71, mark127, template326, [
       (EN.Certificate.SharedKeys.v26397, maskMove245), (EN.Certificate.SharedKeys.v30729,
       maskMove990)]⟩,
     ⟨(blockIndex 71), (blockIndex 128), mark71, mark128, template326, [
       (EN.Certificate.SharedKeys.v26395, maskMove244), (EN.Certificate.SharedKeys.v30713,
       maskMove992)]⟩,
     ⟨(blockIndex 71), (blockIndex 129), mark71, mark129, template326, [
       (EN.Certificate.SharedKeys.v26398, maskMove245), (EN.Certificate.SharedKeys.v30730,
       maskMove990)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives13280
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives13312


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0010

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 71), (blockIndex 130), mark71, mark130, template326, [
      (EN.Certificate.SharedKeys.v26401, maskMove245), (EN.Certificate.SharedKeys.v30731,
      maskMove990)]⟩,
     ⟨(blockIndex 71), (blockIndex 131), mark71, mark131, template326, [
       (EN.Certificate.SharedKeys.v26399, maskMove245), (EN.Certificate.SharedKeys.v30730,
       maskMove992)]⟩,
     ⟨(blockIndex 71), (blockIndex 132), mark71, mark132, template326, [
       (EN.Certificate.SharedKeys.v26403, maskMove245), (EN.Certificate.SharedKeys.v30731,
       maskMove992)]⟩,
     ⟨(blockIndex 71), (blockIndex 133), mark71, mark133, template327, [
       (EN.Certificate.SharedKeys.v27120, maskMove254), (EN.Certificate.SharedKeys.v31187,
       maskMove1001)]⟩,
     ⟨(blockIndex 71), (blockIndex 134), mark71, mark134, template327, [
       (EN.Certificate.SharedKeys.v27131, maskMove254), (EN.Certificate.SharedKeys.v31197,
       maskMove1001)]⟩,
     ⟨(blockIndex 71), (blockIndex 135), mark71, mark135, template327, [
       (EN.Certificate.SharedKeys.v27141, maskMove254), (EN.Certificate.SharedKeys.v31207,
       maskMove1001)]⟩,
     ⟨(blockIndex 71), (blockIndex 136), mark71, mark136, template327, [
       (EN.Certificate.SharedKeys.v27143, maskMove254), (EN.Certificate.SharedKeys.v31208,
       maskMove1001)]⟩,
     ⟨(blockIndex 71), (blockIndex 137), mark71, mark137, template327, [
       (EN.Certificate.SharedKeys.v27144, maskMove254), (EN.Certificate.SharedKeys.v31210,
       maskMove1001)]⟩,
     ⟨(blockIndex 71), (blockIndex 138), mark71, mark138, template327, [
       (EN.Certificate.SharedKeys.v27146, maskMove254), (EN.Certificate.SharedKeys.v31211,
       maskMove1001)]⟩,
     ⟨(blockIndex 71), (blockIndex 139), mark71, mark139, template327, [
       (EN.Certificate.SharedKeys.v27145, maskMove254), (EN.Certificate.SharedKeys.v31209,
       maskMove1001)]⟩,
     ⟨(blockIndex 71), (blockIndex 140), mark71, mark140, template327, [
       (EN.Certificate.SharedKeys.v27148, maskMove254), (EN.Certificate.SharedKeys.v31212,
       maskMove1001)]⟩,
     ⟨(blockIndex 71), (blockIndex 141), mark71, mark141, template327, [
       (EN.Certificate.SharedKeys.v27150, maskMove254), (EN.Certificate.SharedKeys.v31213,
       maskMove1001)]⟩,
     ⟨(blockIndex 71), (blockIndex 142), mark71, mark142, template328, [
       (EN.Certificate.SharedKeys.v27241, maskMove256), (EN.Certificate.SharedKeys.v31249,
       maskMove1005)]⟩,
     ⟨(blockIndex 71), (blockIndex 143), mark71, mark143, template328, [
       (EN.Certificate.SharedKeys.v27249, maskMove256), (EN.Certificate.SharedKeys.v31259,
       maskMove1005)]⟩,
     ⟨(blockIndex 71), (blockIndex 144), mark71, mark144, template328, [
       (EN.Certificate.SharedKeys.v27259, maskMove256), (EN.Certificate.SharedKeys.v31266,
       maskMove1005)]⟩,
     ⟨(blockIndex 71), (blockIndex 145), mark71, mark145, template328, [
       (EN.Certificate.SharedKeys.v27261, maskMove256), (EN.Certificate.SharedKeys.v31267,
       maskMove1005)]⟩,
     ⟨(blockIndex 71), (blockIndex 146), mark71, mark146, template328, [
       (EN.Certificate.SharedKeys.v27250, maskMove257), (EN.Certificate.SharedKeys.v31249,
       maskMove1007)]⟩,
     ⟨(blockIndex 71), (blockIndex 147), mark71, mark147, template328, [
       (EN.Certificate.SharedKeys.v27262, maskMove256), (EN.Certificate.SharedKeys.v31269,
       maskMove1005)]⟩,
     ⟨(blockIndex 71), (blockIndex 148), mark71, mark148, template328, [
       (EN.Certificate.SharedKeys.v27264, maskMove256), (EN.Certificate.SharedKeys.v31270,
       maskMove1005)]⟩,
     ⟨(blockIndex 71), (blockIndex 149), mark71, mark149, template328, [
       (EN.Certificate.SharedKeys.v27263, maskMove256), (EN.Certificate.SharedKeys.v31268,
       maskMove1005)]⟩,
     ⟨(blockIndex 71), (blockIndex 150), mark71, mark150, template328, [
       (EN.Certificate.SharedKeys.v27266, maskMove256), (EN.Certificate.SharedKeys.v31269,
       maskMove1007)]⟩,
     ⟨(blockIndex 71), (blockIndex 151), mark71, mark151, template328, [
       (EN.Certificate.SharedKeys.v27268, maskMove256), (EN.Certificate.SharedKeys.v31270,
       maskMove1007)]⟩,
     ⟨(blockIndex 71), (blockIndex 152), mark71, mark152, template329, [
       (EN.Certificate.SharedKeys.v06825, maskMove20)]⟩,
     ⟨(blockIndex 71), (blockIndex 153), mark71, mark153, template330, [
       (EN.Certificate.SharedKeys.v25089, maskMove340), (EN.Certificate.SharedKeys.v28713,
       maskMove1086)]⟩,
     ⟨(blockIndex 71), (blockIndex 154), mark71, mark154, template329, [
       (EN.Certificate.SharedKeys.v06869, maskMove20)]⟩,
     ⟨(blockIndex 71), (blockIndex 155), mark71, mark155, template330, [
       (EN.Certificate.SharedKeys.v25103, maskMove340), (EN.Certificate.SharedKeys.v28732,
       maskMove1086)]⟩,
     ⟨(blockIndex 71), (blockIndex 156), mark71, mark156, template329, [
       (EN.Certificate.SharedKeys.v06911, maskMove20)]⟩,
     ⟨(blockIndex 71), (blockIndex 157), mark71, mark157, template330, [
       (EN.Certificate.SharedKeys.v25109, maskMove340), (EN.Certificate.SharedKeys.v28747,
       maskMove1086)]⟩,
     ⟨(blockIndex 71), (blockIndex 158), mark71, mark158, template329, [
       (EN.Certificate.SharedKeys.v06917, maskMove20)]⟩,
     ⟨(blockIndex 71), (blockIndex 159), mark71, mark159, template330, [
       (EN.Certificate.SharedKeys.v25096, maskMove340), (EN.Certificate.SharedKeys.v28740,
       maskMove1086)]⟩,
     ⟨(blockIndex 71), (blockIndex 160), mark71, mark160, template329, [
       (EN.Certificate.SharedKeys.v06923, maskMove20)]⟩,
     ⟨(blockIndex 71), (blockIndex 161), mark71, mark161, template330, [
       (EN.Certificate.SharedKeys.v25110, maskMove340), (EN.Certificate.SharedKeys.v28749,
       maskMove1086)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives13312
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives13344


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0010

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 71), (blockIndex 162), mark71, mark162, template329, [
      (EN.Certificate.SharedKeys.v06930, maskMove20)]⟩,
     ⟨(blockIndex 71), (blockIndex 163), mark71, mark163, template330, [
       (EN.Certificate.SharedKeys.v25111, maskMove340), (EN.Certificate.SharedKeys.v28750,
       maskMove1086)]⟩,
     ⟨(blockIndex 71), (blockIndex 164), mark71, mark164, template330, [
       (EN.Certificate.SharedKeys.v25112, maskMove340), (EN.Certificate.SharedKeys.v28752,
       maskMove1086)]⟩,
     ⟨(blockIndex 71), (blockIndex 165), mark71, mark165, template331, [
       (EN.Certificate.SharedKeys.v25273, maskMove344), (EN.Certificate.SharedKeys.v28846,
       maskMove1088)]⟩,
     ⟨(blockIndex 71), (blockIndex 166), mark71, mark166, template331, [
       (EN.Certificate.SharedKeys.v25288, maskMove344), (EN.Certificate.SharedKeys.v28876,
       maskMove1088)]⟩,
     ⟨(blockIndex 71), (blockIndex 167), mark71, mark167, template331, [
       (EN.Certificate.SharedKeys.v25294, maskMove344), (EN.Certificate.SharedKeys.v28891,
       maskMove1088)]⟩,
     ⟨(blockIndex 71), (blockIndex 168), mark71, mark168, template331, [
       (EN.Certificate.SharedKeys.v25281, maskMove344), (EN.Certificate.SharedKeys.v28884,
       maskMove1088)]⟩,
     ⟨(blockIndex 71), (blockIndex 169), mark71, mark169, template331, [
       (EN.Certificate.SharedKeys.v25281, maskMove345), (EN.Certificate.SharedKeys.v28857,
       maskMove1088)]⟩,
     ⟨(blockIndex 71), (blockIndex 170), mark71, mark170, template331, [
       (EN.Certificate.SharedKeys.v25295, maskMove344), (EN.Certificate.SharedKeys.v28893,
       maskMove1088)]⟩,
     ⟨(blockIndex 71), (blockIndex 171), mark71, mark171, template331, [
       (EN.Certificate.SharedKeys.v25296, maskMove344), (EN.Certificate.SharedKeys.v28894,
       maskMove1088)]⟩,
     ⟨(blockIndex 71), (blockIndex 172), mark71, mark172, template331, [
       (EN.Certificate.SharedKeys.v25297, maskMove344), (EN.Certificate.SharedKeys.v28896,
       maskMove1088)]⟩,
     ⟨(blockIndex 71), (blockIndex 173), mark71, mark173, template332, [
       (EN.Certificate.SharedKeys.v25454, maskMove355), (EN.Certificate.SharedKeys.v29417,
       maskMove1095)]⟩,
     ⟨(blockIndex 71), (blockIndex 174), mark71, mark174, template332, [
       (EN.Certificate.SharedKeys.v25460, maskMove355), (EN.Certificate.SharedKeys.v29438,
       maskMove1095)]⟩,
     ⟨(blockIndex 71), (blockIndex 175), mark71, mark175, template332, [
       (EN.Certificate.SharedKeys.v25473, maskMove355), (EN.Certificate.SharedKeys.v29455,
       maskMove1095)]⟩,
     ⟨(blockIndex 71), (blockIndex 176), mark71, mark176, template332, [
       (EN.Certificate.SharedKeys.v25468, maskMove355), (EN.Certificate.SharedKeys.v29447,
       maskMove1095)]⟩,
     ⟨(blockIndex 71), (blockIndex 177), mark71, mark177, template332, [
       (EN.Certificate.SharedKeys.v25464, maskMove357), (EN.Certificate.SharedKeys.v29458,
       maskMove1095)]⟩,
     ⟨(blockIndex 71), (blockIndex 178), mark71, mark178, template332, [
       (EN.Certificate.SharedKeys.v25474, maskMove355), (EN.Certificate.SharedKeys.v29459,
       maskMove1095)]⟩,
     ⟨(blockIndex 71), (blockIndex 179), mark71, mark179, template332, [
       (EN.Certificate.SharedKeys.v25470, maskMove357), (EN.Certificate.SharedKeys.v29456,
       maskMove1095)]⟩,
     ⟨(blockIndex 71), (blockIndex 180), mark71, mark180, template332, [
       (EN.Certificate.SharedKeys.v25475, maskMove355), (EN.Certificate.SharedKeys.v29461,
       maskMove1095)]⟩,
     ⟨(blockIndex 71), (blockIndex 181), mark71, mark181, template333, [
       (EN.Certificate.SharedKeys.v25532, maskMove361), (EN.Certificate.SharedKeys.v29574,
       maskMove1097)]⟩,
     ⟨(blockIndex 71), (blockIndex 182), mark71, mark182, template333, [
       (EN.Certificate.SharedKeys.v25550, maskMove361), (EN.Certificate.SharedKeys.v29607,
       maskMove1097)]⟩,
     ⟨(blockIndex 71), (blockIndex 183), mark71, mark183, template333, [
       (EN.Certificate.SharedKeys.v25564, maskMove361), (EN.Certificate.SharedKeys.v29624,
       maskMove1097)]⟩,
     ⟨(blockIndex 71), (blockIndex 184), mark71, mark184, template333, [
       (EN.Certificate.SharedKeys.v25558, maskMove361), (EN.Certificate.SharedKeys.v29616,
       maskMove1097)]⟩,
     ⟨(blockIndex 71), (blockIndex 185), mark71, mark185, template333, [
       (EN.Certificate.SharedKeys.v25541, maskMove361), (EN.Certificate.SharedKeys.v29586,
       maskMove1097)]⟩,
     ⟨(blockIndex 71), (blockIndex 186), mark71, mark186, template333, [
       (EN.Certificate.SharedKeys.v25566, maskMove361), (EN.Certificate.SharedKeys.v29627,
       maskMove1097)]⟩,
     ⟨(blockIndex 71), (blockIndex 187), mark71, mark187, template333, [
       (EN.Certificate.SharedKeys.v25567, maskMove361), (EN.Certificate.SharedKeys.v29628,
       maskMove1097)]⟩,
     ⟨(blockIndex 71), (blockIndex 188), mark71, mark188, template333, [
       (EN.Certificate.SharedKeys.v25565, maskMove361), (EN.Certificate.SharedKeys.v29625,
       maskMove1097)]⟩,
     ⟨(blockIndex 71), (blockIndex 189), mark71, mark189, template333, [
       (EN.Certificate.SharedKeys.v25568, maskMove361), (EN.Certificate.SharedKeys.v29630,
       maskMove1097)]⟩,
     ⟨(blockIndex 71), (blockIndex 190), mark71, mark190, template334, [
       (EN.Certificate.SharedKeys.v28713, maskMove389), (EN.Certificate.SharedKeys.v31544,
       maskMove1135)]⟩,
     ⟨(blockIndex 71), (blockIndex 191), mark71, mark191, template334, [
       (EN.Certificate.SharedKeys.v28723, maskMove389), (EN.Certificate.SharedKeys.v31553,
       maskMove1135)]⟩,
     ⟨(blockIndex 71), (blockIndex 192), mark71, mark192, template334, [
       (EN.Certificate.SharedKeys.v28747, maskMove389), (EN.Certificate.SharedKeys.v31568,
       maskMove1135)]⟩,
     ⟨(blockIndex 71), (blockIndex 193), mark71, mark193, template334, [
       (EN.Certificate.SharedKeys.v28740, maskMove389), (EN.Certificate.SharedKeys.v31562,
       maskMove1135)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives13344
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives13376


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0010

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 71), (blockIndex 194), mark71, mark194, template334, [
      (EN.Certificate.SharedKeys.v28748, maskMove389), (EN.Certificate.SharedKeys.v31569,
      maskMove1135)]⟩,
     ⟨(blockIndex 71), (blockIndex 195), mark71, mark195, template334, [
       (EN.Certificate.SharedKeys.v28750, maskMove389), (EN.Certificate.SharedKeys.v31570,
       maskMove1135)]⟩,
     ⟨(blockIndex 71), (blockIndex 196), mark71, mark196, template334, [
       (EN.Certificate.SharedKeys.v28751, maskMove389), (EN.Certificate.SharedKeys.v31571,
       maskMove1135)]⟩,
     ⟨(blockIndex 71), (blockIndex 197), mark71, mark197, template334, [
       (EN.Certificate.SharedKeys.v28752, maskMove389), (EN.Certificate.SharedKeys.v31572,
       maskMove1135)]⟩,
     ⟨(blockIndex 71), (blockIndex 198), mark71, mark198, template335, [
       (EN.Certificate.SharedKeys.v28846, maskMove391), (EN.Certificate.SharedKeys.v31596,
       maskMove1139)]⟩,
     ⟨(blockIndex 71), (blockIndex 199), mark71, mark199, template335, [
       (EN.Certificate.SharedKeys.v28867, maskMove391), (EN.Certificate.SharedKeys.v31604,
       maskMove1141)]⟩,
     ⟨(blockIndex 71), (blockIndex 200), mark71, mark200, template335, [
       (EN.Certificate.SharedKeys.v28891, maskMove391), (EN.Certificate.SharedKeys.v31609,
       maskMove1141)]⟩,
     ⟨(blockIndex 71), (blockIndex 201), mark71, mark201, template335, [
       (EN.Certificate.SharedKeys.v28884, maskMove391), (EN.Certificate.SharedKeys.v31610,
       maskMove1139)]⟩,
     ⟨(blockIndex 71), (blockIndex 202), mark71, mark202, template335, [
       (EN.Certificate.SharedKeys.v28857, maskMove391), (EN.Certificate.SharedKeys.v31595,
       maskMove1141)]⟩,
     ⟨(blockIndex 71), (blockIndex 203), mark71, mark203, template335, [
       (EN.Certificate.SharedKeys.v28892, maskMove391), (EN.Certificate.SharedKeys.v31613,
       maskMove1141)]⟩,
     ⟨(blockIndex 71), (blockIndex 204), mark71, mark204, template335, [
       (EN.Certificate.SharedKeys.v28894, maskMove391), (EN.Certificate.SharedKeys.v31614,
       maskMove1141)]⟩,
     ⟨(blockIndex 71), (blockIndex 205), mark71, mark205, template335, [
       (EN.Certificate.SharedKeys.v28895, maskMove391), (EN.Certificate.SharedKeys.v31611,
       maskMove1141)]⟩,
     ⟨(blockIndex 71), (blockIndex 206), mark71, mark206, template335, [
       (EN.Certificate.SharedKeys.v28896, maskMove391), (EN.Certificate.SharedKeys.v31612,
       maskMove1141)]⟩,
     ⟨(blockIndex 71), (blockIndex 207), mark71, mark207, template336, [
       (EN.Certificate.SharedKeys.v29417, maskMove404), (EN.Certificate.SharedKeys.v31932,
       maskMove1150)]⟩,
     ⟨(blockIndex 71), (blockIndex 208), mark71, mark208, template336, [
       (EN.Certificate.SharedKeys.v29428, maskMove404), (EN.Certificate.SharedKeys.v31942,
       maskMove1150)]⟩,
     ⟨(blockIndex 71), (blockIndex 209), mark71, mark209, template336, [
       (EN.Certificate.SharedKeys.v29455, maskMove404), (EN.Certificate.SharedKeys.v31959,
       maskMove1150)]⟩,
     ⟨(blockIndex 71), (blockIndex 210), mark71, mark210, template336, [
       (EN.Certificate.SharedKeys.v29447, maskMove404), (EN.Certificate.SharedKeys.v31952,
       maskMove1150)]⟩,
     ⟨(blockIndex 71), (blockIndex 211), mark71, mark211, template336, [
       (EN.Certificate.SharedKeys.v29457, maskMove404), (EN.Certificate.SharedKeys.v31961,
       maskMove1150)]⟩,
     ⟨(blockIndex 71), (blockIndex 212), mark71, mark212, template336, [
       (EN.Certificate.SharedKeys.v29459, maskMove404), (EN.Certificate.SharedKeys.v31962,
       maskMove1150)]⟩,
     ⟨(blockIndex 71), (blockIndex 213), mark71, mark213, template336, [
       (EN.Certificate.SharedKeys.v29456, maskMove404), (EN.Certificate.SharedKeys.v31960,
       maskMove1150)]⟩,
     ⟨(blockIndex 71), (blockIndex 214), mark71, mark214, template336, [
       (EN.Certificate.SharedKeys.v29460, maskMove404), (EN.Certificate.SharedKeys.v31963,
       maskMove1150)]⟩,
     ⟨(blockIndex 71), (blockIndex 215), mark71, mark215, template336, [
       (EN.Certificate.SharedKeys.v29461, maskMove404), (EN.Certificate.SharedKeys.v31964,
       maskMove1150)]⟩,
     ⟨(blockIndex 71), (blockIndex 216), mark71, mark216, template337, [
       (EN.Certificate.SharedKeys.v29574, maskMove407), (EN.Certificate.SharedKeys.v31994,
       maskMove1154)]⟩,
     ⟨(blockIndex 71), (blockIndex 217), mark71, mark217, template337, [
       (EN.Certificate.SharedKeys.v29597, maskMove407), (EN.Certificate.SharedKeys.v32003,
       maskMove1156)]⟩,
     ⟨(blockIndex 71), (blockIndex 218), mark71, mark218, template337, [
       (EN.Certificate.SharedKeys.v29624, maskMove407), (EN.Certificate.SharedKeys.v32009,
       maskMove1156)]⟩,
     ⟨(blockIndex 71), (blockIndex 219), mark71, mark219, template337, [
       (EN.Certificate.SharedKeys.v29616, maskMove407), (EN.Certificate.SharedKeys.v32010,
       maskMove1154)]⟩,
     ⟨(blockIndex 71), (blockIndex 220), mark71, mark220, template337, [
       (EN.Certificate.SharedKeys.v29586, maskMove407), (EN.Certificate.SharedKeys.v31993,
       maskMove1156)]⟩,
     ⟨(blockIndex 71), (blockIndex 221), mark71, mark221, template337, [
       (EN.Certificate.SharedKeys.v29626, maskMove407), (EN.Certificate.SharedKeys.v32014,
       maskMove1156)]⟩,
     ⟨(blockIndex 71), (blockIndex 222), mark71, mark222, template337, [
       (EN.Certificate.SharedKeys.v29628, maskMove407), (EN.Certificate.SharedKeys.v32015,
       maskMove1156)]⟩,
     ⟨(blockIndex 71), (blockIndex 223), mark71, mark223, template337, [
       (EN.Certificate.SharedKeys.v29625, maskMove407), (EN.Certificate.SharedKeys.v32011,
       maskMove1156)]⟩,
     ⟨(blockIndex 71), (blockIndex 224), mark71, mark224, template337, [
       (EN.Certificate.SharedKeys.v29629, maskMove407), (EN.Certificate.SharedKeys.v32012,
       maskMove1156)]⟩,
     ⟨(blockIndex 71), (blockIndex 225), mark71, mark225, template337, [
       (EN.Certificate.SharedKeys.v29630, maskMove407), (EN.Certificate.SharedKeys.v32013,
       maskMove1156)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives13376
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives13408


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0010

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 71), (blockIndex 226), mark71, mark226, template338, [
      (EN.Certificate.SharedKeys.v32420, maskMove508), (EN.Certificate.SharedKeys.v33665,
      maskMove1253)]⟩,
     ⟨(blockIndex 71), (blockIndex 227), mark71, mark227, template338, [
       (EN.Certificate.SharedKeys.v32429, maskMove508), (EN.Certificate.SharedKeys.v33686,
       maskMove1253)]⟩,
     ⟨(blockIndex 71), (blockIndex 228), mark71, mark228, template338, [
       (EN.Certificate.SharedKeys.v32437, maskMove508), (EN.Certificate.SharedKeys.v33695,
       maskMove1253)]⟩,
     ⟨(blockIndex 71), (blockIndex 229), mark71, mark229, template338, [
       (EN.Certificate.SharedKeys.v32438, maskMove508), (EN.Certificate.SharedKeys.v33696,
       maskMove1253)]⟩,
     ⟨(blockIndex 71), (blockIndex 230), mark71, mark230, template338, [
       (EN.Certificate.SharedKeys.v32441, maskMove508), (EN.Certificate.SharedKeys.v33701,
       maskMove1253)]⟩,
     ⟨(blockIndex 71), (blockIndex 231), mark71, mark231, template338, [
       (EN.Certificate.SharedKeys.v32442, maskMove508), (EN.Certificate.SharedKeys.v33702,
       maskMove1253)]⟩,
     ⟨(blockIndex 71), (blockIndex 232), mark71, mark232, template338, [
       (EN.Certificate.SharedKeys.v32439, maskMove508), (EN.Certificate.SharedKeys.v33698,
       maskMove1253)]⟩,
     ⟨(blockIndex 71), (blockIndex 233), mark71, mark233, template338, [
       (EN.Certificate.SharedKeys.v32440, maskMove508), (EN.Certificate.SharedKeys.v33699,
       maskMove1253)]⟩,
     ⟨(blockIndex 71), (blockIndex 234), mark71, mark234, template339, [
       (EN.Certificate.SharedKeys.v32478, maskMove511), (EN.Certificate.SharedKeys.v33756,
       maskMove1255)]⟩,
     ⟨(blockIndex 71), (blockIndex 235), mark71, mark235, template339, [
       (EN.Certificate.SharedKeys.v32487, maskMove511), (EN.Certificate.SharedKeys.v33777,
       maskMove1255)]⟩,
     ⟨(blockIndex 71), (blockIndex 236), mark71, mark236, template339, [
       (EN.Certificate.SharedKeys.v32495, maskMove511), (EN.Certificate.SharedKeys.v33786,
       maskMove1255)]⟩,
     ⟨(blockIndex 71), (blockIndex 237), mark71, mark237, template339, [
       (EN.Certificate.SharedKeys.v32496, maskMove511), (EN.Certificate.SharedKeys.v33787,
       maskMove1255)]⟩,
     ⟨(blockIndex 71), (blockIndex 238), mark71, mark238, template339, [
       (EN.Certificate.SharedKeys.v32469, maskMove511), (EN.Certificate.SharedKeys.v33744,
       maskMove1255)]⟩,
     ⟨(blockIndex 71), (blockIndex 239), mark71, mark239, template339, [
       (EN.Certificate.SharedKeys.v32499, maskMove511), (EN.Certificate.SharedKeys.v33792,
       maskMove1255)]⟩,
     ⟨(blockIndex 71), (blockIndex 240), mark71, mark240, template339, [
       (EN.Certificate.SharedKeys.v32500, maskMove511), (EN.Certificate.SharedKeys.v33793,
       maskMove1255)]⟩,
     ⟨(blockIndex 71), (blockIndex 241), mark71, mark241, template339, [
       (EN.Certificate.SharedKeys.v32497, maskMove511), (EN.Certificate.SharedKeys.v33789,
       maskMove1255)]⟩,
     ⟨(blockIndex 71), (blockIndex 242), mark71, mark242, template339, [
       (EN.Certificate.SharedKeys.v32498, maskMove511), (EN.Certificate.SharedKeys.v33790,
       maskMove1255)]⟩,
     ⟨(blockIndex 71), (blockIndex 243), mark71, mark243, template340, [
       (EN.Certificate.SharedKeys.v32960, maskMove518), (EN.Certificate.SharedKeys.v34198,
       maskMove1262)]⟩,
     ⟨(blockIndex 71), (blockIndex 244), mark71, mark244, template340, [
       (EN.Certificate.SharedKeys.v32970, maskMove518), (EN.Certificate.SharedKeys.v34221,
       maskMove1262)]⟩,
     ⟨(blockIndex 71), (blockIndex 245), mark71, mark245, template340, [
       (EN.Certificate.SharedKeys.v32979, maskMove518), (EN.Certificate.SharedKeys.v34231,
       maskMove1262)]⟩,
     ⟨(blockIndex 71), (blockIndex 246), mark71, mark246, template340, [
       (EN.Certificate.SharedKeys.v32980, maskMove518), (EN.Certificate.SharedKeys.v34232,
       maskMove1262)]⟩,
     ⟨(blockIndex 71), (blockIndex 247), mark71, mark247, template340, [
       (EN.Certificate.SharedKeys.v32984, maskMove518), (EN.Certificate.SharedKeys.v34238,
       maskMove1262)]⟩,
     ⟨(blockIndex 71), (blockIndex 248), mark71, mark248, template340, [
       (EN.Certificate.SharedKeys.v32985, maskMove518), (EN.Certificate.SharedKeys.v34239,
       maskMove1262)]⟩,
     ⟨(blockIndex 71), (blockIndex 249), mark71, mark249, template340, [
       (EN.Certificate.SharedKeys.v32981, maskMove518), (EN.Certificate.SharedKeys.v34233,
       maskMove1262)]⟩,
     ⟨(blockIndex 71), (blockIndex 250), mark71, mark250, template340, [
       (EN.Certificate.SharedKeys.v32982, maskMove518), (EN.Certificate.SharedKeys.v34235,
       maskMove1262)]⟩,
     ⟨(blockIndex 71), (blockIndex 251), mark71, mark251, template340, [
       (EN.Certificate.SharedKeys.v32983, maskMove518), (EN.Certificate.SharedKeys.v34236,
       maskMove1262)]⟩,
     ⟨(blockIndex 71), (blockIndex 252), mark71, mark252, template341, [
       (EN.Certificate.SharedKeys.v33029, maskMove521), (EN.Certificate.SharedKeys.v34303,
       maskMove1265)]⟩,
     ⟨(blockIndex 71), (blockIndex 253), mark71, mark253, template341, [
       (EN.Certificate.SharedKeys.v33039, maskMove521), (EN.Certificate.SharedKeys.v34326,
       maskMove1265)]⟩,
     ⟨(blockIndex 71), (blockIndex 254), mark71, mark254, template341, [
       (EN.Certificate.SharedKeys.v33048, maskMove521), (EN.Certificate.SharedKeys.v34336,
       maskMove1265)]⟩,
     ⟨(blockIndex 71), (blockIndex 255), mark71, mark255, template341, [
       (EN.Certificate.SharedKeys.v33049, maskMove521), (EN.Certificate.SharedKeys.v34337,
       maskMove1265)]⟩,
     ⟨(blockIndex 71), (blockIndex 256), mark71, mark256, template341, [
       (EN.Certificate.SharedKeys.v33019, maskMove521), (EN.Certificate.SharedKeys.v34290,
       maskMove1265)]⟩,
     ⟨(blockIndex 71), (blockIndex 257), mark71, mark257, template341, [
       (EN.Certificate.SharedKeys.v33053, maskMove521), (EN.Certificate.SharedKeys.v34343,
       maskMove1265)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives13408
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives1344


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
    [⟨(blockIndex 8), (blockIndex 36), mark8, mark36, template41, [
      (EN.Certificate.SharedKeys.v04405, maskMove11)]⟩,
     ⟨(blockIndex 8), (blockIndex 37), mark8, mark37, template41, [
       (EN.Certificate.SharedKeys.v04417, maskMove10)]⟩,
     ⟨(blockIndex 8), (blockIndex 38), mark8, mark38, template41, [
       (EN.Certificate.SharedKeys.v04424, maskMove10)]⟩,
     ⟨(blockIndex 8), (blockIndex 39), mark8, mark39, template41, [
       (EN.Certificate.SharedKeys.v04424, maskMove11)]⟩,
     ⟨(blockIndex 8), (blockIndex 40), mark8, mark40, template42, [
       (EN.Certificate.SharedKeys.v01480, maskMove0)]⟩,
     ⟨(blockIndex 8), (blockIndex 41), mark8, mark41, template43, [
       (EN.Certificate.SharedKeys.v05226, maskMove16)]⟩,
     ⟨(blockIndex 8), (blockIndex 42), mark8, mark42, template42, [
       (EN.Certificate.SharedKeys.v01538, maskMove0)]⟩,
     ⟨(blockIndex 8), (blockIndex 43), mark8, mark43, template43, [
       (EN.Certificate.SharedKeys.v05219, maskMove16)]⟩,
     ⟨(blockIndex 8), (blockIndex 44), mark8, mark44, template42, [
       (EN.Certificate.SharedKeys.v01554, maskMove1)]⟩,
     ⟨(blockIndex 8), (blockIndex 45), mark8, mark45, template43, [
       (EN.Certificate.SharedKeys.v05233, maskMove16)]⟩,
     ⟨(blockIndex 8), (blockIndex 46), mark8, mark46, template42, [
       (EN.Certificate.SharedKeys.v01575, maskMove0)]⟩,
     ⟨(blockIndex 8), (blockIndex 47), mark8, mark47, template43, [
       (EN.Certificate.SharedKeys.v05240, maskMove16)]⟩,
     ⟨(blockIndex 8), (blockIndex 48), mark8, mark48, template42, [
       (EN.Certificate.SharedKeys.v01596, maskMove0)]⟩,
     ⟨(blockIndex 8), (blockIndex 49), mark8, mark49, template43, [
       (EN.Certificate.SharedKeys.v05247, maskMove16)]⟩,
     ⟨(blockIndex 8), (blockIndex 50), mark8, mark50, template42, [
       (EN.Certificate.SharedKeys.v01617, maskMove0)]⟩,
     ⟨(blockIndex 8), (blockIndex 51), mark8, mark51, template43, [
       (EN.Certificate.SharedKeys.v05261, maskMove16)]⟩,
     ⟨(blockIndex 8), (blockIndex 52), mark8, mark52, template43, [
       (EN.Certificate.SharedKeys.v05254, maskMove16)]⟩,
     ⟨(blockIndex 8), (blockIndex 53), mark8, mark53, template44, [
       (EN.Certificate.SharedKeys.v05697, maskMove17)]⟩,
     ⟨(blockIndex 8), (blockIndex 54), mark8, mark54, template44, [
       (EN.Certificate.SharedKeys.v05692, maskMove18)]⟩,
     ⟨(blockIndex 8), (blockIndex 55), mark8, mark55, template44, [
       (EN.Certificate.SharedKeys.v05704, maskMove18)]⟩,
     ⟨(blockIndex 8), (blockIndex 56), mark8, mark56, template44, [
       (EN.Certificate.SharedKeys.v05718, maskMove18)]⟩,
     ⟨(blockIndex 8), (blockIndex 57), mark8, mark57, template44, [
       (EN.Certificate.SharedKeys.v05711, maskMove18)]⟩,
     ⟨(blockIndex 8), (blockIndex 58), mark8, mark58, template44, [
       (EN.Certificate.SharedKeys.v05725, maskMove18)]⟩,
     ⟨(blockIndex 8), (blockIndex 59), mark8, mark59, template44, [
       (EN.Certificate.SharedKeys.v05739, maskMove18)]⟩,
     ⟨(blockIndex 8), (blockIndex 60), mark8, mark60, template44, [
       (EN.Certificate.SharedKeys.v05732, maskMove18)]⟩,
     ⟨(blockIndex 8), (blockIndex 61), mark8, mark61, template45, [
       (EN.Certificate.SharedKeys.v06416, maskMove19)]⟩,
     ⟨(blockIndex 8), (blockIndex 62), mark8, mark62, template45, [
       (EN.Certificate.SharedKeys.v06465, maskMove19)]⟩,
     ⟨(blockIndex 8), (blockIndex 63), mark8, mark63, template45, [
       (EN.Certificate.SharedKeys.v06472, maskMove19)]⟩,
     ⟨(blockIndex 8), (blockIndex 64), mark8, mark64, template45, [
       (EN.Certificate.SharedKeys.v06479, maskMove19)]⟩,
     ⟨(blockIndex 8), (blockIndex 65), mark8, mark65, template45, [
       (EN.Certificate.SharedKeys.v06486, maskMove19)]⟩,
     ⟨(blockIndex 8), (blockIndex 66), mark8, mark66, template45, [
       (EN.Certificate.SharedKeys.v06500, maskMove19)]⟩,
     ⟨(blockIndex 8), (blockIndex 67), mark8, mark67, template45, [
       (EN.Certificate.SharedKeys.v06493, maskMove19)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives1344
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives13440


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0010

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 71), (blockIndex 258), mark71, mark258, template341, [
      (EN.Certificate.SharedKeys.v33054, maskMove521), (EN.Certificate.SharedKeys.v34344,
      maskMove1265)]⟩,
     ⟨(blockIndex 71), (blockIndex 259), mark71, mark259, template341, [
       (EN.Certificate.SharedKeys.v33050, maskMove521), (EN.Certificate.SharedKeys.v34338,
       maskMove1265)]⟩,
     ⟨(blockIndex 71), (blockIndex 260), mark71, mark260, template341, [
       (EN.Certificate.SharedKeys.v33051, maskMove521), (EN.Certificate.SharedKeys.v34340,
       maskMove1265)]⟩,
     ⟨(blockIndex 71), (blockIndex 261), mark71, mark261, template341, [
       (EN.Certificate.SharedKeys.v33052, maskMove521), (EN.Certificate.SharedKeys.v34341,
       maskMove1265)]⟩,
     ⟨(blockIndex 71), (blockIndex 262), mark71, mark262, template342, [
       (EN.Certificate.SharedKeys.v33665, maskMove557), (EN.Certificate.SharedKeys.v34462,
       maskMove1325)]⟩,
     ⟨(blockIndex 71), (blockIndex 263), mark71, mark263, template342, [
       (EN.Certificate.SharedKeys.v33676, maskMove557), (EN.Certificate.SharedKeys.v34472,
       maskMove1325)]⟩,
     ⟨(blockIndex 71), (blockIndex 264), mark71, mark264, template342, [
       (EN.Certificate.SharedKeys.v33695, maskMove557), (EN.Certificate.SharedKeys.v34482,
       maskMove1325)]⟩,
     ⟨(blockIndex 71), (blockIndex 265), mark71, mark265, template342, [
       (EN.Certificate.SharedKeys.v33696, maskMove557), (EN.Certificate.SharedKeys.v34483,
       maskMove1325)]⟩,
     ⟨(blockIndex 71), (blockIndex 266), mark71, mark266, template342, [
       (EN.Certificate.SharedKeys.v33700, maskMove557), (EN.Certificate.SharedKeys.v34487,
       maskMove1325)]⟩,
     ⟨(blockIndex 71), (blockIndex 267), mark71, mark267, template342, [
       (EN.Certificate.SharedKeys.v33702, maskMove557), (EN.Certificate.SharedKeys.v34488,
       maskMove1325)]⟩,
     ⟨(blockIndex 71), (blockIndex 268), mark71, mark268, template342, [
       (EN.Certificate.SharedKeys.v33697, maskMove557), (EN.Certificate.SharedKeys.v34484,
       maskMove1325)]⟩,
     ⟨(blockIndex 71), (blockIndex 269), mark71, mark269, template342, [
       (EN.Certificate.SharedKeys.v33698, maskMove557), (EN.Certificate.SharedKeys.v34485,
       maskMove1325)]⟩,
     ⟨(blockIndex 71), (blockIndex 270), mark71, mark270, template342, [
       (EN.Certificate.SharedKeys.v33699, maskMove557), (EN.Certificate.SharedKeys.v34486,
       maskMove1325)]⟩,
     ⟨(blockIndex 71), (blockIndex 271), mark71, mark271, template343, [
       (EN.Certificate.SharedKeys.v33756, maskMove559), (EN.Certificate.SharedKeys.v34534,
       maskMove1328)]⟩,
     ⟨(blockIndex 71), (blockIndex 272), mark71, mark272, template343, [
       (EN.Certificate.SharedKeys.v33767, maskMove559), (EN.Certificate.SharedKeys.v34544,
       maskMove1328)]⟩,
     ⟨(blockIndex 71), (blockIndex 273), mark71, mark273, template343, [
       (EN.Certificate.SharedKeys.v33786, maskMove559), (EN.Certificate.SharedKeys.v34554,
       maskMove1328)]⟩,
     ⟨(blockIndex 71), (blockIndex 274), mark71, mark274, template343, [
       (EN.Certificate.SharedKeys.v33787, maskMove559), (EN.Certificate.SharedKeys.v34555,
       maskMove1328)]⟩,
     ⟨(blockIndex 71), (blockIndex 275), mark71, mark275, template343, [
       (EN.Certificate.SharedKeys.v33744, maskMove559), (EN.Certificate.SharedKeys.v34524,
       maskMove1328)]⟩,
     ⟨(blockIndex 71), (blockIndex 276), mark71, mark276, template343, [
       (EN.Certificate.SharedKeys.v33791, maskMove559), (EN.Certificate.SharedKeys.v34559,
       maskMove1328)]⟩,
     ⟨(blockIndex 71), (blockIndex 277), mark71, mark277, template343, [
       (EN.Certificate.SharedKeys.v33793, maskMove559), (EN.Certificate.SharedKeys.v34560,
       maskMove1328)]⟩,
     ⟨(blockIndex 71), (blockIndex 278), mark71, mark278, template343, [
       (EN.Certificate.SharedKeys.v33788, maskMove559), (EN.Certificate.SharedKeys.v34556,
       maskMove1328)]⟩,
     ⟨(blockIndex 71), (blockIndex 279), mark71, mark279, template343, [
       (EN.Certificate.SharedKeys.v33789, maskMove559), (EN.Certificate.SharedKeys.v34557,
       maskMove1328)]⟩,
     ⟨(blockIndex 71), (blockIndex 280), mark71, mark280, template343, [
       (EN.Certificate.SharedKeys.v33790, maskMove559), (EN.Certificate.SharedKeys.v34558,
       maskMove1328)]⟩,
     ⟨(blockIndex 71), (blockIndex 281), mark71, mark281, template344, [
       (EN.Certificate.SharedKeys.v34198, maskMove568), (EN.Certificate.SharedKeys.v34595,
       maskMove1341)]⟩,
     ⟨(blockIndex 71), (blockIndex 282), mark71, mark282, template344, [
       (EN.Certificate.SharedKeys.v34210, maskMove568), (EN.Certificate.SharedKeys.v34606,
       maskMove1341)]⟩,
     ⟨(blockIndex 71), (blockIndex 283), mark71, mark283, template344, [
       (EN.Certificate.SharedKeys.v34231, maskMove568), (EN.Certificate.SharedKeys.v34616,
       maskMove1341)]⟩,
     ⟨(blockIndex 71), (blockIndex 284), mark71, mark284, template344, [
       (EN.Certificate.SharedKeys.v34232, maskMove568), (EN.Certificate.SharedKeys.v34617,
       maskMove1341)]⟩,
     ⟨(blockIndex 71), (blockIndex 285), mark71, mark285, template344, [
       (EN.Certificate.SharedKeys.v34237, maskMove568), (EN.Certificate.SharedKeys.v34620,
       maskMove1341)]⟩,
     ⟨(blockIndex 71), (blockIndex 286), mark71, mark286, template344, [
       (EN.Certificate.SharedKeys.v34239, maskMove568), (EN.Certificate.SharedKeys.v34621,
       maskMove1341)]⟩,
     ⟨(blockIndex 71), (blockIndex 287), mark71, mark287, template344, [
       (EN.Certificate.SharedKeys.v34233, maskMove568), (EN.Certificate.SharedKeys.v34599,
       maskMove1343)]⟩,
     ⟨(blockIndex 71), (blockIndex 288), mark71, mark288, template344, [
       (EN.Certificate.SharedKeys.v34234, maskMove568), (EN.Certificate.SharedKeys.v34610,
       maskMove1343)]⟩,
     ⟨(blockIndex 71), (blockIndex 289), mark71, mark289, template344, [
       (EN.Certificate.SharedKeys.v34235, maskMove568), (EN.Certificate.SharedKeys.v34618,
       maskMove1341)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives13440
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives13472


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0010

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 71), (blockIndex 290), mark71, mark290, template344, [
      (EN.Certificate.SharedKeys.v34236, maskMove568), (EN.Certificate.SharedKeys.v34619,
      maskMove1341)]⟩,
     ⟨(blockIndex 71), (blockIndex 291), mark71, mark291, template345, [
       (EN.Certificate.SharedKeys.v34303, maskMove571), (EN.Certificate.SharedKeys.v34645,
       maskMove1346)]⟩,
     ⟨(blockIndex 71), (blockIndex 292), mark71, mark292, template345, [
       (EN.Certificate.SharedKeys.v34315, maskMove571), (EN.Certificate.SharedKeys.v34656,
       maskMove1346)]⟩,
     ⟨(blockIndex 71), (blockIndex 293), mark71, mark293, template345, [
       (EN.Certificate.SharedKeys.v34336, maskMove571), (EN.Certificate.SharedKeys.v34666,
       maskMove1346)]⟩,
     ⟨(blockIndex 71), (blockIndex 294), mark71, mark294, template345, [
       (EN.Certificate.SharedKeys.v34337, maskMove571), (EN.Certificate.SharedKeys.v34667,
       maskMove1346)]⟩,
     ⟨(blockIndex 71), (blockIndex 295), mark71, mark295, template345, [
       (EN.Certificate.SharedKeys.v34290, maskMove571), (EN.Certificate.SharedKeys.v34638,
       maskMove1346)]⟩,
     ⟨(blockIndex 71), (blockIndex 296), mark71, mark296, template345, [
       (EN.Certificate.SharedKeys.v34342, maskMove571), (EN.Certificate.SharedKeys.v34670,
       maskMove1346)]⟩,
     ⟨(blockIndex 71), (blockIndex 297), mark71, mark297, template345, [
       (EN.Certificate.SharedKeys.v34344, maskMove571), (EN.Certificate.SharedKeys.v34671,
       maskMove1346)]⟩,
     ⟨(blockIndex 71), (blockIndex 298), mark71, mark298, template345, [
       (EN.Certificate.SharedKeys.v34338, maskMove571), (EN.Certificate.SharedKeys.v34649,
       maskMove1348)]⟩,
     ⟨(blockIndex 71), (blockIndex 299), mark71, mark299, template345, [
       (EN.Certificate.SharedKeys.v34339, maskMove571), (EN.Certificate.SharedKeys.v34660,
       maskMove1348)]⟩,
     ⟨(blockIndex 71), (blockIndex 300), mark71, mark300, template345, [
       (EN.Certificate.SharedKeys.v34340, maskMove571), (EN.Certificate.SharedKeys.v34668,
       maskMove1346)]⟩,
     ⟨(blockIndex 71), (blockIndex 301), mark71, mark301, template345, [
       (EN.Certificate.SharedKeys.v34341, maskMove571), (EN.Certificate.SharedKeys.v34669,
       maskMove1346)]⟩,
     ⟨(blockIndex 72), (blockIndex 72), mark72, mark72, template323, [
       (EN.Certificate.SharedKeys.v19877, maskMove154), (EN.Certificate.SharedKeys.v23469,
       maskMove898)]⟩,
     ⟨(blockIndex 72), (blockIndex 73), mark72, mark73, template323, [
       (EN.Certificate.SharedKeys.v19864, maskMove155), (EN.Certificate.SharedKeys.v23458,
       maskMove901)]⟩,
     ⟨(blockIndex 72), (blockIndex 74), mark72, mark74, template323, [
       (EN.Certificate.SharedKeys.v19878, maskMove154), (EN.Certificate.SharedKeys.v23470,
       maskMove898)]⟩,
     ⟨(blockIndex 72), (blockIndex 75), mark72, mark75, template323, [
       (EN.Certificate.SharedKeys.v19880, maskMove154), (EN.Certificate.SharedKeys.v23471,
       maskMove898)]⟩,
     ⟨(blockIndex 72), (blockIndex 76), mark72, mark76, template323, [
       (EN.Certificate.SharedKeys.v19879, maskMove155), (EN.Certificate.SharedKeys.v23470,
       maskMove901)]⟩,
     ⟨(blockIndex 72), (blockIndex 77), mark72, mark77, template323, [
       (EN.Certificate.SharedKeys.v19881, maskMove155), (EN.Certificate.SharedKeys.v23472,
       maskMove899)]⟩,
     ⟨(blockIndex 72), (blockIndex 110), mark72, mark110, template324, [
       (EN.Certificate.SharedKeys.v24445, maskMove192), (EN.Certificate.SharedKeys.v27269,
       maskMove940)]⟩,
     ⟨(blockIndex 72), (blockIndex 111), mark72, mark111, template324, [
       (EN.Certificate.SharedKeys.v24439, maskMove193), (EN.Certificate.SharedKeys.v27251,
       maskMove939)]⟩,
     ⟨(blockIndex 72), (blockIndex 112), mark72, mark112, template324, [
       (EN.Certificate.SharedKeys.v24446, maskMove190), (EN.Certificate.SharedKeys.v27271,
       maskMove939)]⟩,
     ⟨(blockIndex 72), (blockIndex 113), mark72, mark113, template324, [
       (EN.Certificate.SharedKeys.v24446, maskMove192), (EN.Certificate.SharedKeys.v27271,
       maskMove940)]⟩,
     ⟨(blockIndex 72), (blockIndex 114), mark72, mark114, template324, [
       (EN.Certificate.SharedKeys.v24446, maskMove193), (EN.Certificate.SharedKeys.v27270,
       maskMove939)]⟩,
     ⟨(blockIndex 72), (blockIndex 115), mark72, mark115, template324, [
       (EN.Certificate.SharedKeys.v24447, maskMove192), (EN.Certificate.SharedKeys.v27273,
       maskMove939)]⟩,
     ⟨(blockIndex 72), (blockIndex 116), mark72, mark116, template325, [
       (EN.Certificate.SharedKeys.v26230, maskMove241), (EN.Certificate.SharedKeys.v30662,
       maskMove986)]⟩,
     ⟨(blockIndex 72), (blockIndex 117), mark72, mark117, template325, [
       (EN.Certificate.SharedKeys.v26220, maskMove241), (EN.Certificate.SharedKeys.v30671,
       maskMove986)]⟩,
     ⟨(blockIndex 72), (blockIndex 118), mark72, mark118, template325, [
       (EN.Certificate.SharedKeys.v26239, maskMove241), (EN.Certificate.SharedKeys.v30680,
       maskMove986)]⟩,
     ⟨(blockIndex 72), (blockIndex 119), mark72, mark119, template325, [
       (EN.Certificate.SharedKeys.v26254, maskMove241), (EN.Certificate.SharedKeys.v30686,
       maskMove986)]⟩,
     ⟨(blockIndex 72), (blockIndex 120), mark72, mark120, template325, [
       (EN.Certificate.SharedKeys.v26255, maskMove241), (EN.Certificate.SharedKeys.v30687,
       maskMove986)]⟩,
     ⟨(blockIndex 72), (blockIndex 121), mark72, mark121, template325, [
       (EN.Certificate.SharedKeys.v26258, maskMove241), (EN.Certificate.SharedKeys.v30688,
       maskMove986)]⟩,
     ⟨(blockIndex 72), (blockIndex 122), mark72, mark122, template325, [
       (EN.Certificate.SharedKeys.v26256, maskMove241), (EN.Certificate.SharedKeys.v30689,
       maskMove986)]⟩,
     ⟨(blockIndex 72), (blockIndex 123), mark72, mark123, template325, [
       (EN.Certificate.SharedKeys.v26260, maskMove241), (EN.Certificate.SharedKeys.v30690,
       maskMove986)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives13472
end
end
end

section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives13504


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0010

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 72), (blockIndex 124), mark72, mark124, template326, [
      (EN.Certificate.SharedKeys.v26387, maskMove244), (EN.Certificate.SharedKeys.v30714,
      maskMove990)]⟩,
     ⟨(blockIndex 72), (blockIndex 125), mark72, mark125, template326, [
       (EN.Certificate.SharedKeys.v26387, maskMove245), (EN.Certificate.SharedKeys.v30723,
       maskMove990)]⟩,
     ⟨(blockIndex 72), (blockIndex 126), mark72, mark126, template326, [
       (EN.Certificate.SharedKeys.v26397, maskMove245), (EN.Certificate.SharedKeys.v30729,
       maskMove990)]⟩,
     ⟨(blockIndex 72), (blockIndex 127), mark72, mark127, template326, [
       (EN.Certificate.SharedKeys.v26410, maskMove244), (EN.Certificate.SharedKeys.v30733,
       maskMove990)]⟩,
     ⟨(blockIndex 72), (blockIndex 128), mark72, mark128, template326, [
       (EN.Certificate.SharedKeys.v26397, maskMove244), (EN.Certificate.SharedKeys.v30714,
       maskMove992)]⟩,
     ⟨(blockIndex 72), (blockIndex 129), mark72, mark129, template326, [
       (EN.Certificate.SharedKeys.v26411, maskMove244), (EN.Certificate.SharedKeys.v30734,
       maskMove990)]⟩,
     ⟨(blockIndex 72), (blockIndex 130), mark72, mark130, template326, [
       (EN.Certificate.SharedKeys.v26412, maskMove244), (EN.Certificate.SharedKeys.v30735,
       maskMove990)]⟩,
     ⟨(blockIndex 72), (blockIndex 131), mark72, mark131, template326, [
       (EN.Certificate.SharedKeys.v26412, maskMove245), (EN.Certificate.SharedKeys.v30734,
       maskMove992)]⟩,
     ⟨(blockIndex 72), (blockIndex 132), mark72, mark132, template326, [
       (EN.Certificate.SharedKeys.v26414, maskMove244), (EN.Certificate.SharedKeys.v30735,
       maskMove992)]⟩,
     ⟨(blockIndex 72), (blockIndex 133), mark72, mark133, template327, [
       (EN.Certificate.SharedKeys.v27122, maskMove254), (EN.Certificate.SharedKeys.v31188,
       maskMove1001)]⟩,
     ⟨(blockIndex 72), (blockIndex 134), mark72, mark134, template327, [
       (EN.Certificate.SharedKeys.v27133, maskMove254), (EN.Certificate.SharedKeys.v31198,
       maskMove1001)]⟩,
     ⟨(blockIndex 72), (blockIndex 135), mark72, mark135, template327, [
       (EN.Certificate.SharedKeys.v27143, maskMove254), (EN.Certificate.SharedKeys.v31208,
       maskMove1001)]⟩,
     ⟨(blockIndex 72), (blockIndex 136), mark72, mark136, template327, [
       (EN.Certificate.SharedKeys.v27160, maskMove254), (EN.Certificate.SharedKeys.v31215,
       maskMove1001)]⟩,
     ⟨(blockIndex 72), (blockIndex 137), mark72, mark137, template327, [
       (EN.Certificate.SharedKeys.v27161, maskMove254), (EN.Certificate.SharedKeys.v31217,
       maskMove1001)]⟩,
     ⟨(blockIndex 72), (blockIndex 138), mark72, mark138, template327, [
       (EN.Certificate.SharedKeys.v27163, maskMove254), (EN.Certificate.SharedKeys.v31218,
       maskMove1001)]⟩,
     ⟨(blockIndex 72), (blockIndex 139), mark72, mark139, template327, [
       (EN.Certificate.SharedKeys.v27162, maskMove254), (EN.Certificate.SharedKeys.v31216,
       maskMove1001)]⟩,
     ⟨(blockIndex 72), (blockIndex 140), mark72, mark140, template327, [
       (EN.Certificate.SharedKeys.v27165, maskMove254), (EN.Certificate.SharedKeys.v31219,
       maskMove1001)]⟩,
     ⟨(blockIndex 72), (blockIndex 141), mark72, mark141, template327, [
       (EN.Certificate.SharedKeys.v27167, maskMove254), (EN.Certificate.SharedKeys.v31220,
       maskMove1001)]⟩,
     ⟨(blockIndex 72), (blockIndex 142), mark72, mark142, template328, [
       (EN.Certificate.SharedKeys.v27242, maskMove256), (EN.Certificate.SharedKeys.v31250,
       maskMove1005)]⟩,
     ⟨(blockIndex 72), (blockIndex 143), mark72, mark143, template328, [
       (EN.Certificate.SharedKeys.v27251, maskMove256), (EN.Certificate.SharedKeys.v31260,
       maskMove1005)]⟩,
     ⟨(blockIndex 72), (blockIndex 144), mark72, mark144, template328, [
       (EN.Certificate.SharedKeys.v27261, maskMove256), (EN.Certificate.SharedKeys.v31267,
       maskMove1005)]⟩,
     ⟨(blockIndex 72), (blockIndex 145), mark72, mark145, template328, [
       (EN.Certificate.SharedKeys.v27269, maskMove256), (EN.Certificate.SharedKeys.v31272,
       maskMove1005)]⟩,
     ⟨(blockIndex 72), (blockIndex 146), mark72, mark146, template328, [
       (EN.Certificate.SharedKeys.v27251, maskMove257), (EN.Certificate.SharedKeys.v31250,
       maskMove1007)]⟩,
     ⟨(blockIndex 72), (blockIndex 147), mark72, mark147, template328, [
       (EN.Certificate.SharedKeys.v27270, maskMove256), (EN.Certificate.SharedKeys.v31274,
       maskMove1005)]⟩,
     ⟨(blockIndex 72), (blockIndex 148), mark72, mark148, template328, [
       (EN.Certificate.SharedKeys.v27271, maskMove256), (EN.Certificate.SharedKeys.v31275,
       maskMove1005)]⟩,
     ⟨(blockIndex 72), (blockIndex 149), mark72, mark149, template328, [
       (EN.Certificate.SharedKeys.v27270, maskMove257), (EN.Certificate.SharedKeys.v31273,
       maskMove1005)]⟩,
     ⟨(blockIndex 72), (blockIndex 150), mark72, mark150, template328, [
       (EN.Certificate.SharedKeys.v27272, maskMove256), (EN.Certificate.SharedKeys.v31274,
       maskMove1007)]⟩,
     ⟨(blockIndex 72), (blockIndex 151), mark72, mark151, template328, [
       (EN.Certificate.SharedKeys.v27273, maskMove257), (EN.Certificate.SharedKeys.v31275,
       maskMove1007)]⟩,
     ⟨(blockIndex 72), (blockIndex 152), mark72, mark152, template329, [
       (EN.Certificate.SharedKeys.v06831, maskMove20)]⟩,
     ⟨(blockIndex 72), (blockIndex 153), mark72, mark153, template330, [
       (EN.Certificate.SharedKeys.v25087, maskMove340), (EN.Certificate.SharedKeys.v28712,
       maskMove1086)]⟩,
     ⟨(blockIndex 72), (blockIndex 154), mark72, mark154, template329, [
       (EN.Certificate.SharedKeys.v06876, maskMove20)]⟩,
     ⟨(blockIndex 72), (blockIndex 155), mark72, mark155, template330, [
       (EN.Certificate.SharedKeys.v25095, maskMove340), (EN.Certificate.SharedKeys.v28731,
       maskMove1086)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives13504
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives13536


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0010

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 72), (blockIndex 156), mark72, mark156, template329, [
      (EN.Certificate.SharedKeys.v06917, maskMove20)]⟩,
     ⟨(blockIndex 72), (blockIndex 157), mark72, mark157, template330, [
       (EN.Certificate.SharedKeys.v25096, maskMove340), (EN.Certificate.SharedKeys.v28740,
       maskMove1086)]⟩,
     ⟨(blockIndex 72), (blockIndex 158), mark72, mark158, template329, [
       (EN.Certificate.SharedKeys.v06942, maskMove20)]⟩,
     ⟨(blockIndex 72), (blockIndex 159), mark72, mark159, template330, [
       (EN.Certificate.SharedKeys.v25094, maskMove340), (EN.Certificate.SharedKeys.v28739,
       maskMove1086)]⟩,
     ⟨(blockIndex 72), (blockIndex 160), mark72, mark160, template329, [
       (EN.Certificate.SharedKeys.v06948, maskMove20)]⟩,
     ⟨(blockIndex 72), (blockIndex 161), mark72, mark161, template330, [
       (EN.Certificate.SharedKeys.v25097, maskMove340), (EN.Certificate.SharedKeys.v28742,
       maskMove1086)]⟩,
     ⟨(blockIndex 72), (blockIndex 162), mark72, mark162, template329, [
       (EN.Certificate.SharedKeys.v06955, maskMove20)]⟩,
     ⟨(blockIndex 72), (blockIndex 163), mark72, mark163, template330, [
       (EN.Certificate.SharedKeys.v25098, maskMove340), (EN.Certificate.SharedKeys.v28743,
       maskMove1086)]⟩,
     ⟨(blockIndex 72), (blockIndex 164), mark72, mark164, template330, [
       (EN.Certificate.SharedKeys.v25099, maskMove340), (EN.Certificate.SharedKeys.v28745,
       maskMove1086)]⟩,
     ⟨(blockIndex 72), (blockIndex 165), mark72, mark165, template331, [
       (EN.Certificate.SharedKeys.v25271, maskMove344), (EN.Certificate.SharedKeys.v28845,
       maskMove1088)]⟩,
     ⟨(blockIndex 72), (blockIndex 166), mark72, mark166, template331, [
       (EN.Certificate.SharedKeys.v25279, maskMove344), (EN.Certificate.SharedKeys.v28875,
       maskMove1088)]⟩,
     ⟨(blockIndex 72), (blockIndex 167), mark72, mark167, template331, [
       (EN.Certificate.SharedKeys.v25281, maskMove344), (EN.Certificate.SharedKeys.v28884,
       maskMove1088)]⟩,
     ⟨(blockIndex 72), (blockIndex 168), mark72, mark168, template331, [
       (EN.Certificate.SharedKeys.v25278, maskMove344), (EN.Certificate.SharedKeys.v28883,
       maskMove1088)]⟩,
     ⟨(blockIndex 72), (blockIndex 169), mark72, mark169, template331, [
       (EN.Certificate.SharedKeys.v25280, maskMove344), (EN.Certificate.SharedKeys.v28856,
       maskMove1088)]⟩,
     ⟨(blockIndex 72), (blockIndex 170), mark72, mark170, template331, [
       (EN.Certificate.SharedKeys.v25282, maskMove344), (EN.Certificate.SharedKeys.v28886,
       maskMove1088)]⟩,
     ⟨(blockIndex 72), (blockIndex 171), mark72, mark171, template331, [
       (EN.Certificate.SharedKeys.v25283, maskMove344), (EN.Certificate.SharedKeys.v28887,
       maskMove1088)]⟩,
     ⟨(blockIndex 72), (blockIndex 172), mark72, mark172, template331, [
       (EN.Certificate.SharedKeys.v25284, maskMove344), (EN.Certificate.SharedKeys.v28889,
       maskMove1088)]⟩,
     ⟨(blockIndex 72), (blockIndex 173), mark72, mark173, template332, [
       (EN.Certificate.SharedKeys.v25453, maskMove355), (EN.Certificate.SharedKeys.v29416,
       maskMove1095)]⟩,
     ⟨(blockIndex 72), (blockIndex 174), mark72, mark174, template332, [
       (EN.Certificate.SharedKeys.v25459, maskMove355), (EN.Certificate.SharedKeys.v29437,
       maskMove1095)]⟩,
     ⟨(blockIndex 72), (blockIndex 175), mark72, mark175, template332, [
       (EN.Certificate.SharedKeys.v25468, maskMove355), (EN.Certificate.SharedKeys.v29447,
       maskMove1095)]⟩,
     ⟨(blockIndex 72), (blockIndex 176), mark72, mark176, template332, [
       (EN.Certificate.SharedKeys.v25467, maskMove355), (EN.Certificate.SharedKeys.v29446,
       maskMove1095)]⟩,
     ⟨(blockIndex 72), (blockIndex 177), mark72, mark177, template332, [
       (EN.Certificate.SharedKeys.v25461, maskMove357), (EN.Certificate.SharedKeys.v29450,
       maskMove1095)]⟩,
     ⟨(blockIndex 72), (blockIndex 178), mark72, mark178, template332, [
       (EN.Certificate.SharedKeys.v25470, maskMove355), (EN.Certificate.SharedKeys.v29451,
       maskMove1095)]⟩,
     ⟨(blockIndex 72), (blockIndex 179), mark72, mark179, template332, [
       (EN.Certificate.SharedKeys.v25469, maskMove355), (EN.Certificate.SharedKeys.v29448,
       maskMove1095)]⟩,
     ⟨(blockIndex 72), (blockIndex 180), mark72, mark180, template332, [
       (EN.Certificate.SharedKeys.v25471, maskMove355), (EN.Certificate.SharedKeys.v29453,
       maskMove1095)]⟩,
     ⟨(blockIndex 72), (blockIndex 181), mark72, mark181, template333, [
       (EN.Certificate.SharedKeys.v25531, maskMove361), (EN.Certificate.SharedKeys.v29573,
       maskMove1097)]⟩,
     ⟨(blockIndex 72), (blockIndex 182), mark72, mark182, template333, [
       (EN.Certificate.SharedKeys.v25549, maskMove361), (EN.Certificate.SharedKeys.v29606,
       maskMove1097)]⟩,
     ⟨(blockIndex 72), (blockIndex 183), mark72, mark183, template333, [
       (EN.Certificate.SharedKeys.v25558, maskMove361), (EN.Certificate.SharedKeys.v29616,
       maskMove1097)]⟩,
     ⟨(blockIndex 72), (blockIndex 184), mark72, mark184, template333, [
       (EN.Certificate.SharedKeys.v25557, maskMove361), (EN.Certificate.SharedKeys.v29615,
       maskMove1097)]⟩,
     ⟨(blockIndex 72), (blockIndex 185), mark72, mark185, template333, [
       (EN.Certificate.SharedKeys.v25540, maskMove361), (EN.Certificate.SharedKeys.v29585,
       maskMove1097)]⟩,
     ⟨(blockIndex 72), (blockIndex 186), mark72, mark186, template333, [
       (EN.Certificate.SharedKeys.v25560, maskMove361), (EN.Certificate.SharedKeys.v29619,
       maskMove1097)]⟩,
     ⟨(blockIndex 72), (blockIndex 187), mark72, mark187, template333, [
       (EN.Certificate.SharedKeys.v25561, maskMove361), (EN.Certificate.SharedKeys.v29620,
       maskMove1097)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives13536
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives13568


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0010

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 72), (blockIndex 188), mark72, mark188, template333, [
      (EN.Certificate.SharedKeys.v25559, maskMove361), (EN.Certificate.SharedKeys.v29617,
      maskMove1097)]⟩,
     ⟨(blockIndex 72), (blockIndex 189), mark72, mark189, template333, [
       (EN.Certificate.SharedKeys.v25562, maskMove361), (EN.Certificate.SharedKeys.v29622,
       maskMove1097)]⟩,
     ⟨(blockIndex 72), (blockIndex 190), mark72, mark190, template334, [
       (EN.Certificate.SharedKeys.v28712, maskMove389), (EN.Certificate.SharedKeys.v31543,
       maskMove1135)]⟩,
     ⟨(blockIndex 72), (blockIndex 191), mark72, mark191, template334, [
       (EN.Certificate.SharedKeys.v28722, maskMove389), (EN.Certificate.SharedKeys.v31552,
       maskMove1135)]⟩,
     ⟨(blockIndex 72), (blockIndex 192), mark72, mark192, template334, [
       (EN.Certificate.SharedKeys.v28740, maskMove389), (EN.Certificate.SharedKeys.v31562,
       maskMove1135)]⟩,
     ⟨(blockIndex 72), (blockIndex 193), mark72, mark193, template334, [
       (EN.Certificate.SharedKeys.v28739, maskMove389), (EN.Certificate.SharedKeys.v31561,
       maskMove1135)]⟩,
     ⟨(blockIndex 72), (blockIndex 194), mark72, mark194, template334, [
       (EN.Certificate.SharedKeys.v28741, maskMove389), (EN.Certificate.SharedKeys.v31563,
       maskMove1135)]⟩,
     ⟨(blockIndex 72), (blockIndex 195), mark72, mark195, template334, [
       (EN.Certificate.SharedKeys.v28743, maskMove389), (EN.Certificate.SharedKeys.v31564,
       maskMove1135)]⟩,
     ⟨(blockIndex 72), (blockIndex 196), mark72, mark196, template334, [
       (EN.Certificate.SharedKeys.v28744, maskMove389), (EN.Certificate.SharedKeys.v31565,
       maskMove1135)]⟩,
     ⟨(blockIndex 72), (blockIndex 197), mark72, mark197, template334, [
       (EN.Certificate.SharedKeys.v28745, maskMove389), (EN.Certificate.SharedKeys.v31566,
       maskMove1135)]⟩,
     ⟨(blockIndex 72), (blockIndex 198), mark72, mark198, template335, [
       (EN.Certificate.SharedKeys.v28845, maskMove391), (EN.Certificate.SharedKeys.v31595,
       maskMove1139)]⟩,
     ⟨(blockIndex 72), (blockIndex 199), mark72, mark199, template335, [
       (EN.Certificate.SharedKeys.v28866, maskMove391), (EN.Certificate.SharedKeys.v31604,
       maskMove1139)]⟩,
     ⟨(blockIndex 72), (blockIndex 200), mark72, mark200, template335, [
       (EN.Certificate.SharedKeys.v28884, maskMove391), (EN.Certificate.SharedKeys.v31610,
       maskMove1139)]⟩,
     ⟨(blockIndex 72), (blockIndex 201), mark72, mark201, template335, [
       (EN.Certificate.SharedKeys.v28883, maskMove391), (EN.Certificate.SharedKeys.v31609,
       maskMove1139)]⟩,
     ⟨(blockIndex 72), (blockIndex 202), mark72, mark202, template335, [
       (EN.Certificate.SharedKeys.v28856, maskMove391), (EN.Certificate.SharedKeys.v31596,
       maskMove1141)]⟩,
     ⟨(blockIndex 72), (blockIndex 203), mark72, mark203, template335, [
       (EN.Certificate.SharedKeys.v28885, maskMove391), (EN.Certificate.SharedKeys.v31611,
       maskMove1139)]⟩,
     ⟨(blockIndex 72), (blockIndex 204), mark72, mark204, template335, [
       (EN.Certificate.SharedKeys.v28887, maskMove391), (EN.Certificate.SharedKeys.v31612,
       maskMove1139)]⟩,
     ⟨(blockIndex 72), (blockIndex 205), mark72, mark205, template335, [
       (EN.Certificate.SharedKeys.v28888, maskMove391), (EN.Certificate.SharedKeys.v31613,
       maskMove1139)]⟩,
     ⟨(blockIndex 72), (blockIndex 206), mark72, mark206, template335, [
       (EN.Certificate.SharedKeys.v28889, maskMove391), (EN.Certificate.SharedKeys.v31614,
       maskMove1139)]⟩,
     ⟨(blockIndex 72), (blockIndex 207), mark72, mark207, template336, [
       (EN.Certificate.SharedKeys.v29416, maskMove404), (EN.Certificate.SharedKeys.v31931,
       maskMove1150)]⟩,
     ⟨(blockIndex 72), (blockIndex 208), mark72, mark208, template336, [
       (EN.Certificate.SharedKeys.v29427, maskMove404), (EN.Certificate.SharedKeys.v31941,
       maskMove1150)]⟩,
     ⟨(blockIndex 72), (blockIndex 209), mark72, mark209, template336, [
       (EN.Certificate.SharedKeys.v29447, maskMove404), (EN.Certificate.SharedKeys.v31952,
       maskMove1150)]⟩,
     ⟨(blockIndex 72), (blockIndex 210), mark72, mark210, template336, [
       (EN.Certificate.SharedKeys.v29446, maskMove404), (EN.Certificate.SharedKeys.v31951,
       maskMove1150)]⟩,
     ⟨(blockIndex 72), (blockIndex 211), mark72, mark211, template336, [
       (EN.Certificate.SharedKeys.v29449, maskMove404), (EN.Certificate.SharedKeys.v31954,
       maskMove1150)]⟩,
     ⟨(blockIndex 72), (blockIndex 212), mark72, mark212, template336, [
       (EN.Certificate.SharedKeys.v29451, maskMove404), (EN.Certificate.SharedKeys.v31955,
       maskMove1150)]⟩,
     ⟨(blockIndex 72), (blockIndex 213), mark72, mark213, template336, [
       (EN.Certificate.SharedKeys.v29448, maskMove404), (EN.Certificate.SharedKeys.v31953,
       maskMove1150)]⟩,
     ⟨(blockIndex 72), (blockIndex 214), mark72, mark214, template336, [
       (EN.Certificate.SharedKeys.v29452, maskMove404), (EN.Certificate.SharedKeys.v31956,
       maskMove1150)]⟩,
     ⟨(blockIndex 72), (blockIndex 215), mark72, mark215, template336, [
       (EN.Certificate.SharedKeys.v29453, maskMove404), (EN.Certificate.SharedKeys.v31957,
       maskMove1150)]⟩,
     ⟨(blockIndex 72), (blockIndex 216), mark72, mark216, template337, [
       (EN.Certificate.SharedKeys.v29573, maskMove407), (EN.Certificate.SharedKeys.v31993,
       maskMove1154)]⟩,
     ⟨(blockIndex 72), (blockIndex 217), mark72, mark217, template337, [
       (EN.Certificate.SharedKeys.v29596, maskMove407), (EN.Certificate.SharedKeys.v32003,
       maskMove1154)]⟩,
     ⟨(blockIndex 72), (blockIndex 218), mark72, mark218, template337, [
       (EN.Certificate.SharedKeys.v29616, maskMove407), (EN.Certificate.SharedKeys.v32010,
       maskMove1154)]⟩,
     ⟨(blockIndex 72), (blockIndex 219), mark72, mark219, template337, [
       (EN.Certificate.SharedKeys.v29615, maskMove407), (EN.Certificate.SharedKeys.v32009,
       maskMove1154)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives13568
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives13600


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0010

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 72), (blockIndex 220), mark72, mark220, template337, [
      (EN.Certificate.SharedKeys.v29585, maskMove407), (EN.Certificate.SharedKeys.v31994,
      maskMove1156)]⟩,
     ⟨(blockIndex 72), (blockIndex 221), mark72, mark221, template337, [
       (EN.Certificate.SharedKeys.v29618, maskMove407), (EN.Certificate.SharedKeys.v32012,
       maskMove1154)]⟩,
     ⟨(blockIndex 72), (blockIndex 222), mark72, mark222, template337, [
       (EN.Certificate.SharedKeys.v29620, maskMove407), (EN.Certificate.SharedKeys.v32013,
       maskMove1154)]⟩,
     ⟨(blockIndex 72), (blockIndex 223), mark72, mark223, template337, [
       (EN.Certificate.SharedKeys.v29617, maskMove407), (EN.Certificate.SharedKeys.v32011,
       maskMove1154)]⟩,
     ⟨(blockIndex 72), (blockIndex 224), mark72, mark224, template337, [
       (EN.Certificate.SharedKeys.v29621, maskMove407), (EN.Certificate.SharedKeys.v32014,
       maskMove1154)]⟩,
     ⟨(blockIndex 72), (blockIndex 225), mark72, mark225, template337, [
       (EN.Certificate.SharedKeys.v29622, maskMove407), (EN.Certificate.SharedKeys.v32015,
       maskMove1154)]⟩,
     ⟨(blockIndex 72), (blockIndex 226), mark72, mark226, template338, [
       (EN.Certificate.SharedKeys.v32421, maskMove508), (EN.Certificate.SharedKeys.v33666,
       maskMove1253)]⟩,
     ⟨(blockIndex 72), (blockIndex 227), mark72, mark227, template338, [
       (EN.Certificate.SharedKeys.v32430, maskMove508), (EN.Certificate.SharedKeys.v33687,
       maskMove1253)]⟩,
     ⟨(blockIndex 72), (blockIndex 228), mark72, mark228, template338, [
       (EN.Certificate.SharedKeys.v32438, maskMove508), (EN.Certificate.SharedKeys.v33696,
       maskMove1253)]⟩,
     ⟨(blockIndex 72), (blockIndex 229), mark72, mark229, template338, [
       (EN.Certificate.SharedKeys.v32444, maskMove508), (EN.Certificate.SharedKeys.v33704,
       maskMove1253)]⟩,
     ⟨(blockIndex 72), (blockIndex 230), mark72, mark230, template338, [
       (EN.Certificate.SharedKeys.v32447, maskMove508), (EN.Certificate.SharedKeys.v33709,
       maskMove1253)]⟩,
     ⟨(blockIndex 72), (blockIndex 231), mark72, mark231, template338, [
       (EN.Certificate.SharedKeys.v32448, maskMove508), (EN.Certificate.SharedKeys.v33710,
       maskMove1253)]⟩,
     ⟨(blockIndex 72), (blockIndex 232), mark72, mark232, template338, [
       (EN.Certificate.SharedKeys.v32445, maskMove508), (EN.Certificate.SharedKeys.v33706,
       maskMove1253)]⟩,
     ⟨(blockIndex 72), (blockIndex 233), mark72, mark233, template338, [
       (EN.Certificate.SharedKeys.v32446, maskMove508), (EN.Certificate.SharedKeys.v33707,
       maskMove1253)]⟩,
     ⟨(blockIndex 72), (blockIndex 234), mark72, mark234, template339, [
       (EN.Certificate.SharedKeys.v32479, maskMove511), (EN.Certificate.SharedKeys.v33757,
       maskMove1255)]⟩,
     ⟨(blockIndex 72), (blockIndex 235), mark72, mark235, template339, [
       (EN.Certificate.SharedKeys.v32488, maskMove511), (EN.Certificate.SharedKeys.v33778,
       maskMove1255)]⟩,
     ⟨(blockIndex 72), (blockIndex 236), mark72, mark236, template339, [
       (EN.Certificate.SharedKeys.v32496, maskMove511), (EN.Certificate.SharedKeys.v33787,
       maskMove1255)]⟩,
     ⟨(blockIndex 72), (blockIndex 237), mark72, mark237, template339, [
       (EN.Certificate.SharedKeys.v32502, maskMove511), (EN.Certificate.SharedKeys.v33795,
       maskMove1255)]⟩,
     ⟨(blockIndex 72), (blockIndex 238), mark72, mark238, template339, [
       (EN.Certificate.SharedKeys.v32470, maskMove511), (EN.Certificate.SharedKeys.v33745,
       maskMove1255)]⟩,
     ⟨(blockIndex 72), (blockIndex 239), mark72, mark239, template339, [
       (EN.Certificate.SharedKeys.v32505, maskMove511), (EN.Certificate.SharedKeys.v33800,
       maskMove1255)]⟩,
     ⟨(blockIndex 72), (blockIndex 240), mark72, mark240, template339, [
       (EN.Certificate.SharedKeys.v32506, maskMove511), (EN.Certificate.SharedKeys.v33801,
       maskMove1255)]⟩,
     ⟨(blockIndex 72), (blockIndex 241), mark72, mark241, template339, [
       (EN.Certificate.SharedKeys.v32503, maskMove511), (EN.Certificate.SharedKeys.v33797,
       maskMove1255)]⟩,
     ⟨(blockIndex 72), (blockIndex 242), mark72, mark242, template339, [
       (EN.Certificate.SharedKeys.v32504, maskMove511), (EN.Certificate.SharedKeys.v33798,
       maskMove1255)]⟩,
     ⟨(blockIndex 72), (blockIndex 243), mark72, mark243, template340, [
       (EN.Certificate.SharedKeys.v32961, maskMove518), (EN.Certificate.SharedKeys.v34199,
       maskMove1262)]⟩,
     ⟨(blockIndex 72), (blockIndex 244), mark72, mark244, template340, [
       (EN.Certificate.SharedKeys.v32971, maskMove518), (EN.Certificate.SharedKeys.v34222,
       maskMove1262)]⟩,
     ⟨(blockIndex 72), (blockIndex 245), mark72, mark245, template340, [
       (EN.Certificate.SharedKeys.v32980, maskMove518), (EN.Certificate.SharedKeys.v34232,
       maskMove1262)]⟩,
     ⟨(blockIndex 72), (blockIndex 246), mark72, mark246, template340, [
       (EN.Certificate.SharedKeys.v32987, maskMove518), (EN.Certificate.SharedKeys.v34241,
       maskMove1262)]⟩,
     ⟨(blockIndex 72), (blockIndex 247), mark72, mark247, template340, [
       (EN.Certificate.SharedKeys.v32991, maskMove518), (EN.Certificate.SharedKeys.v34247,
       maskMove1262)]⟩,
     ⟨(blockIndex 72), (blockIndex 248), mark72, mark248, template340, [
       (EN.Certificate.SharedKeys.v32992, maskMove518), (EN.Certificate.SharedKeys.v34248,
       maskMove1262)]⟩,
     ⟨(blockIndex 72), (blockIndex 249), mark72, mark249, template340, [
       (EN.Certificate.SharedKeys.v32988, maskMove518), (EN.Certificate.SharedKeys.v34242,
       maskMove1262)]⟩,
     ⟨(blockIndex 72), (blockIndex 250), mark72, mark250, template340, [
       (EN.Certificate.SharedKeys.v32989, maskMove518), (EN.Certificate.SharedKeys.v34244,
       maskMove1262)]⟩,
     ⟨(blockIndex 72), (blockIndex 251), mark72, mark251, template340, [
       (EN.Certificate.SharedKeys.v32990, maskMove518), (EN.Certificate.SharedKeys.v34245,
       maskMove1262)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives13600
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives13632


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0010

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 72), (blockIndex 252), mark72, mark252, template341, [
      (EN.Certificate.SharedKeys.v33030, maskMove521), (EN.Certificate.SharedKeys.v34304,
      maskMove1265)]⟩,
     ⟨(blockIndex 72), (blockIndex 253), mark72, mark253, template341, [
       (EN.Certificate.SharedKeys.v33040, maskMove521), (EN.Certificate.SharedKeys.v34327,
       maskMove1265)]⟩,
     ⟨(blockIndex 72), (blockIndex 254), mark72, mark254, template341, [
       (EN.Certificate.SharedKeys.v33049, maskMove521), (EN.Certificate.SharedKeys.v34337,
       maskMove1265)]⟩,
     ⟨(blockIndex 72), (blockIndex 255), mark72, mark255, template341, [
       (EN.Certificate.SharedKeys.v33056, maskMove521), (EN.Certificate.SharedKeys.v34346,
       maskMove1265)]⟩,
     ⟨(blockIndex 72), (blockIndex 256), mark72, mark256, template341, [
       (EN.Certificate.SharedKeys.v33020, maskMove521), (EN.Certificate.SharedKeys.v34291,
       maskMove1265)]⟩,
     ⟨(blockIndex 72), (blockIndex 257), mark72, mark257, template341, [
       (EN.Certificate.SharedKeys.v33060, maskMove521), (EN.Certificate.SharedKeys.v34352,
       maskMove1265)]⟩,
     ⟨(blockIndex 72), (blockIndex 258), mark72, mark258, template341, [
       (EN.Certificate.SharedKeys.v33061, maskMove521), (EN.Certificate.SharedKeys.v34353,
       maskMove1265)]⟩,
     ⟨(blockIndex 72), (blockIndex 259), mark72, mark259, template341, [
       (EN.Certificate.SharedKeys.v33057, maskMove521), (EN.Certificate.SharedKeys.v34347,
       maskMove1265)]⟩,
     ⟨(blockIndex 72), (blockIndex 260), mark72, mark260, template341, [
       (EN.Certificate.SharedKeys.v33058, maskMove521), (EN.Certificate.SharedKeys.v34349,
       maskMove1265)]⟩,
     ⟨(blockIndex 72), (blockIndex 261), mark72, mark261, template341, [
       (EN.Certificate.SharedKeys.v33059, maskMove521), (EN.Certificate.SharedKeys.v34350,
       maskMove1265)]⟩,
     ⟨(blockIndex 72), (blockIndex 262), mark72, mark262, template342, [
       (EN.Certificate.SharedKeys.v33666, maskMove557), (EN.Certificate.SharedKeys.v34463,
       maskMove1325)]⟩,
     ⟨(blockIndex 72), (blockIndex 263), mark72, mark263, template342, [
       (EN.Certificate.SharedKeys.v33677, maskMove557), (EN.Certificate.SharedKeys.v34473,
       maskMove1325)]⟩,
     ⟨(blockIndex 72), (blockIndex 264), mark72, mark264, template342, [
       (EN.Certificate.SharedKeys.v33696, maskMove557), (EN.Certificate.SharedKeys.v34483,
       maskMove1325)]⟩,
     ⟨(blockIndex 72), (blockIndex 265), mark72, mark265, template342, [
       (EN.Certificate.SharedKeys.v33704, maskMove557), (EN.Certificate.SharedKeys.v34490,
       maskMove1325)]⟩,
     ⟨(blockIndex 72), (blockIndex 266), mark72, mark266, template342, [
       (EN.Certificate.SharedKeys.v33708, maskMove557), (EN.Certificate.SharedKeys.v34494,
       maskMove1325)]⟩,
     ⟨(blockIndex 72), (blockIndex 267), mark72, mark267, template342, [
       (EN.Certificate.SharedKeys.v33710, maskMove557), (EN.Certificate.SharedKeys.v34495,
       maskMove1325)]⟩,
     ⟨(blockIndex 72), (blockIndex 268), mark72, mark268, template342, [
       (EN.Certificate.SharedKeys.v33705, maskMove557), (EN.Certificate.SharedKeys.v34491,
       maskMove1325)]⟩,
     ⟨(blockIndex 72), (blockIndex 269), mark72, mark269, template342, [
       (EN.Certificate.SharedKeys.v33706, maskMove557), (EN.Certificate.SharedKeys.v34492,
       maskMove1325)]⟩,
     ⟨(blockIndex 72), (blockIndex 270), mark72, mark270, template342, [
       (EN.Certificate.SharedKeys.v33707, maskMove557), (EN.Certificate.SharedKeys.v34493,
       maskMove1325)]⟩,
     ⟨(blockIndex 72), (blockIndex 271), mark72, mark271, template343, [
       (EN.Certificate.SharedKeys.v33757, maskMove559), (EN.Certificate.SharedKeys.v34535,
       maskMove1328)]⟩,
     ⟨(blockIndex 72), (blockIndex 272), mark72, mark272, template343, [
       (EN.Certificate.SharedKeys.v33768, maskMove559), (EN.Certificate.SharedKeys.v34545,
       maskMove1328)]⟩,
     ⟨(blockIndex 72), (blockIndex 273), mark72, mark273, template343, [
       (EN.Certificate.SharedKeys.v33787, maskMove559), (EN.Certificate.SharedKeys.v34555,
       maskMove1328)]⟩,
     ⟨(blockIndex 72), (blockIndex 274), mark72, mark274, template343, [
       (EN.Certificate.SharedKeys.v33795, maskMove559), (EN.Certificate.SharedKeys.v34562,
       maskMove1328)]⟩,
     ⟨(blockIndex 72), (blockIndex 275), mark72, mark275, template343, [
       (EN.Certificate.SharedKeys.v33745, maskMove559), (EN.Certificate.SharedKeys.v34525,
       maskMove1328)]⟩,
     ⟨(blockIndex 72), (blockIndex 276), mark72, mark276, template343, [
       (EN.Certificate.SharedKeys.v33799, maskMove559), (EN.Certificate.SharedKeys.v34566,
       maskMove1328)]⟩,
     ⟨(blockIndex 72), (blockIndex 277), mark72, mark277, template343, [
       (EN.Certificate.SharedKeys.v33801, maskMove559), (EN.Certificate.SharedKeys.v34567,
       maskMove1328)]⟩,
     ⟨(blockIndex 72), (blockIndex 278), mark72, mark278, template343, [
       (EN.Certificate.SharedKeys.v33796, maskMove559), (EN.Certificate.SharedKeys.v34563,
       maskMove1328)]⟩,
     ⟨(blockIndex 72), (blockIndex 279), mark72, mark279, template343, [
       (EN.Certificate.SharedKeys.v33797, maskMove559), (EN.Certificate.SharedKeys.v34564,
       maskMove1328)]⟩,
     ⟨(blockIndex 72), (blockIndex 280), mark72, mark280, template343, [
       (EN.Certificate.SharedKeys.v33798, maskMove559), (EN.Certificate.SharedKeys.v34565,
       maskMove1328)]⟩,
     ⟨(blockIndex 72), (blockIndex 281), mark72, mark281, template344, [
       (EN.Certificate.SharedKeys.v34199, maskMove568), (EN.Certificate.SharedKeys.v34596,
       maskMove1341)]⟩,
     ⟨(blockIndex 72), (blockIndex 282), mark72, mark282, template344, [
       (EN.Certificate.SharedKeys.v34211, maskMove568), (EN.Certificate.SharedKeys.v34607,
       maskMove1341)]⟩,
     ⟨(blockIndex 72), (blockIndex 283), mark72, mark283, template344, [
       (EN.Certificate.SharedKeys.v34232, maskMove568), (EN.Certificate.SharedKeys.v34617,
       maskMove1341)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives13632
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives13664


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0010

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 72), (blockIndex 284), mark72, mark284, template344, [
      (EN.Certificate.SharedKeys.v34241, maskMove568), (EN.Certificate.SharedKeys.v34623,
      maskMove1341)]⟩,
     ⟨(blockIndex 72), (blockIndex 285), mark72, mark285, template344, [
       (EN.Certificate.SharedKeys.v34246, maskMove568), (EN.Certificate.SharedKeys.v34625,
       maskMove1341)]⟩,
     ⟨(blockIndex 72), (blockIndex 286), mark72, mark286, template344, [
       (EN.Certificate.SharedKeys.v34248, maskMove568), (EN.Certificate.SharedKeys.v34626,
       maskMove1341)]⟩,
     ⟨(blockIndex 72), (blockIndex 287), mark72, mark287, template344, [
       (EN.Certificate.SharedKeys.v34242, maskMove568), (EN.Certificate.SharedKeys.v34600,
       maskMove1343)]⟩,
     ⟨(blockIndex 72), (blockIndex 288), mark72, mark288, template344, [
       (EN.Certificate.SharedKeys.v34243, maskMove568), (EN.Certificate.SharedKeys.v34611,
       maskMove1343)]⟩,
     ⟨(blockIndex 72), (blockIndex 289), mark72, mark289, template344, [
       (EN.Certificate.SharedKeys.v34244, maskMove568), (EN.Certificate.SharedKeys.v34619,
       maskMove1343)]⟩,
     ⟨(blockIndex 72), (blockIndex 290), mark72, mark290, template344, [
       (EN.Certificate.SharedKeys.v34245, maskMove568), (EN.Certificate.SharedKeys.v34624,
       maskMove1341)]⟩,
     ⟨(blockIndex 72), (blockIndex 291), mark72, mark291, template345, [
       (EN.Certificate.SharedKeys.v34304, maskMove571), (EN.Certificate.SharedKeys.v34646,
       maskMove1346)]⟩,
     ⟨(blockIndex 72), (blockIndex 292), mark72, mark292, template345, [
       (EN.Certificate.SharedKeys.v34316, maskMove571), (EN.Certificate.SharedKeys.v34657,
       maskMove1346)]⟩,
     ⟨(blockIndex 72), (blockIndex 293), mark72, mark293, template345, [
       (EN.Certificate.SharedKeys.v34337, maskMove571), (EN.Certificate.SharedKeys.v34667,
       maskMove1346)]⟩,
     ⟨(blockIndex 72), (blockIndex 294), mark72, mark294, template345, [
       (EN.Certificate.SharedKeys.v34346, maskMove571), (EN.Certificate.SharedKeys.v34673,
       maskMove1346)]⟩,
     ⟨(blockIndex 72), (blockIndex 295), mark72, mark295, template345, [
       (EN.Certificate.SharedKeys.v34291, maskMove571), (EN.Certificate.SharedKeys.v34639,
       maskMove1346)]⟩,
     ⟨(blockIndex 72), (blockIndex 296), mark72, mark296, template345, [
       (EN.Certificate.SharedKeys.v34351, maskMove571), (EN.Certificate.SharedKeys.v34675,
       maskMove1346)]⟩,
     ⟨(blockIndex 72), (blockIndex 297), mark72, mark297, template345, [
       (EN.Certificate.SharedKeys.v34353, maskMove571), (EN.Certificate.SharedKeys.v34676,
       maskMove1346)]⟩,
     ⟨(blockIndex 72), (blockIndex 298), mark72, mark298, template345, [
       (EN.Certificate.SharedKeys.v34347, maskMove571), (EN.Certificate.SharedKeys.v34650,
       maskMove1348)]⟩,
     ⟨(blockIndex 72), (blockIndex 299), mark72, mark299, template345, [
       (EN.Certificate.SharedKeys.v34348, maskMove571), (EN.Certificate.SharedKeys.v34661,
       maskMove1348)]⟩,
     ⟨(blockIndex 72), (blockIndex 300), mark72, mark300, template345, [
       (EN.Certificate.SharedKeys.v34349, maskMove571), (EN.Certificate.SharedKeys.v34669,
       maskMove1348)]⟩,
     ⟨(blockIndex 72), (blockIndex 301), mark72, mark301, template345, [
       (EN.Certificate.SharedKeys.v34350, maskMove571), (EN.Certificate.SharedKeys.v34674,
       maskMove1346)]⟩,
     ⟨(blockIndex 73), (blockIndex 73), mark73, mark73, template323, [
       (EN.Certificate.SharedKeys.v19862, maskMove154), (EN.Certificate.SharedKeys.v23456,
       maskMove903)]⟩,
     ⟨(blockIndex 73), (blockIndex 74), mark73, mark74, template323, [
       (EN.Certificate.SharedKeys.v19865, maskMove154), (EN.Certificate.SharedKeys.v23460,
       maskMove900)]⟩,
     ⟨(blockIndex 73), (blockIndex 75), mark73, mark75, template323, [
       (EN.Certificate.SharedKeys.v19868, maskMove154), (EN.Certificate.SharedKeys.v23461,
       maskMove900)]⟩,
     ⟨(blockIndex 73), (blockIndex 76), mark73, mark76, template323, [
       (EN.Certificate.SharedKeys.v19867, maskMove154), (EN.Certificate.SharedKeys.v23460,
       maskMove902)]⟩,
     ⟨(blockIndex 73), (blockIndex 77), mark73, mark77, template323, [
       (EN.Certificate.SharedKeys.v19870, maskMove154), (EN.Certificate.SharedKeys.v23463,
       maskMove900)]⟩,
     ⟨(blockIndex 73), (blockIndex 111), mark73, mark111, template324, [
       (EN.Certificate.SharedKeys.v24437, maskMove195), (EN.Certificate.SharedKeys.v27248,
       maskMove940)]⟩,
     ⟨(blockIndex 73), (blockIndex 112), mark73, mark112, template324, [
       (EN.Certificate.SharedKeys.v24442, maskMove194), (EN.Certificate.SharedKeys.v27255,
       maskMove940)]⟩,
     ⟨(blockIndex 73), (blockIndex 113), mark73, mark113, template324, [
       (EN.Certificate.SharedKeys.v24441, maskMove194), (EN.Certificate.SharedKeys.v27254,
       maskMove940)]⟩,
     ⟨(blockIndex 73), (blockIndex 114), mark73, mark114, template324, [
       (EN.Certificate.SharedKeys.v24441, maskMove195), (EN.Certificate.SharedKeys.v27253,
       maskMove940)]⟩,
     ⟨(blockIndex 73), (blockIndex 115), mark73, mark115, template324, [
       (EN.Certificate.SharedKeys.v24444, maskMove194), (EN.Certificate.SharedKeys.v27258,
       maskMove940)]⟩,
     ⟨(blockIndex 73), (blockIndex 116), mark73, mark116, template325, [
       (EN.Certificate.SharedKeys.v26229, maskMove241), (EN.Certificate.SharedKeys.v30660,
       maskMove987)]⟩,
     ⟨(blockIndex 73), (blockIndex 117), mark73, mark117, template325, [
       (EN.Certificate.SharedKeys.v26219, maskMove241), (EN.Certificate.SharedKeys.v30669,
       maskMove986)]⟩,
     ⟨(blockIndex 73), (blockIndex 118), mark73, mark118, template325, [
       (EN.Certificate.SharedKeys.v26238, maskMove241), (EN.Certificate.SharedKeys.v30670,
       maskMove987)]⟩,
     ⟨(blockIndex 73), (blockIndex 119), mark73, mark119, template325, [
       (EN.Certificate.SharedKeys.v26247, maskMove241), (EN.Certificate.SharedKeys.v30671,
       maskMove987)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives13664
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives13696


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0010

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 73), (blockIndex 120), mark73, mark120, template325, [
      (EN.Certificate.SharedKeys.v26248, maskMove241), (EN.Certificate.SharedKeys.v30673,
      maskMove987)]⟩,
     ⟨(blockIndex 73), (blockIndex 121), mark73, mark121, template325, [
       (EN.Certificate.SharedKeys.v26251, maskMove241), (EN.Certificate.SharedKeys.v30674,
       maskMove987)]⟩,
     ⟨(blockIndex 73), (blockIndex 122), mark73, mark122, template325, [
       (EN.Certificate.SharedKeys.v26249, maskMove241), (EN.Certificate.SharedKeys.v30676,
       maskMove987)]⟩,
     ⟨(blockIndex 73), (blockIndex 123), mark73, mark123, template325, [
       (EN.Certificate.SharedKeys.v26253, maskMove241), (EN.Certificate.SharedKeys.v30677,
       maskMove987)]⟩,
     ⟨(blockIndex 73), (blockIndex 124), mark73, mark124, template326, [
       (EN.Certificate.SharedKeys.v26386, maskMove244), (EN.Certificate.SharedKeys.v30712,
       maskMove991)]⟩,
     ⟨(blockIndex 73), (blockIndex 125), mark73, mark125, template326, [
       (EN.Certificate.SharedKeys.v26386, maskMove245), (EN.Certificate.SharedKeys.v30721,
       maskMove990)]⟩,
     ⟨(blockIndex 73), (blockIndex 126), mark73, mark126, template326, [
       (EN.Certificate.SharedKeys.v26396, maskMove245), (EN.Certificate.SharedKeys.v30722,
       maskMove991)]⟩,
     ⟨(blockIndex 73), (blockIndex 127), mark73, mark127, template326, [
       (EN.Certificate.SharedKeys.v26405, maskMove244), (EN.Certificate.SharedKeys.v30723,
       maskMove991)]⟩,
     ⟨(blockIndex 73), (blockIndex 128), mark73, mark128, template326, [
       (EN.Certificate.SharedKeys.v26396, maskMove244), (EN.Certificate.SharedKeys.v30712,
       maskMove993)]⟩,
     ⟨(blockIndex 73), (blockIndex 129), mark73, mark129, template326, [
       (EN.Certificate.SharedKeys.v26406, maskMove244), (EN.Certificate.SharedKeys.v30725,
       maskMove991)]⟩,
     ⟨(blockIndex 73), (blockIndex 130), mark73, mark130, template326, [
       (EN.Certificate.SharedKeys.v26407, maskMove244), (EN.Certificate.SharedKeys.v30726,
       maskMove991)]⟩,
     ⟨(blockIndex 73), (blockIndex 131), mark73, mark131, template326, [
       (EN.Certificate.SharedKeys.v26407, maskMove245), (EN.Certificate.SharedKeys.v30725,
       maskMove993)]⟩,
     ⟨(blockIndex 73), (blockIndex 132), mark73, mark132, template326, [
       (EN.Certificate.SharedKeys.v26409, maskMove244), (EN.Certificate.SharedKeys.v30726,
       maskMove993)]⟩,
     ⟨(blockIndex 73), (blockIndex 133), mark73, mark133, template327, [
       (EN.Certificate.SharedKeys.v27121, maskMove254), (EN.Certificate.SharedKeys.v31186,
       maskMove1002)]⟩,
     ⟨(blockIndex 73), (blockIndex 134), mark73, mark134, template327, [
       (EN.Certificate.SharedKeys.v27132, maskMove254), (EN.Certificate.SharedKeys.v31196,
       maskMove1001)]⟩,
     ⟨(blockIndex 73), (blockIndex 135), mark73, mark135, template327, [
       (EN.Certificate.SharedKeys.v27142, maskMove254), (EN.Certificate.SharedKeys.v31197,
       maskMove1002)]⟩,
     ⟨(blockIndex 73), (blockIndex 136), mark73, mark136, template327, [
       (EN.Certificate.SharedKeys.v27152, maskMove254), (EN.Certificate.SharedKeys.v31198,
       maskMove1002)]⟩,
     ⟨(blockIndex 73), (blockIndex 137), mark73, mark137, template327, [
       (EN.Certificate.SharedKeys.v27153, maskMove254), (EN.Certificate.SharedKeys.v31201,
       maskMove1002)]⟩,
     ⟨(blockIndex 73), (blockIndex 138), mark73, mark138, template327, [
       (EN.Certificate.SharedKeys.v27155, maskMove254), (EN.Certificate.SharedKeys.v31202,
       maskMove1002)]⟩,
     ⟨(blockIndex 73), (blockIndex 139), mark73, mark139, template327, [
       (EN.Certificate.SharedKeys.v27154, maskMove254), (EN.Certificate.SharedKeys.v31199,
       maskMove1002)]⟩,
     ⟨(blockIndex 73), (blockIndex 140), mark73, mark140, template327, [
       (EN.Certificate.SharedKeys.v27157, maskMove254), (EN.Certificate.SharedKeys.v31204,
       maskMove1002)]⟩,
     ⟨(blockIndex 73), (blockIndex 141), mark73, mark141, template327, [
       (EN.Certificate.SharedKeys.v27159, maskMove254), (EN.Certificate.SharedKeys.v31205,
       maskMove1002)]⟩,
     ⟨(blockIndex 73), (blockIndex 142), mark73, mark142, template328, [
       (EN.Certificate.SharedKeys.v27241, maskMove257), (EN.Certificate.SharedKeys.v31248,
       maskMove1006)]⟩,
     ⟨(blockIndex 73), (blockIndex 143), mark73, mark143, template328, [
       (EN.Certificate.SharedKeys.v27250, maskMove256), (EN.Certificate.SharedKeys.v31258,
       maskMove1005)]⟩,
     ⟨(blockIndex 73), (blockIndex 144), mark73, mark144, template328, [
       (EN.Certificate.SharedKeys.v27260, maskMove256), (EN.Certificate.SharedKeys.v31259,
       maskMove1006)]⟩,
     ⟨(blockIndex 73), (blockIndex 145), mark73, mark145, template328, [
       (EN.Certificate.SharedKeys.v27261, maskMove257), (EN.Certificate.SharedKeys.v31260,
       maskMove1006)]⟩,
     ⟨(blockIndex 73), (blockIndex 146), mark73, mark146, template328, [
       (EN.Certificate.SharedKeys.v27249, maskMove257), (EN.Certificate.SharedKeys.v31248,
       maskMove1008)]⟩,
     ⟨(blockIndex 73), (blockIndex 147), mark73, mark147, template328, [
       (EN.Certificate.SharedKeys.v27263, maskMove257), (EN.Certificate.SharedKeys.v31263,
       maskMove1006)]⟩,
     ⟨(blockIndex 73), (blockIndex 148), mark73, mark148, template328, [
       (EN.Certificate.SharedKeys.v27265, maskMove257), (EN.Certificate.SharedKeys.v31264,
       maskMove1006)]⟩,
     ⟨(blockIndex 73), (blockIndex 149), mark73, mark149, template328, [
       (EN.Certificate.SharedKeys.v27262, maskMove257), (EN.Certificate.SharedKeys.v31261,
       maskMove1006)]⟩,
     ⟨(blockIndex 73), (blockIndex 150), mark73, mark150, template328, [
       (EN.Certificate.SharedKeys.v27266, maskMove257), (EN.Certificate.SharedKeys.v31263,
       maskMove1008)]⟩,
     ⟨(blockIndex 73), (blockIndex 151), mark73, mark151, template328, [
       (EN.Certificate.SharedKeys.v27267, maskMove257), (EN.Certificate.SharedKeys.v31264,
       maskMove1008)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives13696
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives13728


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0010

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 73), (blockIndex 152), mark73, mark152, template329, [
      (EN.Certificate.SharedKeys.v06818, maskMove21)]⟩,
     ⟨(blockIndex 73), (blockIndex 153), mark73, mark153, template330, [
       (EN.Certificate.SharedKeys.v25088, maskMove341), (EN.Certificate.SharedKeys.v28710,
       maskMove1086)]⟩,
     ⟨(blockIndex 73), (blockIndex 154), mark73, mark154, template329, [
       (EN.Certificate.SharedKeys.v06863, maskMove20)]⟩,
     ⟨(blockIndex 73), (blockIndex 155), mark73, mark155, template330, [
       (EN.Certificate.SharedKeys.v25102, maskMove340), (EN.Certificate.SharedKeys.v28721,
       maskMove1086)]⟩,
     ⟨(blockIndex 73), (blockIndex 156), mark73, mark156, template329, [
       (EN.Certificate.SharedKeys.v06869, maskMove21)]⟩,
     ⟨(blockIndex 73), (blockIndex 157), mark73, mark157, template330, [
       (EN.Certificate.SharedKeys.v25103, maskMove341), (EN.Certificate.SharedKeys.v28723,
       maskMove1086)]⟩,
     ⟨(blockIndex 73), (blockIndex 158), mark73, mark158, template329, [
       (EN.Certificate.SharedKeys.v06876, maskMove21)]⟩,
     ⟨(blockIndex 73), (blockIndex 159), mark73, mark159, template330, [
       (EN.Certificate.SharedKeys.v25095, maskMove341), (EN.Certificate.SharedKeys.v28722,
       maskMove1086)]⟩,
     ⟨(blockIndex 73), (blockIndex 160), mark73, mark160, template329, [
       (EN.Certificate.SharedKeys.v06890, maskMove21)]⟩,
     ⟨(blockIndex 73), (blockIndex 161), mark73, mark161, template330, [
       (EN.Certificate.SharedKeys.v25105, maskMove341), (EN.Certificate.SharedKeys.v28725,
       maskMove1086)]⟩,
     ⟨(blockIndex 73), (blockIndex 162), mark73, mark162, template329, [
       (EN.Certificate.SharedKeys.v06897, maskMove21)]⟩,
     ⟨(blockIndex 73), (blockIndex 163), mark73, mark163, template330, [
       (EN.Certificate.SharedKeys.v25106, maskMove341), (EN.Certificate.SharedKeys.v28726,
       maskMove1086)]⟩,
     ⟨(blockIndex 73), (blockIndex 164), mark73, mark164, template330, [
       (EN.Certificate.SharedKeys.v25107, maskMove341), (EN.Certificate.SharedKeys.v28728,
       maskMove1086)]⟩,
     ⟨(blockIndex 73), (blockIndex 165), mark73, mark165, template331, [
       (EN.Certificate.SharedKeys.v25272, maskMove346), (EN.Certificate.SharedKeys.v28843,
       maskMove1088)]⟩,
     ⟨(blockIndex 73), (blockIndex 166), mark73, mark166, template331, [
       (EN.Certificate.SharedKeys.v25287, maskMove344), (EN.Certificate.SharedKeys.v28865,
       maskMove1088)]⟩,
     ⟨(blockIndex 73), (blockIndex 167), mark73, mark167, template331, [
       (EN.Certificate.SharedKeys.v25288, maskMove346), (EN.Certificate.SharedKeys.v28867,
       maskMove1088)]⟩,
     ⟨(blockIndex 73), (blockIndex 168), mark73, mark168, template331, [
       (EN.Certificate.SharedKeys.v25279, maskMove346), (EN.Certificate.SharedKeys.v28866,
       maskMove1088)]⟩,
     ⟨(blockIndex 73), (blockIndex 169), mark73, mark169, template331, [
       (EN.Certificate.SharedKeys.v25279, maskMove347), (EN.Certificate.SharedKeys.v28854,
       maskMove1088)]⟩,
     ⟨(blockIndex 73), (blockIndex 170), mark73, mark170, template331, [
       (EN.Certificate.SharedKeys.v25290, maskMove346), (EN.Certificate.SharedKeys.v28869,
       maskMove1088)]⟩,
     ⟨(blockIndex 73), (blockIndex 171), mark73, mark171, template331, [
       (EN.Certificate.SharedKeys.v25291, maskMove346), (EN.Certificate.SharedKeys.v28870,
       maskMove1088)]⟩,
     ⟨(blockIndex 73), (blockIndex 172), mark73, mark172, template331, [
       (EN.Certificate.SharedKeys.v25292, maskMove346), (EN.Certificate.SharedKeys.v28872,
       maskMove1088)]⟩,
     ⟨(blockIndex 73), (blockIndex 173), mark73, mark173, template332, [
       (EN.Certificate.SharedKeys.v25452, maskMove356), (EN.Certificate.SharedKeys.v29414,
       maskMove1095)]⟩,
     ⟨(blockIndex 73), (blockIndex 174), mark73, mark174, template332, [
       (EN.Certificate.SharedKeys.v25458, maskMove355), (EN.Certificate.SharedKeys.v29426,
       maskMove1095)]⟩,
     ⟨(blockIndex 73), (blockIndex 175), mark73, mark175, template332, [
       (EN.Certificate.SharedKeys.v25460, maskMove356), (EN.Certificate.SharedKeys.v29428,
       maskMove1095)]⟩,
     ⟨(blockIndex 73), (blockIndex 176), mark73, mark176, template332, [
       (EN.Certificate.SharedKeys.v25459, maskMove356), (EN.Certificate.SharedKeys.v29427,
       maskMove1095)]⟩,
     ⟨(blockIndex 73), (blockIndex 177), mark73, mark177, template332, [
       (EN.Certificate.SharedKeys.v25463, maskMove356), (EN.Certificate.SharedKeys.v29431,
       maskMove1095)]⟩,
     ⟨(blockIndex 73), (blockIndex 178), mark73, mark178, template332, [
       (EN.Certificate.SharedKeys.v25464, maskMove356), (EN.Certificate.SharedKeys.v29432,
       maskMove1095)]⟩,
     ⟨(blockIndex 73), (blockIndex 179), mark73, mark179, template332, [
       (EN.Certificate.SharedKeys.v25461, maskMove356), (EN.Certificate.SharedKeys.v29429,
       maskMove1095)]⟩,
     ⟨(blockIndex 73), (blockIndex 180), mark73, mark180, template332, [
       (EN.Certificate.SharedKeys.v25465, maskMove356), (EN.Certificate.SharedKeys.v29434,
       maskMove1095)]⟩,
     ⟨(blockIndex 73), (blockIndex 181), mark73, mark181, template333, [
       (EN.Certificate.SharedKeys.v25530, maskMove362), (EN.Certificate.SharedKeys.v29571,
       maskMove1097)]⟩,
     ⟨(blockIndex 73), (blockIndex 182), mark73, mark182, template333, [
       (EN.Certificate.SharedKeys.v25548, maskMove361), (EN.Certificate.SharedKeys.v29595,
       maskMove1097)]⟩,
     ⟨(blockIndex 73), (blockIndex 183), mark73, mark183, template333, [
       (EN.Certificate.SharedKeys.v25550, maskMove362), (EN.Certificate.SharedKeys.v29597,
       maskMove1097)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives13728
end
end
end

section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives1376


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0001

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0002

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 8), (blockIndex 68), mark8, mark68, template45, [
      (EN.Certificate.SharedKeys.v06507, maskMove19)]⟩,
     ⟨(blockIndex 8), (blockIndex 69), mark8, mark69, template46, [
       (EN.Certificate.SharedKeys.v06823, maskMove20)]⟩,
     ⟨(blockIndex 8), (blockIndex 70), mark8, mark70, template46, [
       (EN.Certificate.SharedKeys.v06861, maskMove20)]⟩,
     ⟨(blockIndex 8), (blockIndex 71), mark8, mark71, template46, [
       (EN.Certificate.SharedKeys.v06874, maskMove20)]⟩,
     ⟨(blockIndex 8), (blockIndex 72), mark8, mark72, template46, [
       (EN.Certificate.SharedKeys.v06881, maskMove20)]⟩,
     ⟨(blockIndex 8), (blockIndex 73), mark8, mark73, template46, [
       (EN.Certificate.SharedKeys.v06867, maskMove20)]⟩,
     ⟨(blockIndex 8), (blockIndex 74), mark8, mark74, template46, [
       (EN.Certificate.SharedKeys.v06888, maskMove20)]⟩,
     ⟨(blockIndex 8), (blockIndex 75), mark8, mark75, template46, [
       (EN.Certificate.SharedKeys.v06902, maskMove20)]⟩,
     ⟨(blockIndex 8), (blockIndex 76), mark8, mark76, template46, [
       (EN.Certificate.SharedKeys.v06895, maskMove20)]⟩,
     ⟨(blockIndex 8), (blockIndex 77), mark8, mark77, template46, [
       (EN.Certificate.SharedKeys.v06909, maskMove20)]⟩,
     ⟨(blockIndex 8), (blockIndex 78), mark8, mark78, template91, [
       (EN.Certificate.SharedKeys.v01479, maskMove0)]⟩,
     ⟨(blockIndex 8), (blockIndex 79), mark8, mark79, template92, [
       (EN.Certificate.SharedKeys.v05275, maskMove22)]⟩,
     ⟨(blockIndex 8), (blockIndex 80), mark8, mark80, template91, [
       (EN.Certificate.SharedKeys.v01537, maskMove0)]⟩,
     ⟨(blockIndex 8), (blockIndex 81), mark8, mark81, template92, [
       (EN.Certificate.SharedKeys.v05310, maskMove22)]⟩,
     ⟨(blockIndex 8), (blockIndex 82), mark8, mark82, template91, [
       (EN.Certificate.SharedKeys.v01554, maskMove0)]⟩,
     ⟨(blockIndex 8), (blockIndex 83), mark8, mark83, template92, [
       (EN.Certificate.SharedKeys.v05233, maskMove22)]⟩,
     ⟨(blockIndex 8), (blockIndex 84), mark8, mark84, template91, [
       (EN.Certificate.SharedKeys.v01574, maskMove0)]⟩,
     ⟨(blockIndex 8), (blockIndex 85), mark8, mark85, template92, [
       (EN.Certificate.SharedKeys.v05317, maskMove22)]⟩,
     ⟨(blockIndex 8), (blockIndex 86), mark8, mark86, template91, [
       (EN.Certificate.SharedKeys.v01595, maskMove0)]⟩,
     ⟨(blockIndex 8), (blockIndex 87), mark8, mark87, template92, [
       (EN.Certificate.SharedKeys.v05338, maskMove22)]⟩,
     ⟨(blockIndex 8), (blockIndex 88), mark8, mark88, template91, [
       (EN.Certificate.SharedKeys.v01616, maskMove0)]⟩,
     ⟨(blockIndex 8), (blockIndex 89), mark8, mark89, template92, [
       (EN.Certificate.SharedKeys.v05324, maskMove22)]⟩,
     ⟨(blockIndex 8), (blockIndex 90), mark8, mark90, template92, [
       (EN.Certificate.SharedKeys.v05331, maskMove22)]⟩,
     ⟨(blockIndex 8), (blockIndex 91), mark8, mark91, template93, [
       (EN.Certificate.SharedKeys.v05711, maskMove23)]⟩,
     ⟨(blockIndex 8), (blockIndex 92), mark8, mark92, template93, [
       (EN.Certificate.SharedKeys.v05746, maskMove24)]⟩,
     ⟨(blockIndex 8), (blockIndex 93), mark8, mark93, template93, [
       (EN.Certificate.SharedKeys.v05704, maskMove24)]⟩,
     ⟨(blockIndex 8), (blockIndex 94), mark8, mark94, template93, [
       (EN.Certificate.SharedKeys.v05758, maskMove24)]⟩,
     ⟨(blockIndex 8), (blockIndex 95), mark8, mark95, template93, [
       (EN.Certificate.SharedKeys.v05751, maskMove23)]⟩,
     ⟨(blockIndex 8), (blockIndex 96), mark8, mark96, template93, [
       (EN.Certificate.SharedKeys.v05779, maskMove24)]⟩,
     ⟨(blockIndex 8), (blockIndex 97), mark8, mark97, template93, [
       (EN.Certificate.SharedKeys.v05765, maskMove24)]⟩,
     ⟨(blockIndex 8), (blockIndex 98), mark8, mark98, template93, [
       (EN.Certificate.SharedKeys.v05772, maskMove24)]⟩,
     ⟨(blockIndex 8), (blockIndex 99), mark8, mark99, template94, [
       (EN.Certificate.SharedKeys.v06423, maskMove25)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives1376
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives13760


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0010

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 73), (blockIndex 184), mark73, mark184, template333, [
      (EN.Certificate.SharedKeys.v25549, maskMove362), (EN.Certificate.SharedKeys.v29596,
      maskMove1097)]⟩,
     ⟨(blockIndex 73), (blockIndex 185), mark73, mark185, template333, [
       (EN.Certificate.SharedKeys.v25539, maskMove362), (EN.Certificate.SharedKeys.v29583,
       maskMove1097)]⟩,
     ⟨(blockIndex 73), (blockIndex 186), mark73, mark186, template333, [
       (EN.Certificate.SharedKeys.v25553, maskMove362), (EN.Certificate.SharedKeys.v29600,
       maskMove1097)]⟩,
     ⟨(blockIndex 73), (blockIndex 187), mark73, mark187, template333, [
       (EN.Certificate.SharedKeys.v25554, maskMove362), (EN.Certificate.SharedKeys.v29601,
       maskMove1097)]⟩,
     ⟨(blockIndex 73), (blockIndex 188), mark73, mark188, template333, [
       (EN.Certificate.SharedKeys.v25551, maskMove362), (EN.Certificate.SharedKeys.v29598,
       maskMove1097)]⟩,
     ⟨(blockIndex 73), (blockIndex 189), mark73, mark189, template333, [
       (EN.Certificate.SharedKeys.v25555, maskMove362), (EN.Certificate.SharedKeys.v29603,
       maskMove1097)]⟩,
     ⟨(blockIndex 73), (blockIndex 190), mark73, mark190, template334, [
       (EN.Certificate.SharedKeys.v28711, maskMove389), (EN.Certificate.SharedKeys.v31542,
       maskMove1136)]⟩,
     ⟨(blockIndex 73), (blockIndex 191), mark73, mark191, template334, [
       (EN.Certificate.SharedKeys.v28721, maskMove389), (EN.Certificate.SharedKeys.v31551,
       maskMove1135)]⟩,
     ⟨(blockIndex 73), (blockIndex 192), mark73, mark192, template334, [
       (EN.Certificate.SharedKeys.v28732, maskMove389), (EN.Certificate.SharedKeys.v31553,
       maskMove1136)]⟩,
     ⟨(blockIndex 73), (blockIndex 193), mark73, mark193, template334, [
       (EN.Certificate.SharedKeys.v28731, maskMove389), (EN.Certificate.SharedKeys.v31552,
       maskMove1136)]⟩,
     ⟨(blockIndex 73), (blockIndex 194), mark73, mark194, template334, [
       (EN.Certificate.SharedKeys.v28733, maskMove389), (EN.Certificate.SharedKeys.v31555,
       maskMove1136)]⟩,
     ⟨(blockIndex 73), (blockIndex 195), mark73, mark195, template334, [
       (EN.Certificate.SharedKeys.v28735, maskMove389), (EN.Certificate.SharedKeys.v31556,
       maskMove1136)]⟩,
     ⟨(blockIndex 73), (blockIndex 196), mark73, mark196, template334, [
       (EN.Certificate.SharedKeys.v28736, maskMove389), (EN.Certificate.SharedKeys.v31558,
       maskMove1136)]⟩,
     ⟨(blockIndex 73), (blockIndex 197), mark73, mark197, template334, [
       (EN.Certificate.SharedKeys.v28737, maskMove389), (EN.Certificate.SharedKeys.v31559,
       maskMove1136)]⟩,
     ⟨(blockIndex 73), (blockIndex 198), mark73, mark198, template335, [
       (EN.Certificate.SharedKeys.v28844, maskMove391), (EN.Certificate.SharedKeys.v31594,
       maskMove1140)]⟩,
     ⟨(blockIndex 73), (blockIndex 199), mark73, mark199, template335, [
       (EN.Certificate.SharedKeys.v28865, maskMove391), (EN.Certificate.SharedKeys.v31603,
       maskMove1139)]⟩,
     ⟨(blockIndex 73), (blockIndex 200), mark73, mark200, template335, [
       (EN.Certificate.SharedKeys.v28876, maskMove391), (EN.Certificate.SharedKeys.v31604,
       maskMove1142)]⟩,
     ⟨(blockIndex 73), (blockIndex 201), mark73, mark201, template335, [
       (EN.Certificate.SharedKeys.v28875, maskMove391), (EN.Certificate.SharedKeys.v31604,
       maskMove1140)]⟩,
     ⟨(blockIndex 73), (blockIndex 202), mark73, mark202, template335, [
       (EN.Certificate.SharedKeys.v28855, maskMove391), (EN.Certificate.SharedKeys.v31594,
       maskMove1142)]⟩,
     ⟨(blockIndex 73), (blockIndex 203), mark73, mark203, template335, [
       (EN.Certificate.SharedKeys.v28877, maskMove391), (EN.Certificate.SharedKeys.v31606,
       maskMove1140)]⟩,
     ⟨(blockIndex 73), (blockIndex 204), mark73, mark204, template335, [
       (EN.Certificate.SharedKeys.v28879, maskMove391), (EN.Certificate.SharedKeys.v31607,
       maskMove1140)]⟩,
     ⟨(blockIndex 73), (blockIndex 205), mark73, mark205, template335, [
       (EN.Certificate.SharedKeys.v28880, maskMove391), (EN.Certificate.SharedKeys.v31606,
       maskMove1142)]⟩,
     ⟨(blockIndex 73), (blockIndex 206), mark73, mark206, template335, [
       (EN.Certificate.SharedKeys.v28881, maskMove391), (EN.Certificate.SharedKeys.v31607,
       maskMove1142)]⟩,
     ⟨(blockIndex 73), (blockIndex 207), mark73, mark207, template336, [
       (EN.Certificate.SharedKeys.v29415, maskMove404), (EN.Certificate.SharedKeys.v31930,
       maskMove1151)]⟩,
     ⟨(blockIndex 73), (blockIndex 208), mark73, mark208, template336, [
       (EN.Certificate.SharedKeys.v29426, maskMove404), (EN.Certificate.SharedKeys.v31940,
       maskMove1150)]⟩,
     ⟨(blockIndex 73), (blockIndex 209), mark73, mark209, template336, [
       (EN.Certificate.SharedKeys.v29438, maskMove404), (EN.Certificate.SharedKeys.v31942,
       maskMove1151)]⟩,
     ⟨(blockIndex 73), (blockIndex 210), mark73, mark210, template336, [
       (EN.Certificate.SharedKeys.v29437, maskMove404), (EN.Certificate.SharedKeys.v31941,
       maskMove1151)]⟩,
     ⟨(blockIndex 73), (blockIndex 211), mark73, mark211, template336, [
       (EN.Certificate.SharedKeys.v29440, maskMove404), (EN.Certificate.SharedKeys.v31945,
       maskMove1151)]⟩,
     ⟨(blockIndex 73), (blockIndex 212), mark73, mark212, template336, [
       (EN.Certificate.SharedKeys.v29442, maskMove404), (EN.Certificate.SharedKeys.v31946,
       maskMove1151)]⟩,
     ⟨(blockIndex 73), (blockIndex 213), mark73, mark213, template336, [
       (EN.Certificate.SharedKeys.v29439, maskMove404), (EN.Certificate.SharedKeys.v31943,
       maskMove1151)]⟩,
     ⟨(blockIndex 73), (blockIndex 214), mark73, mark214, template336, [
       (EN.Certificate.SharedKeys.v29443, maskMove404), (EN.Certificate.SharedKeys.v31948,
       maskMove1151)]⟩,
     ⟨(blockIndex 73), (blockIndex 215), mark73, mark215, template336, [
       (EN.Certificate.SharedKeys.v29444, maskMove404), (EN.Certificate.SharedKeys.v31949,
       maskMove1151)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives13760
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives13792


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0010

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 73), (blockIndex 216), mark73, mark216, template337, [
      (EN.Certificate.SharedKeys.v29572, maskMove407), (EN.Certificate.SharedKeys.v31992,
      maskMove1155)]⟩,
     ⟨(blockIndex 73), (blockIndex 217), mark73, mark217, template337, [
       (EN.Certificate.SharedKeys.v29595, maskMove407), (EN.Certificate.SharedKeys.v32002,
       maskMove1154)]⟩,
     ⟨(blockIndex 73), (blockIndex 218), mark73, mark218, template337, [
       (EN.Certificate.SharedKeys.v29607, maskMove407), (EN.Certificate.SharedKeys.v32003,
       maskMove1157)]⟩,
     ⟨(blockIndex 73), (blockIndex 219), mark73, mark219, template337, [
       (EN.Certificate.SharedKeys.v29606, maskMove407), (EN.Certificate.SharedKeys.v32003,
       maskMove1155)]⟩,
     ⟨(blockIndex 73), (blockIndex 220), mark73, mark220, template337, [
       (EN.Certificate.SharedKeys.v29584, maskMove407), (EN.Certificate.SharedKeys.v31992,
       maskMove1157)]⟩,
     ⟨(blockIndex 73), (blockIndex 221), mark73, mark221, template337, [
       (EN.Certificate.SharedKeys.v29609, maskMove407), (EN.Certificate.SharedKeys.v32006,
       maskMove1155)]⟩,
     ⟨(blockIndex 73), (blockIndex 222), mark73, mark222, template337, [
       (EN.Certificate.SharedKeys.v29611, maskMove407), (EN.Certificate.SharedKeys.v32007,
       maskMove1155)]⟩,
     ⟨(blockIndex 73), (blockIndex 223), mark73, mark223, template337, [
       (EN.Certificate.SharedKeys.v29608, maskMove407), (EN.Certificate.SharedKeys.v32004,
       maskMove1155)]⟩,
     ⟨(blockIndex 73), (blockIndex 224), mark73, mark224, template337, [
       (EN.Certificate.SharedKeys.v29612, maskMove407), (EN.Certificate.SharedKeys.v32006,
       maskMove1157)]⟩,
     ⟨(blockIndex 73), (blockIndex 225), mark73, mark225, template337, [
       (EN.Certificate.SharedKeys.v29613, maskMove407), (EN.Certificate.SharedKeys.v32007,
       maskMove1157)]⟩,
     ⟨(blockIndex 73), (blockIndex 226), mark73, mark226, template338, [
       (EN.Certificate.SharedKeys.v32419, maskMove509), (EN.Certificate.SharedKeys.v33663,
       maskMove1253)]⟩,
     ⟨(blockIndex 73), (blockIndex 227), mark73, mark227, template338, [
       (EN.Certificate.SharedKeys.v32428, maskMove508), (EN.Certificate.SharedKeys.v33675,
       maskMove1253)]⟩,
     ⟨(blockIndex 73), (blockIndex 228), mark73, mark228, template338, [
       (EN.Certificate.SharedKeys.v32429, maskMove509), (EN.Certificate.SharedKeys.v33676,
       maskMove1253)]⟩,
     ⟨(blockIndex 73), (blockIndex 229), mark73, mark229, template338, [
       (EN.Certificate.SharedKeys.v32430, maskMove509), (EN.Certificate.SharedKeys.v33677,
       maskMove1253)]⟩,
     ⟨(blockIndex 73), (blockIndex 230), mark73, mark230, template338, [
       (EN.Certificate.SharedKeys.v32434, maskMove509), (EN.Certificate.SharedKeys.v33682,
       maskMove1253)]⟩,
     ⟨(blockIndex 73), (blockIndex 231), mark73, mark231, template338, [
       (EN.Certificate.SharedKeys.v32435, maskMove509), (EN.Certificate.SharedKeys.v33683,
       maskMove1253)]⟩,
     ⟨(blockIndex 73), (blockIndex 232), mark73, mark232, template338, [
       (EN.Certificate.SharedKeys.v32431, maskMove509), (EN.Certificate.SharedKeys.v33679,
       maskMove1253)]⟩,
     ⟨(blockIndex 73), (blockIndex 233), mark73, mark233, template338, [
       (EN.Certificate.SharedKeys.v32432, maskMove509), (EN.Certificate.SharedKeys.v33680,
       maskMove1253)]⟩,
     ⟨(blockIndex 73), (blockIndex 234), mark73, mark234, template339, [
       (EN.Certificate.SharedKeys.v32477, maskMove512), (EN.Certificate.SharedKeys.v33754,
       maskMove1255)]⟩,
     ⟨(blockIndex 73), (blockIndex 235), mark73, mark235, template339, [
       (EN.Certificate.SharedKeys.v32486, maskMove511), (EN.Certificate.SharedKeys.v33766,
       maskMove1255)]⟩,
     ⟨(blockIndex 73), (blockIndex 236), mark73, mark236, template339, [
       (EN.Certificate.SharedKeys.v32487, maskMove512), (EN.Certificate.SharedKeys.v33767,
       maskMove1255)]⟩,
     ⟨(blockIndex 73), (blockIndex 237), mark73, mark237, template339, [
       (EN.Certificate.SharedKeys.v32488, maskMove512), (EN.Certificate.SharedKeys.v33768,
       maskMove1255)]⟩,
     ⟨(blockIndex 73), (blockIndex 238), mark73, mark238, template339, [
       (EN.Certificate.SharedKeys.v32468, maskMove512), (EN.Certificate.SharedKeys.v33742,
       maskMove1255)]⟩,
     ⟨(blockIndex 73), (blockIndex 239), mark73, mark239, template339, [
       (EN.Certificate.SharedKeys.v32492, maskMove512), (EN.Certificate.SharedKeys.v33773,
       maskMove1255)]⟩,
     ⟨(blockIndex 73), (blockIndex 240), mark73, mark240, template339, [
       (EN.Certificate.SharedKeys.v32493, maskMove512), (EN.Certificate.SharedKeys.v33774,
       maskMove1255)]⟩,
     ⟨(blockIndex 73), (blockIndex 241), mark73, mark241, template339, [
       (EN.Certificate.SharedKeys.v32489, maskMove512), (EN.Certificate.SharedKeys.v33770,
       maskMove1255)]⟩,
     ⟨(blockIndex 73), (blockIndex 242), mark73, mark242, template339, [
       (EN.Certificate.SharedKeys.v32490, maskMove512), (EN.Certificate.SharedKeys.v33771,
       maskMove1255)]⟩,
     ⟨(blockIndex 73), (blockIndex 243), mark73, mark243, template340, [
       (EN.Certificate.SharedKeys.v32959, maskMove519), (EN.Certificate.SharedKeys.v34196,
       maskMove1262)]⟩,
     ⟨(blockIndex 73), (blockIndex 244), mark73, mark244, template340, [
       (EN.Certificate.SharedKeys.v32969, maskMove518), (EN.Certificate.SharedKeys.v34209,
       maskMove1262)]⟩,
     ⟨(blockIndex 73), (blockIndex 245), mark73, mark245, template340, [
       (EN.Certificate.SharedKeys.v32970, maskMove519), (EN.Certificate.SharedKeys.v34210,
       maskMove1262)]⟩,
     ⟨(blockIndex 73), (blockIndex 246), mark73, mark246, template340, [
       (EN.Certificate.SharedKeys.v32971, maskMove519), (EN.Certificate.SharedKeys.v34211,
       maskMove1262)]⟩,
     ⟨(blockIndex 73), (blockIndex 247), mark73, mark247, template340, [
       (EN.Certificate.SharedKeys.v32976, maskMove519), (EN.Certificate.SharedKeys.v34217,
       maskMove1262)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives13792
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives13824


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0010

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 73), (blockIndex 248), mark73, mark248, template340, [
      (EN.Certificate.SharedKeys.v32977, maskMove519), (EN.Certificate.SharedKeys.v34218,
      maskMove1262)]⟩,
     ⟨(blockIndex 73), (blockIndex 249), mark73, mark249, template340, [
       (EN.Certificate.SharedKeys.v32972, maskMove519), (EN.Certificate.SharedKeys.v34212,
       maskMove1262)]⟩,
     ⟨(blockIndex 73), (blockIndex 250), mark73, mark250, template340, [
       (EN.Certificate.SharedKeys.v32973, maskMove519), (EN.Certificate.SharedKeys.v34214,
       maskMove1262)]⟩,
     ⟨(blockIndex 73), (blockIndex 251), mark73, mark251, template340, [
       (EN.Certificate.SharedKeys.v32974, maskMove519), (EN.Certificate.SharedKeys.v34215,
       maskMove1262)]⟩,
     ⟨(blockIndex 73), (blockIndex 252), mark73, mark252, template341, [
       (EN.Certificate.SharedKeys.v33028, maskMove522), (EN.Certificate.SharedKeys.v34301,
       maskMove1265)]⟩,
     ⟨(blockIndex 73), (blockIndex 253), mark73, mark253, template341, [
       (EN.Certificate.SharedKeys.v33038, maskMove521), (EN.Certificate.SharedKeys.v34314,
       maskMove1265)]⟩,
     ⟨(blockIndex 73), (blockIndex 254), mark73, mark254, template341, [
       (EN.Certificate.SharedKeys.v33039, maskMove522), (EN.Certificate.SharedKeys.v34315,
       maskMove1265)]⟩,
     ⟨(blockIndex 73), (blockIndex 255), mark73, mark255, template341, [
       (EN.Certificate.SharedKeys.v33040, maskMove522), (EN.Certificate.SharedKeys.v34316,
       maskMove1265)]⟩,
     ⟨(blockIndex 73), (blockIndex 256), mark73, mark256, template341, [
       (EN.Certificate.SharedKeys.v33018, maskMove522), (EN.Certificate.SharedKeys.v34288,
       maskMove1265)]⟩,
     ⟨(blockIndex 73), (blockIndex 257), mark73, mark257, template341, [
       (EN.Certificate.SharedKeys.v33045, maskMove522), (EN.Certificate.SharedKeys.v34322,
       maskMove1265)]⟩,
     ⟨(blockIndex 73), (blockIndex 258), mark73, mark258, template341, [
       (EN.Certificate.SharedKeys.v33046, maskMove522), (EN.Certificate.SharedKeys.v34323,
       maskMove1265)]⟩,
     ⟨(blockIndex 73), (blockIndex 259), mark73, mark259, template341, [
       (EN.Certificate.SharedKeys.v33041, maskMove522), (EN.Certificate.SharedKeys.v34317,
       maskMove1265)]⟩,
     ⟨(blockIndex 73), (blockIndex 260), mark73, mark260, template341, [
       (EN.Certificate.SharedKeys.v33042, maskMove522), (EN.Certificate.SharedKeys.v34319,
       maskMove1265)]⟩,
     ⟨(blockIndex 73), (blockIndex 261), mark73, mark261, template341, [
       (EN.Certificate.SharedKeys.v33043, maskMove522), (EN.Certificate.SharedKeys.v34320,
       maskMove1265)]⟩,
     ⟨(blockIndex 73), (blockIndex 262), mark73, mark262, template342, [
       (EN.Certificate.SharedKeys.v33664, maskMove557), (EN.Certificate.SharedKeys.v34461,
       maskMove1326)]⟩,
     ⟨(blockIndex 73), (blockIndex 263), mark73, mark263, template342, [
       (EN.Certificate.SharedKeys.v33675, maskMove557), (EN.Certificate.SharedKeys.v34471,
       maskMove1325)]⟩,
     ⟨(blockIndex 73), (blockIndex 264), mark73, mark264, template342, [
       (EN.Certificate.SharedKeys.v33686, maskMove557), (EN.Certificate.SharedKeys.v34472,
       maskMove1326)]⟩,
     ⟨(blockIndex 73), (blockIndex 265), mark73, mark265, template342, [
       (EN.Certificate.SharedKeys.v33687, maskMove557), (EN.Certificate.SharedKeys.v34473,
       maskMove1326)]⟩,
     ⟨(blockIndex 73), (blockIndex 266), mark73, mark266, template342, [
       (EN.Certificate.SharedKeys.v33691, maskMove557), (EN.Certificate.SharedKeys.v34479,
       maskMove1326)]⟩,
     ⟨(blockIndex 73), (blockIndex 267), mark73, mark267, template342, [
       (EN.Certificate.SharedKeys.v33693, maskMove557), (EN.Certificate.SharedKeys.v34480,
       maskMove1326)]⟩,
     ⟨(blockIndex 73), (blockIndex 268), mark73, mark268, template342, [
       (EN.Certificate.SharedKeys.v33688, maskMove557), (EN.Certificate.SharedKeys.v34475,
       maskMove1326)]⟩,
     ⟨(blockIndex 73), (blockIndex 269), mark73, mark269, template342, [
       (EN.Certificate.SharedKeys.v33689, maskMove557), (EN.Certificate.SharedKeys.v34476,
       maskMove1326)]⟩,
     ⟨(blockIndex 73), (blockIndex 270), mark73, mark270, template342, [
       (EN.Certificate.SharedKeys.v33690, maskMove557), (EN.Certificate.SharedKeys.v34477,
       maskMove1326)]⟩,
     ⟨(blockIndex 73), (blockIndex 271), mark73, mark271, template343, [
       (EN.Certificate.SharedKeys.v33755, maskMove559), (EN.Certificate.SharedKeys.v34533,
       maskMove1329)]⟩,
     ⟨(blockIndex 73), (blockIndex 272), mark73, mark272, template343, [
       (EN.Certificate.SharedKeys.v33766, maskMove559), (EN.Certificate.SharedKeys.v34543,
       maskMove1328)]⟩,
     ⟨(blockIndex 73), (blockIndex 273), mark73, mark273, template343, [
       (EN.Certificate.SharedKeys.v33777, maskMove559), (EN.Certificate.SharedKeys.v34544,
       maskMove1329)]⟩,
     ⟨(blockIndex 73), (blockIndex 274), mark73, mark274, template343, [
       (EN.Certificate.SharedKeys.v33778, maskMove559), (EN.Certificate.SharedKeys.v34545,
       maskMove1329)]⟩,
     ⟨(blockIndex 73), (blockIndex 275), mark73, mark275, template343, [
       (EN.Certificate.SharedKeys.v33743, maskMove559), (EN.Certificate.SharedKeys.v34523,
       maskMove1329)]⟩,
     ⟨(blockIndex 73), (blockIndex 276), mark73, mark276, template343, [
       (EN.Certificate.SharedKeys.v33782, maskMove559), (EN.Certificate.SharedKeys.v34551,
       maskMove1329)]⟩,
     ⟨(blockIndex 73), (blockIndex 277), mark73, mark277, template343, [
       (EN.Certificate.SharedKeys.v33784, maskMove559), (EN.Certificate.SharedKeys.v34552,
       maskMove1329)]⟩,
     ⟨(blockIndex 73), (blockIndex 278), mark73, mark278, template343, [
       (EN.Certificate.SharedKeys.v33779, maskMove559), (EN.Certificate.SharedKeys.v34547,
       maskMove1329)]⟩,
     ⟨(blockIndex 73), (blockIndex 279), mark73, mark279, template343, [
       (EN.Certificate.SharedKeys.v33780, maskMove559), (EN.Certificate.SharedKeys.v34548,
       maskMove1329)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives13824
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives13856


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0010

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 73), (blockIndex 280), mark73, mark280, template343, [
      (EN.Certificate.SharedKeys.v33781, maskMove559), (EN.Certificate.SharedKeys.v34549,
      maskMove1329)]⟩,
     ⟨(blockIndex 73), (blockIndex 281), mark73, mark281, template344, [
       (EN.Certificate.SharedKeys.v34197, maskMove568), (EN.Certificate.SharedKeys.v34594,
       maskMove1342)]⟩,
     ⟨(blockIndex 73), (blockIndex 282), mark73, mark282, template344, [
       (EN.Certificate.SharedKeys.v34209, maskMove568), (EN.Certificate.SharedKeys.v34605,
       maskMove1341)]⟩,
     ⟨(blockIndex 73), (blockIndex 283), mark73, mark283, template344, [
       (EN.Certificate.SharedKeys.v34221, maskMove568), (EN.Certificate.SharedKeys.v34606,
       maskMove1342)]⟩,
     ⟨(blockIndex 73), (blockIndex 284), mark73, mark284, template344, [
       (EN.Certificate.SharedKeys.v34222, maskMove568), (EN.Certificate.SharedKeys.v34607,
       maskMove1342)]⟩,
     ⟨(blockIndex 73), (blockIndex 285), mark73, mark285, template344, [
       (EN.Certificate.SharedKeys.v34227, maskMove568), (EN.Certificate.SharedKeys.v34613,
       maskMove1342)]⟩,
     ⟨(blockIndex 73), (blockIndex 286), mark73, mark286, template344, [
       (EN.Certificate.SharedKeys.v34229, maskMove568), (EN.Certificate.SharedKeys.v34614,
       maskMove1342)]⟩,
     ⟨(blockIndex 73), (blockIndex 287), mark73, mark287, template344, [
       (EN.Certificate.SharedKeys.v34223, maskMove568), (EN.Certificate.SharedKeys.v34598,
       maskMove1344)]⟩,
     ⟨(blockIndex 73), (blockIndex 288), mark73, mark288, template344, [
       (EN.Certificate.SharedKeys.v34224, maskMove568), (EN.Certificate.SharedKeys.v34609,
       maskMove1342)]⟩,
     ⟨(blockIndex 73), (blockIndex 289), mark73, mark289, template344, [
       (EN.Certificate.SharedKeys.v34225, maskMove568), (EN.Certificate.SharedKeys.v34610,
       maskMove1342)]⟩,
     ⟨(blockIndex 73), (blockIndex 290), mark73, mark290, template344, [
       (EN.Certificate.SharedKeys.v34226, maskMove568), (EN.Certificate.SharedKeys.v34611,
       maskMove1342)]⟩,
     ⟨(blockIndex 73), (blockIndex 291), mark73, mark291, template345, [
       (EN.Certificate.SharedKeys.v34302, maskMove571), (EN.Certificate.SharedKeys.v34644,
       maskMove1347)]⟩,
     ⟨(blockIndex 73), (blockIndex 292), mark73, mark292, template345, [
       (EN.Certificate.SharedKeys.v34314, maskMove571), (EN.Certificate.SharedKeys.v34655,
       maskMove1346)]⟩,
     ⟨(blockIndex 73), (blockIndex 293), mark73, mark293, template345, [
       (EN.Certificate.SharedKeys.v34326, maskMove571), (EN.Certificate.SharedKeys.v34656,
       maskMove1347)]⟩,
     ⟨(blockIndex 73), (blockIndex 294), mark73, mark294, template345, [
       (EN.Certificate.SharedKeys.v34327, maskMove571), (EN.Certificate.SharedKeys.v34657,
       maskMove1347)]⟩,
     ⟨(blockIndex 73), (blockIndex 295), mark73, mark295, template345, [
       (EN.Certificate.SharedKeys.v34289, maskMove571), (EN.Certificate.SharedKeys.v34637,
       maskMove1347)]⟩,
     ⟨(blockIndex 73), (blockIndex 296), mark73, mark296, template345, [
       (EN.Certificate.SharedKeys.v34332, maskMove571), (EN.Certificate.SharedKeys.v34663,
       maskMove1347)]⟩,
     ⟨(blockIndex 73), (blockIndex 297), mark73, mark297, template345, [
       (EN.Certificate.SharedKeys.v34334, maskMove571), (EN.Certificate.SharedKeys.v34664,
       maskMove1347)]⟩,
     ⟨(blockIndex 73), (blockIndex 298), mark73, mark298, template345, [
       (EN.Certificate.SharedKeys.v34328, maskMove571), (EN.Certificate.SharedKeys.v34648,
       maskMove1349)]⟩,
     ⟨(blockIndex 73), (blockIndex 299), mark73, mark299, template345, [
       (EN.Certificate.SharedKeys.v34329, maskMove571), (EN.Certificate.SharedKeys.v34659,
       maskMove1347)]⟩,
     ⟨(blockIndex 73), (blockIndex 300), mark73, mark300, template345, [
       (EN.Certificate.SharedKeys.v34330, maskMove571), (EN.Certificate.SharedKeys.v34660,
       maskMove1347)]⟩,
     ⟨(blockIndex 73), (blockIndex 301), mark73, mark301, template345, [
       (EN.Certificate.SharedKeys.v34331, maskMove571), (EN.Certificate.SharedKeys.v34661,
       maskMove1347)]⟩,
     ⟨(blockIndex 74), (blockIndex 74), mark74, mark74, template323, [
       (EN.Certificate.SharedKeys.v19882, maskMove154), (EN.Certificate.SharedKeys.v23473,
       maskMove898)]⟩,
     ⟨(blockIndex 74), (blockIndex 75), mark74, mark75, template323, [
       (EN.Certificate.SharedKeys.v19884, maskMove154), (EN.Certificate.SharedKeys.v23475,
       maskMove898)]⟩,
     ⟨(blockIndex 74), (blockIndex 76), mark74, mark76, template323, [
       (EN.Certificate.SharedKeys.v19883, maskMove155), (EN.Certificate.SharedKeys.v23474,
       maskMove899)]⟩,
     ⟨(blockIndex 74), (blockIndex 77), mark74, mark77, template323, [
       (EN.Certificate.SharedKeys.v19885, maskMove155), (EN.Certificate.SharedKeys.v23476,
       maskMove899)]⟩,
     ⟨(blockIndex 74), (blockIndex 112), mark74, mark112, template324, [
       (EN.Certificate.SharedKeys.v24448, maskMove190), (EN.Certificate.SharedKeys.v27281,
       maskMove939)]⟩,
     ⟨(blockIndex 74), (blockIndex 113), mark74, mark113, template324, [
       (EN.Certificate.SharedKeys.v24449, maskMove192), (EN.Certificate.SharedKeys.v27282,
       maskMove940)]⟩,
     ⟨(blockIndex 74), (blockIndex 114), mark74, mark114, template324, [
       (EN.Certificate.SharedKeys.v24449, maskMove191), (EN.Certificate.SharedKeys.v27276,
       maskMove939)]⟩,
     ⟨(blockIndex 74), (blockIndex 115), mark74, mark115, template324, [
       (EN.Certificate.SharedKeys.v24452, maskMove190), (EN.Certificate.SharedKeys.v27284,
       maskMove939)]⟩,
     ⟨(blockIndex 74), (blockIndex 116), mark74, mark116, template325, [
       (EN.Certificate.SharedKeys.v26231, maskMove241), (EN.Certificate.SharedKeys.v30663,
       maskMove986)]⟩,
     ⟨(blockIndex 74), (blockIndex 117), mark74, mark117, template325, [
       (EN.Certificate.SharedKeys.v26221, maskMove241), (EN.Certificate.SharedKeys.v30672,
       maskMove986)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives13856
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives13888


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0010

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 74), (blockIndex 118), mark74, mark118, template325, [
      (EN.Certificate.SharedKeys.v26240, maskMove241), (EN.Certificate.SharedKeys.v30681,
      maskMove986)]⟩,
     ⟨(blockIndex 74), (blockIndex 119), mark74, mark119, template325, [
       (EN.Certificate.SharedKeys.v26255, maskMove241), (EN.Certificate.SharedKeys.v30687,
       maskMove986)]⟩,
     ⟨(blockIndex 74), (blockIndex 120), mark74, mark120, template325, [
       (EN.Certificate.SharedKeys.v26261, maskMove241), (EN.Certificate.SharedKeys.v30692,
       maskMove986)]⟩,
     ⟨(blockIndex 74), (blockIndex 121), mark74, mark121, template325, [
       (EN.Certificate.SharedKeys.v26264, maskMove241), (EN.Certificate.SharedKeys.v30694,
       maskMove986)]⟩,
     ⟨(blockIndex 74), (blockIndex 122), mark74, mark122, template325, [
       (EN.Certificate.SharedKeys.v26262, maskMove241), (EN.Certificate.SharedKeys.v30695,
       maskMove986)]⟩,
     ⟨(blockIndex 74), (blockIndex 123), mark74, mark123, template325, [
       (EN.Certificate.SharedKeys.v26266, maskMove241), (EN.Certificate.SharedKeys.v30697,
       maskMove986)]⟩,
     ⟨(blockIndex 74), (blockIndex 124), mark74, mark124, template326, [
       (EN.Certificate.SharedKeys.v26388, maskMove244), (EN.Certificate.SharedKeys.v30715,
       maskMove990)]⟩,
     ⟨(blockIndex 74), (blockIndex 125), mark74, mark125, template326, [
       (EN.Certificate.SharedKeys.v26388, maskMove245), (EN.Certificate.SharedKeys.v30724,
       maskMove990)]⟩,
     ⟨(blockIndex 74), (blockIndex 126), mark74, mark126, template326, [
       (EN.Certificate.SharedKeys.v26398, maskMove245), (EN.Certificate.SharedKeys.v30730,
       maskMove990)]⟩,
     ⟨(blockIndex 74), (blockIndex 127), mark74, mark127, template326, [
       (EN.Certificate.SharedKeys.v26411, maskMove244), (EN.Certificate.SharedKeys.v30734,
       maskMove990)]⟩,
     ⟨(blockIndex 74), (blockIndex 128), mark74, mark128, template326, [
       (EN.Certificate.SharedKeys.v26398, maskMove244), (EN.Certificate.SharedKeys.v30717,
       maskMove992)]⟩,
     ⟨(blockIndex 74), (blockIndex 129), mark74, mark129, template326, [
       (EN.Certificate.SharedKeys.v26415, maskMove244), (EN.Certificate.SharedKeys.v30737,
       maskMove990)]⟩,
     ⟨(blockIndex 74), (blockIndex 130), mark74, mark130, template326, [
       (EN.Certificate.SharedKeys.v26416, maskMove244), (EN.Certificate.SharedKeys.v30739,
       maskMove990)]⟩,
     ⟨(blockIndex 74), (blockIndex 131), mark74, mark131, template326, [
       (EN.Certificate.SharedKeys.v26416, maskMove245), (EN.Certificate.SharedKeys.v30740,
       maskMove990)]⟩,
     ⟨(blockIndex 74), (blockIndex 132), mark74, mark132, template326, [
       (EN.Certificate.SharedKeys.v26418, maskMove244), (EN.Certificate.SharedKeys.v30742,
       maskMove990)]⟩,
     ⟨(blockIndex 74), (blockIndex 133), mark74, mark133, template327, [
       (EN.Certificate.SharedKeys.v27123, maskMove254), (EN.Certificate.SharedKeys.v31190,
       maskMove1001)]⟩,
     ⟨(blockIndex 74), (blockIndex 134), mark74, mark134, template327, [
       (EN.Certificate.SharedKeys.v27134, maskMove254), (EN.Certificate.SharedKeys.v31200,
       maskMove1001)]⟩,
     ⟨(blockIndex 74), (blockIndex 135), mark74, mark135, template327, [
       (EN.Certificate.SharedKeys.v27144, maskMove254), (EN.Certificate.SharedKeys.v31210,
       maskMove1001)]⟩,
     ⟨(blockIndex 74), (blockIndex 136), mark74, mark136, template327, [
       (EN.Certificate.SharedKeys.v27161, maskMove254), (EN.Certificate.SharedKeys.v31217,
       maskMove1001)]⟩,
     ⟨(blockIndex 74), (blockIndex 137), mark74, mark137, template327, [
       (EN.Certificate.SharedKeys.v27168, maskMove254), (EN.Certificate.SharedKeys.v31228,
       maskMove1001)]⟩,
     ⟨(blockIndex 74), (blockIndex 138), mark74, mark138, template327, [
       (EN.Certificate.SharedKeys.v27170, maskMove254), (EN.Certificate.SharedKeys.v31230,
       maskMove1001)]⟩,
     ⟨(blockIndex 74), (blockIndex 139), mark74, mark139, template327, [
       (EN.Certificate.SharedKeys.v27169, maskMove254), (EN.Certificate.SharedKeys.v31223,
       maskMove1001)]⟩,
     ⟨(blockIndex 74), (blockIndex 140), mark74, mark140, template327, [
       (EN.Certificate.SharedKeys.v27172, maskMove254), (EN.Certificate.SharedKeys.v31231,
       maskMove1001)]⟩,
     ⟨(blockIndex 74), (blockIndex 141), mark74, mark141, template327, [
       (EN.Certificate.SharedKeys.v27174, maskMove254), (EN.Certificate.SharedKeys.v31233,
       maskMove1001)]⟩,
     ⟨(blockIndex 74), (blockIndex 142), mark74, mark142, template328, [
       (EN.Certificate.SharedKeys.v27243, maskMove256), (EN.Certificate.SharedKeys.v31252,
       maskMove1005)]⟩,
     ⟨(blockIndex 74), (blockIndex 143), mark74, mark143, template328, [
       (EN.Certificate.SharedKeys.v27252, maskMove256), (EN.Certificate.SharedKeys.v31262,
       maskMove1005)]⟩,
     ⟨(blockIndex 74), (blockIndex 144), mark74, mark144, template328, [
       (EN.Certificate.SharedKeys.v27262, maskMove256), (EN.Certificate.SharedKeys.v31269,
       maskMove1005)]⟩,
     ⟨(blockIndex 74), (blockIndex 145), mark74, mark145, template328, [
       (EN.Certificate.SharedKeys.v27270, maskMove256), (EN.Certificate.SharedKeys.v31274,
       maskMove1005)]⟩,
     ⟨(blockIndex 74), (blockIndex 146), mark74, mark146, template328, [
       (EN.Certificate.SharedKeys.v27253, maskMove257), (EN.Certificate.SharedKeys.v31254,
       maskMove1007)]⟩,
     ⟨(blockIndex 74), (blockIndex 147), mark74, mark147, template328, [
       (EN.Certificate.SharedKeys.v27274, maskMove256), (EN.Certificate.SharedKeys.v31281,
       maskMove1005)]⟩,
     ⟨(blockIndex 74), (blockIndex 148), mark74, mark148, template328, [
       (EN.Certificate.SharedKeys.v27276, maskMove256), (EN.Certificate.SharedKeys.v31283,
       maskMove1005)]⟩,
     ⟨(blockIndex 74), (blockIndex 149), mark74, mark149, template328, [
       (EN.Certificate.SharedKeys.v27275, maskMove256), (EN.Certificate.SharedKeys.v31278,
       maskMove1005)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives13888
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives13920


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0010

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 74), (blockIndex 150), mark74, mark150, template328, [
      (EN.Certificate.SharedKeys.v27278, maskMove256), (EN.Certificate.SharedKeys.v31284,
      maskMove1005)]⟩,
     ⟨(blockIndex 74), (blockIndex 151), mark74, mark151, template328, [
       (EN.Certificate.SharedKeys.v27280, maskMove256), (EN.Certificate.SharedKeys.v31286,
       maskMove1005)]⟩,
     ⟨(blockIndex 74), (blockIndex 152), mark74, mark152, template329, [
       (EN.Certificate.SharedKeys.v06837, maskMove20)]⟩,
     ⟨(blockIndex 74), (blockIndex 153), mark74, mark153, template330, [
       (EN.Certificate.SharedKeys.v25090, maskMove340), (EN.Certificate.SharedKeys.v28715,
       maskMove1086)]⟩,
     ⟨(blockIndex 74), (blockIndex 154), mark74, mark154, template329, [
       (EN.Certificate.SharedKeys.v06883, maskMove20)]⟩,
     ⟨(blockIndex 74), (blockIndex 155), mark74, mark155, template330, [
       (EN.Certificate.SharedKeys.v25104, maskMove340), (EN.Certificate.SharedKeys.v28734,
       maskMove1086)]⟩,
     ⟨(blockIndex 74), (blockIndex 156), mark74, mark156, template329, [
       (EN.Certificate.SharedKeys.v06923, maskMove20)]⟩,
     ⟨(blockIndex 74), (blockIndex 157), mark74, mark157, template330, [
       (EN.Certificate.SharedKeys.v25110, maskMove340), (EN.Certificate.SharedKeys.v28749,
       maskMove1086)]⟩,
     ⟨(blockIndex 74), (blockIndex 158), mark74, mark158, template329, [
       (EN.Certificate.SharedKeys.v06948, maskMove20)]⟩,
     ⟨(blockIndex 74), (blockIndex 159), mark74, mark159, template330, [
       (EN.Certificate.SharedKeys.v25097, maskMove340), (EN.Certificate.SharedKeys.v28742,
       maskMove1086)]⟩,
     ⟨(blockIndex 74), (blockIndex 160), mark74, mark160, template329, [
       (EN.Certificate.SharedKeys.v06967, maskMove20)]⟩,
     ⟨(blockIndex 74), (blockIndex 161), mark74, mark161, template330, [
       (EN.Certificate.SharedKeys.v25114, maskMove340), (EN.Certificate.SharedKeys.v28760,
       maskMove1086)]⟩,
     ⟨(blockIndex 74), (blockIndex 162), mark74, mark162, template329, [
       (EN.Certificate.SharedKeys.v06980, maskMove20)]⟩,
     ⟨(blockIndex 74), (blockIndex 163), mark74, mark163, template330, [
       (EN.Certificate.SharedKeys.v25116, maskMove340), (EN.Certificate.SharedKeys.v28761,
       maskMove1086)]⟩,
     ⟨(blockIndex 74), (blockIndex 164), mark74, mark164, template330, [
       (EN.Certificate.SharedKeys.v25117, maskMove340), (EN.Certificate.SharedKeys.v28763,
       maskMove1086)]⟩,
     ⟨(blockIndex 74), (blockIndex 165), mark74, mark165, template331, [
       (EN.Certificate.SharedKeys.v25274, maskMove344), (EN.Certificate.SharedKeys.v28848,
       maskMove1088)]⟩,
     ⟨(blockIndex 74), (blockIndex 166), mark74, mark166, template331, [
       (EN.Certificate.SharedKeys.v25289, maskMove344), (EN.Certificate.SharedKeys.v28878,
       maskMove1088)]⟩,
     ⟨(blockIndex 74), (blockIndex 167), mark74, mark167, template331, [
       (EN.Certificate.SharedKeys.v25295, maskMove344), (EN.Certificate.SharedKeys.v28893,
       maskMove1088)]⟩,
     ⟨(blockIndex 74), (blockIndex 168), mark74, mark168, template331, [
       (EN.Certificate.SharedKeys.v25282, maskMove344), (EN.Certificate.SharedKeys.v28886,
       maskMove1088)]⟩,
     ⟨(blockIndex 74), (blockIndex 169), mark74, mark169, template331, [
       (EN.Certificate.SharedKeys.v25282, maskMove345), (EN.Certificate.SharedKeys.v28859,
       maskMove1088)]⟩,
     ⟨(blockIndex 74), (blockIndex 170), mark74, mark170, template331, [
       (EN.Certificate.SharedKeys.v25299, maskMove344), (EN.Certificate.SharedKeys.v28904,
       maskMove1088)]⟩,
     ⟨(blockIndex 74), (blockIndex 171), mark74, mark171, template331, [
       (EN.Certificate.SharedKeys.v25301, maskMove344), (EN.Certificate.SharedKeys.v28905,
       maskMove1088)]⟩,
     ⟨(blockIndex 74), (blockIndex 172), mark74, mark172, template331, [
       (EN.Certificate.SharedKeys.v25302, maskMove344), (EN.Certificate.SharedKeys.v28907,
       maskMove1088)]⟩,
     ⟨(blockIndex 74), (blockIndex 173), mark74, mark173, template332, [
       (EN.Certificate.SharedKeys.v25452, maskMove357), (EN.Certificate.SharedKeys.v29420,
       maskMove1095)]⟩,
     ⟨(blockIndex 74), (blockIndex 174), mark74, mark174, template332, [
       (EN.Certificate.SharedKeys.v25462, maskMove355), (EN.Certificate.SharedKeys.v29441,
       maskMove1095)]⟩,
     ⟨(blockIndex 74), (blockIndex 175), mark74, mark175, template332, [
       (EN.Certificate.SharedKeys.v25464, maskMove357), (EN.Certificate.SharedKeys.v29458,
       maskMove1095)]⟩,
     ⟨(blockIndex 74), (blockIndex 176), mark74, mark176, template332, [
       (EN.Certificate.SharedKeys.v25461, maskMove357), (EN.Certificate.SharedKeys.v29450,
       maskMove1095)]⟩,
     ⟨(blockIndex 74), (blockIndex 177), mark74, mark177, template332, [
       (EN.Certificate.SharedKeys.v25457, maskMove357), (EN.Certificate.SharedKeys.v29476,
       maskMove1095)]⟩,
     ⟨(blockIndex 74), (blockIndex 178), mark74, mark178, template332, [
       (EN.Certificate.SharedKeys.v25460, maskMove357), (EN.Certificate.SharedKeys.v29477,
       maskMove1095)]⟩,
     ⟨(blockIndex 74), (blockIndex 179), mark74, mark179, template332, [
       (EN.Certificate.SharedKeys.v25459, maskMove357), (EN.Certificate.SharedKeys.v29465,
       maskMove1095)]⟩,
     ⟨(blockIndex 74), (blockIndex 180), mark74, mark180, template332, [
       (EN.Certificate.SharedKeys.v25465, maskMove357), (EN.Certificate.SharedKeys.v29479,
       maskMove1095)]⟩,
     ⟨(blockIndex 74), (blockIndex 181), mark74, mark181, template333, [
       (EN.Certificate.SharedKeys.v25534, maskMove361), (EN.Certificate.SharedKeys.v29577,
       maskMove1097)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives13920
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives13952


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0010

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 74), (blockIndex 182), mark74, mark182, template333, [
      (EN.Certificate.SharedKeys.v25552, maskMove361), (EN.Certificate.SharedKeys.v29610,
      maskMove1097)]⟩,
     ⟨(blockIndex 74), (blockIndex 183), mark74, mark183, template333, [
       (EN.Certificate.SharedKeys.v25566, maskMove361), (EN.Certificate.SharedKeys.v29627,
       maskMove1097)]⟩,
     ⟨(blockIndex 74), (blockIndex 184), mark74, mark184, template333, [
       (EN.Certificate.SharedKeys.v25560, maskMove361), (EN.Certificate.SharedKeys.v29619,
       maskMove1097)]⟩,
     ⟨(blockIndex 74), (blockIndex 185), mark74, mark185, template333, [
       (EN.Certificate.SharedKeys.v25543, maskMove361), (EN.Certificate.SharedKeys.v29589,
       maskMove1097)]⟩,
     ⟨(blockIndex 74), (blockIndex 186), mark74, mark186, template333, [
       (EN.Certificate.SharedKeys.v25575, maskMove361), (EN.Certificate.SharedKeys.v29645,
       maskMove1097)]⟩,
     ⟨(blockIndex 74), (blockIndex 187), mark74, mark187, template333, [
       (EN.Certificate.SharedKeys.v25577, maskMove361), (EN.Certificate.SharedKeys.v29646,
       maskMove1097)]⟩,
     ⟨(blockIndex 74), (blockIndex 188), mark74, mark188, template333, [
       (EN.Certificate.SharedKeys.v25571, maskMove361), (EN.Certificate.SharedKeys.v29634,
       maskMove1097)]⟩,
     ⟨(blockIndex 74), (blockIndex 189), mark74, mark189, template333, [
       (EN.Certificate.SharedKeys.v25578, maskMove361), (EN.Certificate.SharedKeys.v29648,
       maskMove1097)]⟩,
     ⟨(blockIndex 74), (blockIndex 190), mark74, mark190, template334, [
       (EN.Certificate.SharedKeys.v28714, maskMove389), (EN.Certificate.SharedKeys.v31545,
       maskMove1135)]⟩,
     ⟨(blockIndex 74), (blockIndex 191), mark74, mark191, template334, [
       (EN.Certificate.SharedKeys.v28724, maskMove389), (EN.Certificate.SharedKeys.v31554,
       maskMove1135)]⟩,
     ⟨(blockIndex 74), (blockIndex 192), mark74, mark192, template334, [
       (EN.Certificate.SharedKeys.v28748, maskMove389), (EN.Certificate.SharedKeys.v31569,
       maskMove1135)]⟩,
     ⟨(blockIndex 74), (blockIndex 193), mark74, mark193, template334, [
       (EN.Certificate.SharedKeys.v28741, maskMove389), (EN.Certificate.SharedKeys.v31563,
       maskMove1135)]⟩,
     ⟨(blockIndex 74), (blockIndex 194), mark74, mark194, template334, [
       (EN.Certificate.SharedKeys.v28754, maskMove389), (EN.Certificate.SharedKeys.v31574,
       maskMove1135)]⟩,
     ⟨(blockIndex 74), (blockIndex 195), mark74, mark195, template334, [
       (EN.Certificate.SharedKeys.v28756, maskMove389), (EN.Certificate.SharedKeys.v31576,
       maskMove1135)]⟩,
     ⟨(blockIndex 74), (blockIndex 196), mark74, mark196, template334, [
       (EN.Certificate.SharedKeys.v28757, maskMove389), (EN.Certificate.SharedKeys.v31577,
       maskMove1135)]⟩,
     ⟨(blockIndex 74), (blockIndex 197), mark74, mark197, template334, [
       (EN.Certificate.SharedKeys.v28758, maskMove389), (EN.Certificate.SharedKeys.v31579,
       maskMove1135)]⟩,
     ⟨(blockIndex 74), (blockIndex 198), mark74, mark198, template335, [
       (EN.Certificate.SharedKeys.v28847, maskMove391), (EN.Certificate.SharedKeys.v31597,
       maskMove1139)]⟩,
     ⟨(blockIndex 74), (blockIndex 199), mark74, mark199, template335, [
       (EN.Certificate.SharedKeys.v28868, maskMove391), (EN.Certificate.SharedKeys.v31605,
       maskMove1139)]⟩,
     ⟨(blockIndex 74), (blockIndex 200), mark74, mark200, template335, [
       (EN.Certificate.SharedKeys.v28892, maskMove391), (EN.Certificate.SharedKeys.v31613,
       maskMove1141)]⟩,
     ⟨(blockIndex 74), (blockIndex 201), mark74, mark201, template335, [
       (EN.Certificate.SharedKeys.v28885, maskMove391), (EN.Certificate.SharedKeys.v31611,
       maskMove1139)]⟩,
     ⟨(blockIndex 74), (blockIndex 202), mark74, mark202, template335, [
       (EN.Certificate.SharedKeys.v28858, maskMove391), (EN.Certificate.SharedKeys.v31599,
       maskMove1141)]⟩,
     ⟨(blockIndex 74), (blockIndex 203), mark74, mark203, template335, [
       (EN.Certificate.SharedKeys.v28898, maskMove391), (EN.Certificate.SharedKeys.v31616,
       maskMove1139)]⟩,
     ⟨(blockIndex 74), (blockIndex 204), mark74, mark204, template335, [
       (EN.Certificate.SharedKeys.v28900, maskMove391), (EN.Certificate.SharedKeys.v31618,
       maskMove1139)]⟩,
     ⟨(blockIndex 74), (blockIndex 205), mark74, mark205, template335, [
       (EN.Certificate.SharedKeys.v28901, maskMove391), (EN.Certificate.SharedKeys.v31619,
       maskMove1139)]⟩,
     ⟨(blockIndex 74), (blockIndex 206), mark74, mark206, template335, [
       (EN.Certificate.SharedKeys.v28902, maskMove391), (EN.Certificate.SharedKeys.v31621,
       maskMove1139)]⟩,
     ⟨(blockIndex 74), (blockIndex 207), mark74, mark207, template336, [
       (EN.Certificate.SharedKeys.v29419, maskMove404), (EN.Certificate.SharedKeys.v31934,
       maskMove1150)]⟩,
     ⟨(blockIndex 74), (blockIndex 208), mark74, mark208, template336, [
       (EN.Certificate.SharedKeys.v29430, maskMove404), (EN.Certificate.SharedKeys.v31944,
       maskMove1150)]⟩,
     ⟨(blockIndex 74), (blockIndex 209), mark74, mark209, template336, [
       (EN.Certificate.SharedKeys.v29457, maskMove404), (EN.Certificate.SharedKeys.v31961,
       maskMove1150)]⟩,
     ⟨(blockIndex 74), (blockIndex 210), mark74, mark210, template336, [
       (EN.Certificate.SharedKeys.v29449, maskMove404), (EN.Certificate.SharedKeys.v31954,
       maskMove1150)]⟩,
     ⟨(blockIndex 74), (blockIndex 211), mark74, mark211, template336, [
       (EN.Certificate.SharedKeys.v29470, maskMove404), (EN.Certificate.SharedKeys.v31972,
       maskMove1150)]⟩,
     ⟨(blockIndex 74), (blockIndex 212), mark74, mark212, template336, [
       (EN.Certificate.SharedKeys.v29472, maskMove404), (EN.Certificate.SharedKeys.v31974,
       maskMove1150)]⟩,
     ⟨(blockIndex 74), (blockIndex 213), mark74, mark213, template336, [
       (EN.Certificate.SharedKeys.v29464, maskMove404), (EN.Certificate.SharedKeys.v31967,
       maskMove1150)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives13952
end
end
end
end

/- ENReplay.Batches.ProofsBlock332.B0021 -/
section
section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives13984


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0010

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 74), (blockIndex 214), mark74, mark214, template336, [
      (EN.Certificate.SharedKeys.v29473, maskMove404), (EN.Certificate.SharedKeys.v31975,
      maskMove1150)]⟩,
     ⟨(blockIndex 74), (blockIndex 215), mark74, mark215, template336, [
       (EN.Certificate.SharedKeys.v29474, maskMove404), (EN.Certificate.SharedKeys.v31977,
       maskMove1150)]⟩,
     ⟨(blockIndex 74), (blockIndex 216), mark74, mark216, template337, [
       (EN.Certificate.SharedKeys.v29576, maskMove407), (EN.Certificate.SharedKeys.v31996,
       maskMove1154)]⟩,
     ⟨(blockIndex 74), (blockIndex 217), mark74, mark217, template337, [
       (EN.Certificate.SharedKeys.v29599, maskMove407), (EN.Certificate.SharedKeys.v32005,
       maskMove1154)]⟩,
     ⟨(blockIndex 74), (blockIndex 218), mark74, mark218, template337, [
       (EN.Certificate.SharedKeys.v29626, maskMove407), (EN.Certificate.SharedKeys.v32014,
       maskMove1156)]⟩,
     ⟨(blockIndex 74), (blockIndex 219), mark74, mark219, template337, [
       (EN.Certificate.SharedKeys.v29618, maskMove407), (EN.Certificate.SharedKeys.v32012,
       maskMove1154)]⟩,
     ⟨(blockIndex 74), (blockIndex 220), mark74, mark220, template337, [
       (EN.Certificate.SharedKeys.v29588, maskMove407), (EN.Certificate.SharedKeys.v31998,
       maskMove1156)]⟩,
     ⟨(blockIndex 74), (blockIndex 221), mark74, mark221, template337, [
       (EN.Certificate.SharedKeys.v29639, maskMove407), (EN.Certificate.SharedKeys.v32021,
       maskMove1154)]⟩,
     ⟨(blockIndex 74), (blockIndex 222), mark74, mark222, template337, [
       (EN.Certificate.SharedKeys.v29641, maskMove407), (EN.Certificate.SharedKeys.v32023,
       maskMove1154)]⟩,
     ⟨(blockIndex 74), (blockIndex 223), mark74, mark223, template337, [
       (EN.Certificate.SharedKeys.v29633, maskMove407), (EN.Certificate.SharedKeys.v32018,
       maskMove1154)]⟩,
     ⟨(blockIndex 74), (blockIndex 224), mark74, mark224, template337, [
       (EN.Certificate.SharedKeys.v29642, maskMove407), (EN.Certificate.SharedKeys.v32024,
       maskMove1154)]⟩,
     ⟨(blockIndex 74), (blockIndex 225), mark74, mark225, template337, [
       (EN.Certificate.SharedKeys.v29643, maskMove407), (EN.Certificate.SharedKeys.v32026,
       maskMove1154)]⟩,
     ⟨(blockIndex 74), (blockIndex 226), mark74, mark226, template338, [
       (EN.Certificate.SharedKeys.v32424, maskMove508), (EN.Certificate.SharedKeys.v33671,
       maskMove1253)]⟩,
     ⟨(blockIndex 74), (blockIndex 227), mark74, mark227, template338, [
       (EN.Certificate.SharedKeys.v32433, maskMove508), (EN.Certificate.SharedKeys.v33692,
       maskMove1253)]⟩,
     ⟨(blockIndex 74), (blockIndex 228), mark74, mark228, template338, [
       (EN.Certificate.SharedKeys.v32441, maskMove508), (EN.Certificate.SharedKeys.v33701,
       maskMove1253)]⟩,
     ⟨(blockIndex 74), (blockIndex 229), mark74, mark229, template338, [
       (EN.Certificate.SharedKeys.v32447, maskMove508), (EN.Certificate.SharedKeys.v33709,
       maskMove1253)]⟩,
     ⟨(blockIndex 74), (blockIndex 230), mark74, mark230, template338, [
       (EN.Certificate.SharedKeys.v32459, maskMove508), (EN.Certificate.SharedKeys.v33734,
       maskMove1253)]⟩,
     ⟨(blockIndex 74), (blockIndex 231), mark74, mark231, template338, [
       (EN.Certificate.SharedKeys.v32461, maskMove508), (EN.Certificate.SharedKeys.v33735,
       maskMove1253)]⟩,
     ⟨(blockIndex 74), (blockIndex 232), mark74, mark232, template338, [
       (EN.Certificate.SharedKeys.v32452, maskMove508), (EN.Certificate.SharedKeys.v33722,
       maskMove1253)]⟩,
     ⟨(blockIndex 74), (blockIndex 233), mark74, mark233, template338, [
       (EN.Certificate.SharedKeys.v32456, maskMove508), (EN.Certificate.SharedKeys.v33727,
       maskMove1253)]⟩,
     ⟨(blockIndex 74), (blockIndex 234), mark74, mark234, template339, [
       (EN.Certificate.SharedKeys.v32482, maskMove511), (EN.Certificate.SharedKeys.v33762,
       maskMove1255)]⟩,
     ⟨(blockIndex 74), (blockIndex 235), mark74, mark235, template339, [
       (EN.Certificate.SharedKeys.v32491, maskMove511), (EN.Certificate.SharedKeys.v33783,
       maskMove1255)]⟩,
     ⟨(blockIndex 74), (blockIndex 236), mark74, mark236, template339, [
       (EN.Certificate.SharedKeys.v32499, maskMove511), (EN.Certificate.SharedKeys.v33792,
       maskMove1255)]⟩,
     ⟨(blockIndex 74), (blockIndex 237), mark74, mark237, template339, [
       (EN.Certificate.SharedKeys.v32505, maskMove511), (EN.Certificate.SharedKeys.v33800,
       maskMove1255)]⟩,
     ⟨(blockIndex 74), (blockIndex 238), mark74, mark238, template339, [
       (EN.Certificate.SharedKeys.v32473, maskMove511), (EN.Certificate.SharedKeys.v33750,
       maskMove1255)]⟩,
     ⟨(blockIndex 74), (blockIndex 239), mark74, mark239, template339, [
       (EN.Certificate.SharedKeys.v32517, maskMove511), (EN.Certificate.SharedKeys.v33825,
       maskMove1255)]⟩,
     ⟨(blockIndex 74), (blockIndex 240), mark74, mark240, template339, [
       (EN.Certificate.SharedKeys.v32519, maskMove511), (EN.Certificate.SharedKeys.v33826,
       maskMove1255)]⟩,
     ⟨(blockIndex 74), (blockIndex 241), mark74, mark241, template339, [
       (EN.Certificate.SharedKeys.v32510, maskMove511), (EN.Certificate.SharedKeys.v33813,
       maskMove1255)]⟩,
     ⟨(blockIndex 74), (blockIndex 242), mark74, mark242, template339, [
       (EN.Certificate.SharedKeys.v32514, maskMove511), (EN.Certificate.SharedKeys.v33818,
       maskMove1255)]⟩,
     ⟨(blockIndex 74), (blockIndex 243), mark74, mark243, template340, [
       (EN.Certificate.SharedKeys.v32965, maskMove518), (EN.Certificate.SharedKeys.v34205,
       maskMove1262)]⟩,
     ⟨(blockIndex 74), (blockIndex 244), mark74, mark244, template340, [
       (EN.Certificate.SharedKeys.v32975, maskMove518), (EN.Certificate.SharedKeys.v34228,
       maskMove1262)]⟩,
     ⟨(blockIndex 74), (blockIndex 245), mark74, mark245, template340, [
       (EN.Certificate.SharedKeys.v32984, maskMove518), (EN.Certificate.SharedKeys.v34238,
       maskMove1262)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives13984
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives14016


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0010

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 74), (blockIndex 246), mark74, mark246, template340, [
      (EN.Certificate.SharedKeys.v32991, maskMove518), (EN.Certificate.SharedKeys.v34247,
      maskMove1262)]⟩,
     ⟨(blockIndex 74), (blockIndex 247), mark74, mark247, template340, [
       (EN.Certificate.SharedKeys.v33009, maskMove518), (EN.Certificate.SharedKeys.v34280,
       maskMove1262)]⟩,
     ⟨(blockIndex 74), (blockIndex 248), mark74, mark248, template340, [
       (EN.Certificate.SharedKeys.v33011, maskMove518), (EN.Certificate.SharedKeys.v34281,
       maskMove1262)]⟩,
     ⟨(blockIndex 74), (blockIndex 249), mark74, mark249, template340, [
       (EN.Certificate.SharedKeys.v32997, maskMove518), (EN.Certificate.SharedKeys.v34255,
       maskMove1262)]⟩,
     ⟨(blockIndex 74), (blockIndex 250), mark74, mark250, template340, [
       (EN.Certificate.SharedKeys.v33002, maskMove518), (EN.Certificate.SharedKeys.v34268,
       maskMove1262)]⟩,
     ⟨(blockIndex 74), (blockIndex 251), mark74, mark251, template340, [
       (EN.Certificate.SharedKeys.v33006, maskMove518), (EN.Certificate.SharedKeys.v34273,
       maskMove1262)]⟩,
     ⟨(blockIndex 74), (blockIndex 252), mark74, mark252, template341, [
       (EN.Certificate.SharedKeys.v33034, maskMove521), (EN.Certificate.SharedKeys.v34310,
       maskMove1265)]⟩,
     ⟨(blockIndex 74), (blockIndex 253), mark74, mark253, template341, [
       (EN.Certificate.SharedKeys.v33044, maskMove521), (EN.Certificate.SharedKeys.v34333,
       maskMove1265)]⟩,
     ⟨(blockIndex 74), (blockIndex 254), mark74, mark254, template341, [
       (EN.Certificate.SharedKeys.v33053, maskMove521), (EN.Certificate.SharedKeys.v34343,
       maskMove1265)]⟩,
     ⟨(blockIndex 74), (blockIndex 255), mark74, mark255, template341, [
       (EN.Certificate.SharedKeys.v33060, maskMove521), (EN.Certificate.SharedKeys.v34352,
       maskMove1265)]⟩,
     ⟨(blockIndex 74), (blockIndex 256), mark74, mark256, template341, [
       (EN.Certificate.SharedKeys.v33024, maskMove521), (EN.Certificate.SharedKeys.v34297,
       maskMove1265)]⟩,
     ⟨(blockIndex 74), (blockIndex 257), mark74, mark257, template341, [
       (EN.Certificate.SharedKeys.v33078, maskMove521), (EN.Certificate.SharedKeys.v34385,
       maskMove1265)]⟩,
     ⟨(blockIndex 74), (blockIndex 258), mark74, mark258, template341, [
       (EN.Certificate.SharedKeys.v33080, maskMove521), (EN.Certificate.SharedKeys.v34386,
       maskMove1265)]⟩,
     ⟨(blockIndex 74), (blockIndex 259), mark74, mark259, template341, [
       (EN.Certificate.SharedKeys.v33066, maskMove521), (EN.Certificate.SharedKeys.v34360,
       maskMove1265)]⟩,
     ⟨(blockIndex 74), (blockIndex 260), mark74, mark260, template341, [
       (EN.Certificate.SharedKeys.v33071, maskMove521), (EN.Certificate.SharedKeys.v34373,
       maskMove1265)]⟩,
     ⟨(blockIndex 74), (blockIndex 261), mark74, mark261, template341, [
       (EN.Certificate.SharedKeys.v33075, maskMove521), (EN.Certificate.SharedKeys.v34378,
       maskMove1265)]⟩,
     ⟨(blockIndex 74), (blockIndex 262), mark74, mark262, template342, [
       (EN.Certificate.SharedKeys.v33670, maskMove557), (EN.Certificate.SharedKeys.v34467,
       maskMove1325)]⟩,
     ⟨(blockIndex 74), (blockIndex 263), mark74, mark263, template342, [
       (EN.Certificate.SharedKeys.v33681, maskMove557), (EN.Certificate.SharedKeys.v34478,
       maskMove1325)]⟩,
     ⟨(blockIndex 74), (blockIndex 264), mark74, mark264, template342, [
       (EN.Certificate.SharedKeys.v33700, maskMove557), (EN.Certificate.SharedKeys.v34487,
       maskMove1325)]⟩,
     ⟨(blockIndex 74), (blockIndex 265), mark74, mark265, template342, [
       (EN.Certificate.SharedKeys.v33708, maskMove557), (EN.Certificate.SharedKeys.v34494,
       maskMove1325)]⟩,
     ⟨(blockIndex 74), (blockIndex 266), mark74, mark266, template342, [
       (EN.Certificate.SharedKeys.v33730, maskMove557), (EN.Certificate.SharedKeys.v34514,
       maskMove1325)]⟩,
     ⟨(blockIndex 74), (blockIndex 267), mark74, mark267, template342, [
       (EN.Certificate.SharedKeys.v33732, maskMove557), (EN.Certificate.SharedKeys.v34516,
       maskMove1325)]⟩,
     ⟨(blockIndex 74), (blockIndex 268), mark74, mark268, template342, [
       (EN.Certificate.SharedKeys.v33715, maskMove557), (EN.Certificate.SharedKeys.v34501,
       maskMove1325)]⟩,
     ⟨(blockIndex 74), (blockIndex 269), mark74, mark269, template342, [
       (EN.Certificate.SharedKeys.v33721, maskMove557), (EN.Certificate.SharedKeys.v34507,
       maskMove1325)]⟩,
     ⟨(blockIndex 74), (blockIndex 270), mark74, mark270, template342, [
       (EN.Certificate.SharedKeys.v33726, maskMove557), (EN.Certificate.SharedKeys.v34511,
       maskMove1325)]⟩,
     ⟨(blockIndex 74), (blockIndex 271), mark74, mark271, template343, [
       (EN.Certificate.SharedKeys.v33761, maskMove559), (EN.Certificate.SharedKeys.v34539,
       maskMove1328)]⟩,
     ⟨(blockIndex 74), (blockIndex 272), mark74, mark272, template343, [
       (EN.Certificate.SharedKeys.v33772, maskMove559), (EN.Certificate.SharedKeys.v34550,
       maskMove1328)]⟩,
     ⟨(blockIndex 74), (blockIndex 273), mark74, mark273, template343, [
       (EN.Certificate.SharedKeys.v33791, maskMove559), (EN.Certificate.SharedKeys.v34559,
       maskMove1328)]⟩,
     ⟨(blockIndex 74), (blockIndex 274), mark74, mark274, template343, [
       (EN.Certificate.SharedKeys.v33799, maskMove559), (EN.Certificate.SharedKeys.v34566,
       maskMove1328)]⟩,
     ⟨(blockIndex 74), (blockIndex 275), mark74, mark275, template343, [
       (EN.Certificate.SharedKeys.v33749, maskMove559), (EN.Certificate.SharedKeys.v34529,
       maskMove1328)]⟩,
     ⟨(blockIndex 74), (blockIndex 276), mark74, mark276, template343, [
       (EN.Certificate.SharedKeys.v33821, maskMove559), (EN.Certificate.SharedKeys.v34586,
       maskMove1328)]⟩,
     ⟨(blockIndex 74), (blockIndex 277), mark74, mark277, template343, [
       (EN.Certificate.SharedKeys.v33823, maskMove559), (EN.Certificate.SharedKeys.v34588,
       maskMove1328)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives14016
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives14048


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0010

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 74), (blockIndex 278), mark74, mark278, template343, [
      (EN.Certificate.SharedKeys.v33806, maskMove559), (EN.Certificate.SharedKeys.v34573,
      maskMove1328)]⟩,
     ⟨(blockIndex 74), (blockIndex 279), mark74, mark279, template343, [
       (EN.Certificate.SharedKeys.v33812, maskMove559), (EN.Certificate.SharedKeys.v34579,
       maskMove1328)]⟩,
     ⟨(blockIndex 74), (blockIndex 280), mark74, mark280, template343, [
       (EN.Certificate.SharedKeys.v33817, maskMove559), (EN.Certificate.SharedKeys.v34583,
       maskMove1328)]⟩,
     ⟨(blockIndex 74), (blockIndex 281), mark74, mark281, template344, [
       (EN.Certificate.SharedKeys.v34204, maskMove568), (EN.Certificate.SharedKeys.v34601,
       maskMove1341)]⟩,
     ⟨(blockIndex 74), (blockIndex 282), mark74, mark282, template344, [
       (EN.Certificate.SharedKeys.v34216, maskMove568), (EN.Certificate.SharedKeys.v34612,
       maskMove1341)]⟩,
     ⟨(blockIndex 74), (blockIndex 283), mark74, mark283, template344, [
       (EN.Certificate.SharedKeys.v34237, maskMove568), (EN.Certificate.SharedKeys.v34620,
       maskMove1341)]⟩,
     ⟨(blockIndex 74), (blockIndex 284), mark74, mark284, template344, [
       (EN.Certificate.SharedKeys.v34246, maskMove568), (EN.Certificate.SharedKeys.v34625,
       maskMove1341)]⟩,
     ⟨(blockIndex 74), (blockIndex 285), mark74, mark285, template344, [
       (EN.Certificate.SharedKeys.v34276, maskMove568), (EN.Certificate.SharedKeys.v34628,
       maskMove1341)]⟩,
     ⟨(blockIndex 74), (blockIndex 286), mark74, mark286, template344, [
       (EN.Certificate.SharedKeys.v34278, maskMove568), (EN.Certificate.SharedKeys.v34630,
       maskMove1341)]⟩,
     ⟨(blockIndex 74), (blockIndex 287), mark74, mark287, template344, [
       (EN.Certificate.SharedKeys.v34254, maskMove568), (EN.Certificate.SharedKeys.v34601,
       maskMove1343)]⟩,
     ⟨(blockIndex 74), (blockIndex 288), mark74, mark288, template344, [
       (EN.Certificate.SharedKeys.v34261, maskMove568), (EN.Certificate.SharedKeys.v34612,
       maskMove1343)]⟩,
     ⟨(blockIndex 74), (blockIndex 289), mark74, mark289, template344, [
       (EN.Certificate.SharedKeys.v34267, maskMove568), (EN.Certificate.SharedKeys.v34620,
       maskMove1343)]⟩,
     ⟨(blockIndex 74), (blockIndex 290), mark74, mark290, template344, [
       (EN.Certificate.SharedKeys.v34272, maskMove568), (EN.Certificate.SharedKeys.v34625,
       maskMove1343)]⟩,
     ⟨(blockIndex 74), (blockIndex 291), mark74, mark291, template345, [
       (EN.Certificate.SharedKeys.v34309, maskMove571), (EN.Certificate.SharedKeys.v34651,
       maskMove1346)]⟩,
     ⟨(blockIndex 74), (blockIndex 292), mark74, mark292, template345, [
       (EN.Certificate.SharedKeys.v34321, maskMove571), (EN.Certificate.SharedKeys.v34662,
       maskMove1346)]⟩,
     ⟨(blockIndex 74), (blockIndex 293), mark74, mark293, template345, [
       (EN.Certificate.SharedKeys.v34342, maskMove571), (EN.Certificate.SharedKeys.v34670,
       maskMove1346)]⟩,
     ⟨(blockIndex 74), (blockIndex 294), mark74, mark294, template345, [
       (EN.Certificate.SharedKeys.v34351, maskMove571), (EN.Certificate.SharedKeys.v34675,
       maskMove1346)]⟩,
     ⟨(blockIndex 74), (blockIndex 295), mark74, mark295, template345, [
       (EN.Certificate.SharedKeys.v34296, maskMove571), (EN.Certificate.SharedKeys.v34640,
       maskMove1346)]⟩,
     ⟨(blockIndex 74), (blockIndex 296), mark74, mark296, template345, [
       (EN.Certificate.SharedKeys.v34381, maskMove571), (EN.Certificate.SharedKeys.v34678,
       maskMove1346)]⟩,
     ⟨(blockIndex 74), (blockIndex 297), mark74, mark297, template345, [
       (EN.Certificate.SharedKeys.v34383, maskMove571), (EN.Certificate.SharedKeys.v34680,
       maskMove1346)]⟩,
     ⟨(blockIndex 74), (blockIndex 298), mark74, mark298, template345, [
       (EN.Certificate.SharedKeys.v34359, maskMove571), (EN.Certificate.SharedKeys.v34651,
       maskMove1348)]⟩,
     ⟨(blockIndex 74), (blockIndex 299), mark74, mark299, template345, [
       (EN.Certificate.SharedKeys.v34366, maskMove571), (EN.Certificate.SharedKeys.v34662,
       maskMove1348)]⟩,
     ⟨(blockIndex 74), (blockIndex 300), mark74, mark300, template345, [
       (EN.Certificate.SharedKeys.v34372, maskMove571), (EN.Certificate.SharedKeys.v34670,
       maskMove1348)]⟩,
     ⟨(blockIndex 74), (blockIndex 301), mark74, mark301, template345, [
       (EN.Certificate.SharedKeys.v34377, maskMove571), (EN.Certificate.SharedKeys.v34675,
       maskMove1348)]⟩,
     ⟨(blockIndex 75), (blockIndex 75), mark75, mark75, template323, [
       (EN.Certificate.SharedKeys.v19891, maskMove154), (EN.Certificate.SharedKeys.v23478,
       maskMove898)]⟩,
     ⟨(blockIndex 75), (blockIndex 76), mark75, mark76, template323, [
       (EN.Certificate.SharedKeys.v19888, maskMove155), (EN.Certificate.SharedKeys.v23475,
       maskMove901)]⟩,
     ⟨(blockIndex 75), (blockIndex 77), mark75, mark77, template323, [
       (EN.Certificate.SharedKeys.v19892, maskMove155), (EN.Certificate.SharedKeys.v23479,
       maskMove899)]⟩,
     ⟨(blockIndex 75), (blockIndex 112), mark75, mark112, template324, [
       (EN.Certificate.SharedKeys.v24449, maskMove192), (EN.Certificate.SharedKeys.v27282,
       maskMove940)]⟩,
     ⟨(blockIndex 75), (blockIndex 114), mark75, mark114, template324, [
       (EN.Certificate.SharedKeys.v24450, maskMove192), (EN.Certificate.SharedKeys.v27277,
       maskMove939)]⟩,
     ⟨(blockIndex 75), (blockIndex 115), mark75, mark115, template324, [
       (EN.Certificate.SharedKeys.v24451, maskMove192), (EN.Certificate.SharedKeys.v27285,
       maskMove940)]⟩,
     ⟨(blockIndex 75), (blockIndex 116), mark75, mark116, template325, [
       (EN.Certificate.SharedKeys.v26234, maskMove241), (EN.Certificate.SharedKeys.v30664,
       maskMove986)]⟩,
     ⟨(blockIndex 75), (blockIndex 117), mark75, mark117, template325, [
       (EN.Certificate.SharedKeys.v26224, maskMove241), (EN.Certificate.SharedKeys.v30674,
       maskMove986)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives14048
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives1408


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0001

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0002

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 8), (blockIndex 100), mark8, mark100, template94, [
      (EN.Certificate.SharedKeys.v06514, maskMove25)]⟩,
     ⟨(blockIndex 8), (blockIndex 101), mark8, mark101, template94, [
       (EN.Certificate.SharedKeys.v06472, maskMove25)]⟩,
     ⟨(blockIndex 8), (blockIndex 102), mark8, mark102, template94, [
       (EN.Certificate.SharedKeys.v06521, maskMove25)]⟩,
     ⟨(blockIndex 8), (blockIndex 103), mark8, mark103, template94, [
       (EN.Certificate.SharedKeys.v06542, maskMove25)]⟩,
     ⟨(blockIndex 8), (blockIndex 104), mark8, mark104, template94, [
       (EN.Certificate.SharedKeys.v06528, maskMove25)]⟩,
     ⟨(blockIndex 8), (blockIndex 105), mark8, mark105, template94, [
       (EN.Certificate.SharedKeys.v06535, maskMove25)]⟩,
     ⟨(blockIndex 8), (blockIndex 106), mark8, mark106, template94, [
       (EN.Certificate.SharedKeys.v06549, maskMove25)]⟩,
     ⟨(blockIndex 8), (blockIndex 107), mark8, mark107, template95, [
       (EN.Certificate.SharedKeys.v06829, maskMove26)]⟩,
     ⟨(blockIndex 8), (blockIndex 108), mark8, mark108, template95, [
       (EN.Certificate.SharedKeys.v06915, maskMove26)]⟩,
     ⟨(blockIndex 8), (blockIndex 109), mark8, mark109, template95, [
       (EN.Certificate.SharedKeys.v06874, maskMove26)]⟩,
     ⟨(blockIndex 8), (blockIndex 110), mark8, mark110, template95, [
       (EN.Certificate.SharedKeys.v06921, maskMove26)]⟩,
     ⟨(blockIndex 8), (blockIndex 111), mark8, mark111, template95, [
       (EN.Certificate.SharedKeys.v06874, maskMove27)]⟩,
     ⟨(blockIndex 8), (blockIndex 112), mark8, mark112, template95, [
       (EN.Certificate.SharedKeys.v06934, maskMove26)]⟩,
     ⟨(blockIndex 8), (blockIndex 113), mark8, mark113, template95, [
       (EN.Certificate.SharedKeys.v06928, maskMove26)]⟩,
     ⟨(blockIndex 8), (blockIndex 114), mark8, mark114, template95, [
       (EN.Certificate.SharedKeys.v06928, maskMove27)]⟩,
     ⟨(blockIndex 8), (blockIndex 115), mark8, mark115, template95, [
       (EN.Certificate.SharedKeys.v06940, maskMove26)]⟩,
     ⟨(blockIndex 8), (blockIndex 116), mark8, mark116, template47, [
       (EN.Certificate.SharedKeys.v08356, maskMove28)]⟩,
     ⟨(blockIndex 8), (blockIndex 117), mark8, mark117, template47, [
       (EN.Certificate.SharedKeys.v08343, maskMove28)]⟩,
     ⟨(blockIndex 8), (blockIndex 118), mark8, mark118, template47, [
       (EN.Certificate.SharedKeys.v08349, maskMove28)]⟩,
     ⟨(blockIndex 8), (blockIndex 119), mark8, mark119, template47, [
       (EN.Certificate.SharedKeys.v08363, maskMove28)]⟩,
     ⟨(blockIndex 8), (blockIndex 120), mark8, mark120, template47, [
       (EN.Certificate.SharedKeys.v08370, maskMove28)]⟩,
     ⟨(blockIndex 8), (blockIndex 121), mark8, mark121, template47, [
       (EN.Certificate.SharedKeys.v08384, maskMove28)]⟩,
     ⟨(blockIndex 8), (blockIndex 122), mark8, mark122, template47, [
       (EN.Certificate.SharedKeys.v08377, maskMove28)]⟩,
     ⟨(blockIndex 8), (blockIndex 123), mark8, mark123, template47, [
       (EN.Certificate.SharedKeys.v08391, maskMove28)]⟩,
     ⟨(blockIndex 8), (blockIndex 124), mark8, mark124, template48, [
       (EN.Certificate.SharedKeys.v08493, maskMove34)]⟩,
     ⟨(blockIndex 8), (blockIndex 125), mark8, mark125, template48, [
       (EN.Certificate.SharedKeys.v08483, maskMove34)]⟩,
     ⟨(blockIndex 8), (blockIndex 126), mark8, mark126, template48, [
       (EN.Certificate.SharedKeys.v08488, maskMove34)]⟩,
     ⟨(blockIndex 8), (blockIndex 127), mark8, mark127, template48, [
       (EN.Certificate.SharedKeys.v08499, maskMove34)]⟩,
     ⟨(blockIndex 8), (blockIndex 128), mark8, mark128, template48, [
       (EN.Certificate.SharedKeys.v08493, maskMove36)]⟩,
     ⟨(blockIndex 8), (blockIndex 129), mark8, mark129, template48, [
       (EN.Certificate.SharedKeys.v08506, maskMove34)]⟩,
     ⟨(blockIndex 8), (blockIndex 130), mark8, mark130, template48, [
       (EN.Certificate.SharedKeys.v08513, maskMove34)]⟩,
     ⟨(blockIndex 8), (blockIndex 131), mark8, mark131, template48, [
       (EN.Certificate.SharedKeys.v08506, maskMove36)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives1408
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives14080


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0010

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 75), (blockIndex 118), mark75, mark118, template325, [
      (EN.Certificate.SharedKeys.v26243, maskMove241), (EN.Certificate.SharedKeys.v30682,
      maskMove986)]⟩,
     ⟨(blockIndex 75), (blockIndex 119), mark75, mark119, template325, [
       (EN.Certificate.SharedKeys.v26258, maskMove241), (EN.Certificate.SharedKeys.v30688,
       maskMove986)]⟩,
     ⟨(blockIndex 75), (blockIndex 120), mark75, mark120, template325, [
       (EN.Certificate.SharedKeys.v26264, maskMove241), (EN.Certificate.SharedKeys.v30694,
       maskMove986)]⟩,
     ⟨(blockIndex 75), (blockIndex 121), mark75, mark121, template325, [
       (EN.Certificate.SharedKeys.v26276, maskMove241), (EN.Certificate.SharedKeys.v30699,
       maskMove986)]⟩,
     ⟨(blockIndex 75), (blockIndex 122), mark75, mark122, template325, [
       (EN.Certificate.SharedKeys.v26269, maskMove241), (EN.Certificate.SharedKeys.v30700,
       maskMove986)]⟩,
     ⟨(blockIndex 75), (blockIndex 123), mark75, mark123, template325, [
       (EN.Certificate.SharedKeys.v26278, maskMove241), (EN.Certificate.SharedKeys.v30701,
       maskMove986)]⟩,
     ⟨(blockIndex 75), (blockIndex 124), mark75, mark124, template326, [
       (EN.Certificate.SharedKeys.v26389, maskMove244), (EN.Certificate.SharedKeys.v30716,
       maskMove990)]⟩,
     ⟨(blockIndex 75), (blockIndex 125), mark75, mark125, template326, [
       (EN.Certificate.SharedKeys.v26391, maskMove245), (EN.Certificate.SharedKeys.v30726,
       maskMove990)]⟩,
     ⟨(blockIndex 75), (blockIndex 126), mark75, mark126, template326, [
       (EN.Certificate.SharedKeys.v26401, maskMove245), (EN.Certificate.SharedKeys.v30731,
       maskMove990)]⟩,
     ⟨(blockIndex 75), (blockIndex 127), mark75, mark127, template326, [
       (EN.Certificate.SharedKeys.v26412, maskMove244), (EN.Certificate.SharedKeys.v30735,
       maskMove990)]⟩,
     ⟨(blockIndex 75), (blockIndex 128), mark75, mark128, template326, [
       (EN.Certificate.SharedKeys.v26399, maskMove244), (EN.Certificate.SharedKeys.v30718,
       maskMove992)]⟩,
     ⟨(blockIndex 75), (blockIndex 129), mark75, mark129, template326, [
       (EN.Certificate.SharedKeys.v26416, maskMove244), (EN.Certificate.SharedKeys.v30739,
       maskMove990)]⟩,
     ⟨(blockIndex 75), (blockIndex 130), mark75, mark130, template326, [
       (EN.Certificate.SharedKeys.v26419, maskMove244), (EN.Certificate.SharedKeys.v30744,
       maskMove990)]⟩,
     ⟨(blockIndex 75), (blockIndex 131), mark75, mark131, template326, [
       (EN.Certificate.SharedKeys.v26421, maskMove244), (EN.Certificate.SharedKeys.v30742,
       maskMove992)]⟩,
     ⟨(blockIndex 75), (blockIndex 132), mark75, mark132, template326, [
       (EN.Certificate.SharedKeys.v26423, maskMove244), (EN.Certificate.SharedKeys.v30745,
       maskMove990)]⟩,
     ⟨(blockIndex 75), (blockIndex 133), mark75, mark133, template327, [
       (EN.Certificate.SharedKeys.v27125, maskMove254), (EN.Certificate.SharedKeys.v31191,
       maskMove1001)]⟩,
     ⟨(blockIndex 75), (blockIndex 134), mark75, mark134, template327, [
       (EN.Certificate.SharedKeys.v27136, maskMove254), (EN.Certificate.SharedKeys.v31202,
       maskMove1001)]⟩,
     ⟨(blockIndex 75), (blockIndex 135), mark75, mark135, template327, [
       (EN.Certificate.SharedKeys.v27146, maskMove254), (EN.Certificate.SharedKeys.v31211,
       maskMove1001)]⟩,
     ⟨(blockIndex 75), (blockIndex 136), mark75, mark136, template327, [
       (EN.Certificate.SharedKeys.v27163, maskMove254), (EN.Certificate.SharedKeys.v31218,
       maskMove1001)]⟩,
     ⟨(blockIndex 75), (blockIndex 137), mark75, mark137, template327, [
       (EN.Certificate.SharedKeys.v27170, maskMove254), (EN.Certificate.SharedKeys.v31230,
       maskMove1001)]⟩,
     ⟨(blockIndex 75), (blockIndex 138), mark75, mark138, template327, [
       (EN.Certificate.SharedKeys.v27181, maskMove254), (EN.Certificate.SharedKeys.v31235,
       maskMove1001)]⟩,
     ⟨(blockIndex 75), (blockIndex 139), mark75, mark139, template327, [
       (EN.Certificate.SharedKeys.v27176, maskMove254), (EN.Certificate.SharedKeys.v31224,
       maskMove1001)]⟩,
     ⟨(blockIndex 75), (blockIndex 140), mark75, mark140, template327, [
       (EN.Certificate.SharedKeys.v27183, maskMove254), (EN.Certificate.SharedKeys.v31236,
       maskMove1001)]⟩,
     ⟨(blockIndex 75), (blockIndex 141), mark75, mark141, template327, [
       (EN.Certificate.SharedKeys.v27185, maskMove254), (EN.Certificate.SharedKeys.v31237,
       maskMove1001)]⟩,
     ⟨(blockIndex 75), (blockIndex 142), mark75, mark142, template328, [
       (EN.Certificate.SharedKeys.v27244, maskMove256), (EN.Certificate.SharedKeys.v31253,
       maskMove1005)]⟩,
     ⟨(blockIndex 75), (blockIndex 143), mark75, mark143, template328, [
       (EN.Certificate.SharedKeys.v27254, maskMove256), (EN.Certificate.SharedKeys.v31264,
       maskMove1005)]⟩,
     ⟨(blockIndex 75), (blockIndex 144), mark75, mark144, template328, [
       (EN.Certificate.SharedKeys.v27264, maskMove256), (EN.Certificate.SharedKeys.v31270,
       maskMove1005)]⟩,
     ⟨(blockIndex 75), (blockIndex 145), mark75, mark145, template328, [
       (EN.Certificate.SharedKeys.v27271, maskMove256), (EN.Certificate.SharedKeys.v31275,
       maskMove1005)]⟩,
     ⟨(blockIndex 75), (blockIndex 146), mark75, mark146, template328, [
       (EN.Certificate.SharedKeys.v27255, maskMove257), (EN.Certificate.SharedKeys.v31255,
       maskMove1007)]⟩,
     ⟨(blockIndex 75), (blockIndex 147), mark75, mark147, template328, [
       (EN.Certificate.SharedKeys.v27276, maskMove256), (EN.Certificate.SharedKeys.v31283,
       maskMove1005)]⟩,
     ⟨(blockIndex 75), (blockIndex 148), mark75, mark148, template328, [
       (EN.Certificate.SharedKeys.v27281, maskMove256), (EN.Certificate.SharedKeys.v31288,
       maskMove1005)]⟩,
     ⟨(blockIndex 75), (blockIndex 149), mark75, mark149, template328, [
       (EN.Certificate.SharedKeys.v27277, maskMove257), (EN.Certificate.SharedKeys.v31279,
       maskMove1005)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives14080
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives14112


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0010

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 75), (blockIndex 150), mark75, mark150, template328, [
      (EN.Certificate.SharedKeys.v27283, maskMove256), (EN.Certificate.SharedKeys.v31286,
      maskMove1007)]⟩,
     ⟨(blockIndex 75), (blockIndex 151), mark75, mark151, template328, [
       (EN.Certificate.SharedKeys.v27285, maskMove256), (EN.Certificate.SharedKeys.v31289,
       maskMove1005)]⟩,
     ⟨(blockIndex 75), (blockIndex 152), mark75, mark152, template329, [
       (EN.Certificate.SharedKeys.v06844, maskMove20)]⟩,
     ⟨(blockIndex 75), (blockIndex 153), mark75, mark153, template330, [
       (EN.Certificate.SharedKeys.v25091, maskMove340), (EN.Certificate.SharedKeys.v28716,
       maskMove1086)]⟩,
     ⟨(blockIndex 75), (blockIndex 154), mark75, mark154, template329, [
       (EN.Certificate.SharedKeys.v06897, maskMove20)]⟩,
     ⟨(blockIndex 75), (blockIndex 155), mark75, mark155, template330, [
       (EN.Certificate.SharedKeys.v25106, maskMove340), (EN.Certificate.SharedKeys.v28735,
       maskMove1086)]⟩,
     ⟨(blockIndex 75), (blockIndex 156), mark75, mark156, template329, [
       (EN.Certificate.SharedKeys.v06930, maskMove20)]⟩,
     ⟨(blockIndex 75), (blockIndex 157), mark75, mark157, template330, [
       (EN.Certificate.SharedKeys.v25111, maskMove340), (EN.Certificate.SharedKeys.v28750,
       maskMove1086)]⟩,
     ⟨(blockIndex 75), (blockIndex 158), mark75, mark158, template329, [
       (EN.Certificate.SharedKeys.v06955, maskMove20)]⟩,
     ⟨(blockIndex 75), (blockIndex 159), mark75, mark159, template330, [
       (EN.Certificate.SharedKeys.v25098, maskMove340), (EN.Certificate.SharedKeys.v28743,
       maskMove1086)]⟩,
     ⟨(blockIndex 75), (blockIndex 160), mark75, mark160, template329, [
       (EN.Certificate.SharedKeys.v06980, maskMove20)]⟩,
     ⟨(blockIndex 75), (blockIndex 161), mark75, mark161, template330, [
       (EN.Certificate.SharedKeys.v25116, maskMove340), (EN.Certificate.SharedKeys.v28761,
       maskMove1086)]⟩,
     ⟨(blockIndex 75), (blockIndex 162), mark75, mark162, template329, [
       (EN.Certificate.SharedKeys.v06994, maskMove20)]⟩,
     ⟨(blockIndex 75), (blockIndex 163), mark75, mark163, template330, [
       (EN.Certificate.SharedKeys.v25119, maskMove340), (EN.Certificate.SharedKeys.v28765,
       maskMove1086)]⟩,
     ⟨(blockIndex 75), (blockIndex 164), mark75, mark164, template330, [
       (EN.Certificate.SharedKeys.v25120, maskMove340), (EN.Certificate.SharedKeys.v28767,
       maskMove1086)]⟩,
     ⟨(blockIndex 75), (blockIndex 165), mark75, mark165, template331, [
       (EN.Certificate.SharedKeys.v25275, maskMove344), (EN.Certificate.SharedKeys.v28849,
       maskMove1088)]⟩,
     ⟨(blockIndex 75), (blockIndex 166), mark75, mark166, template331, [
       (EN.Certificate.SharedKeys.v25291, maskMove344), (EN.Certificate.SharedKeys.v28879,
       maskMove1088)]⟩,
     ⟨(blockIndex 75), (blockIndex 167), mark75, mark167, template331, [
       (EN.Certificate.SharedKeys.v25296, maskMove344), (EN.Certificate.SharedKeys.v28894,
       maskMove1088)]⟩,
     ⟨(blockIndex 75), (blockIndex 168), mark75, mark168, template331, [
       (EN.Certificate.SharedKeys.v25283, maskMove344), (EN.Certificate.SharedKeys.v28887,
       maskMove1088)]⟩,
     ⟨(blockIndex 75), (blockIndex 169), mark75, mark169, template331, [
       (EN.Certificate.SharedKeys.v25283, maskMove345), (EN.Certificate.SharedKeys.v28860,
       maskMove1088)]⟩,
     ⟨(blockIndex 75), (blockIndex 170), mark75, mark170, template331, [
       (EN.Certificate.SharedKeys.v25301, maskMove344), (EN.Certificate.SharedKeys.v28905,
       maskMove1088)]⟩,
     ⟨(blockIndex 75), (blockIndex 171), mark75, mark171, template331, [
       (EN.Certificate.SharedKeys.v25304, maskMove344), (EN.Certificate.SharedKeys.v28909,
       maskMove1088)]⟩,
     ⟨(blockIndex 75), (blockIndex 172), mark75, mark172, template331, [
       (EN.Certificate.SharedKeys.v25305, maskMove344), (EN.Certificate.SharedKeys.v28911,
       maskMove1088)]⟩,
     ⟨(blockIndex 75), (blockIndex 173), mark75, mark173, template332, [
       (EN.Certificate.SharedKeys.v25454, maskMove357), (EN.Certificate.SharedKeys.v29421,
       maskMove1095)]⟩,
     ⟨(blockIndex 75), (blockIndex 174), mark75, mark174, template332, [
       (EN.Certificate.SharedKeys.v25464, maskMove355), (EN.Certificate.SharedKeys.v29442,
       maskMove1095)]⟩,
     ⟨(blockIndex 75), (blockIndex 175), mark75, mark175, template332, [
       (EN.Certificate.SharedKeys.v25474, maskMove355), (EN.Certificate.SharedKeys.v29459,
       maskMove1095)]⟩,
     ⟨(blockIndex 75), (blockIndex 176), mark75, mark176, template332, [
       (EN.Certificate.SharedKeys.v25470, maskMove355), (EN.Certificate.SharedKeys.v29451,
       maskMove1095)]⟩,
     ⟨(blockIndex 75), (blockIndex 177), mark75, mark177, template332, [
       (EN.Certificate.SharedKeys.v25460, maskMove357), (EN.Certificate.SharedKeys.v29477,
       maskMove1095)]⟩,
     ⟨(blockIndex 75), (blockIndex 178), mark75, mark178, template332, [
       (EN.Certificate.SharedKeys.v25473, maskMove357), (EN.Certificate.SharedKeys.v29481,
       maskMove1095)]⟩,
     ⟨(blockIndex 75), (blockIndex 179), mark75, mark179, template332, [
       (EN.Certificate.SharedKeys.v25468, maskMove357), (EN.Certificate.SharedKeys.v29466,
       maskMove1095)]⟩,
     ⟨(blockIndex 75), (blockIndex 180), mark75, mark180, template332, [
       (EN.Certificate.SharedKeys.v25475, maskMove357), (EN.Certificate.SharedKeys.v29483,
       maskMove1095)]⟩,
     ⟨(blockIndex 75), (blockIndex 181), mark75, mark181, template333, [
       (EN.Certificate.SharedKeys.v25535, maskMove361), (EN.Certificate.SharedKeys.v29578,
       maskMove1097)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives14112
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives14144


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0010

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 75), (blockIndex 182), mark75, mark182, template333, [
      (EN.Certificate.SharedKeys.v25554, maskMove361), (EN.Certificate.SharedKeys.v29611,
      maskMove1097)]⟩,
     ⟨(blockIndex 75), (blockIndex 183), mark75, mark183, template333, [
       (EN.Certificate.SharedKeys.v25567, maskMove361), (EN.Certificate.SharedKeys.v29628,
       maskMove1097)]⟩,
     ⟨(blockIndex 75), (blockIndex 184), mark75, mark184, template333, [
       (EN.Certificate.SharedKeys.v25561, maskMove361), (EN.Certificate.SharedKeys.v29620,
       maskMove1097)]⟩,
     ⟨(blockIndex 75), (blockIndex 185), mark75, mark185, template333, [
       (EN.Certificate.SharedKeys.v25544, maskMove361), (EN.Certificate.SharedKeys.v29590,
       maskMove1097)]⟩,
     ⟨(blockIndex 75), (blockIndex 186), mark75, mark186, template333, [
       (EN.Certificate.SharedKeys.v25577, maskMove361), (EN.Certificate.SharedKeys.v29646,
       maskMove1097)]⟩,
     ⟨(blockIndex 75), (blockIndex 187), mark75, mark187, template333, [
       (EN.Certificate.SharedKeys.v25580, maskMove361), (EN.Certificate.SharedKeys.v29650,
       maskMove1097)]⟩,
     ⟨(blockIndex 75), (blockIndex 188), mark75, mark188, template333, [
       (EN.Certificate.SharedKeys.v25572, maskMove361), (EN.Certificate.SharedKeys.v29635,
       maskMove1097)]⟩,
     ⟨(blockIndex 75), (blockIndex 189), mark75, mark189, template333, [
       (EN.Certificate.SharedKeys.v25581, maskMove361), (EN.Certificate.SharedKeys.v29652,
       maskMove1097)]⟩,
     ⟨(blockIndex 75), (blockIndex 190), mark75, mark190, template334, [
       (EN.Certificate.SharedKeys.v28716, maskMove389), (EN.Certificate.SharedKeys.v31546,
       maskMove1135)]⟩,
     ⟨(blockIndex 75), (blockIndex 191), mark75, mark191, template334, [
       (EN.Certificate.SharedKeys.v28726, maskMove389), (EN.Certificate.SharedKeys.v31556,
       maskMove1135)]⟩,
     ⟨(blockIndex 75), (blockIndex 192), mark75, mark192, template334, [
       (EN.Certificate.SharedKeys.v28750, maskMove389), (EN.Certificate.SharedKeys.v31570,
       maskMove1135)]⟩,
     ⟨(blockIndex 75), (blockIndex 193), mark75, mark193, template334, [
       (EN.Certificate.SharedKeys.v28743, maskMove389), (EN.Certificate.SharedKeys.v31564,
       maskMove1135)]⟩,
     ⟨(blockIndex 75), (blockIndex 194), mark75, mark194, template334, [
       (EN.Certificate.SharedKeys.v28756, maskMove389), (EN.Certificate.SharedKeys.v31576,
       maskMove1135)]⟩,
     ⟨(blockIndex 75), (blockIndex 195), mark75, mark195, template334, [
       (EN.Certificate.SharedKeys.v28765, maskMove389), (EN.Certificate.SharedKeys.v31581,
       maskMove1135)]⟩,
     ⟨(blockIndex 75), (blockIndex 196), mark75, mark196, template334, [
       (EN.Certificate.SharedKeys.v28766, maskMove389), (EN.Certificate.SharedKeys.v31582,
       maskMove1135)]⟩,
     ⟨(blockIndex 75), (blockIndex 197), mark75, mark197, template334, [
       (EN.Certificate.SharedKeys.v28767, maskMove389), (EN.Certificate.SharedKeys.v31583,
       maskMove1135)]⟩,
     ⟨(blockIndex 75), (blockIndex 198), mark75, mark198, template335, [
       (EN.Certificate.SharedKeys.v28849, maskMove391), (EN.Certificate.SharedKeys.v31598,
       maskMove1139)]⟩,
     ⟨(blockIndex 75), (blockIndex 199), mark75, mark199, template335, [
       (EN.Certificate.SharedKeys.v28870, maskMove391), (EN.Certificate.SharedKeys.v31607,
       maskMove1139)]⟩,
     ⟨(blockIndex 75), (blockIndex 200), mark75, mark200, template335, [
       (EN.Certificate.SharedKeys.v28894, maskMove391), (EN.Certificate.SharedKeys.v31614,
       maskMove1141)]⟩,
     ⟨(blockIndex 75), (blockIndex 201), mark75, mark201, template335, [
       (EN.Certificate.SharedKeys.v28887, maskMove391), (EN.Certificate.SharedKeys.v31612,
       maskMove1139)]⟩,
     ⟨(blockIndex 75), (blockIndex 202), mark75, mark202, template335, [
       (EN.Certificate.SharedKeys.v28860, maskMove391), (EN.Certificate.SharedKeys.v31600,
       maskMove1141)]⟩,
     ⟨(blockIndex 75), (blockIndex 203), mark75, mark203, template335, [
       (EN.Certificate.SharedKeys.v28900, maskMove391), (EN.Certificate.SharedKeys.v31618,
       maskMove1139)]⟩,
     ⟨(blockIndex 75), (blockIndex 204), mark75, mark204, template335, [
       (EN.Certificate.SharedKeys.v28909, maskMove391), (EN.Certificate.SharedKeys.v31623,
       maskMove1139)]⟩,
     ⟨(blockIndex 75), (blockIndex 205), mark75, mark205, template335, [
       (EN.Certificate.SharedKeys.v28910, maskMove391), (EN.Certificate.SharedKeys.v31621,
       maskMove1141)]⟩,
     ⟨(blockIndex 75), (blockIndex 206), mark75, mark206, template335, [
       (EN.Certificate.SharedKeys.v28911, maskMove391), (EN.Certificate.SharedKeys.v31624,
       maskMove1139)]⟩,
     ⟨(blockIndex 75), (blockIndex 207), mark75, mark207, template336, [
       (EN.Certificate.SharedKeys.v29421, maskMove404), (EN.Certificate.SharedKeys.v31935,
       maskMove1150)]⟩,
     ⟨(blockIndex 75), (blockIndex 208), mark75, mark208, template336, [
       (EN.Certificate.SharedKeys.v29432, maskMove404), (EN.Certificate.SharedKeys.v31946,
       maskMove1150)]⟩,
     ⟨(blockIndex 75), (blockIndex 209), mark75, mark209, template336, [
       (EN.Certificate.SharedKeys.v29459, maskMove404), (EN.Certificate.SharedKeys.v31962,
       maskMove1150)]⟩,
     ⟨(blockIndex 75), (blockIndex 210), mark75, mark210, template336, [
       (EN.Certificate.SharedKeys.v29451, maskMove404), (EN.Certificate.SharedKeys.v31955,
       maskMove1150)]⟩,
     ⟨(blockIndex 75), (blockIndex 211), mark75, mark211, template336, [
       (EN.Certificate.SharedKeys.v29472, maskMove404), (EN.Certificate.SharedKeys.v31974,
       maskMove1150)]⟩,
     ⟨(blockIndex 75), (blockIndex 212), mark75, mark212, template336, [
       (EN.Certificate.SharedKeys.v29481, maskMove404), (EN.Certificate.SharedKeys.v31979,
       maskMove1150)]⟩,
     ⟨(blockIndex 75), (blockIndex 213), mark75, mark213, template336, [
       (EN.Certificate.SharedKeys.v29466, maskMove404), (EN.Certificate.SharedKeys.v31968,
       maskMove1150)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives14144
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives14176


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0010

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 75), (blockIndex 214), mark75, mark214, template336, [
      (EN.Certificate.SharedKeys.v29482, maskMove404), (EN.Certificate.SharedKeys.v31980,
      maskMove1150)]⟩,
     ⟨(blockIndex 75), (blockIndex 215), mark75, mark215, template336, [
       (EN.Certificate.SharedKeys.v29483, maskMove404), (EN.Certificate.SharedKeys.v31981,
       maskMove1150)]⟩,
     ⟨(blockIndex 75), (blockIndex 216), mark75, mark216, template337, [
       (EN.Certificate.SharedKeys.v29578, maskMove407), (EN.Certificate.SharedKeys.v31997,
       maskMove1154)]⟩,
     ⟨(blockIndex 75), (blockIndex 217), mark75, mark217, template337, [
       (EN.Certificate.SharedKeys.v29601, maskMove407), (EN.Certificate.SharedKeys.v32007,
       maskMove1154)]⟩,
     ⟨(blockIndex 75), (blockIndex 218), mark75, mark218, template337, [
       (EN.Certificate.SharedKeys.v29628, maskMove407), (EN.Certificate.SharedKeys.v32015,
       maskMove1156)]⟩,
     ⟨(blockIndex 75), (blockIndex 219), mark75, mark219, template337, [
       (EN.Certificate.SharedKeys.v29620, maskMove407), (EN.Certificate.SharedKeys.v32013,
       maskMove1154)]⟩,
     ⟨(blockIndex 75), (blockIndex 220), mark75, mark220, template337, [
       (EN.Certificate.SharedKeys.v29590, maskMove407), (EN.Certificate.SharedKeys.v31999,
       maskMove1156)]⟩,
     ⟨(blockIndex 75), (blockIndex 221), mark75, mark221, template337, [
       (EN.Certificate.SharedKeys.v29641, maskMove407), (EN.Certificate.SharedKeys.v32023,
       maskMove1154)]⟩,
     ⟨(blockIndex 75), (blockIndex 222), mark75, mark222, template337, [
       (EN.Certificate.SharedKeys.v29650, maskMove407), (EN.Certificate.SharedKeys.v32028,
       maskMove1154)]⟩,
     ⟨(blockIndex 75), (blockIndex 223), mark75, mark223, template337, [
       (EN.Certificate.SharedKeys.v29635, maskMove407), (EN.Certificate.SharedKeys.v32019,
       maskMove1154)]⟩,
     ⟨(blockIndex 75), (blockIndex 224), mark75, mark224, template337, [
       (EN.Certificate.SharedKeys.v29651, maskMove407), (EN.Certificate.SharedKeys.v32026,
       maskMove1156)]⟩,
     ⟨(blockIndex 75), (blockIndex 225), mark75, mark225, template337, [
       (EN.Certificate.SharedKeys.v29652, maskMove407), (EN.Certificate.SharedKeys.v32029,
       maskMove1154)]⟩,
     ⟨(blockIndex 75), (blockIndex 226), mark75, mark226, template338, [
       (EN.Certificate.SharedKeys.v32425, maskMove508), (EN.Certificate.SharedKeys.v33672,
       maskMove1253)]⟩,
     ⟨(blockIndex 75), (blockIndex 227), mark75, mark227, template338, [
       (EN.Certificate.SharedKeys.v32435, maskMove508), (EN.Certificate.SharedKeys.v33693,
       maskMove1253)]⟩,
     ⟨(blockIndex 75), (blockIndex 228), mark75, mark228, template338, [
       (EN.Certificate.SharedKeys.v32442, maskMove508), (EN.Certificate.SharedKeys.v33702,
       maskMove1253)]⟩,
     ⟨(blockIndex 75), (blockIndex 229), mark75, mark229, template338, [
       (EN.Certificate.SharedKeys.v32448, maskMove508), (EN.Certificate.SharedKeys.v33710,
       maskMove1253)]⟩,
     ⟨(blockIndex 75), (blockIndex 230), mark75, mark230, template338, [
       (EN.Certificate.SharedKeys.v32461, maskMove508), (EN.Certificate.SharedKeys.v33735,
       maskMove1253)]⟩,
     ⟨(blockIndex 75), (blockIndex 231), mark75, mark231, template338, [
       (EN.Certificate.SharedKeys.v32463, maskMove508), (EN.Certificate.SharedKeys.v33737,
       maskMove1253)]⟩,
     ⟨(blockIndex 75), (blockIndex 232), mark75, mark232, template338, [
       (EN.Certificate.SharedKeys.v32453, maskMove508), (EN.Certificate.SharedKeys.v33723,
       maskMove1253)]⟩,
     ⟨(blockIndex 75), (blockIndex 233), mark75, mark233, template338, [
       (EN.Certificate.SharedKeys.v32457, maskMove508), (EN.Certificate.SharedKeys.v33728,
       maskMove1253)]⟩,
     ⟨(blockIndex 75), (blockIndex 234), mark75, mark234, template339, [
       (EN.Certificate.SharedKeys.v32483, maskMove511), (EN.Certificate.SharedKeys.v33763,
       maskMove1255)]⟩,
     ⟨(blockIndex 75), (blockIndex 235), mark75, mark235, template339, [
       (EN.Certificate.SharedKeys.v32493, maskMove511), (EN.Certificate.SharedKeys.v33784,
       maskMove1255)]⟩,
     ⟨(blockIndex 75), (blockIndex 236), mark75, mark236, template339, [
       (EN.Certificate.SharedKeys.v32500, maskMove511), (EN.Certificate.SharedKeys.v33793,
       maskMove1255)]⟩,
     ⟨(blockIndex 75), (blockIndex 237), mark75, mark237, template339, [
       (EN.Certificate.SharedKeys.v32506, maskMove511), (EN.Certificate.SharedKeys.v33801,
       maskMove1255)]⟩,
     ⟨(blockIndex 75), (blockIndex 238), mark75, mark238, template339, [
       (EN.Certificate.SharedKeys.v32474, maskMove511), (EN.Certificate.SharedKeys.v33751,
       maskMove1255)]⟩,
     ⟨(blockIndex 75), (blockIndex 239), mark75, mark239, template339, [
       (EN.Certificate.SharedKeys.v32519, maskMove511), (EN.Certificate.SharedKeys.v33826,
       maskMove1255)]⟩,
     ⟨(blockIndex 75), (blockIndex 240), mark75, mark240, template339, [
       (EN.Certificate.SharedKeys.v32521, maskMove511), (EN.Certificate.SharedKeys.v33828,
       maskMove1255)]⟩,
     ⟨(blockIndex 75), (blockIndex 241), mark75, mark241, template339, [
       (EN.Certificate.SharedKeys.v32511, maskMove511), (EN.Certificate.SharedKeys.v33814,
       maskMove1255)]⟩,
     ⟨(blockIndex 75), (blockIndex 242), mark75, mark242, template339, [
       (EN.Certificate.SharedKeys.v32515, maskMove511), (EN.Certificate.SharedKeys.v33819,
       maskMove1255)]⟩,
     ⟨(blockIndex 75), (blockIndex 243), mark75, mark243, template340, [
       (EN.Certificate.SharedKeys.v32966, maskMove518), (EN.Certificate.SharedKeys.v34206,
       maskMove1262)]⟩,
     ⟨(blockIndex 75), (blockIndex 244), mark75, mark244, template340, [
       (EN.Certificate.SharedKeys.v32977, maskMove518), (EN.Certificate.SharedKeys.v34229,
       maskMove1262)]⟩,
     ⟨(blockIndex 75), (blockIndex 245), mark75, mark245, template340, [
       (EN.Certificate.SharedKeys.v32985, maskMove518), (EN.Certificate.SharedKeys.v34239,
       maskMove1262)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives14176
end
end
end

section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives14208


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0010

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 75), (blockIndex 246), mark75, mark246, template340, [
      (EN.Certificate.SharedKeys.v32992, maskMove518), (EN.Certificate.SharedKeys.v34248,
      maskMove1262)]⟩,
     ⟨(blockIndex 75), (blockIndex 247), mark75, mark247, template340, [
       (EN.Certificate.SharedKeys.v33011, maskMove518), (EN.Certificate.SharedKeys.v34281,
       maskMove1262)]⟩,
     ⟨(blockIndex 75), (blockIndex 248), mark75, mark248, template340, [
       (EN.Certificate.SharedKeys.v33013, maskMove518), (EN.Certificate.SharedKeys.v34283,
       maskMove1262)]⟩,
     ⟨(blockIndex 75), (blockIndex 249), mark75, mark249, template340, [
       (EN.Certificate.SharedKeys.v32998, maskMove518), (EN.Certificate.SharedKeys.v34256,
       maskMove1262)]⟩,
     ⟨(blockIndex 75), (blockIndex 250), mark75, mark250, template340, [
       (EN.Certificate.SharedKeys.v33003, maskMove518), (EN.Certificate.SharedKeys.v34269,
       maskMove1262)]⟩,
     ⟨(blockIndex 75), (blockIndex 251), mark75, mark251, template340, [
       (EN.Certificate.SharedKeys.v33007, maskMove518), (EN.Certificate.SharedKeys.v34274,
       maskMove1262)]⟩,
     ⟨(blockIndex 75), (blockIndex 252), mark75, mark252, template341, [
       (EN.Certificate.SharedKeys.v33035, maskMove521), (EN.Certificate.SharedKeys.v34311,
       maskMove1265)]⟩,
     ⟨(blockIndex 75), (blockIndex 253), mark75, mark253, template341, [
       (EN.Certificate.SharedKeys.v33046, maskMove521), (EN.Certificate.SharedKeys.v34334,
       maskMove1265)]⟩,
     ⟨(blockIndex 75), (blockIndex 254), mark75, mark254, template341, [
       (EN.Certificate.SharedKeys.v33054, maskMove521), (EN.Certificate.SharedKeys.v34344,
       maskMove1265)]⟩,
     ⟨(blockIndex 75), (blockIndex 255), mark75, mark255, template341, [
       (EN.Certificate.SharedKeys.v33061, maskMove521), (EN.Certificate.SharedKeys.v34353,
       maskMove1265)]⟩,
     ⟨(blockIndex 75), (blockIndex 256), mark75, mark256, template341, [
       (EN.Certificate.SharedKeys.v33025, maskMove521), (EN.Certificate.SharedKeys.v34298,
       maskMove1265)]⟩,
     ⟨(blockIndex 75), (blockIndex 257), mark75, mark257, template341, [
       (EN.Certificate.SharedKeys.v33080, maskMove521), (EN.Certificate.SharedKeys.v34386,
       maskMove1265)]⟩,
     ⟨(blockIndex 75), (blockIndex 258), mark75, mark258, template341, [
       (EN.Certificate.SharedKeys.v33082, maskMove521), (EN.Certificate.SharedKeys.v34388,
       maskMove1265)]⟩,
     ⟨(blockIndex 75), (blockIndex 259), mark75, mark259, template341, [
       (EN.Certificate.SharedKeys.v33067, maskMove521), (EN.Certificate.SharedKeys.v34361,
       maskMove1265)]⟩,
     ⟨(blockIndex 75), (blockIndex 260), mark75, mark260, template341, [
       (EN.Certificate.SharedKeys.v33072, maskMove521), (EN.Certificate.SharedKeys.v34374,
       maskMove1265)]⟩,
     ⟨(blockIndex 75), (blockIndex 261), mark75, mark261, template341, [
       (EN.Certificate.SharedKeys.v33076, maskMove521), (EN.Certificate.SharedKeys.v34379,
       maskMove1265)]⟩,
     ⟨(blockIndex 75), (blockIndex 262), mark75, mark262, template342, [
       (EN.Certificate.SharedKeys.v33672, maskMove557), (EN.Certificate.SharedKeys.v34468,
       maskMove1325)]⟩,
     ⟨(blockIndex 75), (blockIndex 263), mark75, mark263, template342, [
       (EN.Certificate.SharedKeys.v33683, maskMove557), (EN.Certificate.SharedKeys.v34480,
       maskMove1325)]⟩,
     ⟨(blockIndex 75), (blockIndex 264), mark75, mark264, template342, [
       (EN.Certificate.SharedKeys.v33702, maskMove557), (EN.Certificate.SharedKeys.v34488,
       maskMove1325)]⟩,
     ⟨(blockIndex 75), (blockIndex 265), mark75, mark265, template342, [
       (EN.Certificate.SharedKeys.v33710, maskMove557), (EN.Certificate.SharedKeys.v34495,
       maskMove1325)]⟩,
     ⟨(blockIndex 75), (blockIndex 266), mark75, mark266, template342, [
       (EN.Certificate.SharedKeys.v33732, maskMove557), (EN.Certificate.SharedKeys.v34516,
       maskMove1325)]⟩,
     ⟨(blockIndex 75), (blockIndex 267), mark75, mark267, template342, [
       (EN.Certificate.SharedKeys.v33737, maskMove557), (EN.Certificate.SharedKeys.v34518,
       maskMove1325)]⟩,
     ⟨(blockIndex 75), (blockIndex 268), mark75, mark268, template342, [
       (EN.Certificate.SharedKeys.v33717, maskMove557), (EN.Certificate.SharedKeys.v34503,
       maskMove1325)]⟩,
     ⟨(blockIndex 75), (blockIndex 269), mark75, mark269, template342, [
       (EN.Certificate.SharedKeys.v33723, maskMove557), (EN.Certificate.SharedKeys.v34508,
       maskMove1325)]⟩,
     ⟨(blockIndex 75), (blockIndex 270), mark75, mark270, template342, [
       (EN.Certificate.SharedKeys.v33728, maskMove557), (EN.Certificate.SharedKeys.v34512,
       maskMove1325)]⟩,
     ⟨(blockIndex 75), (blockIndex 271), mark75, mark271, template343, [
       (EN.Certificate.SharedKeys.v33763, maskMove559), (EN.Certificate.SharedKeys.v34540,
       maskMove1328)]⟩,
     ⟨(blockIndex 75), (blockIndex 272), mark75, mark272, template343, [
       (EN.Certificate.SharedKeys.v33774, maskMove559), (EN.Certificate.SharedKeys.v34552,
       maskMove1328)]⟩,
     ⟨(blockIndex 75), (blockIndex 273), mark75, mark273, template343, [
       (EN.Certificate.SharedKeys.v33793, maskMove559), (EN.Certificate.SharedKeys.v34560,
       maskMove1328)]⟩,
     ⟨(blockIndex 75), (blockIndex 274), mark75, mark274, template343, [
       (EN.Certificate.SharedKeys.v33801, maskMove559), (EN.Certificate.SharedKeys.v34567,
       maskMove1328)]⟩,
     ⟨(blockIndex 75), (blockIndex 275), mark75, mark275, template343, [
       (EN.Certificate.SharedKeys.v33751, maskMove559), (EN.Certificate.SharedKeys.v34530,
       maskMove1328)]⟩,
     ⟨(blockIndex 75), (blockIndex 276), mark75, mark276, template343, [
       (EN.Certificate.SharedKeys.v33823, maskMove559), (EN.Certificate.SharedKeys.v34588,
       maskMove1328)]⟩,
     ⟨(blockIndex 75), (blockIndex 277), mark75, mark277, template343, [
       (EN.Certificate.SharedKeys.v33828, maskMove559), (EN.Certificate.SharedKeys.v34590,
       maskMove1328)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives14208
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives14240


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0010

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 75), (blockIndex 278), mark75, mark278, template343, [
      (EN.Certificate.SharedKeys.v33808, maskMove559), (EN.Certificate.SharedKeys.v34575,
      maskMove1328)]⟩,
     ⟨(blockIndex 75), (blockIndex 279), mark75, mark279, template343, [
       (EN.Certificate.SharedKeys.v33814, maskMove559), (EN.Certificate.SharedKeys.v34580,
       maskMove1328)]⟩,
     ⟨(blockIndex 75), (blockIndex 280), mark75, mark280, template343, [
       (EN.Certificate.SharedKeys.v33819, maskMove559), (EN.Certificate.SharedKeys.v34584,
       maskMove1328)]⟩,
     ⟨(blockIndex 75), (blockIndex 281), mark75, mark281, template344, [
       (EN.Certificate.SharedKeys.v34206, maskMove568), (EN.Certificate.SharedKeys.v34602,
       maskMove1341)]⟩,
     ⟨(blockIndex 75), (blockIndex 282), mark75, mark282, template344, [
       (EN.Certificate.SharedKeys.v34218, maskMove568), (EN.Certificate.SharedKeys.v34614,
       maskMove1341)]⟩,
     ⟨(blockIndex 75), (blockIndex 283), mark75, mark283, template344, [
       (EN.Certificate.SharedKeys.v34239, maskMove568), (EN.Certificate.SharedKeys.v34621,
       maskMove1341)]⟩,
     ⟨(blockIndex 75), (blockIndex 284), mark75, mark284, template344, [
       (EN.Certificate.SharedKeys.v34248, maskMove568), (EN.Certificate.SharedKeys.v34626,
       maskMove1341)]⟩,
     ⟨(blockIndex 75), (blockIndex 285), mark75, mark285, template344, [
       (EN.Certificate.SharedKeys.v34278, maskMove568), (EN.Certificate.SharedKeys.v34630,
       maskMove1341)]⟩,
     ⟨(blockIndex 75), (blockIndex 286), mark75, mark286, template344, [
       (EN.Certificate.SharedKeys.v34283, maskMove568), (EN.Certificate.SharedKeys.v34632,
       maskMove1341)]⟩,
     ⟨(blockIndex 75), (blockIndex 287), mark75, mark287, template344, [
       (EN.Certificate.SharedKeys.v34256, maskMove568), (EN.Certificate.SharedKeys.v34602,
       maskMove1343)]⟩,
     ⟨(blockIndex 75), (blockIndex 288), mark75, mark288, template344, [
       (EN.Certificate.SharedKeys.v34263, maskMove568), (EN.Certificate.SharedKeys.v34614,
       maskMove1343)]⟩,
     ⟨(blockIndex 75), (blockIndex 289), mark75, mark289, template344, [
       (EN.Certificate.SharedKeys.v34269, maskMove568), (EN.Certificate.SharedKeys.v34621,
       maskMove1343)]⟩,
     ⟨(blockIndex 75), (blockIndex 290), mark75, mark290, template344, [
       (EN.Certificate.SharedKeys.v34274, maskMove568), (EN.Certificate.SharedKeys.v34626,
       maskMove1343)]⟩,
     ⟨(blockIndex 75), (blockIndex 291), mark75, mark291, template345, [
       (EN.Certificate.SharedKeys.v34311, maskMove571), (EN.Certificate.SharedKeys.v34652,
       maskMove1346)]⟩,
     ⟨(blockIndex 75), (blockIndex 292), mark75, mark292, template345, [
       (EN.Certificate.SharedKeys.v34323, maskMove571), (EN.Certificate.SharedKeys.v34664,
       maskMove1346)]⟩,
     ⟨(blockIndex 75), (blockIndex 293), mark75, mark293, template345, [
       (EN.Certificate.SharedKeys.v34344, maskMove571), (EN.Certificate.SharedKeys.v34671,
       maskMove1346)]⟩,
     ⟨(blockIndex 75), (blockIndex 294), mark75, mark294, template345, [
       (EN.Certificate.SharedKeys.v34353, maskMove571), (EN.Certificate.SharedKeys.v34676,
       maskMove1346)]⟩,
     ⟨(blockIndex 75), (blockIndex 295), mark75, mark295, template345, [
       (EN.Certificate.SharedKeys.v34298, maskMove571), (EN.Certificate.SharedKeys.v34641,
       maskMove1346)]⟩,
     ⟨(blockIndex 75), (blockIndex 296), mark75, mark296, template345, [
       (EN.Certificate.SharedKeys.v34383, maskMove571), (EN.Certificate.SharedKeys.v34680,
       maskMove1346)]⟩,
     ⟨(blockIndex 75), (blockIndex 297), mark75, mark297, template345, [
       (EN.Certificate.SharedKeys.v34388, maskMove571), (EN.Certificate.SharedKeys.v34682,
       maskMove1346)]⟩,
     ⟨(blockIndex 75), (blockIndex 298), mark75, mark298, template345, [
       (EN.Certificate.SharedKeys.v34361, maskMove571), (EN.Certificate.SharedKeys.v34652,
       maskMove1348)]⟩,
     ⟨(blockIndex 75), (blockIndex 299), mark75, mark299, template345, [
       (EN.Certificate.SharedKeys.v34368, maskMove571), (EN.Certificate.SharedKeys.v34664,
       maskMove1348)]⟩,
     ⟨(blockIndex 75), (blockIndex 300), mark75, mark300, template345, [
       (EN.Certificate.SharedKeys.v34374, maskMove571), (EN.Certificate.SharedKeys.v34671,
       maskMove1348)]⟩,
     ⟨(blockIndex 75), (blockIndex 301), mark75, mark301, template345, [
       (EN.Certificate.SharedKeys.v34379, maskMove571), (EN.Certificate.SharedKeys.v34676,
       maskMove1348)]⟩,
     ⟨(blockIndex 76), (blockIndex 76), mark76, mark76, template323, [
       (EN.Certificate.SharedKeys.v19887, maskMove154), (EN.Certificate.SharedKeys.v23474,
       maskMove903)]⟩,
     ⟨(blockIndex 76), (blockIndex 77), mark76, mark77, template323, [
       (EN.Certificate.SharedKeys.v19890, maskMove154), (EN.Certificate.SharedKeys.v23477,
       maskMove900)]⟩,
     ⟨(blockIndex 76), (blockIndex 114), mark76, mark114, template324, [
       (EN.Certificate.SharedKeys.v24449, maskMove195), (EN.Certificate.SharedKeys.v27275,
       maskMove940)]⟩,
     ⟨(blockIndex 76), (blockIndex 115), mark76, mark115, template324, [
       (EN.Certificate.SharedKeys.v24452, maskMove194), (EN.Certificate.SharedKeys.v27280,
       maskMove940)]⟩,
     ⟨(blockIndex 76), (blockIndex 116), mark76, mark116, template325, [
       (EN.Certificate.SharedKeys.v26235, maskMove241), (EN.Certificate.SharedKeys.v30663,
       maskMove987)]⟩,
     ⟨(blockIndex 76), (blockIndex 117), mark76, mark117, template325, [
       (EN.Certificate.SharedKeys.v26225, maskMove241), (EN.Certificate.SharedKeys.v30673,
       maskMove986)]⟩,
     ⟨(blockIndex 76), (blockIndex 118), mark76, mark118, template325, [
       (EN.Certificate.SharedKeys.v26244, maskMove241), (EN.Certificate.SharedKeys.v30681,
       maskMove987)]⟩,
     ⟨(blockIndex 76), (blockIndex 119), mark76, mark119, template325, [
       (EN.Certificate.SharedKeys.v26259, maskMove241), (EN.Certificate.SharedKeys.v30687,
       maskMove987)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives14240
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives14272


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0010

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 76), (blockIndex 120), mark76, mark120, template325, [
      (EN.Certificate.SharedKeys.v26265, maskMove241), (EN.Certificate.SharedKeys.v30693,
      maskMove986)]⟩,
     ⟨(blockIndex 76), (blockIndex 121), mark76, mark121, template325, [
       (EN.Certificate.SharedKeys.v26277, maskMove241), (EN.Certificate.SharedKeys.v30694,
       maskMove987)]⟩,
     ⟨(blockIndex 76), (blockIndex 122), mark76, mark122, template325, [
       (EN.Certificate.SharedKeys.v26270, maskMove241), (EN.Certificate.SharedKeys.v30696,
       maskMove987)]⟩,
     ⟨(blockIndex 76), (blockIndex 123), mark76, mark123, template325, [
       (EN.Certificate.SharedKeys.v26280, maskMove241), (EN.Certificate.SharedKeys.v30697,
       maskMove987)]⟩,
     ⟨(blockIndex 76), (blockIndex 124), mark76, mark124, template326, [
       (EN.Certificate.SharedKeys.v26390, maskMove244), (EN.Certificate.SharedKeys.v30715,
       maskMove991)]⟩,
     ⟨(blockIndex 76), (blockIndex 125), mark76, mark125, template326, [
       (EN.Certificate.SharedKeys.v26392, maskMove245), (EN.Certificate.SharedKeys.v30725,
       maskMove990)]⟩,
     ⟨(blockIndex 76), (blockIndex 126), mark76, mark126, template326, [
       (EN.Certificate.SharedKeys.v26402, maskMove245), (EN.Certificate.SharedKeys.v30730,
       maskMove991)]⟩,
     ⟨(blockIndex 76), (blockIndex 127), mark76, mark127, template326, [
       (EN.Certificate.SharedKeys.v26413, maskMove244), (EN.Certificate.SharedKeys.v30734,
       maskMove991)]⟩,
     ⟨(blockIndex 76), (blockIndex 128), mark76, mark128, template326, [
       (EN.Certificate.SharedKeys.v26400, maskMove244), (EN.Certificate.SharedKeys.v30717,
       maskMove993)]⟩,
     ⟨(blockIndex 76), (blockIndex 129), mark76, mark129, template326, [
       (EN.Certificate.SharedKeys.v26417, maskMove244), (EN.Certificate.SharedKeys.v30738,
       maskMove990)]⟩,
     ⟨(blockIndex 76), (blockIndex 130), mark76, mark130, template326, [
       (EN.Certificate.SharedKeys.v26420, maskMove244), (EN.Certificate.SharedKeys.v30739,
       maskMove991)]⟩,
     ⟨(blockIndex 76), (blockIndex 131), mark76, mark131, template326, [
       (EN.Certificate.SharedKeys.v26422, maskMove245), (EN.Certificate.SharedKeys.v30741,
       maskMove991)]⟩,
     ⟨(blockIndex 76), (blockIndex 132), mark76, mark132, template326, [
       (EN.Certificate.SharedKeys.v26426, maskMove244), (EN.Certificate.SharedKeys.v30742,
       maskMove991)]⟩,
     ⟨(blockIndex 76), (blockIndex 133), mark76, mark133, template327, [
       (EN.Certificate.SharedKeys.v27126, maskMove254), (EN.Certificate.SharedKeys.v31190,
       maskMove1002)]⟩,
     ⟨(blockIndex 76), (blockIndex 134), mark76, mark134, template327, [
       (EN.Certificate.SharedKeys.v27137, maskMove254), (EN.Certificate.SharedKeys.v31201,
       maskMove1001)]⟩,
     ⟨(blockIndex 76), (blockIndex 135), mark76, mark135, template327, [
       (EN.Certificate.SharedKeys.v27147, maskMove254), (EN.Certificate.SharedKeys.v31210,
       maskMove1002)]⟩,
     ⟨(blockIndex 76), (blockIndex 136), mark76, mark136, template327, [
       (EN.Certificate.SharedKeys.v27164, maskMove254), (EN.Certificate.SharedKeys.v31217,
       maskMove1002)]⟩,
     ⟨(blockIndex 76), (blockIndex 137), mark76, mark137, template327, [
       (EN.Certificate.SharedKeys.v27171, maskMove254), (EN.Certificate.SharedKeys.v31229,
       maskMove1001)]⟩,
     ⟨(blockIndex 76), (blockIndex 138), mark76, mark138, template327, [
       (EN.Certificate.SharedKeys.v27182, maskMove254), (EN.Certificate.SharedKeys.v31230,
       maskMove1002)]⟩,
     ⟨(blockIndex 76), (blockIndex 139), mark76, mark139, template327, [
       (EN.Certificate.SharedKeys.v27177, maskMove254), (EN.Certificate.SharedKeys.v31223,
       maskMove1002)]⟩,
     ⟨(blockIndex 76), (blockIndex 140), mark76, mark140, template327, [
       (EN.Certificate.SharedKeys.v27187, maskMove254), (EN.Certificate.SharedKeys.v31232,
       maskMove1002)]⟩,
     ⟨(blockIndex 76), (blockIndex 141), mark76, mark141, template327, [
       (EN.Certificate.SharedKeys.v27189, maskMove254), (EN.Certificate.SharedKeys.v31233,
       maskMove1002)]⟩,
     ⟨(blockIndex 76), (blockIndex 142), mark76, mark142, template328, [
       (EN.Certificate.SharedKeys.v27244, maskMove257), (EN.Certificate.SharedKeys.v31252,
       maskMove1006)]⟩,
     ⟨(blockIndex 76), (blockIndex 143), mark76, mark143, template328, [
       (EN.Certificate.SharedKeys.v27255, maskMove256), (EN.Certificate.SharedKeys.v31263,
       maskMove1005)]⟩,
     ⟨(blockIndex 76), (blockIndex 144), mark76, mark144, template328, [
       (EN.Certificate.SharedKeys.v27265, maskMove256), (EN.Certificate.SharedKeys.v31269,
       maskMove1006)]⟩,
     ⟨(blockIndex 76), (blockIndex 145), mark76, mark145, template328, [
       (EN.Certificate.SharedKeys.v27271, maskMove257), (EN.Certificate.SharedKeys.v31274,
       maskMove1006)]⟩,
     ⟨(blockIndex 76), (blockIndex 146), mark76, mark146, template328, [
       (EN.Certificate.SharedKeys.v27254, maskMove257), (EN.Certificate.SharedKeys.v31254,
       maskMove1008)]⟩,
     ⟨(blockIndex 76), (blockIndex 147), mark76, mark147, template328, [
       (EN.Certificate.SharedKeys.v27277, maskMove256), (EN.Certificate.SharedKeys.v31282,
       maskMove1005)]⟩,
     ⟨(blockIndex 76), (blockIndex 148), mark76, mark148, template328, [
       (EN.Certificate.SharedKeys.v27282, maskMove256), (EN.Certificate.SharedKeys.v31283,
       maskMove1006)]⟩,
     ⟨(blockIndex 76), (blockIndex 149), mark76, mark149, template328, [
       (EN.Certificate.SharedKeys.v27276, maskMove257), (EN.Certificate.SharedKeys.v31278,
       maskMove1006)]⟩,
     ⟨(blockIndex 76), (blockIndex 150), mark76, mark150, template328, [
       (EN.Certificate.SharedKeys.v27283, maskMove257), (EN.Certificate.SharedKeys.v31285,
       maskMove1006)]⟩,
     ⟨(blockIndex 76), (blockIndex 151), mark76, mark151, template328, [
       (EN.Certificate.SharedKeys.v27284, maskMove257), (EN.Certificate.SharedKeys.v31286,
       maskMove1006)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives14272
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives14304


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0010

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 76), (blockIndex 152), mark76, mark152, template329, [
      (EN.Certificate.SharedKeys.v06837, maskMove21)]⟩,
     ⟨(blockIndex 76), (blockIndex 153), mark76, mark153, template330, [
       (EN.Certificate.SharedKeys.v25090, maskMove341), (EN.Certificate.SharedKeys.v28714,
       maskMove1086)]⟩,
     ⟨(blockIndex 76), (blockIndex 154), mark76, mark154, template329, [
       (EN.Certificate.SharedKeys.v06890, maskMove20)]⟩,
     ⟨(blockIndex 76), (blockIndex 155), mark76, mark155, template330, [
       (EN.Certificate.SharedKeys.v25105, maskMove340), (EN.Certificate.SharedKeys.v28733,
       maskMove1086)]⟩,
     ⟨(blockIndex 76), (blockIndex 156), mark76, mark156, template329, [
       (EN.Certificate.SharedKeys.v06923, maskMove21)]⟩,
     ⟨(blockIndex 76), (blockIndex 157), mark76, mark157, template330, [
       (EN.Certificate.SharedKeys.v25110, maskMove341), (EN.Certificate.SharedKeys.v28748,
       maskMove1086)]⟩,
     ⟨(blockIndex 76), (blockIndex 158), mark76, mark158, template329, [
       (EN.Certificate.SharedKeys.v06948, maskMove21)]⟩,
     ⟨(blockIndex 76), (blockIndex 159), mark76, mark159, template330, [
       (EN.Certificate.SharedKeys.v25097, maskMove341), (EN.Certificate.SharedKeys.v28741,
       maskMove1086)]⟩,
     ⟨(blockIndex 76), (blockIndex 160), mark76, mark160, template329, [
       (EN.Certificate.SharedKeys.v06974, maskMove20)]⟩,
     ⟨(blockIndex 76), (blockIndex 161), mark76, mark161, template330, [
       (EN.Certificate.SharedKeys.v25115, maskMove340), (EN.Certificate.SharedKeys.v28755,
       maskMove1086)]⟩,
     ⟨(blockIndex 76), (blockIndex 162), mark76, mark162, template329, [
       (EN.Certificate.SharedKeys.v06980, maskMove21)]⟩,
     ⟨(blockIndex 76), (blockIndex 163), mark76, mark163, template330, [
       (EN.Certificate.SharedKeys.v25116, maskMove341), (EN.Certificate.SharedKeys.v28756,
       maskMove1086)]⟩,
     ⟨(blockIndex 76), (blockIndex 164), mark76, mark164, template330, [
       (EN.Certificate.SharedKeys.v25117, maskMove341), (EN.Certificate.SharedKeys.v28758,
       maskMove1086)]⟩,
     ⟨(blockIndex 76), (blockIndex 165), mark76, mark165, template331, [
       (EN.Certificate.SharedKeys.v25274, maskMove346), (EN.Certificate.SharedKeys.v28847,
       maskMove1088)]⟩,
     ⟨(blockIndex 76), (blockIndex 166), mark76, mark166, template331, [
       (EN.Certificate.SharedKeys.v25290, maskMove344), (EN.Certificate.SharedKeys.v28877,
       maskMove1088)]⟩,
     ⟨(blockIndex 76), (blockIndex 167), mark76, mark167, template331, [
       (EN.Certificate.SharedKeys.v25295, maskMove346), (EN.Certificate.SharedKeys.v28892,
       maskMove1088)]⟩,
     ⟨(blockIndex 76), (blockIndex 168), mark76, mark168, template331, [
       (EN.Certificate.SharedKeys.v25282, maskMove346), (EN.Certificate.SharedKeys.v28885,
       maskMove1088)]⟩,
     ⟨(blockIndex 76), (blockIndex 169), mark76, mark169, template331, [
       (EN.Certificate.SharedKeys.v25282, maskMove347), (EN.Certificate.SharedKeys.v28858,
       maskMove1088)]⟩,
     ⟨(blockIndex 76), (blockIndex 170), mark76, mark170, template331, [
       (EN.Certificate.SharedKeys.v25300, maskMove344), (EN.Certificate.SharedKeys.v28899,
       maskMove1088)]⟩,
     ⟨(blockIndex 76), (blockIndex 171), mark76, mark171, template331, [
       (EN.Certificate.SharedKeys.v25301, maskMove346), (EN.Certificate.SharedKeys.v28900,
       maskMove1088)]⟩,
     ⟨(blockIndex 76), (blockIndex 172), mark76, mark172, template331, [
       (EN.Certificate.SharedKeys.v25302, maskMove346), (EN.Certificate.SharedKeys.v28902,
       maskMove1088)]⟩,
     ⟨(blockIndex 76), (blockIndex 173), mark76, mark173, template332, [
       (EN.Certificate.SharedKeys.v25452, maskMove358), (EN.Certificate.SharedKeys.v29419,
       maskMove1095)]⟩,
     ⟨(blockIndex 76), (blockIndex 174), mark76, mark174, template332, [
       (EN.Certificate.SharedKeys.v25463, maskMove355), (EN.Certificate.SharedKeys.v29440,
       maskMove1095)]⟩,
     ⟨(blockIndex 76), (blockIndex 175), mark76, mark175, template332, [
       (EN.Certificate.SharedKeys.v25464, maskMove358), (EN.Certificate.SharedKeys.v29457,
       maskMove1095)]⟩,
     ⟨(blockIndex 76), (blockIndex 176), mark76, mark176, template332, [
       (EN.Certificate.SharedKeys.v25461, maskMove358), (EN.Certificate.SharedKeys.v29449,
       maskMove1095)]⟩,
     ⟨(blockIndex 76), (blockIndex 177), mark76, mark177, template332, [
       (EN.Certificate.SharedKeys.v25458, maskMove357), (EN.Certificate.SharedKeys.v29471,
       maskMove1095)]⟩,
     ⟨(blockIndex 76), (blockIndex 178), mark76, mark178, template332, [
       (EN.Certificate.SharedKeys.v25460, maskMove358), (EN.Certificate.SharedKeys.v29472,
       maskMove1095)]⟩,
     ⟨(blockIndex 76), (blockIndex 179), mark76, mark179, template332, [
       (EN.Certificate.SharedKeys.v25459, maskMove358), (EN.Certificate.SharedKeys.v29464,
       maskMove1095)]⟩,
     ⟨(blockIndex 76), (blockIndex 180), mark76, mark180, template332, [
       (EN.Certificate.SharedKeys.v25465, maskMove358), (EN.Certificate.SharedKeys.v29474,
       maskMove1095)]⟩,
     ⟨(blockIndex 76), (blockIndex 181), mark76, mark181, template333, [
       (EN.Certificate.SharedKeys.v25534, maskMove362), (EN.Certificate.SharedKeys.v29576,
       maskMove1097)]⟩,
     ⟨(blockIndex 76), (blockIndex 182), mark76, mark182, template333, [
       (EN.Certificate.SharedKeys.v25553, maskMove361), (EN.Certificate.SharedKeys.v29609,
       maskMove1097)]⟩,
     ⟨(blockIndex 76), (blockIndex 183), mark76, mark183, template333, [
       (EN.Certificate.SharedKeys.v25566, maskMove362), (EN.Certificate.SharedKeys.v29626,
       maskMove1097)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives14304
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives14336


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0010

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 76), (blockIndex 184), mark76, mark184, template333, [
      (EN.Certificate.SharedKeys.v25560, maskMove362), (EN.Certificate.SharedKeys.v29618,
      maskMove1097)]⟩,
     ⟨(blockIndex 76), (blockIndex 185), mark76, mark185, template333, [
       (EN.Certificate.SharedKeys.v25543, maskMove362), (EN.Certificate.SharedKeys.v29588,
       maskMove1097)]⟩,
     ⟨(blockIndex 76), (blockIndex 186), mark76, mark186, template333, [
       (EN.Certificate.SharedKeys.v25576, maskMove361), (EN.Certificate.SharedKeys.v29640,
       maskMove1097)]⟩,
     ⟨(blockIndex 76), (blockIndex 187), mark76, mark187, template333, [
       (EN.Certificate.SharedKeys.v25577, maskMove362), (EN.Certificate.SharedKeys.v29641,
       maskMove1097)]⟩,
     ⟨(blockIndex 76), (blockIndex 188), mark76, mark188, template333, [
       (EN.Certificate.SharedKeys.v25571, maskMove362), (EN.Certificate.SharedKeys.v29633,
       maskMove1097)]⟩,
     ⟨(blockIndex 76), (blockIndex 189), mark76, mark189, template333, [
       (EN.Certificate.SharedKeys.v25578, maskMove362), (EN.Certificate.SharedKeys.v29643,
       maskMove1097)]⟩,
     ⟨(blockIndex 76), (blockIndex 190), mark76, mark190, template334, [
       (EN.Certificate.SharedKeys.v28715, maskMove389), (EN.Certificate.SharedKeys.v31545,
       maskMove1136)]⟩,
     ⟨(blockIndex 76), (blockIndex 191), mark76, mark191, template334, [
       (EN.Certificate.SharedKeys.v28725, maskMove389), (EN.Certificate.SharedKeys.v31555,
       maskMove1135)]⟩,
     ⟨(blockIndex 76), (blockIndex 192), mark76, mark192, template334, [
       (EN.Certificate.SharedKeys.v28749, maskMove389), (EN.Certificate.SharedKeys.v31569,
       maskMove1136)]⟩,
     ⟨(blockIndex 76), (blockIndex 193), mark76, mark193, template334, [
       (EN.Certificate.SharedKeys.v28742, maskMove389), (EN.Certificate.SharedKeys.v31563,
       maskMove1136)]⟩,
     ⟨(blockIndex 76), (blockIndex 194), mark76, mark194, template334, [
       (EN.Certificate.SharedKeys.v28755, maskMove389), (EN.Certificate.SharedKeys.v31575,
       maskMove1135)]⟩,
     ⟨(blockIndex 76), (blockIndex 195), mark76, mark195, template334, [
       (EN.Certificate.SharedKeys.v28761, maskMove389), (EN.Certificate.SharedKeys.v31576,
       maskMove1136)]⟩,
     ⟨(blockIndex 76), (blockIndex 196), mark76, mark196, template334, [
       (EN.Certificate.SharedKeys.v28762, maskMove389), (EN.Certificate.SharedKeys.v31578,
       maskMove1136)]⟩,
     ⟨(blockIndex 76), (blockIndex 197), mark76, mark197, template334, [
       (EN.Certificate.SharedKeys.v28763, maskMove389), (EN.Certificate.SharedKeys.v31579,
       maskMove1136)]⟩,
     ⟨(blockIndex 76), (blockIndex 198), mark76, mark198, template335, [
       (EN.Certificate.SharedKeys.v28848, maskMove391), (EN.Certificate.SharedKeys.v31597,
       maskMove1140)]⟩,
     ⟨(blockIndex 76), (blockIndex 199), mark76, mark199, template335, [
       (EN.Certificate.SharedKeys.v28869, maskMove391), (EN.Certificate.SharedKeys.v31606,
       maskMove1139)]⟩,
     ⟨(blockIndex 76), (blockIndex 200), mark76, mark200, template335, [
       (EN.Certificate.SharedKeys.v28893, maskMove391), (EN.Certificate.SharedKeys.v31613,
       maskMove1142)]⟩,
     ⟨(blockIndex 76), (blockIndex 201), mark76, mark201, template335, [
       (EN.Certificate.SharedKeys.v28886, maskMove391), (EN.Certificate.SharedKeys.v31611,
       maskMove1140)]⟩,
     ⟨(blockIndex 76), (blockIndex 202), mark76, mark202, template335, [
       (EN.Certificate.SharedKeys.v28859, maskMove391), (EN.Certificate.SharedKeys.v31599,
       maskMove1142)]⟩,
     ⟨(blockIndex 76), (blockIndex 203), mark76, mark203, template335, [
       (EN.Certificate.SharedKeys.v28899, maskMove391), (EN.Certificate.SharedKeys.v31617,
       maskMove1139)]⟩,
     ⟨(blockIndex 76), (blockIndex 204), mark76, mark204, template335, [
       (EN.Certificate.SharedKeys.v28905, maskMove391), (EN.Certificate.SharedKeys.v31618,
       maskMove1140)]⟩,
     ⟨(blockIndex 76), (blockIndex 205), mark76, mark205, template335, [
       (EN.Certificate.SharedKeys.v28906, maskMove391), (EN.Certificate.SharedKeys.v31620,
       maskMove1140)]⟩,
     ⟨(blockIndex 76), (blockIndex 206), mark76, mark206, template335, [
       (EN.Certificate.SharedKeys.v28907, maskMove391), (EN.Certificate.SharedKeys.v31621,
       maskMove1140)]⟩,
     ⟨(blockIndex 76), (blockIndex 207), mark76, mark207, template336, [
       (EN.Certificate.SharedKeys.v29420, maskMove404), (EN.Certificate.SharedKeys.v31934,
       maskMove1151)]⟩,
     ⟨(blockIndex 76), (blockIndex 208), mark76, mark208, template336, [
       (EN.Certificate.SharedKeys.v29431, maskMove404), (EN.Certificate.SharedKeys.v31945,
       maskMove1150)]⟩,
     ⟨(blockIndex 76), (blockIndex 209), mark76, mark209, template336, [
       (EN.Certificate.SharedKeys.v29458, maskMove404), (EN.Certificate.SharedKeys.v31961,
       maskMove1151)]⟩,
     ⟨(blockIndex 76), (blockIndex 210), mark76, mark210, template336, [
       (EN.Certificate.SharedKeys.v29450, maskMove404), (EN.Certificate.SharedKeys.v31954,
       maskMove1151)]⟩,
     ⟨(blockIndex 76), (blockIndex 211), mark76, mark211, template336, [
       (EN.Certificate.SharedKeys.v29471, maskMove404), (EN.Certificate.SharedKeys.v31973,
       maskMove1150)]⟩,
     ⟨(blockIndex 76), (blockIndex 212), mark76, mark212, template336, [
       (EN.Certificate.SharedKeys.v29477, maskMove404), (EN.Certificate.SharedKeys.v31974,
       maskMove1151)]⟩,
     ⟨(blockIndex 76), (blockIndex 213), mark76, mark213, template336, [
       (EN.Certificate.SharedKeys.v29465, maskMove404), (EN.Certificate.SharedKeys.v31967,
       maskMove1151)]⟩,
     ⟨(blockIndex 76), (blockIndex 214), mark76, mark214, template336, [
       (EN.Certificate.SharedKeys.v29478, maskMove404), (EN.Certificate.SharedKeys.v31976,
       maskMove1151)]⟩,
     ⟨(blockIndex 76), (blockIndex 215), mark76, mark215, template336, [
       (EN.Certificate.SharedKeys.v29479, maskMove404), (EN.Certificate.SharedKeys.v31977,
       maskMove1151)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives14336
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives14368


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0010

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 76), (blockIndex 216), mark76, mark216, template337, [
      (EN.Certificate.SharedKeys.v29577, maskMove407), (EN.Certificate.SharedKeys.v31996,
      maskMove1155)]⟩,
     ⟨(blockIndex 76), (blockIndex 217), mark76, mark217, template337, [
       (EN.Certificate.SharedKeys.v29600, maskMove407), (EN.Certificate.SharedKeys.v32006,
       maskMove1154)]⟩,
     ⟨(blockIndex 76), (blockIndex 218), mark76, mark218, template337, [
       (EN.Certificate.SharedKeys.v29627, maskMove407), (EN.Certificate.SharedKeys.v32014,
       maskMove1157)]⟩,
     ⟨(blockIndex 76), (blockIndex 219), mark76, mark219, template337, [
       (EN.Certificate.SharedKeys.v29619, maskMove407), (EN.Certificate.SharedKeys.v32012,
       maskMove1155)]⟩,
     ⟨(blockIndex 76), (blockIndex 220), mark76, mark220, template337, [
       (EN.Certificate.SharedKeys.v29589, maskMove407), (EN.Certificate.SharedKeys.v31998,
       maskMove1157)]⟩,
     ⟨(blockIndex 76), (blockIndex 221), mark76, mark221, template337, [
       (EN.Certificate.SharedKeys.v29640, maskMove407), (EN.Certificate.SharedKeys.v32022,
       maskMove1154)]⟩,
     ⟨(blockIndex 76), (blockIndex 222), mark76, mark222, template337, [
       (EN.Certificate.SharedKeys.v29646, maskMove407), (EN.Certificate.SharedKeys.v32023,
       maskMove1155)]⟩,
     ⟨(blockIndex 76), (blockIndex 223), mark76, mark223, template337, [
       (EN.Certificate.SharedKeys.v29634, maskMove407), (EN.Certificate.SharedKeys.v32018,
       maskMove1155)]⟩,
     ⟨(blockIndex 76), (blockIndex 224), mark76, mark224, template337, [
       (EN.Certificate.SharedKeys.v29647, maskMove407), (EN.Certificate.SharedKeys.v32025,
       maskMove1155)]⟩,
     ⟨(blockIndex 76), (blockIndex 225), mark76, mark225, template337, [
       (EN.Certificate.SharedKeys.v29648, maskMove407), (EN.Certificate.SharedKeys.v32026,
       maskMove1155)]⟩,
     ⟨(blockIndex 76), (blockIndex 226), mark76, mark226, template338, [
       (EN.Certificate.SharedKeys.v32424, maskMove509), (EN.Certificate.SharedKeys.v33670,
       maskMove1253)]⟩,
     ⟨(blockIndex 76), (blockIndex 227), mark76, mark227, template338, [
       (EN.Certificate.SharedKeys.v32434, maskMove508), (EN.Certificate.SharedKeys.v33691,
       maskMove1253)]⟩,
     ⟨(blockIndex 76), (blockIndex 228), mark76, mark228, template338, [
       (EN.Certificate.SharedKeys.v32441, maskMove509), (EN.Certificate.SharedKeys.v33700,
       maskMove1253)]⟩,
     ⟨(blockIndex 76), (blockIndex 229), mark76, mark229, template338, [
       (EN.Certificate.SharedKeys.v32447, maskMove509), (EN.Certificate.SharedKeys.v33708,
       maskMove1253)]⟩,
     ⟨(blockIndex 76), (blockIndex 230), mark76, mark230, template338, [
       (EN.Certificate.SharedKeys.v32460, maskMove508), (EN.Certificate.SharedKeys.v33731,
       maskMove1253)]⟩,
     ⟨(blockIndex 76), (blockIndex 231), mark76, mark231, template338, [
       (EN.Certificate.SharedKeys.v32461, maskMove509), (EN.Certificate.SharedKeys.v33732,
       maskMove1253)]⟩,
     ⟨(blockIndex 76), (blockIndex 232), mark76, mark232, template338, [
       (EN.Certificate.SharedKeys.v32452, maskMove509), (EN.Certificate.SharedKeys.v33721,
       maskMove1253)]⟩,
     ⟨(blockIndex 76), (blockIndex 233), mark76, mark233, template338, [
       (EN.Certificate.SharedKeys.v32456, maskMove509), (EN.Certificate.SharedKeys.v33726,
       maskMove1253)]⟩,
     ⟨(blockIndex 76), (blockIndex 234), mark76, mark234, template339, [
       (EN.Certificate.SharedKeys.v32482, maskMove512), (EN.Certificate.SharedKeys.v33761,
       maskMove1255)]⟩,
     ⟨(blockIndex 76), (blockIndex 235), mark76, mark235, template339, [
       (EN.Certificate.SharedKeys.v32492, maskMove511), (EN.Certificate.SharedKeys.v33782,
       maskMove1255)]⟩,
     ⟨(blockIndex 76), (blockIndex 236), mark76, mark236, template339, [
       (EN.Certificate.SharedKeys.v32499, maskMove512), (EN.Certificate.SharedKeys.v33791,
       maskMove1255)]⟩,
     ⟨(blockIndex 76), (blockIndex 237), mark76, mark237, template339, [
       (EN.Certificate.SharedKeys.v32505, maskMove512), (EN.Certificate.SharedKeys.v33799,
       maskMove1255)]⟩,
     ⟨(blockIndex 76), (blockIndex 238), mark76, mark238, template339, [
       (EN.Certificate.SharedKeys.v32473, maskMove512), (EN.Certificate.SharedKeys.v33749,
       maskMove1255)]⟩,
     ⟨(blockIndex 76), (blockIndex 239), mark76, mark239, template339, [
       (EN.Certificate.SharedKeys.v32518, maskMove511), (EN.Certificate.SharedKeys.v33822,
       maskMove1255)]⟩,
     ⟨(blockIndex 76), (blockIndex 240), mark76, mark240, template339, [
       (EN.Certificate.SharedKeys.v32519, maskMove512), (EN.Certificate.SharedKeys.v33823,
       maskMove1255)]⟩,
     ⟨(blockIndex 76), (blockIndex 241), mark76, mark241, template339, [
       (EN.Certificate.SharedKeys.v32510, maskMove512), (EN.Certificate.SharedKeys.v33812,
       maskMove1255)]⟩,
     ⟨(blockIndex 76), (blockIndex 242), mark76, mark242, template339, [
       (EN.Certificate.SharedKeys.v32514, maskMove512), (EN.Certificate.SharedKeys.v33817,
       maskMove1255)]⟩,
     ⟨(blockIndex 76), (blockIndex 243), mark76, mark243, template340, [
       (EN.Certificate.SharedKeys.v32965, maskMove519), (EN.Certificate.SharedKeys.v34204,
       maskMove1262)]⟩,
     ⟨(blockIndex 76), (blockIndex 244), mark76, mark244, template340, [
       (EN.Certificate.SharedKeys.v32976, maskMove518), (EN.Certificate.SharedKeys.v34227,
       maskMove1262)]⟩,
     ⟨(blockIndex 76), (blockIndex 245), mark76, mark245, template340, [
       (EN.Certificate.SharedKeys.v32984, maskMove519), (EN.Certificate.SharedKeys.v34237,
       maskMove1262)]⟩,
     ⟨(blockIndex 76), (blockIndex 246), mark76, mark246, template340, [
       (EN.Certificate.SharedKeys.v32991, maskMove519), (EN.Certificate.SharedKeys.v34246,
       maskMove1262)]⟩,
     ⟨(blockIndex 76), (blockIndex 247), mark76, mark247, template340, [
       (EN.Certificate.SharedKeys.v33010, maskMove518), (EN.Certificate.SharedKeys.v34277,
       maskMove1262)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives14368
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives1440


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0001

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 8), (blockIndex 132), mark8, mark132, template48, [
      (EN.Certificate.SharedKeys.v08513, maskMove36)]⟩,
     ⟨(blockIndex 8), (blockIndex 133), mark8, mark133, template49, [
       (EN.Certificate.SharedKeys.v09190, maskMove38)]⟩,
     ⟨(blockIndex 8), (blockIndex 134), mark8, mark134, template49, [
       (EN.Certificate.SharedKeys.v09223, maskMove38)]⟩,
     ⟨(blockIndex 8), (blockIndex 135), mark8, mark135, template49, [
       (EN.Certificate.SharedKeys.v09229, maskMove38)]⟩,
     ⟨(blockIndex 8), (blockIndex 136), mark8, mark136, template49, [
       (EN.Certificate.SharedKeys.v09236, maskMove38)]⟩,
     ⟨(blockIndex 8), (blockIndex 137), mark8, mark137, template49, [
       (EN.Certificate.SharedKeys.v09250, maskMove38)]⟩,
     ⟨(blockIndex 8), (blockIndex 138), mark8, mark138, template49, [
       (EN.Certificate.SharedKeys.v09257, maskMove38)]⟩,
     ⟨(blockIndex 8), (blockIndex 139), mark8, mark139, template49, [
       (EN.Certificate.SharedKeys.v09243, maskMove38)]⟩,
     ⟨(blockIndex 8), (blockIndex 140), mark8, mark140, template49, [
       (EN.Certificate.SharedKeys.v09264, maskMove38)]⟩,
     ⟨(blockIndex 8), (blockIndex 141), mark8, mark141, template49, [
       (EN.Certificate.SharedKeys.v09271, maskMove38)]⟩,
     ⟨(blockIndex 8), (blockIndex 142), mark8, mark142, template50, [
       (EN.Certificate.SharedKeys.v09375, maskMove40)]⟩,
     ⟨(blockIndex 8), (blockIndex 143), mark8, mark143, template50, [
       (EN.Certificate.SharedKeys.v09407, maskMove40)]⟩,
     ⟨(blockIndex 8), (blockIndex 144), mark8, mark144, template50, [
       (EN.Certificate.SharedKeys.v09412, maskMove40)]⟩,
     ⟨(blockIndex 8), (blockIndex 145), mark8, mark145, template50, [
       (EN.Certificate.SharedKeys.v09418, maskMove40)]⟩,
     ⟨(blockIndex 8), (blockIndex 146), mark8, mark146, template50, [
       (EN.Certificate.SharedKeys.v09375, maskMove42)]⟩,
     ⟨(blockIndex 8), (blockIndex 147), mark8, mark147, template50, [
       (EN.Certificate.SharedKeys.v09431, maskMove40)]⟩,
     ⟨(blockIndex 8), (blockIndex 148), mark8, mark148, template50, [
       (EN.Certificate.SharedKeys.v09438, maskMove40)]⟩,
     ⟨(blockIndex 8), (blockIndex 149), mark8, mark149, template50, [
       (EN.Certificate.SharedKeys.v09424, maskMove40)]⟩,
     ⟨(blockIndex 8), (blockIndex 150), mark8, mark150, template50, [
       (EN.Certificate.SharedKeys.v09431, maskMove42)]⟩,
     ⟨(blockIndex 8), (blockIndex 151), mark8, mark151, template50, [
       (EN.Certificate.SharedKeys.v09438, maskMove42)]⟩,
     ⟨(blockIndex 8), (blockIndex 152), mark8, mark152, template51, [
       (EN.Certificate.SharedKeys.v01478, maskMove0)]⟩,
     ⟨(blockIndex 8), (blockIndex 153), mark8, mark153, template52, [
       (EN.Certificate.SharedKeys.v07115, maskMove44)]⟩,
     ⟨(blockIndex 8), (blockIndex 154), mark8, mark154, template51, [
       (EN.Certificate.SharedKeys.v01536, maskMove0)]⟩,
     ⟨(blockIndex 8), (blockIndex 155), mark8, mark155, template52, [
       (EN.Certificate.SharedKeys.v07161, maskMove44)]⟩,
     ⟨(blockIndex 8), (blockIndex 156), mark8, mark156, template51, [
       (EN.Certificate.SharedKeys.v01553, maskMove0)]⟩,
     ⟨(blockIndex 8), (blockIndex 157), mark8, mark157, template52, [
       (EN.Certificate.SharedKeys.v07167, maskMove44)]⟩,
     ⟨(blockIndex 8), (blockIndex 158), mark8, mark158, template51, [
       (EN.Certificate.SharedKeys.v01573, maskMove0)]⟩,
     ⟨(blockIndex 8), (blockIndex 159), mark8, mark159, template52, [
       (EN.Certificate.SharedKeys.v07141, maskMove44)]⟩,
     ⟨(blockIndex 8), (blockIndex 160), mark8, mark160, template51, [
       (EN.Certificate.SharedKeys.v01594, maskMove0)]⟩,
     ⟨(blockIndex 8), (blockIndex 161), mark8, mark161, template52, [
       (EN.Certificate.SharedKeys.v07174, maskMove44)]⟩,
     ⟨(blockIndex 8), (blockIndex 162), mark8, mark162, template51, [
       (EN.Certificate.SharedKeys.v01615, maskMove0)]⟩,
     ⟨(blockIndex 8), (blockIndex 163), mark8, mark163, template52, [
       (EN.Certificate.SharedKeys.v07181, maskMove44)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives1440
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives14400


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0010

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 76), (blockIndex 248), mark76, mark248, template340, [
      (EN.Certificate.SharedKeys.v33011, maskMove519), (EN.Certificate.SharedKeys.v34278,
      maskMove1262)]⟩,
     ⟨(blockIndex 76), (blockIndex 249), mark76, mark249, template340, [
       (EN.Certificate.SharedKeys.v32997, maskMove519), (EN.Certificate.SharedKeys.v34254,
       maskMove1262)]⟩,
     ⟨(blockIndex 76), (blockIndex 250), mark76, mark250, template340, [
       (EN.Certificate.SharedKeys.v33002, maskMove519), (EN.Certificate.SharedKeys.v34267,
       maskMove1262)]⟩,
     ⟨(blockIndex 76), (blockIndex 251), mark76, mark251, template340, [
       (EN.Certificate.SharedKeys.v33006, maskMove519), (EN.Certificate.SharedKeys.v34272,
       maskMove1262)]⟩,
     ⟨(blockIndex 76), (blockIndex 252), mark76, mark252, template341, [
       (EN.Certificate.SharedKeys.v33034, maskMove522), (EN.Certificate.SharedKeys.v34309,
       maskMove1265)]⟩,
     ⟨(blockIndex 76), (blockIndex 253), mark76, mark253, template341, [
       (EN.Certificate.SharedKeys.v33045, maskMove521), (EN.Certificate.SharedKeys.v34332,
       maskMove1265)]⟩,
     ⟨(blockIndex 76), (blockIndex 254), mark76, mark254, template341, [
       (EN.Certificate.SharedKeys.v33053, maskMove522), (EN.Certificate.SharedKeys.v34342,
       maskMove1265)]⟩,
     ⟨(blockIndex 76), (blockIndex 255), mark76, mark255, template341, [
       (EN.Certificate.SharedKeys.v33060, maskMove522), (EN.Certificate.SharedKeys.v34351,
       maskMove1265)]⟩,
     ⟨(blockIndex 76), (blockIndex 256), mark76, mark256, template341, [
       (EN.Certificate.SharedKeys.v33024, maskMove522), (EN.Certificate.SharedKeys.v34296,
       maskMove1265)]⟩,
     ⟨(blockIndex 76), (blockIndex 257), mark76, mark257, template341, [
       (EN.Certificate.SharedKeys.v33079, maskMove521), (EN.Certificate.SharedKeys.v34382,
       maskMove1265)]⟩,
     ⟨(blockIndex 76), (blockIndex 258), mark76, mark258, template341, [
       (EN.Certificate.SharedKeys.v33080, maskMove522), (EN.Certificate.SharedKeys.v34383,
       maskMove1265)]⟩,
     ⟨(blockIndex 76), (blockIndex 259), mark76, mark259, template341, [
       (EN.Certificate.SharedKeys.v33066, maskMove522), (EN.Certificate.SharedKeys.v34359,
       maskMove1265)]⟩,
     ⟨(blockIndex 76), (blockIndex 260), mark76, mark260, template341, [
       (EN.Certificate.SharedKeys.v33071, maskMove522), (EN.Certificate.SharedKeys.v34372,
       maskMove1265)]⟩,
     ⟨(blockIndex 76), (blockIndex 261), mark76, mark261, template341, [
       (EN.Certificate.SharedKeys.v33075, maskMove522), (EN.Certificate.SharedKeys.v34377,
       maskMove1265)]⟩,
     ⟨(blockIndex 76), (blockIndex 262), mark76, mark262, template342, [
       (EN.Certificate.SharedKeys.v33671, maskMove557), (EN.Certificate.SharedKeys.v34467,
       maskMove1326)]⟩,
     ⟨(blockIndex 76), (blockIndex 263), mark76, mark263, template342, [
       (EN.Certificate.SharedKeys.v33682, maskMove557), (EN.Certificate.SharedKeys.v34479,
       maskMove1325)]⟩,
     ⟨(blockIndex 76), (blockIndex 264), mark76, mark264, template342, [
       (EN.Certificate.SharedKeys.v33701, maskMove557), (EN.Certificate.SharedKeys.v34487,
       maskMove1326)]⟩,
     ⟨(blockIndex 76), (blockIndex 265), mark76, mark265, template342, [
       (EN.Certificate.SharedKeys.v33709, maskMove557), (EN.Certificate.SharedKeys.v34494,
       maskMove1326)]⟩,
     ⟨(blockIndex 76), (blockIndex 266), mark76, mark266, template342, [
       (EN.Certificate.SharedKeys.v33731, maskMove557), (EN.Certificate.SharedKeys.v34515,
       maskMove1325)]⟩,
     ⟨(blockIndex 76), (blockIndex 267), mark76, mark267, template342, [
       (EN.Certificate.SharedKeys.v33735, maskMove557), (EN.Certificate.SharedKeys.v34516,
       maskMove1326)]⟩,
     ⟨(blockIndex 76), (blockIndex 268), mark76, mark268, template342, [
       (EN.Certificate.SharedKeys.v33716, maskMove557), (EN.Certificate.SharedKeys.v34502,
       maskMove1325)]⟩,
     ⟨(blockIndex 76), (blockIndex 269), mark76, mark269, template342, [
       (EN.Certificate.SharedKeys.v33722, maskMove557), (EN.Certificate.SharedKeys.v34507,
       maskMove1326)]⟩,
     ⟨(blockIndex 76), (blockIndex 270), mark76, mark270, template342, [
       (EN.Certificate.SharedKeys.v33727, maskMove557), (EN.Certificate.SharedKeys.v34511,
       maskMove1326)]⟩,
     ⟨(blockIndex 76), (blockIndex 271), mark76, mark271, template343, [
       (EN.Certificate.SharedKeys.v33762, maskMove559), (EN.Certificate.SharedKeys.v34539,
       maskMove1329)]⟩,
     ⟨(blockIndex 76), (blockIndex 272), mark76, mark272, template343, [
       (EN.Certificate.SharedKeys.v33773, maskMove559), (EN.Certificate.SharedKeys.v34551,
       maskMove1328)]⟩,
     ⟨(blockIndex 76), (blockIndex 273), mark76, mark273, template343, [
       (EN.Certificate.SharedKeys.v33792, maskMove559), (EN.Certificate.SharedKeys.v34559,
       maskMove1329)]⟩,
     ⟨(blockIndex 76), (blockIndex 274), mark76, mark274, template343, [
       (EN.Certificate.SharedKeys.v33800, maskMove559), (EN.Certificate.SharedKeys.v34566,
       maskMove1329)]⟩,
     ⟨(blockIndex 76), (blockIndex 275), mark76, mark275, template343, [
       (EN.Certificate.SharedKeys.v33750, maskMove559), (EN.Certificate.SharedKeys.v34529,
       maskMove1329)]⟩,
     ⟨(blockIndex 76), (blockIndex 276), mark76, mark276, template343, [
       (EN.Certificate.SharedKeys.v33822, maskMove559), (EN.Certificate.SharedKeys.v34587,
       maskMove1328)]⟩,
     ⟨(blockIndex 76), (blockIndex 277), mark76, mark277, template343, [
       (EN.Certificate.SharedKeys.v33826, maskMove559), (EN.Certificate.SharedKeys.v34588,
       maskMove1329)]⟩,
     ⟨(blockIndex 76), (blockIndex 278), mark76, mark278, template343, [
       (EN.Certificate.SharedKeys.v33807, maskMove559), (EN.Certificate.SharedKeys.v34574,
       maskMove1328)]⟩,
     ⟨(blockIndex 76), (blockIndex 279), mark76, mark279, template343, [
       (EN.Certificate.SharedKeys.v33813, maskMove559), (EN.Certificate.SharedKeys.v34579,
       maskMove1329)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives14400
end
end
end

section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives14432


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0010

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 76), (blockIndex 280), mark76, mark280, template343, [
      (EN.Certificate.SharedKeys.v33818, maskMove559), (EN.Certificate.SharedKeys.v34583,
      maskMove1329)]⟩,
     ⟨(blockIndex 76), (blockIndex 281), mark76, mark281, template344, [
       (EN.Certificate.SharedKeys.v34205, maskMove568), (EN.Certificate.SharedKeys.v34601,
       maskMove1342)]⟩,
     ⟨(blockIndex 76), (blockIndex 282), mark76, mark282, template344, [
       (EN.Certificate.SharedKeys.v34217, maskMove568), (EN.Certificate.SharedKeys.v34613,
       maskMove1341)]⟩,
     ⟨(blockIndex 76), (blockIndex 283), mark76, mark283, template344, [
       (EN.Certificate.SharedKeys.v34238, maskMove568), (EN.Certificate.SharedKeys.v34620,
       maskMove1342)]⟩,
     ⟨(blockIndex 76), (blockIndex 284), mark76, mark284, template344, [
       (EN.Certificate.SharedKeys.v34247, maskMove568), (EN.Certificate.SharedKeys.v34625,
       maskMove1342)]⟩,
     ⟨(blockIndex 76), (blockIndex 285), mark76, mark285, template344, [
       (EN.Certificate.SharedKeys.v34277, maskMove568), (EN.Certificate.SharedKeys.v34629,
       maskMove1341)]⟩,
     ⟨(blockIndex 76), (blockIndex 286), mark76, mark286, template344, [
       (EN.Certificate.SharedKeys.v34281, maskMove568), (EN.Certificate.SharedKeys.v34630,
       maskMove1342)]⟩,
     ⟨(blockIndex 76), (blockIndex 287), mark76, mark287, template344, [
       (EN.Certificate.SharedKeys.v34255, maskMove568), (EN.Certificate.SharedKeys.v34601,
       maskMove1344)]⟩,
     ⟨(blockIndex 76), (blockIndex 288), mark76, mark288, template344, [
       (EN.Certificate.SharedKeys.v34262, maskMove568), (EN.Certificate.SharedKeys.v34613,
       maskMove1343)]⟩,
     ⟨(blockIndex 76), (blockIndex 289), mark76, mark289, template344, [
       (EN.Certificate.SharedKeys.v34268, maskMove568), (EN.Certificate.SharedKeys.v34620,
       maskMove1344)]⟩,
     ⟨(blockIndex 76), (blockIndex 290), mark76, mark290, template344, [
       (EN.Certificate.SharedKeys.v34273, maskMove568), (EN.Certificate.SharedKeys.v34625,
       maskMove1344)]⟩,
     ⟨(blockIndex 76), (blockIndex 291), mark76, mark291, template345, [
       (EN.Certificate.SharedKeys.v34310, maskMove571), (EN.Certificate.SharedKeys.v34651,
       maskMove1347)]⟩,
     ⟨(blockIndex 76), (blockIndex 292), mark76, mark292, template345, [
       (EN.Certificate.SharedKeys.v34322, maskMove571), (EN.Certificate.SharedKeys.v34663,
       maskMove1346)]⟩,
     ⟨(blockIndex 76), (blockIndex 293), mark76, mark293, template345, [
       (EN.Certificate.SharedKeys.v34343, maskMove571), (EN.Certificate.SharedKeys.v34670,
       maskMove1347)]⟩,
     ⟨(blockIndex 76), (blockIndex 294), mark76, mark294, template345, [
       (EN.Certificate.SharedKeys.v34352, maskMove571), (EN.Certificate.SharedKeys.v34675,
       maskMove1347)]⟩,
     ⟨(blockIndex 76), (blockIndex 295), mark76, mark295, template345, [
       (EN.Certificate.SharedKeys.v34297, maskMove571), (EN.Certificate.SharedKeys.v34640,
       maskMove1347)]⟩,
     ⟨(blockIndex 76), (blockIndex 296), mark76, mark296, template345, [
       (EN.Certificate.SharedKeys.v34382, maskMove571), (EN.Certificate.SharedKeys.v34679,
       maskMove1346)]⟩,
     ⟨(blockIndex 76), (blockIndex 297), mark76, mark297, template345, [
       (EN.Certificate.SharedKeys.v34386, maskMove571), (EN.Certificate.SharedKeys.v34680,
       maskMove1347)]⟩,
     ⟨(blockIndex 76), (blockIndex 298), mark76, mark298, template345, [
       (EN.Certificate.SharedKeys.v34360, maskMove571), (EN.Certificate.SharedKeys.v34651,
       maskMove1349)]⟩,
     ⟨(blockIndex 76), (blockIndex 299), mark76, mark299, template345, [
       (EN.Certificate.SharedKeys.v34367, maskMove571), (EN.Certificate.SharedKeys.v34663,
       maskMove1348)]⟩,
     ⟨(blockIndex 76), (blockIndex 300), mark76, mark300, template345, [
       (EN.Certificate.SharedKeys.v34373, maskMove571), (EN.Certificate.SharedKeys.v34670,
       maskMove1349)]⟩,
     ⟨(blockIndex 76), (blockIndex 301), mark76, mark301, template345, [
       (EN.Certificate.SharedKeys.v34378, maskMove571), (EN.Certificate.SharedKeys.v34675,
       maskMove1349)]⟩,
     ⟨(blockIndex 77), (blockIndex 77), mark77, mark77, template323, [
       (EN.Certificate.SharedKeys.v19894, maskMove154), (EN.Certificate.SharedKeys.v23481,
       maskMove898)]⟩,
     ⟨(blockIndex 77), (blockIndex 115), mark77, mark115, template324, [
       (EN.Certificate.SharedKeys.v24454, maskMove192), (EN.Certificate.SharedKeys.v27289,
       maskMove940)]⟩,
     ⟨(blockIndex 77), (blockIndex 116), mark77, mark116, template325, [
       (EN.Certificate.SharedKeys.v26233, maskMove241), (EN.Certificate.SharedKeys.v30667,
       maskMove986)]⟩,
     ⟨(blockIndex 77), (blockIndex 117), mark77, mark117, template325, [
       (EN.Certificate.SharedKeys.v26223, maskMove241), (EN.Certificate.SharedKeys.v30678,
       maskMove986)]⟩,
     ⟨(blockIndex 77), (blockIndex 118), mark77, mark118, template325, [
       (EN.Certificate.SharedKeys.v26242, maskMove241), (EN.Certificate.SharedKeys.v30685,
       maskMove986)]⟩,
     ⟨(blockIndex 77), (blockIndex 119), mark77, mark119, template325, [
       (EN.Certificate.SharedKeys.v26257, maskMove241), (EN.Certificate.SharedKeys.v30691,
       maskMove986)]⟩,
     ⟨(blockIndex 77), (blockIndex 120), mark77, mark120, template325, [
       (EN.Certificate.SharedKeys.v26263, maskMove241), (EN.Certificate.SharedKeys.v30698,
       maskMove986)]⟩,
     ⟨(blockIndex 77), (blockIndex 121), mark77, mark121, template325, [
       (EN.Certificate.SharedKeys.v26273, maskMove241), (EN.Certificate.SharedKeys.v30702,
       maskMove986)]⟩,
     ⟨(blockIndex 77), (blockIndex 122), mark77, mark122, template325, [
       (EN.Certificate.SharedKeys.v26268, maskMove241), (EN.Certificate.SharedKeys.v30706,
       maskMove986)]⟩,
     ⟨(blockIndex 77), (blockIndex 123), mark77, mark123, template325, [
       (EN.Certificate.SharedKeys.v26275, maskMove241), (EN.Certificate.SharedKeys.v30708,
       maskMove986)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives14432
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives14464


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0010

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 77), (blockIndex 124), mark77, mark124, template326, [
      (EN.Certificate.SharedKeys.v26392, maskMove244), (EN.Certificate.SharedKeys.v30719,
      maskMove990)]⟩,
     ⟨(blockIndex 77), (blockIndex 125), mark77, mark125, template326, [
       (EN.Certificate.SharedKeys.v26390, maskMove245), (EN.Certificate.SharedKeys.v30727,
       maskMove990)]⟩,
     ⟨(blockIndex 77), (blockIndex 126), mark77, mark126, template326, [
       (EN.Certificate.SharedKeys.v26400, maskMove245), (EN.Certificate.SharedKeys.v30732,
       maskMove990)]⟩,
     ⟨(blockIndex 77), (blockIndex 127), mark77, mark127, template326, [
       (EN.Certificate.SharedKeys.v26413, maskMove245), (EN.Certificate.SharedKeys.v30736,
       maskMove990)]⟩,
     ⟨(blockIndex 77), (blockIndex 128), mark77, mark128, template326, [
       (EN.Certificate.SharedKeys.v26402, maskMove244), (EN.Certificate.SharedKeys.v30719,
       maskMove992)]⟩,
     ⟨(blockIndex 77), (blockIndex 129), mark77, mark129, template326, [
       (EN.Certificate.SharedKeys.v26417, maskMove245), (EN.Certificate.SharedKeys.v30743,
       maskMove990)]⟩,
     ⟨(blockIndex 77), (blockIndex 130), mark77, mark130, template326, [
       (EN.Certificate.SharedKeys.v26422, maskMove244), (EN.Certificate.SharedKeys.v30746,
       maskMove990)]⟩,
     ⟨(blockIndex 77), (blockIndex 131), mark77, mark131, template326, [
       (EN.Certificate.SharedKeys.v26420, maskMove245), (EN.Certificate.SharedKeys.v30743,
       maskMove992)]⟩,
     ⟨(blockIndex 77), (blockIndex 132), mark77, mark132, template326, [
       (EN.Certificate.SharedKeys.v26426, maskMove245), (EN.Certificate.SharedKeys.v30746,
       maskMove992)]⟩,
     ⟨(blockIndex 77), (blockIndex 133), mark77, mark133, template327, [
       (EN.Certificate.SharedKeys.v27128, maskMove254), (EN.Certificate.SharedKeys.v31194,
       maskMove1001)]⟩,
     ⟨(blockIndex 77), (blockIndex 134), mark77, mark134, template327, [
       (EN.Certificate.SharedKeys.v27139, maskMove254), (EN.Certificate.SharedKeys.v31206,
       maskMove1001)]⟩,
     ⟨(blockIndex 77), (blockIndex 135), mark77, mark135, template327, [
       (EN.Certificate.SharedKeys.v27149, maskMove254), (EN.Certificate.SharedKeys.v31214,
       maskMove1001)]⟩,
     ⟨(blockIndex 77), (blockIndex 136), mark77, mark136, template327, [
       (EN.Certificate.SharedKeys.v27166, maskMove254), (EN.Certificate.SharedKeys.v31221,
       maskMove1001)]⟩,
     ⟨(blockIndex 77), (blockIndex 137), mark77, mark137, template327, [
       (EN.Certificate.SharedKeys.v27173, maskMove254), (EN.Certificate.SharedKeys.v31234,
       maskMove1001)]⟩,
     ⟨(blockIndex 77), (blockIndex 138), mark77, mark138, template327, [
       (EN.Certificate.SharedKeys.v27184, maskMove254), (EN.Certificate.SharedKeys.v31238,
       maskMove1001)]⟩,
     ⟨(blockIndex 77), (blockIndex 139), mark77, mark139, template327, [
       (EN.Certificate.SharedKeys.v27179, maskMove254), (EN.Certificate.SharedKeys.v31227,
       maskMove1001)]⟩,
     ⟨(blockIndex 77), (blockIndex 140), mark77, mark140, template327, [
       (EN.Certificate.SharedKeys.v27191, maskMove254), (EN.Certificate.SharedKeys.v31242,
       maskMove1001)]⟩,
     ⟨(blockIndex 77), (blockIndex 141), mark77, mark141, template327, [
       (EN.Certificate.SharedKeys.v27194, maskMove254), (EN.Certificate.SharedKeys.v31244,
       maskMove1001)]⟩,
     ⟨(blockIndex 77), (blockIndex 142), mark77, mark142, template328, [
       (EN.Certificate.SharedKeys.v27246, maskMove256), (EN.Certificate.SharedKeys.v31256,
       maskMove1005)]⟩,
     ⟨(blockIndex 77), (blockIndex 143), mark77, mark143, template328, [
       (EN.Certificate.SharedKeys.v27257, maskMove256), (EN.Certificate.SharedKeys.v31265,
       maskMove1005)]⟩,
     ⟨(blockIndex 77), (blockIndex 144), mark77, mark144, template328, [
       (EN.Certificate.SharedKeys.v27267, maskMove256), (EN.Certificate.SharedKeys.v31271,
       maskMove1005)]⟩,
     ⟨(blockIndex 77), (blockIndex 145), mark77, mark145, template328, [
       (EN.Certificate.SharedKeys.v27273, maskMove256), (EN.Certificate.SharedKeys.v31276,
       maskMove1005)]⟩,
     ⟨(blockIndex 77), (blockIndex 146), mark77, mark146, template328, [
       (EN.Certificate.SharedKeys.v27258, maskMove257), (EN.Certificate.SharedKeys.v31256,
       maskMove1007)]⟩,
     ⟨(blockIndex 77), (blockIndex 147), mark77, mark147, template328, [
       (EN.Certificate.SharedKeys.v27279, maskMove256), (EN.Certificate.SharedKeys.v31287,
       maskMove1005)]⟩,
     ⟨(blockIndex 77), (blockIndex 148), mark77, mark148, template328, [
       (EN.Certificate.SharedKeys.v27284, maskMove256), (EN.Certificate.SharedKeys.v31290,
       maskMove1005)]⟩,
     ⟨(blockIndex 77), (blockIndex 149), mark77, mark149, template328, [
       (EN.Certificate.SharedKeys.v27280, maskMove257), (EN.Certificate.SharedKeys.v31280,
       maskMove1005)]⟩,
     ⟨(blockIndex 77), (blockIndex 150), mark77, mark150, template328, [
       (EN.Certificate.SharedKeys.v27287, maskMove256), (EN.Certificate.SharedKeys.v31287,
       maskMove1007)]⟩,
     ⟨(blockIndex 77), (blockIndex 151), mark77, mark151, template328, [
       (EN.Certificate.SharedKeys.v27289, maskMove256), (EN.Certificate.SharedKeys.v31290,
       maskMove1007)]⟩,
     ⟨(blockIndex 77), (blockIndex 152), mark77, mark152, template329, [
       (EN.Certificate.SharedKeys.v06850, maskMove20)]⟩,
     ⟨(blockIndex 77), (blockIndex 153), mark77, mark153, template330, [
       (EN.Certificate.SharedKeys.v25093, maskMove340), (EN.Certificate.SharedKeys.v28719,
       maskMove1086)]⟩,
     ⟨(blockIndex 77), (blockIndex 154), mark77, mark154, template329, [
       (EN.Certificate.SharedKeys.v06904, maskMove20)]⟩,
     ⟨(blockIndex 77), (blockIndex 155), mark77, mark155, template330, [
       (EN.Certificate.SharedKeys.v25108, maskMove340), (EN.Certificate.SharedKeys.v28738,
       maskMove1086)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives14464
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives14496


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0010

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 77), (blockIndex 156), mark77, mark156, template329, [
      (EN.Certificate.SharedKeys.v06936, maskMove20)]⟩,
     ⟨(blockIndex 77), (blockIndex 157), mark77, mark157, template330, [
       (EN.Certificate.SharedKeys.v25113, maskMove340), (EN.Certificate.SharedKeys.v28753,
       maskMove1086)]⟩,
     ⟨(blockIndex 77), (blockIndex 158), mark77, mark158, template329, [
       (EN.Certificate.SharedKeys.v06961, maskMove20)]⟩,
     ⟨(blockIndex 77), (blockIndex 159), mark77, mark159, template330, [
       (EN.Certificate.SharedKeys.v25100, maskMove340), (EN.Certificate.SharedKeys.v28746,
       maskMove1086)]⟩,
     ⟨(blockIndex 77), (blockIndex 160), mark77, mark160, template329, [
       (EN.Certificate.SharedKeys.v06987, maskMove20)]⟩,
     ⟨(blockIndex 77), (blockIndex 161), mark77, mark161, template330, [
       (EN.Certificate.SharedKeys.v25118, maskMove340), (EN.Certificate.SharedKeys.v28764,
       maskMove1086)]⟩,
     ⟨(blockIndex 77), (blockIndex 162), mark77, mark162, template329, [
       (EN.Certificate.SharedKeys.v07000, maskMove20)]⟩,
     ⟨(blockIndex 77), (blockIndex 163), mark77, mark163, template330, [
       (EN.Certificate.SharedKeys.v25121, maskMove340), (EN.Certificate.SharedKeys.v28768,
       maskMove1086)]⟩,
     ⟨(blockIndex 77), (blockIndex 164), mark77, mark164, template330, [
       (EN.Certificate.SharedKeys.v25123, maskMove340), (EN.Certificate.SharedKeys.v28773,
       maskMove1086)]⟩,
     ⟨(blockIndex 77), (blockIndex 165), mark77, mark165, template331, [
       (EN.Certificate.SharedKeys.v25277, maskMove344), (EN.Certificate.SharedKeys.v28852,
       maskMove1088)]⟩,
     ⟨(blockIndex 77), (blockIndex 166), mark77, mark166, template331, [
       (EN.Certificate.SharedKeys.v25293, maskMove344), (EN.Certificate.SharedKeys.v28882,
       maskMove1088)]⟩,
     ⟨(blockIndex 77), (blockIndex 167), mark77, mark167, template331, [
       (EN.Certificate.SharedKeys.v25298, maskMove344), (EN.Certificate.SharedKeys.v28897,
       maskMove1088)]⟩,
     ⟨(blockIndex 77), (blockIndex 168), mark77, mark168, template331, [
       (EN.Certificate.SharedKeys.v25285, maskMove344), (EN.Certificate.SharedKeys.v28890,
       maskMove1088)]⟩,
     ⟨(blockIndex 77), (blockIndex 169), mark77, mark169, template331, [
       (EN.Certificate.SharedKeys.v25285, maskMove345), (EN.Certificate.SharedKeys.v28863,
       maskMove1088)]⟩,
     ⟨(blockIndex 77), (blockIndex 170), mark77, mark170, template331, [
       (EN.Certificate.SharedKeys.v25303, maskMove344), (EN.Certificate.SharedKeys.v28908,
       maskMove1088)]⟩,
     ⟨(blockIndex 77), (blockIndex 171), mark77, mark171, template331, [
       (EN.Certificate.SharedKeys.v25306, maskMove344), (EN.Certificate.SharedKeys.v28912,
       maskMove1088)]⟩,
     ⟨(blockIndex 77), (blockIndex 172), mark77, mark172, template331, [
       (EN.Certificate.SharedKeys.v25308, maskMove344), (EN.Certificate.SharedKeys.v28917,
       maskMove1088)]⟩,
     ⟨(blockIndex 77), (blockIndex 173), mark77, mark173, template332, [
       (EN.Certificate.SharedKeys.v25456, maskMove355), (EN.Certificate.SharedKeys.v29424,
       maskMove1095)]⟩,
     ⟨(blockIndex 77), (blockIndex 174), mark77, mark174, template332, [
       (EN.Certificate.SharedKeys.v25466, maskMove355), (EN.Certificate.SharedKeys.v29445,
       maskMove1095)]⟩,
     ⟨(blockIndex 77), (blockIndex 175), mark77, mark175, template332, [
       (EN.Certificate.SharedKeys.v25476, maskMove355), (EN.Certificate.SharedKeys.v29462,
       maskMove1095)]⟩,
     ⟨(blockIndex 77), (blockIndex 176), mark77, mark176, template332, [
       (EN.Certificate.SharedKeys.v25472, maskMove355), (EN.Certificate.SharedKeys.v29454,
       maskMove1095)]⟩,
     ⟨(blockIndex 77), (blockIndex 177), mark77, mark177, template332, [
       (EN.Certificate.SharedKeys.v25466, maskMove357), (EN.Certificate.SharedKeys.v29480,
       maskMove1095)]⟩,
     ⟨(blockIndex 77), (blockIndex 178), mark77, mark178, template332, [
       (EN.Certificate.SharedKeys.v25476, maskMove357), (EN.Certificate.SharedKeys.v29484,
       maskMove1095)]⟩,
     ⟨(blockIndex 77), (blockIndex 179), mark77, mark179, template332, [
       (EN.Certificate.SharedKeys.v25472, maskMove357), (EN.Certificate.SharedKeys.v29469,
       maskMove1095)]⟩,
     ⟨(blockIndex 77), (blockIndex 180), mark77, mark180, template332, [
       (EN.Certificate.SharedKeys.v25478, maskMove355), (EN.Certificate.SharedKeys.v29489,
       maskMove1095)]⟩,
     ⟨(blockIndex 77), (blockIndex 181), mark77, mark181, template333, [
       (EN.Certificate.SharedKeys.v25537, maskMove361), (EN.Certificate.SharedKeys.v29581,
       maskMove1097)]⟩,
     ⟨(blockIndex 77), (blockIndex 182), mark77, mark182, template333, [
       (EN.Certificate.SharedKeys.v25556, maskMove361), (EN.Certificate.SharedKeys.v29614,
       maskMove1097)]⟩,
     ⟨(blockIndex 77), (blockIndex 183), mark77, mark183, template333, [
       (EN.Certificate.SharedKeys.v25569, maskMove361), (EN.Certificate.SharedKeys.v29631,
       maskMove1097)]⟩,
     ⟨(blockIndex 77), (blockIndex 184), mark77, mark184, template333, [
       (EN.Certificate.SharedKeys.v25563, maskMove361), (EN.Certificate.SharedKeys.v29623,
       maskMove1097)]⟩,
     ⟨(blockIndex 77), (blockIndex 185), mark77, mark185, template333, [
       (EN.Certificate.SharedKeys.v25546, maskMove361), (EN.Certificate.SharedKeys.v29593,
       maskMove1097)]⟩,
     ⟨(blockIndex 77), (blockIndex 186), mark77, mark186, template333, [
       (EN.Certificate.SharedKeys.v25579, maskMove361), (EN.Certificate.SharedKeys.v29649,
       maskMove1097)]⟩,
     ⟨(blockIndex 77), (blockIndex 187), mark77, mark187, template333, [
       (EN.Certificate.SharedKeys.v25582, maskMove361), (EN.Certificate.SharedKeys.v29653,
       maskMove1097)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives14496
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives14528


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0010

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 77), (blockIndex 188), mark77, mark188, template333, [
      (EN.Certificate.SharedKeys.v25574, maskMove361), (EN.Certificate.SharedKeys.v29638,
      maskMove1097)]⟩,
     ⟨(blockIndex 77), (blockIndex 189), mark77, mark189, template333, [
       (EN.Certificate.SharedKeys.v25584, maskMove361), (EN.Certificate.SharedKeys.v29658,
       maskMove1097)]⟩,
     ⟨(blockIndex 77), (blockIndex 190), mark77, mark190, template334, [
       (EN.Certificate.SharedKeys.v28719, maskMove389), (EN.Certificate.SharedKeys.v31549,
       maskMove1135)]⟩,
     ⟨(blockIndex 77), (blockIndex 191), mark77, mark191, template334, [
       (EN.Certificate.SharedKeys.v28729, maskMove389), (EN.Certificate.SharedKeys.v31560,
       maskMove1135)]⟩,
     ⟨(blockIndex 77), (blockIndex 192), mark77, mark192, template334, [
       (EN.Certificate.SharedKeys.v28753, maskMove389), (EN.Certificate.SharedKeys.v31573,
       maskMove1135)]⟩,
     ⟨(blockIndex 77), (blockIndex 193), mark77, mark193, template334, [
       (EN.Certificate.SharedKeys.v28746, maskMove389), (EN.Certificate.SharedKeys.v31567,
       maskMove1135)]⟩,
     ⟨(blockIndex 77), (blockIndex 194), mark77, mark194, template334, [
       (EN.Certificate.SharedKeys.v28759, maskMove389), (EN.Certificate.SharedKeys.v31580,
       maskMove1135)]⟩,
     ⟨(blockIndex 77), (blockIndex 195), mark77, mark195, template334, [
       (EN.Certificate.SharedKeys.v28768, maskMove389), (EN.Certificate.SharedKeys.v31584,
       maskMove1135)]⟩,
     ⟨(blockIndex 77), (blockIndex 196), mark77, mark196, template334, [
       (EN.Certificate.SharedKeys.v28771, maskMove389), (EN.Certificate.SharedKeys.v31588,
       maskMove1135)]⟩,
     ⟨(blockIndex 77), (blockIndex 197), mark77, mark197, template334, [
       (EN.Certificate.SharedKeys.v28773, maskMove389), (EN.Certificate.SharedKeys.v31590,
       maskMove1135)]⟩,
     ⟨(blockIndex 77), (blockIndex 198), mark77, mark198, template335, [
       (EN.Certificate.SharedKeys.v28852, maskMove391), (EN.Certificate.SharedKeys.v31601,
       maskMove1139)]⟩,
     ⟨(blockIndex 77), (blockIndex 199), mark77, mark199, template335, [
       (EN.Certificate.SharedKeys.v28873, maskMove391), (EN.Certificate.SharedKeys.v31608,
       maskMove1139)]⟩,
     ⟨(blockIndex 77), (blockIndex 200), mark77, mark200, template335, [
       (EN.Certificate.SharedKeys.v28897, maskMove391), (EN.Certificate.SharedKeys.v31615,
       maskMove1141)]⟩,
     ⟨(blockIndex 77), (blockIndex 201), mark77, mark201, template335, [
       (EN.Certificate.SharedKeys.v28890, maskMove391), (EN.Certificate.SharedKeys.v31615,
       maskMove1139)]⟩,
     ⟨(blockIndex 77), (blockIndex 202), mark77, mark202, template335, [
       (EN.Certificate.SharedKeys.v28863, maskMove391), (EN.Certificate.SharedKeys.v31601,
       maskMove1141)]⟩,
     ⟨(blockIndex 77), (blockIndex 203), mark77, mark203, template335, [
       (EN.Certificate.SharedKeys.v28903, maskMove391), (EN.Certificate.SharedKeys.v31622,
       maskMove1139)]⟩,
     ⟨(blockIndex 77), (blockIndex 204), mark77, mark204, template335, [
       (EN.Certificate.SharedKeys.v28912, maskMove391), (EN.Certificate.SharedKeys.v31625,
       maskMove1139)]⟩,
     ⟨(blockIndex 77), (blockIndex 205), mark77, mark205, template335, [
       (EN.Certificate.SharedKeys.v28915, maskMove391), (EN.Certificate.SharedKeys.v31622,
       maskMove1141)]⟩,
     ⟨(blockIndex 77), (blockIndex 206), mark77, mark206, template335, [
       (EN.Certificate.SharedKeys.v28917, maskMove391), (EN.Certificate.SharedKeys.v31625,
       maskMove1141)]⟩,
     ⟨(blockIndex 77), (blockIndex 207), mark77, mark207, template336, [
       (EN.Certificate.SharedKeys.v29424, maskMove404), (EN.Certificate.SharedKeys.v31938,
       maskMove1150)]⟩,
     ⟨(blockIndex 77), (blockIndex 208), mark77, mark208, template336, [
       (EN.Certificate.SharedKeys.v29435, maskMove404), (EN.Certificate.SharedKeys.v31950,
       maskMove1150)]⟩,
     ⟨(blockIndex 77), (blockIndex 209), mark77, mark209, template336, [
       (EN.Certificate.SharedKeys.v29462, maskMove404), (EN.Certificate.SharedKeys.v31965,
       maskMove1150)]⟩,
     ⟨(blockIndex 77), (blockIndex 210), mark77, mark210, template336, [
       (EN.Certificate.SharedKeys.v29454, maskMove404), (EN.Certificate.SharedKeys.v31958,
       maskMove1150)]⟩,
     ⟨(blockIndex 77), (blockIndex 211), mark77, mark211, template336, [
       (EN.Certificate.SharedKeys.v29475, maskMove404), (EN.Certificate.SharedKeys.v31978,
       maskMove1150)]⟩,
     ⟨(blockIndex 77), (blockIndex 212), mark77, mark212, template336, [
       (EN.Certificate.SharedKeys.v29484, maskMove404), (EN.Certificate.SharedKeys.v31982,
       maskMove1150)]⟩,
     ⟨(blockIndex 77), (blockIndex 213), mark77, mark213, template336, [
       (EN.Certificate.SharedKeys.v29469, maskMove404), (EN.Certificate.SharedKeys.v31971,
       maskMove1150)]⟩,
     ⟨(blockIndex 77), (blockIndex 214), mark77, mark214, template336, [
       (EN.Certificate.SharedKeys.v29487, maskMove404), (EN.Certificate.SharedKeys.v31986,
       maskMove1150)]⟩,
     ⟨(blockIndex 77), (blockIndex 215), mark77, mark215, template336, [
       (EN.Certificate.SharedKeys.v29489, maskMove404), (EN.Certificate.SharedKeys.v31988,
       maskMove1150)]⟩,
     ⟨(blockIndex 77), (blockIndex 216), mark77, mark216, template337, [
       (EN.Certificate.SharedKeys.v29581, maskMove407), (EN.Certificate.SharedKeys.v32000,
       maskMove1154)]⟩,
     ⟨(blockIndex 77), (blockIndex 217), mark77, mark217, template337, [
       (EN.Certificate.SharedKeys.v29604, maskMove407), (EN.Certificate.SharedKeys.v32008,
       maskMove1154)]⟩,
     ⟨(blockIndex 77), (blockIndex 218), mark77, mark218, template337, [
       (EN.Certificate.SharedKeys.v29631, maskMove407), (EN.Certificate.SharedKeys.v32016,
       maskMove1156)]⟩,
     ⟨(blockIndex 77), (blockIndex 219), mark77, mark219, template337, [
       (EN.Certificate.SharedKeys.v29623, maskMove407), (EN.Certificate.SharedKeys.v32016,
       maskMove1154)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives14528
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives14560


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0010

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 77), (blockIndex 220), mark77, mark220, template337, [
      (EN.Certificate.SharedKeys.v29593, maskMove407), (EN.Certificate.SharedKeys.v32000,
      maskMove1156)]⟩,
     ⟨(blockIndex 77), (blockIndex 221), mark77, mark221, template337, [
       (EN.Certificate.SharedKeys.v29644, maskMove407), (EN.Certificate.SharedKeys.v32027,
       maskMove1154)]⟩,
     ⟨(blockIndex 77), (blockIndex 222), mark77, mark222, template337, [
       (EN.Certificate.SharedKeys.v29653, maskMove407), (EN.Certificate.SharedKeys.v32030,
       maskMove1154)]⟩,
     ⟨(blockIndex 77), (blockIndex 223), mark77, mark223, template337, [
       (EN.Certificate.SharedKeys.v29638, maskMove407), (EN.Certificate.SharedKeys.v32020,
       maskMove1154)]⟩,
     ⟨(blockIndex 77), (blockIndex 224), mark77, mark224, template337, [
       (EN.Certificate.SharedKeys.v29656, maskMove407), (EN.Certificate.SharedKeys.v32027,
       maskMove1156)]⟩,
     ⟨(blockIndex 77), (blockIndex 225), mark77, mark225, template337, [
       (EN.Certificate.SharedKeys.v29658, maskMove407), (EN.Certificate.SharedKeys.v32030,
       maskMove1156)]⟩,
     ⟨(blockIndex 77), (blockIndex 226), mark77, mark226, template338, [
       (EN.Certificate.SharedKeys.v32426, maskMove508), (EN.Certificate.SharedKeys.v33673,
       maskMove1253)]⟩,
     ⟨(blockIndex 77), (blockIndex 227), mark77, mark227, template338, [
       (EN.Certificate.SharedKeys.v32436, maskMove508), (EN.Certificate.SharedKeys.v33694,
       maskMove1253)]⟩,
     ⟨(blockIndex 77), (blockIndex 228), mark77, mark228, template338, [
       (EN.Certificate.SharedKeys.v32443, maskMove508), (EN.Certificate.SharedKeys.v33703,
       maskMove1253)]⟩,
     ⟨(blockIndex 77), (blockIndex 229), mark77, mark229, template338, [
       (EN.Certificate.SharedKeys.v32449, maskMove508), (EN.Certificate.SharedKeys.v33711,
       maskMove1253)]⟩,
     ⟨(blockIndex 77), (blockIndex 230), mark77, mark230, template338, [
       (EN.Certificate.SharedKeys.v32462, maskMove508), (EN.Certificate.SharedKeys.v33736,
       maskMove1253)]⟩,
     ⟨(blockIndex 77), (blockIndex 231), mark77, mark231, template338, [
       (EN.Certificate.SharedKeys.v32464, maskMove508), (EN.Certificate.SharedKeys.v33738,
       maskMove1253)]⟩,
     ⟨(blockIndex 77), (blockIndex 232), mark77, mark232, template338, [
       (EN.Certificate.SharedKeys.v32454, maskMove508), (EN.Certificate.SharedKeys.v33724,
       maskMove1253)]⟩,
     ⟨(blockIndex 77), (blockIndex 233), mark77, mark233, template338, [
       (EN.Certificate.SharedKeys.v32458, maskMove508), (EN.Certificate.SharedKeys.v33729,
       maskMove1253)]⟩,
     ⟨(blockIndex 77), (blockIndex 234), mark77, mark234, template339, [
       (EN.Certificate.SharedKeys.v32484, maskMove511), (EN.Certificate.SharedKeys.v33764,
       maskMove1255)]⟩,
     ⟨(blockIndex 77), (blockIndex 235), mark77, mark235, template339, [
       (EN.Certificate.SharedKeys.v32494, maskMove511), (EN.Certificate.SharedKeys.v33785,
       maskMove1255)]⟩,
     ⟨(blockIndex 77), (blockIndex 236), mark77, mark236, template339, [
       (EN.Certificate.SharedKeys.v32501, maskMove511), (EN.Certificate.SharedKeys.v33794,
       maskMove1255)]⟩,
     ⟨(blockIndex 77), (blockIndex 237), mark77, mark237, template339, [
       (EN.Certificate.SharedKeys.v32507, maskMove511), (EN.Certificate.SharedKeys.v33802,
       maskMove1255)]⟩,
     ⟨(blockIndex 77), (blockIndex 238), mark77, mark238, template339, [
       (EN.Certificate.SharedKeys.v32475, maskMove511), (EN.Certificate.SharedKeys.v33752,
       maskMove1255)]⟩,
     ⟨(blockIndex 77), (blockIndex 239), mark77, mark239, template339, [
       (EN.Certificate.SharedKeys.v32520, maskMove511), (EN.Certificate.SharedKeys.v33827,
       maskMove1255)]⟩,
     ⟨(blockIndex 77), (blockIndex 240), mark77, mark240, template339, [
       (EN.Certificate.SharedKeys.v32522, maskMove511), (EN.Certificate.SharedKeys.v33829,
       maskMove1255)]⟩,
     ⟨(blockIndex 77), (blockIndex 241), mark77, mark241, template339, [
       (EN.Certificate.SharedKeys.v32512, maskMove511), (EN.Certificate.SharedKeys.v33815,
       maskMove1255)]⟩,
     ⟨(blockIndex 77), (blockIndex 242), mark77, mark242, template339, [
       (EN.Certificate.SharedKeys.v32516, maskMove511), (EN.Certificate.SharedKeys.v33820,
       maskMove1255)]⟩,
     ⟨(blockIndex 77), (blockIndex 243), mark77, mark243, template340, [
       (EN.Certificate.SharedKeys.v32967, maskMove518), (EN.Certificate.SharedKeys.v34207,
       maskMove1262)]⟩,
     ⟨(blockIndex 77), (blockIndex 244), mark77, mark244, template340, [
       (EN.Certificate.SharedKeys.v32978, maskMove518), (EN.Certificate.SharedKeys.v34230,
       maskMove1262)]⟩,
     ⟨(blockIndex 77), (blockIndex 245), mark77, mark245, template340, [
       (EN.Certificate.SharedKeys.v32986, maskMove518), (EN.Certificate.SharedKeys.v34240,
       maskMove1262)]⟩,
     ⟨(blockIndex 77), (blockIndex 246), mark77, mark246, template340, [
       (EN.Certificate.SharedKeys.v32993, maskMove518), (EN.Certificate.SharedKeys.v34249,
       maskMove1262)]⟩,
     ⟨(blockIndex 77), (blockIndex 247), mark77, mark247, template340, [
       (EN.Certificate.SharedKeys.v33012, maskMove518), (EN.Certificate.SharedKeys.v34282,
       maskMove1262)]⟩,
     ⟨(blockIndex 77), (blockIndex 248), mark77, mark248, template340, [
       (EN.Certificate.SharedKeys.v33014, maskMove518), (EN.Certificate.SharedKeys.v34284,
       maskMove1262)]⟩,
     ⟨(blockIndex 77), (blockIndex 249), mark77, mark249, template340, [
       (EN.Certificate.SharedKeys.v32999, maskMove518), (EN.Certificate.SharedKeys.v34257,
       maskMove1262)]⟩,
     ⟨(blockIndex 77), (blockIndex 250), mark77, mark250, template340, [
       (EN.Certificate.SharedKeys.v33004, maskMove518), (EN.Certificate.SharedKeys.v34270,
       maskMove1262)]⟩,
     ⟨(blockIndex 77), (blockIndex 251), mark77, mark251, template340, [
       (EN.Certificate.SharedKeys.v33008, maskMove518), (EN.Certificate.SharedKeys.v34275,
       maskMove1262)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives14560
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives14592


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0010

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 77), (blockIndex 252), mark77, mark252, template341, [
      (EN.Certificate.SharedKeys.v33036, maskMove521), (EN.Certificate.SharedKeys.v34312,
      maskMove1265)]⟩,
     ⟨(blockIndex 77), (blockIndex 253), mark77, mark253, template341, [
       (EN.Certificate.SharedKeys.v33047, maskMove521), (EN.Certificate.SharedKeys.v34335,
       maskMove1265)]⟩,
     ⟨(blockIndex 77), (blockIndex 254), mark77, mark254, template341, [
       (EN.Certificate.SharedKeys.v33055, maskMove521), (EN.Certificate.SharedKeys.v34345,
       maskMove1265)]⟩,
     ⟨(blockIndex 77), (blockIndex 255), mark77, mark255, template341, [
       (EN.Certificate.SharedKeys.v33062, maskMove521), (EN.Certificate.SharedKeys.v34354,
       maskMove1265)]⟩,
     ⟨(blockIndex 77), (blockIndex 256), mark77, mark256, template341, [
       (EN.Certificate.SharedKeys.v33026, maskMove521), (EN.Certificate.SharedKeys.v34299,
       maskMove1265)]⟩,
     ⟨(blockIndex 77), (blockIndex 257), mark77, mark257, template341, [
       (EN.Certificate.SharedKeys.v33081, maskMove521), (EN.Certificate.SharedKeys.v34387,
       maskMove1265)]⟩,
     ⟨(blockIndex 77), (blockIndex 258), mark77, mark258, template341, [
       (EN.Certificate.SharedKeys.v33083, maskMove521), (EN.Certificate.SharedKeys.v34389,
       maskMove1265)]⟩,
     ⟨(blockIndex 77), (blockIndex 259), mark77, mark259, template341, [
       (EN.Certificate.SharedKeys.v33068, maskMove521), (EN.Certificate.SharedKeys.v34362,
       maskMove1265)]⟩,
     ⟨(blockIndex 77), (blockIndex 260), mark77, mark260, template341, [
       (EN.Certificate.SharedKeys.v33073, maskMove521), (EN.Certificate.SharedKeys.v34375,
       maskMove1265)]⟩,
     ⟨(blockIndex 77), (blockIndex 261), mark77, mark261, template341, [
       (EN.Certificate.SharedKeys.v33077, maskMove521), (EN.Certificate.SharedKeys.v34380,
       maskMove1265)]⟩,
     ⟨(blockIndex 77), (blockIndex 262), mark77, mark262, template342, [
       (EN.Certificate.SharedKeys.v33673, maskMove557), (EN.Certificate.SharedKeys.v34469,
       maskMove1325)]⟩,
     ⟨(blockIndex 77), (blockIndex 263), mark77, mark263, template342, [
       (EN.Certificate.SharedKeys.v33684, maskMove557), (EN.Certificate.SharedKeys.v34481,
       maskMove1325)]⟩,
     ⟨(blockIndex 77), (blockIndex 264), mark77, mark264, template342, [
       (EN.Certificate.SharedKeys.v33703, maskMove557), (EN.Certificate.SharedKeys.v34489,
       maskMove1325)]⟩,
     ⟨(blockIndex 77), (blockIndex 265), mark77, mark265, template342, [
       (EN.Certificate.SharedKeys.v33711, maskMove557), (EN.Certificate.SharedKeys.v34496,
       maskMove1325)]⟩,
     ⟨(blockIndex 77), (blockIndex 266), mark77, mark266, template342, [
       (EN.Certificate.SharedKeys.v33733, maskMove557), (EN.Certificate.SharedKeys.v34517,
       maskMove1325)]⟩,
     ⟨(blockIndex 77), (blockIndex 267), mark77, mark267, template342, [
       (EN.Certificate.SharedKeys.v33738, maskMove557), (EN.Certificate.SharedKeys.v34519,
       maskMove1325)]⟩,
     ⟨(blockIndex 77), (blockIndex 268), mark77, mark268, template342, [
       (EN.Certificate.SharedKeys.v33718, maskMove557), (EN.Certificate.SharedKeys.v34504,
       maskMove1325)]⟩,
     ⟨(blockIndex 77), (blockIndex 269), mark77, mark269, template342, [
       (EN.Certificate.SharedKeys.v33724, maskMove557), (EN.Certificate.SharedKeys.v34509,
       maskMove1325)]⟩,
     ⟨(blockIndex 77), (blockIndex 270), mark77, mark270, template342, [
       (EN.Certificate.SharedKeys.v33729, maskMove557), (EN.Certificate.SharedKeys.v34513,
       maskMove1325)]⟩,
     ⟨(blockIndex 77), (blockIndex 271), mark77, mark271, template343, [
       (EN.Certificate.SharedKeys.v33764, maskMove559), (EN.Certificate.SharedKeys.v34541,
       maskMove1328)]⟩,
     ⟨(blockIndex 77), (blockIndex 272), mark77, mark272, template343, [
       (EN.Certificate.SharedKeys.v33775, maskMove559), (EN.Certificate.SharedKeys.v34553,
       maskMove1328)]⟩,
     ⟨(blockIndex 77), (blockIndex 273), mark77, mark273, template343, [
       (EN.Certificate.SharedKeys.v33794, maskMove559), (EN.Certificate.SharedKeys.v34561,
       maskMove1328)]⟩,
     ⟨(blockIndex 77), (blockIndex 274), mark77, mark274, template343, [
       (EN.Certificate.SharedKeys.v33802, maskMove559), (EN.Certificate.SharedKeys.v34568,
       maskMove1328)]⟩,
     ⟨(blockIndex 77), (blockIndex 275), mark77, mark275, template343, [
       (EN.Certificate.SharedKeys.v33752, maskMove559), (EN.Certificate.SharedKeys.v34531,
       maskMove1328)]⟩,
     ⟨(blockIndex 77), (blockIndex 276), mark77, mark276, template343, [
       (EN.Certificate.SharedKeys.v33824, maskMove559), (EN.Certificate.SharedKeys.v34589,
       maskMove1328)]⟩,
     ⟨(blockIndex 77), (blockIndex 277), mark77, mark277, template343, [
       (EN.Certificate.SharedKeys.v33829, maskMove559), (EN.Certificate.SharedKeys.v34591,
       maskMove1328)]⟩,
     ⟨(blockIndex 77), (blockIndex 278), mark77, mark278, template343, [
       (EN.Certificate.SharedKeys.v33809, maskMove559), (EN.Certificate.SharedKeys.v34576,
       maskMove1328)]⟩,
     ⟨(blockIndex 77), (blockIndex 279), mark77, mark279, template343, [
       (EN.Certificate.SharedKeys.v33815, maskMove559), (EN.Certificate.SharedKeys.v34581,
       maskMove1328)]⟩,
     ⟨(blockIndex 77), (blockIndex 280), mark77, mark280, template343, [
       (EN.Certificate.SharedKeys.v33820, maskMove559), (EN.Certificate.SharedKeys.v34585,
       maskMove1328)]⟩,
     ⟨(blockIndex 77), (blockIndex 281), mark77, mark281, template344, [
       (EN.Certificate.SharedKeys.v34207, maskMove568), (EN.Certificate.SharedKeys.v34603,
       maskMove1341)]⟩,
     ⟨(blockIndex 77), (blockIndex 282), mark77, mark282, template344, [
       (EN.Certificate.SharedKeys.v34219, maskMove568), (EN.Certificate.SharedKeys.v34615,
       maskMove1341)]⟩,
     ⟨(blockIndex 77), (blockIndex 283), mark77, mark283, template344, [
       (EN.Certificate.SharedKeys.v34240, maskMove568), (EN.Certificate.SharedKeys.v34622,
       maskMove1341)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives14592
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives14624


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0010

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 77), (blockIndex 284), mark77, mark284, template344, [
      (EN.Certificate.SharedKeys.v34249, maskMove568), (EN.Certificate.SharedKeys.v34627,
      maskMove1341)]⟩,
     ⟨(blockIndex 77), (blockIndex 285), mark77, mark285, template344, [
       (EN.Certificate.SharedKeys.v34279, maskMove568), (EN.Certificate.SharedKeys.v34631,
       maskMove1341)]⟩,
     ⟨(blockIndex 77), (blockIndex 286), mark77, mark286, template344, [
       (EN.Certificate.SharedKeys.v34284, maskMove568), (EN.Certificate.SharedKeys.v34633,
       maskMove1341)]⟩,
     ⟨(blockIndex 77), (blockIndex 287), mark77, mark287, template344, [
       (EN.Certificate.SharedKeys.v34257, maskMove568), (EN.Certificate.SharedKeys.v34603,
       maskMove1343)]⟩,
     ⟨(blockIndex 77), (blockIndex 288), mark77, mark288, template344, [
       (EN.Certificate.SharedKeys.v34264, maskMove568), (EN.Certificate.SharedKeys.v34615,
       maskMove1343)]⟩,
     ⟨(blockIndex 77), (blockIndex 289), mark77, mark289, template344, [
       (EN.Certificate.SharedKeys.v34270, maskMove568), (EN.Certificate.SharedKeys.v34622,
       maskMove1343)]⟩,
     ⟨(blockIndex 77), (blockIndex 290), mark77, mark290, template344, [
       (EN.Certificate.SharedKeys.v34275, maskMove568), (EN.Certificate.SharedKeys.v34627,
       maskMove1343)]⟩,
     ⟨(blockIndex 77), (blockIndex 291), mark77, mark291, template345, [
       (EN.Certificate.SharedKeys.v34312, maskMove571), (EN.Certificate.SharedKeys.v34653,
       maskMove1346)]⟩,
     ⟨(blockIndex 77), (blockIndex 292), mark77, mark292, template345, [
       (EN.Certificate.SharedKeys.v34324, maskMove571), (EN.Certificate.SharedKeys.v34665,
       maskMove1346)]⟩,
     ⟨(blockIndex 77), (blockIndex 293), mark77, mark293, template345, [
       (EN.Certificate.SharedKeys.v34345, maskMove571), (EN.Certificate.SharedKeys.v34672,
       maskMove1346)]⟩,
     ⟨(blockIndex 77), (blockIndex 294), mark77, mark294, template345, [
       (EN.Certificate.SharedKeys.v34354, maskMove571), (EN.Certificate.SharedKeys.v34677,
       maskMove1346)]⟩,
     ⟨(blockIndex 77), (blockIndex 295), mark77, mark295, template345, [
       (EN.Certificate.SharedKeys.v34299, maskMove571), (EN.Certificate.SharedKeys.v34642,
       maskMove1346)]⟩,
     ⟨(blockIndex 77), (blockIndex 296), mark77, mark296, template345, [
       (EN.Certificate.SharedKeys.v34384, maskMove571), (EN.Certificate.SharedKeys.v34681,
       maskMove1346)]⟩,
     ⟨(blockIndex 77), (blockIndex 297), mark77, mark297, template345, [
       (EN.Certificate.SharedKeys.v34389, maskMove571), (EN.Certificate.SharedKeys.v34683,
       maskMove1346)]⟩,
     ⟨(blockIndex 77), (blockIndex 298), mark77, mark298, template345, [
       (EN.Certificate.SharedKeys.v34362, maskMove571), (EN.Certificate.SharedKeys.v34653,
       maskMove1348)]⟩,
     ⟨(blockIndex 77), (blockIndex 299), mark77, mark299, template345, [
       (EN.Certificate.SharedKeys.v34369, maskMove571), (EN.Certificate.SharedKeys.v34665,
       maskMove1348)]⟩,
     ⟨(blockIndex 77), (blockIndex 300), mark77, mark300, template345, [
       (EN.Certificate.SharedKeys.v34375, maskMove571), (EN.Certificate.SharedKeys.v34672,
       maskMove1348)]⟩,
     ⟨(blockIndex 77), (blockIndex 301), mark77, mark301, template345, [
       (EN.Certificate.SharedKeys.v34380, maskMove571), (EN.Certificate.SharedKeys.v34677,
       maskMove1348)]⟩,
     ⟨(blockIndex 116), (blockIndex 116), mark116, mark116, template346, [
       (EN.Certificate.SharedKeys.v20382, maskMove258), (EN.Certificate.SharedKeys.v30465,
       maskMove1009)]⟩,
     ⟨(blockIndex 116), (blockIndex 117), mark116, mark117, template346, [
       (EN.Certificate.SharedKeys.v20368, maskMove258), (EN.Certificate.SharedKeys.v30458,
       maskMove1009)]⟩,
     ⟨(blockIndex 116), (blockIndex 119), mark116, mark119, template346, [
       (EN.Certificate.SharedKeys.v20383, maskMove258), (EN.Certificate.SharedKeys.v30466,
       maskMove1009)]⟩,
     ⟨(blockIndex 116), (blockIndex 120), mark116, mark120, template346, [
       (EN.Certificate.SharedKeys.v20374, maskMove258), (EN.Certificate.SharedKeys.v30468,
       maskMove1009)]⟩,
     ⟨(blockIndex 116), (blockIndex 122), mark116, mark122, template346, [
       (EN.Certificate.SharedKeys.v20380, maskMove259), (EN.Certificate.SharedKeys.v30467,
       maskMove1010)]⟩,
     ⟨(blockIndex 116), (blockIndex 124), mark116, mark124, template347, [
       (EN.Certificate.SharedKeys.v20865, maskMove260), (EN.Certificate.SharedKeys.v30604,
       maskMove1012)]⟩,
     ⟨(blockIndex 116), (blockIndex 125), mark116, mark125, template347, [
       (EN.Certificate.SharedKeys.v20859, maskMove260), (EN.Certificate.SharedKeys.v30588,
       maskMove1012)]⟩,
     ⟨(blockIndex 116), (blockIndex 127), mark116, mark127, template347, [
       (EN.Certificate.SharedKeys.v20867, maskMove260), (EN.Certificate.SharedKeys.v30605,
       maskMove1012)]⟩,
     ⟨(blockIndex 116), (blockIndex 128), mark116, mark128, template347, [
       (EN.Certificate.SharedKeys.v20866, maskMove260), (EN.Certificate.SharedKeys.v30598,
       maskMove1012)]⟩,
     ⟨(blockIndex 116), (blockIndex 129), mark116, mark129, template347, [
       (EN.Certificate.SharedKeys.v20868, maskMove260), (EN.Certificate.SharedKeys.v30608,
       maskMove1012)]⟩,
     ⟨(blockIndex 116), (blockIndex 131), mark116, mark131, template347, [
       (EN.Certificate.SharedKeys.v20869, maskMove260), (EN.Certificate.SharedKeys.v30606,
       maskMove1012)]⟩,
     ⟨(blockIndex 116), (blockIndex 133), mark116, mark133, template348, [
       (EN.Certificate.SharedKeys.v28951, maskMove270), (EN.Certificate.SharedKeys.v36875,
       maskMove1017)]⟩,
     ⟨(blockIndex 116), (blockIndex 134), mark116, mark134, template348, [
       (EN.Certificate.SharedKeys.v28927, maskMove270), (EN.Certificate.SharedKeys.v36865,
       maskMove1017)]⟩,
     ⟨(blockIndex 116), (blockIndex 136), mark116, mark136, template348, [
       (EN.Certificate.SharedKeys.v28952, maskMove270), (EN.Certificate.SharedKeys.v36876,
       maskMove1017)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives14624
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives14656


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0010

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 116), (blockIndex 137), mark116, mark137, template348, [
      (EN.Certificate.SharedKeys.v28936, maskMove270), (EN.Certificate.SharedKeys.v36880,
      maskMove1017)]⟩,
     ⟨(blockIndex 116), (blockIndex 139), mark116, mark139, template348, [
       (EN.Certificate.SharedKeys.v28953, maskMove270), (EN.Certificate.SharedKeys.v36878,
       maskMove1017)]⟩,
     ⟨(blockIndex 116), (blockIndex 140), mark116, mark140, template348, [
       (EN.Certificate.SharedKeys.v28943, maskMove270), (EN.Certificate.SharedKeys.v36877,
       maskMove1017)]⟩,
     ⟨(blockIndex 116), (blockIndex 142), mark116, mark142, template349, [
       (EN.Certificate.SharedKeys.v30375, maskMove274), (EN.Certificate.SharedKeys.v36930,
       maskMove1025)]⟩,
     ⟨(blockIndex 116), (blockIndex 143), mark116, mark143, template349, [
       (EN.Certificate.SharedKeys.v30368, maskMove274), (EN.Certificate.SharedKeys.v36920,
       maskMove1025)]⟩,
     ⟨(blockIndex 116), (blockIndex 145), mark116, mark145, template349, [
       (EN.Certificate.SharedKeys.v30377, maskMove274), (EN.Certificate.SharedKeys.v36931,
       maskMove1025)]⟩,
     ⟨(blockIndex 116), (blockIndex 146), mark116, mark146, template349, [
       (EN.Certificate.SharedKeys.v30376, maskMove274), (EN.Certificate.SharedKeys.v36911,
       maskMove1025)]⟩,
     ⟨(blockIndex 116), (blockIndex 147), mark116, mark147, template349, [
       (EN.Certificate.SharedKeys.v30378, maskMove274), (EN.Certificate.SharedKeys.v36935,
       maskMove1025)]⟩,
     ⟨(blockIndex 116), (blockIndex 149), mark116, mark149, template349, [
       (EN.Certificate.SharedKeys.v30381, maskMove274), (EN.Certificate.SharedKeys.v36933,
       maskMove1025)]⟩,
     ⟨(blockIndex 116), (blockIndex 150), mark116, mark150, template349, [
       (EN.Certificate.SharedKeys.v30379, maskMove274), (EN.Certificate.SharedKeys.v36932,
       maskMove1025)]⟩,
     ⟨(blockIndex 116), (blockIndex 152), mark116, mark152, template350, [
       (EN.Certificate.SharedKeys.v08393, maskMove28)]⟩,
     ⟨(blockIndex 116), (blockIndex 153), mark116, mark153, template351, [
       (EN.Certificate.SharedKeys.v28100, maskMove408), (EN.Certificate.SharedKeys.v34927,
       maskMove1158)]⟩,
     ⟨(blockIndex 116), (blockIndex 154), mark116, mark154, template350, [
       (EN.Certificate.SharedKeys.v08351, maskMove28)]⟩,
     ⟨(blockIndex 116), (blockIndex 155), mark116, mark155, template351, [
       (EN.Certificate.SharedKeys.v28082, maskMove408), (EN.Certificate.SharedKeys.v34929,
       maskMove1158)]⟩,
     ⟨(blockIndex 116), (blockIndex 158), mark116, mark158, template350, [
       (EN.Certificate.SharedKeys.v08399, maskMove28)]⟩,
     ⟨(blockIndex 116), (blockIndex 159), mark116, mark159, template351, [
       (EN.Certificate.SharedKeys.v28097, maskMove408), (EN.Certificate.SharedKeys.v34928,
       maskMove1158)]⟩,
     ⟨(blockIndex 116), (blockIndex 160), mark116, mark160, template350, [
       (EN.Certificate.SharedKeys.v08405, maskMove28)]⟩,
     ⟨(blockIndex 116), (blockIndex 161), mark116, mark161, template351, [
       (EN.Certificate.SharedKeys.v28089, maskMove408), (EN.Certificate.SharedKeys.v34932,
       maskMove1158)]⟩,
     ⟨(blockIndex 116), (blockIndex 164), mark116, mark164, template351, [
       (EN.Certificate.SharedKeys.v28099, maskMove408), (EN.Certificate.SharedKeys.v34933,
       maskMove1158)]⟩,
     ⟨(blockIndex 116), (blockIndex 165), mark116, mark165, template352, [
       (EN.Certificate.SharedKeys.v32549, maskMove416), (EN.Certificate.SharedKeys.v35045,
       maskMove1162)]⟩,
     ⟨(blockIndex 116), (blockIndex 166), mark116, mark166, template352, [
       (EN.Certificate.SharedKeys.v32531, maskMove416), (EN.Certificate.SharedKeys.v35048,
       maskMove1162)]⟩,
     ⟨(blockIndex 116), (blockIndex 168), mark116, mark168, template352, [
       (EN.Certificate.SharedKeys.v32547, maskMove416), (EN.Certificate.SharedKeys.v35047,
       maskMove1162)]⟩,
     ⟨(blockIndex 116), (blockIndex 169), mark116, mark169, template352, [
       (EN.Certificate.SharedKeys.v32547, maskMove417), (EN.Certificate.SharedKeys.v35046,
       maskMove1162)]⟩,
     ⟨(blockIndex 116), (blockIndex 170), mark116, mark170, template352, [
       (EN.Certificate.SharedKeys.v32538, maskMove416), (EN.Certificate.SharedKeys.v35051,
       maskMove1162)]⟩,
     ⟨(blockIndex 116), (blockIndex 172), mark116, mark172, template352, [
       (EN.Certificate.SharedKeys.v32550, maskMove416), (EN.Certificate.SharedKeys.v35052,
       maskMove1162)]⟩,
     ⟨(blockIndex 116), (blockIndex 173), mark116, mark173, template353, [
       (EN.Certificate.SharedKeys.v34905, maskMove444), (EN.Certificate.SharedKeys.v35684,
       maskMove1176)]⟩,
     ⟨(blockIndex 116), (blockIndex 174), mark116, mark174, template353, [
       (EN.Certificate.SharedKeys.v34907, maskMove444), (EN.Certificate.SharedKeys.v35686,
       maskMove1176)]⟩,
     ⟨(blockIndex 116), (blockIndex 176), mark116, mark176, template353, [
       (EN.Certificate.SharedKeys.v34906, maskMove444), (EN.Certificate.SharedKeys.v35685,
       maskMove1176)]⟩,
     ⟨(blockIndex 116), (blockIndex 177), mark116, mark177, template353, [
       (EN.Certificate.SharedKeys.v34907, maskMove446), (EN.Certificate.SharedKeys.v35688,
       maskMove1176)]⟩,
     ⟨(blockIndex 116), (blockIndex 179), mark116, mark179, template353, [
       (EN.Certificate.SharedKeys.v34906, maskMove446), (EN.Certificate.SharedKeys.v35687,
       maskMove1176)]⟩,
     ⟨(blockIndex 116), (blockIndex 180), mark116, mark180, template353, [
       (EN.Certificate.SharedKeys.v34909, maskMove444), (EN.Certificate.SharedKeys.v35691,
       maskMove1176)]⟩,
     ⟨(blockIndex 116), (blockIndex 181), mark116, mark181, template354, [
       (EN.Certificate.SharedKeys.v35003, maskMove450), (EN.Certificate.SharedKeys.v35774,
       maskMove1182)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives14656
end
end
end
end

/- ENReplay.Batches.ProofsBlock332.B0024 -/
section
section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives14688


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 116), (blockIndex 182), mark116, mark182, template354, [
      (EN.Certificate.SharedKeys.v35006, maskMove450), (EN.Certificate.SharedKeys.v35777,
      maskMove1182)]⟩,
     ⟨(blockIndex 116), (blockIndex 184), mark116, mark184, template354, [
       (EN.Certificate.SharedKeys.v35005, maskMove450), (EN.Certificate.SharedKeys.v35776,
       maskMove1182)]⟩,
     ⟨(blockIndex 116), (blockIndex 185), mark116, mark185, template354, [
       (EN.Certificate.SharedKeys.v35004, maskMove450), (EN.Certificate.SharedKeys.v35775,
       maskMove1182)]⟩,
     ⟨(blockIndex 116), (blockIndex 186), mark116, mark186, template354, [
       (EN.Certificate.SharedKeys.v35008, maskMove450), (EN.Certificate.SharedKeys.v35779,
       maskMove1182)]⟩,
     ⟨(blockIndex 116), (blockIndex 188), mark116, mark188, template354, [
       (EN.Certificate.SharedKeys.v35007, maskMove450), (EN.Certificate.SharedKeys.v35778,
       maskMove1182)]⟩,
     ⟨(blockIndex 116), (blockIndex 189), mark116, mark189, template354, [
       (EN.Certificate.SharedKeys.v35010, maskMove450), (EN.Certificate.SharedKeys.v35782,
       maskMove1182)]⟩,
     ⟨(blockIndex 116), (blockIndex 190), mark116, mark190, template355, [
       (EN.Certificate.SharedKeys.v28708, maskMove464), (EN.Certificate.SharedKeys.v37271,
       maskMove1200)]⟩,
     ⟨(blockIndex 116), (blockIndex 191), mark116, mark191, template355, [
       (EN.Certificate.SharedKeys.v28663, maskMove464), (EN.Certificate.SharedKeys.v37252,
       maskMove1200)]⟩,
     ⟨(blockIndex 116), (blockIndex 192), mark116, mark192, template355, [
       (EN.Certificate.SharedKeys.v28693, maskMove464), (EN.Certificate.SharedKeys.v37262,
       maskMove1200)]⟩,
     ⟨(blockIndex 116), (blockIndex 193), mark116, mark193, template355, [
       (EN.Certificate.SharedKeys.v28705, maskMove464), (EN.Certificate.SharedKeys.v37272,
       maskMove1200)]⟩,
     ⟨(blockIndex 116), (blockIndex 194), mark116, mark194, template355, [
       (EN.Certificate.SharedKeys.v28672, maskMove464), (EN.Certificate.SharedKeys.v37277,
       maskMove1200)]⟩,
     ⟨(blockIndex 116), (blockIndex 195), mark116, mark195, template355, [
       (EN.Certificate.SharedKeys.v28698, maskMove464), (EN.Certificate.SharedKeys.v37279,
       maskMove1200)]⟩,
     ⟨(blockIndex 116), (blockIndex 196), mark116, mark196, template355, [
       (EN.Certificate.SharedKeys.v28680, maskMove464), (EN.Certificate.SharedKeys.v37273,
       maskMove1200)]⟩,
     ⟨(blockIndex 116), (blockIndex 197), mark116, mark197, template355, [
       (EN.Certificate.SharedKeys.v28707, maskMove464), (EN.Certificate.SharedKeys.v37275,
       maskMove1200)]⟩,
     ⟨(blockIndex 116), (blockIndex 198), mark116, mark198, template356, [
       (EN.Certificate.SharedKeys.v32771, maskMove467), (EN.Certificate.SharedKeys.v37349,
       maskMove1203)]⟩,
     ⟨(blockIndex 116), (blockIndex 199), mark116, mark199, template356, [
       (EN.Certificate.SharedKeys.v32717, maskMove467), (EN.Certificate.SharedKeys.v37330,
       maskMove1203)]⟩,
     ⟨(blockIndex 116), (blockIndex 200), mark116, mark200, template356, [
       (EN.Certificate.SharedKeys.v32751, maskMove467), (EN.Certificate.SharedKeys.v37340,
       maskMove1203)]⟩,
     ⟨(blockIndex 116), (blockIndex 201), mark116, mark201, template356, [
       (EN.Certificate.SharedKeys.v32769, maskMove467), (EN.Certificate.SharedKeys.v37350,
       maskMove1203)]⟩,
     ⟨(blockIndex 116), (blockIndex 202), mark116, mark202, template356, [
       (EN.Certificate.SharedKeys.v32766, maskMove467), (EN.Certificate.SharedKeys.v37319,
       maskMove1203)]⟩,
     ⟨(blockIndex 116), (blockIndex 203), mark116, mark203, template356, [
       (EN.Certificate.SharedKeys.v32736, maskMove467), (EN.Certificate.SharedKeys.v37355,
       maskMove1203)]⟩,
     ⟨(blockIndex 116), (blockIndex 204), mark116, mark204, template356, [
       (EN.Certificate.SharedKeys.v32757, maskMove467), (EN.Certificate.SharedKeys.v37357,
       maskMove1203)]⟩,
     ⟨(blockIndex 116), (blockIndex 205), mark116, mark205, template356, [
       (EN.Certificate.SharedKeys.v32727, maskMove467), (EN.Certificate.SharedKeys.v37351,
       maskMove1203)]⟩,
     ⟨(blockIndex 116), (blockIndex 206), mark116, mark206, template356, [
       (EN.Certificate.SharedKeys.v32772, maskMove467), (EN.Certificate.SharedKeys.v37353,
       maskMove1203)]⟩,
     ⟨(blockIndex 116), (blockIndex 207), mark116, mark207, template357, [
       (EN.Certificate.SharedKeys.v37107, maskMove477), (EN.Certificate.SharedKeys.v37602,
       maskMove1210)]⟩,
     ⟨(blockIndex 116), (blockIndex 208), mark116, mark208, template357, [
       (EN.Certificate.SharedKeys.v37093, maskMove477), (EN.Certificate.SharedKeys.v37603,
       maskMove1210)]⟩,
     ⟨(blockIndex 116), (blockIndex 209), mark116, mark209, template357, [
       (EN.Certificate.SharedKeys.v37098, maskMove477), (EN.Certificate.SharedKeys.v37604,
       maskMove1210)]⟩,
     ⟨(blockIndex 116), (blockIndex 210), mark116, mark210, template357, [
       (EN.Certificate.SharedKeys.v37108, maskMove477), (EN.Certificate.SharedKeys.v37605,
       maskMove1210)]⟩,
     ⟨(blockIndex 116), (blockIndex 211), mark116, mark211, template357, [
       (EN.Certificate.SharedKeys.v37111, maskMove478), (EN.Certificate.SharedKeys.v37610,
       maskMove1210)]⟩,
     ⟨(blockIndex 116), (blockIndex 212), mark116, mark212, template357, [
       (EN.Certificate.SharedKeys.v37113, maskMove477), (EN.Certificate.SharedKeys.v37611,
       maskMove1210)]⟩,
     ⟨(blockIndex 116), (blockIndex 213), mark116, mark213, template357, [
       (EN.Certificate.SharedKeys.v37109, maskMove477), (EN.Certificate.SharedKeys.v37606,
       maskMove1210)]⟩,
     ⟨(blockIndex 116), (blockIndex 214), mark116, mark214, template357, [
       (EN.Certificate.SharedKeys.v37103, maskMove478), (EN.Certificate.SharedKeys.v37608,
       maskMove1210)]⟩,
     ⟨(blockIndex 116), (blockIndex 215), mark116, mark215, template357, [
       (EN.Certificate.SharedKeys.v37110, maskMove477), (EN.Certificate.SharedKeys.v37609,
       maskMove1210)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives14688
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives1472


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0001

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 8), (blockIndex 164), mark8, mark164, template52, [
      (EN.Certificate.SharedKeys.v07188, maskMove44)]⟩,
     ⟨(blockIndex 8), (blockIndex 165), mark8, mark165, template53, [
       (EN.Certificate.SharedKeys.v07313, maskMove46)]⟩,
     ⟨(blockIndex 8), (blockIndex 166), mark8, mark166, template53, [
       (EN.Certificate.SharedKeys.v07361, maskMove46)]⟩,
     ⟨(blockIndex 8), (blockIndex 167), mark8, mark167, template53, [
       (EN.Certificate.SharedKeys.v07366, maskMove46)]⟩,
     ⟨(blockIndex 8), (blockIndex 168), mark8, mark168, template53, [
       (EN.Certificate.SharedKeys.v07342, maskMove46)]⟩,
     ⟨(blockIndex 8), (blockIndex 169), mark8, mark169, template53, [
       (EN.Certificate.SharedKeys.v07342, maskMove47)]⟩,
     ⟨(blockIndex 8), (blockIndex 170), mark8, mark170, template53, [
       (EN.Certificate.SharedKeys.v07372, maskMove46)]⟩,
     ⟨(blockIndex 8), (blockIndex 171), mark8, mark171, template53, [
       (EN.Certificate.SharedKeys.v07378, maskMove46)]⟩,
     ⟨(blockIndex 8), (blockIndex 172), mark8, mark172, template53, [
       (EN.Certificate.SharedKeys.v07384, maskMove46)]⟩,
     ⟨(blockIndex 8), (blockIndex 173), mark8, mark173, template54, [
       (EN.Certificate.SharedKeys.v07643, maskMove50)]⟩,
     ⟨(blockIndex 8), (blockIndex 174), mark8, mark174, template54, [
       (EN.Certificate.SharedKeys.v07684, maskMove50)]⟩,
     ⟨(blockIndex 8), (blockIndex 175), mark8, mark175, template54, [
       (EN.Certificate.SharedKeys.v07690, maskMove50)]⟩,
     ⟨(blockIndex 8), (blockIndex 176), mark8, mark176, template54, [
       (EN.Certificate.SharedKeys.v07660, maskMove50)]⟩,
     ⟨(blockIndex 8), (blockIndex 177), mark8, mark177, template54, [
       (EN.Certificate.SharedKeys.v07695, maskMove52)]⟩,
     ⟨(blockIndex 8), (blockIndex 178), mark8, mark178, template54, [
       (EN.Certificate.SharedKeys.v07699, maskMove53)]⟩,
     ⟨(blockIndex 8), (blockIndex 179), mark8, mark179, template54, [
       (EN.Certificate.SharedKeys.v07670, maskMove52)]⟩,
     ⟨(blockIndex 8), (blockIndex 180), mark8, mark180, template54, [
       (EN.Certificate.SharedKeys.v07706, maskMove50)]⟩,
     ⟨(blockIndex 8), (blockIndex 181), mark8, mark181, template55, [
       (EN.Certificate.SharedKeys.v07891, maskMove54)]⟩,
     ⟨(blockIndex 8), (blockIndex 182), mark8, mark182, template55, [
       (EN.Certificate.SharedKeys.v07987, maskMove54)]⟩,
     ⟨(blockIndex 8), (blockIndex 183), mark8, mark183, template55, [
       (EN.Certificate.SharedKeys.v07993, maskMove54)]⟩,
     ⟨(blockIndex 8), (blockIndex 184), mark8, mark184, template55, [
       (EN.Certificate.SharedKeys.v07961, maskMove54)]⟩,
     ⟨(blockIndex 8), (blockIndex 185), mark8, mark185, template55, [
       (EN.Certificate.SharedKeys.v07929, maskMove54)]⟩,
     ⟨(blockIndex 8), (blockIndex 186), mark8, mark186, template55, [
       (EN.Certificate.SharedKeys.v08007, maskMove54)]⟩,
     ⟨(blockIndex 8), (blockIndex 187), mark8, mark187, template55, [
       (EN.Certificate.SharedKeys.v08014, maskMove54)]⟩,
     ⟨(blockIndex 8), (blockIndex 188), mark8, mark188, template55, [
       (EN.Certificate.SharedKeys.v08000, maskMove54)]⟩,
     ⟨(blockIndex 8), (blockIndex 189), mark8, mark189, template55, [
       (EN.Certificate.SharedKeys.v08021, maskMove54)]⟩,
     ⟨(blockIndex 8), (blockIndex 190), mark8, mark190, template56, [
       (EN.Certificate.SharedKeys.v09812, maskMove56)]⟩,
     ⟨(blockIndex 8), (blockIndex 191), mark8, mark191, template56, [
       (EN.Certificate.SharedKeys.v09861, maskMove56)]⟩,
     ⟨(blockIndex 8), (blockIndex 192), mark8, mark192, template56, [
       (EN.Certificate.SharedKeys.v09875, maskMove56)]⟩,
     ⟨(blockIndex 8), (blockIndex 193), mark8, mark193, template56, [
       (EN.Certificate.SharedKeys.v09868, maskMove56)]⟩,
     ⟨(blockIndex 8), (blockIndex 194), mark8, mark194, template56, [
       (EN.Certificate.SharedKeys.v09882, maskMove56)]⟩,
     ⟨(blockIndex 8), (blockIndex 195), mark8, mark195, template56, [
       (EN.Certificate.SharedKeys.v09889, maskMove56)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives1472
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives14720


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0011

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 116), (blockIndex 216), mark116, mark216, template358, [
      (EN.Certificate.SharedKeys.v37160, maskMove481), (EN.Certificate.SharedKeys.v37653,
      maskMove1214)]⟩,
     ⟨(blockIndex 116), (blockIndex 217), mark116, mark217, template358, [
       (EN.Certificate.SharedKeys.v37141, maskMove481), (EN.Certificate.SharedKeys.v37654,
       maskMove1214)]⟩,
     ⟨(blockIndex 116), (blockIndex 218), mark116, mark218, template358, [
       (EN.Certificate.SharedKeys.v37151, maskMove481), (EN.Certificate.SharedKeys.v37655,
       maskMove1214)]⟩,
     ⟨(blockIndex 116), (blockIndex 219), mark116, mark219, template358, [
       (EN.Certificate.SharedKeys.v37161, maskMove481), (EN.Certificate.SharedKeys.v37656,
       maskMove1214)]⟩,
     ⟨(blockIndex 116), (blockIndex 220), mark116, mark220, template358, [
       (EN.Certificate.SharedKeys.v37130, maskMove481), (EN.Certificate.SharedKeys.v37646,
       maskMove1214)]⟩,
     ⟨(blockIndex 116), (blockIndex 221), mark116, mark221, template358, [
       (EN.Certificate.SharedKeys.v37165, maskMove481), (EN.Certificate.SharedKeys.v37661,
       maskMove1214)]⟩,
     ⟨(blockIndex 116), (blockIndex 222), mark116, mark222, template358, [
       (EN.Certificate.SharedKeys.v37167, maskMove481), (EN.Certificate.SharedKeys.v37662,
       maskMove1214)]⟩,
     ⟨(blockIndex 116), (blockIndex 223), mark116, mark223, template358, [
       (EN.Certificate.SharedKeys.v37163, maskMove481), (EN.Certificate.SharedKeys.v37657,
       maskMove1214)]⟩,
     ⟨(blockIndex 116), (blockIndex 224), mark116, mark224, template358, [
       (EN.Certificate.SharedKeys.v37162, maskMove481), (EN.Certificate.SharedKeys.v37659,
       maskMove1214)]⟩,
     ⟨(blockIndex 116), (blockIndex 225), mark116, mark225, template358, [
       (EN.Certificate.SharedKeys.v37164, maskMove481), (EN.Certificate.SharedKeys.v37660,
       maskMove1214)]⟩,
     ⟨(blockIndex 116), (blockIndex 262), mark116, mark262, template359, [
       (EN.Certificate.SharedKeys.v29939, maskMove596), (EN.Certificate.SharedKeys.v37557,
       maskMove1374)]⟩,
     ⟨(blockIndex 116), (blockIndex 263), mark116, mark263, template359, [
       (EN.Certificate.SharedKeys.v29913, maskMove596), (EN.Certificate.SharedKeys.v37547,
       maskMove1374)]⟩,
     ⟨(blockIndex 116), (blockIndex 265), mark116, mark265, template359, [
       (EN.Certificate.SharedKeys.v29937, maskMove596), (EN.Certificate.SharedKeys.v37558,
       maskMove1374)]⟩,
     ⟨(blockIndex 116), (blockIndex 266), mark116, mark266, template359, [
       (EN.Certificate.SharedKeys.v29929, maskMove596), (EN.Certificate.SharedKeys.v37562,
       maskMove1374)]⟩,
     ⟨(blockIndex 116), (blockIndex 268), mark116, mark268, template359, [
       (EN.Certificate.SharedKeys.v29922, maskMove596), (EN.Certificate.SharedKeys.v37551,
       maskMove1376)]⟩,
     ⟨(blockIndex 116), (blockIndex 270), mark116, mark270, template359, [
       (EN.Certificate.SharedKeys.v29940, maskMove596), (EN.Certificate.SharedKeys.v37560,
       maskMove1374)]⟩,
     ⟨(blockIndex 116), (blockIndex 271), mark116, mark271, template360, [
       (EN.Certificate.SharedKeys.v33874, maskMove602), (EN.Certificate.SharedKeys.v37588,
       maskMove1380)]⟩,
     ⟨(blockIndex 116), (blockIndex 272), mark116, mark272, template360, [
       (EN.Certificate.SharedKeys.v33841, maskMove602), (EN.Certificate.SharedKeys.v37578,
       maskMove1380)]⟩,
     ⟨(blockIndex 116), (blockIndex 274), mark116, mark274, template360, [
       (EN.Certificate.SharedKeys.v33872, maskMove602), (EN.Certificate.SharedKeys.v37589,
       maskMove1380)]⟩,
     ⟨(blockIndex 116), (blockIndex 275), mark116, mark275, template360, [
       (EN.Certificate.SharedKeys.v33869, maskMove602), (EN.Certificate.SharedKeys.v37573,
       maskMove1380)]⟩,
     ⟨(blockIndex 116), (blockIndex 276), mark116, mark276, template360, [
       (EN.Certificate.SharedKeys.v33859, maskMove602), (EN.Certificate.SharedKeys.v37593,
       maskMove1380)]⟩,
     ⟨(blockIndex 116), (blockIndex 278), mark116, mark278, template360, [
       (EN.Certificate.SharedKeys.v33851, maskMove602), (EN.Certificate.SharedKeys.v37582,
       maskMove1382)]⟩,
     ⟨(blockIndex 116), (blockIndex 280), mark116, mark280, template360, [
       (EN.Certificate.SharedKeys.v33875, maskMove602), (EN.Certificate.SharedKeys.v37591,
       maskMove1380)]⟩,
     ⟨(blockIndex 116), (blockIndex 281), mark116, mark281, template361, [
       (EN.Certificate.SharedKeys.v37502, maskMove620), (EN.Certificate.SharedKeys.v37738,
       maskMove1398)]⟩,
     ⟨(blockIndex 116), (blockIndex 282), mark116, mark282, template361, [
       (EN.Certificate.SharedKeys.v37497, maskMove620), (EN.Certificate.SharedKeys.v37732,
       maskMove1398)]⟩,
     ⟨(blockIndex 116), (blockIndex 284), mark116, mark284, template361, [
       (EN.Certificate.SharedKeys.v37503, maskMove620), (EN.Certificate.SharedKeys.v37739,
       maskMove1398)]⟩,
     ⟨(blockIndex 116), (blockIndex 285), mark116, mark285, template361, [
       (EN.Certificate.SharedKeys.v37506, maskMove622), (EN.Certificate.SharedKeys.v37740,
       maskMove1398)]⟩,
     ⟨(blockIndex 116), (blockIndex 287), mark116, mark287, template361, [
       (EN.Certificate.SharedKeys.v37504, maskMove620), (EN.Certificate.SharedKeys.v37713,
       maskMove1398)]⟩,
     ⟨(blockIndex 116), (blockIndex 288), mark116, mark288, template361, [
       (EN.Certificate.SharedKeys.v37500, maskMove621), (EN.Certificate.SharedKeys.v37703,
       maskMove1398)]⟩,
     ⟨(blockIndex 116), (blockIndex 290), mark116, mark290, template361, [
       (EN.Certificate.SharedKeys.v37505, maskMove620), (EN.Certificate.SharedKeys.v37726,
       maskMove1398)]⟩,
     ⟨(blockIndex 116), (blockIndex 291), mark116, mark291, template362, [
       (EN.Certificate.SharedKeys.v37529, maskMove628), (EN.Certificate.SharedKeys.v37803,
       maskMove1411)]⟩,
     ⟨(blockIndex 116), (blockIndex 292), mark116, mark292, template362, [
       (EN.Certificate.SharedKeys.v37519, maskMove628), (EN.Certificate.SharedKeys.v37797,
       maskMove1411)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives14720
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives14752


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0011

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0010

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 116), (blockIndex 294), mark116, mark294, template362, [
      (EN.Certificate.SharedKeys.v37530, maskMove628), (EN.Certificate.SharedKeys.v37804,
      maskMove1411)]⟩,
     ⟨(blockIndex 116), (blockIndex 295), mark116, mark295, template362, [
       (EN.Certificate.SharedKeys.v37513, maskMove628), (EN.Certificate.SharedKeys.v37757,
       maskMove1411)]⟩,
     ⟨(blockIndex 116), (blockIndex 296), mark116, mark296, template362, [
       (EN.Certificate.SharedKeys.v37533, maskMove628), (EN.Certificate.SharedKeys.v37805,
       maskMove1411)]⟩,
     ⟨(blockIndex 116), (blockIndex 298), mark116, mark298, template362, [
       (EN.Certificate.SharedKeys.v37531, maskMove628), (EN.Certificate.SharedKeys.v37778,
       maskMove1411)]⟩,
     ⟨(blockIndex 116), (blockIndex 299), mark116, mark299, template362, [
       (EN.Certificate.SharedKeys.v37523, maskMove630), (EN.Certificate.SharedKeys.v37768,
       maskMove1411)]⟩,
     ⟨(blockIndex 116), (blockIndex 301), mark116, mark301, template362, [
       (EN.Certificate.SharedKeys.v37532, maskMove628), (EN.Certificate.SharedKeys.v37791,
       maskMove1411)]⟩,
     ⟨(blockIndex 117), (blockIndex 117), mark117, mark117, template346, [
       (EN.Certificate.SharedKeys.v20362, maskMove258), (EN.Certificate.SharedKeys.v30456,
       maskMove1009)]⟩,
     ⟨(blockIndex 117), (blockIndex 118), mark117, mark118, template346, [
       (EN.Certificate.SharedKeys.v20365, maskMove258), (EN.Certificate.SharedKeys.v30457,
       maskMove1009)]⟩,
     ⟨(blockIndex 117), (blockIndex 119), mark117, mark119, template346, [
       (EN.Certificate.SharedKeys.v20369, maskMove258), (EN.Certificate.SharedKeys.v30459,
       maskMove1009)]⟩,
     ⟨(blockIndex 117), (blockIndex 120), mark117, mark120, template346, [
       (EN.Certificate.SharedKeys.v20363, maskMove258), (EN.Certificate.SharedKeys.v30461,
       maskMove1009)]⟩,
     ⟨(blockIndex 117), (blockIndex 121), mark117, mark121, template346, [
       (EN.Certificate.SharedKeys.v20366, maskMove258), (EN.Certificate.SharedKeys.v30463,
       maskMove1009)]⟩,
     ⟨(blockIndex 117), (blockIndex 122), mark117, mark122, template346, [
       (EN.Certificate.SharedKeys.v20364, maskMove259), (EN.Certificate.SharedKeys.v30460,
       maskMove1010)]⟩,
     ⟨(blockIndex 117), (blockIndex 123), mark117, mark123, template346, [
       (EN.Certificate.SharedKeys.v20367, maskMove259), (EN.Certificate.SharedKeys.v30462,
       maskMove1010)]⟩,
     ⟨(blockIndex 117), (blockIndex 124), mark117, mark124, template347, [
       (EN.Certificate.SharedKeys.v20859, maskMove260), (EN.Certificate.SharedKeys.v30588,
       maskMove1012)]⟩,
     ⟨(blockIndex 117), (blockIndex 125), mark117, mark125, template347, [
       (EN.Certificate.SharedKeys.v20857, maskMove260), (EN.Certificate.SharedKeys.v30585,
       maskMove1012)]⟩,
     ⟨(blockIndex 117), (blockIndex 126), mark117, mark126, template347, [
       (EN.Certificate.SharedKeys.v20858, maskMove260), (EN.Certificate.SharedKeys.v30586,
       maskMove1012)]⟩,
     ⟨(blockIndex 117), (blockIndex 127), mark117, mark127, template347, [
       (EN.Certificate.SharedKeys.v20860, maskMove260), (EN.Certificate.SharedKeys.v30589,
       maskMove1012)]⟩,
     ⟨(blockIndex 117), (blockIndex 128), mark117, mark128, template347, [
       (EN.Certificate.SharedKeys.v20859, maskMove262), (EN.Certificate.SharedKeys.v30587,
       maskMove1012)]⟩,
     ⟨(blockIndex 117), (blockIndex 129), mark117, mark129, template347, [
       (EN.Certificate.SharedKeys.v20861, maskMove260), (EN.Certificate.SharedKeys.v30592,
       maskMove1012)]⟩,
     ⟨(blockIndex 117), (blockIndex 130), mark117, mark130, template347, [
       (EN.Certificate.SharedKeys.v20863, maskMove260), (EN.Certificate.SharedKeys.v30595,
       maskMove1012)]⟩,
     ⟨(blockIndex 117), (blockIndex 131), mark117, mark131, template347, [
       (EN.Certificate.SharedKeys.v20861, maskMove262), (EN.Certificate.SharedKeys.v30590,
       maskMove1012)]⟩,
     ⟨(blockIndex 117), (blockIndex 132), mark117, mark132, template347, [
       (EN.Certificate.SharedKeys.v20863, maskMove262), (EN.Certificate.SharedKeys.v30593,
       maskMove1012)]⟩,
     ⟨(blockIndex 117), (blockIndex 133), mark117, mark133, template348, [
       (EN.Certificate.SharedKeys.v28927, maskMove270), (EN.Certificate.SharedKeys.v36865,
       maskMove1017)]⟩,
     ⟨(blockIndex 117), (blockIndex 134), mark117, mark134, template348, [
       (EN.Certificate.SharedKeys.v28919, maskMove270), (EN.Certificate.SharedKeys.v36863,
       maskMove1017)]⟩,
     ⟨(blockIndex 117), (blockIndex 135), mark117, mark135, template348, [
       (EN.Certificate.SharedKeys.v28923, maskMove270), (EN.Certificate.SharedKeys.v36864,
       maskMove1017)]⟩,
     ⟨(blockIndex 117), (blockIndex 136), mark117, mark136, template348, [
       (EN.Certificate.SharedKeys.v28928, maskMove270), (EN.Certificate.SharedKeys.v36866,
       maskMove1017)]⟩,
     ⟨(blockIndex 117), (blockIndex 137), mark117, mark137, template348, [
       (EN.Certificate.SharedKeys.v28920, maskMove270), (EN.Certificate.SharedKeys.v36871,
       maskMove1017)]⟩,
     ⟨(blockIndex 117), (blockIndex 138), mark117, mark138, template348, [
       (EN.Certificate.SharedKeys.v28924, maskMove270), (EN.Certificate.SharedKeys.v36873,
       maskMove1017)]⟩,
     ⟨(blockIndex 117), (blockIndex 139), mark117, mark139, template348, [
       (EN.Certificate.SharedKeys.v28929, maskMove270), (EN.Certificate.SharedKeys.v36869,
       maskMove1017)]⟩,
     ⟨(blockIndex 117), (blockIndex 140), mark117, mark140, template348, [
       (EN.Certificate.SharedKeys.v28921, maskMove270), (EN.Certificate.SharedKeys.v36867,
       maskMove1017)]⟩,
     ⟨(blockIndex 117), (blockIndex 141), mark117, mark141, template348, [
       (EN.Certificate.SharedKeys.v28925, maskMove270), (EN.Certificate.SharedKeys.v36868,
       maskMove1017)]⟩,
     ⟨(blockIndex 117), (blockIndex 142), mark117, mark142, template349, [
       (EN.Certificate.SharedKeys.v30368, maskMove274), (EN.Certificate.SharedKeys.v36920,
       maskMove1025)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives14752
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives14784


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0010

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 117), (blockIndex 143), mark117, mark143, template349, [
      (EN.Certificate.SharedKeys.v30366, maskMove274), (EN.Certificate.SharedKeys.v36918,
      maskMove1025)]⟩,
     ⟨(blockIndex 117), (blockIndex 144), mark117, mark144, template349, [
       (EN.Certificate.SharedKeys.v30367, maskMove274), (EN.Certificate.SharedKeys.v36919,
       maskMove1025)]⟩,
     ⟨(blockIndex 117), (blockIndex 145), mark117, mark145, template349, [
       (EN.Certificate.SharedKeys.v30369, maskMove274), (EN.Certificate.SharedKeys.v36921,
       maskMove1025)]⟩,
     ⟨(blockIndex 117), (blockIndex 146), mark117, mark146, template349, [
       (EN.Certificate.SharedKeys.v30368, maskMove276), (EN.Certificate.SharedKeys.v36910,
       maskMove1025)]⟩,
     ⟨(blockIndex 117), (blockIndex 147), mark117, mark147, template349, [
       (EN.Certificate.SharedKeys.v30370, maskMove274), (EN.Certificate.SharedKeys.v36926,
       maskMove1025)]⟩,
     ⟨(blockIndex 117), (blockIndex 148), mark117, mark148, template349, [
       (EN.Certificate.SharedKeys.v30372, maskMove274), (EN.Certificate.SharedKeys.v36928,
       maskMove1025)]⟩,
     ⟨(blockIndex 117), (blockIndex 149), mark117, mark149, template349, [
       (EN.Certificate.SharedKeys.v30374, maskMove274), (EN.Certificate.SharedKeys.v36924,
       maskMove1025)]⟩,
     ⟨(blockIndex 117), (blockIndex 150), mark117, mark150, template349, [
       (EN.Certificate.SharedKeys.v30370, maskMove276), (EN.Certificate.SharedKeys.v36922,
       maskMove1025)]⟩,
     ⟨(blockIndex 117), (blockIndex 151), mark117, mark151, template349, [
       (EN.Certificate.SharedKeys.v30372, maskMove276), (EN.Certificate.SharedKeys.v36923,
       maskMove1025)]⟩,
     ⟨(blockIndex 117), (blockIndex 152), mark117, mark152, template350, [
       (EN.Certificate.SharedKeys.v08351, maskMove28)]⟩,
     ⟨(blockIndex 117), (blockIndex 153), mark117, mark153, template351, [
       (EN.Certificate.SharedKeys.v28082, maskMove408), (EN.Certificate.SharedKeys.v34929,
       maskMove1158)]⟩,
     ⟨(blockIndex 117), (blockIndex 154), mark117, mark154, template350, [
       (EN.Certificate.SharedKeys.v08338, maskMove28)]⟩,
     ⟨(blockIndex 117), (blockIndex 155), mark117, mark155, template351, [
       (EN.Certificate.SharedKeys.v28074, maskMove408), (EN.Certificate.SharedKeys.v34940,
       maskMove1158)]⟩,
     ⟨(blockIndex 117), (blockIndex 156), mark117, mark156, template350, [
       (EN.Certificate.SharedKeys.v08345, maskMove28)]⟩,
     ⟨(blockIndex 117), (blockIndex 157), mark117, mark157, template351, [
       (EN.Certificate.SharedKeys.v28077, maskMove408), (EN.Certificate.SharedKeys.v34941,
       maskMove1158)]⟩,
     ⟨(blockIndex 117), (blockIndex 158), mark117, mark158, template350, [
       (EN.Certificate.SharedKeys.v08358, maskMove28)]⟩,
     ⟨(blockIndex 117), (blockIndex 159), mark117, mark159, template351, [
       (EN.Certificate.SharedKeys.v28080, maskMove408), (EN.Certificate.SharedKeys.v34935,
       maskMove1158)]⟩,
     ⟨(blockIndex 117), (blockIndex 160), mark117, mark160, template350, [
       (EN.Certificate.SharedKeys.v08365, maskMove28)]⟩,
     ⟨(blockIndex 117), (blockIndex 161), mark117, mark161, template351, [
       (EN.Certificate.SharedKeys.v28075, maskMove408), (EN.Certificate.SharedKeys.v34945,
       maskMove1158)]⟩,
     ⟨(blockIndex 117), (blockIndex 162), mark117, mark162, template350, [
       (EN.Certificate.SharedKeys.v08379, maskMove28)]⟩,
     ⟨(blockIndex 117), (blockIndex 163), mark117, mark163, template351, [
       (EN.Certificate.SharedKeys.v28078, maskMove408), (EN.Certificate.SharedKeys.v34946,
       maskMove1158)]⟩,
     ⟨(blockIndex 117), (blockIndex 164), mark117, mark164, template351, [
       (EN.Certificate.SharedKeys.v28081, maskMove408), (EN.Certificate.SharedKeys.v34947,
       maskMove1158)]⟩,
     ⟨(blockIndex 117), (blockIndex 165), mark117, mark165, template352, [
       (EN.Certificate.SharedKeys.v32531, maskMove416), (EN.Certificate.SharedKeys.v35048,
       maskMove1162)]⟩,
     ⟨(blockIndex 117), (blockIndex 166), mark117, mark166, template352, [
       (EN.Certificate.SharedKeys.v32524, maskMove416), (EN.Certificate.SharedKeys.v35066,
       maskMove1162)]⟩,
     ⟨(blockIndex 117), (blockIndex 167), mark117, mark167, template352, [
       (EN.Certificate.SharedKeys.v32527, maskMove416), (EN.Certificate.SharedKeys.v35067,
       maskMove1162)]⟩,
     ⟨(blockIndex 117), (blockIndex 168), mark117, mark168, template352, [
       (EN.Certificate.SharedKeys.v32530, maskMove416), (EN.Certificate.SharedKeys.v35061,
       maskMove1162)]⟩,
     ⟨(blockIndex 117), (blockIndex 169), mark117, mark169, template352, [
       (EN.Certificate.SharedKeys.v32530, maskMove417), (EN.Certificate.SharedKeys.v35055,
       maskMove1162)]⟩,
     ⟨(blockIndex 117), (blockIndex 170), mark117, mark170, template352, [
       (EN.Certificate.SharedKeys.v32525, maskMove416), (EN.Certificate.SharedKeys.v35071,
       maskMove1162)]⟩,
     ⟨(blockIndex 117), (blockIndex 171), mark117, mark171, template352, [
       (EN.Certificate.SharedKeys.v32528, maskMove416), (EN.Certificate.SharedKeys.v35072,
       maskMove1162)]⟩,
     ⟨(blockIndex 117), (blockIndex 172), mark117, mark172, template352, [
       (EN.Certificate.SharedKeys.v32532, maskMove416), (EN.Certificate.SharedKeys.v35073,
       maskMove1162)]⟩,
     ⟨(blockIndex 117), (blockIndex 173), mark117, mark173, template353, [
       (EN.Certificate.SharedKeys.v34907, maskMove444), (EN.Certificate.SharedKeys.v35686,
       maskMove1176)]⟩,
     ⟨(blockIndex 117), (blockIndex 174), mark117, mark174, template353, [
       (EN.Certificate.SharedKeys.v34916, maskMove444), (EN.Certificate.SharedKeys.v35699,
       maskMove1176)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives14784
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives14816


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 117), (blockIndex 175), mark117, mark175, template353, [
      (EN.Certificate.SharedKeys.v34917, maskMove444), (EN.Certificate.SharedKeys.v35700,
      maskMove1176)]⟩,
     ⟨(blockIndex 117), (blockIndex 176), mark117, mark176, template353, [
       (EN.Certificate.SharedKeys.v34911, maskMove444), (EN.Certificate.SharedKeys.v35693,
       maskMove1176)]⟩,
     ⟨(blockIndex 117), (blockIndex 177), mark117, mark177, template353, [
       (EN.Certificate.SharedKeys.v34918, maskMove444), (EN.Certificate.SharedKeys.v35702,
       maskMove1176)]⟩,
     ⟨(blockIndex 117), (blockIndex 178), mark117, mark178, template353, [
       (EN.Certificate.SharedKeys.v34919, maskMove444), (EN.Certificate.SharedKeys.v35703,
       maskMove1176)]⟩,
     ⟨(blockIndex 117), (blockIndex 179), mark117, mark179, template353, [
       (EN.Certificate.SharedKeys.v34913, maskMove446), (EN.Certificate.SharedKeys.v35701,
       maskMove1176)]⟩,
     ⟨(blockIndex 117), (blockIndex 180), mark117, mark180, template353, [
       (EN.Certificate.SharedKeys.v34922, maskMove444), (EN.Certificate.SharedKeys.v35707,
       maskMove1176)]⟩,
     ⟨(blockIndex 117), (blockIndex 181), mark117, mark181, template354, [
       (EN.Certificate.SharedKeys.v35006, maskMove450), (EN.Certificate.SharedKeys.v35777,
       maskMove1182)]⟩,
     ⟨(blockIndex 117), (blockIndex 182), mark117, mark182, template354, [
       (EN.Certificate.SharedKeys.v35024, maskMove450), (EN.Certificate.SharedKeys.v35798,
       maskMove1182)]⟩,
     ⟨(blockIndex 117), (blockIndex 183), mark117, mark183, template354, [
       (EN.Certificate.SharedKeys.v35025, maskMove450), (EN.Certificate.SharedKeys.v35799,
       maskMove1182)]⟩,
     ⟨(blockIndex 117), (blockIndex 184), mark117, mark184, template354, [
       (EN.Certificate.SharedKeys.v35019, maskMove450), (EN.Certificate.SharedKeys.v35792,
       maskMove1182)]⟩,
     ⟨(blockIndex 117), (blockIndex 185), mark117, mark185, template354, [
       (EN.Certificate.SharedKeys.v35013, maskMove450), (EN.Certificate.SharedKeys.v35785,
       maskMove1182)]⟩,
     ⟨(blockIndex 117), (blockIndex 186), mark117, mark186, template354, [
       (EN.Certificate.SharedKeys.v35027, maskMove450), (EN.Certificate.SharedKeys.v35801,
       maskMove1182)]⟩,
     ⟨(blockIndex 117), (blockIndex 187), mark117, mark187, template354, [
       (EN.Certificate.SharedKeys.v35028, maskMove450), (EN.Certificate.SharedKeys.v35802,
       maskMove1182)]⟩,
     ⟨(blockIndex 117), (blockIndex 188), mark117, mark188, template354, [
       (EN.Certificate.SharedKeys.v35026, maskMove450), (EN.Certificate.SharedKeys.v35800,
       maskMove1182)]⟩,
     ⟨(blockIndex 117), (blockIndex 189), mark117, mark189, template354, [
       (EN.Certificate.SharedKeys.v35031, maskMove450), (EN.Certificate.SharedKeys.v35806,
       maskMove1182)]⟩,
     ⟨(blockIndex 117), (blockIndex 190), mark117, mark190, template355, [
       (EN.Certificate.SharedKeys.v28663, maskMove464), (EN.Certificate.SharedKeys.v37252,
       maskMove1200)]⟩,
     ⟨(blockIndex 117), (blockIndex 191), mark117, mark191, template355, [
       (EN.Certificate.SharedKeys.v28654, maskMove464), (EN.Certificate.SharedKeys.v37250,
       maskMove1200)]⟩,
     ⟨(blockIndex 117), (blockIndex 192), mark117, mark192, template355, [
       (EN.Certificate.SharedKeys.v28658, maskMove464), (EN.Certificate.SharedKeys.v37251,
       maskMove1200)]⟩,
     ⟨(blockIndex 117), (blockIndex 193), mark117, mark193, template355, [
       (EN.Certificate.SharedKeys.v28661, maskMove464), (EN.Certificate.SharedKeys.v37253,
       maskMove1200)]⟩,
     ⟨(blockIndex 117), (blockIndex 194), mark117, mark194, template355, [
       (EN.Certificate.SharedKeys.v28655, maskMove464), (EN.Certificate.SharedKeys.v37258,
       maskMove1200)]⟩,
     ⟨(blockIndex 117), (blockIndex 195), mark117, mark195, template355, [
       (EN.Certificate.SharedKeys.v28659, maskMove464), (EN.Certificate.SharedKeys.v37260,
       maskMove1200)]⟩,
     ⟨(blockIndex 117), (blockIndex 196), mark117, mark196, template355, [
       (EN.Certificate.SharedKeys.v28656, maskMove464), (EN.Certificate.SharedKeys.v37254,
       maskMove1200)]⟩,
     ⟨(blockIndex 117), (blockIndex 197), mark117, mark197, template355, [
       (EN.Certificate.SharedKeys.v28662, maskMove464), (EN.Certificate.SharedKeys.v37256,
       maskMove1200)]⟩,
     ⟨(blockIndex 117), (blockIndex 198), mark117, mark198, template356, [
       (EN.Certificate.SharedKeys.v32717, maskMove467), (EN.Certificate.SharedKeys.v37330,
       maskMove1203)]⟩,
     ⟨(blockIndex 117), (blockIndex 199), mark117, mark199, template356, [
       (EN.Certificate.SharedKeys.v32708, maskMove467), (EN.Certificate.SharedKeys.v37328,
       maskMove1203)]⟩,
     ⟨(blockIndex 117), (blockIndex 200), mark117, mark200, template356, [
       (EN.Certificate.SharedKeys.v32712, maskMove467), (EN.Certificate.SharedKeys.v37329,
       maskMove1203)]⟩,
     ⟨(blockIndex 117), (blockIndex 201), mark117, mark201, template356, [
       (EN.Certificate.SharedKeys.v32716, maskMove467), (EN.Certificate.SharedKeys.v37331,
       maskMove1203)]⟩,
     ⟨(blockIndex 117), (blockIndex 202), mark117, mark202, template356, [
       (EN.Certificate.SharedKeys.v32715, maskMove467), (EN.Certificate.SharedKeys.v37317,
       maskMove1203)]⟩,
     ⟨(blockIndex 117), (blockIndex 203), mark117, mark203, template356, [
       (EN.Certificate.SharedKeys.v32710, maskMove467), (EN.Certificate.SharedKeys.v37336,
       maskMove1203)]⟩,
     ⟨(blockIndex 117), (blockIndex 204), mark117, mark204, template356, [
       (EN.Certificate.SharedKeys.v32713, maskMove467), (EN.Certificate.SharedKeys.v37338,
       maskMove1203)]⟩,
     ⟨(blockIndex 117), (blockIndex 205), mark117, mark205, template356, [
       (EN.Certificate.SharedKeys.v32709, maskMove467), (EN.Certificate.SharedKeys.v37332,
       maskMove1203)]⟩,
     ⟨(blockIndex 117), (blockIndex 206), mark117, mark206, template356, [
       (EN.Certificate.SharedKeys.v32718, maskMove467), (EN.Certificate.SharedKeys.v37334,
       maskMove1203)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives14816
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives14848


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 117), (blockIndex 207), mark117, mark207, template357, [
      (EN.Certificate.SharedKeys.v37093, maskMove477), (EN.Certificate.SharedKeys.v37603,
      maskMove1210)]⟩,
     ⟨(blockIndex 117), (blockIndex 208), mark117, mark208, template357, [
       (EN.Certificate.SharedKeys.v37091, maskMove478), (EN.Certificate.SharedKeys.v37614,
       maskMove1210)]⟩,
     ⟨(blockIndex 117), (blockIndex 209), mark117, mark209, template357, [
       (EN.Certificate.SharedKeys.v37092, maskMove477), (EN.Certificate.SharedKeys.v37615,
       maskMove1210)]⟩,
     ⟨(blockIndex 117), (blockIndex 210), mark117, mark210, template357, [
       (EN.Certificate.SharedKeys.v37094, maskMove477), (EN.Certificate.SharedKeys.v37616,
       maskMove1210)]⟩,
     ⟨(blockIndex 117), (blockIndex 211), mark117, mark211, template357, [
       (EN.Certificate.SharedKeys.v37093, maskMove478), (EN.Certificate.SharedKeys.v37620,
       maskMove1210)]⟩,
     ⟨(blockIndex 117), (blockIndex 212), mark117, mark212, template357, [
       (EN.Certificate.SharedKeys.v37095, maskMove478), (EN.Certificate.SharedKeys.v37621,
       maskMove1210)]⟩,
     ⟨(blockIndex 117), (blockIndex 213), mark117, mark213, template357, [
       (EN.Certificate.SharedKeys.v37095, maskMove477), (EN.Certificate.SharedKeys.v37617,
       maskMove1210)]⟩,
     ⟨(blockIndex 117), (blockIndex 214), mark117, mark214, template357, [
       (EN.Certificate.SharedKeys.v37092, maskMove478), (EN.Certificate.SharedKeys.v37606,
       maskMove1211)]⟩,
     ⟨(blockIndex 117), (blockIndex 215), mark117, mark215, template357, [
       (EN.Certificate.SharedKeys.v37096, maskMove477), (EN.Certificate.SharedKeys.v37619,
       maskMove1210)]⟩,
     ⟨(blockIndex 117), (blockIndex 216), mark117, mark216, template358, [
       (EN.Certificate.SharedKeys.v37141, maskMove481), (EN.Certificate.SharedKeys.v37654,
       maskMove1214)]⟩,
     ⟨(blockIndex 117), (blockIndex 217), mark117, mark217, template358, [
       (EN.Certificate.SharedKeys.v37139, maskMove481), (EN.Certificate.SharedKeys.v37665,
       maskMove1214)]⟩,
     ⟨(blockIndex 117), (blockIndex 218), mark117, mark218, template358, [
       (EN.Certificate.SharedKeys.v37140, maskMove481), (EN.Certificate.SharedKeys.v37666,
       maskMove1214)]⟩,
     ⟨(blockIndex 117), (blockIndex 219), mark117, mark219, template358, [
       (EN.Certificate.SharedKeys.v37142, maskMove481), (EN.Certificate.SharedKeys.v37667,
       maskMove1214)]⟩,
     ⟨(blockIndex 117), (blockIndex 220), mark117, mark220, template358, [
       (EN.Certificate.SharedKeys.v37128, maskMove481), (EN.Certificate.SharedKeys.v37647,
       maskMove1214)]⟩,
     ⟨(blockIndex 117), (blockIndex 221), mark117, mark221, template358, [
       (EN.Certificate.SharedKeys.v37146, maskMove481), (EN.Certificate.SharedKeys.v37671,
       maskMove1214)]⟩,
     ⟨(blockIndex 117), (blockIndex 222), mark117, mark222, template358, [
       (EN.Certificate.SharedKeys.v37148, maskMove481), (EN.Certificate.SharedKeys.v37672,
       maskMove1214)]⟩,
     ⟨(blockIndex 117), (blockIndex 223), mark117, mark223, template358, [
       (EN.Certificate.SharedKeys.v37144, maskMove481), (EN.Certificate.SharedKeys.v37668,
       maskMove1214)]⟩,
     ⟨(blockIndex 117), (blockIndex 224), mark117, mark224, template358, [
       (EN.Certificate.SharedKeys.v37143, maskMove481), (EN.Certificate.SharedKeys.v37657,
       maskMove1215)]⟩,
     ⟨(blockIndex 117), (blockIndex 225), mark117, mark225, template358, [
       (EN.Certificate.SharedKeys.v37145, maskMove481), (EN.Certificate.SharedKeys.v37670,
       maskMove1214)]⟩,
     ⟨(blockIndex 117), (blockIndex 226), mark117, mark226, template363, [
       (EN.Certificate.SharedKeys.v28693, maskMove572), (EN.Certificate.SharedKeys.v37262,
       maskMove1350)]⟩,
     ⟨(blockIndex 117), (blockIndex 227), mark117, mark227, template363, [
       (EN.Certificate.SharedKeys.v28688, maskMove572), (EN.Certificate.SharedKeys.v37261,
       maskMove1350)]⟩,
     ⟨(blockIndex 117), (blockIndex 228), mark117, mark228, template363, [
       (EN.Certificate.SharedKeys.v28658, maskMove572), (EN.Certificate.SharedKeys.v37251,
       maskMove1350)]⟩,
     ⟨(blockIndex 117), (blockIndex 229), mark117, mark229, template363, [
       (EN.Certificate.SharedKeys.v28691, maskMove572), (EN.Certificate.SharedKeys.v37263,
       maskMove1350)]⟩,
     ⟨(blockIndex 117), (blockIndex 230), mark117, mark230, template363, [
       (EN.Certificate.SharedKeys.v28689, maskMove572), (EN.Certificate.SharedKeys.v37270,
       maskMove1350)]⟩,
     ⟨(blockIndex 117), (blockIndex 231), mark117, mark231, template363, [
       (EN.Certificate.SharedKeys.v28667, maskMove572), (EN.Certificate.SharedKeys.v37268,
       maskMove1350)]⟩,
     ⟨(blockIndex 117), (blockIndex 232), mark117, mark232, template363, [
       (EN.Certificate.SharedKeys.v28675, maskMove572), (EN.Certificate.SharedKeys.v37264,
       maskMove1350)]⟩,
     ⟨(blockIndex 117), (blockIndex 233), mark117, mark233, template363, [
       (EN.Certificate.SharedKeys.v28692, maskMove572), (EN.Certificate.SharedKeys.v37266,
       maskMove1350)]⟩,
     ⟨(blockIndex 117), (blockIndex 234), mark117, mark234, template364, [
       (EN.Certificate.SharedKeys.v32751, maskMove575), (EN.Certificate.SharedKeys.v37340,
       maskMove1353)]⟩,
     ⟨(blockIndex 117), (blockIndex 235), mark117, mark235, template364, [
       (EN.Certificate.SharedKeys.v32746, maskMove575), (EN.Certificate.SharedKeys.v37339,
       maskMove1353)]⟩,
     ⟨(blockIndex 117), (blockIndex 236), mark117, mark236, template364, [
       (EN.Certificate.SharedKeys.v32712, maskMove575), (EN.Certificate.SharedKeys.v37329,
       maskMove1353)]⟩,
     ⟨(blockIndex 117), (blockIndex 237), mark117, mark237, template364, [
       (EN.Certificate.SharedKeys.v32750, maskMove575), (EN.Certificate.SharedKeys.v37341,
       maskMove1353)]⟩,
     ⟨(blockIndex 117), (blockIndex 238), mark117, mark238, template364, [
       (EN.Certificate.SharedKeys.v32749, maskMove575), (EN.Certificate.SharedKeys.v37318,
       maskMove1353)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives14848
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives14880


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 117), (blockIndex 239), mark117, mark239, template364, [
      (EN.Certificate.SharedKeys.v32747, maskMove575), (EN.Certificate.SharedKeys.v37348,
      maskMove1353)]⟩,
     ⟨(blockIndex 117), (blockIndex 240), mark117, mark240, template364, [
       (EN.Certificate.SharedKeys.v32731, maskMove575), (EN.Certificate.SharedKeys.v37346,
       maskMove1353)]⟩,
     ⟨(blockIndex 117), (blockIndex 241), mark117, mark241, template364, [
       (EN.Certificate.SharedKeys.v32722, maskMove575), (EN.Certificate.SharedKeys.v37342,
       maskMove1353)]⟩,
     ⟨(blockIndex 117), (blockIndex 242), mark117, mark242, template364, [
       (EN.Certificate.SharedKeys.v32752, maskMove575), (EN.Certificate.SharedKeys.v37344,
       maskMove1353)]⟩,
     ⟨(blockIndex 117), (blockIndex 243), mark117, mark243, template365, [
       (EN.Certificate.SharedKeys.v37098, maskMove585), (EN.Certificate.SharedKeys.v37604,
       maskMove1360)]⟩,
     ⟨(blockIndex 117), (blockIndex 244), mark117, mark244, template365, [
       (EN.Certificate.SharedKeys.v37097, maskMove585), (EN.Certificate.SharedKeys.v37624,
       maskMove1360)]⟩,
     ⟨(blockIndex 117), (blockIndex 245), mark117, mark245, template365, [
       (EN.Certificate.SharedKeys.v37092, maskMove585), (EN.Certificate.SharedKeys.v37615,
       maskMove1360)]⟩,
     ⟨(blockIndex 117), (blockIndex 246), mark117, mark246, template365, [
       (EN.Certificate.SharedKeys.v37099, maskMove585), (EN.Certificate.SharedKeys.v37625,
       maskMove1360)]⟩,
     ⟨(blockIndex 117), (blockIndex 247), mark117, mark247, template365, [
       (EN.Certificate.SharedKeys.v37105, maskMove585), (EN.Certificate.SharedKeys.v37629,
       maskMove1360)]⟩,
     ⟨(blockIndex 117), (blockIndex 248), mark117, mark248, template365, [
       (EN.Certificate.SharedKeys.v37103, maskMove585), (EN.Certificate.SharedKeys.v37628,
       maskMove1360)]⟩,
     ⟨(blockIndex 117), (blockIndex 249), mark117, mark249, template365, [
       (EN.Certificate.SharedKeys.v37101, maskMove585), (EN.Certificate.SharedKeys.v37618,
       maskMove1361)]⟩,
     ⟨(blockIndex 117), (blockIndex 250), mark117, mark250, template365, [
       (EN.Certificate.SharedKeys.v37100, maskMove586), (EN.Certificate.SharedKeys.v37607,
       maskMove1361)]⟩,
     ⟨(blockIndex 117), (blockIndex 251), mark117, mark251, template365, [
       (EN.Certificate.SharedKeys.v37102, maskMove585), (EN.Certificate.SharedKeys.v37627,
       maskMove1360)]⟩,
     ⟨(blockIndex 117), (blockIndex 252), mark117, mark252, template366, [
       (EN.Certificate.SharedKeys.v37151, maskMove589), (EN.Certificate.SharedKeys.v37655,
       maskMove1364)]⟩,
     ⟨(blockIndex 117), (blockIndex 253), mark117, mark253, template366, [
       (EN.Certificate.SharedKeys.v37150, maskMove589), (EN.Certificate.SharedKeys.v37675,
       maskMove1364)]⟩,
     ⟨(blockIndex 117), (blockIndex 254), mark117, mark254, template366, [
       (EN.Certificate.SharedKeys.v37140, maskMove589), (EN.Certificate.SharedKeys.v37666,
       maskMove1364)]⟩,
     ⟨(blockIndex 117), (blockIndex 255), mark117, mark255, template366, [
       (EN.Certificate.SharedKeys.v37152, maskMove589), (EN.Certificate.SharedKeys.v37676,
       maskMove1364)]⟩,
     ⟨(blockIndex 117), (blockIndex 256), mark117, mark256, template366, [
       (EN.Certificate.SharedKeys.v37129, maskMove589), (EN.Certificate.SharedKeys.v37648,
       maskMove1364)]⟩,
     ⟨(blockIndex 117), (blockIndex 257), mark117, mark257, template366, [
       (EN.Certificate.SharedKeys.v37158, maskMove589), (EN.Certificate.SharedKeys.v37680,
       maskMove1364)]⟩,
     ⟨(blockIndex 117), (blockIndex 258), mark117, mark258, template366, [
       (EN.Certificate.SharedKeys.v37156, maskMove589), (EN.Certificate.SharedKeys.v37679,
       maskMove1364)]⟩,
     ⟨(blockIndex 117), (blockIndex 259), mark117, mark259, template366, [
       (EN.Certificate.SharedKeys.v37154, maskMove589), (EN.Certificate.SharedKeys.v37669,
       maskMove1365)]⟩,
     ⟨(blockIndex 117), (blockIndex 260), mark117, mark260, template366, [
       (EN.Certificate.SharedKeys.v37153, maskMove589), (EN.Certificate.SharedKeys.v37658,
       maskMove1365)]⟩,
     ⟨(blockIndex 117), (blockIndex 261), mark117, mark261, template366, [
       (EN.Certificate.SharedKeys.v37155, maskMove589), (EN.Certificate.SharedKeys.v37678,
       maskMove1364)]⟩,
     ⟨(blockIndex 117), (blockIndex 262), mark117, mark262, template359, [
       (EN.Certificate.SharedKeys.v29913, maskMove596), (EN.Certificate.SharedKeys.v37547,
       maskMove1374)]⟩,
     ⟨(blockIndex 117), (blockIndex 263), mark117, mark263, template359, [
       (EN.Certificate.SharedKeys.v29904, maskMove596), (EN.Certificate.SharedKeys.v37545,
       maskMove1374)]⟩,
     ⟨(blockIndex 117), (blockIndex 264), mark117, mark264, template359, [
       (EN.Certificate.SharedKeys.v29908, maskMove596), (EN.Certificate.SharedKeys.v37546,
       maskMove1374)]⟩,
     ⟨(blockIndex 117), (blockIndex 265), mark117, mark265, template359, [
       (EN.Certificate.SharedKeys.v29912, maskMove596), (EN.Certificate.SharedKeys.v37548,
       maskMove1374)]⟩,
     ⟨(blockIndex 117), (blockIndex 266), mark117, mark266, template359, [
       (EN.Certificate.SharedKeys.v29906, maskMove596), (EN.Certificate.SharedKeys.v37554,
       maskMove1374)]⟩,
     ⟨(blockIndex 117), (blockIndex 267), mark117, mark267, template359, [
       (EN.Certificate.SharedKeys.v29910, maskMove596), (EN.Certificate.SharedKeys.v37556,
       maskMove1374)]⟩,
     ⟨(blockIndex 117), (blockIndex 268), mark117, mark268, template359, [
       (EN.Certificate.SharedKeys.v29905, maskMove596), (EN.Certificate.SharedKeys.v37549,
       maskMove1374)]⟩,
     ⟨(blockIndex 117), (blockIndex 269), mark117, mark269, template359, [
       (EN.Certificate.SharedKeys.v29909, maskMove596), (EN.Certificate.SharedKeys.v37550,
       maskMove1374)]⟩,
     ⟨(blockIndex 117), (blockIndex 270), mark117, mark270, template359, [
       (EN.Certificate.SharedKeys.v29914, maskMove596), (EN.Certificate.SharedKeys.v37552,
       maskMove1374)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives14880
end
end
end

section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives14912


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0011

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0010

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 117), (blockIndex 271), mark117, mark271, template360, [
      (EN.Certificate.SharedKeys.v33841, maskMove602), (EN.Certificate.SharedKeys.v37578,
      maskMove1380)]⟩,
     ⟨(blockIndex 117), (blockIndex 272), mark117, mark272, template360, [
       (EN.Certificate.SharedKeys.v33831, maskMove602), (EN.Certificate.SharedKeys.v37576,
       maskMove1380)]⟩,
     ⟨(blockIndex 117), (blockIndex 273), mark117, mark273, template360, [
       (EN.Certificate.SharedKeys.v33835, maskMove602), (EN.Certificate.SharedKeys.v37577,
       maskMove1380)]⟩,
     ⟨(blockIndex 117), (blockIndex 274), mark117, mark274, template360, [
       (EN.Certificate.SharedKeys.v33840, maskMove602), (EN.Certificate.SharedKeys.v37579,
       maskMove1380)]⟩,
     ⟨(blockIndex 117), (blockIndex 275), mark117, mark275, template360, [
       (EN.Certificate.SharedKeys.v33839, maskMove602), (EN.Certificate.SharedKeys.v37572,
       maskMove1380)]⟩,
     ⟨(blockIndex 117), (blockIndex 276), mark117, mark276, template360, [
       (EN.Certificate.SharedKeys.v33833, maskMove602), (EN.Certificate.SharedKeys.v37585,
       maskMove1380)]⟩,
     ⟨(blockIndex 117), (blockIndex 277), mark117, mark277, template360, [
       (EN.Certificate.SharedKeys.v33837, maskMove602), (EN.Certificate.SharedKeys.v37587,
       maskMove1380)]⟩,
     ⟨(blockIndex 117), (blockIndex 278), mark117, mark278, template360, [
       (EN.Certificate.SharedKeys.v33832, maskMove602), (EN.Certificate.SharedKeys.v37580,
       maskMove1380)]⟩,
     ⟨(blockIndex 117), (blockIndex 279), mark117, mark279, template360, [
       (EN.Certificate.SharedKeys.v33836, maskMove602), (EN.Certificate.SharedKeys.v37581,
       maskMove1380)]⟩,
     ⟨(blockIndex 117), (blockIndex 280), mark117, mark280, template360, [
       (EN.Certificate.SharedKeys.v33842, maskMove602), (EN.Certificate.SharedKeys.v37583,
       maskMove1380)]⟩,
     ⟨(blockIndex 117), (blockIndex 281), mark117, mark281, template361, [
       (EN.Certificate.SharedKeys.v37497, maskMove620), (EN.Certificate.SharedKeys.v37732,
       maskMove1398)]⟩,
     ⟨(blockIndex 117), (blockIndex 282), mark117, mark282, template361, [
       (EN.Certificate.SharedKeys.v37495, maskMove622), (EN.Certificate.SharedKeys.v37730,
       maskMove1398)]⟩,
     ⟨(blockIndex 117), (blockIndex 283), mark117, mark283, template361, [
       (EN.Certificate.SharedKeys.v37496, maskMove620), (EN.Certificate.SharedKeys.v37731,
       maskMove1398)]⟩,
     ⟨(blockIndex 117), (blockIndex 284), mark117, mark284, template361, [
       (EN.Certificate.SharedKeys.v37498, maskMove620), (EN.Certificate.SharedKeys.v37733,
       maskMove1398)]⟩,
     ⟨(blockIndex 117), (blockIndex 285), mark117, mark285, template361, [
       (EN.Certificate.SharedKeys.v37497, maskMove622), (EN.Certificate.SharedKeys.v37734,
       maskMove1398)]⟩,
     ⟨(blockIndex 117), (blockIndex 286), mark117, mark286, template361, [
       (EN.Certificate.SharedKeys.v37500, maskMove622), (EN.Certificate.SharedKeys.v37736,
       maskMove1398)]⟩,
     ⟨(blockIndex 117), (blockIndex 287), mark117, mark287, template361, [
       (EN.Certificate.SharedKeys.v37500, maskMove620), (EN.Certificate.SharedKeys.v37712,
       maskMove1398)]⟩,
     ⟨(blockIndex 117), (blockIndex 288), mark117, mark288, template361, [
       (EN.Certificate.SharedKeys.v37496, maskMove622), (EN.Certificate.SharedKeys.v37701,
       maskMove1398)]⟩,
     ⟨(blockIndex 117), (blockIndex 289), mark117, mark289, template361, [
       (EN.Certificate.SharedKeys.v37499, maskMove622), (EN.Certificate.SharedKeys.v37702,
       maskMove1399)]⟩,
     ⟨(blockIndex 117), (blockIndex 290), mark117, mark290, template361, [
       (EN.Certificate.SharedKeys.v37501, maskMove620), (EN.Certificate.SharedKeys.v37725,
       maskMove1398)]⟩,
     ⟨(blockIndex 117), (blockIndex 291), mark117, mark291, template362, [
       (EN.Certificate.SharedKeys.v37519, maskMove628), (EN.Certificate.SharedKeys.v37797,
       maskMove1411)]⟩,
     ⟨(blockIndex 117), (blockIndex 292), mark117, mark292, template362, [
       (EN.Certificate.SharedKeys.v37517, maskMove628), (EN.Certificate.SharedKeys.v37795,
       maskMove1411)]⟩,
     ⟨(blockIndex 117), (blockIndex 293), mark117, mark293, template362, [
       (EN.Certificate.SharedKeys.v37518, maskMove628), (EN.Certificate.SharedKeys.v37796,
       maskMove1411)]⟩,
     ⟨(blockIndex 117), (blockIndex 294), mark117, mark294, template362, [
       (EN.Certificate.SharedKeys.v37520, maskMove628), (EN.Certificate.SharedKeys.v37798,
       maskMove1411)]⟩,
     ⟨(blockIndex 117), (blockIndex 295), mark117, mark295, template362, [
       (EN.Certificate.SharedKeys.v37512, maskMove628), (EN.Certificate.SharedKeys.v37756,
       maskMove1411)]⟩,
     ⟨(blockIndex 117), (blockIndex 296), mark117, mark296, template362, [
       (EN.Certificate.SharedKeys.v37525, maskMove628), (EN.Certificate.SharedKeys.v37799,
       maskMove1411)]⟩,
     ⟨(blockIndex 117), (blockIndex 297), mark117, mark297, template362, [
       (EN.Certificate.SharedKeys.v37527, maskMove628), (EN.Certificate.SharedKeys.v37801,
       maskMove1411)]⟩,
     ⟨(blockIndex 117), (blockIndex 298), mark117, mark298, template362, [
       (EN.Certificate.SharedKeys.v37523, maskMove628), (EN.Certificate.SharedKeys.v37777,
       maskMove1411)]⟩,
     ⟨(blockIndex 117), (blockIndex 299), mark117, mark299, template362, [
       (EN.Certificate.SharedKeys.v37521, maskMove628), (EN.Certificate.SharedKeys.v37766,
       maskMove1411)]⟩,
     ⟨(blockIndex 117), (blockIndex 300), mark117, mark300, template362, [
       (EN.Certificate.SharedKeys.v37522, maskMove628), (EN.Certificate.SharedKeys.v37767,
       maskMove1412)]⟩,
     ⟨(blockIndex 117), (blockIndex 301), mark117, mark301, template362, [
       (EN.Certificate.SharedKeys.v37524, maskMove628), (EN.Certificate.SharedKeys.v37790,
       maskMove1411)]⟩,
     ⟨(blockIndex 119), (blockIndex 119), mark119, mark119, template346, [
       (EN.Certificate.SharedKeys.v20384, maskMove258), (EN.Certificate.SharedKeys.v30470,
       maskMove1009)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives14912
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives14944


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0010

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 119), (blockIndex 120), mark119, mark120, template346, [
      (EN.Certificate.SharedKeys.v20375, maskMove258), (EN.Certificate.SharedKeys.v30472,
      maskMove1009)]⟩,
     ⟨(blockIndex 119), (blockIndex 122), mark119, mark122, template346, [
       (EN.Certificate.SharedKeys.v20381, maskMove259), (EN.Certificate.SharedKeys.v30471,
       maskMove1010)]⟩,
     ⟨(blockIndex 119), (blockIndex 124), mark119, mark124, template347, [
       (EN.Certificate.SharedKeys.v20867, maskMove260), (EN.Certificate.SharedKeys.v30605,
       maskMove1012)]⟩,
     ⟨(blockIndex 119), (blockIndex 125), mark119, mark125, template347, [
       (EN.Certificate.SharedKeys.v20860, maskMove260), (EN.Certificate.SharedKeys.v30589,
       maskMove1012)]⟩,
     ⟨(blockIndex 119), (blockIndex 127), mark119, mark127, template347, [
       (EN.Certificate.SharedKeys.v20871, maskMove260), (EN.Certificate.SharedKeys.v30610,
       maskMove1012)]⟩,
     ⟨(blockIndex 119), (blockIndex 128), mark119, mark128, template347, [
       (EN.Certificate.SharedKeys.v20867, maskMove262), (EN.Certificate.SharedKeys.v30599,
       maskMove1012)]⟩,
     ⟨(blockIndex 119), (blockIndex 129), mark119, mark129, template347, [
       (EN.Certificate.SharedKeys.v20872, maskMove260), (EN.Certificate.SharedKeys.v30613,
       maskMove1012)]⟩,
     ⟨(blockIndex 119), (blockIndex 131), mark119, mark131, template347, [
       (EN.Certificate.SharedKeys.v20872, maskMove262), (EN.Certificate.SharedKeys.v30611,
       maskMove1012)]⟩,
     ⟨(blockIndex 119), (blockIndex 133), mark119, mark133, template348, [
       (EN.Certificate.SharedKeys.v28952, maskMove270), (EN.Certificate.SharedKeys.v36876,
       maskMove1017)]⟩,
     ⟨(blockIndex 119), (blockIndex 134), mark119, mark134, template348, [
       (EN.Certificate.SharedKeys.v28928, maskMove270), (EN.Certificate.SharedKeys.v36866,
       maskMove1017)]⟩,
     ⟨(blockIndex 119), (blockIndex 136), mark119, mark136, template348, [
       (EN.Certificate.SharedKeys.v28954, maskMove270), (EN.Certificate.SharedKeys.v36882,
       maskMove1017)]⟩,
     ⟨(blockIndex 119), (blockIndex 137), mark119, mark137, template348, [
       (EN.Certificate.SharedKeys.v28937, maskMove270), (EN.Certificate.SharedKeys.v36886,
       maskMove1017)]⟩,
     ⟨(blockIndex 119), (blockIndex 139), mark119, mark139, template348, [
       (EN.Certificate.SharedKeys.v28955, maskMove270), (EN.Certificate.SharedKeys.v36884,
       maskMove1017)]⟩,
     ⟨(blockIndex 119), (blockIndex 140), mark119, mark140, template348, [
       (EN.Certificate.SharedKeys.v28944, maskMove270), (EN.Certificate.SharedKeys.v36883,
       maskMove1017)]⟩,
     ⟨(blockIndex 119), (blockIndex 142), mark119, mark142, template349, [
       (EN.Certificate.SharedKeys.v30377, maskMove274), (EN.Certificate.SharedKeys.v36931,
       maskMove1025)]⟩,
     ⟨(blockIndex 119), (blockIndex 143), mark119, mark143, template349, [
       (EN.Certificate.SharedKeys.v30369, maskMove274), (EN.Certificate.SharedKeys.v36921,
       maskMove1025)]⟩,
     ⟨(blockIndex 119), (blockIndex 145), mark119, mark145, template349, [
       (EN.Certificate.SharedKeys.v30382, maskMove274), (EN.Certificate.SharedKeys.v36937,
       maskMove1025)]⟩,
     ⟨(blockIndex 119), (blockIndex 146), mark119, mark146, template349, [
       (EN.Certificate.SharedKeys.v30377, maskMove276), (EN.Certificate.SharedKeys.v36912,
       maskMove1025)]⟩,
     ⟨(blockIndex 119), (blockIndex 147), mark119, mark147, template349, [
       (EN.Certificate.SharedKeys.v30383, maskMove274), (EN.Certificate.SharedKeys.v36941,
       maskMove1025)]⟩,
     ⟨(blockIndex 119), (blockIndex 149), mark119, mark149, template349, [
       (EN.Certificate.SharedKeys.v30385, maskMove274), (EN.Certificate.SharedKeys.v36939,
       maskMove1025)]⟩,
     ⟨(blockIndex 119), (blockIndex 150), mark119, mark150, template349, [
       (EN.Certificate.SharedKeys.v30383, maskMove276), (EN.Certificate.SharedKeys.v36938,
       maskMove1025)]⟩,
     ⟨(blockIndex 119), (blockIndex 152), mark119, mark152, template350, [
       (EN.Certificate.SharedKeys.v08399, maskMove28)]⟩,
     ⟨(blockIndex 119), (blockIndex 153), mark119, mark153, template351, [
       (EN.Certificate.SharedKeys.v28097, maskMove408), (EN.Certificate.SharedKeys.v34928,
       maskMove1158)]⟩,
     ⟨(blockIndex 119), (blockIndex 154), mark119, mark154, template350, [
       (EN.Certificate.SharedKeys.v08358, maskMove28)]⟩,
     ⟨(blockIndex 119), (blockIndex 155), mark119, mark155, template351, [
       (EN.Certificate.SharedKeys.v28080, maskMove408), (EN.Certificate.SharedKeys.v34935,
       maskMove1158)]⟩,
     ⟨(blockIndex 119), (blockIndex 158), mark119, mark158, template350, [
       (EN.Certificate.SharedKeys.v08419, maskMove28)]⟩,
     ⟨(blockIndex 119), (blockIndex 159), mark119, mark159, template351, [
       (EN.Certificate.SharedKeys.v28095, maskMove408), (EN.Certificate.SharedKeys.v34934,
       maskMove1158)]⟩,
     ⟨(blockIndex 119), (blockIndex 160), mark119, mark160, template350, [
       (EN.Certificate.SharedKeys.v08425, maskMove28)]⟩,
     ⟨(blockIndex 119), (blockIndex 161), mark119, mark161, template351, [
       (EN.Certificate.SharedKeys.v28087, maskMove408), (EN.Certificate.SharedKeys.v34938,
       maskMove1158)]⟩,
     ⟨(blockIndex 119), (blockIndex 164), mark119, mark164, template351, [
       (EN.Certificate.SharedKeys.v28096, maskMove408), (EN.Certificate.SharedKeys.v34939,
       maskMove1158)]⟩,
     ⟨(blockIndex 119), (blockIndex 165), mark119, mark165, template352, [
       (EN.Certificate.SharedKeys.v32547, maskMove416), (EN.Certificate.SharedKeys.v35047,
       maskMove1162)]⟩,
     ⟨(blockIndex 119), (blockIndex 166), mark119, mark166, template352, [
       (EN.Certificate.SharedKeys.v32530, maskMove416), (EN.Certificate.SharedKeys.v35061,
       maskMove1162)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives14944
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives14976


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 119), (blockIndex 168), mark119, mark168, template352, [
      (EN.Certificate.SharedKeys.v32545, maskMove416), (EN.Certificate.SharedKeys.v35060,
      maskMove1162)]⟩,
     ⟨(blockIndex 119), (blockIndex 169), mark119, mark169, template352, [
       (EN.Certificate.SharedKeys.v32546, maskMove416), (EN.Certificate.SharedKeys.v35054,
       maskMove1162)]⟩,
     ⟨(blockIndex 119), (blockIndex 170), mark119, mark170, template352, [
       (EN.Certificate.SharedKeys.v32537, maskMove416), (EN.Certificate.SharedKeys.v35064,
       maskMove1162)]⟩,
     ⟨(blockIndex 119), (blockIndex 172), mark119, mark172, template352, [
       (EN.Certificate.SharedKeys.v32548, maskMove416), (EN.Certificate.SharedKeys.v35065,
       maskMove1162)]⟩,
     ⟨(blockIndex 119), (blockIndex 173), mark119, mark173, template353, [
       (EN.Certificate.SharedKeys.v34906, maskMove444), (EN.Certificate.SharedKeys.v35685,
       maskMove1176)]⟩,
     ⟨(blockIndex 119), (blockIndex 174), mark119, mark174, template353, [
       (EN.Certificate.SharedKeys.v34911, maskMove444), (EN.Certificate.SharedKeys.v35693,
       maskMove1176)]⟩,
     ⟨(blockIndex 119), (blockIndex 176), mark119, mark176, template353, [
       (EN.Certificate.SharedKeys.v34910, maskMove444), (EN.Certificate.SharedKeys.v35692,
       maskMove1176)]⟩,
     ⟨(blockIndex 119), (blockIndex 177), mark119, mark177, template353, [
       (EN.Certificate.SharedKeys.v34913, maskMove444), (EN.Certificate.SharedKeys.v35695,
       maskMove1176)]⟩,
     ⟨(blockIndex 119), (blockIndex 179), mark119, mark179, template353, [
       (EN.Certificate.SharedKeys.v34912, maskMove444), (EN.Certificate.SharedKeys.v35694,
       maskMove1176)]⟩,
     ⟨(blockIndex 119), (blockIndex 180), mark119, mark180, template353, [
       (EN.Certificate.SharedKeys.v34915, maskMove444), (EN.Certificate.SharedKeys.v35698,
       maskMove1176)]⟩,
     ⟨(blockIndex 119), (blockIndex 181), mark119, mark181, template354, [
       (EN.Certificate.SharedKeys.v35005, maskMove450), (EN.Certificate.SharedKeys.v35776,
       maskMove1182)]⟩,
     ⟨(blockIndex 119), (blockIndex 182), mark119, mark182, template354, [
       (EN.Certificate.SharedKeys.v35019, maskMove450), (EN.Certificate.SharedKeys.v35792,
       maskMove1182)]⟩,
     ⟨(blockIndex 119), (blockIndex 184), mark119, mark184, template354, [
       (EN.Certificate.SharedKeys.v35018, maskMove450), (EN.Certificate.SharedKeys.v35791,
       maskMove1182)]⟩,
     ⟨(blockIndex 119), (blockIndex 185), mark119, mark185, template354, [
       (EN.Certificate.SharedKeys.v35012, maskMove450), (EN.Certificate.SharedKeys.v35784,
       maskMove1182)]⟩,
     ⟨(blockIndex 119), (blockIndex 186), mark119, mark186, template354, [
       (EN.Certificate.SharedKeys.v35021, maskMove450), (EN.Certificate.SharedKeys.v35794,
       maskMove1182)]⟩,
     ⟨(blockIndex 119), (blockIndex 188), mark119, mark188, template354, [
       (EN.Certificate.SharedKeys.v35020, maskMove450), (EN.Certificate.SharedKeys.v35793,
       maskMove1182)]⟩,
     ⟨(blockIndex 119), (blockIndex 189), mark119, mark189, template354, [
       (EN.Certificate.SharedKeys.v35023, maskMove450), (EN.Certificate.SharedKeys.v35797,
       maskMove1182)]⟩,
     ⟨(blockIndex 119), (blockIndex 190), mark119, mark190, template355, [
       (EN.Certificate.SharedKeys.v28705, maskMove464), (EN.Certificate.SharedKeys.v37272,
       maskMove1200)]⟩,
     ⟨(blockIndex 119), (blockIndex 191), mark119, mark191, template355, [
       (EN.Certificate.SharedKeys.v28661, maskMove464), (EN.Certificate.SharedKeys.v37253,
       maskMove1200)]⟩,
     ⟨(blockIndex 119), (blockIndex 192), mark119, mark192, template355, [
       (EN.Certificate.SharedKeys.v28691, maskMove464), (EN.Certificate.SharedKeys.v37263,
       maskMove1200)]⟩,
     ⟨(blockIndex 119), (blockIndex 193), mark119, mark193, template355, [
       (EN.Certificate.SharedKeys.v28703, maskMove464), (EN.Certificate.SharedKeys.v37280,
       maskMove1200)]⟩,
     ⟨(blockIndex 119), (blockIndex 194), mark119, mark194, template355, [
       (EN.Certificate.SharedKeys.v28670, maskMove464), (EN.Certificate.SharedKeys.v37285,
       maskMove1200)]⟩,
     ⟨(blockIndex 119), (blockIndex 195), mark119, mark195, template355, [
       (EN.Certificate.SharedKeys.v28696, maskMove464), (EN.Certificate.SharedKeys.v37287,
       maskMove1200)]⟩,
     ⟨(blockIndex 119), (blockIndex 196), mark119, mark196, template355, [
       (EN.Certificate.SharedKeys.v28678, maskMove464), (EN.Certificate.SharedKeys.v37281,
       maskMove1200)]⟩,
     ⟨(blockIndex 119), (blockIndex 197), mark119, mark197, template355, [
       (EN.Certificate.SharedKeys.v28704, maskMove464), (EN.Certificate.SharedKeys.v37283,
       maskMove1200)]⟩,
     ⟨(blockIndex 119), (blockIndex 198), mark119, mark198, template356, [
       (EN.Certificate.SharedKeys.v32769, maskMove467), (EN.Certificate.SharedKeys.v37350,
       maskMove1203)]⟩,
     ⟨(blockIndex 119), (blockIndex 199), mark119, mark199, template356, [
       (EN.Certificate.SharedKeys.v32716, maskMove467), (EN.Certificate.SharedKeys.v37331,
       maskMove1203)]⟩,
     ⟨(blockIndex 119), (blockIndex 200), mark119, mark200, template356, [
       (EN.Certificate.SharedKeys.v32750, maskMove467), (EN.Certificate.SharedKeys.v37341,
       maskMove1203)]⟩,
     ⟨(blockIndex 119), (blockIndex 201), mark119, mark201, template356, [
       (EN.Certificate.SharedKeys.v32768, maskMove467), (EN.Certificate.SharedKeys.v37358,
       maskMove1203)]⟩,
     ⟨(blockIndex 119), (blockIndex 202), mark119, mark202, template356, [
       (EN.Certificate.SharedKeys.v32765, maskMove467), (EN.Certificate.SharedKeys.v37320,
       maskMove1203)]⟩,
     ⟨(blockIndex 119), (blockIndex 203), mark119, mark203, template356, [
       (EN.Certificate.SharedKeys.v32735, maskMove467), (EN.Certificate.SharedKeys.v37363,
       maskMove1203)]⟩,
     ⟨(blockIndex 119), (blockIndex 204), mark119, mark204, template356, [
       (EN.Certificate.SharedKeys.v32756, maskMove467), (EN.Certificate.SharedKeys.v37365,
       maskMove1203)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives14976
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives15008


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 119), (blockIndex 205), mark119, mark205, template356, [
      (EN.Certificate.SharedKeys.v32726, maskMove467), (EN.Certificate.SharedKeys.v37359,
      maskMove1203)]⟩,
     ⟨(blockIndex 119), (blockIndex 206), mark119, mark206, template356, [
       (EN.Certificate.SharedKeys.v32770, maskMove467), (EN.Certificate.SharedKeys.v37361,
       maskMove1203)]⟩,
     ⟨(blockIndex 119), (blockIndex 207), mark119, mark207, template357, [
       (EN.Certificate.SharedKeys.v37108, maskMove477), (EN.Certificate.SharedKeys.v37605,
       maskMove1210)]⟩,
     ⟨(blockIndex 119), (blockIndex 208), mark119, mark208, template357, [
       (EN.Certificate.SharedKeys.v37094, maskMove477), (EN.Certificate.SharedKeys.v37616,
       maskMove1210)]⟩,
     ⟨(blockIndex 119), (blockIndex 209), mark119, mark209, template357, [
       (EN.Certificate.SharedKeys.v37099, maskMove477), (EN.Certificate.SharedKeys.v37625,
       maskMove1210)]⟩,
     ⟨(blockIndex 119), (blockIndex 210), mark119, mark210, template357, [
       (EN.Certificate.SharedKeys.v37115, maskMove477), (EN.Certificate.SharedKeys.v37632,
       maskMove1210)]⟩,
     ⟨(blockIndex 119), (blockIndex 211), mark119, mark211, template357, [
       (EN.Certificate.SharedKeys.v37112, maskMove478), (EN.Certificate.SharedKeys.v37634,
       maskMove1210)]⟩,
     ⟨(blockIndex 119), (blockIndex 212), mark119, mark212, template357, [
       (EN.Certificate.SharedKeys.v37119, maskMove477), (EN.Certificate.SharedKeys.v37635,
       maskMove1210)]⟩,
     ⟨(blockIndex 119), (blockIndex 213), mark119, mark213, template357, [
       (EN.Certificate.SharedKeys.v37116, maskMove477), (EN.Certificate.SharedKeys.v37619,
       maskMove1211)]⟩,
     ⟨(blockIndex 119), (blockIndex 214), mark119, mark214, template357, [
       (EN.Certificate.SharedKeys.v37104, maskMove478), (EN.Certificate.SharedKeys.v37609,
       maskMove1211)]⟩,
     ⟨(blockIndex 119), (blockIndex 215), mark119, mark215, template357, [
       (EN.Certificate.SharedKeys.v37117, maskMove477), (EN.Certificate.SharedKeys.v37633,
       maskMove1210)]⟩,
     ⟨(blockIndex 119), (blockIndex 216), mark119, mark216, template358, [
       (EN.Certificate.SharedKeys.v37161, maskMove481), (EN.Certificate.SharedKeys.v37656,
       maskMove1214)]⟩,
     ⟨(blockIndex 119), (blockIndex 217), mark119, mark217, template358, [
       (EN.Certificate.SharedKeys.v37142, maskMove481), (EN.Certificate.SharedKeys.v37667,
       maskMove1214)]⟩,
     ⟨(blockIndex 119), (blockIndex 218), mark119, mark218, template358, [
       (EN.Certificate.SharedKeys.v37152, maskMove481), (EN.Certificate.SharedKeys.v37676,
       maskMove1214)]⟩,
     ⟨(blockIndex 119), (blockIndex 219), mark119, mark219, template358, [
       (EN.Certificate.SharedKeys.v37169, maskMove481), (EN.Certificate.SharedKeys.v37683,
       maskMove1214)]⟩,
     ⟨(blockIndex 119), (blockIndex 220), mark119, mark220, template358, [
       (EN.Certificate.SharedKeys.v37131, maskMove481), (EN.Certificate.SharedKeys.v37649,
       maskMove1214)]⟩,
     ⟨(blockIndex 119), (blockIndex 221), mark119, mark221, template358, [
       (EN.Certificate.SharedKeys.v37173, maskMove481), (EN.Certificate.SharedKeys.v37685,
       maskMove1214)]⟩,
     ⟨(blockIndex 119), (blockIndex 222), mark119, mark222, template358, [
       (EN.Certificate.SharedKeys.v37175, maskMove481), (EN.Certificate.SharedKeys.v37686,
       maskMove1214)]⟩,
     ⟨(blockIndex 119), (blockIndex 223), mark119, mark223, template358, [
       (EN.Certificate.SharedKeys.v37171, maskMove481), (EN.Certificate.SharedKeys.v37670,
       maskMove1215)]⟩,
     ⟨(blockIndex 119), (blockIndex 224), mark119, mark224, template358, [
       (EN.Certificate.SharedKeys.v37170, maskMove481), (EN.Certificate.SharedKeys.v37660,
       maskMove1215)]⟩,
     ⟨(blockIndex 119), (blockIndex 225), mark119, mark225, template358, [
       (EN.Certificate.SharedKeys.v37172, maskMove481), (EN.Certificate.SharedKeys.v37684,
       maskMove1214)]⟩,
     ⟨(blockIndex 119), (blockIndex 262), mark119, mark262, template359, [
       (EN.Certificate.SharedKeys.v29937, maskMove596), (EN.Certificate.SharedKeys.v37558,
       maskMove1374)]⟩,
     ⟨(blockIndex 119), (blockIndex 263), mark119, mark263, template359, [
       (EN.Certificate.SharedKeys.v29912, maskMove596), (EN.Certificate.SharedKeys.v37548,
       maskMove1374)]⟩,
     ⟨(blockIndex 119), (blockIndex 265), mark119, mark265, template359, [
       (EN.Certificate.SharedKeys.v29936, maskMove596), (EN.Certificate.SharedKeys.v37563,
       maskMove1374)]⟩,
     ⟨(blockIndex 119), (blockIndex 266), mark119, mark266, template359, [
       (EN.Certificate.SharedKeys.v29928, maskMove596), (EN.Certificate.SharedKeys.v37566,
       maskMove1374)]⟩,
     ⟨(blockIndex 119), (blockIndex 268), mark119, mark268, template359, [
       (EN.Certificate.SharedKeys.v29921, maskMove596), (EN.Certificate.SharedKeys.v37552,
       maskMove1376)]⟩,
     ⟨(blockIndex 119), (blockIndex 270), mark119, mark270, template359, [
       (EN.Certificate.SharedKeys.v29938, maskMove596), (EN.Certificate.SharedKeys.v37564,
       maskMove1374)]⟩,
     ⟨(blockIndex 119), (blockIndex 271), mark119, mark271, template360, [
       (EN.Certificate.SharedKeys.v33872, maskMove602), (EN.Certificate.SharedKeys.v37589,
       maskMove1380)]⟩,
     ⟨(blockIndex 119), (blockIndex 272), mark119, mark272, template360, [
       (EN.Certificate.SharedKeys.v33840, maskMove602), (EN.Certificate.SharedKeys.v37579,
       maskMove1380)]⟩,
     ⟨(blockIndex 119), (blockIndex 274), mark119, mark274, template360, [
       (EN.Certificate.SharedKeys.v33871, maskMove602), (EN.Certificate.SharedKeys.v37594,
       maskMove1380)]⟩,
     ⟨(blockIndex 119), (blockIndex 275), mark119, mark275, template360, [
       (EN.Certificate.SharedKeys.v33868, maskMove602), (EN.Certificate.SharedKeys.v37574,
       maskMove1380)]⟩,
     ⟨(blockIndex 119), (blockIndex 276), mark119, mark276, template360, [
       (EN.Certificate.SharedKeys.v33858, maskMove602), (EN.Certificate.SharedKeys.v37597,
       maskMove1380)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives15008
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives1504


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0001

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0003

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 8), (blockIndex 196), mark8, mark196, template56, [
      (EN.Certificate.SharedKeys.v09896, maskMove56)]⟩,
     ⟨(blockIndex 8), (blockIndex 197), mark8, mark197, template56, [
       (EN.Certificate.SharedKeys.v09903, maskMove56)]⟩,
     ⟨(blockIndex 8), (blockIndex 198), mark8, mark198, template57, [
       (EN.Certificate.SharedKeys.v10069, maskMove57)]⟩,
     ⟨(blockIndex 8), (blockIndex 199), mark8, mark199, template57, [
       (EN.Certificate.SharedKeys.v10116, maskMove57)]⟩,
     ⟨(blockIndex 8), (blockIndex 200), mark8, mark200, template57, [
       (EN.Certificate.SharedKeys.v10123, maskMove58)]⟩,
     ⟨(blockIndex 8), (blockIndex 201), mark8, mark201, template57, [
       (EN.Certificate.SharedKeys.v10123, maskMove57)]⟩,
     ⟨(blockIndex 8), (blockIndex 202), mark8, mark202, template57, [
       (EN.Certificate.SharedKeys.v10069, maskMove58)]⟩,
     ⟨(blockIndex 8), (blockIndex 203), mark8, mark203, template57, [
       (EN.Certificate.SharedKeys.v10130, maskMove57)]⟩,
     ⟨(blockIndex 8), (blockIndex 204), mark8, mark204, template57, [
       (EN.Certificate.SharedKeys.v10137, maskMove57)]⟩,
     ⟨(blockIndex 8), (blockIndex 205), mark8, mark205, template57, [
       (EN.Certificate.SharedKeys.v10130, maskMove58)]⟩,
     ⟨(blockIndex 8), (blockIndex 206), mark8, mark206, template57, [
       (EN.Certificate.SharedKeys.v10137, maskMove58)]⟩,
     ⟨(blockIndex 8), (blockIndex 207), mark8, mark207, template58, [
       (EN.Certificate.SharedKeys.v10424, maskMove59)]⟩,
     ⟨(blockIndex 8), (blockIndex 208), mark8, mark208, template58, [
       (EN.Certificate.SharedKeys.v10480, maskMove59)]⟩,
     ⟨(blockIndex 8), (blockIndex 209), mark8, mark209, template58, [
       (EN.Certificate.SharedKeys.v10494, maskMove59)]⟩,
     ⟨(blockIndex 8), (blockIndex 210), mark8, mark210, template58, [
       (EN.Certificate.SharedKeys.v10487, maskMove59)]⟩,
     ⟨(blockIndex 8), (blockIndex 211), mark8, mark211, template58, [
       (EN.Certificate.SharedKeys.v10508, maskMove59)]⟩,
     ⟨(blockIndex 8), (blockIndex 212), mark8, mark212, template58, [
       (EN.Certificate.SharedKeys.v10515, maskMove59)]⟩,
     ⟨(blockIndex 8), (blockIndex 213), mark8, mark213, template58, [
       (EN.Certificate.SharedKeys.v10501, maskMove59)]⟩,
     ⟨(blockIndex 8), (blockIndex 214), mark8, mark214, template58, [
       (EN.Certificate.SharedKeys.v10522, maskMove59)]⟩,
     ⟨(blockIndex 8), (blockIndex 215), mark8, mark215, template58, [
       (EN.Certificate.SharedKeys.v10529, maskMove59)]⟩,
     ⟨(blockIndex 8), (blockIndex 216), mark8, mark216, template59, [
       (EN.Certificate.SharedKeys.v10744, maskMove60)]⟩,
     ⟨(blockIndex 8), (blockIndex 217), mark8, mark217, template59, [
       (EN.Certificate.SharedKeys.v10798, maskMove60)]⟩,
     ⟨(blockIndex 8), (blockIndex 218), mark8, mark218, template59, [
       (EN.Certificate.SharedKeys.v10805, maskMove61)]⟩,
     ⟨(blockIndex 8), (blockIndex 219), mark8, mark219, template59, [
       (EN.Certificate.SharedKeys.v10805, maskMove60)]⟩,
     ⟨(blockIndex 8), (blockIndex 220), mark8, mark220, template59, [
       (EN.Certificate.SharedKeys.v10744, maskMove61)]⟩,
     ⟨(blockIndex 8), (blockIndex 221), mark8, mark221, template59, [
       (EN.Certificate.SharedKeys.v10817, maskMove60)]⟩,
     ⟨(blockIndex 8), (blockIndex 222), mark8, mark222, template59, [
       (EN.Certificate.SharedKeys.v10824, maskMove60)]⟩,
     ⟨(blockIndex 8), (blockIndex 223), mark8, mark223, template59, [
       (EN.Certificate.SharedKeys.v10810, maskMove60)]⟩,
     ⟨(blockIndex 8), (blockIndex 224), mark8, mark224, template59, [
       (EN.Certificate.SharedKeys.v10817, maskMove61)]⟩,
     ⟨(blockIndex 8), (blockIndex 225), mark8, mark225, template59, [
       (EN.Certificate.SharedKeys.v10824, maskMove61)]⟩,
     ⟨(blockIndex 8), (blockIndex 226), mark8, mark226, template96, [
       (EN.Certificate.SharedKeys.v09826, maskMove62)]⟩,
     ⟨(blockIndex 8), (blockIndex 227), mark8, mark227, template96, [
       (EN.Certificate.SharedKeys.v09952, maskMove62)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives1504
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives15040


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0011

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0010

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 119), (blockIndex 278), mark119, mark278, template360, [
      (EN.Certificate.SharedKeys.v33850, maskMove602), (EN.Certificate.SharedKeys.v37583,
      maskMove1382)]⟩,
     ⟨(blockIndex 119), (blockIndex 280), mark119, mark280, template360, [
       (EN.Certificate.SharedKeys.v33873, maskMove602), (EN.Certificate.SharedKeys.v37595,
       maskMove1380)]⟩,
     ⟨(blockIndex 119), (blockIndex 281), mark119, mark281, template361, [
       (EN.Certificate.SharedKeys.v37503, maskMove620), (EN.Certificate.SharedKeys.v37739,
       maskMove1398)]⟩,
     ⟨(blockIndex 119), (blockIndex 282), mark119, mark282, template361, [
       (EN.Certificate.SharedKeys.v37498, maskMove620), (EN.Certificate.SharedKeys.v37733,
       maskMove1398)]⟩,
     ⟨(blockIndex 119), (blockIndex 284), mark119, mark284, template361, [
       (EN.Certificate.SharedKeys.v37508, maskMove620), (EN.Certificate.SharedKeys.v37742,
       maskMove1398)]⟩,
     ⟨(blockIndex 119), (blockIndex 285), mark119, mark285, template361, [
       (EN.Certificate.SharedKeys.v37507, maskMove622), (EN.Certificate.SharedKeys.v37743,
       maskMove1398)]⟩,
     ⟨(blockIndex 119), (blockIndex 287), mark119, mark287, template361, [
       (EN.Certificate.SharedKeys.v37505, maskMove621), (EN.Certificate.SharedKeys.v37714,
       maskMove1398)]⟩,
     ⟨(blockIndex 119), (blockIndex 288), mark119, mark288, template361, [
       (EN.Certificate.SharedKeys.v37501, maskMove621), (EN.Certificate.SharedKeys.v37704,
       maskMove1398)]⟩,
     ⟨(blockIndex 119), (blockIndex 290), mark119, mark290, template361, [
       (EN.Certificate.SharedKeys.v37509, maskMove620), (EN.Certificate.SharedKeys.v37727,
       maskMove1398)]⟩,
     ⟨(blockIndex 119), (blockIndex 291), mark119, mark291, template362, [
       (EN.Certificate.SharedKeys.v37530, maskMove628), (EN.Certificate.SharedKeys.v37804,
       maskMove1411)]⟩,
     ⟨(blockIndex 119), (blockIndex 292), mark119, mark292, template362, [
       (EN.Certificate.SharedKeys.v37520, maskMove628), (EN.Certificate.SharedKeys.v37798,
       maskMove1411)]⟩,
     ⟨(blockIndex 119), (blockIndex 294), mark119, mark294, template362, [
       (EN.Certificate.SharedKeys.v37535, maskMove628), (EN.Certificate.SharedKeys.v37807,
       maskMove1411)]⟩,
     ⟨(blockIndex 119), (blockIndex 295), mark119, mark295, template362, [
       (EN.Certificate.SharedKeys.v37514, maskMove628), (EN.Certificate.SharedKeys.v37758,
       maskMove1411)]⟩,
     ⟨(blockIndex 119), (blockIndex 296), mark119, mark296, template362, [
       (EN.Certificate.SharedKeys.v37537, maskMove628), (EN.Certificate.SharedKeys.v37808,
       maskMove1411)]⟩,
     ⟨(blockIndex 119), (blockIndex 298), mark119, mark298, template362, [
       (EN.Certificate.SharedKeys.v37532, maskMove630), (EN.Certificate.SharedKeys.v37779,
       maskMove1411)]⟩,
     ⟨(blockIndex 119), (blockIndex 299), mark119, mark299, template362, [
       (EN.Certificate.SharedKeys.v37524, maskMove630), (EN.Certificate.SharedKeys.v37769,
       maskMove1411)]⟩,
     ⟨(blockIndex 119), (blockIndex 301), mark119, mark301, template362, [
       (EN.Certificate.SharedKeys.v37536, maskMove628), (EN.Certificate.SharedKeys.v37792,
       maskMove1411)]⟩,
     ⟨(blockIndex 120), (blockIndex 120), mark120, mark120, template346, [
       (EN.Certificate.SharedKeys.v20370, maskMove258), (EN.Certificate.SharedKeys.v30481,
       maskMove1009)]⟩,
     ⟨(blockIndex 120), (blockIndex 121), mark120, mark121, template346, [
       (EN.Certificate.SharedKeys.v20372, maskMove258), (EN.Certificate.SharedKeys.v30482,
       maskMove1009)]⟩,
     ⟨(blockIndex 120), (blockIndex 122), mark120, mark122, template346, [
       (EN.Certificate.SharedKeys.v20371, maskMove259), (EN.Certificate.SharedKeys.v30476,
       maskMove1010)]⟩,
     ⟨(blockIndex 120), (blockIndex 123), mark120, mark123, template346, [
       (EN.Certificate.SharedKeys.v20373, maskMove259), (EN.Certificate.SharedKeys.v30479,
       maskMove1011)]⟩,
     ⟨(blockIndex 120), (blockIndex 124), mark120, mark124, template347, [
       (EN.Certificate.SharedKeys.v20868, maskMove260), (EN.Certificate.SharedKeys.v30608,
       maskMove1012)]⟩,
     ⟨(blockIndex 120), (blockIndex 125), mark120, mark125, template347, [
       (EN.Certificate.SharedKeys.v20861, maskMove260), (EN.Certificate.SharedKeys.v30592,
       maskMove1012)]⟩,
     ⟨(blockIndex 120), (blockIndex 126), mark120, mark126, template347, [
       (EN.Certificate.SharedKeys.v20863, maskMove261), (EN.Certificate.SharedKeys.v30595,
       maskMove1013)]⟩,
     ⟨(blockIndex 120), (blockIndex 127), mark120, mark127, template347, [
       (EN.Certificate.SharedKeys.v20872, maskMove260), (EN.Certificate.SharedKeys.v30613,
       maskMove1012)]⟩,
     ⟨(blockIndex 120), (blockIndex 128), mark120, mark128, template347, [
       (EN.Certificate.SharedKeys.v20869, maskMove262), (EN.Certificate.SharedKeys.v30602,
       maskMove1012)]⟩,
     ⟨(blockIndex 120), (blockIndex 129), mark120, mark129, template347, [
       (EN.Certificate.SharedKeys.v20874, maskMove260), (EN.Certificate.SharedKeys.v30627,
       maskMove1012)]⟩,
     ⟨(blockIndex 120), (blockIndex 130), mark120, mark130, template347, [
       (EN.Certificate.SharedKeys.v20877, maskMove260), (EN.Certificate.SharedKeys.v30628,
       maskMove1012)]⟩,
     ⟨(blockIndex 120), (blockIndex 131), mark120, mark131, template347, [
       (EN.Certificate.SharedKeys.v20875, maskMove260), (EN.Certificate.SharedKeys.v30617,
       maskMove1012)]⟩,
     ⟨(blockIndex 120), (blockIndex 132), mark120, mark132, template347, [
       (EN.Certificate.SharedKeys.v20878, maskMove260), (EN.Certificate.SharedKeys.v30620,
       maskMove1013)]⟩,
     ⟨(blockIndex 120), (blockIndex 133), mark120, mark133, template348, [
       (EN.Certificate.SharedKeys.v28936, maskMove270), (EN.Certificate.SharedKeys.v36880,
       maskMove1017)]⟩,
     ⟨(blockIndex 120), (blockIndex 134), mark120, mark134, template348, [
       (EN.Certificate.SharedKeys.v28920, maskMove270), (EN.Certificate.SharedKeys.v36871,
       maskMove1017)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives15040
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives15072


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0010

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 120), (blockIndex 135), mark120, mark135, template348, [
      (EN.Certificate.SharedKeys.v28924, maskMove271), (EN.Certificate.SharedKeys.v36873,
      maskMove1018)]⟩,
     ⟨(blockIndex 120), (blockIndex 136), mark120, mark136, template348, [
       (EN.Certificate.SharedKeys.v28937, maskMove270), (EN.Certificate.SharedKeys.v36886,
       maskMove1017)]⟩,
     ⟨(blockIndex 120), (blockIndex 137), mark120, mark137, template348, [
       (EN.Certificate.SharedKeys.v28930, maskMove270), (EN.Certificate.SharedKeys.v36903,
       maskMove1017)]⟩,
     ⟨(blockIndex 120), (blockIndex 138), mark120, mark138, template348, [
       (EN.Certificate.SharedKeys.v28933, maskMove270), (EN.Certificate.SharedKeys.v36905,
       maskMove1017)]⟩,
     ⟨(blockIndex 120), (blockIndex 139), mark120, mark139, template348, [
       (EN.Certificate.SharedKeys.v28938, maskMove270), (EN.Certificate.SharedKeys.v36898,
       maskMove1017)]⟩,
     ⟨(blockIndex 120), (blockIndex 140), mark120, mark140, template348, [
       (EN.Certificate.SharedKeys.v28931, maskMove270), (EN.Certificate.SharedKeys.v36892,
       maskMove1017)]⟩,
     ⟨(blockIndex 120), (blockIndex 141), mark120, mark141, template348, [
       (EN.Certificate.SharedKeys.v28934, maskMove270), (EN.Certificate.SharedKeys.v36894,
       maskMove1018)]⟩,
     ⟨(blockIndex 120), (blockIndex 142), mark120, mark142, template349, [
       (EN.Certificate.SharedKeys.v30378, maskMove274), (EN.Certificate.SharedKeys.v36935,
       maskMove1025)]⟩,
     ⟨(blockIndex 120), (blockIndex 143), mark120, mark143, template349, [
       (EN.Certificate.SharedKeys.v30370, maskMove274), (EN.Certificate.SharedKeys.v36926,
       maskMove1025)]⟩,
     ⟨(blockIndex 120), (blockIndex 144), mark120, mark144, template349, [
       (EN.Certificate.SharedKeys.v30372, maskMove275), (EN.Certificate.SharedKeys.v36928,
       maskMove1026)]⟩,
     ⟨(blockIndex 120), (blockIndex 145), mark120, mark145, template349, [
       (EN.Certificate.SharedKeys.v30383, maskMove274), (EN.Certificate.SharedKeys.v36941,
       maskMove1025)]⟩,
     ⟨(blockIndex 120), (blockIndex 146), mark120, mark146, template349, [
       (EN.Certificate.SharedKeys.v30379, maskMove276), (EN.Certificate.SharedKeys.v36916,
       maskMove1025)]⟩,
     ⟨(blockIndex 120), (blockIndex 147), mark120, mark147, template349, [
       (EN.Certificate.SharedKeys.v30386, maskMove274), (EN.Certificate.SharedKeys.v36958,
       maskMove1025)]⟩,
     ⟨(blockIndex 120), (blockIndex 148), mark120, mark148, template349, [
       (EN.Certificate.SharedKeys.v30389, maskMove274), (EN.Certificate.SharedKeys.v36960,
       maskMove1025)]⟩,
     ⟨(blockIndex 120), (blockIndex 149), mark120, mark149, template349, [
       (EN.Certificate.SharedKeys.v30392, maskMove274), (EN.Certificate.SharedKeys.v36953,
       maskMove1025)]⟩,
     ⟨(blockIndex 120), (blockIndex 150), mark120, mark150, template349, [
       (EN.Certificate.SharedKeys.v30387, maskMove274), (EN.Certificate.SharedKeys.v36947,
       maskMove1025)]⟩,
     ⟨(blockIndex 120), (blockIndex 151), mark120, mark151, template349, [
       (EN.Certificate.SharedKeys.v30390, maskMove274), (EN.Certificate.SharedKeys.v36949,
       maskMove1026)]⟩,
     ⟨(blockIndex 120), (blockIndex 152), mark120, mark152, template350, [
       (EN.Certificate.SharedKeys.v08405, maskMove28)]⟩,
     ⟨(blockIndex 120), (blockIndex 153), mark120, mark153, template351, [
       (EN.Certificate.SharedKeys.v28089, maskMove408), (EN.Certificate.SharedKeys.v34932,
       maskMove1158)]⟩,
     ⟨(blockIndex 120), (blockIndex 154), mark120, mark154, template350, [
       (EN.Certificate.SharedKeys.v08365, maskMove28)]⟩,
     ⟨(blockIndex 120), (blockIndex 155), mark120, mark155, template351, [
       (EN.Certificate.SharedKeys.v28075, maskMove408), (EN.Certificate.SharedKeys.v34945,
       maskMove1158)]⟩,
     ⟨(blockIndex 120), (blockIndex 156), mark120, mark156, template350, [
       (EN.Certificate.SharedKeys.v08379, maskMove29)]⟩,
     ⟨(blockIndex 120), (blockIndex 157), mark120, mark157, template351, [
       (EN.Certificate.SharedKeys.v28078, maskMove409), (EN.Certificate.SharedKeys.v34946,
       maskMove1159)]⟩,
     ⟨(blockIndex 120), (blockIndex 158), mark120, mark158, template350, [
       (EN.Certificate.SharedKeys.v08425, maskMove28)]⟩,
     ⟨(blockIndex 120), (blockIndex 159), mark120, mark159, template351, [
       (EN.Certificate.SharedKeys.v28087, maskMove408), (EN.Certificate.SharedKeys.v34938,
       maskMove1158)]⟩,
     ⟨(blockIndex 120), (blockIndex 160), mark120, mark160, template350, [
       (EN.Certificate.SharedKeys.v08439, maskMove28)]⟩,
     ⟨(blockIndex 120), (blockIndex 161), mark120, mark161, template351, [
       (EN.Certificate.SharedKeys.v28083, maskMove408), (EN.Certificate.SharedKeys.v34957,
       maskMove1158)]⟩,
     ⟨(blockIndex 120), (blockIndex 162), mark120, mark162, template350, [
       (EN.Certificate.SharedKeys.v08453, maskMove28)]⟩,
     ⟨(blockIndex 120), (blockIndex 163), mark120, mark163, template351, [
       (EN.Certificate.SharedKeys.v28085, maskMove408), (EN.Certificate.SharedKeys.v34958,
       maskMove1158)]⟩,
     ⟨(blockIndex 120), (blockIndex 164), mark120, mark164, template351, [
       (EN.Certificate.SharedKeys.v28088, maskMove408), (EN.Certificate.SharedKeys.v34959,
       maskMove1158)]⟩,
     ⟨(blockIndex 120), (blockIndex 165), mark120, mark165, template352, [
       (EN.Certificate.SharedKeys.v32538, maskMove416), (EN.Certificate.SharedKeys.v35051,
       maskMove1162)]⟩,
     ⟨(blockIndex 120), (blockIndex 166), mark120, mark166, template352, [
       (EN.Certificate.SharedKeys.v32525, maskMove416), (EN.Certificate.SharedKeys.v35071,
       maskMove1162)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives15072
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives15104


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 120), (blockIndex 167), mark120, mark167, template352, [
      (EN.Certificate.SharedKeys.v32528, maskMove418), (EN.Certificate.SharedKeys.v35072,
      maskMove1163)]⟩,
     ⟨(blockIndex 120), (blockIndex 168), mark120, mark168, template352, [
       (EN.Certificate.SharedKeys.v32537, maskMove416), (EN.Certificate.SharedKeys.v35064,
       maskMove1162)]⟩,
     ⟨(blockIndex 120), (blockIndex 169), mark120, mark169, template352, [
       (EN.Certificate.SharedKeys.v32537, maskMove417), (EN.Certificate.SharedKeys.v35058,
       maskMove1162)]⟩,
     ⟨(blockIndex 120), (blockIndex 170), mark120, mark170, template352, [
       (EN.Certificate.SharedKeys.v32533, maskMove416), (EN.Certificate.SharedKeys.v35083,
       maskMove1162)]⟩,
     ⟨(blockIndex 120), (blockIndex 171), mark120, mark171, template352, [
       (EN.Certificate.SharedKeys.v32535, maskMove416), (EN.Certificate.SharedKeys.v35084,
       maskMove1162)]⟩,
     ⟨(blockIndex 120), (blockIndex 172), mark120, mark172, template352, [
       (EN.Certificate.SharedKeys.v32539, maskMove416), (EN.Certificate.SharedKeys.v35085,
       maskMove1162)]⟩,
     ⟨(blockIndex 120), (blockIndex 173), mark120, mark173, template353, [
       (EN.Certificate.SharedKeys.v34907, maskMove446), (EN.Certificate.SharedKeys.v35688,
       maskMove1176)]⟩,
     ⟨(blockIndex 120), (blockIndex 174), mark120, mark174, template353, [
       (EN.Certificate.SharedKeys.v34918, maskMove444), (EN.Certificate.SharedKeys.v35702,
       maskMove1176)]⟩,
     ⟨(blockIndex 120), (blockIndex 175), mark120, mark175, template353, [
       (EN.Certificate.SharedKeys.v34919, maskMove445), (EN.Certificate.SharedKeys.v35703,
       maskMove1177)]⟩,
     ⟨(blockIndex 120), (blockIndex 176), mark120, mark176, template353, [
       (EN.Certificate.SharedKeys.v34913, maskMove444), (EN.Certificate.SharedKeys.v35695,
       maskMove1176)]⟩,
     ⟨(blockIndex 120), (blockIndex 177), mark120, mark177, template353, [
       (EN.Certificate.SharedKeys.v34916, maskMove446), (EN.Certificate.SharedKeys.v35713,
       maskMove1176)]⟩,
     ⟨(blockIndex 120), (blockIndex 178), mark120, mark178, template353, [
       (EN.Certificate.SharedKeys.v34917, maskMove446), (EN.Certificate.SharedKeys.v35714,
       maskMove1176)]⟩,
     ⟨(blockIndex 120), (blockIndex 179), mark120, mark179, template353, [
       (EN.Certificate.SharedKeys.v34911, maskMove446), (EN.Certificate.SharedKeys.v35709,
       maskMove1176)]⟩,
     ⟨(blockIndex 120), (blockIndex 180), mark120, mark180, template353, [
       (EN.Certificate.SharedKeys.v34922, maskMove446), (EN.Certificate.SharedKeys.v35718,
       maskMove1176)]⟩,
     ⟨(blockIndex 120), (blockIndex 181), mark120, mark181, template354, [
       (EN.Certificate.SharedKeys.v35008, maskMove450), (EN.Certificate.SharedKeys.v35779,
       maskMove1182)]⟩,
     ⟨(blockIndex 120), (blockIndex 182), mark120, mark182, template354, [
       (EN.Certificate.SharedKeys.v35027, maskMove450), (EN.Certificate.SharedKeys.v35801,
       maskMove1182)]⟩,
     ⟨(blockIndex 120), (blockIndex 183), mark120, mark183, template354, [
       (EN.Certificate.SharedKeys.v35028, maskMove451), (EN.Certificate.SharedKeys.v35802,
       maskMove1183)]⟩,
     ⟨(blockIndex 120), (blockIndex 184), mark120, mark184, template354, [
       (EN.Certificate.SharedKeys.v35021, maskMove450), (EN.Certificate.SharedKeys.v35794,
       maskMove1182)]⟩,
     ⟨(blockIndex 120), (blockIndex 185), mark120, mark185, template354, [
       (EN.Certificate.SharedKeys.v35015, maskMove450), (EN.Certificate.SharedKeys.v35787,
       maskMove1182)]⟩,
     ⟨(blockIndex 120), (blockIndex 186), mark120, mark186, template354, [
       (EN.Certificate.SharedKeys.v35036, maskMove450), (EN.Certificate.SharedKeys.v35812,
       maskMove1182)]⟩,
     ⟨(blockIndex 120), (blockIndex 187), mark120, mark187, template354, [
       (EN.Certificate.SharedKeys.v35037, maskMove450), (EN.Certificate.SharedKeys.v35813,
       maskMove1182)]⟩,
     ⟨(blockIndex 120), (blockIndex 188), mark120, mark188, template354, [
       (EN.Certificate.SharedKeys.v35033, maskMove450), (EN.Certificate.SharedKeys.v35808,
       maskMove1182)]⟩,
     ⟨(blockIndex 120), (blockIndex 189), mark120, mark189, template354, [
       (EN.Certificate.SharedKeys.v35040, maskMove450), (EN.Certificate.SharedKeys.v35817,
       maskMove1182)]⟩,
     ⟨(blockIndex 120), (blockIndex 190), mark120, mark190, template355, [
       (EN.Certificate.SharedKeys.v28672, maskMove464), (EN.Certificate.SharedKeys.v37277,
       maskMove1200)]⟩,
     ⟨(blockIndex 120), (blockIndex 191), mark120, mark191, template355, [
       (EN.Certificate.SharedKeys.v28655, maskMove464), (EN.Certificate.SharedKeys.v37258,
       maskMove1200)]⟩,
     ⟨(blockIndex 120), (blockIndex 192), mark120, mark192, template355, [
       (EN.Certificate.SharedKeys.v28667, maskMove464), (EN.Certificate.SharedKeys.v37268,
       maskMove1200)]⟩,
     ⟨(blockIndex 120), (blockIndex 193), mark120, mark193, template355, [
       (EN.Certificate.SharedKeys.v28670, maskMove464), (EN.Certificate.SharedKeys.v37285,
       maskMove1200)]⟩,
     ⟨(blockIndex 120), (blockIndex 194), mark120, mark194, template355, [
       (EN.Certificate.SharedKeys.v28664, maskMove464), (EN.Certificate.SharedKeys.v37310,
       maskMove1200)]⟩,
     ⟨(blockIndex 120), (blockIndex 195), mark120, mark195, template355, [
       (EN.Certificate.SharedKeys.v28668, maskMove464), (EN.Certificate.SharedKeys.v37312,
       maskMove1200)]⟩,
     ⟨(blockIndex 120), (blockIndex 196), mark120, mark196, template355, [
       (EN.Certificate.SharedKeys.v28665, maskMove464), (EN.Certificate.SharedKeys.v37292,
       maskMove1200)]⟩,
     ⟨(blockIndex 120), (blockIndex 197), mark120, mark197, template355, [
       (EN.Certificate.SharedKeys.v28671, maskMove464), (EN.Certificate.SharedKeys.v37303,
       maskMove1200)]⟩,
     ⟨(blockIndex 120), (blockIndex 198), mark120, mark198, template356, [
       (EN.Certificate.SharedKeys.v32736, maskMove467), (EN.Certificate.SharedKeys.v37355,
       maskMove1203)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives15104
end
end
end

section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives15136


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 120), (blockIndex 199), mark120, mark199, template356, [
      (EN.Certificate.SharedKeys.v32710, maskMove467), (EN.Certificate.SharedKeys.v37336,
      maskMove1203)]⟩,
     ⟨(blockIndex 120), (blockIndex 200), mark120, mark200, template356, [
       (EN.Certificate.SharedKeys.v32731, maskMove467), (EN.Certificate.SharedKeys.v37346,
       maskMove1203)]⟩,
     ⟨(blockIndex 120), (blockIndex 201), mark120, mark201, template356, [
       (EN.Certificate.SharedKeys.v32735, maskMove467), (EN.Certificate.SharedKeys.v37363,
       maskMove1203)]⟩,
     ⟨(blockIndex 120), (blockIndex 202), mark120, mark202, template356, [
       (EN.Certificate.SharedKeys.v32734, maskMove467), (EN.Certificate.SharedKeys.v37325,
       maskMove1203)]⟩,
     ⟨(blockIndex 120), (blockIndex 203), mark120, mark203, template356, [
       (EN.Certificate.SharedKeys.v32729, maskMove467), (EN.Certificate.SharedKeys.v37388,
       maskMove1203)]⟩,
     ⟨(blockIndex 120), (blockIndex 204), mark120, mark204, template356, [
       (EN.Certificate.SharedKeys.v32732, maskMove467), (EN.Certificate.SharedKeys.v37390,
       maskMove1203)]⟩,
     ⟨(blockIndex 120), (blockIndex 205), mark120, mark205, template356, [
       (EN.Certificate.SharedKeys.v32720, maskMove467), (EN.Certificate.SharedKeys.v37370,
       maskMove1203)]⟩,
     ⟨(blockIndex 120), (blockIndex 206), mark120, mark206, template356, [
       (EN.Certificate.SharedKeys.v32737, maskMove467), (EN.Certificate.SharedKeys.v37381,
       maskMove1203)]⟩,
     ⟨(blockIndex 120), (blockIndex 207), mark120, mark207, template357, [
       (EN.Certificate.SharedKeys.v37111, maskMove478), (EN.Certificate.SharedKeys.v37610,
       maskMove1210)]⟩,
     ⟨(blockIndex 120), (blockIndex 208), mark120, mark208, template357, [
       (EN.Certificate.SharedKeys.v37093, maskMove478), (EN.Certificate.SharedKeys.v37620,
       maskMove1210)]⟩,
     ⟨(blockIndex 120), (blockIndex 209), mark120, mark209, template357, [
       (EN.Certificate.SharedKeys.v37103, maskMove477), (EN.Certificate.SharedKeys.v37628,
       maskMove1210)]⟩,
     ⟨(blockIndex 120), (blockIndex 210), mark120, mark210, template357, [
       (EN.Certificate.SharedKeys.v37112, maskMove478), (EN.Certificate.SharedKeys.v37634,
       maskMove1210)]⟩,
     ⟨(blockIndex 120), (blockIndex 211), mark120, mark211, template357, [
       (EN.Certificate.SharedKeys.v37107, maskMove478), (EN.Certificate.SharedKeys.v37638,
       maskMove1210)]⟩,
     ⟨(blockIndex 120), (blockIndex 212), mark120, mark212, template357, [
       (EN.Certificate.SharedKeys.v37109, maskMove478), (EN.Certificate.SharedKeys.v37639,
       maskMove1210)]⟩,
     ⟨(blockIndex 120), (blockIndex 213), mark120, mark213, template357, [
       (EN.Certificate.SharedKeys.v37113, maskMove478), (EN.Certificate.SharedKeys.v37620,
       maskMove1211)]⟩,
     ⟨(blockIndex 120), (blockIndex 214), mark120, mark214, template357, [
       (EN.Certificate.SharedKeys.v37098, maskMove478), (EN.Certificate.SharedKeys.v37610,
       maskMove1211)]⟩,
     ⟨(blockIndex 120), (blockIndex 215), mark120, mark215, template357, [
       (EN.Certificate.SharedKeys.v37114, maskMove478), (EN.Certificate.SharedKeys.v37634,
       maskMove1211)]⟩,
     ⟨(blockIndex 120), (blockIndex 216), mark120, mark216, template358, [
       (EN.Certificate.SharedKeys.v37165, maskMove481), (EN.Certificate.SharedKeys.v37661,
       maskMove1214)]⟩,
     ⟨(blockIndex 120), (blockIndex 217), mark120, mark217, template358, [
       (EN.Certificate.SharedKeys.v37146, maskMove481), (EN.Certificate.SharedKeys.v37671,
       maskMove1214)]⟩,
     ⟨(blockIndex 120), (blockIndex 218), mark120, mark218, template358, [
       (EN.Certificate.SharedKeys.v37156, maskMove481), (EN.Certificate.SharedKeys.v37679,
       maskMove1214)]⟩,
     ⟨(blockIndex 120), (blockIndex 219), mark120, mark219, template358, [
       (EN.Certificate.SharedKeys.v37173, maskMove481), (EN.Certificate.SharedKeys.v37685,
       maskMove1214)]⟩,
     ⟨(blockIndex 120), (blockIndex 220), mark120, mark220, template358, [
       (EN.Certificate.SharedKeys.v37135, maskMove481), (EN.Certificate.SharedKeys.v37650,
       maskMove1214)]⟩,
     ⟨(blockIndex 120), (blockIndex 221), mark120, mark221, template358, [
       (EN.Certificate.SharedKeys.v37195, maskMove481), (EN.Certificate.SharedKeys.v37689,
       maskMove1214)]⟩,
     ⟨(blockIndex 120), (blockIndex 222), mark120, mark222, template358, [
       (EN.Certificate.SharedKeys.v37197, maskMove481), (EN.Certificate.SharedKeys.v37690,
       maskMove1214)]⟩,
     ⟨(blockIndex 120), (blockIndex 223), mark120, mark223, template358, [
       (EN.Certificate.SharedKeys.v37186, maskMove481), (EN.Certificate.SharedKeys.v37671,
       maskMove1215)]⟩,
     ⟨(blockIndex 120), (blockIndex 224), mark120, mark224, template358, [
       (EN.Certificate.SharedKeys.v37180, maskMove481), (EN.Certificate.SharedKeys.v37661,
       maskMove1215)]⟩,
     ⟨(blockIndex 120), (blockIndex 225), mark120, mark225, template358, [
       (EN.Certificate.SharedKeys.v37191, maskMove481), (EN.Certificate.SharedKeys.v37685,
       maskMove1215)]⟩,
     ⟨(blockIndex 120), (blockIndex 226), mark120, mark226, template363, [
       (EN.Certificate.SharedKeys.v28698, maskMove572), (EN.Certificate.SharedKeys.v37279,
       maskMove1350)]⟩,
     ⟨(blockIndex 120), (blockIndex 227), mark120, mark227, template363, [
       (EN.Certificate.SharedKeys.v28689, maskMove572), (EN.Certificate.SharedKeys.v37270,
       maskMove1350)]⟩,
     ⟨(blockIndex 120), (blockIndex 228), mark120, mark228, template363, [
       (EN.Certificate.SharedKeys.v28659, maskMove572), (EN.Certificate.SharedKeys.v37260,
       maskMove1350)]⟩,
     ⟨(blockIndex 120), (blockIndex 229), mark120, mark229, template363, [
       (EN.Certificate.SharedKeys.v28696, maskMove572), (EN.Certificate.SharedKeys.v37287,
       maskMove1350)]⟩,
     ⟨(blockIndex 120), (blockIndex 230), mark120, mark230, template363, [
       (EN.Certificate.SharedKeys.v28694, maskMove572), (EN.Certificate.SharedKeys.v37315,
       maskMove1350)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives15136
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives15168


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 120), (blockIndex 231), mark120, mark231, template363, [
      (EN.Certificate.SharedKeys.v28668, maskMove572), (EN.Certificate.SharedKeys.v37312,
      maskMove1350)]⟩,
     ⟨(blockIndex 120), (blockIndex 232), mark120, mark232, template363, [
       (EN.Certificate.SharedKeys.v28676, maskMove572), (EN.Certificate.SharedKeys.v37294,
       maskMove1350)]⟩,
     ⟨(blockIndex 120), (blockIndex 233), mark120, mark233, template363, [
       (EN.Certificate.SharedKeys.v28697, maskMove572), (EN.Certificate.SharedKeys.v37305,
       maskMove1350)]⟩,
     ⟨(blockIndex 120), (blockIndex 234), mark120, mark234, template364, [
       (EN.Certificate.SharedKeys.v32757, maskMove575), (EN.Certificate.SharedKeys.v37357,
       maskMove1353)]⟩,
     ⟨(blockIndex 120), (blockIndex 235), mark120, mark235, template364, [
       (EN.Certificate.SharedKeys.v32747, maskMove575), (EN.Certificate.SharedKeys.v37348,
       maskMove1353)]⟩,
     ⟨(blockIndex 120), (blockIndex 236), mark120, mark236, template364, [
       (EN.Certificate.SharedKeys.v32713, maskMove575), (EN.Certificate.SharedKeys.v37338,
       maskMove1353)]⟩,
     ⟨(blockIndex 120), (blockIndex 237), mark120, mark237, template364, [
       (EN.Certificate.SharedKeys.v32756, maskMove575), (EN.Certificate.SharedKeys.v37365,
       maskMove1353)]⟩,
     ⟨(blockIndex 120), (blockIndex 238), mark120, mark238, template364, [
       (EN.Certificate.SharedKeys.v32755, maskMove575), (EN.Certificate.SharedKeys.v37327,
       maskMove1353)]⟩,
     ⟨(blockIndex 120), (blockIndex 239), mark120, mark239, template364, [
       (EN.Certificate.SharedKeys.v32753, maskMove575), (EN.Certificate.SharedKeys.v37393,
       maskMove1353)]⟩,
     ⟨(blockIndex 120), (blockIndex 240), mark120, mark240, template364, [
       (EN.Certificate.SharedKeys.v32732, maskMove575), (EN.Certificate.SharedKeys.v37390,
       maskMove1353)]⟩,
     ⟨(blockIndex 120), (blockIndex 241), mark120, mark241, template364, [
       (EN.Certificate.SharedKeys.v32723, maskMove575), (EN.Certificate.SharedKeys.v37372,
       maskMove1353)]⟩,
     ⟨(blockIndex 120), (blockIndex 242), mark120, mark242, template364, [
       (EN.Certificate.SharedKeys.v32758, maskMove575), (EN.Certificate.SharedKeys.v37383,
       maskMove1353)]⟩,
     ⟨(blockIndex 120), (blockIndex 243), mark120, mark243, template365, [
       (EN.Certificate.SharedKeys.v37113, maskMove585), (EN.Certificate.SharedKeys.v37611,
       maskMove1360)]⟩,
     ⟨(blockIndex 120), (blockIndex 244), mark120, mark244, template365, [
       (EN.Certificate.SharedKeys.v37105, maskMove585), (EN.Certificate.SharedKeys.v37629,
       maskMove1360)]⟩,
     ⟨(blockIndex 120), (blockIndex 245), mark120, mark245, template365, [
       (EN.Certificate.SharedKeys.v37095, maskMove586), (EN.Certificate.SharedKeys.v37621,
       maskMove1360)]⟩,
     ⟨(blockIndex 120), (blockIndex 246), mark120, mark246, template365, [
       (EN.Certificate.SharedKeys.v37119, maskMove585), (EN.Certificate.SharedKeys.v37635,
       maskMove1360)]⟩,
     ⟨(blockIndex 120), (blockIndex 247), mark120, mark247, template365, [
       (EN.Certificate.SharedKeys.v37121, maskMove586), (EN.Certificate.SharedKeys.v37641,
       maskMove1360)]⟩,
     ⟨(blockIndex 120), (blockIndex 248), mark120, mark248, template365, [
       (EN.Certificate.SharedKeys.v37109, maskMove586), (EN.Certificate.SharedKeys.v37639,
       maskMove1360)]⟩,
     ⟨(blockIndex 120), (blockIndex 249), mark120, mark249, template365, [
       (EN.Certificate.SharedKeys.v37123, maskMove586), (EN.Certificate.SharedKeys.v37622,
       maskMove1361)]⟩,
     ⟨(blockIndex 120), (blockIndex 250), mark120, mark250, template365, [
       (EN.Certificate.SharedKeys.v37101, maskMove586), (EN.Certificate.SharedKeys.v37612,
       maskMove1361)]⟩,
     ⟨(blockIndex 120), (blockIndex 251), mark120, mark251, template365, [
       (EN.Certificate.SharedKeys.v37124, maskMove586), (EN.Certificate.SharedKeys.v37636,
       maskMove1361)]⟩,
     ⟨(blockIndex 120), (blockIndex 252), mark120, mark252, template366, [
       (EN.Certificate.SharedKeys.v37167, maskMove589), (EN.Certificate.SharedKeys.v37662,
       maskMove1364)]⟩,
     ⟨(blockIndex 120), (blockIndex 253), mark120, mark253, template366, [
       (EN.Certificate.SharedKeys.v37158, maskMove589), (EN.Certificate.SharedKeys.v37680,
       maskMove1364)]⟩,
     ⟨(blockIndex 120), (blockIndex 254), mark120, mark254, template366, [
       (EN.Certificate.SharedKeys.v37148, maskMove589), (EN.Certificate.SharedKeys.v37672,
       maskMove1364)]⟩,
     ⟨(blockIndex 120), (blockIndex 255), mark120, mark255, template366, [
       (EN.Certificate.SharedKeys.v37175, maskMove589), (EN.Certificate.SharedKeys.v37686,
       maskMove1364)]⟩,
     ⟨(blockIndex 120), (blockIndex 256), mark120, mark256, template366, [
       (EN.Certificate.SharedKeys.v37137, maskMove589), (EN.Certificate.SharedKeys.v37651,
       maskMove1364)]⟩,
     ⟨(blockIndex 120), (blockIndex 257), mark120, mark257, template366, [
       (EN.Certificate.SharedKeys.v37202, maskMove589), (EN.Certificate.SharedKeys.v37692,
       maskMove1364)]⟩,
     ⟨(blockIndex 120), (blockIndex 258), mark120, mark258, template366, [
       (EN.Certificate.SharedKeys.v37197, maskMove589), (EN.Certificate.SharedKeys.v37690,
       maskMove1364)]⟩,
     ⟨(blockIndex 120), (blockIndex 259), mark120, mark259, template366, [
       (EN.Certificate.SharedKeys.v37188, maskMove589), (EN.Certificate.SharedKeys.v37673,
       maskMove1365)]⟩,
     ⟨(blockIndex 120), (blockIndex 260), mark120, mark260, template366, [
       (EN.Certificate.SharedKeys.v37182, maskMove589), (EN.Certificate.SharedKeys.v37663,
       maskMove1365)]⟩,
     ⟨(blockIndex 120), (blockIndex 261), mark120, mark261, template366, [
       (EN.Certificate.SharedKeys.v37193, maskMove589), (EN.Certificate.SharedKeys.v37687,
       maskMove1365)]⟩,
     ⟨(blockIndex 120), (blockIndex 262), mark120, mark262, template359, [
       (EN.Certificate.SharedKeys.v29929, maskMove596), (EN.Certificate.SharedKeys.v37562,
       maskMove1374)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives15168
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives15200


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0011

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 120), (blockIndex 263), mark120, mark263, template359, [
      (EN.Certificate.SharedKeys.v29906, maskMove596), (EN.Certificate.SharedKeys.v37554,
      maskMove1374)]⟩,
     ⟨(blockIndex 120), (blockIndex 264), mark120, mark264, template359, [
       (EN.Certificate.SharedKeys.v29910, maskMove597), (EN.Certificate.SharedKeys.v37556,
       maskMove1375)]⟩,
     ⟨(blockIndex 120), (blockIndex 265), mark120, mark265, template359, [
       (EN.Certificate.SharedKeys.v29928, maskMove596), (EN.Certificate.SharedKeys.v37566,
       maskMove1374)]⟩,
     ⟨(blockIndex 120), (blockIndex 266), mark120, mark266, template359, [
       (EN.Certificate.SharedKeys.v29924, maskMove596), (EN.Certificate.SharedKeys.v37567,
       maskMove1376)]⟩,
     ⟨(blockIndex 120), (blockIndex 267), mark120, mark267, template359, [
       (EN.Certificate.SharedKeys.v29926, maskMove596), (EN.Certificate.SharedKeys.v37569,
       maskMove1376)]⟩,
     ⟨(blockIndex 120), (blockIndex 268), mark120, mark268, template359, [
       (EN.Certificate.SharedKeys.v29916, maskMove596), (EN.Certificate.SharedKeys.v37553,
       maskMove1376)]⟩,
     ⟨(blockIndex 120), (blockIndex 269), mark120, mark269, template359, [
       (EN.Certificate.SharedKeys.v29919, maskMove597), (EN.Certificate.SharedKeys.v37555,
       maskMove1377)]⟩,
     ⟨(blockIndex 120), (blockIndex 270), mark120, mark270, template359, [
       (EN.Certificate.SharedKeys.v29930, maskMove596), (EN.Certificate.SharedKeys.v37565,
       maskMove1376)]⟩,
     ⟨(blockIndex 120), (blockIndex 271), mark120, mark271, template360, [
       (EN.Certificate.SharedKeys.v33859, maskMove602), (EN.Certificate.SharedKeys.v37593,
       maskMove1380)]⟩,
     ⟨(blockIndex 120), (blockIndex 272), mark120, mark272, template360, [
       (EN.Certificate.SharedKeys.v33833, maskMove602), (EN.Certificate.SharedKeys.v37585,
       maskMove1380)]⟩,
     ⟨(blockIndex 120), (blockIndex 273), mark120, mark273, template360, [
       (EN.Certificate.SharedKeys.v33837, maskMove603), (EN.Certificate.SharedKeys.v37587,
       maskMove1381)]⟩,
     ⟨(blockIndex 120), (blockIndex 274), mark120, mark274, template360, [
       (EN.Certificate.SharedKeys.v33858, maskMove602), (EN.Certificate.SharedKeys.v37597,
       maskMove1380)]⟩,
     ⟨(blockIndex 120), (blockIndex 275), mark120, mark275, template360, [
       (EN.Certificate.SharedKeys.v33857, maskMove602), (EN.Certificate.SharedKeys.v37575,
       maskMove1382)]⟩,
     ⟨(blockIndex 120), (blockIndex 276), mark120, mark276, template360, [
       (EN.Certificate.SharedKeys.v33853, maskMove602), (EN.Certificate.SharedKeys.v37598,
       maskMove1382)]⟩,
     ⟨(blockIndex 120), (blockIndex 277), mark120, mark277, template360, [
       (EN.Certificate.SharedKeys.v33855, maskMove602), (EN.Certificate.SharedKeys.v37600,
       maskMove1382)]⟩,
     ⟨(blockIndex 120), (blockIndex 278), mark120, mark278, template360, [
       (EN.Certificate.SharedKeys.v33844, maskMove602), (EN.Certificate.SharedKeys.v37584,
       maskMove1382)]⟩,
     ⟨(blockIndex 120), (blockIndex 279), mark120, mark279, template360, [
       (EN.Certificate.SharedKeys.v33847, maskMove603), (EN.Certificate.SharedKeys.v37586,
       maskMove1383)]⟩,
     ⟨(blockIndex 120), (blockIndex 280), mark120, mark280, template360, [
       (EN.Certificate.SharedKeys.v33860, maskMove602), (EN.Certificate.SharedKeys.v37596,
       maskMove1382)]⟩,
     ⟨(blockIndex 120), (blockIndex 281), mark120, mark281, template361, [
       (EN.Certificate.SharedKeys.v37506, maskMove622), (EN.Certificate.SharedKeys.v37740,
       maskMove1398)]⟩,
     ⟨(blockIndex 120), (blockIndex 282), mark120, mark282, template361, [
       (EN.Certificate.SharedKeys.v37497, maskMove622), (EN.Certificate.SharedKeys.v37734,
       maskMove1398)]⟩,
     ⟨(blockIndex 120), (blockIndex 283), mark120, mark283, template361, [
       (EN.Certificate.SharedKeys.v37500, maskMove623), (EN.Certificate.SharedKeys.v37736,
       maskMove1399)]⟩,
     ⟨(blockIndex 120), (blockIndex 284), mark120, mark284, template361, [
       (EN.Certificate.SharedKeys.v37507, maskMove622), (EN.Certificate.SharedKeys.v37743,
       maskMove1398)]⟩,
     ⟨(blockIndex 120), (blockIndex 285), mark120, mark285, template361, [
       (EN.Certificate.SharedKeys.v37502, maskMove622), (EN.Certificate.SharedKeys.v37745,
       maskMove1398)]⟩,
     ⟨(blockIndex 120), (blockIndex 286), mark120, mark286, template361, [
       (EN.Certificate.SharedKeys.v37504, maskMove622), (EN.Certificate.SharedKeys.v37747,
       maskMove1398)]⟩,
     ⟨(blockIndex 120), (blockIndex 287), mark120, mark287, template361, [
       (EN.Certificate.SharedKeys.v37506, maskMove624), (EN.Certificate.SharedKeys.v37715,
       maskMove1398)]⟩,
     ⟨(blockIndex 120), (blockIndex 288), mark120, mark288, template361, [
       (EN.Certificate.SharedKeys.v37497, maskMove624), (EN.Certificate.SharedKeys.v37705,
       maskMove1398)]⟩,
     ⟨(blockIndex 120), (blockIndex 289), mark120, mark289, template361, [
       (EN.Certificate.SharedKeys.v37500, maskMove625), (EN.Certificate.SharedKeys.v37707,
       maskMove1399)]⟩,
     ⟨(blockIndex 120), (blockIndex 290), mark120, mark290, template361, [
       (EN.Certificate.SharedKeys.v37507, maskMove624), (EN.Certificate.SharedKeys.v37728,
       maskMove1398)]⟩,
     ⟨(blockIndex 120), (blockIndex 291), mark120, mark291, template362, [
       (EN.Certificate.SharedKeys.v37533, maskMove628), (EN.Certificate.SharedKeys.v37805,
       maskMove1411)]⟩,
     ⟨(blockIndex 120), (blockIndex 292), mark120, mark292, template362, [
       (EN.Certificate.SharedKeys.v37525, maskMove628), (EN.Certificate.SharedKeys.v37799,
       maskMove1411)]⟩,
     ⟨(blockIndex 120), (blockIndex 293), mark120, mark293, template362, [
       (EN.Certificate.SharedKeys.v37527, maskMove629), (EN.Certificate.SharedKeys.v37801,
       maskMove1412)]⟩,
     ⟨(blockIndex 120), (blockIndex 294), mark120, mark294, template362, [
       (EN.Certificate.SharedKeys.v37537, maskMove628), (EN.Certificate.SharedKeys.v37808,
       maskMove1411)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives15200
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives15232


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0011

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0010

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 120), (blockIndex 295), mark120, mark295, template362, [
      (EN.Certificate.SharedKeys.v37515, maskMove628), (EN.Certificate.SharedKeys.v37759,
      maskMove1411)]⟩,
     ⟨(blockIndex 120), (blockIndex 296), mark120, mark296, template362, [
       (EN.Certificate.SharedKeys.v37539, maskMove628), (EN.Certificate.SharedKeys.v37810,
       maskMove1411)]⟩,
     ⟨(blockIndex 120), (blockIndex 297), mark120, mark297, template362, [
       (EN.Certificate.SharedKeys.v37541, maskMove628), (EN.Certificate.SharedKeys.v37812,
       maskMove1411)]⟩,
     ⟨(blockIndex 120), (blockIndex 298), mark120, mark298, template362, [
       (EN.Certificate.SharedKeys.v37533, maskMove630), (EN.Certificate.SharedKeys.v37780,
       maskMove1411)]⟩,
     ⟨(blockIndex 120), (blockIndex 299), mark120, mark299, template362, [
       (EN.Certificate.SharedKeys.v37525, maskMove630), (EN.Certificate.SharedKeys.v37770,
       maskMove1411)]⟩,
     ⟨(blockIndex 120), (blockIndex 300), mark120, mark300, template362, [
       (EN.Certificate.SharedKeys.v37527, maskMove631), (EN.Certificate.SharedKeys.v37772,
       maskMove1412)]⟩,
     ⟨(blockIndex 120), (blockIndex 301), mark120, mark301, template362, [
       (EN.Certificate.SharedKeys.v37537, maskMove630), (EN.Certificate.SharedKeys.v37793,
       maskMove1411)]⟩,
     ⟨(blockIndex 122), (blockIndex 122), mark122, mark122, template346, [
       (EN.Certificate.SharedKeys.v20377, maskMove258), (EN.Certificate.SharedKeys.v30475,
       maskMove1009)]⟩,
     ⟨(blockIndex 122), (blockIndex 123), mark122, mark123, template346, [
       (EN.Certificate.SharedKeys.v20379, maskMove258), (EN.Certificate.SharedKeys.v30478,
       maskMove1009)]⟩,
     ⟨(blockIndex 122), (blockIndex 124), mark122, mark124, template347, [
       (EN.Certificate.SharedKeys.v20870, maskMove260), (EN.Certificate.SharedKeys.v30607,
       maskMove1012)]⟩,
     ⟨(blockIndex 122), (blockIndex 125), mark122, mark125, template347, [
       (EN.Certificate.SharedKeys.v20862, maskMove260), (EN.Certificate.SharedKeys.v30591,
       maskMove1012)]⟩,
     ⟨(blockIndex 122), (blockIndex 126), mark122, mark126, template347, [
       (EN.Certificate.SharedKeys.v20864, maskMove261), (EN.Certificate.SharedKeys.v30594,
       maskMove1013)]⟩,
     ⟨(blockIndex 122), (blockIndex 127), mark122, mark127, template347, [
       (EN.Certificate.SharedKeys.v20873, maskMove260), (EN.Certificate.SharedKeys.v30612,
       maskMove1012)]⟩,
     ⟨(blockIndex 122), (blockIndex 128), mark122, mark128, template347, [
       (EN.Certificate.SharedKeys.v20870, maskMove262), (EN.Certificate.SharedKeys.v30601,
       maskMove1012)]⟩,
     ⟨(blockIndex 122), (blockIndex 129), mark122, mark129, template347, [
       (EN.Certificate.SharedKeys.v20876, maskMove260), (EN.Certificate.SharedKeys.v30623,
       maskMove1012)]⟩,
     ⟨(blockIndex 122), (blockIndex 130), mark122, mark130, template347, [
       (EN.Certificate.SharedKeys.v20879, maskMove261), (EN.Certificate.SharedKeys.v30625,
       maskMove1012)]⟩,
     ⟨(blockIndex 122), (blockIndex 131), mark122, mark131, template347, [
       (EN.Certificate.SharedKeys.v20876, maskMove262), (EN.Certificate.SharedKeys.v30616,
       maskMove1012)]⟩,
     ⟨(blockIndex 122), (blockIndex 132), mark122, mark132, template347, [
       (EN.Certificate.SharedKeys.v20879, maskMove263), (EN.Certificate.SharedKeys.v30619,
       maskMove1013)]⟩,
     ⟨(blockIndex 122), (blockIndex 133), mark122, mark133, template348, [
       (EN.Certificate.SharedKeys.v28948, maskMove270), (EN.Certificate.SharedKeys.v36881,
       maskMove1017)]⟩,
     ⟨(blockIndex 122), (blockIndex 134), mark122, mark134, template348, [
       (EN.Certificate.SharedKeys.v28922, maskMove270), (EN.Certificate.SharedKeys.v36872,
       maskMove1017)]⟩,
     ⟨(blockIndex 122), (blockIndex 135), mark122, mark135, template348, [
       (EN.Certificate.SharedKeys.v28926, maskMove271), (EN.Certificate.SharedKeys.v36874,
       maskMove1018)]⟩,
     ⟨(blockIndex 122), (blockIndex 136), mark122, mark136, template348, [
       (EN.Certificate.SharedKeys.v28949, maskMove270), (EN.Certificate.SharedKeys.v36887,
       maskMove1017)]⟩,
     ⟨(blockIndex 122), (blockIndex 137), mark122, mark137, template348, [
       (EN.Certificate.SharedKeys.v28932, maskMove270), (EN.Certificate.SharedKeys.v36904,
       maskMove1017)]⟩,
     ⟨(blockIndex 122), (blockIndex 138), mark122, mark138, template348, [
       (EN.Certificate.SharedKeys.v28935, maskMove271), (EN.Certificate.SharedKeys.v36906,
       maskMove1018)]⟩,
     ⟨(blockIndex 122), (blockIndex 139), mark122, mark139, template348, [
       (EN.Certificate.SharedKeys.v28950, maskMove270), (EN.Certificate.SharedKeys.v36899,
       maskMove1017)]⟩,
     ⟨(blockIndex 122), (blockIndex 140), mark122, mark140, template348, [
       (EN.Certificate.SharedKeys.v28940, maskMove270), (EN.Certificate.SharedKeys.v36893,
       maskMove1017)]⟩,
     ⟨(blockIndex 122), (blockIndex 141), mark122, mark141, template348, [
       (EN.Certificate.SharedKeys.v28942, maskMove271), (EN.Certificate.SharedKeys.v36895,
       maskMove1018)]⟩,
     ⟨(blockIndex 122), (blockIndex 142), mark122, mark142, template349, [
       (EN.Certificate.SharedKeys.v30380, maskMove274), (EN.Certificate.SharedKeys.v36936,
       maskMove1025)]⟩,
     ⟨(blockIndex 122), (blockIndex 143), mark122, mark143, template349, [
       (EN.Certificate.SharedKeys.v30371, maskMove274), (EN.Certificate.SharedKeys.v36927,
       maskMove1025)]⟩,
     ⟨(blockIndex 122), (blockIndex 144), mark122, mark144, template349, [
       (EN.Certificate.SharedKeys.v30373, maskMove275), (EN.Certificate.SharedKeys.v36929,
       maskMove1026)]⟩,
     ⟨(blockIndex 122), (blockIndex 145), mark122, mark145, template349, [
       (EN.Certificate.SharedKeys.v30384, maskMove274), (EN.Certificate.SharedKeys.v36942,
       maskMove1025)]⟩,
     ⟨(blockIndex 122), (blockIndex 146), mark122, mark146, template349, [
       (EN.Certificate.SharedKeys.v30380, maskMove276), (EN.Certificate.SharedKeys.v36917,
       maskMove1025)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives15232
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives15264


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0010

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 122), (blockIndex 147), mark122, mark147, template349, [
      (EN.Certificate.SharedKeys.v30388, maskMove274), (EN.Certificate.SharedKeys.v36959,
      maskMove1025)]⟩,
     ⟨(blockIndex 122), (blockIndex 148), mark122, mark148, template349, [
       (EN.Certificate.SharedKeys.v30391, maskMove275), (EN.Certificate.SharedKeys.v36961,
       maskMove1026)]⟩,
     ⟨(blockIndex 122), (blockIndex 149), mark122, mark149, template349, [
       (EN.Certificate.SharedKeys.v30395, maskMove274), (EN.Certificate.SharedKeys.v36954,
       maskMove1025)]⟩,
     ⟨(blockIndex 122), (blockIndex 150), mark122, mark150, template349, [
       (EN.Certificate.SharedKeys.v30388, maskMove276), (EN.Certificate.SharedKeys.v36948,
       maskMove1025)]⟩,
     ⟨(blockIndex 122), (blockIndex 151), mark122, mark151, template349, [
       (EN.Certificate.SharedKeys.v30391, maskMove277), (EN.Certificate.SharedKeys.v36950,
       maskMove1026)]⟩,
     ⟨(blockIndex 122), (blockIndex 152), mark122, mark152, template350, [
       (EN.Certificate.SharedKeys.v08412, maskMove28)]⟩,
     ⟨(blockIndex 122), (blockIndex 153), mark122, mark153, template351, [
       (EN.Certificate.SharedKeys.v28094, maskMove408), (EN.Certificate.SharedKeys.v34931,
       maskMove1158)]⟩,
     ⟨(blockIndex 122), (blockIndex 154), mark122, mark154, template350, [
       (EN.Certificate.SharedKeys.v08372, maskMove28)]⟩,
     ⟨(blockIndex 122), (blockIndex 155), mark122, mark155, template351, [
       (EN.Certificate.SharedKeys.v28076, maskMove408), (EN.Certificate.SharedKeys.v34943,
       maskMove1158)]⟩,
     ⟨(blockIndex 122), (blockIndex 156), mark122, mark156, template350, [
       (EN.Certificate.SharedKeys.v08386, maskMove29)]⟩,
     ⟨(blockIndex 122), (blockIndex 157), mark122, mark157, template351, [
       (EN.Certificate.SharedKeys.v28079, maskMove409), (EN.Certificate.SharedKeys.v34944,
       maskMove1159)]⟩,
     ⟨(blockIndex 122), (blockIndex 158), mark122, mark158, template350, [
       (EN.Certificate.SharedKeys.v08432, maskMove28)]⟩,
     ⟨(blockIndex 122), (blockIndex 159), mark122, mark159, template351, [
       (EN.Certificate.SharedKeys.v28092, maskMove408), (EN.Certificate.SharedKeys.v34937,
       maskMove1158)]⟩,
     ⟨(blockIndex 122), (blockIndex 160), mark122, mark160, template350, [
       (EN.Certificate.SharedKeys.v08446, maskMove28)]⟩,
     ⟨(blockIndex 122), (blockIndex 161), mark122, mark161, template351, [
       (EN.Certificate.SharedKeys.v28084, maskMove408), (EN.Certificate.SharedKeys.v34954,
       maskMove1158)]⟩,
     ⟨(blockIndex 122), (blockIndex 162), mark122, mark162, template350, [
       (EN.Certificate.SharedKeys.v08459, maskMove29)]⟩,
     ⟨(blockIndex 122), (blockIndex 163), mark122, mark163, template351, [
       (EN.Certificate.SharedKeys.v28086, maskMove409), (EN.Certificate.SharedKeys.v34955,
       maskMove1158)]⟩,
     ⟨(blockIndex 122), (blockIndex 164), mark122, mark164, template351, [
       (EN.Certificate.SharedKeys.v28093, maskMove408), (EN.Certificate.SharedKeys.v34956,
       maskMove1158)]⟩,
     ⟨(blockIndex 122), (blockIndex 165), mark122, mark165, template352, [
       (EN.Certificate.SharedKeys.v32543, maskMove416), (EN.Certificate.SharedKeys.v35050,
       maskMove1162)]⟩,
     ⟨(blockIndex 122), (blockIndex 166), mark122, mark166, template352, [
       (EN.Certificate.SharedKeys.v32526, maskMove416), (EN.Certificate.SharedKeys.v35069,
       maskMove1162)]⟩,
     ⟨(blockIndex 122), (blockIndex 167), mark122, mark167, template352, [
       (EN.Certificate.SharedKeys.v32529, maskMove418), (EN.Certificate.SharedKeys.v35070,
       maskMove1163)]⟩,
     ⟨(blockIndex 122), (blockIndex 168), mark122, mark168, template352, [
       (EN.Certificate.SharedKeys.v32542, maskMove416), (EN.Certificate.SharedKeys.v35063,
       maskMove1162)]⟩,
     ⟨(blockIndex 122), (blockIndex 169), mark122, mark169, template352, [
       (EN.Certificate.SharedKeys.v32542, maskMove417), (EN.Certificate.SharedKeys.v35057,
       maskMove1162)]⟩,
     ⟨(blockIndex 122), (blockIndex 170), mark122, mark170, template352, [
       (EN.Certificate.SharedKeys.v32534, maskMove416), (EN.Certificate.SharedKeys.v35080,
       maskMove1162)]⟩,
     ⟨(blockIndex 122), (blockIndex 171), mark122, mark171, template352, [
       (EN.Certificate.SharedKeys.v32536, maskMove418), (EN.Certificate.SharedKeys.v35081,
       maskMove1162)]⟩,
     ⟨(blockIndex 122), (blockIndex 172), mark122, mark172, template352, [
       (EN.Certificate.SharedKeys.v32544, maskMove416), (EN.Certificate.SharedKeys.v35082,
       maskMove1162)]⟩,
     ⟨(blockIndex 122), (blockIndex 173), mark122, mark173, template353, [
       (EN.Certificate.SharedKeys.v34908, maskMove444), (EN.Certificate.SharedKeys.v35690,
       maskMove1176)]⟩,
     ⟨(blockIndex 122), (blockIndex 174), mark122, mark174, template353, [
       (EN.Certificate.SharedKeys.v34920, maskMove444), (EN.Certificate.SharedKeys.v35705,
       maskMove1176)]⟩,
     ⟨(blockIndex 122), (blockIndex 175), mark122, mark175, template353, [
       (EN.Certificate.SharedKeys.v34921, maskMove445), (EN.Certificate.SharedKeys.v35706,
       maskMove1177)]⟩,
     ⟨(blockIndex 122), (blockIndex 176), mark122, mark176, template353, [
       (EN.Certificate.SharedKeys.v34914, maskMove444), (EN.Certificate.SharedKeys.v35697,
       maskMove1176)]⟩,
     ⟨(blockIndex 122), (blockIndex 177), mark122, mark177, template353, [
       (EN.Certificate.SharedKeys.v34920, maskMove446), (EN.Certificate.SharedKeys.v35716,
       maskMove1176)]⟩,
     ⟨(blockIndex 122), (blockIndex 178), mark122, mark178, template353, [
       (EN.Certificate.SharedKeys.v34921, maskMove447), (EN.Certificate.SharedKeys.v35717,
       maskMove1177)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives15264
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives15296


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 122), (blockIndex 179), mark122, mark179, template353, [
      (EN.Certificate.SharedKeys.v34914, maskMove446), (EN.Certificate.SharedKeys.v35711,
      maskMove1176)]⟩,
     ⟨(blockIndex 122), (blockIndex 180), mark122, mark180, template353, [
       (EN.Certificate.SharedKeys.v34925, maskMove444), (EN.Certificate.SharedKeys.v35724,
       maskMove1176)]⟩,
     ⟨(blockIndex 122), (blockIndex 181), mark122, mark181, template354, [
       (EN.Certificate.SharedKeys.v35009, maskMove450), (EN.Certificate.SharedKeys.v35781,
       maskMove1182)]⟩,
     ⟨(blockIndex 122), (blockIndex 182), mark122, mark182, template354, [
       (EN.Certificate.SharedKeys.v35029, maskMove450), (EN.Certificate.SharedKeys.v35804,
       maskMove1182)]⟩,
     ⟨(blockIndex 122), (blockIndex 183), mark122, mark183, template354, [
       (EN.Certificate.SharedKeys.v35030, maskMove451), (EN.Certificate.SharedKeys.v35805,
       maskMove1183)]⟩,
     ⟨(blockIndex 122), (blockIndex 184), mark122, mark184, template354, [
       (EN.Certificate.SharedKeys.v35022, maskMove450), (EN.Certificate.SharedKeys.v35796,
       maskMove1182)]⟩,
     ⟨(blockIndex 122), (blockIndex 185), mark122, mark185, template354, [
       (EN.Certificate.SharedKeys.v35016, maskMove450), (EN.Certificate.SharedKeys.v35789,
       maskMove1182)]⟩,
     ⟨(blockIndex 122), (blockIndex 186), mark122, mark186, template354, [
       (EN.Certificate.SharedKeys.v35038, maskMove450), (EN.Certificate.SharedKeys.v35815,
       maskMove1182)]⟩,
     ⟨(blockIndex 122), (blockIndex 187), mark122, mark187, template354, [
       (EN.Certificate.SharedKeys.v35039, maskMove451), (EN.Certificate.SharedKeys.v35816,
       maskMove1183)]⟩,
     ⟨(blockIndex 122), (blockIndex 188), mark122, mark188, template354, [
       (EN.Certificate.SharedKeys.v35034, maskMove450), (EN.Certificate.SharedKeys.v35810,
       maskMove1182)]⟩,
     ⟨(blockIndex 122), (blockIndex 189), mark122, mark189, template354, [
       (EN.Certificate.SharedKeys.v35043, maskMove450), (EN.Certificate.SharedKeys.v35823,
       maskMove1182)]⟩,
     ⟨(blockIndex 122), (blockIndex 190), mark122, mark190, template355, [
       (EN.Certificate.SharedKeys.v28687, maskMove464), (EN.Certificate.SharedKeys.v37276,
       maskMove1200)]⟩,
     ⟨(blockIndex 122), (blockIndex 191), mark122, mark191, template355, [
       (EN.Certificate.SharedKeys.v28657, maskMove464), (EN.Certificate.SharedKeys.v37257,
       maskMove1200)]⟩,
     ⟨(blockIndex 122), (blockIndex 192), mark122, mark192, template355, [
       (EN.Certificate.SharedKeys.v28682, maskMove464), (EN.Certificate.SharedKeys.v37267,
       maskMove1200)]⟩,
     ⟨(blockIndex 122), (blockIndex 193), mark122, mark193, template355, [
       (EN.Certificate.SharedKeys.v28685, maskMove464), (EN.Certificate.SharedKeys.v37284,
       maskMove1200)]⟩,
     ⟨(blockIndex 122), (blockIndex 194), mark122, mark194, template355, [
       (EN.Certificate.SharedKeys.v28666, maskMove464), (EN.Certificate.SharedKeys.v37307,
       maskMove1200)]⟩,
     ⟨(blockIndex 122), (blockIndex 195), mark122, mark195, template355, [
       (EN.Certificate.SharedKeys.v28683, maskMove464), (EN.Certificate.SharedKeys.v37309,
       maskMove1200)]⟩,
     ⟨(blockIndex 122), (blockIndex 196), mark122, mark196, template355, [
       (EN.Certificate.SharedKeys.v28674, maskMove464), (EN.Certificate.SharedKeys.v37291,
       maskMove1200)]⟩,
     ⟨(blockIndex 122), (blockIndex 197), mark122, mark197, template355, [
       (EN.Certificate.SharedKeys.v28686, maskMove464), (EN.Certificate.SharedKeys.v37302,
       maskMove1200)]⟩,
     ⟨(blockIndex 122), (blockIndex 198), mark122, mark198, template356, [
       (EN.Certificate.SharedKeys.v32744, maskMove467), (EN.Certificate.SharedKeys.v37354,
       maskMove1203)]⟩,
     ⟨(blockIndex 122), (blockIndex 199), mark122, mark199, template356, [
       (EN.Certificate.SharedKeys.v32711, maskMove467), (EN.Certificate.SharedKeys.v37335,
       maskMove1203)]⟩,
     ⟨(blockIndex 122), (blockIndex 200), mark122, mark200, template356, [
       (EN.Certificate.SharedKeys.v32739, maskMove467), (EN.Certificate.SharedKeys.v37345,
       maskMove1203)]⟩,
     ⟨(blockIndex 122), (blockIndex 201), mark122, mark201, template356, [
       (EN.Certificate.SharedKeys.v32743, maskMove467), (EN.Certificate.SharedKeys.v37362,
       maskMove1203)]⟩,
     ⟨(blockIndex 122), (blockIndex 202), mark122, mark202, template356, [
       (EN.Certificate.SharedKeys.v32742, maskMove467), (EN.Certificate.SharedKeys.v37324,
       maskMove1203)]⟩,
     ⟨(blockIndex 122), (blockIndex 203), mark122, mark203, template356, [
       (EN.Certificate.SharedKeys.v32730, maskMove467), (EN.Certificate.SharedKeys.v37385,
       maskMove1203)]⟩,
     ⟨(blockIndex 122), (blockIndex 204), mark122, mark204, template356, [
       (EN.Certificate.SharedKeys.v32740, maskMove467), (EN.Certificate.SharedKeys.v37387,
       maskMove1203)]⟩,
     ⟨(blockIndex 122), (blockIndex 205), mark122, mark205, template356, [
       (EN.Certificate.SharedKeys.v32721, maskMove467), (EN.Certificate.SharedKeys.v37369,
       maskMove1203)]⟩,
     ⟨(blockIndex 122), (blockIndex 206), mark122, mark206, template356, [
       (EN.Certificate.SharedKeys.v32745, maskMove467), (EN.Certificate.SharedKeys.v37380,
       maskMove1203)]⟩,
     ⟨(blockIndex 122), (blockIndex 207), mark122, mark207, template357, [
       (EN.Certificate.SharedKeys.v37112, maskMove477), (EN.Certificate.SharedKeys.v37612,
       maskMove1210)]⟩,
     ⟨(blockIndex 122), (blockIndex 208), mark122, mark208, template357, [
       (EN.Certificate.SharedKeys.v37094, maskMove478), (EN.Certificate.SharedKeys.v37622,
       maskMove1210)]⟩,
     ⟨(blockIndex 122), (blockIndex 209), mark122, mark209, template357, [
       (EN.Certificate.SharedKeys.v37104, maskMove477), (EN.Certificate.SharedKeys.v37630,
       maskMove1210)]⟩,
     ⟨(blockIndex 122), (blockIndex 210), mark122, mark210, template357, [
       (EN.Certificate.SharedKeys.v37118, maskMove478), (EN.Certificate.SharedKeys.v37636,
       maskMove1210)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives15296
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives15328


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 122), (blockIndex 211), mark122, mark211, template357, [
      (EN.Certificate.SharedKeys.v37108, maskMove478), (EN.Certificate.SharedKeys.v37639,
      maskMove1211)]⟩,
     ⟨(blockIndex 122), (blockIndex 212), mark122, mark212, template357, [
       (EN.Certificate.SharedKeys.v37116, maskMove478), (EN.Certificate.SharedKeys.v37642,
       maskMove1210)]⟩,
     ⟨(blockIndex 122), (blockIndex 213), mark122, mark213, template357, [
       (EN.Certificate.SharedKeys.v37119, maskMove478), (EN.Certificate.SharedKeys.v37621,
       maskMove1211)]⟩,
     ⟨(blockIndex 122), (blockIndex 214), mark122, mark214, template357, [
       (EN.Certificate.SharedKeys.v37099, maskMove478), (EN.Certificate.SharedKeys.v37611,
       maskMove1211)]⟩,
     ⟨(blockIndex 122), (blockIndex 215), mark122, mark215, template357, [
       (EN.Certificate.SharedKeys.v37120, maskMove478), (EN.Certificate.SharedKeys.v37635,
       maskMove1211)]⟩,
     ⟨(blockIndex 122), (blockIndex 216), mark122, mark216, template358, [
       (EN.Certificate.SharedKeys.v37166, maskMove481), (EN.Certificate.SharedKeys.v37663,
       maskMove1214)]⟩,
     ⟨(blockIndex 122), (blockIndex 217), mark122, mark217, template358, [
       (EN.Certificate.SharedKeys.v37147, maskMove481), (EN.Certificate.SharedKeys.v37673,
       maskMove1214)]⟩,
     ⟨(blockIndex 122), (blockIndex 218), mark122, mark218, template358, [
       (EN.Certificate.SharedKeys.v37157, maskMove481), (EN.Certificate.SharedKeys.v37681,
       maskMove1214)]⟩,
     ⟨(blockIndex 122), (blockIndex 219), mark122, mark219, template358, [
       (EN.Certificate.SharedKeys.v37174, maskMove481), (EN.Certificate.SharedKeys.v37687,
       maskMove1214)]⟩,
     ⟨(blockIndex 122), (blockIndex 220), mark122, mark220, template358, [
       (EN.Certificate.SharedKeys.v37136, maskMove481), (EN.Certificate.SharedKeys.v37651,
       maskMove1215)]⟩,
     ⟨(blockIndex 122), (blockIndex 221), mark122, mark221, template358, [
       (EN.Certificate.SharedKeys.v37196, maskMove481), (EN.Certificate.SharedKeys.v37690,
       maskMove1215)]⟩,
     ⟨(blockIndex 122), (blockIndex 222), mark122, mark222, template358, [
       (EN.Certificate.SharedKeys.v37200, maskMove481), (EN.Certificate.SharedKeys.v37693,
       maskMove1214)]⟩,
     ⟨(blockIndex 122), (blockIndex 223), mark122, mark223, template358, [
       (EN.Certificate.SharedKeys.v37187, maskMove481), (EN.Certificate.SharedKeys.v37672,
       maskMove1215)]⟩,
     ⟨(blockIndex 122), (blockIndex 224), mark122, mark224, template358, [
       (EN.Certificate.SharedKeys.v37181, maskMove481), (EN.Certificate.SharedKeys.v37662,
       maskMove1215)]⟩,
     ⟨(blockIndex 122), (blockIndex 225), mark122, mark225, template358, [
       (EN.Certificate.SharedKeys.v37192, maskMove481), (EN.Certificate.SharedKeys.v37686,
       maskMove1215)]⟩,
     ⟨(blockIndex 122), (blockIndex 226), mark122, mark226, template363, [
       (EN.Certificate.SharedKeys.v28702, maskMove572), (EN.Certificate.SharedKeys.v37278,
       maskMove1350)]⟩,
     ⟨(blockIndex 122), (blockIndex 227), mark122, mark227, template363, [
       (EN.Certificate.SharedKeys.v28690, maskMove572), (EN.Certificate.SharedKeys.v37269,
       maskMove1350)]⟩,
     ⟨(blockIndex 122), (blockIndex 228), mark122, mark228, template363, [
       (EN.Certificate.SharedKeys.v28660, maskMove572), (EN.Certificate.SharedKeys.v37259,
       maskMove1350)]⟩,
     ⟨(blockIndex 122), (blockIndex 229), mark122, mark229, template363, [
       (EN.Certificate.SharedKeys.v28700, maskMove572), (EN.Certificate.SharedKeys.v37286,
       maskMove1350)]⟩,
     ⟨(blockIndex 122), (blockIndex 230), mark122, mark230, template363, [
       (EN.Certificate.SharedKeys.v28695, maskMove572), (EN.Certificate.SharedKeys.v37314,
       maskMove1350)]⟩,
     ⟨(blockIndex 122), (blockIndex 231), mark122, mark231, template363, [
       (EN.Certificate.SharedKeys.v28669, maskMove572), (EN.Certificate.SharedKeys.v37311,
       maskMove1350)]⟩,
     ⟨(blockIndex 122), (blockIndex 232), mark122, mark232, template363, [
       (EN.Certificate.SharedKeys.v28677, maskMove572), (EN.Certificate.SharedKeys.v37293,
       maskMove1350)]⟩,
     ⟨(blockIndex 122), (blockIndex 233), mark122, mark233, template363, [
       (EN.Certificate.SharedKeys.v28701, maskMove572), (EN.Certificate.SharedKeys.v37304,
       maskMove1350)]⟩,
     ⟨(blockIndex 122), (blockIndex 234), mark122, mark234, template364, [
       (EN.Certificate.SharedKeys.v32762, maskMove575), (EN.Certificate.SharedKeys.v37356,
       maskMove1353)]⟩,
     ⟨(blockIndex 122), (blockIndex 235), mark122, mark235, template364, [
       (EN.Certificate.SharedKeys.v32748, maskMove575), (EN.Certificate.SharedKeys.v37347,
       maskMove1353)]⟩,
     ⟨(blockIndex 122), (blockIndex 236), mark122, mark236, template364, [
       (EN.Certificate.SharedKeys.v32714, maskMove575), (EN.Certificate.SharedKeys.v37337,
       maskMove1353)]⟩,
     ⟨(blockIndex 122), (blockIndex 237), mark122, mark237, template364, [
       (EN.Certificate.SharedKeys.v32761, maskMove575), (EN.Certificate.SharedKeys.v37364,
       maskMove1353)]⟩,
     ⟨(blockIndex 122), (blockIndex 238), mark122, mark238, template364, [
       (EN.Certificate.SharedKeys.v32760, maskMove575), (EN.Certificate.SharedKeys.v37326,
       maskMove1353)]⟩,
     ⟨(blockIndex 122), (blockIndex 239), mark122, mark239, template364, [
       (EN.Certificate.SharedKeys.v32754, maskMove575), (EN.Certificate.SharedKeys.v37392,
       maskMove1353)]⟩,
     ⟨(blockIndex 122), (blockIndex 240), mark122, mark240, template364, [
       (EN.Certificate.SharedKeys.v32733, maskMove575), (EN.Certificate.SharedKeys.v37389,
       maskMove1353)]⟩,
     ⟨(blockIndex 122), (blockIndex 241), mark122, mark241, template364, [
       (EN.Certificate.SharedKeys.v32724, maskMove575), (EN.Certificate.SharedKeys.v37371,
       maskMove1353)]⟩,
     ⟨(blockIndex 122), (blockIndex 242), mark122, mark242, template364, [
       (EN.Certificate.SharedKeys.v32763, maskMove575), (EN.Certificate.SharedKeys.v37382,
       maskMove1353)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives15328
end

section
namespace EN.Certificate.ReplayFlagActions.Block332.Representatives1536


open EN.Certificate.ReplayGluingRows.Block332

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block332.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block332.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block332.Templates.Part0003

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage326337.assemble block root rootTree flagsPresent
    [⟨(blockIndex 8), (blockIndex 228), mark8, mark228, template96, [
      (EN.Certificate.SharedKeys.v09875, maskMove62)]⟩,
     ⟨(blockIndex 8), (blockIndex 229), mark8, mark229, template96, [
       (EN.Certificate.SharedKeys.v09917, maskMove62)]⟩,
     ⟨(blockIndex 8), (blockIndex 230), mark8, mark230, template96, [
       (EN.Certificate.SharedKeys.v09966, maskMove62)]⟩,
     ⟨(blockIndex 8), (blockIndex 231), mark8, mark231, template96, [
       (EN.Certificate.SharedKeys.v09959, maskMove62)]⟩,
     ⟨(blockIndex 8), (blockIndex 232), mark8, mark232, template96, [
       (EN.Certificate.SharedKeys.v09973, maskMove62)]⟩,
     ⟨(blockIndex 8), (blockIndex 233), mark8, mark233, template96, [
       (EN.Certificate.SharedKeys.v09980, maskMove62)]⟩,
     ⟨(blockIndex 8), (blockIndex 234), mark8, mark234, template97, [
       (EN.Certificate.SharedKeys.v10083, maskMove63)]⟩,
     ⟨(blockIndex 8), (blockIndex 235), mark8, mark235, template97, [
       (EN.Certificate.SharedKeys.v10144, maskMove64)]⟩,
     ⟨(blockIndex 8), (blockIndex 236), mark8, mark236, template97, [
       (EN.Certificate.SharedKeys.v10123, maskMove64)]⟩,
     ⟨(blockIndex 8), (blockIndex 237), mark8, mark237, template97, [
       (EN.Certificate.SharedKeys.v10149, maskMove63)]⟩,
     ⟨(blockIndex 8), (blockIndex 238), mark8, mark238, template97, [
       (EN.Certificate.SharedKeys.v10076, maskMove64)]⟩,
     ⟨(blockIndex 8), (blockIndex 239), mark8, mark239, template97, [
       (EN.Certificate.SharedKeys.v10177, maskMove64)]⟩,
     ⟨(blockIndex 8), (blockIndex 240), mark8, mark240, template97, [
       (EN.Certificate.SharedKeys.v10170, maskMove64)]⟩,
     ⟨(blockIndex 8), (blockIndex 241), mark8, mark241, template97, [
       (EN.Certificate.SharedKeys.v10156, maskMove64)]⟩,
     ⟨(blockIndex 8), (blockIndex 242), mark8, mark242, template97, [
       (EN.Certificate.SharedKeys.v10163, maskMove64)]⟩,
     ⟨(blockIndex 8), (blockIndex 243), mark8, mark243, template98, [
       (EN.Certificate.SharedKeys.v10438, maskMove65)]⟩,
     ⟨(blockIndex 8), (blockIndex 244), mark8, mark244, template98, [
       (EN.Certificate.SharedKeys.v10585, maskMove65)]⟩,
     ⟨(blockIndex 8), (blockIndex 245), mark8, mark245, template98, [
       (EN.Certificate.SharedKeys.v10494, maskMove65)]⟩,
     ⟨(blockIndex 8), (blockIndex 246), mark8, mark246, template98, [
       (EN.Certificate.SharedKeys.v10543, maskMove65)]⟩,
     ⟨(blockIndex 8), (blockIndex 247), mark8, mark247, template98, [
       (EN.Certificate.SharedKeys.v10606, maskMove65)]⟩,
     ⟨(blockIndex 8), (blockIndex 248), mark8, mark248, template98, [
       (EN.Certificate.SharedKeys.v10599, maskMove65)]⟩,
     ⟨(blockIndex 8), (blockIndex 249), mark8, mark249, template98, [
       (EN.Certificate.SharedKeys.v10592, maskMove65)]⟩,
     ⟨(blockIndex 8), (blockIndex 250), mark8, mark250, template98, [
       (EN.Certificate.SharedKeys.v10613, maskMove65)]⟩,
     ⟨(blockIndex 8), (blockIndex 251), mark8, mark251, template98, [
       (EN.Certificate.SharedKeys.v10620, maskMove65)]⟩,
     ⟨(blockIndex 8), (blockIndex 252), mark8, mark252, template99, [
       (EN.Certificate.SharedKeys.v10758, maskMove66)]⟩,
     ⟨(blockIndex 8), (blockIndex 253), mark8, mark253, template99, [
       (EN.Certificate.SharedKeys.v10831, maskMove67)]⟩,
     ⟨(blockIndex 8), (blockIndex 254), mark8, mark254, template99, [
       (EN.Certificate.SharedKeys.v10805, maskMove67)]⟩,
     ⟨(blockIndex 8), (blockIndex 255), mark8, mark255, template99, [
       (EN.Certificate.SharedKeys.v10836, maskMove66)]⟩,
     ⟨(blockIndex 8), (blockIndex 256), mark8, mark256, template99, [
       (EN.Certificate.SharedKeys.v10751, maskMove67)]⟩,
     ⟨(blockIndex 8), (blockIndex 257), mark8, mark257, template99, [
       (EN.Certificate.SharedKeys.v10871, maskMove67)]⟩,
     ⟨(blockIndex 8), (blockIndex 258), mark8, mark258, template99, [
       (EN.Certificate.SharedKeys.v10864, maskMove67)]⟩,
     ⟨(blockIndex 8), (blockIndex 259), mark8, mark259, template99, [
       (EN.Certificate.SharedKeys.v10843, maskMove67)]⟩] (by checked_rfl)

end EN.Certificate.ReplayFlagActions.Block332.Representatives1536
end
end
end
end
