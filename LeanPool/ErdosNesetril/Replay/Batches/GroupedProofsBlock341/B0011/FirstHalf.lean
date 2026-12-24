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
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part025
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part032
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part039
public import LeanPool.ErdosNesetril.Certificate.ReplayPreparedTargets
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part046
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part053
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part067
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0044287
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0044539
public import LeanPool.ErdosNesetril.Certificate.ReplayFastTargetImages
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0045055
public import LeanPool.ErdosNesetril.Certificate.ReplayRepresentativeBuilders
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock341FlagMarksPart.B0000
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock341MaskMovesPart.B0000
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock341TemplatesPart.B0000
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum5
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum6
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part003
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part005
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part008
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part009
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part011
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part012
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part008
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part060
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0048115
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0048627
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0048754
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0048828
public import LeanPool.ErdosNesetril.Replay.Keys.P014
public import LeanPool.ErdosNesetril.Replay.Keys.P034
public import LeanPool.ErdosNesetril.Replay.Keys.P039
public import LeanPool.ErdosNesetril.Replay.Keys.P040
public import LeanPool.ErdosNesetril.Replay.Keys.P042
public import LeanPool.ErdosNesetril.Replay.Keys.P045
public import LeanPool.ErdosNesetril.Replay.Keys.P046
public import LeanPool.ErdosNesetril.Replay.Keys.P051
public import LeanPool.ErdosNesetril.Replay.Keys.P052
public import LeanPool.ErdosNesetril.Replay.Keys.P053
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0058935
public import LeanPool.ErdosNesetril.Replay.Keys.P043
public import LeanPool.ErdosNesetril.Replay.Keys.P048
public import LeanPool.ErdosNesetril.Replay.Keys.P049
public import LeanPool.ErdosNesetril.Replay.Keys.P054
public import LeanPool.ErdosNesetril.Replay.Keys.P055
public import LeanPool.ErdosNesetril.Replay.Keys.P056
public import LeanPool.ErdosNesetril.Replay.Keys.P057
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part019
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part010
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part018
public import LeanPool.ErdosNesetril.Replay.Keys.P031
public import LeanPool.ErdosNesetril.Replay.Keys.P033
public import LeanPool.ErdosNesetril.Replay.Keys.P041
public import LeanPool.ErdosNesetril.Replay.Keys.P044
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0065468
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0111991
public import LeanPool.ErdosNesetril.Replay.Keys.P035
public import LeanPool.ErdosNesetril.Replay.Keys.P036
public import LeanPool.ErdosNesetril.Replay.Keys.P060
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0113657
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0114034
public import LeanPool.ErdosNesetril.Replay.Keys.P017
public import LeanPool.ErdosNesetril.Replay.Keys.P047
public import LeanPool.ErdosNesetril.Replay.Keys.P062
public import LeanPool.ErdosNesetril.Replay.Keys.P063
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0114169
public import LeanPool.ErdosNesetril.Replay.Keys.P050
public import LeanPool.ErdosNesetril.Replay.Keys.P064
public import LeanPool.ErdosNesetril.Replay.Keys.P065
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock341MaskMovesPart.B0001
public import LeanPool.ErdosNesetril.Replay.Keys.P061
public import LeanPool.ErdosNesetril.Replay.Keys.P018
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0059132
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0061176
public import LeanPool.ErdosNesetril.Replay.Keys.P058
public import LeanPool.ErdosNesetril.Replay.Keys.P059
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0120383
public import LeanPool.ErdosNesetril.Replay.Keys.P066

/-! Check a batch of rooted flag data and its contribution to the gluing sum. -/

@[expose] public section

/- ENReplay.Batches.GroupedProofsBlock341.B0011 -/
section
section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives4288


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0005

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0006

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 38), (blockIndex 119), mark38, mark119, template199, [
      (EN.Certificate.SharedKeys.v19686, maskMove210), (EN.Certificate.SharedKeys.v27154,
      maskMove728)]⟩,
     ⟨(blockIndex 38), (blockIndex 120), mark38, mark120, template199, [
       (EN.Certificate.SharedKeys.v19688, maskMove210), (EN.Certificate.SharedKeys.v27158,
       maskMove728)]⟩,
     ⟨(blockIndex 38), (blockIndex 121), mark38, mark121, template199, [
       (EN.Certificate.SharedKeys.v19689, maskMove210), (EN.Certificate.SharedKeys.v27157,
       maskMove728)]⟩,
     ⟨(blockIndex 38), (blockIndex 122), mark38, mark122, template200, [
       (EN.Certificate.SharedKeys.v19846, maskMove214), (EN.Certificate.SharedKeys.v27241,
       maskMove730)]⟩,
     ⟨(blockIndex 38), (blockIndex 123), mark38, mark123, template200, [
       (EN.Certificate.SharedKeys.v19861, maskMove214), (EN.Certificate.SharedKeys.v27259,
       maskMove730)]⟩,
     ⟨(blockIndex 38), (blockIndex 124), mark38, mark124, template200, [
       (EN.Certificate.SharedKeys.v19854, maskMove214), (EN.Certificate.SharedKeys.v27250,
       maskMove731)]⟩,
     ⟨(blockIndex 38), (blockIndex 125), mark38, mark125, template200, [
       (EN.Certificate.SharedKeys.v19864, maskMove214), (EN.Certificate.SharedKeys.v27261,
       maskMove730)]⟩,
     ⟨(blockIndex 38), (blockIndex 126), mark38, mark126, template200, [
       (EN.Certificate.SharedKeys.v19862, maskMove214), (EN.Certificate.SharedKeys.v27249,
       maskMove730)]⟩,
     ⟨(blockIndex 38), (blockIndex 127), mark38, mark127, template200, [
       (EN.Certificate.SharedKeys.v19866, maskMove214), (EN.Certificate.SharedKeys.v27264,
       maskMove730)]⟩,
     ⟨(blockIndex 38), (blockIndex 128), mark38, mark128, template200, [
       (EN.Certificate.SharedKeys.v19865, maskMove214), (EN.Certificate.SharedKeys.v27263,
       maskMove730)]⟩,
     ⟨(blockIndex 38), (blockIndex 129), mark38, mark129, template200, [
       (EN.Certificate.SharedKeys.v19867, maskMove214), (EN.Certificate.SharedKeys.v27262,
       maskMove730)]⟩,
     ⟨(blockIndex 38), (blockIndex 130), mark38, mark130, template200, [
       (EN.Certificate.SharedKeys.v19869, maskMove214), (EN.Certificate.SharedKeys.v27268,
       maskMove730)]⟩,
     ⟨(blockIndex 38), (blockIndex 131), mark38, mark131, template200, [
       (EN.Certificate.SharedKeys.v19870, maskMove214), (EN.Certificate.SharedKeys.v27266,
       maskMove730)]⟩,
     ⟨(blockIndex 38), (blockIndex 132), mark38, mark132, template181, [
       (EN.Certificate.SharedKeys.v22844, maskMove226), (EN.Certificate.SharedKeys.v30660,
       maskMove746)]⟩,
     ⟨(blockIndex 38), (blockIndex 133), mark38, mark133, template181, [
       (EN.Certificate.SharedKeys.v22851, maskMove226), (EN.Certificate.SharedKeys.v30668,
       maskMove746)]⟩,
     ⟨(blockIndex 38), (blockIndex 134), mark38, mark134, template181, [
       (EN.Certificate.SharedKeys.v22852, maskMove226), (EN.Certificate.SharedKeys.v30669,
       maskMove746)]⟩,
     ⟨(blockIndex 38), (blockIndex 135), mark38, mark135, template181, [
       (EN.Certificate.SharedKeys.v22854, maskMove226), (EN.Certificate.SharedKeys.v30671,
       maskMove746)]⟩,
     ⟨(blockIndex 38), (blockIndex 136), mark38, mark136, template181, [
       (EN.Certificate.SharedKeys.v22855, maskMove226), (EN.Certificate.SharedKeys.v30672,
       maskMove746)]⟩,
     ⟨(blockIndex 38), (blockIndex 137), mark38, mark137, template181, [
       (EN.Certificate.SharedKeys.v22856, maskMove226), (EN.Certificate.SharedKeys.v30673,
       maskMove746)]⟩,
     ⟨(blockIndex 38), (blockIndex 138), mark38, mark138, template181, [
       (EN.Certificate.SharedKeys.v22858, maskMove226), (EN.Certificate.SharedKeys.v30678,
       maskMove746)]⟩,
     ⟨(blockIndex 38), (blockIndex 139), mark38, mark139, template181, [
       (EN.Certificate.SharedKeys.v22859, maskMove226), (EN.Certificate.SharedKeys.v30675,
       maskMove746)]⟩,
     ⟨(blockIndex 38), (blockIndex 140), mark38, mark140, template181, [
       (EN.Certificate.SharedKeys.v22860, maskMove226), (EN.Certificate.SharedKeys.v30676,
       maskMove746)]⟩,
     ⟨(blockIndex 38), (blockIndex 141), mark38, mark141, template182, [
       (EN.Certificate.SharedKeys.v23119, maskMove230), (EN.Certificate.SharedKeys.v30712,
       maskMove751)]⟩,
     ⟨(blockIndex 38), (blockIndex 142), mark38, mark142, template182, [
       (EN.Certificate.SharedKeys.v23127, maskMove230), (EN.Certificate.SharedKeys.v30720,
       maskMove751)]⟩,
     ⟨(blockIndex 38), (blockIndex 143), mark38, mark143, template182, [
       (EN.Certificate.SharedKeys.v23128, maskMove230), (EN.Certificate.SharedKeys.v30721,
       maskMove751)]⟩,
     ⟨(blockIndex 38), (blockIndex 144), mark38, mark144, template182, [
       (EN.Certificate.SharedKeys.v23131, maskMove230), (EN.Certificate.SharedKeys.v30723,
       maskMove751)]⟩,
     ⟨(blockIndex 38), (blockIndex 145), mark38, mark145, template182, [
       (EN.Certificate.SharedKeys.v23129, maskMove230), (EN.Certificate.SharedKeys.v30712,
       maskMove753)]⟩,
     ⟨(blockIndex 38), (blockIndex 146), mark38, mark146, template182, [
       (EN.Certificate.SharedKeys.v23132, maskMove230), (EN.Certificate.SharedKeys.v30724,
       maskMove751)]⟩,
     ⟨(blockIndex 38), (blockIndex 147), mark38, mark147, template182, [
       (EN.Certificate.SharedKeys.v23133, maskMove230), (EN.Certificate.SharedKeys.v30725,
       maskMove751)]⟩,
     ⟨(blockIndex 38), (blockIndex 148), mark38, mark148, template182, [
       (EN.Certificate.SharedKeys.v23135, maskMove230), (EN.Certificate.SharedKeys.v30727,
       maskMove751)]⟩,
     ⟨(blockIndex 38), (blockIndex 149), mark38, mark149, template182, [
       (EN.Certificate.SharedKeys.v23136, maskMove230), (EN.Certificate.SharedKeys.v30724,
       maskMove753)]⟩,
     ⟨(blockIndex 38), (blockIndex 150), mark38, mark150, template182, [
       (EN.Certificate.SharedKeys.v23137, maskMove230), (EN.Certificate.SharedKeys.v30725,
       maskMove753)]⟩] (by checked_rfl)

end Representatives4288

namespace Representatives4320


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0005

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 38), (blockIndex 151), mark38, mark151, template183, [
      (EN.Certificate.SharedKeys.v23371, maskMove245), (EN.Certificate.SharedKeys.v31186,
      maskMove760)]⟩,
     ⟨(blockIndex 38), (blockIndex 152), mark38, mark152, template183, [
       (EN.Certificate.SharedKeys.v23379, maskMove245), (EN.Certificate.SharedKeys.v31195,
       maskMove760)]⟩,
     ⟨(blockIndex 38), (blockIndex 153), mark38, mark153, template183, [
       (EN.Certificate.SharedKeys.v23380, maskMove245), (EN.Certificate.SharedKeys.v31196,
       maskMove760)]⟩,
     ⟨(blockIndex 38), (blockIndex 154), mark38, mark154, template183, [
       (EN.Certificate.SharedKeys.v23382, maskMove245), (EN.Certificate.SharedKeys.v31198,
       maskMove760)]⟩,
     ⟨(blockIndex 38), (blockIndex 155), mark38, mark155, template183, [
       (EN.Certificate.SharedKeys.v23383, maskMove245), (EN.Certificate.SharedKeys.v31200,
       maskMove760)]⟩,
     ⟨(blockIndex 38), (blockIndex 156), mark38, mark156, template183, [
       (EN.Certificate.SharedKeys.v23384, maskMove245), (EN.Certificate.SharedKeys.v31201,
       maskMove760)]⟩,
     ⟨(blockIndex 38), (blockIndex 157), mark38, mark157, template183, [
       (EN.Certificate.SharedKeys.v23385, maskMove245), (EN.Certificate.SharedKeys.v31199,
       maskMove760)]⟩,
     ⟨(blockIndex 38), (blockIndex 158), mark38, mark158, template183, [
       (EN.Certificate.SharedKeys.v23387, maskMove245), (EN.Certificate.SharedKeys.v31206,
       maskMove760)]⟩,
     ⟨(blockIndex 38), (blockIndex 159), mark38, mark159, template183, [
       (EN.Certificate.SharedKeys.v23388, maskMove245), (EN.Certificate.SharedKeys.v31203,
       maskMove760)]⟩,
     ⟨(blockIndex 38), (blockIndex 160), mark38, mark160, template183, [
       (EN.Certificate.SharedKeys.v23389, maskMove245), (EN.Certificate.SharedKeys.v31204,
       maskMove760)]⟩,
     ⟨(blockIndex 38), (blockIndex 161), mark38, mark161, template184, [
       (EN.Certificate.SharedKeys.v23449, maskMove254), (EN.Certificate.SharedKeys.v31248,
       maskMove765)]⟩,
     ⟨(blockIndex 38), (blockIndex 162), mark38, mark162, template184, [
       (EN.Certificate.SharedKeys.v23455, maskMove254), (EN.Certificate.SharedKeys.v31257,
       maskMove765)]⟩,
     ⟨(blockIndex 38), (blockIndex 163), mark38, mark163, template184, [
       (EN.Certificate.SharedKeys.v23456, maskMove254), (EN.Certificate.SharedKeys.v31258,
       maskMove765)]⟩,
     ⟨(blockIndex 38), (blockIndex 164), mark38, mark164, template184, [
       (EN.Certificate.SharedKeys.v23458, maskMove254), (EN.Certificate.SharedKeys.v31260,
       maskMove765)]⟩,
     ⟨(blockIndex 38), (blockIndex 165), mark38, mark165, template184, [
       (EN.Certificate.SharedKeys.v23456, maskMove255), (EN.Certificate.SharedKeys.v31248,
       maskMove767)]⟩,
     ⟨(blockIndex 38), (blockIndex 166), mark38, mark166, template184, [
       (EN.Certificate.SharedKeys.v23459, maskMove254), (EN.Certificate.SharedKeys.v31262,
       maskMove765)]⟩,
     ⟨(blockIndex 38), (blockIndex 167), mark38, mark167, template184, [
       (EN.Certificate.SharedKeys.v23460, maskMove254), (EN.Certificate.SharedKeys.v31263,
       maskMove765)]⟩,
     ⟨(blockIndex 38), (blockIndex 168), mark38, mark168, template184, [
       (EN.Certificate.SharedKeys.v23460, maskMove255), (EN.Certificate.SharedKeys.v31261,
       maskMove765)]⟩,
     ⟨(blockIndex 38), (blockIndex 169), mark38, mark169, template184, [
       (EN.Certificate.SharedKeys.v23462, maskMove254), (EN.Certificate.SharedKeys.v31265,
       maskMove765)]⟩,
     ⟨(blockIndex 38), (blockIndex 170), mark38, mark170, template184, [
       (EN.Certificate.SharedKeys.v23462, maskMove255), (EN.Certificate.SharedKeys.v31262,
       maskMove767)]⟩,
     ⟨(blockIndex 38), (blockIndex 171), mark38, mark171, template184, [
       (EN.Certificate.SharedKeys.v23463, maskMove254), (EN.Certificate.SharedKeys.v31263,
       maskMove767)]⟩,
     ⟨(blockIndex 38), (blockIndex 172), mark38, mark172, template185, [
       (EN.Certificate.SharedKeys.v06818, maskMove21)]⟩,
     ⟨(blockIndex 38), (blockIndex 173), mark38, mark173, template186, [
       (EN.Certificate.SharedKeys.v25088, maskMove291), (EN.Certificate.SharedKeys.v32419,
       maskMove826)]⟩,
     ⟨(blockIndex 38), (blockIndex 174), mark38, mark174, template185, [
       (EN.Certificate.SharedKeys.v06856, maskMove21)]⟩,
     ⟨(blockIndex 38), (blockIndex 175), mark38, mark175, template186, [
       (EN.Certificate.SharedKeys.v25101, maskMove291), (EN.Certificate.SharedKeys.v32427,
       maskMove826)]⟩,
     ⟨(blockIndex 38), (blockIndex 176), mark38, mark176, template185, [
       (EN.Certificate.SharedKeys.v06863, maskMove21)]⟩,
     ⟨(blockIndex 38), (blockIndex 177), mark38, mark177, template186, [
       (EN.Certificate.SharedKeys.v25102, maskMove291), (EN.Certificate.SharedKeys.v32428,
       maskMove826)]⟩,
     ⟨(blockIndex 38), (blockIndex 178), mark38, mark178, template185, [
       (EN.Certificate.SharedKeys.v06876, maskMove21)]⟩,
     ⟨(blockIndex 38), (blockIndex 179), mark38, mark179, template186, [
       (EN.Certificate.SharedKeys.v25095, maskMove291), (EN.Certificate.SharedKeys.v32430,
       maskMove826)]⟩,
     ⟨(blockIndex 38), (blockIndex 180), mark38, mark180, template185, [
       (EN.Certificate.SharedKeys.v06883, maskMove21)]⟩,
     ⟨(blockIndex 38), (blockIndex 181), mark38, mark181, template186, [
       (EN.Certificate.SharedKeys.v25104, maskMove291), (EN.Certificate.SharedKeys.v32433,
       maskMove826)]⟩,
     ⟨(blockIndex 38), (blockIndex 182), mark38, mark182, template185, [
       (EN.Certificate.SharedKeys.v06890, maskMove21)]⟩] (by checked_rfl)

end Representatives4320

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives4352


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0005

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 38), (blockIndex 183), mark38, mark183, template186, [
      (EN.Certificate.SharedKeys.v25105, maskMove291), (EN.Certificate.SharedKeys.v32434,
      maskMove826)]⟩,
     ⟨(blockIndex 38), (blockIndex 184), mark38, mark184, template185, [
       (EN.Certificate.SharedKeys.v06904, maskMove21)]⟩,
     ⟨(blockIndex 38), (blockIndex 185), mark38, mark185, template186, [
       (EN.Certificate.SharedKeys.v25108, maskMove291), (EN.Certificate.SharedKeys.v32436,
       maskMove826)]⟩,
     ⟨(blockIndex 38), (blockIndex 186), mark38, mark186, template186, [
       (EN.Certificate.SharedKeys.v25107, maskMove291), (EN.Certificate.SharedKeys.v32432,
       maskMove826)]⟩,
     ⟨(blockIndex 38), (blockIndex 187), mark38, mark187, template187, [
       (EN.Certificate.SharedKeys.v25272, maskMove296), (EN.Certificate.SharedKeys.v32477,
       maskMove830)]⟩,
     ⟨(blockIndex 38), (blockIndex 188), mark38, mark188, template187, [
       (EN.Certificate.SharedKeys.v25286, maskMove296), (EN.Certificate.SharedKeys.v32485,
       maskMove830)]⟩,
     ⟨(blockIndex 38), (blockIndex 189), mark38, mark189, template187, [
       (EN.Certificate.SharedKeys.v25287, maskMove296), (EN.Certificate.SharedKeys.v32486,
       maskMove830)]⟩,
     ⟨(blockIndex 38), (blockIndex 190), mark38, mark190, template187, [
       (EN.Certificate.SharedKeys.v25279, maskMove296), (EN.Certificate.SharedKeys.v32488,
       maskMove830)]⟩,
     ⟨(blockIndex 38), (blockIndex 191), mark38, mark191, template187, [
       (EN.Certificate.SharedKeys.v25279, maskMove297), (EN.Certificate.SharedKeys.v32468,
       maskMove830)]⟩,
     ⟨(blockIndex 38), (blockIndex 192), mark38, mark192, template187, [
       (EN.Certificate.SharedKeys.v25289, maskMove296), (EN.Certificate.SharedKeys.v32491,
       maskMove830)]⟩,
     ⟨(blockIndex 38), (blockIndex 193), mark38, mark193, template187, [
       (EN.Certificate.SharedKeys.v25290, maskMove296), (EN.Certificate.SharedKeys.v32492,
       maskMove830)]⟩,
     ⟨(blockIndex 38), (blockIndex 194), mark38, mark194, template187, [
       (EN.Certificate.SharedKeys.v25293, maskMove296), (EN.Certificate.SharedKeys.v32494,
       maskMove830)]⟩,
     ⟨(blockIndex 38), (blockIndex 195), mark38, mark195, template187, [
       (EN.Certificate.SharedKeys.v25292, maskMove296), (EN.Certificate.SharedKeys.v32490,
       maskMove830)]⟩,
     ⟨(blockIndex 38), (blockIndex 196), mark38, mark196, template188, [
       (EN.Certificate.SharedKeys.v25452, maskMove305), (EN.Certificate.SharedKeys.v32959,
       maskMove840)]⟩,
     ⟨(blockIndex 38), (blockIndex 197), mark38, mark197, template188, [
       (EN.Certificate.SharedKeys.v25457, maskMove305), (EN.Certificate.SharedKeys.v32968,
       maskMove840)]⟩,
     ⟨(blockIndex 38), (blockIndex 198), mark38, mark198, template188, [
       (EN.Certificate.SharedKeys.v25458, maskMove305), (EN.Certificate.SharedKeys.v32969,
       maskMove840)]⟩,
     ⟨(blockIndex 38), (blockIndex 199), mark38, mark199, template188, [
       (EN.Certificate.SharedKeys.v25459, maskMove305), (EN.Certificate.SharedKeys.v32971,
       maskMove840)]⟩,
     ⟨(blockIndex 38), (blockIndex 200), mark38, mark200, template188, [
       (EN.Certificate.SharedKeys.v25462, maskMove305), (EN.Certificate.SharedKeys.v32975,
       maskMove840)]⟩,
     ⟨(blockIndex 38), (blockIndex 201), mark38, mark201, template188, [
       (EN.Certificate.SharedKeys.v25463, maskMove305), (EN.Certificate.SharedKeys.v32976,
       maskMove840)]⟩,
     ⟨(blockIndex 38), (blockIndex 202), mark38, mark202, template188, [
       (EN.Certificate.SharedKeys.v25461, maskMove305), (EN.Certificate.SharedKeys.v32972,
       maskMove840)]⟩,
     ⟨(blockIndex 38), (blockIndex 203), mark38, mark203, template188, [
       (EN.Certificate.SharedKeys.v25466, maskMove305), (EN.Certificate.SharedKeys.v32978,
       maskMove840)]⟩,
     ⟨(blockIndex 38), (blockIndex 204), mark38, mark204, template188, [
       (EN.Certificate.SharedKeys.v25465, maskMove305), (EN.Certificate.SharedKeys.v32974,
       maskMove840)]⟩,
     ⟨(blockIndex 38), (blockIndex 205), mark38, mark205, template189, [
       (EN.Certificate.SharedKeys.v25530, maskMove310), (EN.Certificate.SharedKeys.v33028,
       maskMove845)]⟩,
     ⟨(blockIndex 38), (blockIndex 206), mark38, mark206, template189, [
       (EN.Certificate.SharedKeys.v25547, maskMove310), (EN.Certificate.SharedKeys.v33037,
       maskMove845)]⟩,
     ⟨(blockIndex 38), (blockIndex 207), mark38, mark207, template189, [
       (EN.Certificate.SharedKeys.v25548, maskMove310), (EN.Certificate.SharedKeys.v33038,
       maskMove845)]⟩,
     ⟨(blockIndex 38), (blockIndex 208), mark38, mark208, template189, [
       (EN.Certificate.SharedKeys.v25549, maskMove310), (EN.Certificate.SharedKeys.v33040,
       maskMove845)]⟩,
     ⟨(blockIndex 38), (blockIndex 209), mark38, mark209, template189, [
       (EN.Certificate.SharedKeys.v25539, maskMove310), (EN.Certificate.SharedKeys.v33018,
       maskMove845)]⟩,
     ⟨(blockIndex 38), (blockIndex 210), mark38, mark210, template189, [
       (EN.Certificate.SharedKeys.v25552, maskMove310), (EN.Certificate.SharedKeys.v33044,
       maskMove845)]⟩,
     ⟨(blockIndex 38), (blockIndex 211), mark38, mark211, template189, [
       (EN.Certificate.SharedKeys.v25553, maskMove310), (EN.Certificate.SharedKeys.v33045,
       maskMove845)]⟩,
     ⟨(blockIndex 38), (blockIndex 212), mark38, mark212, template189, [
       (EN.Certificate.SharedKeys.v25551, maskMove310), (EN.Certificate.SharedKeys.v33041,
       maskMove845)]⟩,
     ⟨(blockIndex 38), (blockIndex 213), mark38, mark213, template189, [
       (EN.Certificate.SharedKeys.v25556, maskMove310), (EN.Certificate.SharedKeys.v33047,
       maskMove845)]⟩,
     ⟨(blockIndex 38), (blockIndex 214), mark38, mark214, template189, [
       (EN.Certificate.SharedKeys.v25555, maskMove310), (EN.Certificate.SharedKeys.v33043,
       maskMove845)]⟩] (by checked_rfl)

end Representatives4352

namespace Representatives4384


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0005

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0006

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 38), (blockIndex 215), mark38, mark215, template190, [
      (EN.Certificate.SharedKeys.v28710, maskMove339), (EN.Certificate.SharedKeys.v33663,
      maskMove863)]⟩,
     ⟨(blockIndex 38), (blockIndex 216), mark38, mark216, template190, [
       (EN.Certificate.SharedKeys.v28720, maskMove339), (EN.Certificate.SharedKeys.v33674,
       maskMove863)]⟩,
     ⟨(blockIndex 38), (blockIndex 217), mark38, mark217, template190, [
       (EN.Certificate.SharedKeys.v28721, maskMove339), (EN.Certificate.SharedKeys.v33675,
       maskMove863)]⟩,
     ⟨(blockIndex 38), (blockIndex 218), mark38, mark218, template190, [
       (EN.Certificate.SharedKeys.v28722, maskMove339), (EN.Certificate.SharedKeys.v33677,
       maskMove863)]⟩,
     ⟨(blockIndex 38), (blockIndex 219), mark38, mark219, template190, [
       (EN.Certificate.SharedKeys.v28724, maskMove339), (EN.Certificate.SharedKeys.v33681,
       maskMove863)]⟩,
     ⟨(blockIndex 38), (blockIndex 220), mark38, mark220, template190, [
       (EN.Certificate.SharedKeys.v28725, maskMove339), (EN.Certificate.SharedKeys.v33682,
       maskMove863)]⟩,
     ⟨(blockIndex 38), (blockIndex 221), mark38, mark221, template190, [
       (EN.Certificate.SharedKeys.v28729, maskMove339), (EN.Certificate.SharedKeys.v33684,
       maskMove863)]⟩,
     ⟨(blockIndex 38), (blockIndex 222), mark38, mark222, template190, [
       (EN.Certificate.SharedKeys.v28727, maskMove339), (EN.Certificate.SharedKeys.v33678,
       maskMove863)]⟩,
     ⟨(blockIndex 38), (blockIndex 223), mark38, mark223, template190, [
       (EN.Certificate.SharedKeys.v28728, maskMove339), (EN.Certificate.SharedKeys.v33680,
       maskMove863)]⟩,
     ⟨(blockIndex 38), (blockIndex 224), mark38, mark224, template191, [
       (EN.Certificate.SharedKeys.v28843, maskMove341), (EN.Certificate.SharedKeys.v33754,
       maskMove865)]⟩,
     ⟨(blockIndex 38), (blockIndex 225), mark38, mark225, template191, [
       (EN.Certificate.SharedKeys.v28864, maskMove341), (EN.Certificate.SharedKeys.v33765,
       maskMove865)]⟩,
     ⟨(blockIndex 38), (blockIndex 226), mark38, mark226, template191, [
       (EN.Certificate.SharedKeys.v28865, maskMove341), (EN.Certificate.SharedKeys.v33766,
       maskMove865)]⟩,
     ⟨(blockIndex 38), (blockIndex 227), mark38, mark227, template191, [
       (EN.Certificate.SharedKeys.v28866, maskMove341), (EN.Certificate.SharedKeys.v33768,
       maskMove865)]⟩,
     ⟨(blockIndex 38), (blockIndex 228), mark38, mark228, template191, [
       (EN.Certificate.SharedKeys.v28854, maskMove341), (EN.Certificate.SharedKeys.v33742,
       maskMove865)]⟩,
     ⟨(blockIndex 38), (blockIndex 229), mark38, mark229, template191, [
       (EN.Certificate.SharedKeys.v28868, maskMove341), (EN.Certificate.SharedKeys.v33772,
       maskMove865)]⟩,
     ⟨(blockIndex 38), (blockIndex 230), mark38, mark230, template191, [
       (EN.Certificate.SharedKeys.v28869, maskMove341), (EN.Certificate.SharedKeys.v33773,
       maskMove865)]⟩,
     ⟨(blockIndex 38), (blockIndex 231), mark38, mark231, template191, [
       (EN.Certificate.SharedKeys.v28873, maskMove341), (EN.Certificate.SharedKeys.v33775,
       maskMove865)]⟩,
     ⟨(blockIndex 38), (blockIndex 232), mark38, mark232, template191, [
       (EN.Certificate.SharedKeys.v28871, maskMove341), (EN.Certificate.SharedKeys.v33769,
       maskMove865)]⟩,
     ⟨(blockIndex 38), (blockIndex 233), mark38, mark233, template191, [
       (EN.Certificate.SharedKeys.v28872, maskMove341), (EN.Certificate.SharedKeys.v33771,
       maskMove865)]⟩,
     ⟨(blockIndex 38), (blockIndex 234), mark38, mark234, template192, [
       (EN.Certificate.SharedKeys.v29414, maskMove345), (EN.Certificate.SharedKeys.v34196,
       maskMove871)]⟩,
     ⟨(blockIndex 38), (blockIndex 235), mark38, mark235, template192, [
       (EN.Certificate.SharedKeys.v29425, maskMove345), (EN.Certificate.SharedKeys.v34208,
       maskMove871)]⟩,
     ⟨(blockIndex 38), (blockIndex 236), mark38, mark236, template192, [
       (EN.Certificate.SharedKeys.v29426, maskMove345), (EN.Certificate.SharedKeys.v34209,
       maskMove871)]⟩,
     ⟨(blockIndex 38), (blockIndex 237), mark38, mark237, template192, [
       (EN.Certificate.SharedKeys.v29427, maskMove345), (EN.Certificate.SharedKeys.v34211,
       maskMove871)]⟩,
     ⟨(blockIndex 38), (blockIndex 238), mark38, mark238, template192, [
       (EN.Certificate.SharedKeys.v29430, maskMove345), (EN.Certificate.SharedKeys.v34216,
       maskMove871)]⟩,
     ⟨(blockIndex 38), (blockIndex 239), mark38, mark239, template192, [
       (EN.Certificate.SharedKeys.v29431, maskMove345), (EN.Certificate.SharedKeys.v34217,
       maskMove871)]⟩,
     ⟨(blockIndex 38), (blockIndex 240), mark38, mark240, template192, [
       (EN.Certificate.SharedKeys.v29429, maskMove345), (EN.Certificate.SharedKeys.v34212,
       maskMove871)]⟩,
     ⟨(blockIndex 38), (blockIndex 241), mark38, mark241, template192, [
       (EN.Certificate.SharedKeys.v29435, maskMove345), (EN.Certificate.SharedKeys.v34219,
       maskMove871)]⟩,
     ⟨(blockIndex 38), (blockIndex 242), mark38, mark242, template192, [
       (EN.Certificate.SharedKeys.v29433, maskMove345), (EN.Certificate.SharedKeys.v34213,
       maskMove871)]⟩,
     ⟨(blockIndex 38), (blockIndex 243), mark38, mark243, template192, [
       (EN.Certificate.SharedKeys.v29434, maskMove345), (EN.Certificate.SharedKeys.v34215,
       maskMove871)]⟩,
     ⟨(blockIndex 38), (blockIndex 244), mark38, mark244, template193, [
       (EN.Certificate.SharedKeys.v29571, maskMove347), (EN.Certificate.SharedKeys.v34301,
       maskMove874)]⟩,
     ⟨(blockIndex 38), (blockIndex 245), mark38, mark245, template193, [
       (EN.Certificate.SharedKeys.v29594, maskMove347), (EN.Certificate.SharedKeys.v34313,
       maskMove874)]⟩,
     ⟨(blockIndex 38), (blockIndex 246), mark38, mark246, template193, [
       (EN.Certificate.SharedKeys.v29595, maskMove347), (EN.Certificate.SharedKeys.v34314,
       maskMove874)]⟩] (by checked_rfl)

end Representatives4384

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives4416


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0006

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 38), (blockIndex 247), mark38, mark247, template193, [
      (EN.Certificate.SharedKeys.v29596, maskMove347), (EN.Certificate.SharedKeys.v34316,
      maskMove874)]⟩,
     ⟨(blockIndex 38), (blockIndex 248), mark38, mark248, template193, [
       (EN.Certificate.SharedKeys.v29583, maskMove347), (EN.Certificate.SharedKeys.v34288,
       maskMove874)]⟩,
     ⟨(blockIndex 38), (blockIndex 249), mark38, mark249, template193, [
       (EN.Certificate.SharedKeys.v29599, maskMove347), (EN.Certificate.SharedKeys.v34321,
       maskMove874)]⟩,
     ⟨(blockIndex 38), (blockIndex 250), mark38, mark250, template193, [
       (EN.Certificate.SharedKeys.v29600, maskMove347), (EN.Certificate.SharedKeys.v34322,
       maskMove874)]⟩,
     ⟨(blockIndex 38), (blockIndex 251), mark38, mark251, template193, [
       (EN.Certificate.SharedKeys.v29598, maskMove347), (EN.Certificate.SharedKeys.v34317,
       maskMove874)]⟩,
     ⟨(blockIndex 38), (blockIndex 252), mark38, mark252, template193, [
       (EN.Certificate.SharedKeys.v29604, maskMove347), (EN.Certificate.SharedKeys.v34324,
       maskMove874)]⟩,
     ⟨(blockIndex 38), (blockIndex 253), mark38, mark253, template193, [
       (EN.Certificate.SharedKeys.v29602, maskMove347), (EN.Certificate.SharedKeys.v34318,
       maskMove874)]⟩,
     ⟨(blockIndex 38), (blockIndex 254), mark38, mark254, template193, [
       (EN.Certificate.SharedKeys.v29603, maskMove347), (EN.Certificate.SharedKeys.v34320,
       maskMove874)]⟩,
     ⟨(blockIndex 38), (blockIndex 255), mark38, mark255, template201, [
       (EN.Certificate.SharedKeys.v28711, maskMove431), (EN.Certificate.SharedKeys.v33664,
       maskMove945)]⟩,
     ⟨(blockIndex 38), (blockIndex 256), mark38, mark256, template201, [
       (EN.Certificate.SharedKeys.v28730, maskMove431), (EN.Certificate.SharedKeys.v33685,
       maskMove945)]⟩,
     ⟨(blockIndex 38), (blockIndex 257), mark38, mark257, template201, [
       (EN.Certificate.SharedKeys.v28721, maskMove431), (EN.Certificate.SharedKeys.v33675,
       maskMove945)]⟩,
     ⟨(blockIndex 38), (blockIndex 258), mark38, mark258, template201, [
       (EN.Certificate.SharedKeys.v28731, maskMove431), (EN.Certificate.SharedKeys.v33687,
       maskMove945)]⟩,
     ⟨(blockIndex 38), (blockIndex 259), mark38, mark259, template201, [
       (EN.Certificate.SharedKeys.v28734, maskMove431), (EN.Certificate.SharedKeys.v33692,
       maskMove945)]⟩,
     ⟨(blockIndex 38), (blockIndex 260), mark38, mark260, template201, [
       (EN.Certificate.SharedKeys.v28733, maskMove431), (EN.Certificate.SharedKeys.v33691,
       maskMove945)]⟩,
     ⟨(blockIndex 38), (blockIndex 261), mark38, mark261, template201, [
       (EN.Certificate.SharedKeys.v28738, maskMove431), (EN.Certificate.SharedKeys.v33694,
       maskMove945)]⟩,
     ⟨(blockIndex 38), (blockIndex 262), mark38, mark262, template201, [
       (EN.Certificate.SharedKeys.v28736, maskMove431), (EN.Certificate.SharedKeys.v33688,
       maskMove945)]⟩,
     ⟨(blockIndex 38), (blockIndex 263), mark38, mark263, template201, [
       (EN.Certificate.SharedKeys.v28737, maskMove431), (EN.Certificate.SharedKeys.v33690,
       maskMove945)]⟩,
     ⟨(blockIndex 38), (blockIndex 264), mark38, mark264, template202, [
       (EN.Certificate.SharedKeys.v28844, maskMove433), (EN.Certificate.SharedKeys.v33755,
       maskMove947)]⟩,
     ⟨(blockIndex 38), (blockIndex 265), mark38, mark265, template202, [
       (EN.Certificate.SharedKeys.v28874, maskMove433), (EN.Certificate.SharedKeys.v33776,
       maskMove947)]⟩,
     ⟨(blockIndex 38), (blockIndex 266), mark38, mark266, template202, [
       (EN.Certificate.SharedKeys.v28865, maskMove433), (EN.Certificate.SharedKeys.v33766,
       maskMove947)]⟩,
     ⟨(blockIndex 38), (blockIndex 267), mark38, mark267, template202, [
       (EN.Certificate.SharedKeys.v28875, maskMove433), (EN.Certificate.SharedKeys.v33778,
       maskMove947)]⟩,
     ⟨(blockIndex 38), (blockIndex 268), mark38, mark268, template202, [
       (EN.Certificate.SharedKeys.v28855, maskMove433), (EN.Certificate.SharedKeys.v33743,
       maskMove947)]⟩,
     ⟨(blockIndex 38), (blockIndex 269), mark38, mark269, template202, [
       (EN.Certificate.SharedKeys.v28878, maskMove433), (EN.Certificate.SharedKeys.v33783,
       maskMove947)]⟩,
     ⟨(blockIndex 38), (blockIndex 270), mark38, mark270, template202, [
       (EN.Certificate.SharedKeys.v28877, maskMove433), (EN.Certificate.SharedKeys.v33782,
       maskMove947)]⟩,
     ⟨(blockIndex 38), (blockIndex 271), mark38, mark271, template202, [
       (EN.Certificate.SharedKeys.v28882, maskMove433), (EN.Certificate.SharedKeys.v33785,
       maskMove947)]⟩,
     ⟨(blockIndex 38), (blockIndex 272), mark38, mark272, template202, [
       (EN.Certificate.SharedKeys.v28880, maskMove433), (EN.Certificate.SharedKeys.v33779,
       maskMove947)]⟩,
     ⟨(blockIndex 38), (blockIndex 273), mark38, mark273, template202, [
       (EN.Certificate.SharedKeys.v28881, maskMove433), (EN.Certificate.SharedKeys.v33781,
       maskMove947)]⟩,
     ⟨(blockIndex 38), (blockIndex 274), mark38, mark274, template203, [
       (EN.Certificate.SharedKeys.v29415, maskMove439), (EN.Certificate.SharedKeys.v34197,
       maskMove953)]⟩,
     ⟨(blockIndex 38), (blockIndex 275), mark38, mark275, template203, [
       (EN.Certificate.SharedKeys.v29436, maskMove439), (EN.Certificate.SharedKeys.v34220,
       maskMove953)]⟩,
     ⟨(blockIndex 38), (blockIndex 276), mark38, mark276, template203, [
       (EN.Certificate.SharedKeys.v29426, maskMove439), (EN.Certificate.SharedKeys.v34209,
       maskMove953)]⟩,
     ⟨(blockIndex 38), (blockIndex 277), mark38, mark277, template203, [
       (EN.Certificate.SharedKeys.v29437, maskMove439), (EN.Certificate.SharedKeys.v34222,
       maskMove953)]⟩,
     ⟨(blockIndex 38), (blockIndex 278), mark38, mark278, template203, [
       (EN.Certificate.SharedKeys.v29441, maskMove439), (EN.Certificate.SharedKeys.v34228,
       maskMove953)]⟩] (by checked_rfl)

end Representatives4416

namespace Representatives4448


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0006

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 38), (blockIndex 279), mark38, mark279, template203, [
      (EN.Certificate.SharedKeys.v29440, maskMove439), (EN.Certificate.SharedKeys.v34227,
      maskMove953)]⟩,
     ⟨(blockIndex 38), (blockIndex 280), mark38, mark280, template203, [
       (EN.Certificate.SharedKeys.v29439, maskMove439), (EN.Certificate.SharedKeys.v34223,
       maskMove953)]⟩,
     ⟨(blockIndex 38), (blockIndex 281), mark38, mark281, template203, [
       (EN.Certificate.SharedKeys.v29445, maskMove439), (EN.Certificate.SharedKeys.v34230,
       maskMove953)]⟩,
     ⟨(blockIndex 38), (blockIndex 282), mark38, mark282, template203, [
       (EN.Certificate.SharedKeys.v29443, maskMove439), (EN.Certificate.SharedKeys.v34224,
       maskMove953)]⟩,
     ⟨(blockIndex 38), (blockIndex 283), mark38, mark283, template203, [
       (EN.Certificate.SharedKeys.v29444, maskMove439), (EN.Certificate.SharedKeys.v34226,
       maskMove953)]⟩,
     ⟨(blockIndex 38), (blockIndex 284), mark38, mark284, template204, [
       (EN.Certificate.SharedKeys.v29572, maskMove441), (EN.Certificate.SharedKeys.v34302,
       maskMove956)]⟩,
     ⟨(blockIndex 38), (blockIndex 285), mark38, mark285, template204, [
       (EN.Certificate.SharedKeys.v29605, maskMove441), (EN.Certificate.SharedKeys.v34325,
       maskMove956)]⟩,
     ⟨(blockIndex 38), (blockIndex 286), mark38, mark286, template204, [
       (EN.Certificate.SharedKeys.v29595, maskMove441), (EN.Certificate.SharedKeys.v34314,
       maskMove956)]⟩,
     ⟨(blockIndex 38), (blockIndex 287), mark38, mark287, template204, [
       (EN.Certificate.SharedKeys.v29606, maskMove441), (EN.Certificate.SharedKeys.v34327,
       maskMove956)]⟩,
     ⟨(blockIndex 38), (blockIndex 288), mark38, mark288, template204, [
       (EN.Certificate.SharedKeys.v29584, maskMove441), (EN.Certificate.SharedKeys.v34289,
       maskMove956)]⟩,
     ⟨(blockIndex 38), (blockIndex 289), mark38, mark289, template204, [
       (EN.Certificate.SharedKeys.v29610, maskMove441), (EN.Certificate.SharedKeys.v34333,
       maskMove956)]⟩,
     ⟨(blockIndex 38), (blockIndex 290), mark38, mark290, template204, [
       (EN.Certificate.SharedKeys.v29609, maskMove441), (EN.Certificate.SharedKeys.v34332,
       maskMove956)]⟩,
     ⟨(blockIndex 38), (blockIndex 291), mark38, mark291, template204, [
       (EN.Certificate.SharedKeys.v29608, maskMove441), (EN.Certificate.SharedKeys.v34328,
       maskMove956)]⟩,
     ⟨(blockIndex 38), (blockIndex 292), mark38, mark292, template204, [
       (EN.Certificate.SharedKeys.v29614, maskMove441), (EN.Certificate.SharedKeys.v34335,
       maskMove956)]⟩,
     ⟨(blockIndex 38), (blockIndex 293), mark38, mark293, template204, [
       (EN.Certificate.SharedKeys.v29612, maskMove441), (EN.Certificate.SharedKeys.v34329,
       maskMove956)]⟩,
     ⟨(blockIndex 38), (blockIndex 294), mark38, mark294, template204, [
       (EN.Certificate.SharedKeys.v29613, maskMove441), (EN.Certificate.SharedKeys.v34331,
       maskMove956)]⟩,
     ⟨(blockIndex 38), (blockIndex 295), mark38, mark295, template194, [
       (EN.Certificate.SharedKeys.v31542, maskMove461), (EN.Certificate.SharedKeys.v34461,
       maskMove981)]⟩,
     ⟨(blockIndex 38), (blockIndex 296), mark38, mark296, template194, [
       (EN.Certificate.SharedKeys.v31550, maskMove461), (EN.Certificate.SharedKeys.v34470,
       maskMove981)]⟩,
     ⟨(blockIndex 38), (blockIndex 297), mark38, mark297, template194, [
       (EN.Certificate.SharedKeys.v31551, maskMove461), (EN.Certificate.SharedKeys.v34471,
       maskMove981)]⟩,
     ⟨(blockIndex 38), (blockIndex 298), mark38, mark298, template194, [
       (EN.Certificate.SharedKeys.v31552, maskMove461), (EN.Certificate.SharedKeys.v34473,
       maskMove981)]⟩,
     ⟨(blockIndex 38), (blockIndex 299), mark38, mark299, template194, [
       (EN.Certificate.SharedKeys.v31554, maskMove461), (EN.Certificate.SharedKeys.v34478,
       maskMove981)]⟩,
     ⟨(blockIndex 38), (blockIndex 300), mark38, mark300, template194, [
       (EN.Certificate.SharedKeys.v31555, maskMove461), (EN.Certificate.SharedKeys.v34479,
       maskMove981)]⟩,
     ⟨(blockIndex 38), (blockIndex 301), mark38, mark301, template194, [
       (EN.Certificate.SharedKeys.v31560, maskMove461), (EN.Certificate.SharedKeys.v34481,
       maskMove981)]⟩,
     ⟨(blockIndex 38), (blockIndex 302), mark38, mark302, template194, [
       (EN.Certificate.SharedKeys.v31557, maskMove461), (EN.Certificate.SharedKeys.v34474,
       maskMove981)]⟩,
     ⟨(blockIndex 38), (blockIndex 303), mark38, mark303, template194, [
       (EN.Certificate.SharedKeys.v31558, maskMove461), (EN.Certificate.SharedKeys.v34475,
       maskMove981)]⟩,
     ⟨(blockIndex 38), (blockIndex 304), mark38, mark304, template194, [
       (EN.Certificate.SharedKeys.v31559, maskMove461), (EN.Certificate.SharedKeys.v34477,
       maskMove981)]⟩,
     ⟨(blockIndex 38), (blockIndex 305), mark38, mark305, template195, [
       (EN.Certificate.SharedKeys.v31594, maskMove465), (EN.Certificate.SharedKeys.v34533,
       maskMove985)]⟩,
     ⟨(blockIndex 38), (blockIndex 306), mark38, mark306, template195, [
       (EN.Certificate.SharedKeys.v31602, maskMove465), (EN.Certificate.SharedKeys.v34542,
       maskMove985)]⟩,
     ⟨(blockIndex 38), (blockIndex 307), mark38, mark307, template195, [
       (EN.Certificate.SharedKeys.v31603, maskMove465), (EN.Certificate.SharedKeys.v34543,
       maskMove985)]⟩,
     ⟨(blockIndex 38), (blockIndex 308), mark38, mark308, template195, [
       (EN.Certificate.SharedKeys.v31604, maskMove465), (EN.Certificate.SharedKeys.v34545,
       maskMove985)]⟩,
     ⟨(blockIndex 38), (blockIndex 309), mark38, mark309, template195, [
       (EN.Certificate.SharedKeys.v31594, maskMove467), (EN.Certificate.SharedKeys.v34523,
       maskMove985)]⟩,
     ⟨(blockIndex 38), (blockIndex 310), mark38, mark310, template195, [
       (EN.Certificate.SharedKeys.v31605, maskMove465), (EN.Certificate.SharedKeys.v34550,
       maskMove985)]⟩] (by checked_rfl)

end Representatives4448

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives4480


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part014

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0005

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0006

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 38), (blockIndex 311), mark38, mark311, template195, [
      (EN.Certificate.SharedKeys.v31606, maskMove465), (EN.Certificate.SharedKeys.v34551,
      maskMove985)]⟩,
     ⟨(blockIndex 38), (blockIndex 312), mark38, mark312, template195, [
       (EN.Certificate.SharedKeys.v31608, maskMove465), (EN.Certificate.SharedKeys.v34553,
       maskMove985)]⟩,
     ⟨(blockIndex 38), (blockIndex 313), mark38, mark313, template195, [
       (EN.Certificate.SharedKeys.v31605, maskMove467), (EN.Certificate.SharedKeys.v34546,
       maskMove985)]⟩,
     ⟨(blockIndex 38), (blockIndex 314), mark38, mark314, template195, [
       (EN.Certificate.SharedKeys.v31606, maskMove467), (EN.Certificate.SharedKeys.v34547,
       maskMove985)]⟩,
     ⟨(blockIndex 38), (blockIndex 315), mark38, mark315, template195, [
       (EN.Certificate.SharedKeys.v31607, maskMove467), (EN.Certificate.SharedKeys.v34549,
       maskMove985)]⟩,
     ⟨(blockIndex 38), (blockIndex 316), mark38, mark316, template196, [
       (EN.Certificate.SharedKeys.v31930, maskMove475), (EN.Certificate.SharedKeys.v34594,
       maskMove1001)]⟩,
     ⟨(blockIndex 38), (blockIndex 317), mark38, mark317, template196, [
       (EN.Certificate.SharedKeys.v31939, maskMove475), (EN.Certificate.SharedKeys.v34604,
       maskMove1001)]⟩,
     ⟨(blockIndex 38), (blockIndex 318), mark38, mark318, template196, [
       (EN.Certificate.SharedKeys.v31940, maskMove475), (EN.Certificate.SharedKeys.v34605,
       maskMove1001)]⟩,
     ⟨(blockIndex 38), (blockIndex 319), mark38, mark319, template196, [
       (EN.Certificate.SharedKeys.v31941, maskMove475), (EN.Certificate.SharedKeys.v34607,
       maskMove1001)]⟩,
     ⟨(blockIndex 38), (blockIndex 320), mark38, mark320, template196, [
       (EN.Certificate.SharedKeys.v31944, maskMove475), (EN.Certificate.SharedKeys.v34612,
       maskMove1001)]⟩,
     ⟨(blockIndex 38), (blockIndex 321), mark38, mark321, template196, [
       (EN.Certificate.SharedKeys.v31945, maskMove475), (EN.Certificate.SharedKeys.v34613,
       maskMove1001)]⟩,
     ⟨(blockIndex 38), (blockIndex 322), mark38, mark322, template196, [
       (EN.Certificate.SharedKeys.v31943, maskMove475), (EN.Certificate.SharedKeys.v34598,
       maskMove1003)]⟩,
     ⟨(blockIndex 38), (blockIndex 323), mark38, mark323, template196, [
       (EN.Certificate.SharedKeys.v31950, maskMove475), (EN.Certificate.SharedKeys.v34615,
       maskMove1001)]⟩,
     ⟨(blockIndex 38), (blockIndex 324), mark38, mark324, template196, [
       (EN.Certificate.SharedKeys.v31947, maskMove475), (EN.Certificate.SharedKeys.v34608,
       maskMove1001)]⟩,
     ⟨(blockIndex 38), (blockIndex 325), mark38, mark325, template196, [
       (EN.Certificate.SharedKeys.v31948, maskMove475), (EN.Certificate.SharedKeys.v34609,
       maskMove1001)]⟩,
     ⟨(blockIndex 38), (blockIndex 326), mark38, mark326, template196, [
       (EN.Certificate.SharedKeys.v31949, maskMove475), (EN.Certificate.SharedKeys.v34611,
       maskMove1001)]⟩,
     ⟨(blockIndex 38), (blockIndex 327), mark38, mark327, template197, [
       (EN.Certificate.SharedKeys.v31992, maskMove480), (EN.Certificate.SharedKeys.v34644,
       maskMove1009)]⟩,
     ⟨(blockIndex 38), (blockIndex 328), mark38, mark328, template197, [
       (EN.Certificate.SharedKeys.v32001, maskMove480), (EN.Certificate.SharedKeys.v34654,
       maskMove1009)]⟩,
     ⟨(blockIndex 38), (blockIndex 329), mark38, mark329, template197, [
       (EN.Certificate.SharedKeys.v32002, maskMove480), (EN.Certificate.SharedKeys.v34655,
       maskMove1009)]⟩,
     ⟨(blockIndex 38), (blockIndex 330), mark38, mark330, template197, [
       (EN.Certificate.SharedKeys.v32003, maskMove480), (EN.Certificate.SharedKeys.v34657,
       maskMove1009)]⟩,
     ⟨(blockIndex 38), (blockIndex 331), mark38, mark331, template197, [
       (EN.Certificate.SharedKeys.v31992, maskMove482), (EN.Certificate.SharedKeys.v34637,
       maskMove1009)]⟩,
     ⟨(blockIndex 38), (blockIndex 332), mark38, mark332, template197, [
       (EN.Certificate.SharedKeys.v32005, maskMove480), (EN.Certificate.SharedKeys.v34662,
       maskMove1009)]⟩,
     ⟨(blockIndex 38), (blockIndex 333), mark38, mark333, template197, [
       (EN.Certificate.SharedKeys.v32006, maskMove480), (EN.Certificate.SharedKeys.v34663,
       maskMove1009)]⟩,
     ⟨(blockIndex 38), (blockIndex 334), mark38, mark334, template197, [
       (EN.Certificate.SharedKeys.v32004, maskMove480), (EN.Certificate.SharedKeys.v34648,
       maskMove1011)]⟩,
     ⟨(blockIndex 38), (blockIndex 335), mark38, mark335, template197, [
       (EN.Certificate.SharedKeys.v32008, maskMove480), (EN.Certificate.SharedKeys.v34665,
       maskMove1009)]⟩,
     ⟨(blockIndex 38), (blockIndex 336), mark38, mark336, template197, [
       (EN.Certificate.SharedKeys.v32005, maskMove482), (EN.Certificate.SharedKeys.v34658,
       maskMove1009)]⟩,
     ⟨(blockIndex 38), (blockIndex 337), mark38, mark337, template197, [
       (EN.Certificate.SharedKeys.v32006, maskMove482), (EN.Certificate.SharedKeys.v34659,
       maskMove1009)]⟩,
     ⟨(blockIndex 38), (blockIndex 338), mark38, mark338, template197, [
       (EN.Certificate.SharedKeys.v32007, maskMove482), (EN.Certificate.SharedKeys.v34661,
       maskMove1009)]⟩,
     ⟨(blockIndex 40), (blockIndex 40), mark40, mark40, template177, [
       (EN.Certificate.SharedKeys.v17440, maskMove155), (EN.Certificate.SharedKeys.v24445,
       maskMove692)]⟩,
     ⟨(blockIndex 40), (blockIndex 41), mark40, mark41, template177, [
       (EN.Certificate.SharedKeys.v17435, maskMove156), (EN.Certificate.SharedKeys.v24439,
       maskMove693)]⟩,
     ⟨(blockIndex 40), (blockIndex 42), mark40, mark42, template177, [
       (EN.Certificate.SharedKeys.v17441, maskMove155), (EN.Certificate.SharedKeys.v24446,
       maskMove690)]⟩,
     ⟨(blockIndex 40), (blockIndex 44), mark40, mark44, template177, [
       (EN.Certificate.SharedKeys.v17442, maskMove156), (EN.Certificate.SharedKeys.v24446,
       maskMove693)]⟩] (by checked_rfl)

end Representatives4480

namespace Representatives4512


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0005

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 40), (blockIndex 45), mark40, mark45, template177, [
      (EN.Certificate.SharedKeys.v17443, maskMove155), (EN.Certificate.SharedKeys.v24447,
      maskMove690)]⟩,
     ⟨(blockIndex 40), (blockIndex 64), mark40, mark64, template178, [
       (EN.Certificate.SharedKeys.v18816, maskMove166), (EN.Certificate.SharedKeys.v26410,
       maskMove699)]⟩,
     ⟨(blockIndex 40), (blockIndex 65), mark40, mark65, template178, [
       (EN.Certificate.SharedKeys.v18810, maskMove166), (EN.Certificate.SharedKeys.v26397,
       maskMove699)]⟩,
     ⟨(blockIndex 40), (blockIndex 66), mark40, mark66, template178, [
       (EN.Certificate.SharedKeys.v18817, maskMove166), (EN.Certificate.SharedKeys.v26411,
       maskMove699)]⟩,
     ⟨(blockIndex 40), (blockIndex 67), mark40, mark67, template178, [
       (EN.Certificate.SharedKeys.v18818, maskMove166), (EN.Certificate.SharedKeys.v26413,
       maskMove699)]⟩,
     ⟨(blockIndex 40), (blockIndex 68), mark40, mark68, template178, [
       (EN.Certificate.SharedKeys.v18818, maskMove167), (EN.Certificate.SharedKeys.v26413,
       maskMove700)]⟩,
     ⟨(blockIndex 40), (blockIndex 69), mark40, mark69, template178, [
       (EN.Certificate.SharedKeys.v18819, maskMove167), (EN.Certificate.SharedKeys.v26412,
       maskMove700)]⟩,
     ⟨(blockIndex 40), (blockIndex 70), mark40, mark70, template179, [
       (EN.Certificate.SharedKeys.v19664, maskMove175), (EN.Certificate.SharedKeys.v27122,
       maskMove704)]⟩,
     ⟨(blockIndex 40), (blockIndex 71), mark40, mark71, template179, [
       (EN.Certificate.SharedKeys.v19674, maskMove175), (EN.Certificate.SharedKeys.v27133,
       maskMove704)]⟩,
     ⟨(blockIndex 40), (blockIndex 72), mark40, mark72, template179, [
       (EN.Certificate.SharedKeys.v19683, maskMove175), (EN.Certificate.SharedKeys.v27152,
       maskMove704)]⟩,
     ⟨(blockIndex 40), (blockIndex 73), mark40, mark73, template179, [
       (EN.Certificate.SharedKeys.v19698, maskMove175), (EN.Certificate.SharedKeys.v27160,
       maskMove704)]⟩,
     ⟨(blockIndex 40), (blockIndex 74), mark40, mark74, template179, [
       (EN.Certificate.SharedKeys.v19699, maskMove175), (EN.Certificate.SharedKeys.v27161,
       maskMove704)]⟩,
     ⟨(blockIndex 40), (blockIndex 75), mark40, mark75, template179, [
       (EN.Certificate.SharedKeys.v19700, maskMove175), (EN.Certificate.SharedKeys.v27164,
       maskMove704)]⟩,
     ⟨(blockIndex 40), (blockIndex 76), mark40, mark76, template179, [
       (EN.Certificate.SharedKeys.v19701, maskMove175), (EN.Certificate.SharedKeys.v27162,
       maskMove704)]⟩,
     ⟨(blockIndex 40), (blockIndex 77), mark40, mark77, template179, [
       (EN.Certificate.SharedKeys.v19703, maskMove175), (EN.Certificate.SharedKeys.v27166,
       maskMove704)]⟩,
     ⟨(blockIndex 40), (blockIndex 78), mark40, mark78, template179, [
       (EN.Certificate.SharedKeys.v19704, maskMove175), (EN.Certificate.SharedKeys.v27165,
       maskMove704)]⟩,
     ⟨(blockIndex 40), (blockIndex 79), mark40, mark79, template180, [
       (EN.Certificate.SharedKeys.v19848, maskMove180), (EN.Certificate.SharedKeys.v27242,
       maskMove706)]⟩,
     ⟨(blockIndex 40), (blockIndex 80), mark40, mark80, template180, [
       (EN.Certificate.SharedKeys.v19856, maskMove180), (EN.Certificate.SharedKeys.v27251,
       maskMove706)]⟩,
     ⟨(blockIndex 40), (blockIndex 81), mark40, mark81, template180, [
       (EN.Certificate.SharedKeys.v19864, maskMove180), (EN.Certificate.SharedKeys.v27261,
       maskMove707)]⟩,
     ⟨(blockIndex 40), (blockIndex 82), mark40, mark82, template180, [
       (EN.Certificate.SharedKeys.v19877, maskMove180), (EN.Certificate.SharedKeys.v27269,
       maskMove706)]⟩,
     ⟨(blockIndex 40), (blockIndex 83), mark40, mark83, template180, [
       (EN.Certificate.SharedKeys.v19864, maskMove181), (EN.Certificate.SharedKeys.v27251,
       maskMove707)]⟩,
     ⟨(blockIndex 40), (blockIndex 84), mark40, mark84, template180, [
       (EN.Certificate.SharedKeys.v19878, maskMove180), (EN.Certificate.SharedKeys.v27270,
       maskMove706)]⟩,
     ⟨(blockIndex 40), (blockIndex 85), mark40, mark85, template180, [
       (EN.Certificate.SharedKeys.v19879, maskMove180), (EN.Certificate.SharedKeys.v27271,
       maskMove707)]⟩,
     ⟨(blockIndex 40), (blockIndex 86), mark40, mark86, template180, [
       (EN.Certificate.SharedKeys.v19879, maskMove181), (EN.Certificate.SharedKeys.v27270,
       maskMove707)]⟩,
     ⟨(blockIndex 40), (blockIndex 87), mark40, mark87, template180, [
       (EN.Certificate.SharedKeys.v19881, maskMove180), (EN.Certificate.SharedKeys.v27273,
       maskMove706)]⟩,
     ⟨(blockIndex 40), (blockIndex 88), mark40, mark88, template180, [
       (EN.Certificate.SharedKeys.v19881, maskMove181), (EN.Certificate.SharedKeys.v27272,
       maskMove706)]⟩,
     ⟨(blockIndex 40), (blockIndex 132), mark40, mark132, template181, [
       (EN.Certificate.SharedKeys.v22846, maskMove226), (EN.Certificate.SharedKeys.v30662,
       maskMove746)]⟩,
     ⟨(blockIndex 40), (blockIndex 133), mark40, mark133, template181, [
       (EN.Certificate.SharedKeys.v22854, maskMove226), (EN.Certificate.SharedKeys.v30671,
       maskMove746)]⟩,
     ⟨(blockIndex 40), (blockIndex 135), mark40, mark135, template181, [
       (EN.Certificate.SharedKeys.v22867, maskMove226), (EN.Certificate.SharedKeys.v30686,
       maskMove746)]⟩,
     ⟨(blockIndex 40), (blockIndex 136), mark40, mark136, template181, [
       (EN.Certificate.SharedKeys.v22868, maskMove226), (EN.Certificate.SharedKeys.v30687,
       maskMove746)]⟩,
     ⟨(blockIndex 40), (blockIndex 138), mark40, mark138, template181, [
       (EN.Certificate.SharedKeys.v22870, maskMove226), (EN.Certificate.SharedKeys.v30691,
       maskMove746)]⟩,
     ⟨(blockIndex 40), (blockIndex 139), mark40, mark139, template181, [
       (EN.Certificate.SharedKeys.v22871, maskMove226), (EN.Certificate.SharedKeys.v30689,
       maskMove746)]⟩] (by checked_rfl)

end Representatives4512

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives4544


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0005

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 40), (blockIndex 141), mark40, mark141, template182, [
      (EN.Certificate.SharedKeys.v23122, maskMove230), (EN.Certificate.SharedKeys.v30714,
      maskMove751)]⟩,
     ⟨(blockIndex 40), (blockIndex 142), mark40, mark142, template182, [
       (EN.Certificate.SharedKeys.v23131, maskMove230), (EN.Certificate.SharedKeys.v30723,
       maskMove751)]⟩,
     ⟨(blockIndex 40), (blockIndex 144), mark40, mark144, template182, [
       (EN.Certificate.SharedKeys.v23151, maskMove230), (EN.Certificate.SharedKeys.v30733,
       maskMove751)]⟩,
     ⟨(blockIndex 40), (blockIndex 145), mark40, mark145, template182, [
       (EN.Certificate.SharedKeys.v23140, maskMove230), (EN.Certificate.SharedKeys.v30714,
       maskMove753)]⟩,
     ⟨(blockIndex 40), (blockIndex 146), mark40, mark146, template182, [
       (EN.Certificate.SharedKeys.v23152, maskMove230), (EN.Certificate.SharedKeys.v30734,
       maskMove751)]⟩,
     ⟨(blockIndex 40), (blockIndex 148), mark40, mark148, template182, [
       (EN.Certificate.SharedKeys.v23154, maskMove230), (EN.Certificate.SharedKeys.v30736,
       maskMove751)]⟩,
     ⟨(blockIndex 40), (blockIndex 149), mark40, mark149, template182, [
       (EN.Certificate.SharedKeys.v23155, maskMove230), (EN.Certificate.SharedKeys.v30734,
       maskMove753)]⟩,
     ⟨(blockIndex 40), (blockIndex 151), mark40, mark151, template183, [
       (EN.Certificate.SharedKeys.v23373, maskMove245), (EN.Certificate.SharedKeys.v31188,
       maskMove760)]⟩,
     ⟨(blockIndex 40), (blockIndex 152), mark40, mark152, template183, [
       (EN.Certificate.SharedKeys.v23382, maskMove245), (EN.Certificate.SharedKeys.v31198,
       maskMove760)]⟩,
     ⟨(blockIndex 40), (blockIndex 154), mark40, mark154, template183, [
       (EN.Certificate.SharedKeys.v23397, maskMove245), (EN.Certificate.SharedKeys.v31215,
       maskMove760)]⟩,
     ⟨(blockIndex 40), (blockIndex 155), mark40, mark155, template183, [
       (EN.Certificate.SharedKeys.v23398, maskMove245), (EN.Certificate.SharedKeys.v31217,
       maskMove760)]⟩,
     ⟨(blockIndex 40), (blockIndex 157), mark40, mark157, template183, [
       (EN.Certificate.SharedKeys.v23399, maskMove245), (EN.Certificate.SharedKeys.v31216,
       maskMove760)]⟩,
     ⟨(blockIndex 40), (blockIndex 158), mark40, mark158, template183, [
       (EN.Certificate.SharedKeys.v23401, maskMove245), (EN.Certificate.SharedKeys.v31221,
       maskMove760)]⟩,
     ⟨(blockIndex 40), (blockIndex 159), mark40, mark159, template183, [
       (EN.Certificate.SharedKeys.v23402, maskMove245), (EN.Certificate.SharedKeys.v31219,
       maskMove760)]⟩,
     ⟨(blockIndex 40), (blockIndex 161), mark40, mark161, template184, [
       (EN.Certificate.SharedKeys.v23451, maskMove254), (EN.Certificate.SharedKeys.v31250,
       maskMove765)]⟩,
     ⟨(blockIndex 40), (blockIndex 162), mark40, mark162, template184, [
       (EN.Certificate.SharedKeys.v23458, maskMove254), (EN.Certificate.SharedKeys.v31260,
       maskMove765)]⟩,
     ⟨(blockIndex 40), (blockIndex 164), mark40, mark164, template184, [
       (EN.Certificate.SharedKeys.v23469, maskMove254), (EN.Certificate.SharedKeys.v31272,
       maskMove765)]⟩,
     ⟨(blockIndex 40), (blockIndex 165), mark40, mark165, template184, [
       (EN.Certificate.SharedKeys.v23458, maskMove257), (EN.Certificate.SharedKeys.v31250,
       maskMove767)]⟩,
     ⟨(blockIndex 40), (blockIndex 166), mark40, mark166, template184, [
       (EN.Certificate.SharedKeys.v23470, maskMove254), (EN.Certificate.SharedKeys.v31274,
       maskMove765)]⟩,
     ⟨(blockIndex 40), (blockIndex 168), mark40, mark168, template184, [
       (EN.Certificate.SharedKeys.v23470, maskMove257), (EN.Certificate.SharedKeys.v31273,
       maskMove765)]⟩,
     ⟨(blockIndex 40), (blockIndex 169), mark40, mark169, template184, [
       (EN.Certificate.SharedKeys.v23472, maskMove254), (EN.Certificate.SharedKeys.v31276,
       maskMove765)]⟩,
     ⟨(blockIndex 40), (blockIndex 170), mark40, mark170, template184, [
       (EN.Certificate.SharedKeys.v23472, maskMove255), (EN.Certificate.SharedKeys.v31274,
       maskMove767)]⟩,
     ⟨(blockIndex 40), (blockIndex 172), mark40, mark172, template185, [
       (EN.Certificate.SharedKeys.v06831, maskMove21)]⟩,
     ⟨(blockIndex 40), (blockIndex 173), mark40, mark173, template186, [
       (EN.Certificate.SharedKeys.v25087, maskMove291), (EN.Certificate.SharedKeys.v32421,
       maskMove826)]⟩,
     ⟨(blockIndex 40), (blockIndex 174), mark40, mark174, template185, [
       (EN.Certificate.SharedKeys.v06876, maskMove21)]⟩,
     ⟨(blockIndex 40), (blockIndex 175), mark40, mark175, template186, [
       (EN.Certificate.SharedKeys.v25095, maskMove291), (EN.Certificate.SharedKeys.v32430,
       maskMove826)]⟩,
     ⟨(blockIndex 40), (blockIndex 178), mark40, mark178, template185, [
       (EN.Certificate.SharedKeys.v06942, maskMove21)]⟩,
     ⟨(blockIndex 40), (blockIndex 179), mark40, mark179, template186, [
       (EN.Certificate.SharedKeys.v25094, maskMove291), (EN.Certificate.SharedKeys.v32444,
       maskMove826)]⟩,
     ⟨(blockIndex 40), (blockIndex 180), mark40, mark180, template185, [
       (EN.Certificate.SharedKeys.v06948, maskMove21)]⟩,
     ⟨(blockIndex 40), (blockIndex 181), mark40, mark181, template186, [
       (EN.Certificate.SharedKeys.v25097, maskMove291), (EN.Certificate.SharedKeys.v32447,
       maskMove826)]⟩,
     ⟨(blockIndex 40), (blockIndex 184), mark40, mark184, template185, [
       (EN.Certificate.SharedKeys.v06961, maskMove21)]⟩,
     ⟨(blockIndex 40), (blockIndex 185), mark40, mark185, template186, [
       (EN.Certificate.SharedKeys.v25100, maskMove291), (EN.Certificate.SharedKeys.v32449,
       maskMove826)]⟩] (by checked_rfl)

end Representatives4544

namespace Representatives4576


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0005

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 40), (blockIndex 186), mark40, mark186, template186, [
      (EN.Certificate.SharedKeys.v25099, maskMove291), (EN.Certificate.SharedKeys.v32446,
      maskMove826)]⟩,
     ⟨(blockIndex 40), (blockIndex 187), mark40, mark187, template187, [
       (EN.Certificate.SharedKeys.v25271, maskMove296), (EN.Certificate.SharedKeys.v32479,
       maskMove830)]⟩,
     ⟨(blockIndex 40), (blockIndex 188), mark40, mark188, template187, [
       (EN.Certificate.SharedKeys.v25279, maskMove296), (EN.Certificate.SharedKeys.v32488,
       maskMove830)]⟩,
     ⟨(blockIndex 40), (blockIndex 190), mark40, mark190, template187, [
       (EN.Certificate.SharedKeys.v25278, maskMove296), (EN.Certificate.SharedKeys.v32502,
       maskMove830)]⟩,
     ⟨(blockIndex 40), (blockIndex 191), mark40, mark191, template187, [
       (EN.Certificate.SharedKeys.v25280, maskMove296), (EN.Certificate.SharedKeys.v32470,
       maskMove830)]⟩,
     ⟨(blockIndex 40), (blockIndex 192), mark40, mark192, template187, [
       (EN.Certificate.SharedKeys.v25282, maskMove296), (EN.Certificate.SharedKeys.v32505,
       maskMove830)]⟩,
     ⟨(blockIndex 40), (blockIndex 194), mark40, mark194, template187, [
       (EN.Certificate.SharedKeys.v25285, maskMove296), (EN.Certificate.SharedKeys.v32507,
       maskMove830)]⟩,
     ⟨(blockIndex 40), (blockIndex 195), mark40, mark195, template187, [
       (EN.Certificate.SharedKeys.v25284, maskMove296), (EN.Certificate.SharedKeys.v32504,
       maskMove830)]⟩,
     ⟨(blockIndex 40), (blockIndex 196), mark40, mark196, template188, [
       (EN.Certificate.SharedKeys.v25453, maskMove305), (EN.Certificate.SharedKeys.v32961,
       maskMove840)]⟩,
     ⟨(blockIndex 40), (blockIndex 197), mark40, mark197, template188, [
       (EN.Certificate.SharedKeys.v25459, maskMove305), (EN.Certificate.SharedKeys.v32971,
       maskMove840)]⟩,
     ⟨(blockIndex 40), (blockIndex 199), mark40, mark199, template188, [
       (EN.Certificate.SharedKeys.v25467, maskMove305), (EN.Certificate.SharedKeys.v32987,
       maskMove840)]⟩,
     ⟨(blockIndex 40), (blockIndex 200), mark40, mark200, template188, [
       (EN.Certificate.SharedKeys.v25461, maskMove307), (EN.Certificate.SharedKeys.v32991,
       maskMove840)]⟩,
     ⟨(blockIndex 40), (blockIndex 202), mark40, mark202, template188, [
       (EN.Certificate.SharedKeys.v25469, maskMove305), (EN.Certificate.SharedKeys.v32988,
       maskMove840)]⟩,
     ⟨(blockIndex 40), (blockIndex 203), mark40, mark203, template188, [
       (EN.Certificate.SharedKeys.v25472, maskMove305), (EN.Certificate.SharedKeys.v32993,
       maskMove840)]⟩,
     ⟨(blockIndex 40), (blockIndex 204), mark40, mark204, template188, [
       (EN.Certificate.SharedKeys.v25471, maskMove305), (EN.Certificate.SharedKeys.v32990,
       maskMove840)]⟩,
     ⟨(blockIndex 40), (blockIndex 205), mark40, mark205, template189, [
       (EN.Certificate.SharedKeys.v25531, maskMove310), (EN.Certificate.SharedKeys.v33030,
       maskMove845)]⟩,
     ⟨(blockIndex 40), (blockIndex 206), mark40, mark206, template189, [
       (EN.Certificate.SharedKeys.v25549, maskMove310), (EN.Certificate.SharedKeys.v33040,
       maskMove845)]⟩,
     ⟨(blockIndex 40), (blockIndex 208), mark40, mark208, template189, [
       (EN.Certificate.SharedKeys.v25557, maskMove310), (EN.Certificate.SharedKeys.v33056,
       maskMove845)]⟩,
     ⟨(blockIndex 40), (blockIndex 209), mark40, mark209, template189, [
       (EN.Certificate.SharedKeys.v25540, maskMove310), (EN.Certificate.SharedKeys.v33020,
       maskMove845)]⟩,
     ⟨(blockIndex 40), (blockIndex 210), mark40, mark210, template189, [
       (EN.Certificate.SharedKeys.v25560, maskMove310), (EN.Certificate.SharedKeys.v33060,
       maskMove845)]⟩,
     ⟨(blockIndex 40), (blockIndex 212), mark40, mark212, template189, [
       (EN.Certificate.SharedKeys.v25559, maskMove310), (EN.Certificate.SharedKeys.v33057,
       maskMove845)]⟩,
     ⟨(blockIndex 40), (blockIndex 213), mark40, mark213, template189, [
       (EN.Certificate.SharedKeys.v25563, maskMove310), (EN.Certificate.SharedKeys.v33062,
       maskMove845)]⟩,
     ⟨(blockIndex 40), (blockIndex 214), mark40, mark214, template189, [
       (EN.Certificate.SharedKeys.v25562, maskMove310), (EN.Certificate.SharedKeys.v33059,
       maskMove845)]⟩,
     ⟨(blockIndex 40), (blockIndex 215), mark40, mark215, template190, [
       (EN.Certificate.SharedKeys.v28712, maskMove339), (EN.Certificate.SharedKeys.v33666,
       maskMove863)]⟩,
     ⟨(blockIndex 40), (blockIndex 216), mark40, mark216, template190, [
       (EN.Certificate.SharedKeys.v28722, maskMove339), (EN.Certificate.SharedKeys.v33677,
       maskMove863)]⟩,
     ⟨(blockIndex 40), (blockIndex 217), mark40, mark217, template190, [
       (EN.Certificate.SharedKeys.v28731, maskMove339), (EN.Certificate.SharedKeys.v33687,
       maskMove863)]⟩,
     ⟨(blockIndex 40), (blockIndex 218), mark40, mark218, template190, [
       (EN.Certificate.SharedKeys.v28739, maskMove339), (EN.Certificate.SharedKeys.v33704,
       maskMove863)]⟩,
     ⟨(blockIndex 40), (blockIndex 219), mark40, mark219, template190, [
       (EN.Certificate.SharedKeys.v28741, maskMove339), (EN.Certificate.SharedKeys.v33708,
       maskMove863)]⟩,
     ⟨(blockIndex 40), (blockIndex 220), mark40, mark220, template190, [
       (EN.Certificate.SharedKeys.v28742, maskMove339), (EN.Certificate.SharedKeys.v33709,
       maskMove863)]⟩,
     ⟨(blockIndex 40), (blockIndex 221), mark40, mark221, template190, [
       (EN.Certificate.SharedKeys.v28746, maskMove339), (EN.Certificate.SharedKeys.v33711,
       maskMove863)]⟩,
     ⟨(blockIndex 40), (blockIndex 222), mark40, mark222, template190, [
       (EN.Certificate.SharedKeys.v28744, maskMove339), (EN.Certificate.SharedKeys.v33705,
       maskMove863)]⟩,
     ⟨(blockIndex 40), (blockIndex 223), mark40, mark223, template190, [
       (EN.Certificate.SharedKeys.v28745, maskMove339), (EN.Certificate.SharedKeys.v33707,
       maskMove863)]⟩] (by checked_rfl)

end Representatives4576

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives4608


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0005

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0006

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 40), (blockIndex 224), mark40, mark224, template191, [
      (EN.Certificate.SharedKeys.v28845, maskMove341), (EN.Certificate.SharedKeys.v33757,
      maskMove865)]⟩,
     ⟨(blockIndex 40), (blockIndex 225), mark40, mark225, template191, [
       (EN.Certificate.SharedKeys.v28866, maskMove341), (EN.Certificate.SharedKeys.v33768,
       maskMove865)]⟩,
     ⟨(blockIndex 40), (blockIndex 226), mark40, mark226, template191, [
       (EN.Certificate.SharedKeys.v28875, maskMove341), (EN.Certificate.SharedKeys.v33778,
       maskMove865)]⟩,
     ⟨(blockIndex 40), (blockIndex 227), mark40, mark227, template191, [
       (EN.Certificate.SharedKeys.v28883, maskMove341), (EN.Certificate.SharedKeys.v33795,
       maskMove865)]⟩,
     ⟨(blockIndex 40), (blockIndex 228), mark40, mark228, template191, [
       (EN.Certificate.SharedKeys.v28856, maskMove341), (EN.Certificate.SharedKeys.v33745,
       maskMove865)]⟩,
     ⟨(blockIndex 40), (blockIndex 229), mark40, mark229, template191, [
       (EN.Certificate.SharedKeys.v28885, maskMove341), (EN.Certificate.SharedKeys.v33799,
       maskMove865)]⟩,
     ⟨(blockIndex 40), (blockIndex 230), mark40, mark230, template191, [
       (EN.Certificate.SharedKeys.v28886, maskMove341), (EN.Certificate.SharedKeys.v33800,
       maskMove865)]⟩,
     ⟨(blockIndex 40), (blockIndex 231), mark40, mark231, template191, [
       (EN.Certificate.SharedKeys.v28890, maskMove341), (EN.Certificate.SharedKeys.v33802,
       maskMove865)]⟩,
     ⟨(blockIndex 40), (blockIndex 232), mark40, mark232, template191, [
       (EN.Certificate.SharedKeys.v28888, maskMove341), (EN.Certificate.SharedKeys.v33796,
       maskMove865)]⟩,
     ⟨(blockIndex 40), (blockIndex 233), mark40, mark233, template191, [
       (EN.Certificate.SharedKeys.v28889, maskMove341), (EN.Certificate.SharedKeys.v33798,
       maskMove865)]⟩,
     ⟨(blockIndex 40), (blockIndex 234), mark40, mark234, template192, [
       (EN.Certificate.SharedKeys.v29416, maskMove345), (EN.Certificate.SharedKeys.v34199,
       maskMove871)]⟩,
     ⟨(blockIndex 40), (blockIndex 235), mark40, mark235, template192, [
       (EN.Certificate.SharedKeys.v29427, maskMove345), (EN.Certificate.SharedKeys.v34211,
       maskMove871)]⟩,
     ⟨(blockIndex 40), (blockIndex 236), mark40, mark236, template192, [
       (EN.Certificate.SharedKeys.v29437, maskMove345), (EN.Certificate.SharedKeys.v34222,
       maskMove871)]⟩,
     ⟨(blockIndex 40), (blockIndex 237), mark40, mark237, template192, [
       (EN.Certificate.SharedKeys.v29446, maskMove345), (EN.Certificate.SharedKeys.v34241,
       maskMove871)]⟩,
     ⟨(blockIndex 40), (blockIndex 238), mark40, mark238, template192, [
       (EN.Certificate.SharedKeys.v29449, maskMove345), (EN.Certificate.SharedKeys.v34246,
       maskMove871)]⟩,
     ⟨(blockIndex 40), (blockIndex 239), mark40, mark239, template192, [
       (EN.Certificate.SharedKeys.v29450, maskMove345), (EN.Certificate.SharedKeys.v34247,
       maskMove871)]⟩,
     ⟨(blockIndex 40), (blockIndex 240), mark40, mark240, template192, [
       (EN.Certificate.SharedKeys.v29448, maskMove345), (EN.Certificate.SharedKeys.v34242,
       maskMove871)]⟩,
     ⟨(blockIndex 40), (blockIndex 241), mark40, mark241, template192, [
       (EN.Certificate.SharedKeys.v29454, maskMove345), (EN.Certificate.SharedKeys.v34249,
       maskMove871)]⟩,
     ⟨(blockIndex 40), (blockIndex 242), mark40, mark242, template192, [
       (EN.Certificate.SharedKeys.v29452, maskMove345), (EN.Certificate.SharedKeys.v34243,
       maskMove871)]⟩,
     ⟨(blockIndex 40), (blockIndex 243), mark40, mark243, template192, [
       (EN.Certificate.SharedKeys.v29453, maskMove345), (EN.Certificate.SharedKeys.v34245,
       maskMove871)]⟩,
     ⟨(blockIndex 40), (blockIndex 244), mark40, mark244, template193, [
       (EN.Certificate.SharedKeys.v29573, maskMove347), (EN.Certificate.SharedKeys.v34304,
       maskMove874)]⟩,
     ⟨(blockIndex 40), (blockIndex 245), mark40, mark245, template193, [
       (EN.Certificate.SharedKeys.v29596, maskMove347), (EN.Certificate.SharedKeys.v34316,
       maskMove874)]⟩,
     ⟨(blockIndex 40), (blockIndex 246), mark40, mark246, template193, [
       (EN.Certificate.SharedKeys.v29606, maskMove347), (EN.Certificate.SharedKeys.v34327,
       maskMove874)]⟩,
     ⟨(blockIndex 40), (blockIndex 247), mark40, mark247, template193, [
       (EN.Certificate.SharedKeys.v29615, maskMove347), (EN.Certificate.SharedKeys.v34346,
       maskMove874)]⟩,
     ⟨(blockIndex 40), (blockIndex 248), mark40, mark248, template193, [
       (EN.Certificate.SharedKeys.v29585, maskMove347), (EN.Certificate.SharedKeys.v34291,
       maskMove874)]⟩,
     ⟨(blockIndex 40), (blockIndex 249), mark40, mark249, template193, [
       (EN.Certificate.SharedKeys.v29618, maskMove347), (EN.Certificate.SharedKeys.v34351,
       maskMove874)]⟩,
     ⟨(blockIndex 40), (blockIndex 250), mark40, mark250, template193, [
       (EN.Certificate.SharedKeys.v29619, maskMove347), (EN.Certificate.SharedKeys.v34352,
       maskMove874)]⟩,
     ⟨(blockIndex 40), (blockIndex 251), mark40, mark251, template193, [
       (EN.Certificate.SharedKeys.v29617, maskMove347), (EN.Certificate.SharedKeys.v34347,
       maskMove874)]⟩,
     ⟨(blockIndex 40), (blockIndex 252), mark40, mark252, template193, [
       (EN.Certificate.SharedKeys.v29623, maskMove347), (EN.Certificate.SharedKeys.v34354,
       maskMove874)]⟩,
     ⟨(blockIndex 40), (blockIndex 253), mark40, mark253, template193, [
       (EN.Certificate.SharedKeys.v29621, maskMove347), (EN.Certificate.SharedKeys.v34348,
       maskMove874)]⟩,
     ⟨(blockIndex 40), (blockIndex 254), mark40, mark254, template193, [
       (EN.Certificate.SharedKeys.v29622, maskMove347), (EN.Certificate.SharedKeys.v34350,
       maskMove874)]⟩,
     ⟨(blockIndex 40), (blockIndex 295), mark40, mark295, template194, [
       (EN.Certificate.SharedKeys.v31543, maskMove461), (EN.Certificate.SharedKeys.v34463,
       maskMove981)]⟩] (by checked_rfl)

end Representatives4608

namespace Representatives4640


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part014

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0005

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0006

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 40), (blockIndex 296), mark40, mark296, template194, [
      (EN.Certificate.SharedKeys.v31552, maskMove461), (EN.Certificate.SharedKeys.v34473,
      maskMove981)]⟩,
     ⟨(blockIndex 40), (blockIndex 298), mark40, mark298, template194, [
       (EN.Certificate.SharedKeys.v31561, maskMove461), (EN.Certificate.SharedKeys.v34490,
       maskMove981)]⟩,
     ⟨(blockIndex 40), (blockIndex 299), mark40, mark299, template194, [
       (EN.Certificate.SharedKeys.v31563, maskMove461), (EN.Certificate.SharedKeys.v34494,
       maskMove981)]⟩,
     ⟨(blockIndex 40), (blockIndex 301), mark40, mark301, template194, [
       (EN.Certificate.SharedKeys.v31567, maskMove461), (EN.Certificate.SharedKeys.v34496,
       maskMove981)]⟩,
     ⟨(blockIndex 40), (blockIndex 302), mark40, mark302, template194, [
       (EN.Certificate.SharedKeys.v31565, maskMove461), (EN.Certificate.SharedKeys.v34491,
       maskMove981)]⟩,
     ⟨(blockIndex 40), (blockIndex 304), mark40, mark304, template194, [
       (EN.Certificate.SharedKeys.v31566, maskMove461), (EN.Certificate.SharedKeys.v34493,
       maskMove981)]⟩,
     ⟨(blockIndex 40), (blockIndex 305), mark40, mark305, template195, [
       (EN.Certificate.SharedKeys.v31595, maskMove465), (EN.Certificate.SharedKeys.v34535,
       maskMove985)]⟩,
     ⟨(blockIndex 40), (blockIndex 306), mark40, mark306, template195, [
       (EN.Certificate.SharedKeys.v31604, maskMove465), (EN.Certificate.SharedKeys.v34545,
       maskMove985)]⟩,
     ⟨(blockIndex 40), (blockIndex 308), mark40, mark308, template195, [
       (EN.Certificate.SharedKeys.v31609, maskMove465), (EN.Certificate.SharedKeys.v34562,
       maskMove985)]⟩,
     ⟨(blockIndex 40), (blockIndex 309), mark40, mark309, template195, [
       (EN.Certificate.SharedKeys.v31596, maskMove467), (EN.Certificate.SharedKeys.v34525,
       maskMove985)]⟩,
     ⟨(blockIndex 40), (blockIndex 310), mark40, mark310, template195, [
       (EN.Certificate.SharedKeys.v31611, maskMove465), (EN.Certificate.SharedKeys.v34566,
       maskMove985)]⟩,
     ⟨(blockIndex 40), (blockIndex 312), mark40, mark312, template195, [
       (EN.Certificate.SharedKeys.v31615, maskMove465), (EN.Certificate.SharedKeys.v34568,
       maskMove985)]⟩,
     ⟨(blockIndex 40), (blockIndex 313), mark40, mark313, template195, [
       (EN.Certificate.SharedKeys.v31613, maskMove465), (EN.Certificate.SharedKeys.v34563,
       maskMove985)]⟩,
     ⟨(blockIndex 40), (blockIndex 315), mark40, mark315, template195, [
       (EN.Certificate.SharedKeys.v31614, maskMove465), (EN.Certificate.SharedKeys.v34565,
       maskMove985)]⟩,
     ⟨(blockIndex 40), (blockIndex 316), mark40, mark316, template196, [
       (EN.Certificate.SharedKeys.v31931, maskMove475), (EN.Certificate.SharedKeys.v34596,
       maskMove1001)]⟩,
     ⟨(blockIndex 40), (blockIndex 317), mark40, mark317, template196, [
       (EN.Certificate.SharedKeys.v31941, maskMove475), (EN.Certificate.SharedKeys.v34607,
       maskMove1001)]⟩,
     ⟨(blockIndex 40), (blockIndex 319), mark40, mark319, template196, [
       (EN.Certificate.SharedKeys.v31951, maskMove475), (EN.Certificate.SharedKeys.v34623,
       maskMove1001)]⟩,
     ⟨(blockIndex 40), (blockIndex 320), mark40, mark320, template196, [
       (EN.Certificate.SharedKeys.v31954, maskMove475), (EN.Certificate.SharedKeys.v34625,
       maskMove1001)]⟩,
     ⟨(blockIndex 40), (blockIndex 322), mark40, mark322, template196, [
       (EN.Certificate.SharedKeys.v31953, maskMove475), (EN.Certificate.SharedKeys.v34600,
       maskMove1003)]⟩,
     ⟨(blockIndex 40), (blockIndex 323), mark40, mark323, template196, [
       (EN.Certificate.SharedKeys.v31958, maskMove475), (EN.Certificate.SharedKeys.v34627,
       maskMove1001)]⟩,
     ⟨(blockIndex 40), (blockIndex 324), mark40, mark324, template196, [
       (EN.Certificate.SharedKeys.v31956, maskMove475), (EN.Certificate.SharedKeys.v34611,
       maskMove1003)]⟩,
     ⟨(blockIndex 40), (blockIndex 326), mark40, mark326, template196, [
       (EN.Certificate.SharedKeys.v31957, maskMove475), (EN.Certificate.SharedKeys.v34624,
       maskMove1001)]⟩,
     ⟨(blockIndex 40), (blockIndex 327), mark40, mark327, template197, [
       (EN.Certificate.SharedKeys.v31993, maskMove480), (EN.Certificate.SharedKeys.v34646,
       maskMove1009)]⟩,
     ⟨(blockIndex 40), (blockIndex 328), mark40, mark328, template197, [
       (EN.Certificate.SharedKeys.v32003, maskMove480), (EN.Certificate.SharedKeys.v34657,
       maskMove1009)]⟩,
     ⟨(blockIndex 40), (blockIndex 330), mark40, mark330, template197, [
       (EN.Certificate.SharedKeys.v32009, maskMove480), (EN.Certificate.SharedKeys.v34673,
       maskMove1009)]⟩,
     ⟨(blockIndex 40), (blockIndex 331), mark40, mark331, template197, [
       (EN.Certificate.SharedKeys.v31994, maskMove482), (EN.Certificate.SharedKeys.v34639,
       maskMove1009)]⟩,
     ⟨(blockIndex 40), (blockIndex 332), mark40, mark332, template197, [
       (EN.Certificate.SharedKeys.v32012, maskMove480), (EN.Certificate.SharedKeys.v34675,
       maskMove1009)]⟩,
     ⟨(blockIndex 40), (blockIndex 334), mark40, mark334, template197, [
       (EN.Certificate.SharedKeys.v32011, maskMove480), (EN.Certificate.SharedKeys.v34650,
       maskMove1011)]⟩,
     ⟨(blockIndex 40), (blockIndex 335), mark40, mark335, template197, [
       (EN.Certificate.SharedKeys.v32016, maskMove480), (EN.Certificate.SharedKeys.v34677,
       maskMove1009)]⟩,
     ⟨(blockIndex 40), (blockIndex 336), mark40, mark336, template197, [
       (EN.Certificate.SharedKeys.v32014, maskMove480), (EN.Certificate.SharedKeys.v34661,
       maskMove1011)]⟩,
     ⟨(blockIndex 40), (blockIndex 338), mark40, mark338, template197, [
       (EN.Certificate.SharedKeys.v32015, maskMove480), (EN.Certificate.SharedKeys.v34674,
       maskMove1009)]⟩,
     ⟨(blockIndex 41), (blockIndex 41), mark41, mark41, template177, [
       (EN.Certificate.SharedKeys.v17434, maskMove155), (EN.Certificate.SharedKeys.v24438,
       maskMove692)]⟩] (by checked_rfl)

end Representatives4640

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives4672


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0005

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 41), (blockIndex 42), mark41, mark42, template177, [
      (EN.Certificate.SharedKeys.v17436, maskMove155), (EN.Certificate.SharedKeys.v24441,
      maskMove692)]⟩,
     ⟨(blockIndex 41), (blockIndex 44), mark41, mark44, template177, [
       (EN.Certificate.SharedKeys.v17438, maskMove155), (EN.Certificate.SharedKeys.v24442,
       maskMove692)]⟩,
     ⟨(blockIndex 41), (blockIndex 45), mark41, mark45, template177, [
       (EN.Certificate.SharedKeys.v17439, maskMove155), (EN.Certificate.SharedKeys.v24444,
       maskMove692)]⟩,
     ⟨(blockIndex 41), (blockIndex 65), mark41, mark65, template178, [
       (EN.Certificate.SharedKeys.v18809, maskMove166), (EN.Certificate.SharedKeys.v26395,
       maskMove699)]⟩,
     ⟨(blockIndex 41), (blockIndex 66), mark41, mark66, template178, [
       (EN.Certificate.SharedKeys.v18811, maskMove167), (EN.Certificate.SharedKeys.v26398,
       maskMove700)]⟩,
     ⟨(blockIndex 41), (blockIndex 67), mark41, mark67, template178, [
       (EN.Certificate.SharedKeys.v18814, maskMove167), (EN.Certificate.SharedKeys.v26402,
       maskMove700)]⟩,
     ⟨(blockIndex 41), (blockIndex 68), mark41, mark68, template178, [
       (EN.Certificate.SharedKeys.v18812, maskMove167), (EN.Certificate.SharedKeys.v26400,
       maskMove700)]⟩,
     ⟨(blockIndex 41), (blockIndex 69), mark41, mark69, template178, [
       (EN.Certificate.SharedKeys.v18813, maskMove167), (EN.Certificate.SharedKeys.v26399,
       maskMove700)]⟩,
     ⟨(blockIndex 41), (blockIndex 70), mark41, mark70, template179, [
       (EN.Certificate.SharedKeys.v19663, maskMove175), (EN.Certificate.SharedKeys.v27120,
       maskMove704)]⟩,
     ⟨(blockIndex 41), (blockIndex 71), mark41, mark71, template179, [
       (EN.Certificate.SharedKeys.v19673, maskMove175), (EN.Certificate.SharedKeys.v27131,
       maskMove704)]⟩,
     ⟨(blockIndex 41), (blockIndex 72), mark41, mark72, template179, [
       (EN.Certificate.SharedKeys.v19682, maskMove175), (EN.Certificate.SharedKeys.v27142,
       maskMove704)]⟩,
     ⟨(blockIndex 41), (blockIndex 73), mark41, mark73, template179, [
       (EN.Certificate.SharedKeys.v19691, maskMove175), (EN.Certificate.SharedKeys.v27143,
       maskMove704)]⟩,
     ⟨(blockIndex 41), (blockIndex 74), mark41, mark74, template179, [
       (EN.Certificate.SharedKeys.v19692, maskMove175), (EN.Certificate.SharedKeys.v27144,
       maskMove704)]⟩,
     ⟨(blockIndex 41), (blockIndex 75), mark41, mark75, template179, [
       (EN.Certificate.SharedKeys.v19693, maskMove175), (EN.Certificate.SharedKeys.v27147,
       maskMove704)]⟩,
     ⟨(blockIndex 41), (blockIndex 76), mark41, mark76, template179, [
       (EN.Certificate.SharedKeys.v19694, maskMove175), (EN.Certificate.SharedKeys.v27145,
       maskMove704)]⟩,
     ⟨(blockIndex 41), (blockIndex 77), mark41, mark77, template179, [
       (EN.Certificate.SharedKeys.v19696, maskMove175), (EN.Certificate.SharedKeys.v27149,
       maskMove704)]⟩,
     ⟨(blockIndex 41), (blockIndex 78), mark41, mark78, template179, [
       (EN.Certificate.SharedKeys.v19697, maskMove175), (EN.Certificate.SharedKeys.v27148,
       maskMove704)]⟩,
     ⟨(blockIndex 41), (blockIndex 79), mark41, mark79, template180, [
       (EN.Certificate.SharedKeys.v19847, maskMove180), (EN.Certificate.SharedKeys.v27241,
       maskMove706)]⟩,
     ⟨(blockIndex 41), (blockIndex 80), mark41, mark80, template180, [
       (EN.Certificate.SharedKeys.v19855, maskMove180), (EN.Certificate.SharedKeys.v27249,
       maskMove706)]⟩,
     ⟨(blockIndex 41), (blockIndex 81), mark41, mark81, template180, [
       (EN.Certificate.SharedKeys.v19863, maskMove180), (EN.Certificate.SharedKeys.v27260,
       maskMove706)]⟩,
     ⟨(blockIndex 41), (blockIndex 82), mark41, mark82, template180, [
       (EN.Certificate.SharedKeys.v19872, maskMove180), (EN.Certificate.SharedKeys.v27261,
       maskMove706)]⟩,
     ⟨(blockIndex 41), (blockIndex 83), mark41, mark83, template180, [
       (EN.Certificate.SharedKeys.v19863, maskMove181), (EN.Certificate.SharedKeys.v27250,
       maskMove707)]⟩,
     ⟨(blockIndex 41), (blockIndex 84), mark41, mark84, template180, [
       (EN.Certificate.SharedKeys.v19873, maskMove180), (EN.Certificate.SharedKeys.v27262,
       maskMove706)]⟩,
     ⟨(blockIndex 41), (blockIndex 85), mark41, mark85, template180, [
       (EN.Certificate.SharedKeys.v19874, maskMove180), (EN.Certificate.SharedKeys.v27265,
       maskMove706)]⟩,
     ⟨(blockIndex 41), (blockIndex 86), mark41, mark86, template180, [
       (EN.Certificate.SharedKeys.v19874, maskMove181), (EN.Certificate.SharedKeys.v27263,
       maskMove706)]⟩,
     ⟨(blockIndex 41), (blockIndex 87), mark41, mark87, template180, [
       (EN.Certificate.SharedKeys.v19876, maskMove180), (EN.Certificate.SharedKeys.v27267,
       maskMove706)]⟩,
     ⟨(blockIndex 41), (blockIndex 88), mark41, mark88, template180, [
       (EN.Certificate.SharedKeys.v19876, maskMove181), (EN.Certificate.SharedKeys.v27266,
       maskMove706)]⟩,
     ⟨(blockIndex 41), (blockIndex 132), mark41, mark132, template181, [
       (EN.Certificate.SharedKeys.v22845, maskMove226), (EN.Certificate.SharedKeys.v30661,
       maskMove746)]⟩,
     ⟨(blockIndex 41), (blockIndex 133), mark41, mark133, template181, [
       (EN.Certificate.SharedKeys.v22853, maskMove226), (EN.Certificate.SharedKeys.v30670,
       maskMove746)]⟩,
     ⟨(blockIndex 41), (blockIndex 135), mark41, mark135, template181, [
       (EN.Certificate.SharedKeys.v22862, maskMove226), (EN.Certificate.SharedKeys.v30680,
       maskMove746)]⟩,
     ⟨(blockIndex 41), (blockIndex 136), mark41, mark136, template181, [
       (EN.Certificate.SharedKeys.v22863, maskMove226), (EN.Certificate.SharedKeys.v30681,
       maskMove746)]⟩,
     ⟨(blockIndex 41), (blockIndex 138), mark41, mark138, template181, [
       (EN.Certificate.SharedKeys.v22865, maskMove226), (EN.Certificate.SharedKeys.v30685,
       maskMove746)]⟩] (by checked_rfl)

end Representatives4672

namespace Representatives4704


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0005

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 41), (blockIndex 139), mark41, mark139, template181, [
      (EN.Certificate.SharedKeys.v22866, maskMove226), (EN.Certificate.SharedKeys.v30683,
      maskMove746)]⟩,
     ⟨(blockIndex 41), (blockIndex 141), mark41, mark141, template182, [
       (EN.Certificate.SharedKeys.v23121, maskMove230), (EN.Certificate.SharedKeys.v30713,
       maskMove751)]⟩,
     ⟨(blockIndex 41), (blockIndex 142), mark41, mark142, template182, [
       (EN.Certificate.SharedKeys.v23130, maskMove230), (EN.Certificate.SharedKeys.v30722,
       maskMove751)]⟩,
     ⟨(blockIndex 41), (blockIndex 144), mark41, mark144, template182, [
       (EN.Certificate.SharedKeys.v23146, maskMove230), (EN.Certificate.SharedKeys.v30729,
       maskMove751)]⟩,
     ⟨(blockIndex 41), (blockIndex 145), mark41, mark145, template182, [
       (EN.Certificate.SharedKeys.v23139, maskMove230), (EN.Certificate.SharedKeys.v30713,
       maskMove753)]⟩,
     ⟨(blockIndex 41), (blockIndex 146), mark41, mark146, template182, [
       (EN.Certificate.SharedKeys.v23147, maskMove230), (EN.Certificate.SharedKeys.v30730,
       maskMove751)]⟩,
     ⟨(blockIndex 41), (blockIndex 148), mark41, mark148, template182, [
       (EN.Certificate.SharedKeys.v23149, maskMove230), (EN.Certificate.SharedKeys.v30732,
       maskMove751)]⟩,
     ⟨(blockIndex 41), (blockIndex 149), mark41, mark149, template182, [
       (EN.Certificate.SharedKeys.v23150, maskMove230), (EN.Certificate.SharedKeys.v30730,
       maskMove753)]⟩,
     ⟨(blockIndex 41), (blockIndex 151), mark41, mark151, template183, [
       (EN.Certificate.SharedKeys.v23372, maskMove245), (EN.Certificate.SharedKeys.v31187,
       maskMove760)]⟩,
     ⟨(blockIndex 41), (blockIndex 152), mark41, mark152, template183, [
       (EN.Certificate.SharedKeys.v23381, maskMove245), (EN.Certificate.SharedKeys.v31197,
       maskMove760)]⟩,
     ⟨(blockIndex 41), (blockIndex 154), mark41, mark154, template183, [
       (EN.Certificate.SharedKeys.v23391, maskMove245), (EN.Certificate.SharedKeys.v31208,
       maskMove760)]⟩,
     ⟨(blockIndex 41), (blockIndex 155), mark41, mark155, template183, [
       (EN.Certificate.SharedKeys.v23392, maskMove245), (EN.Certificate.SharedKeys.v31210,
       maskMove760)]⟩,
     ⟨(blockIndex 41), (blockIndex 157), mark41, mark157, template183, [
       (EN.Certificate.SharedKeys.v23393, maskMove245), (EN.Certificate.SharedKeys.v31209,
       maskMove760)]⟩,
     ⟨(blockIndex 41), (blockIndex 158), mark41, mark158, template183, [
       (EN.Certificate.SharedKeys.v23395, maskMove245), (EN.Certificate.SharedKeys.v31214,
       maskMove760)]⟩,
     ⟨(blockIndex 41), (blockIndex 159), mark41, mark159, template183, [
       (EN.Certificate.SharedKeys.v23396, maskMove245), (EN.Certificate.SharedKeys.v31212,
       maskMove760)]⟩,
     ⟨(blockIndex 41), (blockIndex 161), mark41, mark161, template184, [
       (EN.Certificate.SharedKeys.v23450, maskMove254), (EN.Certificate.SharedKeys.v31249,
       maskMove765)]⟩,
     ⟨(blockIndex 41), (blockIndex 162), mark41, mark162, template184, [
       (EN.Certificate.SharedKeys.v23457, maskMove254), (EN.Certificate.SharedKeys.v31259,
       maskMove765)]⟩,
     ⟨(blockIndex 41), (blockIndex 164), mark41, mark164, template184, [
       (EN.Certificate.SharedKeys.v23465, maskMove254), (EN.Certificate.SharedKeys.v31267,
       maskMove765)]⟩,
     ⟨(blockIndex 41), (blockIndex 165), mark41, mark165, template184, [
       (EN.Certificate.SharedKeys.v23457, maskMove257), (EN.Certificate.SharedKeys.v31249,
       maskMove767)]⟩,
     ⟨(blockIndex 41), (blockIndex 166), mark41, mark166, template184, [
       (EN.Certificate.SharedKeys.v23466, maskMove254), (EN.Certificate.SharedKeys.v31269,
       maskMove765)]⟩,
     ⟨(blockIndex 41), (blockIndex 168), mark41, mark168, template184, [
       (EN.Certificate.SharedKeys.v23466, maskMove257), (EN.Certificate.SharedKeys.v31268,
       maskMove765)]⟩,
     ⟨(blockIndex 41), (blockIndex 169), mark41, mark169, template184, [
       (EN.Certificate.SharedKeys.v23468, maskMove254), (EN.Certificate.SharedKeys.v31271,
       maskMove765)]⟩,
     ⟨(blockIndex 41), (blockIndex 170), mark41, mark170, template184, [
       (EN.Certificate.SharedKeys.v23468, maskMove255), (EN.Certificate.SharedKeys.v31269,
       maskMove767)]⟩,
     ⟨(blockIndex 41), (blockIndex 172), mark41, mark172, template185, [
       (EN.Certificate.SharedKeys.v06825, maskMove21)]⟩,
     ⟨(blockIndex 41), (blockIndex 173), mark41, mark173, template186, [
       (EN.Certificate.SharedKeys.v25089, maskMove291), (EN.Certificate.SharedKeys.v32420,
       maskMove826)]⟩,
     ⟨(blockIndex 41), (blockIndex 174), mark41, mark174, template185, [
       (EN.Certificate.SharedKeys.v06869, maskMove21)]⟩,
     ⟨(blockIndex 41), (blockIndex 175), mark41, mark175, template186, [
       (EN.Certificate.SharedKeys.v25103, maskMove291), (EN.Certificate.SharedKeys.v32429,
       maskMove826)]⟩,
     ⟨(blockIndex 41), (blockIndex 178), mark41, mark178, template185, [
       (EN.Certificate.SharedKeys.v06917, maskMove21)]⟩,
     ⟨(blockIndex 41), (blockIndex 179), mark41, mark179, template186, [
       (EN.Certificate.SharedKeys.v25096, maskMove291), (EN.Certificate.SharedKeys.v32438,
       maskMove826)]⟩,
     ⟨(blockIndex 41), (blockIndex 180), mark41, mark180, template185, [
       (EN.Certificate.SharedKeys.v06923, maskMove21)]⟩,
     ⟨(blockIndex 41), (blockIndex 181), mark41, mark181, template186, [
       (EN.Certificate.SharedKeys.v25110, maskMove291), (EN.Certificate.SharedKeys.v32441,
       maskMove826)]⟩,
     ⟨(blockIndex 41), (blockIndex 184), mark41, mark184, template185, [
       (EN.Certificate.SharedKeys.v06936, maskMove21)]⟩] (by checked_rfl)

end Representatives4704

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives4736


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0005

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 41), (blockIndex 185), mark41, mark185, template186, [
      (EN.Certificate.SharedKeys.v25113, maskMove291), (EN.Certificate.SharedKeys.v32443,
      maskMove826)]⟩,
     ⟨(blockIndex 41), (blockIndex 186), mark41, mark186, template186, [
       (EN.Certificate.SharedKeys.v25112, maskMove291), (EN.Certificate.SharedKeys.v32440,
       maskMove826)]⟩,
     ⟨(blockIndex 41), (blockIndex 187), mark41, mark187, template187, [
       (EN.Certificate.SharedKeys.v25273, maskMove296), (EN.Certificate.SharedKeys.v32478,
       maskMove830)]⟩,
     ⟨(blockIndex 41), (blockIndex 188), mark41, mark188, template187, [
       (EN.Certificate.SharedKeys.v25288, maskMove296), (EN.Certificate.SharedKeys.v32487,
       maskMove830)]⟩,
     ⟨(blockIndex 41), (blockIndex 190), mark41, mark190, template187, [
       (EN.Certificate.SharedKeys.v25281, maskMove296), (EN.Certificate.SharedKeys.v32496,
       maskMove830)]⟩,
     ⟨(blockIndex 41), (blockIndex 191), mark41, mark191, template187, [
       (EN.Certificate.SharedKeys.v25281, maskMove297), (EN.Certificate.SharedKeys.v32469,
       maskMove830)]⟩,
     ⟨(blockIndex 41), (blockIndex 192), mark41, mark192, template187, [
       (EN.Certificate.SharedKeys.v25295, maskMove296), (EN.Certificate.SharedKeys.v32499,
       maskMove830)]⟩,
     ⟨(blockIndex 41), (blockIndex 194), mark41, mark194, template187, [
       (EN.Certificate.SharedKeys.v25298, maskMove296), (EN.Certificate.SharedKeys.v32501,
       maskMove830)]⟩,
     ⟨(blockIndex 41), (blockIndex 195), mark41, mark195, template187, [
       (EN.Certificate.SharedKeys.v25297, maskMove296), (EN.Certificate.SharedKeys.v32498,
       maskMove830)]⟩,
     ⟨(blockIndex 41), (blockIndex 196), mark41, mark196, template188, [
       (EN.Certificate.SharedKeys.v25454, maskMove305), (EN.Certificate.SharedKeys.v32960,
       maskMove840)]⟩,
     ⟨(blockIndex 41), (blockIndex 197), mark41, mark197, template188, [
       (EN.Certificate.SharedKeys.v25460, maskMove305), (EN.Certificate.SharedKeys.v32970,
       maskMove840)]⟩,
     ⟨(blockIndex 41), (blockIndex 199), mark41, mark199, template188, [
       (EN.Certificate.SharedKeys.v25468, maskMove305), (EN.Certificate.SharedKeys.v32980,
       maskMove840)]⟩,
     ⟨(blockIndex 41), (blockIndex 200), mark41, mark200, template188, [
       (EN.Certificate.SharedKeys.v25464, maskMove307), (EN.Certificate.SharedKeys.v32984,
       maskMove840)]⟩,
     ⟨(blockIndex 41), (blockIndex 202), mark41, mark202, template188, [
       (EN.Certificate.SharedKeys.v25470, maskMove307), (EN.Certificate.SharedKeys.v32981,
       maskMove840)]⟩,
     ⟨(blockIndex 41), (blockIndex 203), mark41, mark203, template188, [
       (EN.Certificate.SharedKeys.v25476, maskMove305), (EN.Certificate.SharedKeys.v32986,
       maskMove840)]⟩,
     ⟨(blockIndex 41), (blockIndex 204), mark41, mark204, template188, [
       (EN.Certificate.SharedKeys.v25475, maskMove305), (EN.Certificate.SharedKeys.v32983,
       maskMove840)]⟩,
     ⟨(blockIndex 41), (blockIndex 205), mark41, mark205, template189, [
       (EN.Certificate.SharedKeys.v25532, maskMove310), (EN.Certificate.SharedKeys.v33029,
       maskMove845)]⟩,
     ⟨(blockIndex 41), (blockIndex 206), mark41, mark206, template189, [
       (EN.Certificate.SharedKeys.v25550, maskMove310), (EN.Certificate.SharedKeys.v33039,
       maskMove845)]⟩,
     ⟨(blockIndex 41), (blockIndex 208), mark41, mark208, template189, [
       (EN.Certificate.SharedKeys.v25558, maskMove310), (EN.Certificate.SharedKeys.v33049,
       maskMove845)]⟩,
     ⟨(blockIndex 41), (blockIndex 209), mark41, mark209, template189, [
       (EN.Certificate.SharedKeys.v25541, maskMove310), (EN.Certificate.SharedKeys.v33019,
       maskMove845)]⟩,
     ⟨(blockIndex 41), (blockIndex 210), mark41, mark210, template189, [
       (EN.Certificate.SharedKeys.v25566, maskMove310), (EN.Certificate.SharedKeys.v33053,
       maskMove845)]⟩,
     ⟨(blockIndex 41), (blockIndex 212), mark41, mark212, template189, [
       (EN.Certificate.SharedKeys.v25565, maskMove310), (EN.Certificate.SharedKeys.v33050,
       maskMove845)]⟩,
     ⟨(blockIndex 41), (blockIndex 213), mark41, mark213, template189, [
       (EN.Certificate.SharedKeys.v25569, maskMove310), (EN.Certificate.SharedKeys.v33055,
       maskMove845)]⟩,
     ⟨(blockIndex 41), (blockIndex 214), mark41, mark214, template189, [
       (EN.Certificate.SharedKeys.v25568, maskMove310), (EN.Certificate.SharedKeys.v33052,
       maskMove845)]⟩,
     ⟨(blockIndex 41), (blockIndex 215), mark41, mark215, template190, [
       (EN.Certificate.SharedKeys.v28713, maskMove339), (EN.Certificate.SharedKeys.v33665,
       maskMove863)]⟩,
     ⟨(blockIndex 41), (blockIndex 216), mark41, mark216, template190, [
       (EN.Certificate.SharedKeys.v28723, maskMove339), (EN.Certificate.SharedKeys.v33676,
       maskMove863)]⟩,
     ⟨(blockIndex 41), (blockIndex 217), mark41, mark217, template190, [
       (EN.Certificate.SharedKeys.v28732, maskMove339), (EN.Certificate.SharedKeys.v33686,
       maskMove863)]⟩,
     ⟨(blockIndex 41), (blockIndex 218), mark41, mark218, template190, [
       (EN.Certificate.SharedKeys.v28740, maskMove339), (EN.Certificate.SharedKeys.v33696,
       maskMove863)]⟩,
     ⟨(blockIndex 41), (blockIndex 219), mark41, mark219, template190, [
       (EN.Certificate.SharedKeys.v28748, maskMove339), (EN.Certificate.SharedKeys.v33700,
       maskMove863)]⟩,
     ⟨(blockIndex 41), (blockIndex 220), mark41, mark220, template190, [
       (EN.Certificate.SharedKeys.v28749, maskMove339), (EN.Certificate.SharedKeys.v33701,
       maskMove863)]⟩,
     ⟨(blockIndex 41), (blockIndex 221), mark41, mark221, template190, [
       (EN.Certificate.SharedKeys.v28753, maskMove339), (EN.Certificate.SharedKeys.v33703,
       maskMove863)]⟩,
     ⟨(blockIndex 41), (blockIndex 222), mark41, mark222, template190, [
       (EN.Certificate.SharedKeys.v28751, maskMove339), (EN.Certificate.SharedKeys.v33697,
       maskMove863)]⟩] (by checked_rfl)

end Representatives4736

namespace Representatives4768


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0005

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0006

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 41), (blockIndex 223), mark41, mark223, template190, [
      (EN.Certificate.SharedKeys.v28752, maskMove339), (EN.Certificate.SharedKeys.v33699,
      maskMove863)]⟩,
     ⟨(blockIndex 41), (blockIndex 224), mark41, mark224, template191, [
       (EN.Certificate.SharedKeys.v28846, maskMove341), (EN.Certificate.SharedKeys.v33756,
       maskMove865)]⟩,
     ⟨(blockIndex 41), (blockIndex 225), mark41, mark225, template191, [
       (EN.Certificate.SharedKeys.v28867, maskMove341), (EN.Certificate.SharedKeys.v33767,
       maskMove865)]⟩,
     ⟨(blockIndex 41), (blockIndex 226), mark41, mark226, template191, [
       (EN.Certificate.SharedKeys.v28876, maskMove341), (EN.Certificate.SharedKeys.v33777,
       maskMove865)]⟩,
     ⟨(blockIndex 41), (blockIndex 227), mark41, mark227, template191, [
       (EN.Certificate.SharedKeys.v28884, maskMove341), (EN.Certificate.SharedKeys.v33787,
       maskMove865)]⟩,
     ⟨(blockIndex 41), (blockIndex 228), mark41, mark228, template191, [
       (EN.Certificate.SharedKeys.v28857, maskMove341), (EN.Certificate.SharedKeys.v33744,
       maskMove865)]⟩,
     ⟨(blockIndex 41), (blockIndex 229), mark41, mark229, template191, [
       (EN.Certificate.SharedKeys.v28892, maskMove341), (EN.Certificate.SharedKeys.v33791,
       maskMove865)]⟩,
     ⟨(blockIndex 41), (blockIndex 230), mark41, mark230, template191, [
       (EN.Certificate.SharedKeys.v28893, maskMove341), (EN.Certificate.SharedKeys.v33792,
       maskMove865)]⟩,
     ⟨(blockIndex 41), (blockIndex 231), mark41, mark231, template191, [
       (EN.Certificate.SharedKeys.v28897, maskMove341), (EN.Certificate.SharedKeys.v33794,
       maskMove865)]⟩,
     ⟨(blockIndex 41), (blockIndex 232), mark41, mark232, template191, [
       (EN.Certificate.SharedKeys.v28895, maskMove341), (EN.Certificate.SharedKeys.v33788,
       maskMove865)]⟩,
     ⟨(blockIndex 41), (blockIndex 233), mark41, mark233, template191, [
       (EN.Certificate.SharedKeys.v28896, maskMove341), (EN.Certificate.SharedKeys.v33790,
       maskMove865)]⟩,
     ⟨(blockIndex 41), (blockIndex 234), mark41, mark234, template192, [
       (EN.Certificate.SharedKeys.v29417, maskMove345), (EN.Certificate.SharedKeys.v34198,
       maskMove871)]⟩,
     ⟨(blockIndex 41), (blockIndex 235), mark41, mark235, template192, [
       (EN.Certificate.SharedKeys.v29428, maskMove345), (EN.Certificate.SharedKeys.v34210,
       maskMove871)]⟩,
     ⟨(blockIndex 41), (blockIndex 236), mark41, mark236, template192, [
       (EN.Certificate.SharedKeys.v29438, maskMove345), (EN.Certificate.SharedKeys.v34221,
       maskMove871)]⟩,
     ⟨(blockIndex 41), (blockIndex 237), mark41, mark237, template192, [
       (EN.Certificate.SharedKeys.v29447, maskMove345), (EN.Certificate.SharedKeys.v34232,
       maskMove871)]⟩,
     ⟨(blockIndex 41), (blockIndex 238), mark41, mark238, template192, [
       (EN.Certificate.SharedKeys.v29457, maskMove345), (EN.Certificate.SharedKeys.v34237,
       maskMove871)]⟩,
     ⟨(blockIndex 41), (blockIndex 239), mark41, mark239, template192, [
       (EN.Certificate.SharedKeys.v29458, maskMove345), (EN.Certificate.SharedKeys.v34238,
       maskMove871)]⟩,
     ⟨(blockIndex 41), (blockIndex 240), mark41, mark240, template192, [
       (EN.Certificate.SharedKeys.v29456, maskMove345), (EN.Certificate.SharedKeys.v34233,
       maskMove871)]⟩,
     ⟨(blockIndex 41), (blockIndex 241), mark41, mark241, template192, [
       (EN.Certificate.SharedKeys.v29462, maskMove345), (EN.Certificate.SharedKeys.v34240,
       maskMove871)]⟩,
     ⟨(blockIndex 41), (blockIndex 242), mark41, mark242, template192, [
       (EN.Certificate.SharedKeys.v29460, maskMove345), (EN.Certificate.SharedKeys.v34234,
       maskMove871)]⟩,
     ⟨(blockIndex 41), (blockIndex 243), mark41, mark243, template192, [
       (EN.Certificate.SharedKeys.v29461, maskMove345), (EN.Certificate.SharedKeys.v34236,
       maskMove871)]⟩,
     ⟨(blockIndex 41), (blockIndex 244), mark41, mark244, template193, [
       (EN.Certificate.SharedKeys.v29574, maskMove347), (EN.Certificate.SharedKeys.v34303,
       maskMove874)]⟩,
     ⟨(blockIndex 41), (blockIndex 245), mark41, mark245, template193, [
       (EN.Certificate.SharedKeys.v29597, maskMove347), (EN.Certificate.SharedKeys.v34315,
       maskMove874)]⟩,
     ⟨(blockIndex 41), (blockIndex 246), mark41, mark246, template193, [
       (EN.Certificate.SharedKeys.v29607, maskMove347), (EN.Certificate.SharedKeys.v34326,
       maskMove874)]⟩,
     ⟨(blockIndex 41), (blockIndex 247), mark41, mark247, template193, [
       (EN.Certificate.SharedKeys.v29616, maskMove347), (EN.Certificate.SharedKeys.v34337,
       maskMove874)]⟩,
     ⟨(blockIndex 41), (blockIndex 248), mark41, mark248, template193, [
       (EN.Certificate.SharedKeys.v29586, maskMove347), (EN.Certificate.SharedKeys.v34290,
       maskMove874)]⟩,
     ⟨(blockIndex 41), (blockIndex 249), mark41, mark249, template193, [
       (EN.Certificate.SharedKeys.v29626, maskMove347), (EN.Certificate.SharedKeys.v34342,
       maskMove874)]⟩,
     ⟨(blockIndex 41), (blockIndex 250), mark41, mark250, template193, [
       (EN.Certificate.SharedKeys.v29627, maskMove347), (EN.Certificate.SharedKeys.v34343,
       maskMove874)]⟩,
     ⟨(blockIndex 41), (blockIndex 251), mark41, mark251, template193, [
       (EN.Certificate.SharedKeys.v29625, maskMove347), (EN.Certificate.SharedKeys.v34338,
       maskMove874)]⟩,
     ⟨(blockIndex 41), (blockIndex 252), mark41, mark252, template193, [
       (EN.Certificate.SharedKeys.v29631, maskMove347), (EN.Certificate.SharedKeys.v34345,
       maskMove874)]⟩,
     ⟨(blockIndex 41), (blockIndex 253), mark41, mark253, template193, [
       (EN.Certificate.SharedKeys.v29629, maskMove347), (EN.Certificate.SharedKeys.v34339,
       maskMove874)]⟩,
     ⟨(blockIndex 41), (blockIndex 254), mark41, mark254, template193, [
       (EN.Certificate.SharedKeys.v29630, maskMove347), (EN.Certificate.SharedKeys.v34341,
       maskMove874)]⟩] (by checked_rfl)

end Representatives4768

end EN.Certificate.ReplayFlagActions.Block341
end
end
end

section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives4800


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part014

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0006

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 41), (blockIndex 295), mark41, mark295, template194, [
      (EN.Certificate.SharedKeys.v31544, maskMove461), (EN.Certificate.SharedKeys.v34462,
      maskMove981)]⟩,
     ⟨(blockIndex 41), (blockIndex 296), mark41, mark296, template194, [
       (EN.Certificate.SharedKeys.v31553, maskMove461), (EN.Certificate.SharedKeys.v34472,
       maskMove981)]⟩,
     ⟨(blockIndex 41), (blockIndex 298), mark41, mark298, template194, [
       (EN.Certificate.SharedKeys.v31562, maskMove461), (EN.Certificate.SharedKeys.v34483,
       maskMove981)]⟩,
     ⟨(blockIndex 41), (blockIndex 299), mark41, mark299, template194, [
       (EN.Certificate.SharedKeys.v31569, maskMove461), (EN.Certificate.SharedKeys.v34487,
       maskMove981)]⟩,
     ⟨(blockIndex 41), (blockIndex 301), mark41, mark301, template194, [
       (EN.Certificate.SharedKeys.v31573, maskMove461), (EN.Certificate.SharedKeys.v34489,
       maskMove981)]⟩,
     ⟨(blockIndex 41), (blockIndex 302), mark41, mark302, template194, [
       (EN.Certificate.SharedKeys.v31571, maskMove461), (EN.Certificate.SharedKeys.v34484,
       maskMove981)]⟩,
     ⟨(blockIndex 41), (blockIndex 304), mark41, mark304, template194, [
       (EN.Certificate.SharedKeys.v31572, maskMove461), (EN.Certificate.SharedKeys.v34486,
       maskMove981)]⟩,
     ⟨(blockIndex 41), (blockIndex 305), mark41, mark305, template195, [
       (EN.Certificate.SharedKeys.v31596, maskMove465), (EN.Certificate.SharedKeys.v34534,
       maskMove985)]⟩,
     ⟨(blockIndex 41), (blockIndex 306), mark41, mark306, template195, [
       (EN.Certificate.SharedKeys.v31604, maskMove467), (EN.Certificate.SharedKeys.v34544,
       maskMove985)]⟩,
     ⟨(blockIndex 41), (blockIndex 308), mark41, mark308, template195, [
       (EN.Certificate.SharedKeys.v31610, maskMove465), (EN.Certificate.SharedKeys.v34555,
       maskMove985)]⟩,
     ⟨(blockIndex 41), (blockIndex 309), mark41, mark309, template195, [
       (EN.Certificate.SharedKeys.v31595, maskMove467), (EN.Certificate.SharedKeys.v34524,
       maskMove985)]⟩,
     ⟨(blockIndex 41), (blockIndex 310), mark41, mark310, template195, [
       (EN.Certificate.SharedKeys.v31613, maskMove467), (EN.Certificate.SharedKeys.v34559,
       maskMove985)]⟩,
     ⟨(blockIndex 41), (blockIndex 312), mark41, mark312, template195, [
       (EN.Certificate.SharedKeys.v31615, maskMove467), (EN.Certificate.SharedKeys.v34561,
       maskMove985)]⟩,
     ⟨(blockIndex 41), (blockIndex 313), mark41, mark313, template195, [
       (EN.Certificate.SharedKeys.v31611, maskMove467), (EN.Certificate.SharedKeys.v34556,
       maskMove985)]⟩,
     ⟨(blockIndex 41), (blockIndex 315), mark41, mark315, template195, [
       (EN.Certificate.SharedKeys.v31612, maskMove467), (EN.Certificate.SharedKeys.v34558,
       maskMove985)]⟩,
     ⟨(blockIndex 41), (blockIndex 316), mark41, mark316, template196, [
       (EN.Certificate.SharedKeys.v31932, maskMove475), (EN.Certificate.SharedKeys.v34595,
       maskMove1001)]⟩,
     ⟨(blockIndex 41), (blockIndex 317), mark41, mark317, template196, [
       (EN.Certificate.SharedKeys.v31942, maskMove475), (EN.Certificate.SharedKeys.v34606,
       maskMove1001)]⟩,
     ⟨(blockIndex 41), (blockIndex 319), mark41, mark319, template196, [
       (EN.Certificate.SharedKeys.v31952, maskMove475), (EN.Certificate.SharedKeys.v34617,
       maskMove1001)]⟩,
     ⟨(blockIndex 41), (blockIndex 320), mark41, mark320, template196, [
       (EN.Certificate.SharedKeys.v31961, maskMove475), (EN.Certificate.SharedKeys.v34620,
       maskMove1001)]⟩,
     ⟨(blockIndex 41), (blockIndex 322), mark41, mark322, template196, [
       (EN.Certificate.SharedKeys.v31960, maskMove475), (EN.Certificate.SharedKeys.v34599,
       maskMove1003)]⟩,
     ⟨(blockIndex 41), (blockIndex 323), mark41, mark323, template196, [
       (EN.Certificate.SharedKeys.v31965, maskMove475), (EN.Certificate.SharedKeys.v34622,
       maskMove1001)]⟩,
     ⟨(blockIndex 41), (blockIndex 324), mark41, mark324, template196, [
       (EN.Certificate.SharedKeys.v31963, maskMove475), (EN.Certificate.SharedKeys.v34610,
       maskMove1003)]⟩,
     ⟨(blockIndex 41), (blockIndex 326), mark41, mark326, template196, [
       (EN.Certificate.SharedKeys.v31964, maskMove475), (EN.Certificate.SharedKeys.v34619,
       maskMove1001)]⟩,
     ⟨(blockIndex 41), (blockIndex 327), mark41, mark327, template197, [
       (EN.Certificate.SharedKeys.v31994, maskMove480), (EN.Certificate.SharedKeys.v34645,
       maskMove1009)]⟩,
     ⟨(blockIndex 41), (blockIndex 328), mark41, mark328, template197, [
       (EN.Certificate.SharedKeys.v32003, maskMove482), (EN.Certificate.SharedKeys.v34656,
       maskMove1009)]⟩,
     ⟨(blockIndex 41), (blockIndex 330), mark41, mark330, template197, [
       (EN.Certificate.SharedKeys.v32010, maskMove480), (EN.Certificate.SharedKeys.v34667,
       maskMove1009)]⟩,
     ⟨(blockIndex 41), (blockIndex 331), mark41, mark331, template197, [
       (EN.Certificate.SharedKeys.v31993, maskMove482), (EN.Certificate.SharedKeys.v34638,
       maskMove1009)]⟩,
     ⟨(blockIndex 41), (blockIndex 332), mark41, mark332, template197, [
       (EN.Certificate.SharedKeys.v32014, maskMove482), (EN.Certificate.SharedKeys.v34670,
       maskMove1009)]⟩,
     ⟨(blockIndex 41), (blockIndex 334), mark41, mark334, template197, [
       (EN.Certificate.SharedKeys.v32011, maskMove482), (EN.Certificate.SharedKeys.v34649,
       maskMove1011)]⟩,
     ⟨(blockIndex 41), (blockIndex 335), mark41, mark335, template197, [
       (EN.Certificate.SharedKeys.v32016, maskMove482), (EN.Certificate.SharedKeys.v34672,
       maskMove1009)]⟩,
     ⟨(blockIndex 41), (blockIndex 336), mark41, mark336, template197, [
       (EN.Certificate.SharedKeys.v32012, maskMove482), (EN.Certificate.SharedKeys.v34660,
       maskMove1011)]⟩,
     ⟨(blockIndex 41), (blockIndex 338), mark41, mark338, template197, [
       (EN.Certificate.SharedKeys.v32013, maskMove482), (EN.Certificate.SharedKeys.v34669,
       maskMove1009)]⟩] (by checked_rfl)

end Representatives4800

namespace Representatives4832


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0005

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0006

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 42), (blockIndex 42), mark42, mark42, template177, [
      (EN.Certificate.SharedKeys.v17444, maskMove155), (EN.Certificate.SharedKeys.v24448,
      maskMove690)]⟩,
     ⟨(blockIndex 42), (blockIndex 43), mark42, mark43, template177, [
       (EN.Certificate.SharedKeys.v17445, maskMove155), (EN.Certificate.SharedKeys.v24450,
       maskMove690)]⟩,
     ⟨(blockIndex 42), (blockIndex 44), mark42, mark44, template177, [
       (EN.Certificate.SharedKeys.v17446, maskMove156), (EN.Certificate.SharedKeys.v24449,
       maskMove691)]⟩,
     ⟨(blockIndex 42), (blockIndex 45), mark42, mark45, template177, [
       (EN.Certificate.SharedKeys.v17447, maskMove155), (EN.Certificate.SharedKeys.v24451,
       maskMove690)]⟩,
     ⟨(blockIndex 42), (blockIndex 66), mark42, mark66, template178, [
       (EN.Certificate.SharedKeys.v18820, maskMove166), (EN.Certificate.SharedKeys.v26415,
       maskMove699)]⟩,
     ⟨(blockIndex 42), (blockIndex 67), mark42, mark67, template178, [
       (EN.Certificate.SharedKeys.v18821, maskMove166), (EN.Certificate.SharedKeys.v26417,
       maskMove699)]⟩,
     ⟨(blockIndex 42), (blockIndex 68), mark42, mark68, template178, [
       (EN.Certificate.SharedKeys.v18821, maskMove167), (EN.Certificate.SharedKeys.v26417,
       maskMove700)]⟩,
     ⟨(blockIndex 42), (blockIndex 69), mark42, mark69, template178, [
       (EN.Certificate.SharedKeys.v18822, maskMove167), (EN.Certificate.SharedKeys.v26416,
       maskMove700)]⟩,
     ⟨(blockIndex 42), (blockIndex 70), mark42, mark70, template179, [
       (EN.Certificate.SharedKeys.v19665, maskMove175), (EN.Certificate.SharedKeys.v27123,
       maskMove704)]⟩,
     ⟨(blockIndex 42), (blockIndex 71), mark42, mark71, template179, [
       (EN.Certificate.SharedKeys.v19675, maskMove175), (EN.Certificate.SharedKeys.v27134,
       maskMove704)]⟩,
     ⟨(blockIndex 42), (blockIndex 72), mark42, mark72, template179, [
       (EN.Certificate.SharedKeys.v19684, maskMove175), (EN.Certificate.SharedKeys.v27153,
       maskMove704)]⟩,
     ⟨(blockIndex 42), (blockIndex 73), mark42, mark73, template179, [
       (EN.Certificate.SharedKeys.v19699, maskMove175), (EN.Certificate.SharedKeys.v27161,
       maskMove704)]⟩,
     ⟨(blockIndex 42), (blockIndex 74), mark42, mark74, template179, [
       (EN.Certificate.SharedKeys.v19705, maskMove175), (EN.Certificate.SharedKeys.v27168,
       maskMove704)]⟩,
     ⟨(blockIndex 42), (blockIndex 75), mark42, mark75, template179, [
       (EN.Certificate.SharedKeys.v19706, maskMove175), (EN.Certificate.SharedKeys.v27171,
       maskMove704)]⟩,
     ⟨(blockIndex 42), (blockIndex 76), mark42, mark76, template179, [
       (EN.Certificate.SharedKeys.v19707, maskMove175), (EN.Certificate.SharedKeys.v27169,
       maskMove704)]⟩,
     ⟨(blockIndex 42), (blockIndex 77), mark42, mark77, template179, [
       (EN.Certificate.SharedKeys.v19709, maskMove175), (EN.Certificate.SharedKeys.v27173,
       maskMove704)]⟩,
     ⟨(blockIndex 42), (blockIndex 78), mark42, mark78, template179, [
       (EN.Certificate.SharedKeys.v19710, maskMove175), (EN.Certificate.SharedKeys.v27172,
       maskMove704)]⟩,
     ⟨(blockIndex 42), (blockIndex 79), mark42, mark79, template180, [
       (EN.Certificate.SharedKeys.v19849, maskMove180), (EN.Certificate.SharedKeys.v27243,
       maskMove706)]⟩,
     ⟨(blockIndex 42), (blockIndex 80), mark42, mark80, template180, [
       (EN.Certificate.SharedKeys.v19857, maskMove180), (EN.Certificate.SharedKeys.v27252,
       maskMove706)]⟩,
     ⟨(blockIndex 42), (blockIndex 81), mark42, mark81, template180, [
       (EN.Certificate.SharedKeys.v19865, maskMove180), (EN.Certificate.SharedKeys.v27263,
       maskMove707)]⟩,
     ⟨(blockIndex 42), (blockIndex 82), mark42, mark82, template180, [
       (EN.Certificate.SharedKeys.v19878, maskMove180), (EN.Certificate.SharedKeys.v27270,
       maskMove706)]⟩,
     ⟨(blockIndex 42), (blockIndex 83), mark42, mark83, template180, [
       (EN.Certificate.SharedKeys.v19865, maskMove181), (EN.Certificate.SharedKeys.v27253,
       maskMove707)]⟩,
     ⟨(blockIndex 42), (blockIndex 84), mark42, mark84, template180, [
       (EN.Certificate.SharedKeys.v19882, maskMove180), (EN.Certificate.SharedKeys.v27274,
       maskMove706)]⟩,
     ⟨(blockIndex 42), (blockIndex 85), mark42, mark85, template180, [
       (EN.Certificate.SharedKeys.v19883, maskMove180), (EN.Certificate.SharedKeys.v27277,
       maskMove706)]⟩,
     ⟨(blockIndex 42), (blockIndex 86), mark42, mark86, template180, [
       (EN.Certificate.SharedKeys.v19883, maskMove181), (EN.Certificate.SharedKeys.v27275,
       maskMove706)]⟩,
     ⟨(blockIndex 42), (blockIndex 87), mark42, mark87, template180, [
       (EN.Certificate.SharedKeys.v19885, maskMove180), (EN.Certificate.SharedKeys.v27279,
       maskMove706)]⟩,
     ⟨(blockIndex 42), (blockIndex 88), mark42, mark88, template180, [
       (EN.Certificate.SharedKeys.v19885, maskMove181), (EN.Certificate.SharedKeys.v27278,
       maskMove706)]⟩,
     ⟨(blockIndex 42), (blockIndex 109), mark42, mark109, template198, [
       (EN.Certificate.SharedKeys.v18823, maskMove202), (EN.Certificate.SharedKeys.v26424,
       maskMove721)]⟩,
     ⟨(blockIndex 42), (blockIndex 111), mark42, mark111, template198, [
       (EN.Certificate.SharedKeys.v18825, maskMove202), (EN.Certificate.SharedKeys.v26425,
       maskMove721)]⟩,
     ⟨(blockIndex 42), (blockIndex 112), mark42, mark112, template198, [
       (EN.Certificate.SharedKeys.v18826, maskMove202), (EN.Certificate.SharedKeys.v26422,
       maskMove722)]⟩,
     ⟨(blockIndex 42), (blockIndex 113), mark42, mark113, template199, [
       (EN.Certificate.SharedKeys.v19666, maskMove210), (EN.Certificate.SharedKeys.v27126,
       maskMove728)]⟩,
     ⟨(blockIndex 42), (blockIndex 114), mark42, mark114, template199, [
       (EN.Certificate.SharedKeys.v19685, maskMove210), (EN.Certificate.SharedKeys.v27156,
       maskMove728)]⟩] (by checked_rfl)

end Representatives4832

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives4864


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0005

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0006

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 42), (blockIndex 115), mark42, mark115, template199, [
      (EN.Certificate.SharedKeys.v19676, maskMove210), (EN.Certificate.SharedKeys.v27137,
      maskMove728)]⟩,
     ⟨(blockIndex 42), (blockIndex 116), mark42, mark116, template199, [
       (EN.Certificate.SharedKeys.v19700, maskMove210), (EN.Certificate.SharedKeys.v27164,
       maskMove728)]⟩,
     ⟨(blockIndex 42), (blockIndex 117), mark42, mark117, template199, [
       (EN.Certificate.SharedKeys.v19711, maskMove210), (EN.Certificate.SharedKeys.v27186,
       maskMove728)]⟩,
     ⟨(blockIndex 42), (blockIndex 118), mark42, mark118, template199, [
       (EN.Certificate.SharedKeys.v19706, maskMove210), (EN.Certificate.SharedKeys.v27171,
       maskMove728)]⟩,
     ⟨(blockIndex 42), (blockIndex 119), mark42, mark119, template199, [
       (EN.Certificate.SharedKeys.v19712, maskMove210), (EN.Certificate.SharedKeys.v27177,
       maskMove728)]⟩,
     ⟨(blockIndex 42), (blockIndex 120), mark42, mark120, template199, [
       (EN.Certificate.SharedKeys.v19714, maskMove210), (EN.Certificate.SharedKeys.v27188,
       maskMove728)]⟩,
     ⟨(blockIndex 42), (blockIndex 121), mark42, mark121, template199, [
       (EN.Certificate.SharedKeys.v19715, maskMove210), (EN.Certificate.SharedKeys.v27187,
       maskMove728)]⟩,
     ⟨(blockIndex 42), (blockIndex 122), mark42, mark122, template200, [
       (EN.Certificate.SharedKeys.v19850, maskMove214), (EN.Certificate.SharedKeys.v27244,
       maskMove730)]⟩,
     ⟨(blockIndex 42), (blockIndex 123), mark42, mark123, template200, [
       (EN.Certificate.SharedKeys.v19866, maskMove214), (EN.Certificate.SharedKeys.v27264,
       maskMove730)]⟩,
     ⟨(blockIndex 42), (blockIndex 124), mark42, mark124, template200, [
       (EN.Certificate.SharedKeys.v19858, maskMove214), (EN.Certificate.SharedKeys.v27255,
       maskMove731)]⟩,
     ⟨(blockIndex 42), (blockIndex 125), mark42, mark125, template200, [
       (EN.Certificate.SharedKeys.v19879, maskMove214), (EN.Certificate.SharedKeys.v27271,
       maskMove730)]⟩,
     ⟨(blockIndex 42), (blockIndex 126), mark42, mark126, template200, [
       (EN.Certificate.SharedKeys.v19867, maskMove215), (EN.Certificate.SharedKeys.v27254,
       maskMove730)]⟩,
     ⟨(blockIndex 42), (blockIndex 127), mark42, mark127, template200, [
       (EN.Certificate.SharedKeys.v19886, maskMove214), (EN.Certificate.SharedKeys.v27281,
       maskMove730)]⟩,
     ⟨(blockIndex 42), (blockIndex 128), mark42, mark128, template200, [
       (EN.Certificate.SharedKeys.v19883, maskMove214), (EN.Certificate.SharedKeys.v27277,
       maskMove731)]⟩,
     ⟨(blockIndex 42), (blockIndex 129), mark42, mark129, template200, [
       (EN.Certificate.SharedKeys.v19887, maskMove214), (EN.Certificate.SharedKeys.v27276,
       maskMove730)]⟩,
     ⟨(blockIndex 42), (blockIndex 130), mark42, mark130, template200, [
       (EN.Certificate.SharedKeys.v19889, maskMove214), (EN.Certificate.SharedKeys.v27285,
       maskMove730)]⟩,
     ⟨(blockIndex 42), (blockIndex 131), mark42, mark131, template200, [
       (EN.Certificate.SharedKeys.v19890, maskMove214), (EN.Certificate.SharedKeys.v27283,
       maskMove730)]⟩,
     ⟨(blockIndex 42), (blockIndex 132), mark42, mark132, template181, [
       (EN.Certificate.SharedKeys.v22847, maskMove226), (EN.Certificate.SharedKeys.v30663,
       maskMove746)]⟩,
     ⟨(blockIndex 42), (blockIndex 133), mark42, mark133, template181, [
       (EN.Certificate.SharedKeys.v22855, maskMove226), (EN.Certificate.SharedKeys.v30672,
       maskMove746)]⟩,
     ⟨(blockIndex 42), (blockIndex 134), mark42, mark134, template181, [
       (EN.Certificate.SharedKeys.v22856, maskMove227), (EN.Certificate.SharedKeys.v30673,
       maskMove747)]⟩,
     ⟨(blockIndex 42), (blockIndex 135), mark42, mark135, template181, [
       (EN.Certificate.SharedKeys.v22868, maskMove226), (EN.Certificate.SharedKeys.v30687,
       maskMove746)]⟩,
     ⟨(blockIndex 42), (blockIndex 136), mark42, mark136, template181, [
       (EN.Certificate.SharedKeys.v22872, maskMove226), (EN.Certificate.SharedKeys.v30692,
       maskMove746)]⟩,
     ⟨(blockIndex 42), (blockIndex 137), mark42, mark137, template181, [
       (EN.Certificate.SharedKeys.v22873, maskMove226), (EN.Certificate.SharedKeys.v30693,
       maskMove746)]⟩,
     ⟨(blockIndex 42), (blockIndex 138), mark42, mark138, template181, [
       (EN.Certificate.SharedKeys.v22875, maskMove226), (EN.Certificate.SharedKeys.v30698,
       maskMove746)]⟩,
     ⟨(blockIndex 42), (blockIndex 139), mark42, mark139, template181, [
       (EN.Certificate.SharedKeys.v22876, maskMove226), (EN.Certificate.SharedKeys.v30695,
       maskMove746)]⟩,
     ⟨(blockIndex 42), (blockIndex 140), mark42, mark140, template181, [
       (EN.Certificate.SharedKeys.v22877, maskMove226), (EN.Certificate.SharedKeys.v30696,
       maskMove746)]⟩,
     ⟨(blockIndex 42), (blockIndex 141), mark42, mark141, template182, [
       (EN.Certificate.SharedKeys.v23123, maskMove230), (EN.Certificate.SharedKeys.v30715,
       maskMove751)]⟩,
     ⟨(blockIndex 42), (blockIndex 142), mark42, mark142, template182, [
       (EN.Certificate.SharedKeys.v23132, maskMove230), (EN.Certificate.SharedKeys.v30724,
       maskMove751)]⟩,
     ⟨(blockIndex 42), (blockIndex 143), mark42, mark143, template182, [
       (EN.Certificate.SharedKeys.v23133, maskMove231), (EN.Certificate.SharedKeys.v30725,
       maskMove752)]⟩,
     ⟨(blockIndex 42), (blockIndex 144), mark42, mark144, template182, [
       (EN.Certificate.SharedKeys.v23152, maskMove230), (EN.Certificate.SharedKeys.v30734,
       maskMove751)]⟩,
     ⟨(blockIndex 42), (blockIndex 145), mark42, mark145, template182, [
       (EN.Certificate.SharedKeys.v23141, maskMove230), (EN.Certificate.SharedKeys.v30717,
       maskMove753)]⟩,
     ⟨(blockIndex 42), (blockIndex 146), mark42, mark146, template182, [
       (EN.Certificate.SharedKeys.v23156, maskMove230), (EN.Certificate.SharedKeys.v30737,
       maskMove751)]⟩] (by checked_rfl)

end Representatives4864

namespace Representatives4896


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0005

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 42), (blockIndex 147), mark42, mark147, template182, [
      (EN.Certificate.SharedKeys.v23157, maskMove230), (EN.Certificate.SharedKeys.v30738,
      maskMove751)]⟩,
     ⟨(blockIndex 42), (blockIndex 148), mark42, mark148, template182, [
       (EN.Certificate.SharedKeys.v23159, maskMove230), (EN.Certificate.SharedKeys.v30743,
       maskMove751)]⟩,
     ⟨(blockIndex 42), (blockIndex 149), mark42, mark149, template182, [
       (EN.Certificate.SharedKeys.v23160, maskMove230), (EN.Certificate.SharedKeys.v30740,
       maskMove751)]⟩,
     ⟨(blockIndex 42), (blockIndex 150), mark42, mark150, template182, [
       (EN.Certificate.SharedKeys.v23161, maskMove230), (EN.Certificate.SharedKeys.v30741,
       maskMove751)]⟩,
     ⟨(blockIndex 42), (blockIndex 151), mark42, mark151, template183, [
       (EN.Certificate.SharedKeys.v23374, maskMove245), (EN.Certificate.SharedKeys.v31190,
       maskMove760)]⟩,
     ⟨(blockIndex 42), (blockIndex 152), mark42, mark152, template183, [
       (EN.Certificate.SharedKeys.v23383, maskMove245), (EN.Certificate.SharedKeys.v31200,
       maskMove760)]⟩,
     ⟨(blockIndex 42), (blockIndex 153), mark42, mark153, template183, [
       (EN.Certificate.SharedKeys.v23384, maskMove246), (EN.Certificate.SharedKeys.v31201,
       maskMove761)]⟩,
     ⟨(blockIndex 42), (blockIndex 154), mark42, mark154, template183, [
       (EN.Certificate.SharedKeys.v23398, maskMove245), (EN.Certificate.SharedKeys.v31217,
       maskMove760)]⟩,
     ⟨(blockIndex 42), (blockIndex 155), mark42, mark155, template183, [
       (EN.Certificate.SharedKeys.v23403, maskMove245), (EN.Certificate.SharedKeys.v31228,
       maskMove760)]⟩,
     ⟨(blockIndex 42), (blockIndex 156), mark42, mark156, template183, [
       (EN.Certificate.SharedKeys.v23404, maskMove245), (EN.Certificate.SharedKeys.v31229,
       maskMove760)]⟩,
     ⟨(blockIndex 42), (blockIndex 157), mark42, mark157, template183, [
       (EN.Certificate.SharedKeys.v23405, maskMove245), (EN.Certificate.SharedKeys.v31223,
       maskMove760)]⟩,
     ⟨(blockIndex 42), (blockIndex 158), mark42, mark158, template183, [
       (EN.Certificate.SharedKeys.v23407, maskMove245), (EN.Certificate.SharedKeys.v31234,
       maskMove760)]⟩,
     ⟨(blockIndex 42), (blockIndex 159), mark42, mark159, template183, [
       (EN.Certificate.SharedKeys.v23408, maskMove245), (EN.Certificate.SharedKeys.v31231,
       maskMove760)]⟩,
     ⟨(blockIndex 42), (blockIndex 160), mark42, mark160, template183, [
       (EN.Certificate.SharedKeys.v23409, maskMove245), (EN.Certificate.SharedKeys.v31232,
       maskMove760)]⟩,
     ⟨(blockIndex 42), (blockIndex 161), mark42, mark161, template184, [
       (EN.Certificate.SharedKeys.v23452, maskMove254), (EN.Certificate.SharedKeys.v31252,
       maskMove765)]⟩,
     ⟨(blockIndex 42), (blockIndex 162), mark42, mark162, template184, [
       (EN.Certificate.SharedKeys.v23459, maskMove254), (EN.Certificate.SharedKeys.v31262,
       maskMove765)]⟩,
     ⟨(blockIndex 42), (blockIndex 163), mark42, mark163, template184, [
       (EN.Certificate.SharedKeys.v23460, maskMove256), (EN.Certificate.SharedKeys.v31263,
       maskMove766)]⟩,
     ⟨(blockIndex 42), (blockIndex 164), mark42, mark164, template184, [
       (EN.Certificate.SharedKeys.v23470, maskMove254), (EN.Certificate.SharedKeys.v31274,
       maskMove765)]⟩,
     ⟨(blockIndex 42), (blockIndex 165), mark42, mark165, template184, [
       (EN.Certificate.SharedKeys.v23460, maskMove257), (EN.Certificate.SharedKeys.v31254,
       maskMove767)]⟩,
     ⟨(blockIndex 42), (blockIndex 166), mark42, mark166, template184, [
       (EN.Certificate.SharedKeys.v23473, maskMove254), (EN.Certificate.SharedKeys.v31281,
       maskMove765)]⟩,
     ⟨(blockIndex 42), (blockIndex 167), mark42, mark167, template184, [
       (EN.Certificate.SharedKeys.v23474, maskMove254), (EN.Certificate.SharedKeys.v31282,
       maskMove765)]⟩,
     ⟨(blockIndex 42), (blockIndex 168), mark42, mark168, template184, [
       (EN.Certificate.SharedKeys.v23474, maskMove255), (EN.Certificate.SharedKeys.v31278,
       maskMove765)]⟩,
     ⟨(blockIndex 42), (blockIndex 169), mark42, mark169, template184, [
       (EN.Certificate.SharedKeys.v23476, maskMove254), (EN.Certificate.SharedKeys.v31287,
       maskMove765)]⟩,
     ⟨(blockIndex 42), (blockIndex 170), mark42, mark170, template184, [
       (EN.Certificate.SharedKeys.v23476, maskMove255), (EN.Certificate.SharedKeys.v31284,
       maskMove765)]⟩,
     ⟨(blockIndex 42), (blockIndex 171), mark42, mark171, template184, [
       (EN.Certificate.SharedKeys.v23477, maskMove254), (EN.Certificate.SharedKeys.v31285,
       maskMove765)]⟩,
     ⟨(blockIndex 42), (blockIndex 172), mark42, mark172, template185, [
       (EN.Certificate.SharedKeys.v06837, maskMove21)]⟩,
     ⟨(blockIndex 42), (blockIndex 173), mark42, mark173, template186, [
       (EN.Certificate.SharedKeys.v25090, maskMove291), (EN.Certificate.SharedKeys.v32424,
       maskMove826)]⟩,
     ⟨(blockIndex 42), (blockIndex 174), mark42, mark174, template185, [
       (EN.Certificate.SharedKeys.v06883, maskMove21)]⟩,
     ⟨(blockIndex 42), (blockIndex 175), mark42, mark175, template186, [
       (EN.Certificate.SharedKeys.v25104, maskMove291), (EN.Certificate.SharedKeys.v32433,
       maskMove826)]⟩,
     ⟨(blockIndex 42), (blockIndex 176), mark42, mark176, template185, [
       (EN.Certificate.SharedKeys.v06890, maskMove22)]⟩,
     ⟨(blockIndex 42), (blockIndex 177), mark42, mark177, template186, [
       (EN.Certificate.SharedKeys.v25105, maskMove292), (EN.Certificate.SharedKeys.v32434,
       maskMove827)]⟩,
     ⟨(blockIndex 42), (blockIndex 178), mark42, mark178, template185, [
       (EN.Certificate.SharedKeys.v06948, maskMove21)]⟩] (by checked_rfl)

end Representatives4896

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives4928


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0005

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 42), (blockIndex 179), mark42, mark179, template186, [
      (EN.Certificate.SharedKeys.v25097, maskMove291), (EN.Certificate.SharedKeys.v32447,
      maskMove826)]⟩,
     ⟨(blockIndex 42), (blockIndex 180), mark42, mark180, template185, [
       (EN.Certificate.SharedKeys.v06967, maskMove21)]⟩,
     ⟨(blockIndex 42), (blockIndex 181), mark42, mark181, template186, [
       (EN.Certificate.SharedKeys.v25114, maskMove291), (EN.Certificate.SharedKeys.v32459,
       maskMove826)]⟩,
     ⟨(blockIndex 42), (blockIndex 182), mark42, mark182, template185, [
       (EN.Certificate.SharedKeys.v06974, maskMove21)]⟩,
     ⟨(blockIndex 42), (blockIndex 183), mark42, mark183, template186, [
       (EN.Certificate.SharedKeys.v25115, maskMove291), (EN.Certificate.SharedKeys.v32460,
       maskMove826)]⟩,
     ⟨(blockIndex 42), (blockIndex 184), mark42, mark184, template185, [
       (EN.Certificate.SharedKeys.v06987, maskMove21)]⟩,
     ⟨(blockIndex 42), (blockIndex 185), mark42, mark185, template186, [
       (EN.Certificate.SharedKeys.v25118, maskMove291), (EN.Certificate.SharedKeys.v32462,
       maskMove826)]⟩,
     ⟨(blockIndex 42), (blockIndex 186), mark42, mark186, template186, [
       (EN.Certificate.SharedKeys.v25117, maskMove291), (EN.Certificate.SharedKeys.v32456,
       maskMove826)]⟩,
     ⟨(blockIndex 42), (blockIndex 187), mark42, mark187, template187, [
       (EN.Certificate.SharedKeys.v25274, maskMove296), (EN.Certificate.SharedKeys.v32482,
       maskMove830)]⟩,
     ⟨(blockIndex 42), (blockIndex 188), mark42, mark188, template187, [
       (EN.Certificate.SharedKeys.v25289, maskMove296), (EN.Certificate.SharedKeys.v32491,
       maskMove830)]⟩,
     ⟨(blockIndex 42), (blockIndex 189), mark42, mark189, template187, [
       (EN.Certificate.SharedKeys.v25290, maskMove298), (EN.Certificate.SharedKeys.v32492,
       maskMove831)]⟩,
     ⟨(blockIndex 42), (blockIndex 190), mark42, mark190, template187, [
       (EN.Certificate.SharedKeys.v25282, maskMove296), (EN.Certificate.SharedKeys.v32505,
       maskMove830)]⟩,
     ⟨(blockIndex 42), (blockIndex 191), mark42, mark191, template187, [
       (EN.Certificate.SharedKeys.v25282, maskMove297), (EN.Certificate.SharedKeys.v32473,
       maskMove830)]⟩,
     ⟨(blockIndex 42), (blockIndex 192), mark42, mark192, template187, [
       (EN.Certificate.SharedKeys.v25299, maskMove296), (EN.Certificate.SharedKeys.v32517,
       maskMove830)]⟩,
     ⟨(blockIndex 42), (blockIndex 193), mark42, mark193, template187, [
       (EN.Certificate.SharedKeys.v25300, maskMove296), (EN.Certificate.SharedKeys.v32518,
       maskMove830)]⟩,
     ⟨(blockIndex 42), (blockIndex 194), mark42, mark194, template187, [
       (EN.Certificate.SharedKeys.v25303, maskMove296), (EN.Certificate.SharedKeys.v32520,
       maskMove830)]⟩,
     ⟨(blockIndex 42), (blockIndex 195), mark42, mark195, template187, [
       (EN.Certificate.SharedKeys.v25302, maskMove296), (EN.Certificate.SharedKeys.v32514,
       maskMove830)]⟩,
     ⟨(blockIndex 42), (blockIndex 196), mark42, mark196, template188, [
       (EN.Certificate.SharedKeys.v25452, maskMove307), (EN.Certificate.SharedKeys.v32965,
       maskMove840)]⟩,
     ⟨(blockIndex 42), (blockIndex 197), mark42, mark197, template188, [
       (EN.Certificate.SharedKeys.v25462, maskMove305), (EN.Certificate.SharedKeys.v32975,
       maskMove840)]⟩,
     ⟨(blockIndex 42), (blockIndex 198), mark42, mark198, template188, [
       (EN.Certificate.SharedKeys.v25463, maskMove306), (EN.Certificate.SharedKeys.v32976,
       maskMove841)]⟩,
     ⟨(blockIndex 42), (blockIndex 199), mark42, mark199, template188, [
       (EN.Certificate.SharedKeys.v25461, maskMove307), (EN.Certificate.SharedKeys.v32991,
       maskMove840)]⟩,
     ⟨(blockIndex 42), (blockIndex 200), mark42, mark200, template188, [
       (EN.Certificate.SharedKeys.v25457, maskMove307), (EN.Certificate.SharedKeys.v33009,
       maskMove840)]⟩,
     ⟨(blockIndex 42), (blockIndex 201), mark42, mark201, template188, [
       (EN.Certificate.SharedKeys.v25458, maskMove307), (EN.Certificate.SharedKeys.v33010,
       maskMove840)]⟩,
     ⟨(blockIndex 42), (blockIndex 202), mark42, mark202, template188, [
       (EN.Certificate.SharedKeys.v25459, maskMove307), (EN.Certificate.SharedKeys.v32997,
       maskMove840)]⟩,
     ⟨(blockIndex 42), (blockIndex 203), mark42, mark203, template188, [
       (EN.Certificate.SharedKeys.v25466, maskMove307), (EN.Certificate.SharedKeys.v33012,
       maskMove840)]⟩,
     ⟨(blockIndex 42), (blockIndex 204), mark42, mark204, template188, [
       (EN.Certificate.SharedKeys.v25465, maskMove307), (EN.Certificate.SharedKeys.v33006,
       maskMove840)]⟩,
     ⟨(blockIndex 42), (blockIndex 205), mark42, mark205, template189, [
       (EN.Certificate.SharedKeys.v25534, maskMove310), (EN.Certificate.SharedKeys.v33034,
       maskMove845)]⟩,
     ⟨(blockIndex 42), (blockIndex 206), mark42, mark206, template189, [
       (EN.Certificate.SharedKeys.v25552, maskMove310), (EN.Certificate.SharedKeys.v33044,
       maskMove845)]⟩,
     ⟨(blockIndex 42), (blockIndex 207), mark42, mark207, template189, [
       (EN.Certificate.SharedKeys.v25553, maskMove311), (EN.Certificate.SharedKeys.v33045,
       maskMove846)]⟩,
     ⟨(blockIndex 42), (blockIndex 208), mark42, mark208, template189, [
       (EN.Certificate.SharedKeys.v25560, maskMove310), (EN.Certificate.SharedKeys.v33060,
       maskMove845)]⟩,
     ⟨(blockIndex 42), (blockIndex 209), mark42, mark209, template189, [
       (EN.Certificate.SharedKeys.v25543, maskMove310), (EN.Certificate.SharedKeys.v33024,
       maskMove845)]⟩,
     ⟨(blockIndex 42), (blockIndex 210), mark42, mark210, template189, [
       (EN.Certificate.SharedKeys.v25575, maskMove310), (EN.Certificate.SharedKeys.v33078,
       maskMove845)]⟩] (by checked_rfl)

end Representatives4928

namespace Representatives4960


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0005

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0006

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 42), (blockIndex 211), mark42, mark211, template189, [
      (EN.Certificate.SharedKeys.v25576, maskMove310), (EN.Certificate.SharedKeys.v33079,
      maskMove845)]⟩,
     ⟨(blockIndex 42), (blockIndex 212), mark42, mark212, template189, [
       (EN.Certificate.SharedKeys.v25571, maskMove310), (EN.Certificate.SharedKeys.v33066,
       maskMove845)]⟩,
     ⟨(blockIndex 42), (blockIndex 213), mark42, mark213, template189, [
       (EN.Certificate.SharedKeys.v25579, maskMove310), (EN.Certificate.SharedKeys.v33081,
       maskMove845)]⟩,
     ⟨(blockIndex 42), (blockIndex 214), mark42, mark214, template189, [
       (EN.Certificate.SharedKeys.v25578, maskMove310), (EN.Certificate.SharedKeys.v33075,
       maskMove845)]⟩,
     ⟨(blockIndex 42), (blockIndex 215), mark42, mark215, template190, [
       (EN.Certificate.SharedKeys.v28714, maskMove339), (EN.Certificate.SharedKeys.v33670,
       maskMove863)]⟩,
     ⟨(blockIndex 42), (blockIndex 216), mark42, mark216, template190, [
       (EN.Certificate.SharedKeys.v28724, maskMove339), (EN.Certificate.SharedKeys.v33681,
       maskMove863)]⟩,
     ⟨(blockIndex 42), (blockIndex 217), mark42, mark217, template190, [
       (EN.Certificate.SharedKeys.v28733, maskMove339), (EN.Certificate.SharedKeys.v33691,
       maskMove863)]⟩,
     ⟨(blockIndex 42), (blockIndex 218), mark42, mark218, template190, [
       (EN.Certificate.SharedKeys.v28741, maskMove339), (EN.Certificate.SharedKeys.v33708,
       maskMove863)]⟩,
     ⟨(blockIndex 42), (blockIndex 219), mark42, mark219, template190, [
       (EN.Certificate.SharedKeys.v28754, maskMove339), (EN.Certificate.SharedKeys.v33730,
       maskMove863)]⟩,
     ⟨(blockIndex 42), (blockIndex 220), mark42, mark220, template190, [
       (EN.Certificate.SharedKeys.v28755, maskMove339), (EN.Certificate.SharedKeys.v33731,
       maskMove863)]⟩,
     ⟨(blockIndex 42), (blockIndex 221), mark42, mark221, template190, [
       (EN.Certificate.SharedKeys.v28759, maskMove339), (EN.Certificate.SharedKeys.v33733,
       maskMove863)]⟩,
     ⟨(blockIndex 42), (blockIndex 222), mark42, mark222, template190, [
       (EN.Certificate.SharedKeys.v28757, maskMove339), (EN.Certificate.SharedKeys.v33715,
       maskMove863)]⟩,
     ⟨(blockIndex 42), (blockIndex 223), mark42, mark223, template190, [
       (EN.Certificate.SharedKeys.v28758, maskMove339), (EN.Certificate.SharedKeys.v33726,
       maskMove863)]⟩,
     ⟨(blockIndex 42), (blockIndex 224), mark42, mark224, template191, [
       (EN.Certificate.SharedKeys.v28847, maskMove341), (EN.Certificate.SharedKeys.v33761,
       maskMove865)]⟩,
     ⟨(blockIndex 42), (blockIndex 225), mark42, mark225, template191, [
       (EN.Certificate.SharedKeys.v28868, maskMove341), (EN.Certificate.SharedKeys.v33772,
       maskMove865)]⟩,
     ⟨(blockIndex 42), (blockIndex 226), mark42, mark226, template191, [
       (EN.Certificate.SharedKeys.v28877, maskMove341), (EN.Certificate.SharedKeys.v33782,
       maskMove865)]⟩,
     ⟨(blockIndex 42), (blockIndex 227), mark42, mark227, template191, [
       (EN.Certificate.SharedKeys.v28885, maskMove341), (EN.Certificate.SharedKeys.v33799,
       maskMove865)]⟩,
     ⟨(blockIndex 42), (blockIndex 228), mark42, mark228, template191, [
       (EN.Certificate.SharedKeys.v28858, maskMove341), (EN.Certificate.SharedKeys.v33749,
       maskMove865)]⟩,
     ⟨(blockIndex 42), (blockIndex 229), mark42, mark229, template191, [
       (EN.Certificate.SharedKeys.v28898, maskMove341), (EN.Certificate.SharedKeys.v33821,
       maskMove865)]⟩,
     ⟨(blockIndex 42), (blockIndex 230), mark42, mark230, template191, [
       (EN.Certificate.SharedKeys.v28899, maskMove341), (EN.Certificate.SharedKeys.v33822,
       maskMove865)]⟩,
     ⟨(blockIndex 42), (blockIndex 231), mark42, mark231, template191, [
       (EN.Certificate.SharedKeys.v28903, maskMove341), (EN.Certificate.SharedKeys.v33824,
       maskMove865)]⟩,
     ⟨(blockIndex 42), (blockIndex 232), mark42, mark232, template191, [
       (EN.Certificate.SharedKeys.v28901, maskMove341), (EN.Certificate.SharedKeys.v33806,
       maskMove865)]⟩,
     ⟨(blockIndex 42), (blockIndex 233), mark42, mark233, template191, [
       (EN.Certificate.SharedKeys.v28902, maskMove341), (EN.Certificate.SharedKeys.v33817,
       maskMove865)]⟩,
     ⟨(blockIndex 42), (blockIndex 234), mark42, mark234, template192, [
       (EN.Certificate.SharedKeys.v29419, maskMove345), (EN.Certificate.SharedKeys.v34204,
       maskMove871)]⟩,
     ⟨(blockIndex 42), (blockIndex 235), mark42, mark235, template192, [
       (EN.Certificate.SharedKeys.v29430, maskMove345), (EN.Certificate.SharedKeys.v34216,
       maskMove871)]⟩,
     ⟨(blockIndex 42), (blockIndex 236), mark42, mark236, template192, [
       (EN.Certificate.SharedKeys.v29440, maskMove345), (EN.Certificate.SharedKeys.v34227,
       maskMove871)]⟩,
     ⟨(blockIndex 42), (blockIndex 237), mark42, mark237, template192, [
       (EN.Certificate.SharedKeys.v29449, maskMove345), (EN.Certificate.SharedKeys.v34246,
       maskMove871)]⟩,
     ⟨(blockIndex 42), (blockIndex 238), mark42, mark238, template192, [
       (EN.Certificate.SharedKeys.v29470, maskMove345), (EN.Certificate.SharedKeys.v34276,
       maskMove871)]⟩,
     ⟨(blockIndex 42), (blockIndex 239), mark42, mark239, template192, [
       (EN.Certificate.SharedKeys.v29471, maskMove345), (EN.Certificate.SharedKeys.v34277,
       maskMove871)]⟩,
     ⟨(blockIndex 42), (blockIndex 240), mark42, mark240, template192, [
       (EN.Certificate.SharedKeys.v29464, maskMove345), (EN.Certificate.SharedKeys.v34254,
       maskMove871)]⟩,
     ⟨(blockIndex 42), (blockIndex 241), mark42, mark241, template192, [
       (EN.Certificate.SharedKeys.v29475, maskMove345), (EN.Certificate.SharedKeys.v34279,
       maskMove871)]⟩,
     ⟨(blockIndex 42), (blockIndex 242), mark42, mark242, template192, [
       (EN.Certificate.SharedKeys.v29473, maskMove345), (EN.Certificate.SharedKeys.v34261,
       maskMove871)]⟩] (by checked_rfl)

end Representatives4960

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives4992


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0006

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 42), (blockIndex 243), mark42, mark243, template192, [
      (EN.Certificate.SharedKeys.v29474, maskMove345), (EN.Certificate.SharedKeys.v34272,
      maskMove871)]⟩,
     ⟨(blockIndex 42), (blockIndex 244), mark42, mark244, template193, [
       (EN.Certificate.SharedKeys.v29576, maskMove347), (EN.Certificate.SharedKeys.v34309,
       maskMove874)]⟩,
     ⟨(blockIndex 42), (blockIndex 245), mark42, mark245, template193, [
       (EN.Certificate.SharedKeys.v29599, maskMove347), (EN.Certificate.SharedKeys.v34321,
       maskMove874)]⟩,
     ⟨(blockIndex 42), (blockIndex 246), mark42, mark246, template193, [
       (EN.Certificate.SharedKeys.v29609, maskMove347), (EN.Certificate.SharedKeys.v34332,
       maskMove874)]⟩,
     ⟨(blockIndex 42), (blockIndex 247), mark42, mark247, template193, [
       (EN.Certificate.SharedKeys.v29618, maskMove347), (EN.Certificate.SharedKeys.v34351,
       maskMove874)]⟩,
     ⟨(blockIndex 42), (blockIndex 248), mark42, mark248, template193, [
       (EN.Certificate.SharedKeys.v29588, maskMove347), (EN.Certificate.SharedKeys.v34296,
       maskMove874)]⟩,
     ⟨(blockIndex 42), (blockIndex 249), mark42, mark249, template193, [
       (EN.Certificate.SharedKeys.v29639, maskMove347), (EN.Certificate.SharedKeys.v34381,
       maskMove874)]⟩,
     ⟨(blockIndex 42), (blockIndex 250), mark42, mark250, template193, [
       (EN.Certificate.SharedKeys.v29640, maskMove347), (EN.Certificate.SharedKeys.v34382,
       maskMove874)]⟩,
     ⟨(blockIndex 42), (blockIndex 251), mark42, mark251, template193, [
       (EN.Certificate.SharedKeys.v29633, maskMove347), (EN.Certificate.SharedKeys.v34359,
       maskMove874)]⟩,
     ⟨(blockIndex 42), (blockIndex 252), mark42, mark252, template193, [
       (EN.Certificate.SharedKeys.v29644, maskMove347), (EN.Certificate.SharedKeys.v34384,
       maskMove874)]⟩,
     ⟨(blockIndex 42), (blockIndex 253), mark42, mark253, template193, [
       (EN.Certificate.SharedKeys.v29642, maskMove347), (EN.Certificate.SharedKeys.v34366,
       maskMove874)]⟩,
     ⟨(blockIndex 42), (blockIndex 254), mark42, mark254, template193, [
       (EN.Certificate.SharedKeys.v29643, maskMove347), (EN.Certificate.SharedKeys.v34377,
       maskMove874)]⟩,
     ⟨(blockIndex 42), (blockIndex 255), mark42, mark255, template201, [
       (EN.Certificate.SharedKeys.v28715, maskMove431), (EN.Certificate.SharedKeys.v33671,
       maskMove945)]⟩,
     ⟨(blockIndex 42), (blockIndex 256), mark42, mark256, template201, [
       (EN.Certificate.SharedKeys.v28734, maskMove431), (EN.Certificate.SharedKeys.v33692,
       maskMove945)]⟩,
     ⟨(blockIndex 42), (blockIndex 257), mark42, mark257, template201, [
       (EN.Certificate.SharedKeys.v28725, maskMove431), (EN.Certificate.SharedKeys.v33682,
       maskMove945)]⟩,
     ⟨(blockIndex 42), (blockIndex 258), mark42, mark258, template201, [
       (EN.Certificate.SharedKeys.v28742, maskMove431), (EN.Certificate.SharedKeys.v33709,
       maskMove945)]⟩,
     ⟨(blockIndex 42), (blockIndex 259), mark42, mark259, template201, [
       (EN.Certificate.SharedKeys.v28760, maskMove431), (EN.Certificate.SharedKeys.v33734,
       maskMove945)]⟩,
     ⟨(blockIndex 42), (blockIndex 260), mark42, mark260, template201, [
       (EN.Certificate.SharedKeys.v28755, maskMove431), (EN.Certificate.SharedKeys.v33731,
       maskMove945)]⟩,
     ⟨(blockIndex 42), (blockIndex 261), mark42, mark261, template201, [
       (EN.Certificate.SharedKeys.v28764, maskMove431), (EN.Certificate.SharedKeys.v33736,
       maskMove945)]⟩,
     ⟨(blockIndex 42), (blockIndex 262), mark42, mark262, template201, [
       (EN.Certificate.SharedKeys.v28762, maskMove431), (EN.Certificate.SharedKeys.v33716,
       maskMove945)]⟩,
     ⟨(blockIndex 42), (blockIndex 263), mark42, mark263, template201, [
       (EN.Certificate.SharedKeys.v28763, maskMove431), (EN.Certificate.SharedKeys.v33727,
       maskMove945)]⟩,
     ⟨(blockIndex 42), (blockIndex 264), mark42, mark264, template202, [
       (EN.Certificate.SharedKeys.v28848, maskMove433), (EN.Certificate.SharedKeys.v33762,
       maskMove947)]⟩,
     ⟨(blockIndex 42), (blockIndex 265), mark42, mark265, template202, [
       (EN.Certificate.SharedKeys.v28878, maskMove433), (EN.Certificate.SharedKeys.v33783,
       maskMove947)]⟩,
     ⟨(blockIndex 42), (blockIndex 266), mark42, mark266, template202, [
       (EN.Certificate.SharedKeys.v28869, maskMove433), (EN.Certificate.SharedKeys.v33773,
       maskMove947)]⟩,
     ⟨(blockIndex 42), (blockIndex 267), mark42, mark267, template202, [
       (EN.Certificate.SharedKeys.v28886, maskMove433), (EN.Certificate.SharedKeys.v33800,
       maskMove947)]⟩,
     ⟨(blockIndex 42), (blockIndex 268), mark42, mark268, template202, [
       (EN.Certificate.SharedKeys.v28859, maskMove433), (EN.Certificate.SharedKeys.v33750,
       maskMove947)]⟩,
     ⟨(blockIndex 42), (blockIndex 269), mark42, mark269, template202, [
       (EN.Certificate.SharedKeys.v28904, maskMove433), (EN.Certificate.SharedKeys.v33825,
       maskMove947)]⟩,
     ⟨(blockIndex 42), (blockIndex 270), mark42, mark270, template202, [
       (EN.Certificate.SharedKeys.v28899, maskMove433), (EN.Certificate.SharedKeys.v33822,
       maskMove947)]⟩,
     ⟨(blockIndex 42), (blockIndex 271), mark42, mark271, template202, [
       (EN.Certificate.SharedKeys.v28908, maskMove433), (EN.Certificate.SharedKeys.v33827,
       maskMove947)]⟩,
     ⟨(blockIndex 42), (blockIndex 272), mark42, mark272, template202, [
       (EN.Certificate.SharedKeys.v28906, maskMove433), (EN.Certificate.SharedKeys.v33807,
       maskMove947)]⟩,
     ⟨(blockIndex 42), (blockIndex 273), mark42, mark273, template202, [
       (EN.Certificate.SharedKeys.v28907, maskMove433), (EN.Certificate.SharedKeys.v33818,
       maskMove947)]⟩,
     ⟨(blockIndex 42), (blockIndex 274), mark42, mark274, template203, [
       (EN.Certificate.SharedKeys.v29420, maskMove439), (EN.Certificate.SharedKeys.v34205,
       maskMove953)]⟩] (by checked_rfl)

end Representatives4992

namespace Representatives5024


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0006

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 42), (blockIndex 275), mark42, mark275, template203, [
      (EN.Certificate.SharedKeys.v29441, maskMove439), (EN.Certificate.SharedKeys.v34228,
      maskMove953)]⟩,
     ⟨(blockIndex 42), (blockIndex 276), mark42, mark276, template203, [
       (EN.Certificate.SharedKeys.v29431, maskMove439), (EN.Certificate.SharedKeys.v34217,
       maskMove953)]⟩,
     ⟨(blockIndex 42), (blockIndex 277), mark42, mark277, template203, [
       (EN.Certificate.SharedKeys.v29450, maskMove439), (EN.Certificate.SharedKeys.v34247,
       maskMove953)]⟩,
     ⟨(blockIndex 42), (blockIndex 278), mark42, mark278, template203, [
       (EN.Certificate.SharedKeys.v29476, maskMove439), (EN.Certificate.SharedKeys.v34280,
       maskMove953)]⟩,
     ⟨(blockIndex 42), (blockIndex 279), mark42, mark279, template203, [
       (EN.Certificate.SharedKeys.v29471, maskMove439), (EN.Certificate.SharedKeys.v34277,
       maskMove953)]⟩,
     ⟨(blockIndex 42), (blockIndex 280), mark42, mark280, template203, [
       (EN.Certificate.SharedKeys.v29465, maskMove439), (EN.Certificate.SharedKeys.v34255,
       maskMove953)]⟩,
     ⟨(blockIndex 42), (blockIndex 281), mark42, mark281, template203, [
       (EN.Certificate.SharedKeys.v29480, maskMove439), (EN.Certificate.SharedKeys.v34282,
       maskMove953)]⟩,
     ⟨(blockIndex 42), (blockIndex 282), mark42, mark282, template203, [
       (EN.Certificate.SharedKeys.v29478, maskMove439), (EN.Certificate.SharedKeys.v34262,
       maskMove953)]⟩,
     ⟨(blockIndex 42), (blockIndex 283), mark42, mark283, template203, [
       (EN.Certificate.SharedKeys.v29479, maskMove439), (EN.Certificate.SharedKeys.v34273,
       maskMove953)]⟩,
     ⟨(blockIndex 42), (blockIndex 284), mark42, mark284, template204, [
       (EN.Certificate.SharedKeys.v29577, maskMove441), (EN.Certificate.SharedKeys.v34310,
       maskMove956)]⟩,
     ⟨(blockIndex 42), (blockIndex 285), mark42, mark285, template204, [
       (EN.Certificate.SharedKeys.v29610, maskMove441), (EN.Certificate.SharedKeys.v34333,
       maskMove956)]⟩,
     ⟨(blockIndex 42), (blockIndex 286), mark42, mark286, template204, [
       (EN.Certificate.SharedKeys.v29600, maskMove441), (EN.Certificate.SharedKeys.v34322,
       maskMove956)]⟩,
     ⟨(blockIndex 42), (blockIndex 287), mark42, mark287, template204, [
       (EN.Certificate.SharedKeys.v29619, maskMove441), (EN.Certificate.SharedKeys.v34352,
       maskMove956)]⟩,
     ⟨(blockIndex 42), (blockIndex 288), mark42, mark288, template204, [
       (EN.Certificate.SharedKeys.v29589, maskMove441), (EN.Certificate.SharedKeys.v34297,
       maskMove956)]⟩,
     ⟨(blockIndex 42), (blockIndex 289), mark42, mark289, template204, [
       (EN.Certificate.SharedKeys.v29645, maskMove441), (EN.Certificate.SharedKeys.v34385,
       maskMove956)]⟩,
     ⟨(blockIndex 42), (blockIndex 290), mark42, mark290, template204, [
       (EN.Certificate.SharedKeys.v29640, maskMove441), (EN.Certificate.SharedKeys.v34382,
       maskMove956)]⟩,
     ⟨(blockIndex 42), (blockIndex 291), mark42, mark291, template204, [
       (EN.Certificate.SharedKeys.v29634, maskMove441), (EN.Certificate.SharedKeys.v34360,
       maskMove956)]⟩,
     ⟨(blockIndex 42), (blockIndex 292), mark42, mark292, template204, [
       (EN.Certificate.SharedKeys.v29649, maskMove441), (EN.Certificate.SharedKeys.v34387,
       maskMove956)]⟩,
     ⟨(blockIndex 42), (blockIndex 293), mark42, mark293, template204, [
       (EN.Certificate.SharedKeys.v29647, maskMove441), (EN.Certificate.SharedKeys.v34367,
       maskMove956)]⟩,
     ⟨(blockIndex 42), (blockIndex 294), mark42, mark294, template204, [
       (EN.Certificate.SharedKeys.v29648, maskMove441), (EN.Certificate.SharedKeys.v34378,
       maskMove956)]⟩,
     ⟨(blockIndex 42), (blockIndex 295), mark42, mark295, template194, [
       (EN.Certificate.SharedKeys.v31545, maskMove461), (EN.Certificate.SharedKeys.v34467,
       maskMove981)]⟩,
     ⟨(blockIndex 42), (blockIndex 296), mark42, mark296, template194, [
       (EN.Certificate.SharedKeys.v31554, maskMove461), (EN.Certificate.SharedKeys.v34478,
       maskMove981)]⟩,
     ⟨(blockIndex 42), (blockIndex 297), mark42, mark297, template194, [
       (EN.Certificate.SharedKeys.v31555, maskMove462), (EN.Certificate.SharedKeys.v34479,
       maskMove982)]⟩,
     ⟨(blockIndex 42), (blockIndex 298), mark42, mark298, template194, [
       (EN.Certificate.SharedKeys.v31563, maskMove461), (EN.Certificate.SharedKeys.v34494,
       maskMove981)]⟩,
     ⟨(blockIndex 42), (blockIndex 299), mark42, mark299, template194, [
       (EN.Certificate.SharedKeys.v31574, maskMove461), (EN.Certificate.SharedKeys.v34514,
       maskMove981)]⟩,
     ⟨(blockIndex 42), (blockIndex 300), mark42, mark300, template194, [
       (EN.Certificate.SharedKeys.v31575, maskMove461), (EN.Certificate.SharedKeys.v34515,
       maskMove981)]⟩,
     ⟨(blockIndex 42), (blockIndex 301), mark42, mark301, template194, [
       (EN.Certificate.SharedKeys.v31580, maskMove461), (EN.Certificate.SharedKeys.v34517,
       maskMove981)]⟩,
     ⟨(blockIndex 42), (blockIndex 302), mark42, mark302, template194, [
       (EN.Certificate.SharedKeys.v31577, maskMove461), (EN.Certificate.SharedKeys.v34501,
       maskMove981)]⟩,
     ⟨(blockIndex 42), (blockIndex 303), mark42, mark303, template194, [
       (EN.Certificate.SharedKeys.v31578, maskMove461), (EN.Certificate.SharedKeys.v34502,
       maskMove982)]⟩,
     ⟨(blockIndex 42), (blockIndex 304), mark42, mark304, template194, [
       (EN.Certificate.SharedKeys.v31579, maskMove461), (EN.Certificate.SharedKeys.v34511,
       maskMove981)]⟩,
     ⟨(blockIndex 42), (blockIndex 305), mark42, mark305, template195, [
       (EN.Certificate.SharedKeys.v31597, maskMove465), (EN.Certificate.SharedKeys.v34539,
       maskMove985)]⟩,
     ⟨(blockIndex 42), (blockIndex 306), mark42, mark306, template195, [
       (EN.Certificate.SharedKeys.v31605, maskMove465), (EN.Certificate.SharedKeys.v34550,
       maskMove985)]⟩] (by checked_rfl)

end Representatives5024

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives5056


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part014

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0006

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 42), (blockIndex 307), mark42, mark307, template195, [
      (EN.Certificate.SharedKeys.v31606, maskMove466), (EN.Certificate.SharedKeys.v34551,
      maskMove986)]⟩,
     ⟨(blockIndex 42), (blockIndex 308), mark42, mark308, template195, [
       (EN.Certificate.SharedKeys.v31611, maskMove465), (EN.Certificate.SharedKeys.v34566,
       maskMove985)]⟩,
     ⟨(blockIndex 42), (blockIndex 309), mark42, mark309, template195, [
       (EN.Certificate.SharedKeys.v31599, maskMove467), (EN.Certificate.SharedKeys.v34529,
       maskMove985)]⟩,
     ⟨(blockIndex 42), (blockIndex 310), mark42, mark310, template195, [
       (EN.Certificate.SharedKeys.v31616, maskMove465), (EN.Certificate.SharedKeys.v34586,
       maskMove985)]⟩,
     ⟨(blockIndex 42), (blockIndex 311), mark42, mark311, template195, [
       (EN.Certificate.SharedKeys.v31617, maskMove465), (EN.Certificate.SharedKeys.v34587,
       maskMove985)]⟩,
     ⟨(blockIndex 42), (blockIndex 312), mark42, mark312, template195, [
       (EN.Certificate.SharedKeys.v31622, maskMove465), (EN.Certificate.SharedKeys.v34589,
       maskMove985)]⟩,
     ⟨(blockIndex 42), (blockIndex 313), mark42, mark313, template195, [
       (EN.Certificate.SharedKeys.v31619, maskMove465), (EN.Certificate.SharedKeys.v34573,
       maskMove985)]⟩,
     ⟨(blockIndex 42), (blockIndex 314), mark42, mark314, template195, [
       (EN.Certificate.SharedKeys.v31620, maskMove465), (EN.Certificate.SharedKeys.v34574,
       maskMove986)]⟩,
     ⟨(blockIndex 42), (blockIndex 315), mark42, mark315, template195, [
       (EN.Certificate.SharedKeys.v31621, maskMove465), (EN.Certificate.SharedKeys.v34583,
       maskMove985)]⟩,
     ⟨(blockIndex 42), (blockIndex 316), mark42, mark316, template196, [
       (EN.Certificate.SharedKeys.v31934, maskMove475), (EN.Certificate.SharedKeys.v34601,
       maskMove1001)]⟩,
     ⟨(blockIndex 42), (blockIndex 317), mark42, mark317, template196, [
       (EN.Certificate.SharedKeys.v31944, maskMove475), (EN.Certificate.SharedKeys.v34612,
       maskMove1001)]⟩,
     ⟨(blockIndex 42), (blockIndex 318), mark42, mark318, template196, [
       (EN.Certificate.SharedKeys.v31945, maskMove476), (EN.Certificate.SharedKeys.v34613,
       maskMove1002)]⟩,
     ⟨(blockIndex 42), (blockIndex 319), mark42, mark319, template196, [
       (EN.Certificate.SharedKeys.v31954, maskMove475), (EN.Certificate.SharedKeys.v34625,
       maskMove1001)]⟩,
     ⟨(blockIndex 42), (blockIndex 320), mark42, mark320, template196, [
       (EN.Certificate.SharedKeys.v31972, maskMove475), (EN.Certificate.SharedKeys.v34628,
       maskMove1001)]⟩,
     ⟨(blockIndex 42), (blockIndex 321), mark42, mark321, template196, [
       (EN.Certificate.SharedKeys.v31973, maskMove475), (EN.Certificate.SharedKeys.v34629,
       maskMove1001)]⟩,
     ⟨(blockIndex 42), (blockIndex 322), mark42, mark322, template196, [
       (EN.Certificate.SharedKeys.v31967, maskMove475), (EN.Certificate.SharedKeys.v34601,
       maskMove1003)]⟩,
     ⟨(blockIndex 42), (blockIndex 323), mark42, mark323, template196, [
       (EN.Certificate.SharedKeys.v31978, maskMove475), (EN.Certificate.SharedKeys.v34631,
       maskMove1001)]⟩,
     ⟨(blockIndex 42), (blockIndex 324), mark42, mark324, template196, [
       (EN.Certificate.SharedKeys.v31975, maskMove475), (EN.Certificate.SharedKeys.v34612,
       maskMove1003)]⟩,
     ⟨(blockIndex 42), (blockIndex 325), mark42, mark325, template196, [
       (EN.Certificate.SharedKeys.v31976, maskMove475), (EN.Certificate.SharedKeys.v34613,
       maskMove1004)]⟩,
     ⟨(blockIndex 42), (blockIndex 326), mark42, mark326, template196, [
       (EN.Certificate.SharedKeys.v31977, maskMove475), (EN.Certificate.SharedKeys.v34625,
       maskMove1003)]⟩,
     ⟨(blockIndex 42), (blockIndex 327), mark42, mark327, template197, [
       (EN.Certificate.SharedKeys.v31996, maskMove480), (EN.Certificate.SharedKeys.v34651,
       maskMove1009)]⟩,
     ⟨(blockIndex 42), (blockIndex 328), mark42, mark328, template197, [
       (EN.Certificate.SharedKeys.v32005, maskMove480), (EN.Certificate.SharedKeys.v34662,
       maskMove1009)]⟩,
     ⟨(blockIndex 42), (blockIndex 329), mark42, mark329, template197, [
       (EN.Certificate.SharedKeys.v32006, maskMove481), (EN.Certificate.SharedKeys.v34663,
       maskMove1010)]⟩,
     ⟨(blockIndex 42), (blockIndex 330), mark42, mark330, template197, [
       (EN.Certificate.SharedKeys.v32012, maskMove480), (EN.Certificate.SharedKeys.v34675,
       maskMove1009)]⟩,
     ⟨(blockIndex 42), (blockIndex 331), mark42, mark331, template197, [
       (EN.Certificate.SharedKeys.v31998, maskMove482), (EN.Certificate.SharedKeys.v34640,
       maskMove1009)]⟩,
     ⟨(blockIndex 42), (blockIndex 332), mark42, mark332, template197, [
       (EN.Certificate.SharedKeys.v32021, maskMove480), (EN.Certificate.SharedKeys.v34678,
       maskMove1009)]⟩,
     ⟨(blockIndex 42), (blockIndex 333), mark42, mark333, template197, [
       (EN.Certificate.SharedKeys.v32022, maskMove480), (EN.Certificate.SharedKeys.v34679,
       maskMove1009)]⟩,
     ⟨(blockIndex 42), (blockIndex 334), mark42, mark334, template197, [
       (EN.Certificate.SharedKeys.v32018, maskMove480), (EN.Certificate.SharedKeys.v34651,
       maskMove1011)]⟩,
     ⟨(blockIndex 42), (blockIndex 335), mark42, mark335, template197, [
       (EN.Certificate.SharedKeys.v32027, maskMove480), (EN.Certificate.SharedKeys.v34681,
       maskMove1009)]⟩,
     ⟨(blockIndex 42), (blockIndex 336), mark42, mark336, template197, [
       (EN.Certificate.SharedKeys.v32024, maskMove480), (EN.Certificate.SharedKeys.v34662,
       maskMove1011)]⟩,
     ⟨(blockIndex 42), (blockIndex 337), mark42, mark337, template197, [
       (EN.Certificate.SharedKeys.v32025, maskMove480), (EN.Certificate.SharedKeys.v34663,
       maskMove1012)]⟩,
     ⟨(blockIndex 42), (blockIndex 338), mark42, mark338, template197, [
       (EN.Certificate.SharedKeys.v32026, maskMove480), (EN.Certificate.SharedKeys.v34675,
       maskMove1011)]⟩] (by checked_rfl)

end Representatives5056

namespace Representatives5088


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0005

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 44), (blockIndex 44), mark44, mark44, template177, [
      (EN.Certificate.SharedKeys.v17449, maskMove155), (EN.Certificate.SharedKeys.v24450,
      maskMove692)]⟩,
     ⟨(blockIndex 44), (blockIndex 45), mark44, mark45, template177, [
       (EN.Certificate.SharedKeys.v17450, maskMove155), (EN.Certificate.SharedKeys.v24452,
       maskMove692)]⟩,
     ⟨(blockIndex 44), (blockIndex 67), mark44, mark67, template178, [
       (EN.Certificate.SharedKeys.v18824, maskMove166), (EN.Certificate.SharedKeys.v26420,
       maskMove699)]⟩,
     ⟨(blockIndex 44), (blockIndex 69), mark44, mark69, template178, [
       (EN.Certificate.SharedKeys.v18828, maskMove166), (EN.Certificate.SharedKeys.v26421,
       maskMove699)]⟩,
     ⟨(blockIndex 44), (blockIndex 70), mark44, mark70, template179, [
       (EN.Certificate.SharedKeys.v19668, maskMove175), (EN.Certificate.SharedKeys.v27125,
       maskMove704)]⟩,
     ⟨(blockIndex 44), (blockIndex 71), mark44, mark71, template179, [
       (EN.Certificate.SharedKeys.v19678, maskMove175), (EN.Certificate.SharedKeys.v27136,
       maskMove704)]⟩,
     ⟨(blockIndex 44), (blockIndex 72), mark44, mark72, template179, [
       (EN.Certificate.SharedKeys.v19687, maskMove175), (EN.Certificate.SharedKeys.v27155,
       maskMove704)]⟩,
     ⟨(blockIndex 44), (blockIndex 73), mark44, mark73, template179, [
       (EN.Certificate.SharedKeys.v19702, maskMove175), (EN.Certificate.SharedKeys.v27163,
       maskMove704)]⟩,
     ⟨(blockIndex 44), (blockIndex 74), mark44, mark74, template179, [
       (EN.Certificate.SharedKeys.v19708, maskMove175), (EN.Certificate.SharedKeys.v27170,
       maskMove704)]⟩,
     ⟨(blockIndex 44), (blockIndex 75), mark44, mark75, template179, [
       (EN.Certificate.SharedKeys.v19713, maskMove175), (EN.Certificate.SharedKeys.v27182,
       maskMove704)]⟩,
     ⟨(blockIndex 44), (blockIndex 76), mark44, mark76, template179, [
       (EN.Certificate.SharedKeys.v19717, maskMove175), (EN.Certificate.SharedKeys.v27176,
       maskMove704)]⟩,
     ⟨(blockIndex 44), (blockIndex 77), mark44, mark77, template179, [
       (EN.Certificate.SharedKeys.v19721, maskMove175), (EN.Certificate.SharedKeys.v27184,
       maskMove704)]⟩,
     ⟨(blockIndex 44), (blockIndex 78), mark44, mark78, template179, [
       (EN.Certificate.SharedKeys.v19722, maskMove175), (EN.Certificate.SharedKeys.v27183,
       maskMove704)]⟩,
     ⟨(blockIndex 44), (blockIndex 79), mark44, mark79, template180, [
       (EN.Certificate.SharedKeys.v19851, maskMove180), (EN.Certificate.SharedKeys.v27244,
       maskMove706)]⟩,
     ⟨(blockIndex 44), (blockIndex 80), mark44, mark80, template180, [
       (EN.Certificate.SharedKeys.v19859, maskMove180), (EN.Certificate.SharedKeys.v27254,
       maskMove706)]⟩,
     ⟨(blockIndex 44), (blockIndex 81), mark44, mark81, template180, [
       (EN.Certificate.SharedKeys.v19868, maskMove180), (EN.Certificate.SharedKeys.v27265,
       maskMove707)]⟩,
     ⟨(blockIndex 44), (blockIndex 82), mark44, mark82, template180, [
       (EN.Certificate.SharedKeys.v19880, maskMove180), (EN.Certificate.SharedKeys.v27271,
       maskMove706)]⟩,
     ⟨(blockIndex 44), (blockIndex 83), mark44, mark83, template180, [
       (EN.Certificate.SharedKeys.v19868, maskMove181), (EN.Certificate.SharedKeys.v27255,
       maskMove707)]⟩,
     ⟨(blockIndex 44), (blockIndex 84), mark44, mark84, template180, [
       (EN.Certificate.SharedKeys.v19884, maskMove180), (EN.Certificate.SharedKeys.v27276,
       maskMove706)]⟩,
     ⟨(blockIndex 44), (blockIndex 85), mark44, mark85, template180, [
       (EN.Certificate.SharedKeys.v19888, maskMove180), (EN.Certificate.SharedKeys.v27282,
       maskMove706)]⟩,
     ⟨(blockIndex 44), (blockIndex 86), mark44, mark86, template180, [
       (EN.Certificate.SharedKeys.v19888, maskMove181), (EN.Certificate.SharedKeys.v27277,
       maskMove707)]⟩,
     ⟨(blockIndex 44), (blockIndex 87), mark44, mark87, template180, [
       (EN.Certificate.SharedKeys.v19892, maskMove180), (EN.Certificate.SharedKeys.v27284,
       maskMove706)]⟩,
     ⟨(blockIndex 44), (blockIndex 88), mark44, mark88, template180, [
       (EN.Certificate.SharedKeys.v19892, maskMove181), (EN.Certificate.SharedKeys.v27283,
       maskMove706)]⟩,
     ⟨(blockIndex 44), (blockIndex 132), mark44, mark132, template181, [
       (EN.Certificate.SharedKeys.v22848, maskMove226), (EN.Certificate.SharedKeys.v30664,
       maskMove746)]⟩,
     ⟨(blockIndex 44), (blockIndex 133), mark44, mark133, template181, [
       (EN.Certificate.SharedKeys.v22857, maskMove226), (EN.Certificate.SharedKeys.v30674,
       maskMove746)]⟩,
     ⟨(blockIndex 44), (blockIndex 135), mark44, mark135, template181, [
       (EN.Certificate.SharedKeys.v22869, maskMove226), (EN.Certificate.SharedKeys.v30688,
       maskMove746)]⟩,
     ⟨(blockIndex 44), (blockIndex 136), mark44, mark136, template181, [
       (EN.Certificate.SharedKeys.v22874, maskMove226), (EN.Certificate.SharedKeys.v30694,
       maskMove746)]⟩,
     ⟨(blockIndex 44), (blockIndex 138), mark44, mark138, template181, [
       (EN.Certificate.SharedKeys.v22879, maskMove226), (EN.Certificate.SharedKeys.v30702,
       maskMove746)]⟩,
     ⟨(blockIndex 44), (blockIndex 139), mark44, mark139, template181, [
       (EN.Certificate.SharedKeys.v22880, maskMove226), (EN.Certificate.SharedKeys.v30700,
       maskMove746)]⟩,
     ⟨(blockIndex 44), (blockIndex 141), mark44, mark141, template182, [
       (EN.Certificate.SharedKeys.v23124, maskMove230), (EN.Certificate.SharedKeys.v30716,
       maskMove751)]⟩,
     ⟨(blockIndex 44), (blockIndex 142), mark44, mark142, template182, [
       (EN.Certificate.SharedKeys.v23134, maskMove230), (EN.Certificate.SharedKeys.v30726,
       maskMove751)]⟩,
     ⟨(blockIndex 44), (blockIndex 144), mark44, mark144, template182, [
       (EN.Certificate.SharedKeys.v23153, maskMove230), (EN.Certificate.SharedKeys.v30735,
       maskMove751)]⟩] (by checked_rfl)

end Representatives5088

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives5120


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0005

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 44), (blockIndex 145), mark44, mark145, template182, [
      (EN.Certificate.SharedKeys.v23142, maskMove230), (EN.Certificate.SharedKeys.v30718,
      maskMove753)]⟩,
     ⟨(blockIndex 44), (blockIndex 146), mark44, mark146, template182, [
       (EN.Certificate.SharedKeys.v23158, maskMove230), (EN.Certificate.SharedKeys.v30739,
       maskMove751)]⟩,
     ⟨(blockIndex 44), (blockIndex 148), mark44, mark148, template182, [
       (EN.Certificate.SharedKeys.v23163, maskMove230), (EN.Certificate.SharedKeys.v30746,
       maskMove751)]⟩,
     ⟨(blockIndex 44), (blockIndex 149), mark44, mark149, template182, [
       (EN.Certificate.SharedKeys.v23164, maskMove230), (EN.Certificate.SharedKeys.v30742,
       maskMove753)]⟩,
     ⟨(blockIndex 44), (blockIndex 151), mark44, mark151, template183, [
       (EN.Certificate.SharedKeys.v23376, maskMove245), (EN.Certificate.SharedKeys.v31191,
       maskMove760)]⟩,
     ⟨(blockIndex 44), (blockIndex 152), mark44, mark152, template183, [
       (EN.Certificate.SharedKeys.v23386, maskMove245), (EN.Certificate.SharedKeys.v31202,
       maskMove760)]⟩,
     ⟨(blockIndex 44), (blockIndex 154), mark44, mark154, template183, [
       (EN.Certificate.SharedKeys.v23400, maskMove245), (EN.Certificate.SharedKeys.v31218,
       maskMove760)]⟩,
     ⟨(blockIndex 44), (blockIndex 155), mark44, mark155, template183, [
       (EN.Certificate.SharedKeys.v23406, maskMove245), (EN.Certificate.SharedKeys.v31230,
       maskMove760)]⟩,
     ⟨(blockIndex 44), (blockIndex 157), mark44, mark157, template183, [
       (EN.Certificate.SharedKeys.v23411, maskMove245), (EN.Certificate.SharedKeys.v31224,
       maskMove760)]⟩,
     ⟨(blockIndex 44), (blockIndex 158), mark44, mark158, template183, [
       (EN.Certificate.SharedKeys.v23415, maskMove245), (EN.Certificate.SharedKeys.v31238,
       maskMove760)]⟩,
     ⟨(blockIndex 44), (blockIndex 159), mark44, mark159, template183, [
       (EN.Certificate.SharedKeys.v23416, maskMove245), (EN.Certificate.SharedKeys.v31236,
       maskMove760)]⟩,
     ⟨(blockIndex 44), (blockIndex 161), mark44, mark161, template184, [
       (EN.Certificate.SharedKeys.v23453, maskMove254), (EN.Certificate.SharedKeys.v31253,
       maskMove765)]⟩,
     ⟨(blockIndex 44), (blockIndex 162), mark44, mark162, template184, [
       (EN.Certificate.SharedKeys.v23461, maskMove254), (EN.Certificate.SharedKeys.v31264,
       maskMove765)]⟩,
     ⟨(blockIndex 44), (blockIndex 164), mark44, mark164, template184, [
       (EN.Certificate.SharedKeys.v23471, maskMove254), (EN.Certificate.SharedKeys.v31275,
       maskMove765)]⟩,
     ⟨(blockIndex 44), (blockIndex 165), mark44, mark165, template184, [
       (EN.Certificate.SharedKeys.v23461, maskMove257), (EN.Certificate.SharedKeys.v31255,
       maskMove767)]⟩,
     ⟨(blockIndex 44), (blockIndex 166), mark44, mark166, template184, [
       (EN.Certificate.SharedKeys.v23475, maskMove254), (EN.Certificate.SharedKeys.v31283,
       maskMove765)]⟩,
     ⟨(blockIndex 44), (blockIndex 168), mark44, mark168, template184, [
       (EN.Certificate.SharedKeys.v23475, maskMove257), (EN.Certificate.SharedKeys.v31279,
       maskMove765)]⟩,
     ⟨(blockIndex 44), (blockIndex 169), mark44, mark169, template184, [
       (EN.Certificate.SharedKeys.v23479, maskMove254), (EN.Certificate.SharedKeys.v31290,
       maskMove765)]⟩,
     ⟨(blockIndex 44), (blockIndex 170), mark44, mark170, template184, [
       (EN.Certificate.SharedKeys.v23479, maskMove255), (EN.Certificate.SharedKeys.v31286,
       maskMove767)]⟩,
     ⟨(blockIndex 44), (blockIndex 172), mark44, mark172, template185, [
       (EN.Certificate.SharedKeys.v06844, maskMove21)]⟩,
     ⟨(blockIndex 44), (blockIndex 173), mark44, mark173, template186, [
       (EN.Certificate.SharedKeys.v25091, maskMove291), (EN.Certificate.SharedKeys.v32425,
       maskMove826)]⟩,
     ⟨(blockIndex 44), (blockIndex 174), mark44, mark174, template185, [
       (EN.Certificate.SharedKeys.v06897, maskMove21)]⟩,
     ⟨(blockIndex 44), (blockIndex 175), mark44, mark175, template186, [
       (EN.Certificate.SharedKeys.v25106, maskMove291), (EN.Certificate.SharedKeys.v32435,
       maskMove826)]⟩,
     ⟨(blockIndex 44), (blockIndex 178), mark44, mark178, template185, [
       (EN.Certificate.SharedKeys.v06955, maskMove21)]⟩,
     ⟨(blockIndex 44), (blockIndex 179), mark44, mark179, template186, [
       (EN.Certificate.SharedKeys.v25098, maskMove291), (EN.Certificate.SharedKeys.v32448,
       maskMove826)]⟩,
     ⟨(blockIndex 44), (blockIndex 180), mark44, mark180, template185, [
       (EN.Certificate.SharedKeys.v06980, maskMove21)]⟩,
     ⟨(blockIndex 44), (blockIndex 181), mark44, mark181, template186, [
       (EN.Certificate.SharedKeys.v25116, maskMove291), (EN.Certificate.SharedKeys.v32461,
       maskMove826)]⟩,
     ⟨(blockIndex 44), (blockIndex 184), mark44, mark184, template185, [
       (EN.Certificate.SharedKeys.v07000, maskMove21)]⟩,
     ⟨(blockIndex 44), (blockIndex 185), mark44, mark185, template186, [
       (EN.Certificate.SharedKeys.v25121, maskMove291), (EN.Certificate.SharedKeys.v32464,
       maskMove826)]⟩,
     ⟨(blockIndex 44), (blockIndex 186), mark44, mark186, template186, [
       (EN.Certificate.SharedKeys.v25120, maskMove291), (EN.Certificate.SharedKeys.v32457,
       maskMove826)]⟩,
     ⟨(blockIndex 44), (blockIndex 187), mark44, mark187, template187, [
       (EN.Certificate.SharedKeys.v25275, maskMove296), (EN.Certificate.SharedKeys.v32483,
       maskMove830)]⟩,
     ⟨(blockIndex 44), (blockIndex 188), mark44, mark188, template187, [
       (EN.Certificate.SharedKeys.v25291, maskMove296), (EN.Certificate.SharedKeys.v32493,
       maskMove830)]⟩] (by checked_rfl)

end Representatives5120

namespace Representatives5152


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0005

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 44), (blockIndex 190), mark44, mark190, template187, [
      (EN.Certificate.SharedKeys.v25283, maskMove296), (EN.Certificate.SharedKeys.v32506,
      maskMove830)]⟩,
     ⟨(blockIndex 44), (blockIndex 191), mark44, mark191, template187, [
       (EN.Certificate.SharedKeys.v25283, maskMove297), (EN.Certificate.SharedKeys.v32474,
       maskMove830)]⟩,
     ⟨(blockIndex 44), (blockIndex 192), mark44, mark192, template187, [
       (EN.Certificate.SharedKeys.v25301, maskMove296), (EN.Certificate.SharedKeys.v32519,
       maskMove830)]⟩,
     ⟨(blockIndex 44), (blockIndex 194), mark44, mark194, template187, [
       (EN.Certificate.SharedKeys.v25306, maskMove296), (EN.Certificate.SharedKeys.v32522,
       maskMove830)]⟩,
     ⟨(blockIndex 44), (blockIndex 195), mark44, mark195, template187, [
       (EN.Certificate.SharedKeys.v25305, maskMove296), (EN.Certificate.SharedKeys.v32515,
       maskMove830)]⟩,
     ⟨(blockIndex 44), (blockIndex 196), mark44, mark196, template188, [
       (EN.Certificate.SharedKeys.v25454, maskMove307), (EN.Certificate.SharedKeys.v32966,
       maskMove840)]⟩,
     ⟨(blockIndex 44), (blockIndex 197), mark44, mark197, template188, [
       (EN.Certificate.SharedKeys.v25464, maskMove305), (EN.Certificate.SharedKeys.v32977,
       maskMove840)]⟩,
     ⟨(blockIndex 44), (blockIndex 199), mark44, mark199, template188, [
       (EN.Certificate.SharedKeys.v25470, maskMove305), (EN.Certificate.SharedKeys.v32992,
       maskMove840)]⟩,
     ⟨(blockIndex 44), (blockIndex 200), mark44, mark200, template188, [
       (EN.Certificate.SharedKeys.v25460, maskMove307), (EN.Certificate.SharedKeys.v33011,
       maskMove840)]⟩,
     ⟨(blockIndex 44), (blockIndex 202), mark44, mark202, template188, [
       (EN.Certificate.SharedKeys.v25468, maskMove307), (EN.Certificate.SharedKeys.v32998,
       maskMove840)]⟩,
     ⟨(blockIndex 44), (blockIndex 203), mark44, mark203, template188, [
       (EN.Certificate.SharedKeys.v25476, maskMove307), (EN.Certificate.SharedKeys.v33014,
       maskMove840)]⟩,
     ⟨(blockIndex 44), (blockIndex 204), mark44, mark204, template188, [
       (EN.Certificate.SharedKeys.v25475, maskMove307), (EN.Certificate.SharedKeys.v33007,
       maskMove840)]⟩,
     ⟨(blockIndex 44), (blockIndex 205), mark44, mark205, template189, [
       (EN.Certificate.SharedKeys.v25535, maskMove310), (EN.Certificate.SharedKeys.v33035,
       maskMove845)]⟩,
     ⟨(blockIndex 44), (blockIndex 206), mark44, mark206, template189, [
       (EN.Certificate.SharedKeys.v25554, maskMove310), (EN.Certificate.SharedKeys.v33046,
       maskMove845)]⟩,
     ⟨(blockIndex 44), (blockIndex 208), mark44, mark208, template189, [
       (EN.Certificate.SharedKeys.v25561, maskMove310), (EN.Certificate.SharedKeys.v33061,
       maskMove845)]⟩,
     ⟨(blockIndex 44), (blockIndex 209), mark44, mark209, template189, [
       (EN.Certificate.SharedKeys.v25544, maskMove310), (EN.Certificate.SharedKeys.v33025,
       maskMove845)]⟩,
     ⟨(blockIndex 44), (blockIndex 210), mark44, mark210, template189, [
       (EN.Certificate.SharedKeys.v25577, maskMove310), (EN.Certificate.SharedKeys.v33080,
       maskMove845)]⟩,
     ⟨(blockIndex 44), (blockIndex 212), mark44, mark212, template189, [
       (EN.Certificate.SharedKeys.v25572, maskMove310), (EN.Certificate.SharedKeys.v33067,
       maskMove845)]⟩,
     ⟨(blockIndex 44), (blockIndex 213), mark44, mark213, template189, [
       (EN.Certificate.SharedKeys.v25582, maskMove310), (EN.Certificate.SharedKeys.v33083,
       maskMove845)]⟩,
     ⟨(blockIndex 44), (blockIndex 214), mark44, mark214, template189, [
       (EN.Certificate.SharedKeys.v25581, maskMove310), (EN.Certificate.SharedKeys.v33076,
       maskMove845)]⟩,
     ⟨(blockIndex 44), (blockIndex 215), mark44, mark215, template190, [
       (EN.Certificate.SharedKeys.v28716, maskMove339), (EN.Certificate.SharedKeys.v33672,
       maskMove863)]⟩,
     ⟨(blockIndex 44), (blockIndex 216), mark44, mark216, template190, [
       (EN.Certificate.SharedKeys.v28726, maskMove339), (EN.Certificate.SharedKeys.v33683,
       maskMove863)]⟩,
     ⟨(blockIndex 44), (blockIndex 217), mark44, mark217, template190, [
       (EN.Certificate.SharedKeys.v28735, maskMove339), (EN.Certificate.SharedKeys.v33693,
       maskMove863)]⟩,
     ⟨(blockIndex 44), (blockIndex 218), mark44, mark218, template190, [
       (EN.Certificate.SharedKeys.v28743, maskMove339), (EN.Certificate.SharedKeys.v33710,
       maskMove863)]⟩,
     ⟨(blockIndex 44), (blockIndex 219), mark44, mark219, template190, [
       (EN.Certificate.SharedKeys.v28756, maskMove339), (EN.Certificate.SharedKeys.v33732,
       maskMove863)]⟩,
     ⟨(blockIndex 44), (blockIndex 220), mark44, mark220, template190, [
       (EN.Certificate.SharedKeys.v28761, maskMove339), (EN.Certificate.SharedKeys.v33735,
       maskMove863)]⟩,
     ⟨(blockIndex 44), (blockIndex 221), mark44, mark221, template190, [
       (EN.Certificate.SharedKeys.v28768, maskMove339), (EN.Certificate.SharedKeys.v33738,
       maskMove863)]⟩,
     ⟨(blockIndex 44), (blockIndex 222), mark44, mark222, template190, [
       (EN.Certificate.SharedKeys.v28766, maskMove339), (EN.Certificate.SharedKeys.v33717,
       maskMove863)]⟩,
     ⟨(blockIndex 44), (blockIndex 223), mark44, mark223, template190, [
       (EN.Certificate.SharedKeys.v28767, maskMove339), (EN.Certificate.SharedKeys.v33728,
       maskMove863)]⟩,
     ⟨(blockIndex 44), (blockIndex 224), mark44, mark224, template191, [
       (EN.Certificate.SharedKeys.v28849, maskMove341), (EN.Certificate.SharedKeys.v33763,
       maskMove865)]⟩,
     ⟨(blockIndex 44), (blockIndex 225), mark44, mark225, template191, [
       (EN.Certificate.SharedKeys.v28870, maskMove341), (EN.Certificate.SharedKeys.v33774,
       maskMove865)]⟩,
     ⟨(blockIndex 44), (blockIndex 226), mark44, mark226, template191, [
       (EN.Certificate.SharedKeys.v28879, maskMove341), (EN.Certificate.SharedKeys.v33784,
       maskMove865)]⟩] (by checked_rfl)

end Representatives5152

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives5184


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0005

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0006

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 44), (blockIndex 227), mark44, mark227, template191, [
      (EN.Certificate.SharedKeys.v28887, maskMove341), (EN.Certificate.SharedKeys.v33801,
      maskMove865)]⟩,
     ⟨(blockIndex 44), (blockIndex 228), mark44, mark228, template191, [
       (EN.Certificate.SharedKeys.v28860, maskMove341), (EN.Certificate.SharedKeys.v33751,
       maskMove865)]⟩,
     ⟨(blockIndex 44), (blockIndex 229), mark44, mark229, template191, [
       (EN.Certificate.SharedKeys.v28900, maskMove341), (EN.Certificate.SharedKeys.v33823,
       maskMove865)]⟩,
     ⟨(blockIndex 44), (blockIndex 230), mark44, mark230, template191, [
       (EN.Certificate.SharedKeys.v28905, maskMove341), (EN.Certificate.SharedKeys.v33826,
       maskMove865)]⟩,
     ⟨(blockIndex 44), (blockIndex 231), mark44, mark231, template191, [
       (EN.Certificate.SharedKeys.v28912, maskMove341), (EN.Certificate.SharedKeys.v33829,
       maskMove865)]⟩,
     ⟨(blockIndex 44), (blockIndex 232), mark44, mark232, template191, [
       (EN.Certificate.SharedKeys.v28910, maskMove341), (EN.Certificate.SharedKeys.v33808,
       maskMove865)]⟩,
     ⟨(blockIndex 44), (blockIndex 233), mark44, mark233, template191, [
       (EN.Certificate.SharedKeys.v28911, maskMove341), (EN.Certificate.SharedKeys.v33819,
       maskMove865)]⟩,
     ⟨(blockIndex 44), (blockIndex 234), mark44, mark234, template192, [
       (EN.Certificate.SharedKeys.v29421, maskMove345), (EN.Certificate.SharedKeys.v34206,
       maskMove871)]⟩,
     ⟨(blockIndex 44), (blockIndex 235), mark44, mark235, template192, [
       (EN.Certificate.SharedKeys.v29432, maskMove345), (EN.Certificate.SharedKeys.v34218,
       maskMove871)]⟩,
     ⟨(blockIndex 44), (blockIndex 236), mark44, mark236, template192, [
       (EN.Certificate.SharedKeys.v29442, maskMove345), (EN.Certificate.SharedKeys.v34229,
       maskMove871)]⟩,
     ⟨(blockIndex 44), (blockIndex 237), mark44, mark237, template192, [
       (EN.Certificate.SharedKeys.v29451, maskMove345), (EN.Certificate.SharedKeys.v34248,
       maskMove871)]⟩,
     ⟨(blockIndex 44), (blockIndex 238), mark44, mark238, template192, [
       (EN.Certificate.SharedKeys.v29472, maskMove345), (EN.Certificate.SharedKeys.v34278,
       maskMove871)]⟩,
     ⟨(blockIndex 44), (blockIndex 239), mark44, mark239, template192, [
       (EN.Certificate.SharedKeys.v29477, maskMove345), (EN.Certificate.SharedKeys.v34281,
       maskMove871)]⟩,
     ⟨(blockIndex 44), (blockIndex 240), mark44, mark240, template192, [
       (EN.Certificate.SharedKeys.v29466, maskMove345), (EN.Certificate.SharedKeys.v34256,
       maskMove871)]⟩,
     ⟨(blockIndex 44), (blockIndex 241), mark44, mark241, template192, [
       (EN.Certificate.SharedKeys.v29484, maskMove345), (EN.Certificate.SharedKeys.v34284,
       maskMove871)]⟩,
     ⟨(blockIndex 44), (blockIndex 242), mark44, mark242, template192, [
       (EN.Certificate.SharedKeys.v29482, maskMove345), (EN.Certificate.SharedKeys.v34263,
       maskMove871)]⟩,
     ⟨(blockIndex 44), (blockIndex 243), mark44, mark243, template192, [
       (EN.Certificate.SharedKeys.v29483, maskMove345), (EN.Certificate.SharedKeys.v34274,
       maskMove871)]⟩,
     ⟨(blockIndex 44), (blockIndex 244), mark44, mark244, template193, [
       (EN.Certificate.SharedKeys.v29578, maskMove347), (EN.Certificate.SharedKeys.v34311,
       maskMove874)]⟩,
     ⟨(blockIndex 44), (blockIndex 245), mark44, mark245, template193, [
       (EN.Certificate.SharedKeys.v29601, maskMove347), (EN.Certificate.SharedKeys.v34323,
       maskMove874)]⟩,
     ⟨(blockIndex 44), (blockIndex 246), mark44, mark246, template193, [
       (EN.Certificate.SharedKeys.v29611, maskMove347), (EN.Certificate.SharedKeys.v34334,
       maskMove874)]⟩,
     ⟨(blockIndex 44), (blockIndex 247), mark44, mark247, template193, [
       (EN.Certificate.SharedKeys.v29620, maskMove347), (EN.Certificate.SharedKeys.v34353,
       maskMove874)]⟩,
     ⟨(blockIndex 44), (blockIndex 248), mark44, mark248, template193, [
       (EN.Certificate.SharedKeys.v29590, maskMove347), (EN.Certificate.SharedKeys.v34298,
       maskMove874)]⟩,
     ⟨(blockIndex 44), (blockIndex 249), mark44, mark249, template193, [
       (EN.Certificate.SharedKeys.v29641, maskMove347), (EN.Certificate.SharedKeys.v34383,
       maskMove874)]⟩,
     ⟨(blockIndex 44), (blockIndex 250), mark44, mark250, template193, [
       (EN.Certificate.SharedKeys.v29646, maskMove347), (EN.Certificate.SharedKeys.v34386,
       maskMove874)]⟩,
     ⟨(blockIndex 44), (blockIndex 251), mark44, mark251, template193, [
       (EN.Certificate.SharedKeys.v29635, maskMove347), (EN.Certificate.SharedKeys.v34361,
       maskMove874)]⟩,
     ⟨(blockIndex 44), (blockIndex 252), mark44, mark252, template193, [
       (EN.Certificate.SharedKeys.v29653, maskMove347), (EN.Certificate.SharedKeys.v34389,
       maskMove874)]⟩,
     ⟨(blockIndex 44), (blockIndex 253), mark44, mark253, template193, [
       (EN.Certificate.SharedKeys.v29651, maskMove347), (EN.Certificate.SharedKeys.v34368,
       maskMove874)]⟩,
     ⟨(blockIndex 44), (blockIndex 254), mark44, mark254, template193, [
       (EN.Certificate.SharedKeys.v29652, maskMove347), (EN.Certificate.SharedKeys.v34379,
       maskMove874)]⟩,
     ⟨(blockIndex 44), (blockIndex 295), mark44, mark295, template194, [
       (EN.Certificate.SharedKeys.v31546, maskMove461), (EN.Certificate.SharedKeys.v34468,
       maskMove981)]⟩,
     ⟨(blockIndex 44), (blockIndex 296), mark44, mark296, template194, [
       (EN.Certificate.SharedKeys.v31556, maskMove461), (EN.Certificate.SharedKeys.v34480,
       maskMove981)]⟩,
     ⟨(blockIndex 44), (blockIndex 298), mark44, mark298, template194, [
       (EN.Certificate.SharedKeys.v31564, maskMove461), (EN.Certificate.SharedKeys.v34495,
       maskMove981)]⟩,
     ⟨(blockIndex 44), (blockIndex 299), mark44, mark299, template194, [
       (EN.Certificate.SharedKeys.v31576, maskMove461), (EN.Certificate.SharedKeys.v34516,
       maskMove981)]⟩] (by checked_rfl)

end Representatives5184

namespace Representatives5216


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part014

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0005

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0006

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 44), (blockIndex 301), mark44, mark301, template194, [
      (EN.Certificate.SharedKeys.v31584, maskMove461), (EN.Certificate.SharedKeys.v34519,
      maskMove981)]⟩,
     ⟨(blockIndex 44), (blockIndex 302), mark44, mark302, template194, [
       (EN.Certificate.SharedKeys.v31582, maskMove461), (EN.Certificate.SharedKeys.v34503,
       maskMove981)]⟩,
     ⟨(blockIndex 44), (blockIndex 304), mark44, mark304, template194, [
       (EN.Certificate.SharedKeys.v31583, maskMove461), (EN.Certificate.SharedKeys.v34512,
       maskMove981)]⟩,
     ⟨(blockIndex 44), (blockIndex 305), mark44, mark305, template195, [
       (EN.Certificate.SharedKeys.v31598, maskMove465), (EN.Certificate.SharedKeys.v34540,
       maskMove985)]⟩,
     ⟨(blockIndex 44), (blockIndex 306), mark44, mark306, template195, [
       (EN.Certificate.SharedKeys.v31607, maskMove465), (EN.Certificate.SharedKeys.v34552,
       maskMove985)]⟩,
     ⟨(blockIndex 44), (blockIndex 308), mark44, mark308, template195, [
       (EN.Certificate.SharedKeys.v31612, maskMove465), (EN.Certificate.SharedKeys.v34567,
       maskMove985)]⟩,
     ⟨(blockIndex 44), (blockIndex 309), mark44, mark309, template195, [
       (EN.Certificate.SharedKeys.v31600, maskMove467), (EN.Certificate.SharedKeys.v34530,
       maskMove985)]⟩,
     ⟨(blockIndex 44), (blockIndex 310), mark44, mark310, template195, [
       (EN.Certificate.SharedKeys.v31618, maskMove465), (EN.Certificate.SharedKeys.v34588,
       maskMove985)]⟩,
     ⟨(blockIndex 44), (blockIndex 312), mark44, mark312, template195, [
       (EN.Certificate.SharedKeys.v31625, maskMove465), (EN.Certificate.SharedKeys.v34591,
       maskMove985)]⟩,
     ⟨(blockIndex 44), (blockIndex 313), mark44, mark313, template195, [
       (EN.Certificate.SharedKeys.v31621, maskMove467), (EN.Certificate.SharedKeys.v34575,
       maskMove985)]⟩,
     ⟨(blockIndex 44), (blockIndex 315), mark44, mark315, template195, [
       (EN.Certificate.SharedKeys.v31624, maskMove465), (EN.Certificate.SharedKeys.v34584,
       maskMove985)]⟩,
     ⟨(blockIndex 44), (blockIndex 316), mark44, mark316, template196, [
       (EN.Certificate.SharedKeys.v31935, maskMove475), (EN.Certificate.SharedKeys.v34602,
       maskMove1001)]⟩,
     ⟨(blockIndex 44), (blockIndex 317), mark44, mark317, template196, [
       (EN.Certificate.SharedKeys.v31946, maskMove475), (EN.Certificate.SharedKeys.v34614,
       maskMove1001)]⟩,
     ⟨(blockIndex 44), (blockIndex 319), mark44, mark319, template196, [
       (EN.Certificate.SharedKeys.v31955, maskMove475), (EN.Certificate.SharedKeys.v34626,
       maskMove1001)]⟩,
     ⟨(blockIndex 44), (blockIndex 320), mark44, mark320, template196, [
       (EN.Certificate.SharedKeys.v31974, maskMove475), (EN.Certificate.SharedKeys.v34630,
       maskMove1001)]⟩,
     ⟨(blockIndex 44), (blockIndex 322), mark44, mark322, template196, [
       (EN.Certificate.SharedKeys.v31968, maskMove475), (EN.Certificate.SharedKeys.v34602,
       maskMove1003)]⟩,
     ⟨(blockIndex 44), (blockIndex 323), mark44, mark323, template196, [
       (EN.Certificate.SharedKeys.v31982, maskMove475), (EN.Certificate.SharedKeys.v34633,
       maskMove1001)]⟩,
     ⟨(blockIndex 44), (blockIndex 324), mark44, mark324, template196, [
       (EN.Certificate.SharedKeys.v31980, maskMove475), (EN.Certificate.SharedKeys.v34614,
       maskMove1003)]⟩,
     ⟨(blockIndex 44), (blockIndex 326), mark44, mark326, template196, [
       (EN.Certificate.SharedKeys.v31981, maskMove475), (EN.Certificate.SharedKeys.v34626,
       maskMove1003)]⟩,
     ⟨(blockIndex 44), (blockIndex 327), mark44, mark327, template197, [
       (EN.Certificate.SharedKeys.v31997, maskMove480), (EN.Certificate.SharedKeys.v34652,
       maskMove1009)]⟩,
     ⟨(blockIndex 44), (blockIndex 328), mark44, mark328, template197, [
       (EN.Certificate.SharedKeys.v32007, maskMove480), (EN.Certificate.SharedKeys.v34664,
       maskMove1009)]⟩,
     ⟨(blockIndex 44), (blockIndex 330), mark44, mark330, template197, [
       (EN.Certificate.SharedKeys.v32013, maskMove480), (EN.Certificate.SharedKeys.v34676,
       maskMove1009)]⟩,
     ⟨(blockIndex 44), (blockIndex 331), mark44, mark331, template197, [
       (EN.Certificate.SharedKeys.v31999, maskMove482), (EN.Certificate.SharedKeys.v34641,
       maskMove1009)]⟩,
     ⟨(blockIndex 44), (blockIndex 332), mark44, mark332, template197, [
       (EN.Certificate.SharedKeys.v32023, maskMove480), (EN.Certificate.SharedKeys.v34680,
       maskMove1009)]⟩,
     ⟨(blockIndex 44), (blockIndex 334), mark44, mark334, template197, [
       (EN.Certificate.SharedKeys.v32019, maskMove480), (EN.Certificate.SharedKeys.v34652,
       maskMove1011)]⟩,
     ⟨(blockIndex 44), (blockIndex 335), mark44, mark335, template197, [
       (EN.Certificate.SharedKeys.v32030, maskMove480), (EN.Certificate.SharedKeys.v34683,
       maskMove1009)]⟩,
     ⟨(blockIndex 44), (blockIndex 336), mark44, mark336, template197, [
       (EN.Certificate.SharedKeys.v32026, maskMove482), (EN.Certificate.SharedKeys.v34664,
       maskMove1011)]⟩,
     ⟨(blockIndex 44), (blockIndex 338), mark44, mark338, template197, [
       (EN.Certificate.SharedKeys.v32029, maskMove480), (EN.Certificate.SharedKeys.v34676,
       maskMove1011)]⟩,
     ⟨(blockIndex 45), (blockIndex 45), mark45, mark45, template177, [
       (EN.Certificate.SharedKeys.v17451, maskMove155), (EN.Certificate.SharedKeys.v24453,
       maskMove690)]⟩,
     ⟨(blockIndex 45), (blockIndex 67), mark45, mark67, template178, [
       (EN.Certificate.SharedKeys.v18825, maskMove166), (EN.Certificate.SharedKeys.v26425,
       maskMove699)]⟩,
     ⟨(blockIndex 45), (blockIndex 70), mark45, mark70, template179, [
       (EN.Certificate.SharedKeys.v19669, maskMove175), (EN.Certificate.SharedKeys.v27128,
       maskMove704)]⟩,
     ⟨(blockIndex 45), (blockIndex 71), mark45, mark71, template179, [
       (EN.Certificate.SharedKeys.v19679, maskMove175), (EN.Certificate.SharedKeys.v27139,
       maskMove704)]⟩] (by checked_rfl)

end Representatives5216

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives5248


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0005

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 45), (blockIndex 72), mark45, mark72, template179, [
      (EN.Certificate.SharedKeys.v19688, maskMove175), (EN.Certificate.SharedKeys.v27158,
      maskMove704)]⟩,
     ⟨(blockIndex 45), (blockIndex 73), mark45, mark73, template179, [
       (EN.Certificate.SharedKeys.v19703, maskMove175), (EN.Certificate.SharedKeys.v27166,
       maskMove704)]⟩,
     ⟨(blockIndex 45), (blockIndex 74), mark45, mark74, template179, [
       (EN.Certificate.SharedKeys.v19709, maskMove175), (EN.Certificate.SharedKeys.v27173,
       maskMove704)]⟩,
     ⟨(blockIndex 45), (blockIndex 75), mark45, mark75, template179, [
       (EN.Certificate.SharedKeys.v19714, maskMove175), (EN.Certificate.SharedKeys.v27188,
       maskMove704)]⟩,
     ⟨(blockIndex 45), (blockIndex 76), mark45, mark76, template179, [
       (EN.Certificate.SharedKeys.v19718, maskMove175), (EN.Certificate.SharedKeys.v27179,
       maskMove704)]⟩,
     ⟨(blockIndex 45), (blockIndex 77), mark45, mark77, template179, [
       (EN.Certificate.SharedKeys.v19723, maskMove175), (EN.Certificate.SharedKeys.v27193,
       maskMove704)]⟩,
     ⟨(blockIndex 45), (blockIndex 78), mark45, mark78, template179, [
       (EN.Certificate.SharedKeys.v19724, maskMove175), (EN.Certificate.SharedKeys.v27191,
       maskMove704)]⟩,
     ⟨(blockIndex 45), (blockIndex 79), mark45, mark79, template180, [
       (EN.Certificate.SharedKeys.v19852, maskMove180), (EN.Certificate.SharedKeys.v27246,
       maskMove706)]⟩,
     ⟨(blockIndex 45), (blockIndex 80), mark45, mark80, template180, [
       (EN.Certificate.SharedKeys.v19860, maskMove180), (EN.Certificate.SharedKeys.v27257,
       maskMove706)]⟩,
     ⟨(blockIndex 45), (blockIndex 81), mark45, mark81, template180, [
       (EN.Certificate.SharedKeys.v19869, maskMove180), (EN.Certificate.SharedKeys.v27268,
       maskMove707)]⟩,
     ⟨(blockIndex 45), (blockIndex 82), mark45, mark82, template180, [
       (EN.Certificate.SharedKeys.v19881, maskMove180), (EN.Certificate.SharedKeys.v27273,
       maskMove706)]⟩,
     ⟨(blockIndex 45), (blockIndex 83), mark45, mark83, template180, [
       (EN.Certificate.SharedKeys.v19870, maskMove181), (EN.Certificate.SharedKeys.v27258,
       maskMove707)]⟩,
     ⟨(blockIndex 45), (blockIndex 84), mark45, mark84, template180, [
       (EN.Certificate.SharedKeys.v19885, maskMove180), (EN.Certificate.SharedKeys.v27279,
       maskMove706)]⟩,
     ⟨(blockIndex 45), (blockIndex 85), mark45, mark85, template180, [
       (EN.Certificate.SharedKeys.v19889, maskMove180), (EN.Certificate.SharedKeys.v27285,
       maskMove707)]⟩,
     ⟨(blockIndex 45), (blockIndex 86), mark45, mark86, template180, [
       (EN.Certificate.SharedKeys.v19890, maskMove181), (EN.Certificate.SharedKeys.v27280,
       maskMove707)]⟩,
     ⟨(blockIndex 45), (blockIndex 87), mark45, mark87, template180, [
       (EN.Certificate.SharedKeys.v19893, maskMove180), (EN.Certificate.SharedKeys.v27288,
       maskMove706)]⟩,
     ⟨(blockIndex 45), (blockIndex 88), mark45, mark88, template180, [
       (EN.Certificate.SharedKeys.v19894, maskMove180), (EN.Certificate.SharedKeys.v27287,
       maskMove706)]⟩,
     ⟨(blockIndex 45), (blockIndex 132), mark45, mark132, template181, [
       (EN.Certificate.SharedKeys.v22849, maskMove226), (EN.Certificate.SharedKeys.v30667,
       maskMove746)]⟩,
     ⟨(blockIndex 45), (blockIndex 133), mark45, mark133, template181, [
       (EN.Certificate.SharedKeys.v22858, maskMove226), (EN.Certificate.SharedKeys.v30678,
       maskMove746)]⟩,
     ⟨(blockIndex 45), (blockIndex 135), mark45, mark135, template181, [
       (EN.Certificate.SharedKeys.v22870, maskMove226), (EN.Certificate.SharedKeys.v30691,
       maskMove746)]⟩,
     ⟨(blockIndex 45), (blockIndex 136), mark45, mark136, template181, [
       (EN.Certificate.SharedKeys.v22875, maskMove226), (EN.Certificate.SharedKeys.v30698,
       maskMove746)]⟩,
     ⟨(blockIndex 45), (blockIndex 138), mark45, mark138, template181, [
       (EN.Certificate.SharedKeys.v22881, maskMove226), (EN.Certificate.SharedKeys.v30709,
       maskMove746)]⟩,
     ⟨(blockIndex 45), (blockIndex 139), mark45, mark139, template181, [
       (EN.Certificate.SharedKeys.v22882, maskMove226), (EN.Certificate.SharedKeys.v30706,
       maskMove746)]⟩,
     ⟨(blockIndex 45), (blockIndex 141), mark45, mark141, template182, [
       (EN.Certificate.SharedKeys.v23125, maskMove230), (EN.Certificate.SharedKeys.v30719,
       maskMove751)]⟩,
     ⟨(blockIndex 45), (blockIndex 142), mark45, mark142, template182, [
       (EN.Certificate.SharedKeys.v23135, maskMove230), (EN.Certificate.SharedKeys.v30727,
       maskMove751)]⟩,
     ⟨(blockIndex 45), (blockIndex 144), mark45, mark144, template182, [
       (EN.Certificate.SharedKeys.v23154, maskMove230), (EN.Certificate.SharedKeys.v30736,
       maskMove751)]⟩,
     ⟨(blockIndex 45), (blockIndex 145), mark45, mark145, template182, [
       (EN.Certificate.SharedKeys.v23143, maskMove230), (EN.Certificate.SharedKeys.v30719,
       maskMove753)]⟩,
     ⟨(blockIndex 45), (blockIndex 146), mark45, mark146, template182, [
       (EN.Certificate.SharedKeys.v23159, maskMove230), (EN.Certificate.SharedKeys.v30743,
       maskMove751)]⟩,
     ⟨(blockIndex 45), (blockIndex 148), mark45, mark148, template182, [
       (EN.Certificate.SharedKeys.v23165, maskMove230), (EN.Certificate.SharedKeys.v30747,
       maskMove751)]⟩,
     ⟨(blockIndex 45), (blockIndex 149), mark45, mark149, template182, [
       (EN.Certificate.SharedKeys.v23166, maskMove230), (EN.Certificate.SharedKeys.v30743,
       maskMove753)]⟩,
     ⟨(blockIndex 45), (blockIndex 151), mark45, mark151, template183, [
       (EN.Certificate.SharedKeys.v23377, maskMove245), (EN.Certificate.SharedKeys.v31194,
       maskMove760)]⟩,
     ⟨(blockIndex 45), (blockIndex 152), mark45, mark152, template183, [
       (EN.Certificate.SharedKeys.v23387, maskMove245), (EN.Certificate.SharedKeys.v31206,
       maskMove760)]⟩] (by checked_rfl)

end Representatives5248

namespace Representatives5280


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0005

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 45), (blockIndex 154), mark45, mark154, template183, [
      (EN.Certificate.SharedKeys.v23401, maskMove245), (EN.Certificate.SharedKeys.v31221,
      maskMove760)]⟩,
     ⟨(blockIndex 45), (blockIndex 155), mark45, mark155, template183, [
       (EN.Certificate.SharedKeys.v23407, maskMove245), (EN.Certificate.SharedKeys.v31234,
       maskMove760)]⟩,
     ⟨(blockIndex 45), (blockIndex 157), mark45, mark157, template183, [
       (EN.Certificate.SharedKeys.v23412, maskMove245), (EN.Certificate.SharedKeys.v31227,
       maskMove760)]⟩,
     ⟨(blockIndex 45), (blockIndex 158), mark45, mark158, template183, [
       (EN.Certificate.SharedKeys.v23417, maskMove245), (EN.Certificate.SharedKeys.v31245,
       maskMove760)]⟩,
     ⟨(blockIndex 45), (blockIndex 159), mark45, mark159, template183, [
       (EN.Certificate.SharedKeys.v23418, maskMove245), (EN.Certificate.SharedKeys.v31242,
       maskMove760)]⟩,
     ⟨(blockIndex 45), (blockIndex 161), mark45, mark161, template184, [
       (EN.Certificate.SharedKeys.v23454, maskMove254), (EN.Certificate.SharedKeys.v31256,
       maskMove765)]⟩,
     ⟨(blockIndex 45), (blockIndex 162), mark45, mark162, template184, [
       (EN.Certificate.SharedKeys.v23462, maskMove254), (EN.Certificate.SharedKeys.v31265,
       maskMove765)]⟩,
     ⟨(blockIndex 45), (blockIndex 164), mark45, mark164, template184, [
       (EN.Certificate.SharedKeys.v23472, maskMove254), (EN.Certificate.SharedKeys.v31276,
       maskMove765)]⟩,
     ⟨(blockIndex 45), (blockIndex 165), mark45, mark165, template184, [
       (EN.Certificate.SharedKeys.v23463, maskMove257), (EN.Certificate.SharedKeys.v31256,
       maskMove767)]⟩,
     ⟨(blockIndex 45), (blockIndex 166), mark45, mark166, template184, [
       (EN.Certificate.SharedKeys.v23476, maskMove254), (EN.Certificate.SharedKeys.v31287,
       maskMove765)]⟩,
     ⟨(blockIndex 45), (blockIndex 168), mark45, mark168, template184, [
       (EN.Certificate.SharedKeys.v23477, maskMove257), (EN.Certificate.SharedKeys.v31280,
       maskMove765)]⟩,
     ⟨(blockIndex 45), (blockIndex 169), mark45, mark169, template184, [
       (EN.Certificate.SharedKeys.v23480, maskMove254), (EN.Certificate.SharedKeys.v31291,
       maskMove765)]⟩,
     ⟨(blockIndex 45), (blockIndex 170), mark45, mark170, template184, [
       (EN.Certificate.SharedKeys.v23481, maskMove254), (EN.Certificate.SharedKeys.v31287,
       maskMove767)]⟩,
     ⟨(blockIndex 45), (blockIndex 172), mark45, mark172, template185, [
       (EN.Certificate.SharedKeys.v06850, maskMove21)]⟩,
     ⟨(blockIndex 45), (blockIndex 173), mark45, mark173, template186, [
       (EN.Certificate.SharedKeys.v25093, maskMove291), (EN.Certificate.SharedKeys.v32426,
       maskMove826)]⟩,
     ⟨(blockIndex 45), (blockIndex 174), mark45, mark174, template185, [
       (EN.Certificate.SharedKeys.v06904, maskMove21)]⟩,
     ⟨(blockIndex 45), (blockIndex 175), mark45, mark175, template186, [
       (EN.Certificate.SharedKeys.v25108, maskMove291), (EN.Certificate.SharedKeys.v32436,
       maskMove826)]⟩,
     ⟨(blockIndex 45), (blockIndex 178), mark45, mark178, template185, [
       (EN.Certificate.SharedKeys.v06961, maskMove21)]⟩,
     ⟨(blockIndex 45), (blockIndex 179), mark45, mark179, template186, [
       (EN.Certificate.SharedKeys.v25100, maskMove291), (EN.Certificate.SharedKeys.v32449,
       maskMove826)]⟩,
     ⟨(blockIndex 45), (blockIndex 180), mark45, mark180, template185, [
       (EN.Certificate.SharedKeys.v06987, maskMove21)]⟩,
     ⟨(blockIndex 45), (blockIndex 181), mark45, mark181, template186, [
       (EN.Certificate.SharedKeys.v25118, maskMove291), (EN.Certificate.SharedKeys.v32462,
       maskMove826)]⟩,
     ⟨(blockIndex 45), (blockIndex 184), mark45, mark184, template185, [
       (EN.Certificate.SharedKeys.v07006, maskMove21)]⟩,
     ⟨(blockIndex 45), (blockIndex 185), mark45, mark185, template186, [
       (EN.Certificate.SharedKeys.v25124, maskMove291), (EN.Certificate.SharedKeys.v32465,
       maskMove826)]⟩,
     ⟨(blockIndex 45), (blockIndex 186), mark45, mark186, template186, [
       (EN.Certificate.SharedKeys.v25123, maskMove291), (EN.Certificate.SharedKeys.v32458,
       maskMove826)]⟩,
     ⟨(blockIndex 45), (blockIndex 187), mark45, mark187, template187, [
       (EN.Certificate.SharedKeys.v25277, maskMove296), (EN.Certificate.SharedKeys.v32484,
       maskMove830)]⟩,
     ⟨(blockIndex 45), (blockIndex 188), mark45, mark188, template187, [
       (EN.Certificate.SharedKeys.v25293, maskMove296), (EN.Certificate.SharedKeys.v32494,
       maskMove830)]⟩,
     ⟨(blockIndex 45), (blockIndex 190), mark45, mark190, template187, [
       (EN.Certificate.SharedKeys.v25285, maskMove296), (EN.Certificate.SharedKeys.v32507,
       maskMove830)]⟩,
     ⟨(blockIndex 45), (blockIndex 191), mark45, mark191, template187, [
       (EN.Certificate.SharedKeys.v25285, maskMove297), (EN.Certificate.SharedKeys.v32475,
       maskMove830)]⟩,
     ⟨(blockIndex 45), (blockIndex 192), mark45, mark192, template187, [
       (EN.Certificate.SharedKeys.v25303, maskMove296), (EN.Certificate.SharedKeys.v32520,
       maskMove830)]⟩,
     ⟨(blockIndex 45), (blockIndex 194), mark45, mark194, template187, [
       (EN.Certificate.SharedKeys.v25309, maskMove296), (EN.Certificate.SharedKeys.v32523,
       maskMove830)]⟩,
     ⟨(blockIndex 45), (blockIndex 195), mark45, mark195, template187, [
       (EN.Certificate.SharedKeys.v25308, maskMove296), (EN.Certificate.SharedKeys.v32516,
       maskMove830)]⟩,
     ⟨(blockIndex 45), (blockIndex 196), mark45, mark196, template188, [
       (EN.Certificate.SharedKeys.v25456, maskMove305), (EN.Certificate.SharedKeys.v32967,
       maskMove840)]⟩] (by checked_rfl)

end Representatives5280

end EN.Certificate.ReplayFlagActions.Block341
end
end
end
end

/- ENReplay.Batches.GroupedProofsBlock341.B0013 -/
section
section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives5312


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0005

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 45), (blockIndex 197), mark45, mark197, template188, [
      (EN.Certificate.SharedKeys.v25466, maskMove305), (EN.Certificate.SharedKeys.v32978,
      maskMove840)]⟩,
     ⟨(blockIndex 45), (blockIndex 199), mark45, mark199, template188, [
       (EN.Certificate.SharedKeys.v25472, maskMove305), (EN.Certificate.SharedKeys.v32993,
       maskMove840)]⟩,
     ⟨(blockIndex 45), (blockIndex 200), mark45, mark200, template188, [
       (EN.Certificate.SharedKeys.v25466, maskMove307), (EN.Certificate.SharedKeys.v33012,
       maskMove840)]⟩,
     ⟨(blockIndex 45), (blockIndex 202), mark45, mark202, template188, [
       (EN.Certificate.SharedKeys.v25472, maskMove307), (EN.Certificate.SharedKeys.v32999,
       maskMove840)]⟩,
     ⟨(blockIndex 45), (blockIndex 203), mark45, mark203, template188, [
       (EN.Certificate.SharedKeys.v25479, maskMove305), (EN.Certificate.SharedKeys.v33015,
       maskMove840)]⟩,
     ⟨(blockIndex 45), (blockIndex 204), mark45, mark204, template188, [
       (EN.Certificate.SharedKeys.v25478, maskMove305), (EN.Certificate.SharedKeys.v33008,
       maskMove840)]⟩,
     ⟨(blockIndex 45), (blockIndex 205), mark45, mark205, template189, [
       (EN.Certificate.SharedKeys.v25537, maskMove310), (EN.Certificate.SharedKeys.v33036,
       maskMove845)]⟩,
     ⟨(blockIndex 45), (blockIndex 206), mark45, mark206, template189, [
       (EN.Certificate.SharedKeys.v25556, maskMove310), (EN.Certificate.SharedKeys.v33047,
       maskMove845)]⟩,
     ⟨(blockIndex 45), (blockIndex 208), mark45, mark208, template189, [
       (EN.Certificate.SharedKeys.v25563, maskMove310), (EN.Certificate.SharedKeys.v33062,
       maskMove845)]⟩,
     ⟨(blockIndex 45), (blockIndex 209), mark45, mark209, template189, [
       (EN.Certificate.SharedKeys.v25546, maskMove310), (EN.Certificate.SharedKeys.v33026,
       maskMove845)]⟩,
     ⟨(blockIndex 45), (blockIndex 210), mark45, mark210, template189, [
       (EN.Certificate.SharedKeys.v25579, maskMove310), (EN.Certificate.SharedKeys.v33081,
       maskMove845)]⟩,
     ⟨(blockIndex 45), (blockIndex 212), mark45, mark212, template189, [
       (EN.Certificate.SharedKeys.v25574, maskMove310), (EN.Certificate.SharedKeys.v33068,
       maskMove845)]⟩,
     ⟨(blockIndex 45), (blockIndex 213), mark45, mark213, template189, [
       (EN.Certificate.SharedKeys.v25585, maskMove310), (EN.Certificate.SharedKeys.v33084,
       maskMove845)]⟩,
     ⟨(blockIndex 45), (blockIndex 214), mark45, mark214, template189, [
       (EN.Certificate.SharedKeys.v25584, maskMove310), (EN.Certificate.SharedKeys.v33077,
       maskMove845)]⟩,
     ⟨(blockIndex 45), (blockIndex 215), mark45, mark215, template190, [
       (EN.Certificate.SharedKeys.v28719, maskMove339), (EN.Certificate.SharedKeys.v33673,
       maskMove863)]⟩,
     ⟨(blockIndex 45), (blockIndex 216), mark45, mark216, template190, [
       (EN.Certificate.SharedKeys.v28729, maskMove339), (EN.Certificate.SharedKeys.v33684,
       maskMove863)]⟩,
     ⟨(blockIndex 45), (blockIndex 217), mark45, mark217, template190, [
       (EN.Certificate.SharedKeys.v28738, maskMove339), (EN.Certificate.SharedKeys.v33694,
       maskMove863)]⟩,
     ⟨(blockIndex 45), (blockIndex 218), mark45, mark218, template190, [
       (EN.Certificate.SharedKeys.v28746, maskMove339), (EN.Certificate.SharedKeys.v33711,
       maskMove863)]⟩,
     ⟨(blockIndex 45), (blockIndex 219), mark45, mark219, template190, [
       (EN.Certificate.SharedKeys.v28759, maskMove339), (EN.Certificate.SharedKeys.v33733,
       maskMove863)]⟩,
     ⟨(blockIndex 45), (blockIndex 220), mark45, mark220, template190, [
       (EN.Certificate.SharedKeys.v28764, maskMove339), (EN.Certificate.SharedKeys.v33736,
       maskMove863)]⟩,
     ⟨(blockIndex 45), (blockIndex 221), mark45, mark221, template190, [
       (EN.Certificate.SharedKeys.v28774, maskMove339), (EN.Certificate.SharedKeys.v33739,
       maskMove863)]⟩,
     ⟨(blockIndex 45), (blockIndex 222), mark45, mark222, template190, [
       (EN.Certificate.SharedKeys.v28771, maskMove339), (EN.Certificate.SharedKeys.v33718,
       maskMove863)]⟩,
     ⟨(blockIndex 45), (blockIndex 223), mark45, mark223, template190, [
       (EN.Certificate.SharedKeys.v28773, maskMove339), (EN.Certificate.SharedKeys.v33729,
       maskMove863)]⟩,
     ⟨(blockIndex 45), (blockIndex 224), mark45, mark224, template191, [
       (EN.Certificate.SharedKeys.v28852, maskMove341), (EN.Certificate.SharedKeys.v33764,
       maskMove865)]⟩,
     ⟨(blockIndex 45), (blockIndex 225), mark45, mark225, template191, [
       (EN.Certificate.SharedKeys.v28873, maskMove341), (EN.Certificate.SharedKeys.v33775,
       maskMove865)]⟩,
     ⟨(blockIndex 45), (blockIndex 226), mark45, mark226, template191, [
       (EN.Certificate.SharedKeys.v28882, maskMove341), (EN.Certificate.SharedKeys.v33785,
       maskMove865)]⟩,
     ⟨(blockIndex 45), (blockIndex 227), mark45, mark227, template191, [
       (EN.Certificate.SharedKeys.v28890, maskMove341), (EN.Certificate.SharedKeys.v33802,
       maskMove865)]⟩,
     ⟨(blockIndex 45), (blockIndex 228), mark45, mark228, template191, [
       (EN.Certificate.SharedKeys.v28863, maskMove341), (EN.Certificate.SharedKeys.v33752,
       maskMove865)]⟩,
     ⟨(blockIndex 45), (blockIndex 229), mark45, mark229, template191, [
       (EN.Certificate.SharedKeys.v28903, maskMove341), (EN.Certificate.SharedKeys.v33824,
       maskMove865)]⟩,
     ⟨(blockIndex 45), (blockIndex 230), mark45, mark230, template191, [
       (EN.Certificate.SharedKeys.v28908, maskMove341), (EN.Certificate.SharedKeys.v33827,
       maskMove865)]⟩,
     ⟨(blockIndex 45), (blockIndex 231), mark45, mark231, template191, [
       (EN.Certificate.SharedKeys.v28918, maskMove341), (EN.Certificate.SharedKeys.v33830,
       maskMove865)]⟩,
     ⟨(blockIndex 45), (blockIndex 232), mark45, mark232, template191, [
       (EN.Certificate.SharedKeys.v28915, maskMove341), (EN.Certificate.SharedKeys.v33809,
       maskMove865)]⟩] (by checked_rfl)

end Representatives5312

namespace Representatives5344


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0005

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0006

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 45), (blockIndex 233), mark45, mark233, template191, [
      (EN.Certificate.SharedKeys.v28917, maskMove341), (EN.Certificate.SharedKeys.v33820,
      maskMove865)]⟩,
     ⟨(blockIndex 45), (blockIndex 234), mark45, mark234, template192, [
       (EN.Certificate.SharedKeys.v29424, maskMove345), (EN.Certificate.SharedKeys.v34207,
       maskMove871)]⟩,
     ⟨(blockIndex 45), (blockIndex 235), mark45, mark235, template192, [
       (EN.Certificate.SharedKeys.v29435, maskMove345), (EN.Certificate.SharedKeys.v34219,
       maskMove871)]⟩,
     ⟨(blockIndex 45), (blockIndex 236), mark45, mark236, template192, [
       (EN.Certificate.SharedKeys.v29445, maskMove345), (EN.Certificate.SharedKeys.v34230,
       maskMove871)]⟩,
     ⟨(blockIndex 45), (blockIndex 237), mark45, mark237, template192, [
       (EN.Certificate.SharedKeys.v29454, maskMove345), (EN.Certificate.SharedKeys.v34249,
       maskMove871)]⟩,
     ⟨(blockIndex 45), (blockIndex 238), mark45, mark238, template192, [
       (EN.Certificate.SharedKeys.v29475, maskMove345), (EN.Certificate.SharedKeys.v34279,
       maskMove871)]⟩,
     ⟨(blockIndex 45), (blockIndex 239), mark45, mark239, template192, [
       (EN.Certificate.SharedKeys.v29480, maskMove345), (EN.Certificate.SharedKeys.v34282,
       maskMove871)]⟩,
     ⟨(blockIndex 45), (blockIndex 240), mark45, mark240, template192, [
       (EN.Certificate.SharedKeys.v29469, maskMove345), (EN.Certificate.SharedKeys.v34257,
       maskMove871)]⟩,
     ⟨(blockIndex 45), (blockIndex 241), mark45, mark241, template192, [
       (EN.Certificate.SharedKeys.v29490, maskMove345), (EN.Certificate.SharedKeys.v34285,
       maskMove871)]⟩,
     ⟨(blockIndex 45), (blockIndex 242), mark45, mark242, template192, [
       (EN.Certificate.SharedKeys.v29487, maskMove345), (EN.Certificate.SharedKeys.v34264,
       maskMove871)]⟩,
     ⟨(blockIndex 45), (blockIndex 243), mark45, mark243, template192, [
       (EN.Certificate.SharedKeys.v29489, maskMove345), (EN.Certificate.SharedKeys.v34275,
       maskMove871)]⟩,
     ⟨(blockIndex 45), (blockIndex 244), mark45, mark244, template193, [
       (EN.Certificate.SharedKeys.v29581, maskMove347), (EN.Certificate.SharedKeys.v34312,
       maskMove874)]⟩,
     ⟨(blockIndex 45), (blockIndex 245), mark45, mark245, template193, [
       (EN.Certificate.SharedKeys.v29604, maskMove347), (EN.Certificate.SharedKeys.v34324,
       maskMove874)]⟩,
     ⟨(blockIndex 45), (blockIndex 246), mark45, mark246, template193, [
       (EN.Certificate.SharedKeys.v29614, maskMove347), (EN.Certificate.SharedKeys.v34335,
       maskMove874)]⟩,
     ⟨(blockIndex 45), (blockIndex 247), mark45, mark247, template193, [
       (EN.Certificate.SharedKeys.v29623, maskMove347), (EN.Certificate.SharedKeys.v34354,
       maskMove874)]⟩,
     ⟨(blockIndex 45), (blockIndex 248), mark45, mark248, template193, [
       (EN.Certificate.SharedKeys.v29593, maskMove347), (EN.Certificate.SharedKeys.v34299,
       maskMove874)]⟩,
     ⟨(blockIndex 45), (blockIndex 249), mark45, mark249, template193, [
       (EN.Certificate.SharedKeys.v29644, maskMove347), (EN.Certificate.SharedKeys.v34384,
       maskMove874)]⟩,
     ⟨(blockIndex 45), (blockIndex 250), mark45, mark250, template193, [
       (EN.Certificate.SharedKeys.v29649, maskMove347), (EN.Certificate.SharedKeys.v34387,
       maskMove874)]⟩,
     ⟨(blockIndex 45), (blockIndex 251), mark45, mark251, template193, [
       (EN.Certificate.SharedKeys.v29638, maskMove347), (EN.Certificate.SharedKeys.v34362,
       maskMove874)]⟩,
     ⟨(blockIndex 45), (blockIndex 252), mark45, mark252, template193, [
       (EN.Certificate.SharedKeys.v29659, maskMove347), (EN.Certificate.SharedKeys.v34390,
       maskMove874)]⟩,
     ⟨(blockIndex 45), (blockIndex 253), mark45, mark253, template193, [
       (EN.Certificate.SharedKeys.v29656, maskMove347), (EN.Certificate.SharedKeys.v34369,
       maskMove874)]⟩,
     ⟨(blockIndex 45), (blockIndex 254), mark45, mark254, template193, [
       (EN.Certificate.SharedKeys.v29658, maskMove347), (EN.Certificate.SharedKeys.v34380,
       maskMove874)]⟩,
     ⟨(blockIndex 45), (blockIndex 295), mark45, mark295, template194, [
       (EN.Certificate.SharedKeys.v31549, maskMove461), (EN.Certificate.SharedKeys.v34469,
       maskMove981)]⟩,
     ⟨(blockIndex 45), (blockIndex 296), mark45, mark296, template194, [
       (EN.Certificate.SharedKeys.v31560, maskMove461), (EN.Certificate.SharedKeys.v34481,
       maskMove981)]⟩,
     ⟨(blockIndex 45), (blockIndex 298), mark45, mark298, template194, [
       (EN.Certificate.SharedKeys.v31567, maskMove461), (EN.Certificate.SharedKeys.v34496,
       maskMove981)]⟩,
     ⟨(blockIndex 45), (blockIndex 299), mark45, mark299, template194, [
       (EN.Certificate.SharedKeys.v31580, maskMove461), (EN.Certificate.SharedKeys.v34517,
       maskMove981)]⟩,
     ⟨(blockIndex 45), (blockIndex 301), mark45, mark301, template194, [
       (EN.Certificate.SharedKeys.v31591, maskMove461), (EN.Certificate.SharedKeys.v34520,
       maskMove981)]⟩,
     ⟨(blockIndex 45), (blockIndex 302), mark45, mark302, template194, [
       (EN.Certificate.SharedKeys.v31588, maskMove461), (EN.Certificate.SharedKeys.v34504,
       maskMove981)]⟩,
     ⟨(blockIndex 45), (blockIndex 304), mark45, mark304, template194, [
       (EN.Certificate.SharedKeys.v31590, maskMove461), (EN.Certificate.SharedKeys.v34513,
       maskMove981)]⟩,
     ⟨(blockIndex 45), (blockIndex 305), mark45, mark305, template195, [
       (EN.Certificate.SharedKeys.v31601, maskMove465), (EN.Certificate.SharedKeys.v34541,
       maskMove985)]⟩,
     ⟨(blockIndex 45), (blockIndex 306), mark45, mark306, template195, [
       (EN.Certificate.SharedKeys.v31608, maskMove465), (EN.Certificate.SharedKeys.v34553,
       maskMove985)]⟩,
     ⟨(blockIndex 45), (blockIndex 308), mark45, mark308, template195, [
       (EN.Certificate.SharedKeys.v31615, maskMove465), (EN.Certificate.SharedKeys.v34568,
       maskMove985)]⟩] (by checked_rfl)

end Representatives5344

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives5376


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part014

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0006

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 45), (blockIndex 309), mark45, mark309, template195, [
      (EN.Certificate.SharedKeys.v31601, maskMove467), (EN.Certificate.SharedKeys.v34531,
      maskMove985)]⟩,
     ⟨(blockIndex 45), (blockIndex 310), mark45, mark310, template195, [
       (EN.Certificate.SharedKeys.v31622, maskMove465), (EN.Certificate.SharedKeys.v34589,
       maskMove985)]⟩,
     ⟨(blockIndex 45), (blockIndex 312), mark45, mark312, template195, [
       (EN.Certificate.SharedKeys.v31626, maskMove465), (EN.Certificate.SharedKeys.v34592,
       maskMove985)]⟩,
     ⟨(blockIndex 45), (blockIndex 313), mark45, mark313, template195, [
       (EN.Certificate.SharedKeys.v31622, maskMove467), (EN.Certificate.SharedKeys.v34576,
       maskMove985)]⟩,
     ⟨(blockIndex 45), (blockIndex 315), mark45, mark315, template195, [
       (EN.Certificate.SharedKeys.v31625, maskMove467), (EN.Certificate.SharedKeys.v34585,
       maskMove985)]⟩,
     ⟨(blockIndex 45), (blockIndex 316), mark45, mark316, template196, [
       (EN.Certificate.SharedKeys.v31938, maskMove475), (EN.Certificate.SharedKeys.v34603,
       maskMove1001)]⟩,
     ⟨(blockIndex 45), (blockIndex 317), mark45, mark317, template196, [
       (EN.Certificate.SharedKeys.v31950, maskMove475), (EN.Certificate.SharedKeys.v34615,
       maskMove1001)]⟩,
     ⟨(blockIndex 45), (blockIndex 319), mark45, mark319, template196, [
       (EN.Certificate.SharedKeys.v31958, maskMove475), (EN.Certificate.SharedKeys.v34627,
       maskMove1001)]⟩,
     ⟨(blockIndex 45), (blockIndex 320), mark45, mark320, template196, [
       (EN.Certificate.SharedKeys.v31978, maskMove475), (EN.Certificate.SharedKeys.v34631,
       maskMove1001)]⟩,
     ⟨(blockIndex 45), (blockIndex 322), mark45, mark322, template196, [
       (EN.Certificate.SharedKeys.v31971, maskMove475), (EN.Certificate.SharedKeys.v34603,
       maskMove1003)]⟩,
     ⟨(blockIndex 45), (blockIndex 323), mark45, mark323, template196, [
       (EN.Certificate.SharedKeys.v31989, maskMove475), (EN.Certificate.SharedKeys.v34634,
       maskMove1001)]⟩,
     ⟨(blockIndex 45), (blockIndex 324), mark45, mark324, template196, [
       (EN.Certificate.SharedKeys.v31986, maskMove475), (EN.Certificate.SharedKeys.v34615,
       maskMove1003)]⟩,
     ⟨(blockIndex 45), (blockIndex 326), mark45, mark326, template196, [
       (EN.Certificate.SharedKeys.v31988, maskMove475), (EN.Certificate.SharedKeys.v34627,
       maskMove1003)]⟩,
     ⟨(blockIndex 45), (blockIndex 327), mark45, mark327, template197, [
       (EN.Certificate.SharedKeys.v32000, maskMove480), (EN.Certificate.SharedKeys.v34653,
       maskMove1009)]⟩,
     ⟨(blockIndex 45), (blockIndex 328), mark45, mark328, template197, [
       (EN.Certificate.SharedKeys.v32008, maskMove480), (EN.Certificate.SharedKeys.v34665,
       maskMove1009)]⟩,
     ⟨(blockIndex 45), (blockIndex 330), mark45, mark330, template197, [
       (EN.Certificate.SharedKeys.v32016, maskMove480), (EN.Certificate.SharedKeys.v34677,
       maskMove1009)]⟩,
     ⟨(blockIndex 45), (blockIndex 331), mark45, mark331, template197, [
       (EN.Certificate.SharedKeys.v32000, maskMove482), (EN.Certificate.SharedKeys.v34642,
       maskMove1009)]⟩,
     ⟨(blockIndex 45), (blockIndex 332), mark45, mark332, template197, [
       (EN.Certificate.SharedKeys.v32027, maskMove480), (EN.Certificate.SharedKeys.v34681,
       maskMove1009)]⟩,
     ⟨(blockIndex 45), (blockIndex 334), mark45, mark334, template197, [
       (EN.Certificate.SharedKeys.v32020, maskMove480), (EN.Certificate.SharedKeys.v34653,
       maskMove1011)]⟩,
     ⟨(blockIndex 45), (blockIndex 335), mark45, mark335, template197, [
       (EN.Certificate.SharedKeys.v32031, maskMove480), (EN.Certificate.SharedKeys.v34684,
       maskMove1009)]⟩,
     ⟨(blockIndex 45), (blockIndex 336), mark45, mark336, template197, [
       (EN.Certificate.SharedKeys.v32027, maskMove482), (EN.Certificate.SharedKeys.v34665,
       maskMove1011)]⟩,
     ⟨(blockIndex 45), (blockIndex 338), mark45, mark338, template197, [
       (EN.Certificate.SharedKeys.v32030, maskMove482), (EN.Certificate.SharedKeys.v34677,
       maskMove1011)]⟩,
     ⟨(blockIndex 70), (blockIndex 70), mark70, mark70, template205, [
       (EN.Certificate.SharedKeys.v20391, maskMove182), (EN.Certificate.SharedKeys.v30939,
       maskMove708)]⟩,
     ⟨(blockIndex 70), (blockIndex 71), mark70, mark71, template205, [
       (EN.Certificate.SharedKeys.v20394, maskMove182), (EN.Certificate.SharedKeys.v30940,
       maskMove708)]⟩,
     ⟨(blockIndex 70), (blockIndex 72), mark70, mark72, template205, [
       (EN.Certificate.SharedKeys.v20397, maskMove182), (EN.Certificate.SharedKeys.v30941,
       maskMove708)]⟩,
     ⟨(blockIndex 70), (blockIndex 73), mark70, mark73, template205, [
       (EN.Certificate.SharedKeys.v20398, maskMove182), (EN.Certificate.SharedKeys.v30942,
       maskMove708)]⟩,
     ⟨(blockIndex 70), (blockIndex 74), mark70, mark74, template205, [
       (EN.Certificate.SharedKeys.v20386, maskMove182), (EN.Certificate.SharedKeys.v30943,
       maskMove708)]⟩,
     ⟨(blockIndex 70), (blockIndex 75), mark70, mark75, template205, [
       (EN.Certificate.SharedKeys.v20392, maskMove182), (EN.Certificate.SharedKeys.v30945,
       maskMove708)]⟩,
     ⟨(blockIndex 70), (blockIndex 76), mark70, mark76, template205, [
       (EN.Certificate.SharedKeys.v20393, maskMove183), (EN.Certificate.SharedKeys.v30944,
       maskMove709)]⟩,
     ⟨(blockIndex 70), (blockIndex 77), mark70, mark77, template205, [
       (EN.Certificate.SharedKeys.v20395, maskMove182), (EN.Certificate.SharedKeys.v30947,
       maskMove708)]⟩,
     ⟨(blockIndex 70), (blockIndex 78), mark70, mark78, template205, [
       (EN.Certificate.SharedKeys.v20396, maskMove183), (EN.Certificate.SharedKeys.v30946,
       maskMove709)]⟩,
     ⟨(blockIndex 70), (blockIndex 79), mark70, mark79, template206, [
       (EN.Certificate.SharedKeys.v20995, maskMove184), (EN.Certificate.SharedKeys.v31095,
       maskMove711)]⟩] (by checked_rfl)

end Representatives5376

namespace Representatives5408


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0006

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 70), (blockIndex 80), mark70, mark80, template206, [
      (EN.Certificate.SharedKeys.v20996, maskMove184), (EN.Certificate.SharedKeys.v31096,
      maskMove711)]⟩,
     ⟨(blockIndex 70), (blockIndex 81), mark70, mark81, template206, [
       (EN.Certificate.SharedKeys.v20997, maskMove184), (EN.Certificate.SharedKeys.v31098,
       maskMove711)]⟩,
     ⟨(blockIndex 70), (blockIndex 82), mark70, mark82, template206, [
       (EN.Certificate.SharedKeys.v20998, maskMove184), (EN.Certificate.SharedKeys.v31099,
       maskMove711)]⟩,
     ⟨(blockIndex 70), (blockIndex 83), mark70, mark83, template206, [
       (EN.Certificate.SharedKeys.v20997, maskMove185), (EN.Certificate.SharedKeys.v31097,
       maskMove711)]⟩,
     ⟨(blockIndex 70), (blockIndex 84), mark70, mark84, template206, [
       (EN.Certificate.SharedKeys.v20999, maskMove184), (EN.Certificate.SharedKeys.v31100,
       maskMove711)]⟩,
     ⟨(blockIndex 70), (blockIndex 85), mark70, mark85, template206, [
       (EN.Certificate.SharedKeys.v21000, maskMove184), (EN.Certificate.SharedKeys.v31103,
       maskMove711)]⟩,
     ⟨(blockIndex 70), (blockIndex 86), mark70, mark86, template206, [
       (EN.Certificate.SharedKeys.v21000, maskMove185), (EN.Certificate.SharedKeys.v31101,
       maskMove711)]⟩,
     ⟨(blockIndex 70), (blockIndex 87), mark70, mark87, template206, [
       (EN.Certificate.SharedKeys.v21002, maskMove184), (EN.Certificate.SharedKeys.v31106,
       maskMove711)]⟩,
     ⟨(blockIndex 70), (blockIndex 88), mark70, mark88, template206, [
       (EN.Certificate.SharedKeys.v21002, maskMove185), (EN.Certificate.SharedKeys.v31104,
       maskMove711)]⟩,
     ⟨(blockIndex 70), (blockIndex 113), mark70, mark113, template207, [
       (EN.Certificate.SharedKeys.v26459, maskMove216), (EN.Certificate.SharedKeys.v36817,
       maskMove732)]⟩,
     ⟨(blockIndex 70), (blockIndex 114), mark70, mark114, template207, [
       (EN.Certificate.SharedKeys.v26460, maskMove216), (EN.Certificate.SharedKeys.v36818,
       maskMove732)]⟩,
     ⟨(blockIndex 70), (blockIndex 115), mark70, mark115, template207, [
       (EN.Certificate.SharedKeys.v26460, maskMove217), (EN.Certificate.SharedKeys.v36818,
       maskMove733)]⟩,
     ⟨(blockIndex 70), (blockIndex 116), mark70, mark116, template207, [
       (EN.Certificate.SharedKeys.v26461, maskMove216), (EN.Certificate.SharedKeys.v36819,
       maskMove732)]⟩,
     ⟨(blockIndex 70), (blockIndex 117), mark70, mark117, template207, [
       (EN.Certificate.SharedKeys.v26462, maskMove216), (EN.Certificate.SharedKeys.v36820,
       maskMove732)]⟩,
     ⟨(blockIndex 70), (blockIndex 118), mark70, mark118, template207, [
       (EN.Certificate.SharedKeys.v26462, maskMove217), (EN.Certificate.SharedKeys.v36820,
       maskMove733)]⟩,
     ⟨(blockIndex 70), (blockIndex 119), mark70, mark119, template207, [
       (EN.Certificate.SharedKeys.v26463, maskMove216), (EN.Certificate.SharedKeys.v36821,
       maskMove732)]⟩,
     ⟨(blockIndex 70), (blockIndex 120), mark70, mark120, template207, [
       (EN.Certificate.SharedKeys.v26464, maskMove216), (EN.Certificate.SharedKeys.v36822,
       maskMove732)]⟩,
     ⟨(blockIndex 70), (blockIndex 121), mark70, mark121, template207, [
       (EN.Certificate.SharedKeys.v26465, maskMove217), (EN.Certificate.SharedKeys.v36823,
       maskMove733)]⟩,
     ⟨(blockIndex 70), (blockIndex 122), mark70, mark122, template208, [
       (EN.Certificate.SharedKeys.v26905, maskMove218), (EN.Certificate.SharedKeys.v36909,
       maskMove734)]⟩,
     ⟨(blockIndex 70), (blockIndex 123), mark70, mark123, template208, [
       (EN.Certificate.SharedKeys.v26906, maskMove218), (EN.Certificate.SharedKeys.v36910,
       maskMove734)]⟩,
     ⟨(blockIndex 70), (blockIndex 124), mark70, mark124, template208, [
       (EN.Certificate.SharedKeys.v26907, maskMove218), (EN.Certificate.SharedKeys.v36911,
       maskMove734)]⟩,
     ⟨(blockIndex 70), (blockIndex 125), mark70, mark125, template208, [
       (EN.Certificate.SharedKeys.v26909, maskMove218), (EN.Certificate.SharedKeys.v36912,
       maskMove734)]⟩,
     ⟨(blockIndex 70), (blockIndex 126), mark70, mark126, template208, [
       (EN.Certificate.SharedKeys.v26908, maskMove218), (EN.Certificate.SharedKeys.v36910,
       maskMove735)]⟩,
     ⟨(blockIndex 70), (blockIndex 127), mark70, mark127, template208, [
       (EN.Certificate.SharedKeys.v26910, maskMove218), (EN.Certificate.SharedKeys.v36913,
       maskMove734)]⟩,
     ⟨(blockIndex 70), (blockIndex 128), mark70, mark128, template208, [
       (EN.Certificate.SharedKeys.v26911, maskMove218), (EN.Certificate.SharedKeys.v36914,
       maskMove734)]⟩,
     ⟨(blockIndex 70), (blockIndex 129), mark70, mark129, template208, [
       (EN.Certificate.SharedKeys.v26912, maskMove218), (EN.Certificate.SharedKeys.v36913,
       maskMove735)]⟩,
     ⟨(blockIndex 70), (blockIndex 130), mark70, mark130, template208, [
       (EN.Certificate.SharedKeys.v26914, maskMove218), (EN.Certificate.SharedKeys.v36916,
       maskMove734)]⟩,
     ⟨(blockIndex 70), (blockIndex 131), mark70, mark131, template208, [
       (EN.Certificate.SharedKeys.v26916, maskMove218), (EN.Certificate.SharedKeys.v36916,
       maskMove735)]⟩,
     ⟨(blockIndex 70), (blockIndex 132), mark70, mark132, template209, [
       (EN.Certificate.SharedKeys.v26466, maskMove258), (EN.Certificate.SharedKeys.v36825,
       maskMove768)]⟩,
     ⟨(blockIndex 70), (blockIndex 134), mark70, mark134, template209, [
       (EN.Certificate.SharedKeys.v26467, maskMove258), (EN.Certificate.SharedKeys.v36826,
       maskMove768)]⟩,
     ⟨(blockIndex 70), (blockIndex 135), mark70, mark135, template209, [
       (EN.Certificate.SharedKeys.v26468, maskMove258), (EN.Certificate.SharedKeys.v36827,
       maskMove768)]⟩,
     ⟨(blockIndex 70), (blockIndex 136), mark70, mark136, template209, [
       (EN.Certificate.SharedKeys.v26469, maskMove258), (EN.Certificate.SharedKeys.v36828,
       maskMove768)]⟩] (by checked_rfl)

end Representatives5408

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives5440


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0006

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 70), (blockIndex 137), mark70, mark137, template209, [
      (EN.Certificate.SharedKeys.v26473, maskMove258), (EN.Certificate.SharedKeys.v36832,
      maskMove768)]⟩,
     ⟨(blockIndex 70), (blockIndex 138), mark70, mark138, template209, [
       (EN.Certificate.SharedKeys.v26470, maskMove258), (EN.Certificate.SharedKeys.v36830,
       maskMove768)]⟩,
     ⟨(blockIndex 70), (blockIndex 139), mark70, mark139, template209, [
       (EN.Certificate.SharedKeys.v26471, maskMove258), (EN.Certificate.SharedKeys.v36829,
       maskMove768)]⟩,
     ⟨(blockIndex 70), (blockIndex 140), mark70, mark140, template209, [
       (EN.Certificate.SharedKeys.v26475, maskMove258), (EN.Certificate.SharedKeys.v36834,
       maskMove768)]⟩,
     ⟨(blockIndex 70), (blockIndex 141), mark70, mark141, template210, [
       (EN.Certificate.SharedKeys.v26917, maskMove260), (EN.Certificate.SharedKeys.v36918,
       maskMove770)]⟩,
     ⟨(blockIndex 70), (blockIndex 142), mark70, mark142, template210, [
       (EN.Certificate.SharedKeys.v26906, maskMove260), (EN.Certificate.SharedKeys.v36910,
       maskMove770)]⟩,
     ⟨(blockIndex 70), (blockIndex 143), mark70, mark143, template210, [
       (EN.Certificate.SharedKeys.v26918, maskMove260), (EN.Certificate.SharedKeys.v36920,
       maskMove770)]⟩,
     ⟨(blockIndex 70), (blockIndex 144), mark70, mark144, template210, [
       (EN.Certificate.SharedKeys.v26920, maskMove260), (EN.Certificate.SharedKeys.v36921,
       maskMove770)]⟩,
     ⟨(blockIndex 70), (blockIndex 145), mark70, mark145, template210, [
       (EN.Certificate.SharedKeys.v26919, maskMove260), (EN.Certificate.SharedKeys.v36919,
       maskMove770)]⟩,
     ⟨(blockIndex 70), (blockIndex 146), mark70, mark146, template210, [
       (EN.Certificate.SharedKeys.v26921, maskMove260), (EN.Certificate.SharedKeys.v36922,
       maskMove770)]⟩,
     ⟨(blockIndex 70), (blockIndex 147), mark70, mark147, template210, [
       (EN.Certificate.SharedKeys.v26925, maskMove260), (EN.Certificate.SharedKeys.v36926,
       maskMove770)]⟩,
     ⟨(blockIndex 70), (blockIndex 148), mark70, mark148, template210, [
       (EN.Certificate.SharedKeys.v26922, maskMove260), (EN.Certificate.SharedKeys.v36924,
       maskMove770)]⟩,
     ⟨(blockIndex 70), (blockIndex 149), mark70, mark149, template210, [
       (EN.Certificate.SharedKeys.v26923, maskMove260), (EN.Certificate.SharedKeys.v36923,
       maskMove770)]⟩,
     ⟨(blockIndex 70), (blockIndex 150), mark70, mark150, template210, [
       (EN.Certificate.SharedKeys.v26927, maskMove260), (EN.Certificate.SharedKeys.v36928,
       maskMove770)]⟩,
     ⟨(blockIndex 70), (blockIndex 151), mark70, mark151, template211, [
       (EN.Certificate.SharedKeys.v28965, maskMove263), (EN.Certificate.SharedKeys.v37924,
       maskMove776)]⟩,
     ⟨(blockIndex 70), (blockIndex 152), mark70, mark152, template211, [
       (EN.Certificate.SharedKeys.v28969, maskMove263), (EN.Certificate.SharedKeys.v37925,
       maskMove776)]⟩,
     ⟨(blockIndex 70), (blockIndex 153), mark70, mark153, template211, [
       (EN.Certificate.SharedKeys.v28973, maskMove263), (EN.Certificate.SharedKeys.v37926,
       maskMove776)]⟩,
     ⟨(blockIndex 70), (blockIndex 154), mark70, mark154, template211, [
       (EN.Certificate.SharedKeys.v28974, maskMove263), (EN.Certificate.SharedKeys.v37927,
       maskMove776)]⟩,
     ⟨(blockIndex 70), (blockIndex 155), mark70, mark155, template211, [
       (EN.Certificate.SharedKeys.v28958, maskMove263), (EN.Certificate.SharedKeys.v37928,
       maskMove776)]⟩,
     ⟨(blockIndex 70), (blockIndex 156), mark70, mark156, template211, [
       (EN.Certificate.SharedKeys.v28966, maskMove263), (EN.Certificate.SharedKeys.v37930,
       maskMove776)]⟩,
     ⟨(blockIndex 70), (blockIndex 157), mark70, mark157, template211, [
       (EN.Certificate.SharedKeys.v28967, maskMove263), (EN.Certificate.SharedKeys.v37929,
       maskMove776)]⟩,
     ⟨(blockIndex 70), (blockIndex 158), mark70, mark158, template211, [
       (EN.Certificate.SharedKeys.v28970, maskMove263), (EN.Certificate.SharedKeys.v37933,
       maskMove776)]⟩,
     ⟨(blockIndex 70), (blockIndex 159), mark70, mark159, template211, [
       (EN.Certificate.SharedKeys.v28971, maskMove263), (EN.Certificate.SharedKeys.v37932,
       maskMove776)]⟩,
     ⟨(blockIndex 70), (blockIndex 160), mark70, mark160, template211, [
       (EN.Certificate.SharedKeys.v28975, maskMove263), (EN.Certificate.SharedKeys.v37935,
       maskMove776)]⟩,
     ⟨(blockIndex 70), (blockIndex 161), mark70, mark161, template212, [
       (EN.Certificate.SharedKeys.v30827, maskMove267), (EN.Certificate.SharedKeys.v37979,
       maskMove782)]⟩,
     ⟨(blockIndex 70), (blockIndex 162), mark70, mark162, template212, [
       (EN.Certificate.SharedKeys.v30828, maskMove267), (EN.Certificate.SharedKeys.v37980,
       maskMove782)]⟩,
     ⟨(blockIndex 70), (blockIndex 163), mark70, mark163, template212, [
       (EN.Certificate.SharedKeys.v30829, maskMove267), (EN.Certificate.SharedKeys.v37981,
       maskMove782)]⟩,
     ⟨(blockIndex 70), (blockIndex 164), mark70, mark164, template212, [
       (EN.Certificate.SharedKeys.v30830, maskMove267), (EN.Certificate.SharedKeys.v37982,
       maskMove782)]⟩,
     ⟨(blockIndex 70), (blockIndex 165), mark70, mark165, template212, [
       (EN.Certificate.SharedKeys.v30829, maskMove268), (EN.Certificate.SharedKeys.v37980,
       maskMove783)]⟩,
     ⟨(blockIndex 70), (blockIndex 166), mark70, mark166, template212, [
       (EN.Certificate.SharedKeys.v30831, maskMove267), (EN.Certificate.SharedKeys.v37983,
       maskMove782)]⟩,
     ⟨(blockIndex 70), (blockIndex 167), mark70, mark167, template212, [
       (EN.Certificate.SharedKeys.v30832, maskMove267), (EN.Certificate.SharedKeys.v37984,
       maskMove782)]⟩,
     ⟨(blockIndex 70), (blockIndex 168), mark70, mark168, template212, [
       (EN.Certificate.SharedKeys.v30832, maskMove268), (EN.Certificate.SharedKeys.v37983,
       maskMove783)]⟩] (by checked_rfl)

end Representatives5440

namespace Representatives5472


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0006

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 70), (blockIndex 169), mark70, mark169, template212, [
      (EN.Certificate.SharedKeys.v30834, maskMove267), (EN.Certificate.SharedKeys.v37987,
      maskMove782)]⟩,
     ⟨(blockIndex 70), (blockIndex 170), mark70, mark170, template212, [
       (EN.Certificate.SharedKeys.v30834, maskMove268), (EN.Certificate.SharedKeys.v37986,
       maskMove782)]⟩,
     ⟨(blockIndex 70), (blockIndex 171), mark70, mark171, template212, [
       (EN.Certificate.SharedKeys.v30836, maskMove267), (EN.Certificate.SharedKeys.v37987,
       maskMove783)]⟩,
     ⟨(blockIndex 70), (blockIndex 172), mark70, mark172, template213, [
       (EN.Certificate.SharedKeys.v08909, maskMove29)]⟩,
     ⟨(blockIndex 70), (blockIndex 173), mark70, mark173, template214, [
       (EN.Certificate.SharedKeys.v28108, maskMove312), (EN.Certificate.SharedKeys.v38353,
       maskMove847)]⟩,
     ⟨(blockIndex 70), (blockIndex 174), mark70, mark174, template213, [
       (EN.Certificate.SharedKeys.v08916, maskMove29)]⟩,
     ⟨(blockIndex 70), (blockIndex 175), mark70, mark175, template214, [
       (EN.Certificate.SharedKeys.v28111, maskMove312), (EN.Certificate.SharedKeys.v38354,
       maskMove847)]⟩,
     ⟨(blockIndex 70), (blockIndex 176), mark70, mark176, template213, [
       (EN.Certificate.SharedKeys.v08922, maskMove29)]⟩,
     ⟨(blockIndex 70), (blockIndex 177), mark70, mark177, template214, [
       (EN.Certificate.SharedKeys.v28116, maskMove312), (EN.Certificate.SharedKeys.v38355,
       maskMove847)]⟩,
     ⟨(blockIndex 70), (blockIndex 178), mark70, mark178, template213, [
       (EN.Certificate.SharedKeys.v08929, maskMove29)]⟩,
     ⟨(blockIndex 70), (blockIndex 179), mark70, mark179, template214, [
       (EN.Certificate.SharedKeys.v28114, maskMove312), (EN.Certificate.SharedKeys.v38356,
       maskMove847)]⟩,
     ⟨(blockIndex 70), (blockIndex 180), mark70, mark180, template213, [
       (EN.Certificate.SharedKeys.v08936, maskMove29)]⟩,
     ⟨(blockIndex 70), (blockIndex 181), mark70, mark181, template214, [
       (EN.Certificate.SharedKeys.v28102, maskMove312), (EN.Certificate.SharedKeys.v38359,
       maskMove847)]⟩,
     ⟨(blockIndex 70), (blockIndex 182), mark70, mark182, template213, [
       (EN.Certificate.SharedKeys.v08943, maskMove29)]⟩,
     ⟨(blockIndex 70), (blockIndex 183), mark70, mark183, template214, [
       (EN.Certificate.SharedKeys.v28109, maskMove312), (EN.Certificate.SharedKeys.v38361,
       maskMove847)]⟩,
     ⟨(blockIndex 70), (blockIndex 184), mark70, mark184, template213, [
       (EN.Certificate.SharedKeys.v08957, maskMove29)]⟩,
     ⟨(blockIndex 70), (blockIndex 185), mark70, mark185, template214, [
       (EN.Certificate.SharedKeys.v28112, maskMove312), (EN.Certificate.SharedKeys.v38363,
       maskMove847)]⟩,
     ⟨(blockIndex 70), (blockIndex 186), mark70, mark186, template214, [
       (EN.Certificate.SharedKeys.v28115, maskMove312), (EN.Certificate.SharedKeys.v38358,
       maskMove847)]⟩,
     ⟨(blockIndex 70), (blockIndex 187), mark70, mark187, template215, [
       (EN.Certificate.SharedKeys.v32559, maskMove318), (EN.Certificate.SharedKeys.v38404,
       maskMove851)]⟩,
     ⟨(blockIndex 70), (blockIndex 188), mark70, mark188, template215, [
       (EN.Certificate.SharedKeys.v32562, maskMove318), (EN.Certificate.SharedKeys.v38405,
       maskMove851)]⟩,
     ⟨(blockIndex 70), (blockIndex 189), mark70, mark189, template215, [
       (EN.Certificate.SharedKeys.v32566, maskMove318), (EN.Certificate.SharedKeys.v38406,
       maskMove851)]⟩,
     ⟨(blockIndex 70), (blockIndex 190), mark70, mark190, template215, [
       (EN.Certificate.SharedKeys.v32565, maskMove318), (EN.Certificate.SharedKeys.v38407,
       maskMove851)]⟩,
     ⟨(blockIndex 70), (blockIndex 191), mark70, mark191, template215, [
       (EN.Certificate.SharedKeys.v32565, maskMove319), (EN.Certificate.SharedKeys.v38396,
       maskMove851)]⟩,
     ⟨(blockIndex 70), (blockIndex 192), mark70, mark192, template215, [
       (EN.Certificate.SharedKeys.v32553, maskMove318), (EN.Certificate.SharedKeys.v38410,
       maskMove851)]⟩,
     ⟨(blockIndex 70), (blockIndex 193), mark70, mark193, template215, [
       (EN.Certificate.SharedKeys.v32560, maskMove318), (EN.Certificate.SharedKeys.v38412,
       maskMove851)]⟩,
     ⟨(blockIndex 70), (blockIndex 194), mark70, mark194, template215, [
       (EN.Certificate.SharedKeys.v32563, maskMove318), (EN.Certificate.SharedKeys.v38414,
       maskMove851)]⟩,
     ⟨(blockIndex 70), (blockIndex 195), mark70, mark195, template215, [
       (EN.Certificate.SharedKeys.v32567, maskMove318), (EN.Certificate.SharedKeys.v38409,
       maskMove851)]⟩,
     ⟨(blockIndex 70), (blockIndex 196), mark70, mark196, template216, [
       (EN.Certificate.SharedKeys.v28720, maskMove327), (EN.Certificate.SharedKeys.v38954,
       maskMove855)]⟩,
     ⟨(blockIndex 70), (blockIndex 197), mark70, mark197, template216, [
       (EN.Certificate.SharedKeys.v28724, maskMove327), (EN.Certificate.SharedKeys.v38955,
       maskMove855)]⟩,
     ⟨(blockIndex 70), (blockIndex 198), mark70, mark198, template216, [
       (EN.Certificate.SharedKeys.v28729, maskMove327), (EN.Certificate.SharedKeys.v38956,
       maskMove855)]⟩,
     ⟨(blockIndex 70), (blockIndex 199), mark70, mark199, template216, [
       (EN.Certificate.SharedKeys.v28727, maskMove327), (EN.Certificate.SharedKeys.v38957,
       maskMove855)]⟩,
     ⟨(blockIndex 70), (blockIndex 200), mark70, mark200, template216, [
       (EN.Certificate.SharedKeys.v28710, maskMove327), (EN.Certificate.SharedKeys.v38961,
       maskMove855)]⟩] (by checked_rfl)

end Representatives5472

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives5504


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0006

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 70), (blockIndex 201), mark70, mark201, template216, [
      (EN.Certificate.SharedKeys.v28721, maskMove327), (EN.Certificate.SharedKeys.v38963,
      maskMove855)]⟩,
     ⟨(blockIndex 70), (blockIndex 202), mark70, mark202, template216, [
       (EN.Certificate.SharedKeys.v28722, maskMove327), (EN.Certificate.SharedKeys.v38958,
       maskMove855)]⟩,
     ⟨(blockIndex 70), (blockIndex 203), mark70, mark203, template216, [
       (EN.Certificate.SharedKeys.v28725, maskMove327), (EN.Certificate.SharedKeys.v38965,
       maskMove855)]⟩,
     ⟨(blockIndex 70), (blockIndex 204), mark70, mark204, template216, [
       (EN.Certificate.SharedKeys.v28728, maskMove327), (EN.Certificate.SharedKeys.v38960,
       maskMove855)]⟩,
     ⟨(blockIndex 70), (blockIndex 205), mark70, mark205, template217, [
       (EN.Certificate.SharedKeys.v32786, maskMove332), (EN.Certificate.SharedKeys.v39045,
       maskMove857)]⟩,
     ⟨(blockIndex 70), (blockIndex 206), mark70, mark206, template217, [
       (EN.Certificate.SharedKeys.v32790, maskMove332), (EN.Certificate.SharedKeys.v39046,
       maskMove857)]⟩,
     ⟨(blockIndex 70), (blockIndex 207), mark70, mark207, template217, [
       (EN.Certificate.SharedKeys.v32795, maskMove332), (EN.Certificate.SharedKeys.v39047,
       maskMove857)]⟩,
     ⟨(blockIndex 70), (blockIndex 208), mark70, mark208, template217, [
       (EN.Certificate.SharedKeys.v32794, maskMove332), (EN.Certificate.SharedKeys.v39048,
       maskMove857)]⟩,
     ⟨(blockIndex 70), (blockIndex 209), mark70, mark209, template217, [
       (EN.Certificate.SharedKeys.v32793, maskMove332), (EN.Certificate.SharedKeys.v39033,
       maskMove857)]⟩,
     ⟨(blockIndex 70), (blockIndex 210), mark70, mark210, template217, [
       (EN.Certificate.SharedKeys.v32775, maskMove332), (EN.Certificate.SharedKeys.v39052,
       maskMove857)]⟩,
     ⟨(blockIndex 70), (blockIndex 211), mark70, mark211, template217, [
       (EN.Certificate.SharedKeys.v32788, maskMove332), (EN.Certificate.SharedKeys.v39054,
       maskMove857)]⟩,
     ⟨(blockIndex 70), (blockIndex 212), mark70, mark212, template217, [
       (EN.Certificate.SharedKeys.v32787, maskMove332), (EN.Certificate.SharedKeys.v39049,
       maskMove857)]⟩,
     ⟨(blockIndex 70), (blockIndex 213), mark70, mark213, template217, [
       (EN.Certificate.SharedKeys.v32791, maskMove332), (EN.Certificate.SharedKeys.v39056,
       maskMove857)]⟩,
     ⟨(blockIndex 70), (blockIndex 214), mark70, mark214, template217, [
       (EN.Certificate.SharedKeys.v32796, maskMove332), (EN.Certificate.SharedKeys.v39051,
       maskMove857)]⟩,
     ⟨(blockIndex 70), (blockIndex 215), mark70, mark215, template218, [
       (EN.Certificate.SharedKeys.v28754, maskMove348), (EN.Certificate.SharedKeys.v38966,
       maskMove875)]⟩,
     ⟨(blockIndex 70), (blockIndex 216), mark70, mark216, template218, [
       (EN.Certificate.SharedKeys.v28724, maskMove348), (EN.Certificate.SharedKeys.v38955,
       maskMove875)]⟩,
     ⟨(blockIndex 70), (blockIndex 217), mark70, mark217, template218, [
       (EN.Certificate.SharedKeys.v28759, maskMove348), (EN.Certificate.SharedKeys.v38967,
       maskMove875)]⟩,
     ⟨(blockIndex 70), (blockIndex 218), mark70, mark218, template218, [
       (EN.Certificate.SharedKeys.v28757, maskMove348), (EN.Certificate.SharedKeys.v38968,
       maskMove875)]⟩,
     ⟨(blockIndex 70), (blockIndex 219), mark70, mark219, template218, [
       (EN.Certificate.SharedKeys.v28714, maskMove348), (EN.Certificate.SharedKeys.v38972,
       maskMove875)]⟩,
     ⟨(blockIndex 70), (blockIndex 220), mark70, mark220, template218, [
       (EN.Certificate.SharedKeys.v28755, maskMove348), (EN.Certificate.SharedKeys.v38976,
       maskMove875)]⟩,
     ⟨(blockIndex 70), (blockIndex 221), mark70, mark221, template218, [
       (EN.Certificate.SharedKeys.v28733, maskMove348), (EN.Certificate.SharedKeys.v38974,
       maskMove875)]⟩,
     ⟨(blockIndex 70), (blockIndex 222), mark70, mark222, template218, [
       (EN.Certificate.SharedKeys.v28741, maskMove348), (EN.Certificate.SharedKeys.v38969,
       maskMove875)]⟩,
     ⟨(blockIndex 70), (blockIndex 223), mark70, mark223, template218, [
       (EN.Certificate.SharedKeys.v28758, maskMove348), (EN.Certificate.SharedKeys.v38971,
       maskMove875)]⟩,
     ⟨(blockIndex 70), (blockIndex 224), mark70, mark224, template219, [
       (EN.Certificate.SharedKeys.v32824, maskMove353), (EN.Certificate.SharedKeys.v39057,
       maskMove877)]⟩,
     ⟨(blockIndex 70), (blockIndex 225), mark70, mark225, template219, [
       (EN.Certificate.SharedKeys.v32790, maskMove353), (EN.Certificate.SharedKeys.v39046,
       maskMove877)]⟩,
     ⟨(blockIndex 70), (blockIndex 226), mark70, mark226, template219, [
       (EN.Certificate.SharedKeys.v32829, maskMove353), (EN.Certificate.SharedKeys.v39058,
       maskMove877)]⟩,
     ⟨(blockIndex 70), (blockIndex 227), mark70, mark227, template219, [
       (EN.Certificate.SharedKeys.v32828, maskMove353), (EN.Certificate.SharedKeys.v39059,
       maskMove877)]⟩,
     ⟨(blockIndex 70), (blockIndex 228), mark70, mark228, template219, [
       (EN.Certificate.SharedKeys.v32827, maskMove353), (EN.Certificate.SharedKeys.v39034,
       maskMove877)]⟩,
     ⟨(blockIndex 70), (blockIndex 229), mark70, mark229, template219, [
       (EN.Certificate.SharedKeys.v32779, maskMove353), (EN.Certificate.SharedKeys.v39063,
       maskMove877)]⟩,
     ⟨(blockIndex 70), (blockIndex 230), mark70, mark230, template219, [
       (EN.Certificate.SharedKeys.v32825, maskMove353), (EN.Certificate.SharedKeys.v39067,
       maskMove877)]⟩,
     ⟨(blockIndex 70), (blockIndex 231), mark70, mark231, template219, [
       (EN.Certificate.SharedKeys.v32809, maskMove353), (EN.Certificate.SharedKeys.v39065,
       maskMove877)]⟩,
     ⟨(blockIndex 70), (blockIndex 232), mark70, mark232, template219, [
       (EN.Certificate.SharedKeys.v32800, maskMove353), (EN.Certificate.SharedKeys.v39060,
       maskMove877)]⟩] (by checked_rfl)

end Representatives5504

namespace Representatives5536


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0006

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 70), (blockIndex 233), mark70, mark233, template219, [
      (EN.Certificate.SharedKeys.v32830, maskMove353), (EN.Certificate.SharedKeys.v39062,
      maskMove877)]⟩,
     ⟨(blockIndex 70), (blockIndex 234), mark70, mark234, template220, [
       (EN.Certificate.SharedKeys.v29950, maskMove356), (EN.Certificate.SharedKeys.v39824,
       maskMove879)]⟩,
     ⟨(blockIndex 70), (blockIndex 235), mark70, mark235, template220, [
       (EN.Certificate.SharedKeys.v29954, maskMove356), (EN.Certificate.SharedKeys.v39825,
       maskMove879)]⟩,
     ⟨(blockIndex 70), (blockIndex 236), mark70, mark236, template220, [
       (EN.Certificate.SharedKeys.v29959, maskMove356), (EN.Certificate.SharedKeys.v39826,
       maskMove879)]⟩,
     ⟨(blockIndex 70), (blockIndex 237), mark70, mark237, template220, [
       (EN.Certificate.SharedKeys.v29958, maskMove356), (EN.Certificate.SharedKeys.v39827,
       maskMove879)]⟩,
     ⟨(blockIndex 70), (blockIndex 238), mark70, mark238, template220, [
       (EN.Certificate.SharedKeys.v29943, maskMove356), (EN.Certificate.SharedKeys.v39832,
       maskMove879)]⟩,
     ⟨(blockIndex 70), (blockIndex 239), mark70, mark239, template220, [
       (EN.Certificate.SharedKeys.v29952, maskMove356), (EN.Certificate.SharedKeys.v39834,
       maskMove879)]⟩,
     ⟨(blockIndex 70), (blockIndex 240), mark70, mark240, template220, [
       (EN.Certificate.SharedKeys.v29951, maskMove356), (EN.Certificate.SharedKeys.v39828,
       maskMove879)]⟩,
     ⟨(blockIndex 70), (blockIndex 241), mark70, mark241, template220, [
       (EN.Certificate.SharedKeys.v29956, maskMove356), (EN.Certificate.SharedKeys.v39836,
       maskMove879)]⟩,
     ⟨(blockIndex 70), (blockIndex 242), mark70, mark242, template220, [
       (EN.Certificate.SharedKeys.v29955, maskMove356), (EN.Certificate.SharedKeys.v39829,
       maskMove879)]⟩,
     ⟨(blockIndex 70), (blockIndex 243), mark70, mark243, template220, [
       (EN.Certificate.SharedKeys.v29960, maskMove356), (EN.Certificate.SharedKeys.v39831,
       maskMove879)]⟩,
     ⟨(blockIndex 70), (blockIndex 244), mark70, mark244, template221, [
       (EN.Certificate.SharedKeys.v33886, maskMove362), (EN.Certificate.SharedKeys.v39861,
       maskMove885)]⟩,
     ⟨(blockIndex 70), (blockIndex 245), mark70, mark245, template221, [
       (EN.Certificate.SharedKeys.v33890, maskMove362), (EN.Certificate.SharedKeys.v39862,
       maskMove885)]⟩,
     ⟨(blockIndex 70), (blockIndex 246), mark70, mark246, template221, [
       (EN.Certificate.SharedKeys.v33896, maskMove362), (EN.Certificate.SharedKeys.v39863,
       maskMove885)]⟩,
     ⟨(blockIndex 70), (blockIndex 247), mark70, mark247, template221, [
       (EN.Certificate.SharedKeys.v33895, maskMove362), (EN.Certificate.SharedKeys.v39864,
       maskMove885)]⟩,
     ⟨(blockIndex 70), (blockIndex 248), mark70, mark248, template221, [
       (EN.Certificate.SharedKeys.v33894, maskMove362), (EN.Certificate.SharedKeys.v39856,
       maskMove885)]⟩,
     ⟨(blockIndex 70), (blockIndex 249), mark70, mark249, template221, [
       (EN.Certificate.SharedKeys.v33878, maskMove362), (EN.Certificate.SharedKeys.v39869,
       maskMove885)]⟩,
     ⟨(blockIndex 70), (blockIndex 250), mark70, mark250, template221, [
       (EN.Certificate.SharedKeys.v33888, maskMove362), (EN.Certificate.SharedKeys.v39871,
       maskMove885)]⟩,
     ⟨(blockIndex 70), (blockIndex 251), mark70, mark251, template221, [
       (EN.Certificate.SharedKeys.v33887, maskMove362), (EN.Certificate.SharedKeys.v39865,
       maskMove885)]⟩,
     ⟨(blockIndex 70), (blockIndex 252), mark70, mark252, template221, [
       (EN.Certificate.SharedKeys.v33892, maskMove362), (EN.Certificate.SharedKeys.v39873,
       maskMove885)]⟩,
     ⟨(blockIndex 70), (blockIndex 253), mark70, mark253, template221, [
       (EN.Certificate.SharedKeys.v33891, maskMove362), (EN.Certificate.SharedKeys.v39866,
       maskMove885)]⟩,
     ⟨(blockIndex 70), (blockIndex 254), mark70, mark254, template221, [
       (EN.Certificate.SharedKeys.v33897, maskMove362), (EN.Certificate.SharedKeys.v39868,
       maskMove885)]⟩,
     ⟨(blockIndex 70), (blockIndex 255), mark70, mark255, template222, [
       (EN.Certificate.SharedKeys.v37015, maskMove442), (EN.Certificate.SharedKeys.v39916,
       maskMove957)]⟩,
     ⟨(blockIndex 70), (blockIndex 256), mark70, mark256, template222, [
       (EN.Certificate.SharedKeys.v37018, maskMove442), (EN.Certificate.SharedKeys.v39917,
       maskMove957)]⟩,
     ⟨(blockIndex 70), (blockIndex 257), mark70, mark257, template222, [
       (EN.Certificate.SharedKeys.v37021, maskMove442), (EN.Certificate.SharedKeys.v39918,
       maskMove957)]⟩,
     ⟨(blockIndex 70), (blockIndex 258), mark70, mark258, template222, [
       (EN.Certificate.SharedKeys.v37022, maskMove442), (EN.Certificate.SharedKeys.v39919,
       maskMove957)]⟩,
     ⟨(blockIndex 70), (blockIndex 259), mark70, mark259, template222, [
       (EN.Certificate.SharedKeys.v37010, maskMove442), (EN.Certificate.SharedKeys.v39920,
       maskMove957)]⟩,
     ⟨(blockIndex 70), (blockIndex 260), mark70, mark260, template222, [
       (EN.Certificate.SharedKeys.v37016, maskMove442), (EN.Certificate.SharedKeys.v39921,
       maskMove957)]⟩,
     ⟨(blockIndex 70), (blockIndex 261), mark70, mark261, template222, [
       (EN.Certificate.SharedKeys.v37019, maskMove442), (EN.Certificate.SharedKeys.v39923,
       maskMove957)]⟩,
     ⟨(blockIndex 70), (blockIndex 262), mark70, mark262, template222, [
       (EN.Certificate.SharedKeys.v37023, maskMove442), (EN.Certificate.SharedKeys.v39895,
       maskMove957)]⟩,
     ⟨(blockIndex 70), (blockIndex 263), mark70, mark263, template222, [
       (EN.Certificate.SharedKeys.v37024, maskMove442), (EN.Certificate.SharedKeys.v39910,
       maskMove957)]⟩,
     ⟨(blockIndex 70), (blockIndex 264), mark70, mark264, template223, [
       (EN.Certificate.SharedKeys.v38191, maskMove448), (EN.Certificate.SharedKeys.v39977,
       maskMove963)]⟩] (by checked_rfl)

end Representatives5536

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives5568


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0006

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0007

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 70), (blockIndex 265), mark70, mark265, template223, [
      (EN.Certificate.SharedKeys.v38192, maskMove448), (EN.Certificate.SharedKeys.v39978,
      maskMove963)]⟩,
     ⟨(blockIndex 70), (blockIndex 266), mark70, mark266, template223, [
       (EN.Certificate.SharedKeys.v38193, maskMove448), (EN.Certificate.SharedKeys.v39979,
       maskMove963)]⟩,
     ⟨(blockIndex 70), (blockIndex 267), mark70, mark267, template223, [
       (EN.Certificate.SharedKeys.v38194, maskMove448), (EN.Certificate.SharedKeys.v39980,
       maskMove963)]⟩,
     ⟨(blockIndex 70), (blockIndex 268), mark70, mark268, template223, [
       (EN.Certificate.SharedKeys.v38183, maskMove448), (EN.Certificate.SharedKeys.v39947,
       maskMove963)]⟩,
     ⟨(blockIndex 70), (blockIndex 269), mark70, mark269, template223, [
       (EN.Certificate.SharedKeys.v38197, maskMove448), (EN.Certificate.SharedKeys.v39981,
       maskMove963)]⟩,
     ⟨(blockIndex 70), (blockIndex 270), mark70, mark270, template223, [
       (EN.Certificate.SharedKeys.v38198, maskMove448), (EN.Certificate.SharedKeys.v39982,
       maskMove963)]⟩,
     ⟨(blockIndex 70), (blockIndex 271), mark70, mark271, template223, [
       (EN.Certificate.SharedKeys.v38200, maskMove448), (EN.Certificate.SharedKeys.v39984,
       maskMove963)]⟩,
     ⟨(blockIndex 70), (blockIndex 272), mark70, mark272, template223, [
       (EN.Certificate.SharedKeys.v38195, maskMove448), (EN.Certificate.SharedKeys.v39956,
       maskMove963)]⟩,
     ⟨(blockIndex 70), (blockIndex 273), mark70, mark273, template223, [
       (EN.Certificate.SharedKeys.v38196, maskMove448), (EN.Certificate.SharedKeys.v39971,
       maskMove963)]⟩,
     ⟨(blockIndex 70), (blockIndex 274), mark70, mark274, template224, [
       (EN.Certificate.SharedKeys.v37139, maskMove452), (EN.Certificate.SharedKeys.v40050,
       maskMove969)]⟩,
     ⟨(blockIndex 70), (blockIndex 275), mark70, mark275, template224, [
       (EN.Certificate.SharedKeys.v37143, maskMove452), (EN.Certificate.SharedKeys.v40051,
       maskMove969)]⟩,
     ⟨(blockIndex 70), (blockIndex 276), mark70, mark276, template224, [
       (EN.Certificate.SharedKeys.v37146, maskMove452), (EN.Certificate.SharedKeys.v40052,
       maskMove969)]⟩,
     ⟨(blockIndex 70), (blockIndex 277), mark70, mark277, template224, [
       (EN.Certificate.SharedKeys.v37147, maskMove452), (EN.Certificate.SharedKeys.v40053,
       maskMove969)]⟩,
     ⟨(blockIndex 70), (blockIndex 278), mark70, mark278, template224, [
       (EN.Certificate.SharedKeys.v37128, maskMove452), (EN.Certificate.SharedKeys.v40054,
       maskMove969)]⟩,
     ⟨(blockIndex 70), (blockIndex 279), mark70, mark279, template224, [
       (EN.Certificate.SharedKeys.v37141, maskMove452), (EN.Certificate.SharedKeys.v40055,
       maskMove969)]⟩,
     ⟨(blockIndex 70), (blockIndex 280), mark70, mark280, template224, [
       (EN.Certificate.SharedKeys.v37140, maskMove452), (EN.Certificate.SharedKeys.v40008,
       maskMove969)]⟩,
     ⟨(blockIndex 70), (blockIndex 281), mark70, mark281, template224, [
       (EN.Certificate.SharedKeys.v37144, maskMove452), (EN.Certificate.SharedKeys.v40057,
       maskMove969)]⟩,
     ⟨(blockIndex 70), (blockIndex 282), mark70, mark282, template224, [
       (EN.Certificate.SharedKeys.v37148, maskMove452), (EN.Certificate.SharedKeys.v40020,
       maskMove969)]⟩,
     ⟨(blockIndex 70), (blockIndex 283), mark70, mark283, template224, [
       (EN.Certificate.SharedKeys.v37149, maskMove452), (EN.Certificate.SharedKeys.v40041,
       maskMove969)]⟩,
     ⟨(blockIndex 70), (blockIndex 284), mark70, mark284, template225, [
       (EN.Certificate.SharedKeys.v38760, maskMove455), (EN.Certificate.SharedKeys.v40155,
       maskMove972)]⟩,
     ⟨(blockIndex 70), (blockIndex 285), mark70, mark285, template225, [
       (EN.Certificate.SharedKeys.v38761, maskMove454), (EN.Certificate.SharedKeys.v40156,
       maskMove972)]⟩,
     ⟨(blockIndex 70), (blockIndex 286), mark70, mark286, template225, [
       (EN.Certificate.SharedKeys.v38762, maskMove454), (EN.Certificate.SharedKeys.v40157,
       maskMove972)]⟩,
     ⟨(blockIndex 70), (blockIndex 287), mark70, mark287, template225, [
       (EN.Certificate.SharedKeys.v38763, maskMove454), (EN.Certificate.SharedKeys.v40158,
       maskMove972)]⟩,
     ⟨(blockIndex 70), (blockIndex 288), mark70, mark288, template225, [
       (EN.Certificate.SharedKeys.v38748, maskMove454), (EN.Certificate.SharedKeys.v40100,
       maskMove972)]⟩,
     ⟨(blockIndex 70), (blockIndex 289), mark70, mark289, template225, [
       (EN.Certificate.SharedKeys.v38748, maskMove455), (EN.Certificate.SharedKeys.v40159,
       maskMove972)]⟩,
     ⟨(blockIndex 70), (blockIndex 290), mark70, mark290, template225, [
       (EN.Certificate.SharedKeys.v38762, maskMove455), (EN.Certificate.SharedKeys.v40160,
       maskMove972)]⟩,
     ⟨(blockIndex 70), (blockIndex 291), mark70, mark291, template225, [
       (EN.Certificate.SharedKeys.v38761, maskMove455), (EN.Certificate.SharedKeys.v40113,
       maskMove972)]⟩,
     ⟨(blockIndex 70), (blockIndex 292), mark70, mark292, template225, [
       (EN.Certificate.SharedKeys.v38764, maskMove455), (EN.Certificate.SharedKeys.v40162,
       maskMove972)]⟩,
     ⟨(blockIndex 70), (blockIndex 293), mark70, mark293, template225, [
       (EN.Certificate.SharedKeys.v38764, maskMove454), (EN.Certificate.SharedKeys.v40125,
       maskMove972)]⟩,
     ⟨(blockIndex 70), (blockIndex 294), mark70, mark294, template225, [
       (EN.Certificate.SharedKeys.v38765, maskMove454), (EN.Certificate.SharedKeys.v40146,
       maskMove972)]⟩,
     ⟨(blockIndex 70), (blockIndex 295), mark70, mark295, template226, [
       (EN.Certificate.SharedKeys.v37177, maskMove483), (EN.Certificate.SharedKeys.v40059,
       maskMove1013)]⟩,
     ⟨(blockIndex 70), (blockIndex 296), mark70, mark296, template226, [
       (EN.Certificate.SharedKeys.v37143, maskMove483), (EN.Certificate.SharedKeys.v40051,
       maskMove1013)]⟩] (by checked_rfl)

end Representatives5568

namespace Representatives5600


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part002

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
    [⟨(blockIndex 70), (blockIndex 297), mark70, mark297, template226, [
      (EN.Certificate.SharedKeys.v37180, maskMove483), (EN.Certificate.SharedKeys.v40060,
      maskMove1013)]⟩,
     ⟨(blockIndex 70), (blockIndex 298), mark70, mark298, template226, [
       (EN.Certificate.SharedKeys.v37181, maskMove483), (EN.Certificate.SharedKeys.v40061,
       maskMove1013)]⟩,
     ⟨(blockIndex 70), (blockIndex 299), mark70, mark299, template226, [
       (EN.Certificate.SharedKeys.v37132, maskMove483), (EN.Certificate.SharedKeys.v40062,
       maskMove1013)]⟩,
     ⟨(blockIndex 70), (blockIndex 300), mark70, mark300, template226, [
       (EN.Certificate.SharedKeys.v37178, maskMove483), (EN.Certificate.SharedKeys.v40065,
       maskMove1013)]⟩,
     ⟨(blockIndex 70), (blockIndex 301), mark70, mark301, template226, [
       (EN.Certificate.SharedKeys.v37162, maskMove483), (EN.Certificate.SharedKeys.v40063,
       maskMove1013)]⟩,
     ⟨(blockIndex 70), (blockIndex 302), mark70, mark302, template226, [
       (EN.Certificate.SharedKeys.v37153, maskMove483), (EN.Certificate.SharedKeys.v40009,
       maskMove1013)]⟩,
     ⟨(blockIndex 70), (blockIndex 303), mark70, mark303, template226, [
       (EN.Certificate.SharedKeys.v37182, maskMove483), (EN.Certificate.SharedKeys.v40021,
       maskMove1013)]⟩,
     ⟨(blockIndex 70), (blockIndex 304), mark70, mark304, template226, [
       (EN.Certificate.SharedKeys.v37183, maskMove483), (EN.Certificate.SharedKeys.v40042,
       maskMove1013)]⟩,
     ⟨(blockIndex 70), (blockIndex 305), mark70, mark305, template227, [
       (EN.Certificate.SharedKeys.v38766, maskMove485), (EN.Certificate.SharedKeys.v40164,
       maskMove1016)]⟩,
     ⟨(blockIndex 70), (blockIndex 306), mark70, mark306, template227, [
       (EN.Certificate.SharedKeys.v38761, maskMove485), (EN.Certificate.SharedKeys.v40156,
       maskMove1016)]⟩,
     ⟨(blockIndex 70), (blockIndex 307), mark70, mark307, template227, [
       (EN.Certificate.SharedKeys.v38767, maskMove485), (EN.Certificate.SharedKeys.v40165,
       maskMove1016)]⟩,
     ⟨(blockIndex 70), (blockIndex 308), mark70, mark308, template227, [
       (EN.Certificate.SharedKeys.v38768, maskMove485), (EN.Certificate.SharedKeys.v40166,
       maskMove1016)]⟩,
     ⟨(blockIndex 70), (blockIndex 309), mark70, mark309, template227, [
       (EN.Certificate.SharedKeys.v38749, maskMove485), (EN.Certificate.SharedKeys.v40101,
       maskMove1016)]⟩,
     ⟨(blockIndex 70), (blockIndex 310), mark70, mark310, template227, [
       (EN.Certificate.SharedKeys.v38752, maskMove486), (EN.Certificate.SharedKeys.v40167,
       maskMove1016)]⟩,
     ⟨(blockIndex 70), (blockIndex 311), mark70, mark311, template227, [
       (EN.Certificate.SharedKeys.v38774, maskMove485), (EN.Certificate.SharedKeys.v40170,
       maskMove1016)]⟩,
     ⟨(blockIndex 70), (blockIndex 312), mark70, mark312, template227, [
       (EN.Certificate.SharedKeys.v38772, maskMove485), (EN.Certificate.SharedKeys.v40168,
       maskMove1016)]⟩,
     ⟨(blockIndex 70), (blockIndex 313), mark70, mark313, template227, [
       (EN.Certificate.SharedKeys.v38769, maskMove486), (EN.Certificate.SharedKeys.v40114,
       maskMove1016)]⟩,
     ⟨(blockIndex 70), (blockIndex 314), mark70, mark314, template227, [
       (EN.Certificate.SharedKeys.v38770, maskMove485), (EN.Certificate.SharedKeys.v40126,
       maskMove1016)]⟩,
     ⟨(blockIndex 70), (blockIndex 315), mark70, mark315, template227, [
       (EN.Certificate.SharedKeys.v38771, maskMove485), (EN.Certificate.SharedKeys.v40147,
       maskMove1016)]⟩,
     ⟨(blockIndex 70), (blockIndex 316), mark70, mark316, template228, [
       (EN.Certificate.SharedKeys.v37517, maskMove488), (EN.Certificate.SharedKeys.v40238,
       maskMove1019)]⟩,
     ⟨(blockIndex 70), (blockIndex 317), mark70, mark317, template228, [
       (EN.Certificate.SharedKeys.v37521, maskMove488), (EN.Certificate.SharedKeys.v40239,
       maskMove1019)]⟩,
     ⟨(blockIndex 70), (blockIndex 318), mark70, mark318, template228, [
       (EN.Certificate.SharedKeys.v37525, maskMove488), (EN.Certificate.SharedKeys.v40240,
       maskMove1019)]⟩,
     ⟨(blockIndex 70), (blockIndex 319), mark70, mark319, template228, [
       (EN.Certificate.SharedKeys.v37526, maskMove488), (EN.Certificate.SharedKeys.v40241,
       maskMove1019)]⟩,
     ⟨(blockIndex 70), (blockIndex 320), mark70, mark320, template228, [
       (EN.Certificate.SharedKeys.v37512, maskMove488), (EN.Certificate.SharedKeys.v40242,
       maskMove1019)]⟩,
     ⟨(blockIndex 70), (blockIndex 321), mark70, mark321, template228, [
       (EN.Certificate.SharedKeys.v37519, maskMove488), (EN.Certificate.SharedKeys.v40243,
       maskMove1019)]⟩,
     ⟨(blockIndex 70), (blockIndex 322), mark70, mark322, template228, [
       (EN.Certificate.SharedKeys.v37518, maskMove488), (EN.Certificate.SharedKeys.v40205,
       maskMove1019)]⟩,
     ⟨(blockIndex 70), (blockIndex 323), mark70, mark323, template228, [
       (EN.Certificate.SharedKeys.v37523, maskMove488), (EN.Certificate.SharedKeys.v40245,
       maskMove1019)]⟩,
     ⟨(blockIndex 70), (blockIndex 324), mark70, mark324, template228, [
       (EN.Certificate.SharedKeys.v37522, maskMove488), (EN.Certificate.SharedKeys.v40206,
       maskMove1020)]⟩,
     ⟨(blockIndex 70), (blockIndex 325), mark70, mark325, template228, [
       (EN.Certificate.SharedKeys.v37527, maskMove488), (EN.Certificate.SharedKeys.v40217,
       maskMove1019)]⟩,
     ⟨(blockIndex 70), (blockIndex 326), mark70, mark326, template228, [
       (EN.Certificate.SharedKeys.v37528, maskMove488), (EN.Certificate.SharedKeys.v40232,
       maskMove1019)]⟩,
     ⟨(blockIndex 70), (blockIndex 327), mark70, mark327, template229, [
       (EN.Certificate.SharedKeys.v39808, maskMove496), (EN.Certificate.SharedKeys.v40314,
       maskMove1029)]⟩,
     ⟨(blockIndex 70), (blockIndex 328), mark70, mark328, template229, [
       (EN.Certificate.SharedKeys.v39809, maskMove494), (EN.Certificate.SharedKeys.v40315,
       maskMove1029)]⟩] (by checked_rfl)

end Representatives5600

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives5632


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part014

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0006

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0007

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 70), (blockIndex 329), mark70, mark329, template229, [
      (EN.Certificate.SharedKeys.v39810, maskMove494), (EN.Certificate.SharedKeys.v40316,
      maskMove1029)]⟩,
     ⟨(blockIndex 70), (blockIndex 330), mark70, mark330, template229, [
       (EN.Certificate.SharedKeys.v39811, maskMove494), (EN.Certificate.SharedKeys.v40317,
       maskMove1029)]⟩,
     ⟨(blockIndex 70), (blockIndex 331), mark70, mark331, template229, [
       (EN.Certificate.SharedKeys.v39802, maskMove494), (EN.Certificate.SharedKeys.v40270,
       maskMove1029)]⟩,
     ⟨(blockIndex 70), (blockIndex 332), mark70, mark332, template229, [
       (EN.Certificate.SharedKeys.v39802, maskMove496), (EN.Certificate.SharedKeys.v40318,
       maskMove1029)]⟩,
     ⟨(blockIndex 70), (blockIndex 333), mark70, mark333, template229, [
       (EN.Certificate.SharedKeys.v39810, maskMove496), (EN.Certificate.SharedKeys.v40319,
       maskMove1029)]⟩,
     ⟨(blockIndex 70), (blockIndex 334), mark70, mark334, template229, [
       (EN.Certificate.SharedKeys.v39809, maskMove496), (EN.Certificate.SharedKeys.v40281,
       maskMove1029)]⟩,
     ⟨(blockIndex 70), (blockIndex 335), mark70, mark335, template229, [
       (EN.Certificate.SharedKeys.v39813, maskMove496), (EN.Certificate.SharedKeys.v40321,
       maskMove1029)]⟩,
     ⟨(blockIndex 70), (blockIndex 336), mark70, mark336, template229, [
       (EN.Certificate.SharedKeys.v39812, maskMove496), (EN.Certificate.SharedKeys.v40282,
       maskMove1030)]⟩,
     ⟨(blockIndex 70), (blockIndex 337), mark70, mark337, template229, [
       (EN.Certificate.SharedKeys.v39813, maskMove494), (EN.Certificate.SharedKeys.v40293,
       maskMove1029)]⟩,
     ⟨(blockIndex 70), (blockIndex 338), mark70, mark338, template229, [
       (EN.Certificate.SharedKeys.v39814, maskMove494), (EN.Certificate.SharedKeys.v40308,
       maskMove1029)]⟩,
     ⟨(blockIndex 72), (blockIndex 72), mark72, mark72, template205, [
       (EN.Certificate.SharedKeys.v20411, maskMove182), (EN.Certificate.SharedKeys.v30949,
       maskMove708)]⟩,
     ⟨(blockIndex 72), (blockIndex 73), mark72, mark73, template205, [
       (EN.Certificate.SharedKeys.v20412, maskMove182), (EN.Certificate.SharedKeys.v30950,
       maskMove708)]⟩,
     ⟨(blockIndex 72), (blockIndex 74), mark72, mark74, template205, [
       (EN.Certificate.SharedKeys.v20389, maskMove182), (EN.Certificate.SharedKeys.v30951,
       maskMove708)]⟩,
     ⟨(blockIndex 72), (blockIndex 75), mark72, mark75, template205, [
       (EN.Certificate.SharedKeys.v20403, maskMove182), (EN.Certificate.SharedKeys.v30953,
       maskMove708)]⟩,
     ⟨(blockIndex 72), (blockIndex 76), mark72, mark76, template205, [
       (EN.Certificate.SharedKeys.v20409, maskMove183), (EN.Certificate.SharedKeys.v30952,
       maskMove709)]⟩,
     ⟨(blockIndex 72), (blockIndex 79), mark72, mark79, template206, [
       (EN.Certificate.SharedKeys.v20997, maskMove184), (EN.Certificate.SharedKeys.v31098,
       maskMove711)]⟩,
     ⟨(blockIndex 72), (blockIndex 81), mark72, mark81, template206, [
       (EN.Certificate.SharedKeys.v21004, maskMove184), (EN.Certificate.SharedKeys.v31116,
       maskMove711)]⟩,
     ⟨(blockIndex 72), (blockIndex 82), mark72, mark82, template206, [
       (EN.Certificate.SharedKeys.v21006, maskMove184), (EN.Certificate.SharedKeys.v31117,
       maskMove711)]⟩,
     ⟨(blockIndex 72), (blockIndex 83), mark72, mark83, template206, [
       (EN.Certificate.SharedKeys.v21005, maskMove184), (EN.Certificate.SharedKeys.v31109,
       maskMove711)]⟩,
     ⟨(blockIndex 72), (blockIndex 84), mark72, mark84, template206, [
       (EN.Certificate.SharedKeys.v21007, maskMove184), (EN.Certificate.SharedKeys.v31118,
       maskMove711)]⟩,
     ⟨(blockIndex 72), (blockIndex 85), mark72, mark85, template206, [
       (EN.Certificate.SharedKeys.v21008, maskMove184), (EN.Certificate.SharedKeys.v31121,
       maskMove711)]⟩,
     ⟨(blockIndex 72), (blockIndex 86), mark72, mark86, template206, [
       (EN.Certificate.SharedKeys.v21009, maskMove184), (EN.Certificate.SharedKeys.v31119,
       maskMove711)]⟩,
     ⟨(blockIndex 72), (blockIndex 114), mark72, mark114, template207, [
       (EN.Certificate.SharedKeys.v26467, maskMove216), (EN.Certificate.SharedKeys.v36826,
       maskMove732)]⟩,
     ⟨(blockIndex 72), (blockIndex 116), mark72, mark116, template207, [
       (EN.Certificate.SharedKeys.v26468, maskMove217), (EN.Certificate.SharedKeys.v36827,
       maskMove733)]⟩,
     ⟨(blockIndex 72), (blockIndex 117), mark72, mark117, template207, [
       (EN.Certificate.SharedKeys.v26470, maskMove217), (EN.Certificate.SharedKeys.v36830,
       maskMove733)]⟩,
     ⟨(blockIndex 72), (blockIndex 118), mark72, mark118, template207, [
       (EN.Certificate.SharedKeys.v26469, maskMove217), (EN.Certificate.SharedKeys.v36828,
       maskMove733)]⟩,
     ⟨(blockIndex 72), (blockIndex 119), mark72, mark119, template207, [
       (EN.Certificate.SharedKeys.v26472, maskMove217), (EN.Certificate.SharedKeys.v36831,
       maskMove733)]⟩,
     ⟨(blockIndex 72), (blockIndex 120), mark72, mark120, template207, [
       (EN.Certificate.SharedKeys.v26473, maskMove217), (EN.Certificate.SharedKeys.v36832,
       maskMove733)]⟩,
     ⟨(blockIndex 72), (blockIndex 121), mark72, mark121, template207, [
       (EN.Certificate.SharedKeys.v26474, maskMove217), (EN.Certificate.SharedKeys.v36833,
       maskMove733)]⟩,
     ⟨(blockIndex 72), (blockIndex 122), mark72, mark122, template208, [
       (EN.Certificate.SharedKeys.v26907, maskMove218), (EN.Certificate.SharedKeys.v36911,
       maskMove734)]⟩,
     ⟨(blockIndex 72), (blockIndex 123), mark72, mark123, template208, [
       (EN.Certificate.SharedKeys.v26918, maskMove218), (EN.Certificate.SharedKeys.v36920,
       maskMove734)]⟩,
     ⟨(blockIndex 72), (blockIndex 124), mark72, mark124, template208, [
       (EN.Certificate.SharedKeys.v26928, maskMove218), (EN.Certificate.SharedKeys.v36930,
       maskMove734)]⟩] (by checked_rfl)

end Representatives5632

namespace Representatives5664


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0006

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 72), (blockIndex 125), mark72, mark125, template208, [
      (EN.Certificate.SharedKeys.v26930, maskMove218), (EN.Certificate.SharedKeys.v36931,
      maskMove734)]⟩,
     ⟨(blockIndex 72), (blockIndex 126), mark72, mark126, template208, [
       (EN.Certificate.SharedKeys.v26929, maskMove218), (EN.Certificate.SharedKeys.v36920,
       maskMove735)]⟩,
     ⟨(blockIndex 72), (blockIndex 127), mark72, mark127, template208, [
       (EN.Certificate.SharedKeys.v26931, maskMove218), (EN.Certificate.SharedKeys.v36932,
       maskMove734)]⟩,
     ⟨(blockIndex 72), (blockIndex 128), mark72, mark128, template208, [
       (EN.Certificate.SharedKeys.v26932, maskMove218), (EN.Certificate.SharedKeys.v36933,
       maskMove734)]⟩,
     ⟨(blockIndex 72), (blockIndex 129), mark72, mark129, template208, [
       (EN.Certificate.SharedKeys.v26933, maskMove218), (EN.Certificate.SharedKeys.v36932,
       maskMove735)]⟩,
     ⟨(blockIndex 72), (blockIndex 130), mark72, mark130, template208, [
       (EN.Certificate.SharedKeys.v26935, maskMove218), (EN.Certificate.SharedKeys.v36935,
       maskMove734)]⟩,
     ⟨(blockIndex 72), (blockIndex 131), mark72, mark131, template208, [
       (EN.Certificate.SharedKeys.v26937, maskMove218), (EN.Certificate.SharedKeys.v36935,
       maskMove735)]⟩,
     ⟨(blockIndex 72), (blockIndex 151), mark72, mark151, template211, [
       (EN.Certificate.SharedKeys.v28973, maskMove263), (EN.Certificate.SharedKeys.v37926,
       maskMove776)]⟩,
     ⟨(blockIndex 72), (blockIndex 153), mark72, mark153, template211, [
       (EN.Certificate.SharedKeys.v28997, maskMove263), (EN.Certificate.SharedKeys.v37937,
       maskMove776)]⟩,
     ⟨(blockIndex 72), (blockIndex 154), mark72, mark154, template211, [
       (EN.Certificate.SharedKeys.v28998, maskMove263), (EN.Certificate.SharedKeys.v37938,
       maskMove776)]⟩,
     ⟨(blockIndex 72), (blockIndex 155), mark72, mark155, template211, [
       (EN.Certificate.SharedKeys.v28962, maskMove263), (EN.Certificate.SharedKeys.v37939,
       maskMove776)]⟩,
     ⟨(blockIndex 72), (blockIndex 156), mark72, mark156, template211, [
       (EN.Certificate.SharedKeys.v28982, maskMove263), (EN.Certificate.SharedKeys.v37941,
       maskMove776)]⟩,
     ⟨(blockIndex 72), (blockIndex 157), mark72, mark157, template211, [
       (EN.Certificate.SharedKeys.v28989, maskMove263), (EN.Certificate.SharedKeys.v37940,
       maskMove776)]⟩,
     ⟨(blockIndex 72), (blockIndex 160), mark72, mark160, template211, [
       (EN.Certificate.SharedKeys.v28999, maskMove263), (EN.Certificate.SharedKeys.v37943,
       maskMove776)]⟩,
     ⟨(blockIndex 72), (blockIndex 161), mark72, mark161, template212, [
       (EN.Certificate.SharedKeys.v30829, maskMove267), (EN.Certificate.SharedKeys.v37981,
       maskMove782)]⟩,
     ⟨(blockIndex 72), (blockIndex 163), mark72, mark163, template212, [
       (EN.Certificate.SharedKeys.v30837, maskMove267), (EN.Certificate.SharedKeys.v37989,
       maskMove782)]⟩,
     ⟨(blockIndex 72), (blockIndex 164), mark72, mark164, template212, [
       (EN.Certificate.SharedKeys.v30839, maskMove267), (EN.Certificate.SharedKeys.v37990,
       maskMove782)]⟩,
     ⟨(blockIndex 72), (blockIndex 165), mark72, mark165, template212, [
       (EN.Certificate.SharedKeys.v30838, maskMove267), (EN.Certificate.SharedKeys.v37981,
       maskMove785)]⟩,
     ⟨(blockIndex 72), (blockIndex 166), mark72, mark166, template212, [
       (EN.Certificate.SharedKeys.v30840, maskMove267), (EN.Certificate.SharedKeys.v37991,
       maskMove782)]⟩,
     ⟨(blockIndex 72), (blockIndex 167), mark72, mark167, template212, [
       (EN.Certificate.SharedKeys.v30841, maskMove267), (EN.Certificate.SharedKeys.v37992,
       maskMove782)]⟩,
     ⟨(blockIndex 72), (blockIndex 168), mark72, mark168, template212, [
       (EN.Certificate.SharedKeys.v30842, maskMove267), (EN.Certificate.SharedKeys.v37991,
       maskMove783)]⟩,
     ⟨(blockIndex 72), (blockIndex 171), mark72, mark171, template212, [
       (EN.Certificate.SharedKeys.v30844, maskMove267), (EN.Certificate.SharedKeys.v37992,
       maskMove785)]⟩,
     ⟨(blockIndex 72), (blockIndex 172), mark72, mark172, template213, [
       (EN.Certificate.SharedKeys.v08922, maskMove29)]⟩,
     ⟨(blockIndex 72), (blockIndex 173), mark72, mark173, template214, [
       (EN.Certificate.SharedKeys.v28116, maskMove312), (EN.Certificate.SharedKeys.v38355,
       maskMove847)]⟩,
     ⟨(blockIndex 72), (blockIndex 176), mark72, mark176, template213, [
       (EN.Certificate.SharedKeys.v08971, maskMove29)]⟩,
     ⟨(blockIndex 72), (blockIndex 177), mark72, mark177, template214, [
       (EN.Certificate.SharedKeys.v28134, maskMove312), (EN.Certificate.SharedKeys.v38364,
       maskMove847)]⟩,
     ⟨(blockIndex 72), (blockIndex 178), mark72, mark178, template213, [
       (EN.Certificate.SharedKeys.v08977, maskMove29)]⟩,
     ⟨(blockIndex 72), (blockIndex 179), mark72, mark179, template214, [
       (EN.Certificate.SharedKeys.v28131, maskMove312), (EN.Certificate.SharedKeys.v38365,
       maskMove847)]⟩,
     ⟨(blockIndex 72), (blockIndex 180), mark72, mark180, template213, [
       (EN.Certificate.SharedKeys.v08983, maskMove29)]⟩,
     ⟨(blockIndex 72), (blockIndex 181), mark72, mark181, template214, [
       (EN.Certificate.SharedKeys.v28107, maskMove312), (EN.Certificate.SharedKeys.v38368,
       maskMove847)]⟩,
     ⟨(blockIndex 72), (blockIndex 182), mark72, mark182, template213, [
       (EN.Certificate.SharedKeys.v08989, maskMove29)]⟩,
     ⟨(blockIndex 72), (blockIndex 183), mark72, mark183, template214, [
       (EN.Certificate.SharedKeys.v28123, maskMove312), (EN.Certificate.SharedKeys.v38370,
       maskMove847)]⟩] (by checked_rfl)

end Representatives5664

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives5696


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0006

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 72), (blockIndex 186), mark72, mark186, template214, [
      (EN.Certificate.SharedKeys.v28133, maskMove312), (EN.Certificate.SharedKeys.v38367,
      maskMove847)]⟩,
     ⟨(blockIndex 72), (blockIndex 187), mark72, mark187, template215, [
       (EN.Certificate.SharedKeys.v32566, maskMove318), (EN.Certificate.SharedKeys.v38406,
       maskMove851)]⟩,
     ⟨(blockIndex 72), (blockIndex 189), mark72, mark189, template215, [
       (EN.Certificate.SharedKeys.v32584, maskMove318), (EN.Certificate.SharedKeys.v38415,
       maskMove851)]⟩,
     ⟨(blockIndex 72), (blockIndex 190), mark72, mark190, template215, [
       (EN.Certificate.SharedKeys.v32582, maskMove318), (EN.Certificate.SharedKeys.v38416,
       maskMove851)]⟩,
     ⟨(blockIndex 72), (blockIndex 191), mark72, mark191, template215, [
       (EN.Certificate.SharedKeys.v32582, maskMove319), (EN.Certificate.SharedKeys.v38397,
       maskMove851)]⟩,
     ⟨(blockIndex 72), (blockIndex 192), mark72, mark192, template215, [
       (EN.Certificate.SharedKeys.v32557, maskMove318), (EN.Certificate.SharedKeys.v38419,
       maskMove851)]⟩,
     ⟨(blockIndex 72), (blockIndex 193), mark72, mark193, template215, [
       (EN.Certificate.SharedKeys.v32573, maskMove318), (EN.Certificate.SharedKeys.v38421,
       maskMove851)]⟩,
     ⟨(blockIndex 72), (blockIndex 195), mark72, mark195, template215, [
       (EN.Certificate.SharedKeys.v32585, maskMove318), (EN.Certificate.SharedKeys.v38418,
       maskMove851)]⟩,
     ⟨(blockIndex 72), (blockIndex 196), mark72, mark196, template216, [
       (EN.Certificate.SharedKeys.v28729, maskMove327), (EN.Certificate.SharedKeys.v38956,
       maskMove855)]⟩,
     ⟨(blockIndex 72), (blockIndex 197), mark72, mark197, template216, [
       (EN.Certificate.SharedKeys.v28759, maskMove327), (EN.Certificate.SharedKeys.v38967,
       maskMove855)]⟩,
     ⟨(blockIndex 72), (blockIndex 198), mark72, mark198, template216, [
       (EN.Certificate.SharedKeys.v28774, maskMove327), (EN.Certificate.SharedKeys.v38977,
       maskMove855)]⟩,
     ⟨(blockIndex 72), (blockIndex 199), mark72, mark199, template216, [
       (EN.Certificate.SharedKeys.v28771, maskMove327), (EN.Certificate.SharedKeys.v38978,
       maskMove855)]⟩,
     ⟨(blockIndex 72), (blockIndex 200), mark72, mark200, template216, [
       (EN.Certificate.SharedKeys.v28719, maskMove327), (EN.Certificate.SharedKeys.v38982,
       maskMove855)]⟩,
     ⟨(blockIndex 72), (blockIndex 201), mark72, mark201, template216, [
       (EN.Certificate.SharedKeys.v28738, maskMove327), (EN.Certificate.SharedKeys.v38984,
       maskMove855)]⟩,
     ⟨(blockIndex 72), (blockIndex 202), mark72, mark202, template216, [
       (EN.Certificate.SharedKeys.v28746, maskMove327), (EN.Certificate.SharedKeys.v38979,
       maskMove855)]⟩,
     ⟨(blockIndex 72), (blockIndex 203), mark72, mark203, template216, [
       (EN.Certificate.SharedKeys.v28764, maskMove327), (EN.Certificate.SharedKeys.v38986,
       maskMove855)]⟩,
     ⟨(blockIndex 72), (blockIndex 204), mark72, mark204, template216, [
       (EN.Certificate.SharedKeys.v28773, maskMove327), (EN.Certificate.SharedKeys.v38981,
       maskMove855)]⟩,
     ⟨(blockIndex 72), (blockIndex 205), mark72, mark205, template217, [
       (EN.Certificate.SharedKeys.v32795, maskMove332), (EN.Certificate.SharedKeys.v39047,
       maskMove857)]⟩,
     ⟨(blockIndex 72), (blockIndex 206), mark72, mark206, template217, [
       (EN.Certificate.SharedKeys.v32829, maskMove332), (EN.Certificate.SharedKeys.v39058,
       maskMove857)]⟩,
     ⟨(blockIndex 72), (blockIndex 207), mark72, mark207, template217, [
       (EN.Certificate.SharedKeys.v32849, maskMove332), (EN.Certificate.SharedKeys.v39068,
       maskMove857)]⟩,
     ⟨(blockIndex 72), (blockIndex 208), mark72, mark208, template217, [
       (EN.Certificate.SharedKeys.v32847, maskMove332), (EN.Certificate.SharedKeys.v39069,
       maskMove857)]⟩,
     ⟨(blockIndex 72), (blockIndex 209), mark72, mark209, template217, [
       (EN.Certificate.SharedKeys.v32844, maskMove332), (EN.Certificate.SharedKeys.v39035,
       maskMove857)]⟩,
     ⟨(blockIndex 72), (blockIndex 210), mark72, mark210, template217, [
       (EN.Certificate.SharedKeys.v32784, maskMove332), (EN.Certificate.SharedKeys.v39073,
       maskMove857)]⟩,
     ⟨(blockIndex 72), (blockIndex 211), mark72, mark211, template217, [
       (EN.Certificate.SharedKeys.v32814, maskMove332), (EN.Certificate.SharedKeys.v39075,
       maskMove857)]⟩,
     ⟨(blockIndex 72), (blockIndex 212), mark72, mark212, template217, [
       (EN.Certificate.SharedKeys.v32805, maskMove332), (EN.Certificate.SharedKeys.v39070,
       maskMove857)]⟩,
     ⟨(blockIndex 72), (blockIndex 213), mark72, mark213, template217, [
       (EN.Certificate.SharedKeys.v32835, maskMove332), (EN.Certificate.SharedKeys.v39077,
       maskMove857)]⟩,
     ⟨(blockIndex 72), (blockIndex 214), mark72, mark214, template217, [
       (EN.Certificate.SharedKeys.v32850, maskMove332), (EN.Certificate.SharedKeys.v39072,
       maskMove857)]⟩,
     ⟨(blockIndex 72), (blockIndex 234), mark72, mark234, template220, [
       (EN.Certificate.SharedKeys.v29959, maskMove356), (EN.Certificate.SharedKeys.v39826,
       maskMove879)]⟩,
     ⟨(blockIndex 72), (blockIndex 236), mark72, mark236, template220, [
       (EN.Certificate.SharedKeys.v29985, maskMove356), (EN.Certificate.SharedKeys.v39837,
       maskMove879)]⟩,
     ⟨(blockIndex 72), (blockIndex 237), mark72, mark237, template220, [
       (EN.Certificate.SharedKeys.v29983, maskMove356), (EN.Certificate.SharedKeys.v39838,
       maskMove879)]⟩,
     ⟨(blockIndex 72), (blockIndex 238), mark72, mark238, template220, [
       (EN.Certificate.SharedKeys.v29948, maskMove356), (EN.Certificate.SharedKeys.v39841,
       maskMove879)]⟩,
     ⟨(blockIndex 72), (blockIndex 239), mark72, mark239, template220, [
       (EN.Certificate.SharedKeys.v29975, maskMove356), (EN.Certificate.SharedKeys.v39843,
       maskMove879)]⟩] (by checked_rfl)

end Representatives5696

namespace Representatives5728


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0006

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0007

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 72), (blockIndex 240), mark72, mark240, template220, [
      (EN.Certificate.SharedKeys.v29968, maskMove356), (EN.Certificate.SharedKeys.v39830,
      maskMove881)]⟩,
     ⟨(blockIndex 72), (blockIndex 243), mark72, mark243, template220, [
       (EN.Certificate.SharedKeys.v29986, maskMove356), (EN.Certificate.SharedKeys.v39840,
       maskMove879)]⟩,
     ⟨(blockIndex 72), (blockIndex 244), mark72, mark244, template221, [
       (EN.Certificate.SharedKeys.v33896, maskMove362), (EN.Certificate.SharedKeys.v39863,
       maskMove885)]⟩,
     ⟨(blockIndex 72), (blockIndex 246), mark72, mark246, template221, [
       (EN.Certificate.SharedKeys.v33929, maskMove362), (EN.Certificate.SharedKeys.v39874,
       maskMove885)]⟩,
     ⟨(blockIndex 72), (blockIndex 247), mark72, mark247, template221, [
       (EN.Certificate.SharedKeys.v33927, maskMove362), (EN.Certificate.SharedKeys.v39875,
       maskMove885)]⟩,
     ⟨(blockIndex 72), (blockIndex 248), mark72, mark248, template221, [
       (EN.Certificate.SharedKeys.v33924, maskMove362), (EN.Certificate.SharedKeys.v39857,
       maskMove885)]⟩,
     ⟨(blockIndex 72), (blockIndex 249), mark72, mark249, template221, [
       (EN.Certificate.SharedKeys.v33884, maskMove362), (EN.Certificate.SharedKeys.v39878,
       maskMove885)]⟩,
     ⟨(blockIndex 72), (blockIndex 250), mark72, mark250, template221, [
       (EN.Certificate.SharedKeys.v33914, maskMove362), (EN.Certificate.SharedKeys.v39880,
       maskMove885)]⟩,
     ⟨(blockIndex 72), (blockIndex 251), mark72, mark251, template221, [
       (EN.Certificate.SharedKeys.v33906, maskMove362), (EN.Certificate.SharedKeys.v39867,
       maskMove887)]⟩,
     ⟨(blockIndex 72), (blockIndex 254), mark72, mark254, template221, [
       (EN.Certificate.SharedKeys.v33930, maskMove362), (EN.Certificate.SharedKeys.v39877,
       maskMove885)]⟩,
     ⟨(blockIndex 72), (blockIndex 255), mark72, mark255, template222, [
       (EN.Certificate.SharedKeys.v37021, maskMove442), (EN.Certificate.SharedKeys.v39918,
       maskMove957)]⟩,
     ⟨(blockIndex 72), (blockIndex 257), mark72, mark257, template222, [
       (EN.Certificate.SharedKeys.v37030, maskMove442), (EN.Certificate.SharedKeys.v39925,
       maskMove957)]⟩,
     ⟨(blockIndex 72), (blockIndex 258), mark72, mark258, template222, [
       (EN.Certificate.SharedKeys.v37031, maskMove442), (EN.Certificate.SharedKeys.v39926,
       maskMove957)]⟩,
     ⟨(blockIndex 72), (blockIndex 259), mark72, mark259, template222, [
       (EN.Certificate.SharedKeys.v37012, maskMove442), (EN.Certificate.SharedKeys.v39927,
       maskMove957)]⟩,
     ⟨(blockIndex 72), (blockIndex 260), mark72, mark260, template222, [
       (EN.Certificate.SharedKeys.v37021, maskMove444), (EN.Certificate.SharedKeys.v39928,
       maskMove957)]⟩,
     ⟨(blockIndex 72), (blockIndex 262), mark72, mark262, template222, [
       (EN.Certificate.SharedKeys.v37031, maskMove444), (EN.Certificate.SharedKeys.v39896,
       maskMove957)]⟩,
     ⟨(blockIndex 72), (blockIndex 263), mark72, mark263, template222, [
       (EN.Certificate.SharedKeys.v37032, maskMove442), (EN.Certificate.SharedKeys.v39911,
       maskMove957)]⟩,
     ⟨(blockIndex 72), (blockIndex 264), mark72, mark264, template223, [
       (EN.Certificate.SharedKeys.v38193, maskMove448), (EN.Certificate.SharedKeys.v39979,
       maskMove963)]⟩,
     ⟨(blockIndex 72), (blockIndex 266), mark72, mark266, template223, [
       (EN.Certificate.SharedKeys.v38202, maskMove448), (EN.Certificate.SharedKeys.v39986,
       maskMove963)]⟩,
     ⟨(blockIndex 72), (blockIndex 267), mark72, mark267, template223, [
       (EN.Certificate.SharedKeys.v38203, maskMove448), (EN.Certificate.SharedKeys.v39987,
       maskMove963)]⟩,
     ⟨(blockIndex 72), (blockIndex 268), mark72, mark268, template223, [
       (EN.Certificate.SharedKeys.v38184, maskMove448), (EN.Certificate.SharedKeys.v39948,
       maskMove963)]⟩,
     ⟨(blockIndex 72), (blockIndex 269), mark72, mark269, template223, [
       (EN.Certificate.SharedKeys.v38206, maskMove448), (EN.Certificate.SharedKeys.v39988,
       maskMove963)]⟩,
     ⟨(blockIndex 72), (blockIndex 270), mark72, mark270, template223, [
       (EN.Certificate.SharedKeys.v38207, maskMove448), (EN.Certificate.SharedKeys.v39989,
       maskMove963)]⟩,
     ⟨(blockIndex 72), (blockIndex 272), mark72, mark272, template223, [
       (EN.Certificate.SharedKeys.v38204, maskMove448), (EN.Certificate.SharedKeys.v39957,
       maskMove963)]⟩,
     ⟨(blockIndex 72), (blockIndex 273), mark72, mark273, template223, [
       (EN.Certificate.SharedKeys.v38205, maskMove448), (EN.Certificate.SharedKeys.v39972,
       maskMove963)]⟩,
     ⟨(blockIndex 72), (blockIndex 274), mark72, mark274, template224, [
       (EN.Certificate.SharedKeys.v37146, maskMove452), (EN.Certificate.SharedKeys.v40052,
       maskMove969)]⟩,
     ⟨(blockIndex 72), (blockIndex 275), mark72, mark275, template224, [
       (EN.Certificate.SharedKeys.v37180, maskMove452), (EN.Certificate.SharedKeys.v40060,
       maskMove969)]⟩,
     ⟨(blockIndex 72), (blockIndex 276), mark72, mark276, template224, [
       (EN.Certificate.SharedKeys.v37195, maskMove452), (EN.Certificate.SharedKeys.v40067,
       maskMove969)]⟩,
     ⟨(blockIndex 72), (blockIndex 277), mark72, mark277, template224, [
       (EN.Certificate.SharedKeys.v37196, maskMove452), (EN.Certificate.SharedKeys.v40068,
       maskMove969)]⟩,
     ⟨(blockIndex 72), (blockIndex 278), mark72, mark278, template224, [
       (EN.Certificate.SharedKeys.v37135, maskMove452), (EN.Certificate.SharedKeys.v40069,
       maskMove969)]⟩,
     ⟨(blockIndex 72), (blockIndex 279), mark72, mark279, template224, [
       (EN.Certificate.SharedKeys.v37165, maskMove452), (EN.Certificate.SharedKeys.v40070,
       maskMove969)]⟩,
     ⟨(blockIndex 72), (blockIndex 280), mark72, mark280, template224, [
       (EN.Certificate.SharedKeys.v37156, maskMove452), (EN.Certificate.SharedKeys.v40010,
       maskMove969)]⟩] (by checked_rfl)

end Representatives5728

end EN.Certificate.ReplayFlagActions.Block341
end

section
namespace EN.Certificate.ReplayFlagActions.Block341

namespace Representatives5760


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part013

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part014

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0006

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0007

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 72), (blockIndex 281), mark72, mark281, template224, [
      (EN.Certificate.SharedKeys.v37186, maskMove452), (EN.Certificate.SharedKeys.v40072,
      maskMove969)]⟩,
     ⟨(blockIndex 72), (blockIndex 282), mark72, mark282, template224, [
       (EN.Certificate.SharedKeys.v37197, maskMove452), (EN.Certificate.SharedKeys.v40022,
       maskMove969)]⟩,
     ⟨(blockIndex 72), (blockIndex 283), mark72, mark283, template224, [
       (EN.Certificate.SharedKeys.v37198, maskMove452), (EN.Certificate.SharedKeys.v40043,
       maskMove969)]⟩,
     ⟨(blockIndex 72), (blockIndex 284), mark72, mark284, template225, [
       (EN.Certificate.SharedKeys.v38762, maskMove454), (EN.Certificate.SharedKeys.v40157,
       maskMove972)]⟩,
     ⟨(blockIndex 72), (blockIndex 285), mark72, mark285, template225, [
       (EN.Certificate.SharedKeys.v38767, maskMove454), (EN.Certificate.SharedKeys.v40165,
       maskMove972)]⟩,
     ⟨(blockIndex 72), (blockIndex 286), mark72, mark286, template225, [
       (EN.Certificate.SharedKeys.v38776, maskMove454), (EN.Certificate.SharedKeys.v40172,
       maskMove972)]⟩,
     ⟨(blockIndex 72), (blockIndex 287), mark72, mark287, template225, [
       (EN.Certificate.SharedKeys.v38777, maskMove454), (EN.Certificate.SharedKeys.v40173,
       maskMove972)]⟩,
     ⟨(blockIndex 72), (blockIndex 288), mark72, mark288, template225, [
       (EN.Certificate.SharedKeys.v38750, maskMove454), (EN.Certificate.SharedKeys.v40102,
       maskMove972)]⟩,
     ⟨(blockIndex 72), (blockIndex 289), mark72, mark289, template225, [
       (EN.Certificate.SharedKeys.v38756, maskMove455), (EN.Certificate.SharedKeys.v40174,
       maskMove972)]⟩,
     ⟨(blockIndex 72), (blockIndex 290), mark72, mark290, template225, [
       (EN.Certificate.SharedKeys.v38780, maskMove455), (EN.Certificate.SharedKeys.v40175,
       maskMove972)]⟩,
     ⟨(blockIndex 72), (blockIndex 291), mark72, mark291, template225, [
       (EN.Certificate.SharedKeys.v38772, maskMove455), (EN.Certificate.SharedKeys.v40115,
       maskMove972)]⟩,
     ⟨(blockIndex 72), (blockIndex 292), mark72, mark292, template225, [
       (EN.Certificate.SharedKeys.v38782, maskMove454), (EN.Certificate.SharedKeys.v40177,
       maskMove972)]⟩,
     ⟨(blockIndex 72), (blockIndex 293), mark72, mark293, template225, [
       (EN.Certificate.SharedKeys.v38778, maskMove454), (EN.Certificate.SharedKeys.v40127,
       maskMove972)]⟩,
     ⟨(blockIndex 72), (blockIndex 294), mark72, mark294, template225, [
       (EN.Certificate.SharedKeys.v38779, maskMove454), (EN.Certificate.SharedKeys.v40148,
       maskMove972)]⟩,
     ⟨(blockIndex 72), (blockIndex 316), mark72, mark316, template228, [
       (EN.Certificate.SharedKeys.v37525, maskMove488), (EN.Certificate.SharedKeys.v40240,
       maskMove1019)]⟩,
     ⟨(blockIndex 72), (blockIndex 318), mark72, mark318, template228, [
       (EN.Certificate.SharedKeys.v37539, maskMove488), (EN.Certificate.SharedKeys.v40247,
       maskMove1019)]⟩,
     ⟨(blockIndex 72), (blockIndex 319), mark72, mark319, template228, [
       (EN.Certificate.SharedKeys.v37540, maskMove488), (EN.Certificate.SharedKeys.v40248,
       maskMove1019)]⟩,
     ⟨(blockIndex 72), (blockIndex 320), mark72, mark320, template228, [
       (EN.Certificate.SharedKeys.v37515, maskMove488), (EN.Certificate.SharedKeys.v40249,
       maskMove1019)]⟩,
     ⟨(blockIndex 72), (blockIndex 321), mark72, mark321, template228, [
       (EN.Certificate.SharedKeys.v37533, maskMove488), (EN.Certificate.SharedKeys.v40250,
       maskMove1019)]⟩,
     ⟨(blockIndex 72), (blockIndex 322), mark72, mark322, template228, [
       (EN.Certificate.SharedKeys.v37527, maskMove490), (EN.Certificate.SharedKeys.v40207,
       maskMove1019)]⟩,
     ⟨(blockIndex 72), (blockIndex 325), mark72, mark325, template228, [
       (EN.Certificate.SharedKeys.v37541, maskMove488), (EN.Certificate.SharedKeys.v40218,
       maskMove1019)]⟩,
     ⟨(blockIndex 72), (blockIndex 326), mark72, mark326, template228, [
       (EN.Certificate.SharedKeys.v37542, maskMove488), (EN.Certificate.SharedKeys.v40233,
       maskMove1019)]⟩,
     ⟨(blockIndex 72), (blockIndex 327), mark72, mark327, template229, [
       (EN.Certificate.SharedKeys.v39810, maskMove494), (EN.Certificate.SharedKeys.v40316,
       maskMove1029)]⟩,
     ⟨(blockIndex 72), (blockIndex 329), mark72, mark329, template229, [
       (EN.Certificate.SharedKeys.v39815, maskMove494), (EN.Certificate.SharedKeys.v40323,
       maskMove1029)]⟩,
     ⟨(blockIndex 72), (blockIndex 330), mark72, mark330, template229, [
       (EN.Certificate.SharedKeys.v39816, maskMove494), (EN.Certificate.SharedKeys.v40324,
       maskMove1029)]⟩,
     ⟨(blockIndex 72), (blockIndex 331), mark72, mark331, template229, [
       (EN.Certificate.SharedKeys.v39803, maskMove494), (EN.Certificate.SharedKeys.v40271,
       maskMove1029)]⟩,
     ⟨(blockIndex 72), (blockIndex 332), mark72, mark332, template229, [
       (EN.Certificate.SharedKeys.v39806, maskMove496), (EN.Certificate.SharedKeys.v40325,
       maskMove1029)]⟩,
     ⟨(blockIndex 72), (blockIndex 333), mark72, mark333, template229, [
       (EN.Certificate.SharedKeys.v39819, maskMove496), (EN.Certificate.SharedKeys.v40326,
       maskMove1029)]⟩,
     ⟨(blockIndex 72), (blockIndex 334), mark72, mark334, template229, [
       (EN.Certificate.SharedKeys.v39813, maskMove495), (EN.Certificate.SharedKeys.v40283,
       maskMove1029)]⟩,
     ⟨(blockIndex 72), (blockIndex 337), mark72, mark337, template229, [
       (EN.Certificate.SharedKeys.v39817, maskMove494), (EN.Certificate.SharedKeys.v40294,
       maskMove1029)]⟩,
     ⟨(blockIndex 72), (blockIndex 338), mark72, mark338, template229, [
       (EN.Certificate.SharedKeys.v39818, maskMove494), (EN.Certificate.SharedKeys.v40309,
       maskMove1029)]⟩,
     ⟨(blockIndex 73), (blockIndex 73), mark73, mark73, template205, [
       (EN.Certificate.SharedKeys.v20413, maskMove182), (EN.Certificate.SharedKeys.v30955,
       maskMove708)]⟩] (by checked_rfl)

end Representatives5760

namespace Representatives5792


open EN.Certificate.ReplayGluingRows.Block341

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block341.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block341.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block341.Templates.Part0006

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 73), (blockIndex 74), mark73, mark74, template205, [
      (EN.Certificate.SharedKeys.v20390, maskMove182), (EN.Certificate.SharedKeys.v30956,
      maskMove708)]⟩,
     ⟨(blockIndex 73), (blockIndex 75), mark73, mark75, template205, [
       (EN.Certificate.SharedKeys.v20404, maskMove182), (EN.Certificate.SharedKeys.v30958,
       maskMove708)]⟩,
     ⟨(blockIndex 73), (blockIndex 76), mark73, mark76, template205, [
       (EN.Certificate.SharedKeys.v20410, maskMove183), (EN.Certificate.SharedKeys.v30957,
       maskMove709)]⟩,
     ⟨(blockIndex 73), (blockIndex 79), mark73, mark79, template206, [
       (EN.Certificate.SharedKeys.v20998, maskMove184), (EN.Certificate.SharedKeys.v31099,
       maskMove711)]⟩,
     ⟨(blockIndex 73), (blockIndex 81), mark73, mark81, template206, [
       (EN.Certificate.SharedKeys.v21006, maskMove184), (EN.Certificate.SharedKeys.v31117,
       maskMove711)]⟩,
     ⟨(blockIndex 73), (blockIndex 82), mark73, mark82, template206, [
       (EN.Certificate.SharedKeys.v21011, maskMove184), (EN.Certificate.SharedKeys.v31123,
       maskMove711)]⟩,
     ⟨(blockIndex 73), (blockIndex 83), mark73, mark83, template206, [
       (EN.Certificate.SharedKeys.v21006, maskMove185), (EN.Certificate.SharedKeys.v31110,
       maskMove711)]⟩,
     ⟨(blockIndex 73), (blockIndex 84), mark73, mark84, template206, [
       (EN.Certificate.SharedKeys.v21012, maskMove184), (EN.Certificate.SharedKeys.v31124,
       maskMove711)]⟩,
     ⟨(blockIndex 73), (blockIndex 85), mark73, mark85, template206, [
       (EN.Certificate.SharedKeys.v21013, maskMove184), (EN.Certificate.SharedKeys.v31127,
       maskMove711)]⟩,
     ⟨(blockIndex 73), (blockIndex 86), mark73, mark86, template206, [
       (EN.Certificate.SharedKeys.v21013, maskMove185), (EN.Certificate.SharedKeys.v31125,
       maskMove711)]⟩,
     ⟨(blockIndex 73), (blockIndex 116), mark73, mark116, template207, [
       (EN.Certificate.SharedKeys.v26476, maskMove216), (EN.Certificate.SharedKeys.v36836,
       maskMove732)]⟩,
     ⟨(blockIndex 73), (blockIndex 117), mark73, mark117, template207, [
       (EN.Certificate.SharedKeys.v26477, maskMove216), (EN.Certificate.SharedKeys.v36837,
       maskMove732)]⟩,
     ⟨(blockIndex 73), (blockIndex 118), mark73, mark118, template207, [
       (EN.Certificate.SharedKeys.v26477, maskMove217), (EN.Certificate.SharedKeys.v36837,
       maskMove733)]⟩,
     ⟨(blockIndex 73), (blockIndex 119), mark73, mark119, template207, [
       (EN.Certificate.SharedKeys.v26478, maskMove216), (EN.Certificate.SharedKeys.v36838,
       maskMove732)]⟩,
     ⟨(blockIndex 73), (blockIndex 120), mark73, mark120, template207, [
       (EN.Certificate.SharedKeys.v26479, maskMove216), (EN.Certificate.SharedKeys.v36839,
       maskMove732)]⟩,
     ⟨(blockIndex 73), (blockIndex 121), mark73, mark121, template207, [
       (EN.Certificate.SharedKeys.v26480, maskMove217), (EN.Certificate.SharedKeys.v36840,
       maskMove733)]⟩,
     ⟨(blockIndex 73), (blockIndex 122), mark73, mark122, template208, [
       (EN.Certificate.SharedKeys.v26909, maskMove218), (EN.Certificate.SharedKeys.v36912,
       maskMove734)]⟩,
     ⟨(blockIndex 73), (blockIndex 123), mark73, mark123, template208, [
       (EN.Certificate.SharedKeys.v26920, maskMove218), (EN.Certificate.SharedKeys.v36921,
       maskMove734)]⟩,
     ⟨(blockIndex 73), (blockIndex 124), mark73, mark124, template208, [
       (EN.Certificate.SharedKeys.v26930, maskMove218), (EN.Certificate.SharedKeys.v36931,
       maskMove734)]⟩,
     ⟨(blockIndex 73), (blockIndex 125), mark73, mark125, template208, [
       (EN.Certificate.SharedKeys.v26947, maskMove218), (EN.Certificate.SharedKeys.v36937,
       maskMove734)]⟩,
     ⟨(blockIndex 73), (blockIndex 126), mark73, mark126, template208, [
       (EN.Certificate.SharedKeys.v26939, maskMove218), (EN.Certificate.SharedKeys.v36921,
       maskMove735)]⟩,
     ⟨(blockIndex 73), (blockIndex 127), mark73, mark127, template208, [
       (EN.Certificate.SharedKeys.v26948, maskMove218), (EN.Certificate.SharedKeys.v36938,
       maskMove734)]⟩,
     ⟨(blockIndex 73), (blockIndex 128), mark73, mark128, template208, [
       (EN.Certificate.SharedKeys.v26949, maskMove218), (EN.Certificate.SharedKeys.v36939,
       maskMove734)]⟩,
     ⟨(blockIndex 73), (blockIndex 129), mark73, mark129, template208, [
       (EN.Certificate.SharedKeys.v26950, maskMove218), (EN.Certificate.SharedKeys.v36938,
       maskMove735)]⟩,
     ⟨(blockIndex 73), (blockIndex 130), mark73, mark130, template208, [
       (EN.Certificate.SharedKeys.v26952, maskMove218), (EN.Certificate.SharedKeys.v36941,
       maskMove734)]⟩,
     ⟨(blockIndex 73), (blockIndex 131), mark73, mark131, template208, [
       (EN.Certificate.SharedKeys.v26954, maskMove218), (EN.Certificate.SharedKeys.v36941,
       maskMove735)]⟩,
     ⟨(blockIndex 73), (blockIndex 151), mark73, mark151, template211, [
       (EN.Certificate.SharedKeys.v28974, maskMove263), (EN.Certificate.SharedKeys.v37927,
       maskMove776)]⟩,
     ⟨(blockIndex 73), (blockIndex 153), mark73, mark153, template211, [
       (EN.Certificate.SharedKeys.v28998, maskMove263), (EN.Certificate.SharedKeys.v37938,
       maskMove776)]⟩,
     ⟨(blockIndex 73), (blockIndex 154), mark73, mark154, template211, [
       (EN.Certificate.SharedKeys.v29000, maskMove263), (EN.Certificate.SharedKeys.v37945,
       maskMove776)]⟩,
     ⟨(blockIndex 73), (blockIndex 155), mark73, mark155, template211, [
       (EN.Certificate.SharedKeys.v28963, maskMove263), (EN.Certificate.SharedKeys.v37946,
       maskMove776)]⟩,
     ⟨(blockIndex 73), (blockIndex 156), mark73, mark156, template211, [
       (EN.Certificate.SharedKeys.v28983, maskMove263), (EN.Certificate.SharedKeys.v37948,
       maskMove776)]⟩,
     ⟨(blockIndex 73), (blockIndex 157), mark73, mark157, template211, [
       (EN.Certificate.SharedKeys.v28990, maskMove263), (EN.Certificate.SharedKeys.v37947,
       maskMove776)]⟩] (by checked_rfl)

end Representatives5792

end EN.Certificate.ReplayFlagActions.Block341
end
end
end
end
