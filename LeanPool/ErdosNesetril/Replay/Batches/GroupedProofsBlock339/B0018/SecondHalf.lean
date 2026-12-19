/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Replay.Batches.GroupedProofsBlock339.B0018.FirstHalf

public import LeanPool.ErdosNesetril.Replay.FlagShapes.ShapePage338345
meta import LeanPool.ErdosNesetril.Replay.KernelRfl
public import LeanPool.ErdosNesetril.Certificate.ReplayGluingRows.Block339.Flags
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions
public import LeanPool.ErdosNesetril.Certificate.ReplayObjectiveWitness
public import LeanPool.ErdosNesetril.Certificate.ReplayDirectWitness
public import LeanPool.ErdosNesetril.Certificate.ReplayCompactTargets
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum7
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0259965
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0375919
public import LeanPool.ErdosNesetril.Certificate.ReplayFastTargetImages
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0376319
public import LeanPool.ErdosNesetril.Certificate.ReplayRepresentativeBuilders
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock339FlagMarksPart.B0000
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock339MaskMovesPart.B0000
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock339MaskMovesPart.B0001
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock339TemplatesPart.B0000
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum6
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part011
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part012
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part013
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part008
public import LeanPool.ErdosNesetril.Certificate.ReplayPreparedTargets
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0111991
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0113657
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0114034
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0128831
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions.Block339.FlagMarks.Part012
public import LeanPool.ErdosNesetril.Replay.Keys.P022
public import LeanPool.ErdosNesetril.Replay.Keys.P062
public import LeanPool.ErdosNesetril.Replay.Keys.P063
public import LeanPool.ErdosNesetril.Replay.Keys.P071
public import LeanPool.ErdosNesetril.Replay.Keys.P072
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0120383
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0120570
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0120831
public import LeanPool.ErdosNesetril.Replay.Keys.P067
public import LeanPool.ErdosNesetril.Replay.Keys.P069
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum5
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part002
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part005
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part007
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part008
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part010
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part025
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part039
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part046
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part053
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part060
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0040698
public import LeanPool.ErdosNesetril.Replay.Keys.P010
public import LeanPool.ErdosNesetril.Replay.Keys.P031
public import LeanPool.ErdosNesetril.Replay.Keys.P037
public import LeanPool.ErdosNesetril.Replay.Keys.P038
public import LeanPool.ErdosNesetril.Replay.Keys.P039
public import LeanPool.ErdosNesetril.Replay.Keys.P040
public import LeanPool.ErdosNesetril.Replay.Keys.P041
public import LeanPool.ErdosNesetril.Replay.Keys.P005
public import LeanPool.ErdosNesetril.Replay.Keys.P016
public import LeanPool.ErdosNesetril.Replay.Keys.P019
public import LeanPool.ErdosNesetril.Replay.Keys.P020
public import LeanPool.ErdosNesetril.Replay.Keys.P023
public import LeanPool.ErdosNesetril.Replay.Keys.P024
public import LeanPool.ErdosNesetril.Replay.Keys.P025
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part018
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0048115
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0048627
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part032
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part067
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0048754
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0048694
public import LeanPool.ErdosNesetril.Replay.Keys.P026
public import LeanPool.ErdosNesetril.Replay.Keys.P034
public import LeanPool.ErdosNesetril.Replay.Keys.P045
public import LeanPool.ErdosNesetril.Replay.Keys.P053
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0045055
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0048756
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0044287
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0061176
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0065468
public import LeanPool.ErdosNesetril.Replay.Keys.P036
public import LeanPool.ErdosNesetril.Replay.Keys.P050
public import LeanPool.ErdosNesetril.Replay.Keys.P051
public import LeanPool.ErdosNesetril.Replay.Keys.P054
public import LeanPool.ErdosNesetril.Replay.Keys.P060
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part019
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part010
public import LeanPool.ErdosNesetril.Replay.Keys.P029
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part075
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0044470
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0048565
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0114169
public import LeanPool.ErdosNesetril.Replay.Keys.P047
public import LeanPool.ErdosNesetril.Replay.Keys.P052
public import LeanPool.ErdosNesetril.Replay.Keys.P065
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0380407
public import LeanPool.ErdosNesetril.Replay.Keys.P073
public import LeanPool.ErdosNesetril.Replay.Keys.P030
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0048828
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0114040
public import LeanPool.ErdosNesetril.Replay.Keys.P035
public import LeanPool.ErdosNesetril.Replay.Keys.P048
public import LeanPool.ErdosNesetril.Replay.Keys.P055
public import LeanPool.ErdosNesetril.Replay.Keys.P064
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0044539
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0044536
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0044539
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0111981
public import LeanPool.ErdosNesetril.Replay.Keys.P049
public import LeanPool.ErdosNesetril.Replay.Keys.P061
public import LeanPool.ErdosNesetril.Replay.Keys.P066
public import LeanPool.ErdosNesetril.Replay.Keys.P068

/-! Check a batch of rooted flag data and its contribution to the gluing sum. -/

@[expose] public section
section
section
noncomputable section
section
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives18944


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0011

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0014

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 165), (blockIndex 167), mark165, mark167, template453, [
      (EN.Certificate.SharedKeys.v23548, maskMove628), (EN.Certificate.SharedKeys.v43822,
      maskMove1413)]⟩,
     ⟨(blockIndex 165), (blockIndex 168), mark165, mark168, template453, [
       (EN.Certificate.SharedKeys.v23555, maskMove629), (EN.Certificate.SharedKeys.v43822,
       maskMove1416)]⟩,
     ⟨(blockIndex 165), (blockIndex 169), mark165, mark169, template453, [
       (EN.Certificate.SharedKeys.v23557, maskMove628), (EN.Certificate.SharedKeys.v43814,
       maskMove1413)]⟩,
     ⟨(blockIndex 165), (blockIndex 170), mark165, mark170, template453, [
       (EN.Certificate.SharedKeys.v23558, maskMove628), (EN.Certificate.SharedKeys.v43819,
       maskMove1413)]⟩,
     ⟨(blockIndex 165), (blockIndex 171), mark165, mark171, template453, [
       (EN.Certificate.SharedKeys.v23559, maskMove628), (EN.Certificate.SharedKeys.v43821,
       maskMove1413)]⟩,
     ⟨(blockIndex 165), (blockIndex 172), mark165, mark172, template453, [
       (EN.Certificate.SharedKeys.v23556, maskMove629), (EN.Certificate.SharedKeys.v43823,
       maskMove1414)]⟩,
     ⟨(blockIndex 165), (blockIndex 173), mark165, mark173, template454, [
       (EN.Certificate.SharedKeys.v28322, maskMove631), (EN.Certificate.SharedKeys.v38455,
       maskMove1419)]⟩,
     ⟨(blockIndex 165), (blockIndex 174), mark165, mark174, template454, [
       (EN.Certificate.SharedKeys.v28328, maskMove631), (EN.Certificate.SharedKeys.v38458,
       maskMove1419)]⟩,
     ⟨(blockIndex 165), (blockIndex 175), mark165, mark175, template454, [
       (EN.Certificate.SharedKeys.v28325, maskMove631), (EN.Certificate.SharedKeys.v38461,
       maskMove1419)]⟩,
     ⟨(blockIndex 165), (blockIndex 176), mark165, mark176, template454, [
       (EN.Certificate.SharedKeys.v28313, maskMove631), (EN.Certificate.SharedKeys.v38447,
       maskMove1419)]⟩,
     ⟨(blockIndex 165), (blockIndex 177), mark165, mark177, template454, [
       (EN.Certificate.SharedKeys.v28323, maskMove631), (EN.Certificate.SharedKeys.v38457,
       maskMove1419)]⟩,
     ⟨(blockIndex 165), (blockIndex 178), mark165, mark178, template454, [
       (EN.Certificate.SharedKeys.v28324, maskMove631), (EN.Certificate.SharedKeys.v38456,
       maskMove1419)]⟩,
     ⟨(blockIndex 165), (blockIndex 179), mark165, mark179, template454, [
       (EN.Certificate.SharedKeys.v28329, maskMove631), (EN.Certificate.SharedKeys.v38459,
       maskMove1419)]⟩,
     ⟨(blockIndex 165), (blockIndex 180), mark165, mark180, template454, [
       (EN.Certificate.SharedKeys.v28327, maskMove631), (EN.Certificate.SharedKeys.v38462,
       maskMove1419)]⟩,
     ⟨(blockIndex 165), (blockIndex 181), mark165, mark181, template455, [
       (EN.Certificate.SharedKeys.v32276, maskMove633), (EN.Certificate.SharedKeys.v43873,
       maskMove1423)]⟩,
     ⟨(blockIndex 165), (blockIndex 182), mark165, mark182, template455, [
       (EN.Certificate.SharedKeys.v32277, maskMove633), (EN.Certificate.SharedKeys.v43876,
       maskMove1423)]⟩,
     ⟨(blockIndex 165), (blockIndex 183), mark165, mark183, template455, [
       (EN.Certificate.SharedKeys.v32266, maskMove633), (EN.Certificate.SharedKeys.v43879,
       maskMove1423)]⟩,
     ⟨(blockIndex 165), (blockIndex 184), mark165, mark184, template455, [
       (EN.Certificate.SharedKeys.v32278, maskMove633), (EN.Certificate.SharedKeys.v43878,
       maskMove1423)]⟩,
     ⟨(blockIndex 165), (blockIndex 185), mark165, mark185, template455, [
       (EN.Certificate.SharedKeys.v32282, maskMove633), (EN.Certificate.SharedKeys.v43864,
       maskMove1423)]⟩,
     ⟨(blockIndex 165), (blockIndex 186), mark165, mark186, template455, [
       (EN.Certificate.SharedKeys.v32283, maskMove633), (EN.Certificate.SharedKeys.v43875,
       maskMove1423)]⟩,
     ⟨(blockIndex 165), (blockIndex 187), mark165, mark187, template455, [
       (EN.Certificate.SharedKeys.v32284, maskMove633), (EN.Certificate.SharedKeys.v43874,
       maskMove1423)]⟩,
     ⟨(blockIndex 165), (blockIndex 188), mark165, mark188, template455, [
       (EN.Certificate.SharedKeys.v32285, maskMove633), (EN.Certificate.SharedKeys.v43877,
       maskMove1423)]⟩,
     ⟨(blockIndex 165), (blockIndex 189), mark165, mark189, template455, [
       (EN.Certificate.SharedKeys.v32280, maskMove633), (EN.Certificate.SharedKeys.v43880,
       maskMove1423)]⟩,
     ⟨(blockIndex 165), (blockIndex 190), mark165, mark190, template456, [
       (EN.Certificate.SharedKeys.v28361, maskMove640), (EN.Certificate.SharedKeys.v38476,
       maskMove1431)]⟩,
     ⟨(blockIndex 165), (blockIndex 191), mark165, mark191, template456, [
       (EN.Certificate.SharedKeys.v28328, maskMove640), (EN.Certificate.SharedKeys.v38458,
       maskMove1431)]⟩,
     ⟨(blockIndex 165), (blockIndex 192), mark165, mark192, template456, [
       (EN.Certificate.SharedKeys.v28349, maskMove640), (EN.Certificate.SharedKeys.v38479,
       maskMove1431)]⟩,
     ⟨(blockIndex 165), (blockIndex 193), mark165, mark193, template456, [
       (EN.Certificate.SharedKeys.v28319, maskMove640), (EN.Certificate.SharedKeys.v38450,
       maskMove1431)]⟩,
     ⟨(blockIndex 165), (blockIndex 194), mark165, mark194, template456, [
       (EN.Certificate.SharedKeys.v28362, maskMove640), (EN.Certificate.SharedKeys.v38477,
       maskMove1431)]⟩,
     ⟨(blockIndex 165), (blockIndex 195), mark165, mark195, template456, [
       (EN.Certificate.SharedKeys.v28336, maskMove640), (EN.Certificate.SharedKeys.v38471,
       maskMove1431)]⟩,
     ⟨(blockIndex 165), (blockIndex 196), mark165, mark196, template456, [
       (EN.Certificate.SharedKeys.v28343, maskMove640), (EN.Certificate.SharedKeys.v38465,
       maskMove1431)]⟩,
     ⟨(blockIndex 165), (blockIndex 197), mark165, mark197, template456, [
       (EN.Certificate.SharedKeys.v28358, maskMove640), (EN.Certificate.SharedKeys.v38480,
       maskMove1431)]⟩,
     ⟨(blockIndex 165), (blockIndex 198), mark165, mark198, template457, [
       (EN.Certificate.SharedKeys.v32286, maskMove642), (EN.Certificate.SharedKeys.v43897,
       maskMove1434)]⟩] (by checked_rfl)

end Representatives18944

namespace Representatives18976


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0011

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0014

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 165), (blockIndex 199), mark165, mark199, template457, [
      (EN.Certificate.SharedKeys.v32277, maskMove642), (EN.Certificate.SharedKeys.v43876,
      maskMove1434)]⟩,
     ⟨(blockIndex 165), (blockIndex 200), mark165, mark200, template457, [
       (EN.Certificate.SharedKeys.v32267, maskMove642), (EN.Certificate.SharedKeys.v43900,
       maskMove1434)]⟩,
     ⟨(blockIndex 165), (blockIndex 201), mark165, mark201, template457, [
       (EN.Certificate.SharedKeys.v32287, maskMove642), (EN.Certificate.SharedKeys.v43899,
       maskMove1434)]⟩,
     ⟨(blockIndex 165), (blockIndex 202), mark165, mark202, template457, [
       (EN.Certificate.SharedKeys.v32291, maskMove642), (EN.Certificate.SharedKeys.v43867,
       maskMove1434)]⟩,
     ⟨(blockIndex 165), (blockIndex 203), mark165, mark203, template457, [
       (EN.Certificate.SharedKeys.v32294, maskMove642), (EN.Certificate.SharedKeys.v43898,
       maskMove1434)]⟩,
     ⟨(blockIndex 165), (blockIndex 204), mark165, mark204, template457, [
       (EN.Certificate.SharedKeys.v32292, maskMove642), (EN.Certificate.SharedKeys.v43891,
       maskMove1434)]⟩,
     ⟨(blockIndex 165), (blockIndex 205), mark165, mark205, template457, [
       (EN.Certificate.SharedKeys.v32293, maskMove642), (EN.Certificate.SharedKeys.v43884,
       maskMove1434)]⟩,
     ⟨(blockIndex 165), (blockIndex 206), mark165, mark206, template457, [
       (EN.Certificate.SharedKeys.v32289, maskMove642), (EN.Certificate.SharedKeys.v43901,
       maskMove1434)]⟩,
     ⟨(blockIndex 165), (blockIndex 207), mark165, mark207, template458, [
       (EN.Certificate.SharedKeys.v33127, maskMove652), (EN.Certificate.SharedKeys.v40346,
       maskMove1442)]⟩,
     ⟨(blockIndex 165), (blockIndex 208), mark165, mark208, template458, [
       (EN.Certificate.SharedKeys.v33130, maskMove652), (EN.Certificate.SharedKeys.v40349,
       maskMove1442)]⟩,
     ⟨(blockIndex 165), (blockIndex 209), mark165, mark209, template458, [
       (EN.Certificate.SharedKeys.v33133, maskMove652), (EN.Certificate.SharedKeys.v40353,
       maskMove1442)]⟩,
     ⟨(blockIndex 165), (blockIndex 210), mark165, mark210, template458, [
       (EN.Certificate.SharedKeys.v33120, maskMove652), (EN.Certificate.SharedKeys.v40342,
       maskMove1442)]⟩,
     ⟨(blockIndex 165), (blockIndex 211), mark165, mark211, template458, [
       (EN.Certificate.SharedKeys.v33129, maskMove652), (EN.Certificate.SharedKeys.v40348,
       maskMove1442)]⟩,
     ⟨(blockIndex 165), (blockIndex 212), mark165, mark212, template458, [
       (EN.Certificate.SharedKeys.v33128, maskMove652), (EN.Certificate.SharedKeys.v40347,
       maskMove1442)]⟩,
     ⟨(blockIndex 165), (blockIndex 213), mark165, mark213, template458, [
       (EN.Certificate.SharedKeys.v33132, maskMove652), (EN.Certificate.SharedKeys.v40351,
       maskMove1442)]⟩,
     ⟨(blockIndex 165), (blockIndex 214), mark165, mark214, template458, [
       (EN.Certificate.SharedKeys.v33131, maskMove652), (EN.Certificate.SharedKeys.v40350,
       maskMove1442)]⟩,
     ⟨(blockIndex 165), (blockIndex 215), mark165, mark215, template458, [
       (EN.Certificate.SharedKeys.v33135, maskMove652), (EN.Certificate.SharedKeys.v40354,
       maskMove1442)]⟩,
     ⟨(blockIndex 165), (blockIndex 216), mark165, mark216, template459, [
       (EN.Certificate.SharedKeys.v38191, maskMove658), (EN.Certificate.SharedKeys.v44154,
       maskMove1450)]⟩,
     ⟨(blockIndex 165), (blockIndex 217), mark165, mark217, template459, [
       (EN.Certificate.SharedKeys.v38192, maskMove658), (EN.Certificate.SharedKeys.v44157,
       maskMove1450)]⟩,
     ⟨(blockIndex 165), (blockIndex 218), mark165, mark218, template459, [
       (EN.Certificate.SharedKeys.v38183, maskMove658), (EN.Certificate.SharedKeys.v44161,
       maskMove1450)]⟩,
     ⟨(blockIndex 165), (blockIndex 219), mark165, mark219, template459, [
       (EN.Certificate.SharedKeys.v38193, maskMove658), (EN.Certificate.SharedKeys.v44160,
       maskMove1450)]⟩,
     ⟨(blockIndex 165), (blockIndex 220), mark165, mark220, template459, [
       (EN.Certificate.SharedKeys.v38197, maskMove658), (EN.Certificate.SharedKeys.v44149,
       maskMove1450)]⟩,
     ⟨(blockIndex 165), (blockIndex 221), mark165, mark221, template459, [
       (EN.Certificate.SharedKeys.v38199, maskMove658), (EN.Certificate.SharedKeys.v44156,
       maskMove1450)]⟩,
     ⟨(blockIndex 165), (blockIndex 222), mark165, mark222, template459, [
       (EN.Certificate.SharedKeys.v38198, maskMove658), (EN.Certificate.SharedKeys.v44155,
       maskMove1450)]⟩,
     ⟨(blockIndex 165), (blockIndex 223), mark165, mark223, template459, [
       (EN.Certificate.SharedKeys.v38201, maskMove658), (EN.Certificate.SharedKeys.v44159,
       maskMove1450)]⟩,
     ⟨(blockIndex 165), (blockIndex 224), mark165, mark224, template459, [
       (EN.Certificate.SharedKeys.v38200, maskMove658), (EN.Certificate.SharedKeys.v44158,
       maskMove1450)]⟩,
     ⟨(blockIndex 165), (blockIndex 225), mark165, mark225, template459, [
       (EN.Certificate.SharedKeys.v38195, maskMove658), (EN.Certificate.SharedKeys.v44162,
       maskMove1450)]⟩,
     ⟨(blockIndex 165), (blockIndex 226), mark165, mark226, template460, [
       (EN.Certificate.SharedKeys.v31331, maskMove681), (EN.Certificate.SharedKeys.v44804,
       maskMove1478)]⟩,
     ⟨(blockIndex 165), (blockIndex 227), mark165, mark227, template460, [
       (EN.Certificate.SharedKeys.v31332, maskMove681), (EN.Certificate.SharedKeys.v44806,
       maskMove1478)]⟩,
     ⟨(blockIndex 165), (blockIndex 228), mark165, mark228, template460, [
       (EN.Certificate.SharedKeys.v31313, maskMove681), (EN.Certificate.SharedKeys.v44805,
       maskMove1478)]⟩,
     ⟨(blockIndex 165), (blockIndex 229), mark165, mark229, template460, [
       (EN.Certificate.SharedKeys.v31337, maskMove681), (EN.Certificate.SharedKeys.v44810,
       maskMove1478)]⟩,
     ⟨(blockIndex 165), (blockIndex 230), mark165, mark230, template460, [
       (EN.Certificate.SharedKeys.v31334, maskMove681), (EN.Certificate.SharedKeys.v44807,
       maskMove1478)]⟩] (by checked_rfl)

end Representatives18976

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives19008


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0011

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0014

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 165), (blockIndex 231), mark165, mark231, template460, [
      (EN.Certificate.SharedKeys.v31335, maskMove681), (EN.Certificate.SharedKeys.v44809,
      maskMove1478)]⟩,
     ⟨(blockIndex 165), (blockIndex 232), mark165, mark232, template460, [
       (EN.Certificate.SharedKeys.v31336, maskMove681), (EN.Certificate.SharedKeys.v44808,
       maskMove1478)]⟩,
     ⟨(blockIndex 165), (blockIndex 233), mark165, mark233, template460, [
       (EN.Certificate.SharedKeys.v31320, maskMove681), (EN.Certificate.SharedKeys.v44811,
       maskMove1478)]⟩,
     ⟨(blockIndex 165), (blockIndex 234), mark165, mark234, template461, [
       (EN.Certificate.SharedKeys.v32379, maskMove685), (EN.Certificate.SharedKeys.v44840,
       maskMove1485)]⟩,
     ⟨(blockIndex 165), (blockIndex 235), mark165, mark235, template461, [
       (EN.Certificate.SharedKeys.v32380, maskMove685), (EN.Certificate.SharedKeys.v44841,
       maskMove1485)]⟩,
     ⟨(blockIndex 165), (blockIndex 236), mark165, mark236, template461, [
       (EN.Certificate.SharedKeys.v32371, maskMove685), (EN.Certificate.SharedKeys.v44832,
       maskMove1485)]⟩,
     ⟨(blockIndex 165), (blockIndex 237), mark165, mark237, template461, [
       (EN.Certificate.SharedKeys.v32381, maskMove685), (EN.Certificate.SharedKeys.v44825,
       maskMove1485)]⟩,
     ⟨(blockIndex 165), (blockIndex 238), mark165, mark238, template461, [
       (EN.Certificate.SharedKeys.v32388, maskMove685), (EN.Certificate.SharedKeys.v44847,
       maskMove1485)]⟩,
     ⟨(blockIndex 165), (blockIndex 239), mark165, mark239, template461, [
       (EN.Certificate.SharedKeys.v32385, maskMove685), (EN.Certificate.SharedKeys.v44845,
       maskMove1485)]⟩,
     ⟨(blockIndex 165), (blockIndex 240), mark165, mark240, template461, [
       (EN.Certificate.SharedKeys.v32386, maskMove685), (EN.Certificate.SharedKeys.v44846,
       maskMove1485)]⟩,
     ⟨(blockIndex 165), (blockIndex 241), mark165, mark241, template461, [
       (EN.Certificate.SharedKeys.v32387, maskMove685), (EN.Certificate.SharedKeys.v44843,
       maskMove1485)]⟩,
     ⟨(blockIndex 165), (blockIndex 242), mark165, mark242, template461, [
       (EN.Certificate.SharedKeys.v32383, maskMove685), (EN.Certificate.SharedKeys.v44842,
       maskMove1485)]⟩,
     ⟨(blockIndex 165), (blockIndex 243), mark165, mark243, template462, [
       (EN.Certificate.SharedKeys.v38298, maskMove694), (EN.Certificate.SharedKeys.v44905,
       maskMove1496)]⟩,
     ⟨(blockIndex 165), (blockIndex 244), mark165, mark244, template462, [
       (EN.Certificate.SharedKeys.v38299, maskMove694), (EN.Certificate.SharedKeys.v44906,
       maskMove1496)]⟩,
     ⟨(blockIndex 165), (blockIndex 245), mark165, mark245, template462, [
       (EN.Certificate.SharedKeys.v38288, maskMove694), (EN.Certificate.SharedKeys.v44894,
       maskMove1496)]⟩,
     ⟨(blockIndex 165), (blockIndex 246), mark165, mark246, template462, [
       (EN.Certificate.SharedKeys.v38305, maskMove694), (EN.Certificate.SharedKeys.v44911,
       maskMove1496)]⟩,
     ⟨(blockIndex 165), (blockIndex 247), mark165, mark247, template462, [
       (EN.Certificate.SharedKeys.v38303, maskMove694), (EN.Certificate.SharedKeys.v44910,
       maskMove1496)]⟩,
     ⟨(blockIndex 165), (blockIndex 248), mark165, mark248, template462, [
       (EN.Certificate.SharedKeys.v38304, maskMove694), (EN.Certificate.SharedKeys.v44907,
       maskMove1496)]⟩,
     ⟨(blockIndex 165), (blockIndex 249), mark165, mark249, template462, [
       (EN.Certificate.SharedKeys.v38307, maskMove694), (EN.Certificate.SharedKeys.v44912,
       maskMove1496)]⟩,
     ⟨(blockIndex 165), (blockIndex 250), mark165, mark250, template462, [
       (EN.Certificate.SharedKeys.v38306, maskMove694), (EN.Certificate.SharedKeys.v44908,
       maskMove1496)]⟩,
     ⟨(blockIndex 165), (blockIndex 251), mark165, mark251, template462, [
       (EN.Certificate.SharedKeys.v38301, maskMove694), (EN.Certificate.SharedKeys.v44898,
       maskMove1498)]⟩,
     ⟨(blockIndex 165), (blockIndex 252), mark165, mark252, template463, [
       (EN.Certificate.SharedKeys.v38544, maskMove697), (EN.Certificate.SharedKeys.v44945,
       maskMove1500)]⟩,
     ⟨(blockIndex 165), (blockIndex 253), mark165, mark253, template463, [
       (EN.Certificate.SharedKeys.v38546, maskMove697), (EN.Certificate.SharedKeys.v44946,
       maskMove1500)]⟩,
     ⟨(blockIndex 165), (blockIndex 254), mark165, mark254, template463, [
       (EN.Certificate.SharedKeys.v38533, maskMove697), (EN.Certificate.SharedKeys.v44934,
       maskMove1500)]⟩,
     ⟨(blockIndex 165), (blockIndex 255), mark165, mark255, template463, [
       (EN.Certificate.SharedKeys.v38545, maskMove697), (EN.Certificate.SharedKeys.v44928,
       maskMove1500)]⟩,
     ⟨(blockIndex 165), (blockIndex 256), mark165, mark256, template463, [
       (EN.Certificate.SharedKeys.v38552, maskMove697), (EN.Certificate.SharedKeys.v44951,
       maskMove1500)]⟩,
     ⟨(blockIndex 165), (blockIndex 257), mark165, mark257, template463, [
       (EN.Certificate.SharedKeys.v38550, maskMove697), (EN.Certificate.SharedKeys.v44950,
       maskMove1500)]⟩,
     ⟨(blockIndex 165), (blockIndex 258), mark165, mark258, template463, [
       (EN.Certificate.SharedKeys.v38551, maskMove697), (EN.Certificate.SharedKeys.v44947,
       maskMove1500)]⟩,
     ⟨(blockIndex 165), (blockIndex 259), mark165, mark259, template463, [
       (EN.Certificate.SharedKeys.v38554, maskMove697), (EN.Certificate.SharedKeys.v44952,
       maskMove1500)]⟩,
     ⟨(blockIndex 165), (blockIndex 260), mark165, mark260, template463, [
       (EN.Certificate.SharedKeys.v38553, maskMove697), (EN.Certificate.SharedKeys.v44948,
       maskMove1500)]⟩,
     ⟨(blockIndex 165), (blockIndex 261), mark165, mark261, template463, [
       (EN.Certificate.SharedKeys.v38548, maskMove697), (EN.Certificate.SharedKeys.v44938,
       maskMove1502)]⟩,
     ⟨(blockIndex 165), (blockIndex 262), mark165, mark262, template464, [
       (EN.Certificate.SharedKeys.v38308, maskMove730), (EN.Certificate.SharedKeys.v44913,
       maskMove1528)]⟩] (by checked_rfl)

end Representatives19008

namespace Representatives19040


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0011

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0012

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0014

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 165), (blockIndex 263), mark165, mark263, template464, [
      (EN.Certificate.SharedKeys.v38299, maskMove730), (EN.Certificate.SharedKeys.v44906,
      maskMove1528)]⟩,
     ⟨(blockIndex 165), (blockIndex 264), mark165, mark264, template464, [
       (EN.Certificate.SharedKeys.v38289, maskMove730), (EN.Certificate.SharedKeys.v44895,
       maskMove1528)]⟩,
     ⟨(blockIndex 165), (blockIndex 265), mark165, mark265, template464, [
       (EN.Certificate.SharedKeys.v38314, maskMove730), (EN.Certificate.SharedKeys.v44917,
       maskMove1528)]⟩,
     ⟨(blockIndex 165), (blockIndex 266), mark165, mark266, template464, [
       (EN.Certificate.SharedKeys.v38316, maskMove730), (EN.Certificate.SharedKeys.v44918,
       maskMove1528)]⟩,
     ⟨(blockIndex 165), (blockIndex 267), mark165, mark267, template464, [
       (EN.Certificate.SharedKeys.v38312, maskMove730), (EN.Certificate.SharedKeys.v44916,
       maskMove1528)]⟩,
     ⟨(blockIndex 165), (blockIndex 268), mark165, mark268, template464, [
       (EN.Certificate.SharedKeys.v38313, maskMove730), (EN.Certificate.SharedKeys.v44908,
       maskMove1529)]⟩,
     ⟨(blockIndex 165), (blockIndex 269), mark165, mark269, template464, [
       (EN.Certificate.SharedKeys.v38315, maskMove730), (EN.Certificate.SharedKeys.v44914,
       maskMove1528)]⟩,
     ⟨(blockIndex 165), (blockIndex 270), mark165, mark270, template464, [
       (EN.Certificate.SharedKeys.v38310, maskMove730), (EN.Certificate.SharedKeys.v44899,
       maskMove1529)]⟩,
     ⟨(blockIndex 165), (blockIndex 271), mark165, mark271, template465, [
       (EN.Certificate.SharedKeys.v38565, maskMove733), (EN.Certificate.SharedKeys.v44953,
       maskMove1531)]⟩,
     ⟨(blockIndex 165), (blockIndex 272), mark165, mark272, template465, [
       (EN.Certificate.SharedKeys.v38546, maskMove733), (EN.Certificate.SharedKeys.v44946,
       maskMove1531)]⟩,
     ⟨(blockIndex 165), (blockIndex 273), mark165, mark273, template465, [
       (EN.Certificate.SharedKeys.v38535, maskMove733), (EN.Certificate.SharedKeys.v44935,
       maskMove1531)]⟩,
     ⟨(blockIndex 165), (blockIndex 274), mark165, mark274, template465, [
       (EN.Certificate.SharedKeys.v38556, maskMove733), (EN.Certificate.SharedKeys.v44929,
       maskMove1531)]⟩,
     ⟨(blockIndex 165), (blockIndex 275), mark165, mark275, template465, [
       (EN.Certificate.SharedKeys.v38571, maskMove733), (EN.Certificate.SharedKeys.v44957,
       maskMove1531)]⟩,
     ⟨(blockIndex 165), (blockIndex 276), mark165, mark276, template465, [
       (EN.Certificate.SharedKeys.v38573, maskMove733), (EN.Certificate.SharedKeys.v44958,
       maskMove1531)]⟩,
     ⟨(blockIndex 165), (blockIndex 277), mark165, mark277, template465, [
       (EN.Certificate.SharedKeys.v38569, maskMove733), (EN.Certificate.SharedKeys.v44956,
       maskMove1531)]⟩,
     ⟨(blockIndex 165), (blockIndex 278), mark165, mark278, template465, [
       (EN.Certificate.SharedKeys.v38570, maskMove733), (EN.Certificate.SharedKeys.v44948,
       maskMove1532)]⟩,
     ⟨(blockIndex 165), (blockIndex 279), mark165, mark279, template465, [
       (EN.Certificate.SharedKeys.v38572, maskMove733), (EN.Certificate.SharedKeys.v44954,
       maskMove1531)]⟩,
     ⟨(blockIndex 165), (blockIndex 280), mark165, mark280, template465, [
       (EN.Certificate.SharedKeys.v38567, maskMove733), (EN.Certificate.SharedKeys.v44939,
       maskMove1532)]⟩,
     ⟨(blockIndex 165), (blockIndex 281), mark165, mark281, template466, [
       (EN.Certificate.SharedKeys.v43930, maskMove742), (EN.Certificate.SharedKeys.v44998,
       maskMove1540)]⟩,
     ⟨(blockIndex 165), (blockIndex 282), mark165, mark282, template466, [
       (EN.Certificate.SharedKeys.v43931, maskMove742), (EN.Certificate.SharedKeys.v44999,
       maskMove1540)]⟩,
     ⟨(blockIndex 165), (blockIndex 283), mark165, mark283, template466, [
       (EN.Certificate.SharedKeys.v43922, maskMove742), (EN.Certificate.SharedKeys.v44993,
       maskMove1540)]⟩,
     ⟨(blockIndex 165), (blockIndex 284), mark165, mark284, template466, [
       (EN.Certificate.SharedKeys.v43938, maskMove742), (EN.Certificate.SharedKeys.v45001,
       maskMove1540)]⟩,
     ⟨(blockIndex 165), (blockIndex 285), mark165, mark285, template466, [
       (EN.Certificate.SharedKeys.v43939, maskMove742), (EN.Certificate.SharedKeys.v45002,
       maskMove1540)]⟩,
     ⟨(blockIndex 165), (blockIndex 286), mark165, mark286, template466, [
       (EN.Certificate.SharedKeys.v43935, maskMove742), (EN.Certificate.SharedKeys.v44980,
       maskMove1540)]⟩,
     ⟨(blockIndex 165), (blockIndex 287), mark165, mark287, template466, [
       (EN.Certificate.SharedKeys.v43940, maskMove742), (EN.Certificate.SharedKeys.v45003,
       maskMove1540)]⟩,
     ⟨(blockIndex 165), (blockIndex 288), mark165, mark288, template466, [
       (EN.Certificate.SharedKeys.v43936, maskMove742), (EN.Certificate.SharedKeys.v44981,
       maskMove1542)]⟩,
     ⟨(blockIndex 165), (blockIndex 289), mark165, mark289, template466, [
       (EN.Certificate.SharedKeys.v43937, maskMove742), (EN.Certificate.SharedKeys.v44988,
       maskMove1540)]⟩,
     ⟨(blockIndex 165), (blockIndex 290), mark165, mark290, template466, [
       (EN.Certificate.SharedKeys.v43933, maskMove742), (EN.Certificate.SharedKeys.v44971,
       maskMove1540)]⟩,
     ⟨(blockIndex 165), (blockIndex 291), mark165, mark291, template467, [
       (EN.Certificate.SharedKeys.v43991, maskMove746), (EN.Certificate.SharedKeys.v45052,
       maskMove1545)]⟩,
     ⟨(blockIndex 165), (blockIndex 292), mark165, mark292, template467, [
       (EN.Certificate.SharedKeys.v43992, maskMove746), (EN.Certificate.SharedKeys.v45053,
       maskMove1545)]⟩,
     ⟨(blockIndex 165), (blockIndex 293), mark165, mark293, template467, [
       (EN.Certificate.SharedKeys.v43974, maskMove746), (EN.Certificate.SharedKeys.v45047,
       maskMove1545)]⟩,
     ⟨(blockIndex 165), (blockIndex 294), mark165, mark294, template467, [
       (EN.Certificate.SharedKeys.v43983, maskMove746), (EN.Certificate.SharedKeys.v45016,
       maskMove1545)]⟩] (by checked_rfl)

end Representatives19040

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives19072


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0011

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0012

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0014

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 165), (blockIndex 295), mark165, mark295, template467, [
      (EN.Certificate.SharedKeys.v43999, maskMove746), (EN.Certificate.SharedKeys.v45055,
      maskMove1545)]⟩,
     ⟨(blockIndex 165), (blockIndex 296), mark165, mark296, template467, [
       (EN.Certificate.SharedKeys.v44000, maskMove746), (EN.Certificate.SharedKeys.v45056,
       maskMove1545)]⟩,
     ⟨(blockIndex 165), (blockIndex 297), mark165, mark297, template467, [
       (EN.Certificate.SharedKeys.v43996, maskMove746), (EN.Certificate.SharedKeys.v45034,
       maskMove1545)]⟩,
     ⟨(blockIndex 165), (blockIndex 298), mark165, mark298, template467, [
       (EN.Certificate.SharedKeys.v44001, maskMove746), (EN.Certificate.SharedKeys.v45057,
       maskMove1545)]⟩,
     ⟨(blockIndex 165), (blockIndex 299), mark165, mark299, template467, [
       (EN.Certificate.SharedKeys.v43997, maskMove746), (EN.Certificate.SharedKeys.v45035,
       maskMove1547)]⟩,
     ⟨(blockIndex 165), (blockIndex 300), mark165, mark300, template467, [
       (EN.Certificate.SharedKeys.v43998, maskMove746), (EN.Certificate.SharedKeys.v45042,
       maskMove1545)]⟩,
     ⟨(blockIndex 165), (blockIndex 301), mark165, mark301, template467, [
       (EN.Certificate.SharedKeys.v43994, maskMove746), (EN.Certificate.SharedKeys.v45025,
       maskMove1545)]⟩,
     ⟨(blockIndex 167), (blockIndex 167), mark167, mark167, template453, [
       (EN.Certificate.SharedKeys.v23547, maskMove628), (EN.Certificate.SharedKeys.v43828,
       maskMove1413)]⟩,
     ⟨(blockIndex 167), (blockIndex 168), mark167, mark168, template453, [
       (EN.Certificate.SharedKeys.v23549, maskMove629), (EN.Certificate.SharedKeys.v43829,
       maskMove1414)]⟩,
     ⟨(blockIndex 167), (blockIndex 169), mark167, mark169, template453, [
       (EN.Certificate.SharedKeys.v23551, maskMove628), (EN.Certificate.SharedKeys.v43816,
       maskMove1413)]⟩,
     ⟨(blockIndex 167), (blockIndex 170), mark167, mark170, template453, [
       (EN.Certificate.SharedKeys.v23552, maskMove628), (EN.Certificate.SharedKeys.v43826,
       maskMove1413)]⟩,
     ⟨(blockIndex 167), (blockIndex 172), mark167, mark172, template453, [
       (EN.Certificate.SharedKeys.v23550, maskMove629), (EN.Certificate.SharedKeys.v43830,
       maskMove1414)]⟩,
     ⟨(blockIndex 167), (blockIndex 173), mark167, mark173, template454, [
       (EN.Certificate.SharedKeys.v28325, maskMove631), (EN.Certificate.SharedKeys.v38461,
       maskMove1419)]⟩,
     ⟨(blockIndex 167), (blockIndex 174), mark167, mark174, template454, [
       (EN.Certificate.SharedKeys.v28349, maskMove631), (EN.Certificate.SharedKeys.v38479,
       maskMove1419)]⟩,
     ⟨(blockIndex 167), (blockIndex 175), mark167, mark175, template454, [
       (EN.Certificate.SharedKeys.v28346, maskMove631), (EN.Certificate.SharedKeys.v38488,
       maskMove1419)]⟩,
     ⟨(blockIndex 167), (blockIndex 176), mark167, mark176, template454, [
       (EN.Certificate.SharedKeys.v28316, maskMove631), (EN.Certificate.SharedKeys.v38453,
       maskMove1419)]⟩,
     ⟨(blockIndex 167), (blockIndex 177), mark167, mark177, template454, [
       (EN.Certificate.SharedKeys.v28333, maskMove631), (EN.Certificate.SharedKeys.v38474,
       maskMove1419)]⟩,
     ⟨(blockIndex 167), (blockIndex 178), mark167, mark178, template454, [
       (EN.Certificate.SharedKeys.v28340, maskMove631), (EN.Certificate.SharedKeys.v38468,
       maskMove1419)]⟩,
     ⟨(blockIndex 167), (blockIndex 179), mark167, mark179, template454, [
       (EN.Certificate.SharedKeys.v28350, maskMove631), (EN.Certificate.SharedKeys.v38483,
       maskMove1419)]⟩,
     ⟨(blockIndex 167), (blockIndex 180), mark167, mark180, template454, [
       (EN.Certificate.SharedKeys.v28348, maskMove631), (EN.Certificate.SharedKeys.v38489,
       maskMove1419)]⟩,
     ⟨(blockIndex 167), (blockIndex 181), mark167, mark181, template455, [
       (EN.Certificate.SharedKeys.v32266, maskMove633), (EN.Certificate.SharedKeys.v43879,
       maskMove1423)]⟩,
     ⟨(blockIndex 167), (blockIndex 182), mark167, mark182, template455, [
       (EN.Certificate.SharedKeys.v32267, maskMove633), (EN.Certificate.SharedKeys.v43900,
       maskMove1423)]⟩,
     ⟨(blockIndex 167), (blockIndex 183), mark167, mark183, template455, [
       (EN.Certificate.SharedKeys.v32265, maskMove633), (EN.Certificate.SharedKeys.v43912,
       maskMove1423)]⟩,
     ⟨(blockIndex 167), (blockIndex 184), mark167, mark184, template455, [
       (EN.Certificate.SharedKeys.v32268, maskMove633), (EN.Certificate.SharedKeys.v43909,
       maskMove1423)]⟩,
     ⟨(blockIndex 167), (blockIndex 185), mark167, mark185, template455, [
       (EN.Certificate.SharedKeys.v32272, maskMove633), (EN.Certificate.SharedKeys.v43870,
       maskMove1423)]⟩,
     ⟨(blockIndex 167), (blockIndex 186), mark167, mark186, template455, [
       (EN.Certificate.SharedKeys.v32273, maskMove633), (EN.Certificate.SharedKeys.v43894,
       maskMove1423)]⟩,
     ⟨(blockIndex 167), (blockIndex 187), mark167, mark187, template455, [
       (EN.Certificate.SharedKeys.v32274, maskMove633), (EN.Certificate.SharedKeys.v43887,
       maskMove1423)]⟩,
     ⟨(blockIndex 167), (blockIndex 188), mark167, mark188, template455, [
       (EN.Certificate.SharedKeys.v32275, maskMove633), (EN.Certificate.SharedKeys.v43905,
       maskMove1423)]⟩,
     ⟨(blockIndex 167), (blockIndex 189), mark167, mark189, template455, [
       (EN.Certificate.SharedKeys.v32270, maskMove633), (EN.Certificate.SharedKeys.v43914,
       maskMove1423)]⟩,
     ⟨(blockIndex 167), (blockIndex 207), mark167, mark207, template458, [
       (EN.Certificate.SharedKeys.v33133, maskMove652), (EN.Certificate.SharedKeys.v40353,
       maskMove1442)]⟩,
     ⟨(blockIndex 167), (blockIndex 209), mark167, mark209, template458, [
       (EN.Certificate.SharedKeys.v33151, maskMove652), (EN.Certificate.SharedKeys.v40361,
       maskMove1442)]⟩,
     ⟨(blockIndex 167), (blockIndex 210), mark167, mark210, template458, [
       (EN.Certificate.SharedKeys.v33123, maskMove652), (EN.Certificate.SharedKeys.v40345,
       maskMove1442)]⟩] (by checked_rfl)

end Representatives19072

namespace Representatives19104


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0011

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0014

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 167), (blockIndex 211), mark167, mark211, template458, [
      (EN.Certificate.SharedKeys.v33147, maskMove652), (EN.Certificate.SharedKeys.v40358,
      maskMove1442)]⟩,
     ⟨(blockIndex 167), (blockIndex 212), mark167, mark212, template458, [
       (EN.Certificate.SharedKeys.v33141, maskMove652), (EN.Certificate.SharedKeys.v40354,
       maskMove1445)]⟩,
     ⟨(blockIndex 167), (blockIndex 215), mark167, mark215, template458, [
       (EN.Certificate.SharedKeys.v33153, maskMove652), (EN.Certificate.SharedKeys.v40362,
       maskMove1442)]⟩,
     ⟨(blockIndex 167), (blockIndex 216), mark167, mark216, template459, [
       (EN.Certificate.SharedKeys.v38183, maskMove658), (EN.Certificate.SharedKeys.v44161,
       maskMove1450)]⟩,
     ⟨(blockIndex 167), (blockIndex 218), mark167, mark218, template459, [
       (EN.Certificate.SharedKeys.v38182, maskMove658), (EN.Certificate.SharedKeys.v44172,
       maskMove1450)]⟩,
     ⟨(blockIndex 167), (blockIndex 219), mark167, mark219, template459, [
       (EN.Certificate.SharedKeys.v38184, maskMove658), (EN.Certificate.SharedKeys.v44170,
       maskMove1450)]⟩,
     ⟨(blockIndex 167), (blockIndex 220), mark167, mark220, template459, [
       (EN.Certificate.SharedKeys.v38188, maskMove658), (EN.Certificate.SharedKeys.v44152,
       maskMove1450)]⟩,
     ⟨(blockIndex 167), (blockIndex 221), mark167, mark221, template459, [
       (EN.Certificate.SharedKeys.v38190, maskMove658), (EN.Certificate.SharedKeys.v44167,
       maskMove1450)]⟩,
     ⟨(blockIndex 167), (blockIndex 222), mark167, mark222, template459, [
       (EN.Certificate.SharedKeys.v38189, maskMove658), (EN.Certificate.SharedKeys.v44162,
       maskMove1453)]⟩,
     ⟨(blockIndex 167), (blockIndex 225), mark167, mark225, template459, [
       (EN.Certificate.SharedKeys.v38186, maskMove658), (EN.Certificate.SharedKeys.v44174,
       maskMove1450)]⟩,
     ⟨(blockIndex 167), (blockIndex 226), mark167, mark226, template460, [
       (EN.Certificate.SharedKeys.v31313, maskMove681), (EN.Certificate.SharedKeys.v44805,
       maskMove1478)]⟩,
     ⟨(blockIndex 167), (blockIndex 228), mark167, mark228, template460, [
       (EN.Certificate.SharedKeys.v31310, maskMove681), (EN.Certificate.SharedKeys.v44804,
       maskMove1480)]⟩,
     ⟨(blockIndex 167), (blockIndex 229), mark167, mark229, template460, [
       (EN.Certificate.SharedKeys.v31317, maskMove681), (EN.Certificate.SharedKeys.v44812,
       maskMove1480)]⟩,
     ⟨(blockIndex 167), (blockIndex 230), mark167, mark230, template460, [
       (EN.Certificate.SharedKeys.v31315, maskMove681), (EN.Certificate.SharedKeys.v44811,
       maskMove1480)]⟩,
     ⟨(blockIndex 167), (blockIndex 232), mark167, mark232, template460, [
       (EN.Certificate.SharedKeys.v31316, maskMove681), (EN.Certificate.SharedKeys.v44808,
       maskMove1480)]⟩,
     ⟨(blockIndex 167), (blockIndex 233), mark167, mark233, template460, [
       (EN.Certificate.SharedKeys.v31311, maskMove681), (EN.Certificate.SharedKeys.v44807,
       maskMove1480)]⟩,
     ⟨(blockIndex 167), (blockIndex 234), mark167, mark234, template461, [
       (EN.Certificate.SharedKeys.v32371, maskMove685), (EN.Certificate.SharedKeys.v44832,
       maskMove1485)]⟩,
     ⟨(blockIndex 167), (blockIndex 236), mark167, mark236, template461, [
       (EN.Certificate.SharedKeys.v32370, maskMove685), (EN.Certificate.SharedKeys.v44831,
       maskMove1485)]⟩,
     ⟨(blockIndex 167), (blockIndex 237), mark167, mark237, template461, [
       (EN.Certificate.SharedKeys.v32372, maskMove685), (EN.Certificate.SharedKeys.v44824,
       maskMove1485)]⟩,
     ⟨(blockIndex 167), (blockIndex 238), mark167, mark238, template461, [
       (EN.Certificate.SharedKeys.v32378, maskMove685), (EN.Certificate.SharedKeys.v44839,
       maskMove1485)]⟩,
     ⟨(blockIndex 167), (blockIndex 239), mark167, mark239, template461, [
       (EN.Certificate.SharedKeys.v32376, maskMove685), (EN.Certificate.SharedKeys.v44838,
       maskMove1485)]⟩,
     ⟨(blockIndex 167), (blockIndex 241), mark167, mark241, template461, [
       (EN.Certificate.SharedKeys.v32377, maskMove685), (EN.Certificate.SharedKeys.v44835,
       maskMove1485)]⟩,
     ⟨(blockIndex 167), (blockIndex 242), mark167, mark242, template461, [
       (EN.Certificate.SharedKeys.v32374, maskMove685), (EN.Certificate.SharedKeys.v44834,
       maskMove1485)]⟩,
     ⟨(blockIndex 167), (blockIndex 243), mark167, mark243, template462, [
       (EN.Certificate.SharedKeys.v38288, maskMove694), (EN.Certificate.SharedKeys.v44894,
       maskMove1496)]⟩,
     ⟨(blockIndex 167), (blockIndex 244), mark167, mark244, template462, [
       (EN.Certificate.SharedKeys.v38289, maskMove694), (EN.Certificate.SharedKeys.v44895,
       maskMove1496)]⟩,
     ⟨(blockIndex 167), (blockIndex 245), mark167, mark245, template462, [
       (EN.Certificate.SharedKeys.v38287, maskMove694), (EN.Certificate.SharedKeys.v44893,
       maskMove1496)]⟩,
     ⟨(blockIndex 167), (blockIndex 246), mark167, mark246, template462, [
       (EN.Certificate.SharedKeys.v38295, maskMove694), (EN.Certificate.SharedKeys.v44903,
       maskMove1496)]⟩,
     ⟨(blockIndex 167), (blockIndex 247), mark167, mark247, template462, [
       (EN.Certificate.SharedKeys.v38293, maskMove694), (EN.Certificate.SharedKeys.v44902,
       maskMove1496)]⟩,
     ⟨(blockIndex 167), (blockIndex 248), mark167, mark248, template462, [
       (EN.Certificate.SharedKeys.v38294, maskMove694), (EN.Certificate.SharedKeys.v44898,
       maskMove1496)]⟩,
     ⟨(blockIndex 167), (blockIndex 249), mark167, mark249, template462, [
       (EN.Certificate.SharedKeys.v38297, maskMove694), (EN.Certificate.SharedKeys.v44904,
       maskMove1496)]⟩,
     ⟨(blockIndex 167), (blockIndex 250), mark167, mark250, template462, [
       (EN.Certificate.SharedKeys.v38296, maskMove694), (EN.Certificate.SharedKeys.v44899,
       maskMove1496)]⟩,
     ⟨(blockIndex 167), (blockIndex 251), mark167, mark251, template462, [
       (EN.Certificate.SharedKeys.v38291, maskMove694), (EN.Certificate.SharedKeys.v44897,
       maskMove1496)]⟩] (by checked_rfl)

end Representatives19104

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives19136


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0011

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0012

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0014

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 167), (blockIndex 252), mark167, mark252, template463, [
      (EN.Certificate.SharedKeys.v38533, maskMove697), (EN.Certificate.SharedKeys.v44934,
      maskMove1500)]⟩,
     ⟨(blockIndex 167), (blockIndex 253), mark167, mark253, template463, [
       (EN.Certificate.SharedKeys.v38535, maskMove697), (EN.Certificate.SharedKeys.v44935,
       maskMove1500)]⟩,
     ⟨(blockIndex 167), (blockIndex 254), mark167, mark254, template463, [
       (EN.Certificate.SharedKeys.v38532, maskMove697), (EN.Certificate.SharedKeys.v44933,
       maskMove1500)]⟩,
     ⟨(blockIndex 167), (blockIndex 255), mark167, mark255, template463, [
       (EN.Certificate.SharedKeys.v38534, maskMove697), (EN.Certificate.SharedKeys.v44927,
       maskMove1500)]⟩,
     ⟨(blockIndex 167), (blockIndex 256), mark167, mark256, template463, [
       (EN.Certificate.SharedKeys.v38541, maskMove697), (EN.Certificate.SharedKeys.v44943,
       maskMove1500)]⟩,
     ⟨(blockIndex 167), (blockIndex 257), mark167, mark257, template463, [
       (EN.Certificate.SharedKeys.v38539, maskMove697), (EN.Certificate.SharedKeys.v44942,
       maskMove1500)]⟩,
     ⟨(blockIndex 167), (blockIndex 258), mark167, mark258, template463, [
       (EN.Certificate.SharedKeys.v38540, maskMove697), (EN.Certificate.SharedKeys.v44938,
       maskMove1500)]⟩,
     ⟨(blockIndex 167), (blockIndex 259), mark167, mark259, template463, [
       (EN.Certificate.SharedKeys.v38543, maskMove697), (EN.Certificate.SharedKeys.v44944,
       maskMove1500)]⟩,
     ⟨(blockIndex 167), (blockIndex 260), mark167, mark260, template463, [
       (EN.Certificate.SharedKeys.v38542, maskMove697), (EN.Certificate.SharedKeys.v44939,
       maskMove1500)]⟩,
     ⟨(blockIndex 167), (blockIndex 261), mark167, mark261, template463, [
       (EN.Certificate.SharedKeys.v38537, maskMove697), (EN.Certificate.SharedKeys.v44937,
       maskMove1500)]⟩,
     ⟨(blockIndex 167), (blockIndex 281), mark167, mark281, template466, [
       (EN.Certificate.SharedKeys.v43922, maskMove742), (EN.Certificate.SharedKeys.v44993,
       maskMove1540)]⟩,
     ⟨(blockIndex 167), (blockIndex 283), mark167, mark283, template466, [
       (EN.Certificate.SharedKeys.v43921, maskMove742), (EN.Certificate.SharedKeys.v44992,
       maskMove1540)]⟩,
     ⟨(blockIndex 167), (blockIndex 284), mark167, mark284, template466, [
       (EN.Certificate.SharedKeys.v43928, maskMove742), (EN.Certificate.SharedKeys.v44996,
       maskMove1540)]⟩,
     ⟨(blockIndex 167), (blockIndex 285), mark167, mark285, template466, [
       (EN.Certificate.SharedKeys.v43929, maskMove742), (EN.Certificate.SharedKeys.v44997,
       maskMove1540)]⟩,
     ⟨(blockIndex 167), (blockIndex 286), mark167, mark286, template466, [
       (EN.Certificate.SharedKeys.v43926, maskMove742), (EN.Certificate.SharedKeys.v44979,
       maskMove1540)]⟩,
     ⟨(blockIndex 167), (blockIndex 289), mark167, mark289, template466, [
       (EN.Certificate.SharedKeys.v43927, maskMove742), (EN.Certificate.SharedKeys.v44987,
       maskMove1540)]⟩,
     ⟨(blockIndex 167), (blockIndex 290), mark167, mark290, template466, [
       (EN.Certificate.SharedKeys.v43924, maskMove742), (EN.Certificate.SharedKeys.v44970,
       maskMove1540)]⟩,
     ⟨(blockIndex 167), (blockIndex 291), mark167, mark291, template467, [
       (EN.Certificate.SharedKeys.v43974, maskMove746), (EN.Certificate.SharedKeys.v45047,
       maskMove1545)]⟩,
     ⟨(blockIndex 167), (blockIndex 293), mark167, mark293, template467, [
       (EN.Certificate.SharedKeys.v43972, maskMove746), (EN.Certificate.SharedKeys.v45046,
       maskMove1545)]⟩,
     ⟨(blockIndex 167), (blockIndex 294), mark167, mark294, template467, [
       (EN.Certificate.SharedKeys.v43973, maskMove746), (EN.Certificate.SharedKeys.v45015,
       maskMove1545)]⟩,
     ⟨(blockIndex 167), (blockIndex 295), mark167, mark295, template467, [
       (EN.Certificate.SharedKeys.v43980, maskMove746), (EN.Certificate.SharedKeys.v45050,
       maskMove1545)]⟩,
     ⟨(blockIndex 167), (blockIndex 296), mark167, mark296, template467, [
       (EN.Certificate.SharedKeys.v43981, maskMove746), (EN.Certificate.SharedKeys.v45051,
       maskMove1545)]⟩,
     ⟨(blockIndex 167), (blockIndex 297), mark167, mark297, template467, [
       (EN.Certificate.SharedKeys.v43978, maskMove746), (EN.Certificate.SharedKeys.v45033,
       maskMove1545)]⟩,
     ⟨(blockIndex 167), (blockIndex 300), mark167, mark300, template467, [
       (EN.Certificate.SharedKeys.v43979, maskMove746), (EN.Certificate.SharedKeys.v45041,
       maskMove1545)]⟩,
     ⟨(blockIndex 167), (blockIndex 301), mark167, mark301, template467, [
       (EN.Certificate.SharedKeys.v43976, maskMove746), (EN.Certificate.SharedKeys.v45024,
       maskMove1545)]⟩,
     ⟨(blockIndex 168), (blockIndex 168), mark168, mark168, template453, [
       (EN.Certificate.SharedKeys.v23561, maskMove628), (EN.Certificate.SharedKeys.v43829,
       maskMove1417)]⟩,
     ⟨(blockIndex 168), (blockIndex 169), mark168, mark169, template453, [
       (EN.Certificate.SharedKeys.v23564, maskMove628), (EN.Certificate.SharedKeys.v43816,
       maskMove1415)]⟩,
     ⟨(blockIndex 168), (blockIndex 170), mark168, mark170, template453, [
       (EN.Certificate.SharedKeys.v23565, maskMove628), (EN.Certificate.SharedKeys.v43826,
       maskMove1415)]⟩,
     ⟨(blockIndex 168), (blockIndex 172), mark168, mark172, template453, [
       (EN.Certificate.SharedKeys.v23563, maskMove628), (EN.Certificate.SharedKeys.v43831,
       maskMove1415)]⟩,
     ⟨(blockIndex 168), (blockIndex 173), mark168, mark173, template454, [
       (EN.Certificate.SharedKeys.v28330, maskMove631), (EN.Certificate.SharedKeys.v38461,
       maskMove1420)]⟩,
     ⟨(blockIndex 168), (blockIndex 174), mark168, mark174, template454, [
       (EN.Certificate.SharedKeys.v28363, maskMove631), (EN.Certificate.SharedKeys.v38479,
       maskMove1420)]⟩,
     ⟨(blockIndex 168), (blockIndex 175), mark168, mark175, template454, [
       (EN.Certificate.SharedKeys.v28351, maskMove631), (EN.Certificate.SharedKeys.v38490,
       maskMove1419)]⟩] (by checked_rfl)

end Representatives19136

namespace Representatives19168


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0011

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0014

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 168), (blockIndex 176), mark168, mark176, template454, [
      (EN.Certificate.SharedKeys.v28321, maskMove631), (EN.Certificate.SharedKeys.v38453,
      maskMove1420)]⟩,
     ⟨(blockIndex 168), (blockIndex 177), mark168, mark177, template454, [
       (EN.Certificate.SharedKeys.v28338, maskMove631), (EN.Certificate.SharedKeys.v38474,
       maskMove1420)]⟩,
     ⟨(blockIndex 168), (blockIndex 178), mark168, mark178, template454, [
       (EN.Certificate.SharedKeys.v28345, maskMove631), (EN.Certificate.SharedKeys.v38468,
       maskMove1420)]⟩,
     ⟨(blockIndex 168), (blockIndex 179), mark168, mark179, template454, [
       (EN.Certificate.SharedKeys.v28365, maskMove631), (EN.Certificate.SharedKeys.v38483,
       maskMove1420)]⟩,
     ⟨(blockIndex 168), (blockIndex 180), mark168, mark180, template454, [
       (EN.Certificate.SharedKeys.v28360, maskMove631), (EN.Certificate.SharedKeys.v38491,
       maskMove1420)]⟩,
     ⟨(blockIndex 168), (blockIndex 181), mark168, mark181, template455, [
       (EN.Certificate.SharedKeys.v32279, maskMove633), (EN.Certificate.SharedKeys.v43879,
       maskMove1424)]⟩,
     ⟨(blockIndex 168), (blockIndex 182), mark168, mark182, template455, [
       (EN.Certificate.SharedKeys.v32288, maskMove633), (EN.Certificate.SharedKeys.v43900,
       maskMove1424)]⟩,
     ⟨(blockIndex 168), (blockIndex 183), mark168, mark183, template455, [
       (EN.Certificate.SharedKeys.v32269, maskMove633), (EN.Certificate.SharedKeys.v43913,
       maskMove1423)]⟩,
     ⟨(blockIndex 168), (blockIndex 184), mark168, mark184, template455, [
       (EN.Certificate.SharedKeys.v32296, maskMove633), (EN.Certificate.SharedKeys.v43909,
       maskMove1424)]⟩,
     ⟨(blockIndex 168), (blockIndex 185), mark168, mark185, template455, [
       (EN.Certificate.SharedKeys.v32306, maskMove633), (EN.Certificate.SharedKeys.v43870,
       maskMove1424)]⟩,
     ⟨(blockIndex 168), (blockIndex 186), mark168, mark186, template455, [
       (EN.Certificate.SharedKeys.v32307, maskMove633), (EN.Certificate.SharedKeys.v43894,
       maskMove1424)]⟩,
     ⟨(blockIndex 168), (blockIndex 187), mark168, mark187, template455, [
       (EN.Certificate.SharedKeys.v32308, maskMove633), (EN.Certificate.SharedKeys.v43887,
       maskMove1424)]⟩,
     ⟨(blockIndex 168), (blockIndex 188), mark168, mark188, template455, [
       (EN.Certificate.SharedKeys.v32309, maskMove633), (EN.Certificate.SharedKeys.v43905,
       maskMove1424)]⟩,
     ⟨(blockIndex 168), (blockIndex 189), mark168, mark189, template455, [
       (EN.Certificate.SharedKeys.v32304, maskMove633), (EN.Certificate.SharedKeys.v43915,
       maskMove1424)]⟩,
     ⟨(blockIndex 168), (blockIndex 207), mark168, mark207, template458, [
       (EN.Certificate.SharedKeys.v33136, maskMove652), (EN.Certificate.SharedKeys.v40353,
       maskMove1443)]⟩,
     ⟨(blockIndex 168), (blockIndex 209), mark168, mark209, template458, [
       (EN.Certificate.SharedKeys.v33154, maskMove652), (EN.Certificate.SharedKeys.v40363,
       maskMove1442)]⟩,
     ⟨(blockIndex 168), (blockIndex 210), mark168, mark210, template458, [
       (EN.Certificate.SharedKeys.v33126, maskMove652), (EN.Certificate.SharedKeys.v40345,
       maskMove1443)]⟩,
     ⟨(blockIndex 168), (blockIndex 211), mark168, mark211, template458, [
       (EN.Certificate.SharedKeys.v33150, maskMove652), (EN.Certificate.SharedKeys.v40358,
       maskMove1443)]⟩,
     ⟨(blockIndex 168), (blockIndex 212), mark168, mark212, template458, [
       (EN.Certificate.SharedKeys.v33144, maskMove652), (EN.Certificate.SharedKeys.v40354,
       maskMove1446)]⟩,
     ⟨(blockIndex 168), (blockIndex 215), mark168, mark215, template458, [
       (EN.Certificate.SharedKeys.v33159, maskMove652), (EN.Certificate.SharedKeys.v40364,
       maskMove1445)]⟩,
     ⟨(blockIndex 168), (blockIndex 216), mark168, mark216, template459, [
       (EN.Certificate.SharedKeys.v38194, maskMove658), (EN.Certificate.SharedKeys.v44161,
       maskMove1451)]⟩,
     ⟨(blockIndex 168), (blockIndex 218), mark168, mark218, template459, [
       (EN.Certificate.SharedKeys.v38185, maskMove658), (EN.Certificate.SharedKeys.v44173,
       maskMove1450)]⟩,
     ⟨(blockIndex 168), (blockIndex 219), mark168, mark219, template459, [
       (EN.Certificate.SharedKeys.v38203, maskMove658), (EN.Certificate.SharedKeys.v44170,
       maskMove1451)]⟩,
     ⟨(blockIndex 168), (blockIndex 220), mark168, mark220, template459, [
       (EN.Certificate.SharedKeys.v38212, maskMove658), (EN.Certificate.SharedKeys.v44152,
       maskMove1451)]⟩,
     ⟨(blockIndex 168), (blockIndex 221), mark168, mark221, template459, [
       (EN.Certificate.SharedKeys.v38214, maskMove658), (EN.Certificate.SharedKeys.v44167,
       maskMove1451)]⟩,
     ⟨(blockIndex 168), (blockIndex 222), mark168, mark222, template459, [
       (EN.Certificate.SharedKeys.v38213, maskMove658), (EN.Certificate.SharedKeys.v44162,
       maskMove1454)]⟩,
     ⟨(blockIndex 168), (blockIndex 225), mark168, mark225, template459, [
       (EN.Certificate.SharedKeys.v38210, maskMove658), (EN.Certificate.SharedKeys.v44175,
       maskMove1451)]⟩,
     ⟨(blockIndex 168), (blockIndex 226), mark168, mark226, template460, [
       (EN.Certificate.SharedKeys.v31333, maskMove681), (EN.Certificate.SharedKeys.v44805,
       maskMove1479)]⟩,
     ⟨(blockIndex 168), (blockIndex 228), mark168, mark228, template460, [
       (EN.Certificate.SharedKeys.v31314, maskMove681), (EN.Certificate.SharedKeys.v44806,
       maskMove1480)]⟩,
     ⟨(blockIndex 168), (blockIndex 229), mark168, mark229, template460, [
       (EN.Certificate.SharedKeys.v31341, maskMove681), (EN.Certificate.SharedKeys.v44812,
       maskMove1481)]⟩,
     ⟨(blockIndex 168), (blockIndex 230), mark168, mark230, template460, [
       (EN.Certificate.SharedKeys.v31339, maskMove681), (EN.Certificate.SharedKeys.v44811,
       maskMove1481)]⟩,
     ⟨(blockIndex 168), (blockIndex 232), mark168, mark232, template460, [
       (EN.Certificate.SharedKeys.v31340, maskMove681), (EN.Certificate.SharedKeys.v44808,
       maskMove1481)]⟩] (by checked_rfl)

end Representatives19168

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives1920


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part001

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part002

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0002

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 12), (blockIndex 32), mark12, mark32, template77, [
      (EN.Certificate.SharedKeys.v16582, maskMove88), (EN.Certificate.SharedKeys.v22283,
      maskMove833)]⟩,
     ⟨(blockIndex 12), (blockIndex 33), mark12, mark33, template77, [
       (EN.Certificate.SharedKeys.v16589, maskMove88), (EN.Certificate.SharedKeys.v22291,
       maskMove833)]⟩,
     ⟨(blockIndex 12), (blockIndex 34), mark12, mark34, template77, [
       (EN.Certificate.SharedKeys.v16601, maskMove87), (EN.Certificate.SharedKeys.v22299,
       maskMove833)]⟩,
     ⟨(blockIndex 12), (blockIndex 35), mark12, mark35, template77, [
       (EN.Certificate.SharedKeys.v16595, maskMove88), (EN.Certificate.SharedKeys.v22274,
       maskMove833)]⟩,
     ⟨(blockIndex 12), (blockIndex 36), mark12, mark36, template77, [
       (EN.Certificate.SharedKeys.v16602, maskMove88), (EN.Certificate.SharedKeys.v22302,
       maskMove833)]⟩,
     ⟨(blockIndex 12), (blockIndex 37), mark12, mark37, template77, [
       (EN.Certificate.SharedKeys.v16603, maskMove88), (EN.Certificate.SharedKeys.v22303,
       maskMove833)]⟩,
     ⟨(blockIndex 12), (blockIndex 38), mark12, mark38, template77, [
       (EN.Certificate.SharedKeys.v16604, maskMove88), (EN.Certificate.SharedKeys.v22300,
       maskMove833)]⟩,
     ⟨(blockIndex 12), (blockIndex 39), mark12, mark39, template77, [
       (EN.Certificate.SharedKeys.v16605, maskMove88), (EN.Certificate.SharedKeys.v22304,
       maskMove833)]⟩,
     ⟨(blockIndex 12), (blockIndex 61), mark12, mark61, template81, [
       (EN.Certificate.SharedKeys.v17753, maskMove103), (EN.Certificate.SharedKeys.v22811,
       maskMove847)]⟩,
     ⟨(blockIndex 12), (blockIndex 63), mark12, mark63, template81, [
       (EN.Certificate.SharedKeys.v17758, maskMove102), (EN.Certificate.SharedKeys.v22820,
       maskMove847)]⟩,
     ⟨(blockIndex 12), (blockIndex 64), mark12, mark64, template81, [
       (EN.Certificate.SharedKeys.v17759, maskMove103), (EN.Certificate.SharedKeys.v22823,
       maskMove847)]⟩,
     ⟨(blockIndex 12), (blockIndex 65), mark12, mark65, template81, [
       (EN.Certificate.SharedKeys.v17760, maskMove103), (EN.Certificate.SharedKeys.v22824,
       maskMove847)]⟩,
     ⟨(blockIndex 12), (blockIndex 66), mark12, mark66, template81, [
       (EN.Certificate.SharedKeys.v17760, maskMove105), (EN.Certificate.SharedKeys.v22821,
       maskMove847)]⟩,
     ⟨(blockIndex 12), (blockIndex 69), mark12, mark69, template82, [
       (EN.Certificate.SharedKeys.v17826, maskMove108), (EN.Certificate.SharedKeys.v22853,
       maskMove849)]⟩,
     ⟨(blockIndex 12), (blockIndex 71), mark12, mark71, template82, [
       (EN.Certificate.SharedKeys.v17838, maskMove107), (EN.Certificate.SharedKeys.v22862,
       maskMove849)]⟩,
     ⟨(blockIndex 12), (blockIndex 72), mark12, mark72, template82, [
       (EN.Certificate.SharedKeys.v17833, maskMove108), (EN.Certificate.SharedKeys.v22845,
       maskMove849)]⟩,
     ⟨(blockIndex 12), (blockIndex 73), mark12, mark73, template82, [
       (EN.Certificate.SharedKeys.v17839, maskMove108), (EN.Certificate.SharedKeys.v22865,
       maskMove849)]⟩,
     ⟨(blockIndex 12), (blockIndex 74), mark12, mark74, template82, [
       (EN.Certificate.SharedKeys.v17841, maskMove108), (EN.Certificate.SharedKeys.v22866,
       maskMove849)]⟩,
     ⟨(blockIndex 12), (blockIndex 75), mark12, mark75, template82, [
       (EN.Certificate.SharedKeys.v17840, maskMove108), (EN.Certificate.SharedKeys.v22863,
       maskMove849)]⟩,
     ⟨(blockIndex 12), (blockIndex 78), mark12, mark78, template83, [
       (EN.Certificate.SharedKeys.v04574, maskMove3)]⟩,
     ⟨(blockIndex 12), (blockIndex 79), mark12, mark79, template84, [
       (EN.Certificate.SharedKeys.v16468, maskMove129), (EN.Certificate.SharedKeys.v22328,
       maskMove864)]⟩,
     ⟨(blockIndex 12), (blockIndex 82), mark12, mark82, template83, [
       (EN.Certificate.SharedKeys.v04604, maskMove2)]⟩,
     ⟨(blockIndex 12), (blockIndex 83), mark12, mark83, template84, [
       (EN.Certificate.SharedKeys.v16474, maskMove128), (EN.Certificate.SharedKeys.v22336,
       maskMove864)]⟩,
     ⟨(blockIndex 12), (blockIndex 84), mark12, mark84, template83, [
       (EN.Certificate.SharedKeys.v04610, maskMove3)]⟩,
     ⟨(blockIndex 12), (blockIndex 85), mark12, mark85, template84, [
       (EN.Certificate.SharedKeys.v16477, maskMove129), (EN.Certificate.SharedKeys.v22340,
       maskMove864)]⟩,
     ⟨(blockIndex 12), (blockIndex 86), mark12, mark86, template83, [
       (EN.Certificate.SharedKeys.v04616, maskMove3)]⟩,
     ⟨(blockIndex 12), (blockIndex 87), mark12, mark87, template84, [
       (EN.Certificate.SharedKeys.v16475, maskMove129), (EN.Certificate.SharedKeys.v22339,
       maskMove864)]⟩,
     ⟨(blockIndex 12), (blockIndex 90), mark12, mark90, template84, [
       (EN.Certificate.SharedKeys.v16476, maskMove129), (EN.Certificate.SharedKeys.v22337,
       maskMove864)]⟩,
     ⟨(blockIndex 12), (blockIndex 91), mark12, mark91, template85, [
       (EN.Certificate.SharedKeys.v16619, maskMove132), (EN.Certificate.SharedKeys.v22367,
       maskMove866)]⟩,
     ⟨(blockIndex 12), (blockIndex 93), mark12, mark93, template85, [
       (EN.Certificate.SharedKeys.v16630, maskMove131), (EN.Certificate.SharedKeys.v22375,
       maskMove866)]⟩,
     ⟨(blockIndex 12), (blockIndex 94), mark12, mark94, template85, [
       (EN.Certificate.SharedKeys.v16625, maskMove132), (EN.Certificate.SharedKeys.v22359,
       maskMove866)]⟩,
     ⟨(blockIndex 12), (blockIndex 95), mark12, mark95, template85, [
       (EN.Certificate.SharedKeys.v16633, maskMove132), (EN.Certificate.SharedKeys.v22379,
       maskMove866)]⟩] (by checked_rfl)

end Representatives1920

namespace Representatives1952


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0002

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 12), (blockIndex 96), mark12, mark96, template85, [
      (EN.Certificate.SharedKeys.v16631, maskMove132), (EN.Certificate.SharedKeys.v22378,
      maskMove866)]⟩,
     ⟨(blockIndex 12), (blockIndex 98), mark12, mark98, template85, [
       (EN.Certificate.SharedKeys.v16632, maskMove132), (EN.Certificate.SharedKeys.v22376,
       maskMove866)]⟩,
     ⟨(blockIndex 12), (blockIndex 99), mark12, mark99, template86, [
       (EN.Certificate.SharedKeys.v17788, maskMove140), (EN.Certificate.SharedKeys.v22957,
       maskMove872)]⟩,
     ⟨(blockIndex 12), (blockIndex 100), mark12, mark100, template86, [
       (EN.Certificate.SharedKeys.v17795, maskMove140), (EN.Certificate.SharedKeys.v22966,
       maskMove872)]⟩,
     ⟨(blockIndex 12), (blockIndex 101), mark12, mark101, template86, [
       (EN.Certificate.SharedKeys.v17802, maskMove139), (EN.Certificate.SharedKeys.v22975,
       maskMove872)]⟩,
     ⟨(blockIndex 12), (blockIndex 102), mark12, mark102, template86, [
       (EN.Certificate.SharedKeys.v17804, maskMove140), (EN.Certificate.SharedKeys.v22980,
       maskMove872)]⟩,
     ⟨(blockIndex 12), (blockIndex 103), mark12, mark103, template86, [
       (EN.Certificate.SharedKeys.v17803, maskMove140), (EN.Certificate.SharedKeys.v22979,
       maskMove872)]⟩,
     ⟨(blockIndex 12), (blockIndex 104), mark12, mark104, template86, [
       (EN.Certificate.SharedKeys.v17805, maskMove140), (EN.Certificate.SharedKeys.v22976,
       maskMove872)]⟩,
     ⟨(blockIndex 12), (blockIndex 105), mark12, mark105, template86, [
       (EN.Certificate.SharedKeys.v17806, maskMove140), (EN.Certificate.SharedKeys.v22981,
       maskMove872)]⟩,
     ⟨(blockIndex 12), (blockIndex 106), mark12, mark106, template86, [
       (EN.Certificate.SharedKeys.v17807, maskMove140), (EN.Certificate.SharedKeys.v22977,
       maskMove872)]⟩,
     ⟨(blockIndex 12), (blockIndex 107), mark12, mark107, template87, [
       (EN.Certificate.SharedKeys.v17869, maskMove142), (EN.Certificate.SharedKeys.v23023,
       maskMove873)]⟩,
     ⟨(blockIndex 12), (blockIndex 108), mark12, mark108, template87, [
       (EN.Certificate.SharedKeys.v17875, maskMove142), (EN.Certificate.SharedKeys.v23032,
       maskMove873)]⟩,
     ⟨(blockIndex 12), (blockIndex 109), mark12, mark109, template87, [
       (EN.Certificate.SharedKeys.v17882, maskMove141), (EN.Certificate.SharedKeys.v23041,
       maskMove873)]⟩,
     ⟨(blockIndex 12), (blockIndex 110), mark12, mark110, template87, [
       (EN.Certificate.SharedKeys.v17875, maskMove144), (EN.Certificate.SharedKeys.v23013,
       maskMove873)]⟩,
     ⟨(blockIndex 12), (blockIndex 111), mark12, mark111, template87, [
       (EN.Certificate.SharedKeys.v17884, maskMove142), (EN.Certificate.SharedKeys.v23046,
       maskMove873)]⟩,
     ⟨(blockIndex 12), (blockIndex 112), mark12, mark112, template87, [
       (EN.Certificate.SharedKeys.v17883, maskMove142), (EN.Certificate.SharedKeys.v23045,
       maskMove873)]⟩,
     ⟨(blockIndex 12), (blockIndex 113), mark12, mark113, template87, [
       (EN.Certificate.SharedKeys.v17884, maskMove144), (EN.Certificate.SharedKeys.v23042,
       maskMove873)]⟩,
     ⟨(blockIndex 12), (blockIndex 114), mark12, mark114, template87, [
       (EN.Certificate.SharedKeys.v17885, maskMove142), (EN.Certificate.SharedKeys.v23047,
       maskMove873)]⟩,
     ⟨(blockIndex 12), (blockIndex 115), mark12, mark115, template87, [
       (EN.Certificate.SharedKeys.v17885, maskMove144), (EN.Certificate.SharedKeys.v23043,
       maskMove873)]⟩,
     ⟨(blockIndex 12), (blockIndex 133), mark12, mark133, template90, [
       (EN.Certificate.SharedKeys.v21574, maskMove174), (EN.Certificate.SharedKeys.v23330,
       maskMove909)]⟩,
     ⟨(blockIndex 12), (blockIndex 135), mark12, mark135, template90, [
       (EN.Certificate.SharedKeys.v21580, maskMove173), (EN.Certificate.SharedKeys.v23340,
       maskMove909)]⟩,
     ⟨(blockIndex 12), (blockIndex 136), mark12, mark136, template90, [
       (EN.Certificate.SharedKeys.v21581, maskMove174), (EN.Certificate.SharedKeys.v23344,
       maskMove909)]⟩,
     ⟨(blockIndex 12), (blockIndex 137), mark12, mark137, template90, [
       (EN.Certificate.SharedKeys.v21582, maskMove174), (EN.Certificate.SharedKeys.v23345,
       maskMove909)]⟩,
     ⟨(blockIndex 12), (blockIndex 138), mark12, mark138, template90, [
       (EN.Certificate.SharedKeys.v21582, maskMove176), (EN.Certificate.SharedKeys.v23341,
       maskMove909)]⟩,
     ⟨(blockIndex 12), (blockIndex 141), mark12, mark141, template90, [
       (EN.Certificate.SharedKeys.v21583, maskMove174), (EN.Certificate.SharedKeys.v23342,
       maskMove909)]⟩,
     ⟨(blockIndex 12), (blockIndex 142), mark12, mark142, template91, [
       (EN.Certificate.SharedKeys.v21595, maskMove179), (EN.Certificate.SharedKeys.v23381,
       maskMove911)]⟩,
     ⟨(blockIndex 12), (blockIndex 144), mark12, mark144, template91, [
       (EN.Certificate.SharedKeys.v21601, maskMove178), (EN.Certificate.SharedKeys.v23391,
       maskMove911)]⟩,
     ⟨(blockIndex 12), (blockIndex 145), mark12, mark145, template91, [
       (EN.Certificate.SharedKeys.v21595, maskMove184), (EN.Certificate.SharedKeys.v23372,
       maskMove911)]⟩,
     ⟨(blockIndex 12), (blockIndex 146), mark12, mark146, template91, [
       (EN.Certificate.SharedKeys.v21602, maskMove179), (EN.Certificate.SharedKeys.v23395,
       maskMove911)]⟩,
     ⟨(blockIndex 12), (blockIndex 147), mark12, mark147, template91, [
       (EN.Certificate.SharedKeys.v21603, maskMove179), (EN.Certificate.SharedKeys.v23396,
       maskMove911)]⟩,
     ⟨(blockIndex 12), (blockIndex 148), mark12, mark148, template91, [
       (EN.Certificate.SharedKeys.v21602, maskMove181), (EN.Certificate.SharedKeys.v23392,
       maskMove911)]⟩,
     ⟨(blockIndex 12), (blockIndex 151), mark12, mark151, template91, [
       (EN.Certificate.SharedKeys.v21603, maskMove184), (EN.Certificate.SharedKeys.v23393,
       maskMove911)]⟩] (by checked_rfl)

end Representatives1952

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives19200


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0011

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0012

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0014

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 168), (blockIndex 233), mark168, mark233, template460, [
      (EN.Certificate.SharedKeys.v31321, maskMove681), (EN.Certificate.SharedKeys.v44809,
      maskMove1481)]⟩,
     ⟨(blockIndex 168), (blockIndex 234), mark168, mark234, template461, [
       (EN.Certificate.SharedKeys.v32382, maskMove685), (EN.Certificate.SharedKeys.v44832,
       maskMove1486)]⟩,
     ⟨(blockIndex 168), (blockIndex 236), mark168, mark236, template461, [
       (EN.Certificate.SharedKeys.v32373, maskMove685), (EN.Certificate.SharedKeys.v44833,
       maskMove1485)]⟩,
     ⟨(blockIndex 168), (blockIndex 237), mark168, mark237, template461, [
       (EN.Certificate.SharedKeys.v32390, maskMove685), (EN.Certificate.SharedKeys.v44824,
       maskMove1486)]⟩,
     ⟨(blockIndex 168), (blockIndex 238), mark168, mark238, template461, [
       (EN.Certificate.SharedKeys.v32401, maskMove685), (EN.Certificate.SharedKeys.v44839,
       maskMove1486)]⟩,
     ⟨(blockIndex 168), (blockIndex 239), mark168, mark239, template461, [
       (EN.Certificate.SharedKeys.v32399, maskMove685), (EN.Certificate.SharedKeys.v44838,
       maskMove1486)]⟩,
     ⟨(blockIndex 168), (blockIndex 241), mark168, mark241, template461, [
       (EN.Certificate.SharedKeys.v32400, maskMove685), (EN.Certificate.SharedKeys.v44835,
       maskMove1486)]⟩,
     ⟨(blockIndex 168), (blockIndex 242), mark168, mark242, template461, [
       (EN.Certificate.SharedKeys.v32397, maskMove685), (EN.Certificate.SharedKeys.v44836,
       maskMove1486)]⟩,
     ⟨(blockIndex 168), (blockIndex 243), mark168, mark243, template462, [
       (EN.Certificate.SharedKeys.v38300, maskMove694), (EN.Certificate.SharedKeys.v44894,
       maskMove1497)]⟩,
     ⟨(blockIndex 168), (blockIndex 244), mark168, mark244, template462, [
       (EN.Certificate.SharedKeys.v38309, maskMove694), (EN.Certificate.SharedKeys.v44895,
       maskMove1497)]⟩,
     ⟨(blockIndex 168), (blockIndex 245), mark168, mark245, template462, [
       (EN.Certificate.SharedKeys.v38290, maskMove694), (EN.Certificate.SharedKeys.v44896,
       maskMove1496)]⟩,
     ⟨(blockIndex 168), (blockIndex 246), mark168, mark246, template462, [
       (EN.Certificate.SharedKeys.v38322, maskMove694), (EN.Certificate.SharedKeys.v44903,
       maskMove1497)]⟩,
     ⟨(blockIndex 168), (blockIndex 247), mark168, mark247, template462, [
       (EN.Certificate.SharedKeys.v38320, maskMove694), (EN.Certificate.SharedKeys.v44902,
       maskMove1497)]⟩,
     ⟨(blockIndex 168), (blockIndex 248), mark168, mark248, template462, [
       (EN.Certificate.SharedKeys.v38321, maskMove694), (EN.Certificate.SharedKeys.v44898,
       maskMove1497)]⟩,
     ⟨(blockIndex 168), (blockIndex 249), mark168, mark249, template462, [
       (EN.Certificate.SharedKeys.v38324, maskMove694), (EN.Certificate.SharedKeys.v44904,
       maskMove1497)]⟩,
     ⟨(blockIndex 168), (blockIndex 250), mark168, mark250, template462, [
       (EN.Certificate.SharedKeys.v38323, maskMove694), (EN.Certificate.SharedKeys.v44899,
       maskMove1497)]⟩,
     ⟨(blockIndex 168), (blockIndex 251), mark168, mark251, template462, [
       (EN.Certificate.SharedKeys.v38318, maskMove694), (EN.Certificate.SharedKeys.v44900,
       maskMove1497)]⟩,
     ⟨(blockIndex 168), (blockIndex 252), mark168, mark252, template463, [
       (EN.Certificate.SharedKeys.v38547, maskMove697), (EN.Certificate.SharedKeys.v44934,
       maskMove1501)]⟩,
     ⟨(blockIndex 168), (blockIndex 253), mark168, mark253, template463, [
       (EN.Certificate.SharedKeys.v38566, maskMove697), (EN.Certificate.SharedKeys.v44935,
       maskMove1501)]⟩,
     ⟨(blockIndex 168), (blockIndex 254), mark168, mark254, template463, [
       (EN.Certificate.SharedKeys.v38536, maskMove697), (EN.Certificate.SharedKeys.v44936,
       maskMove1500)]⟩,
     ⟨(blockIndex 168), (blockIndex 255), mark168, mark255, template463, [
       (EN.Certificate.SharedKeys.v38557, maskMove697), (EN.Certificate.SharedKeys.v44927,
       maskMove1501)]⟩,
     ⟨(blockIndex 168), (blockIndex 256), mark168, mark256, template463, [
       (EN.Certificate.SharedKeys.v38579, maskMove697), (EN.Certificate.SharedKeys.v44943,
       maskMove1501)]⟩,
     ⟨(blockIndex 168), (blockIndex 257), mark168, mark257, template463, [
       (EN.Certificate.SharedKeys.v38577, maskMove697), (EN.Certificate.SharedKeys.v44942,
       maskMove1501)]⟩,
     ⟨(blockIndex 168), (blockIndex 258), mark168, mark258, template463, [
       (EN.Certificate.SharedKeys.v38578, maskMove697), (EN.Certificate.SharedKeys.v44938,
       maskMove1501)]⟩,
     ⟨(blockIndex 168), (blockIndex 259), mark168, mark259, template463, [
       (EN.Certificate.SharedKeys.v38581, maskMove697), (EN.Certificate.SharedKeys.v44944,
       maskMove1501)]⟩,
     ⟨(blockIndex 168), (blockIndex 260), mark168, mark260, template463, [
       (EN.Certificate.SharedKeys.v38580, maskMove697), (EN.Certificate.SharedKeys.v44939,
       maskMove1501)]⟩,
     ⟨(blockIndex 168), (blockIndex 261), mark168, mark261, template463, [
       (EN.Certificate.SharedKeys.v38575, maskMove697), (EN.Certificate.SharedKeys.v44940,
       maskMove1501)]⟩,
     ⟨(blockIndex 168), (blockIndex 281), mark168, mark281, template466, [
       (EN.Certificate.SharedKeys.v43932, maskMove742), (EN.Certificate.SharedKeys.v44993,
       maskMove1541)]⟩,
     ⟨(blockIndex 168), (blockIndex 283), mark168, mark283, template466, [
       (EN.Certificate.SharedKeys.v43923, maskMove742), (EN.Certificate.SharedKeys.v44994,
       maskMove1540)]⟩,
     ⟨(blockIndex 168), (blockIndex 284), mark168, mark284, template466, [
       (EN.Certificate.SharedKeys.v43946, maskMove742), (EN.Certificate.SharedKeys.v44996,
       maskMove1541)]⟩,
     ⟨(blockIndex 168), (blockIndex 285), mark168, mark285, template466, [
       (EN.Certificate.SharedKeys.v43947, maskMove742), (EN.Certificate.SharedKeys.v44997,
       maskMove1541)]⟩,
     ⟨(blockIndex 168), (blockIndex 286), mark168, mark286, template466, [
       (EN.Certificate.SharedKeys.v43944, maskMove742), (EN.Certificate.SharedKeys.v44979,
       maskMove1541)]⟩] (by checked_rfl)

end Representatives19200

namespace Representatives19232


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0011

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0012

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0014

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 168), (blockIndex 289), mark168, mark289, template466, [
      (EN.Certificate.SharedKeys.v43945, maskMove742), (EN.Certificate.SharedKeys.v44987,
      maskMove1541)]⟩,
     ⟨(blockIndex 168), (blockIndex 290), mark168, mark290, template466, [
       (EN.Certificate.SharedKeys.v43942, maskMove742), (EN.Certificate.SharedKeys.v44972,
       maskMove1540)]⟩,
     ⟨(blockIndex 168), (blockIndex 291), mark168, mark291, template467, [
       (EN.Certificate.SharedKeys.v43993, maskMove746), (EN.Certificate.SharedKeys.v45047,
       maskMove1546)]⟩,
     ⟨(blockIndex 168), (blockIndex 293), mark168, mark293, template467, [
       (EN.Certificate.SharedKeys.v43975, maskMove746), (EN.Certificate.SharedKeys.v45048,
       maskMove1545)]⟩,
     ⟨(blockIndex 168), (blockIndex 294), mark168, mark294, template467, [
       (EN.Certificate.SharedKeys.v43984, maskMove746), (EN.Certificate.SharedKeys.v45015,
       maskMove1546)]⟩,
     ⟨(blockIndex 168), (blockIndex 295), mark168, mark295, template467, [
       (EN.Certificate.SharedKeys.v44007, maskMove746), (EN.Certificate.SharedKeys.v45050,
       maskMove1546)]⟩,
     ⟨(blockIndex 168), (blockIndex 296), mark168, mark296, template467, [
       (EN.Certificate.SharedKeys.v44008, maskMove746), (EN.Certificate.SharedKeys.v45051,
       maskMove1546)]⟩,
     ⟨(blockIndex 168), (blockIndex 297), mark168, mark297, template467, [
       (EN.Certificate.SharedKeys.v44005, maskMove746), (EN.Certificate.SharedKeys.v45033,
       maskMove1546)]⟩,
     ⟨(blockIndex 168), (blockIndex 300), mark168, mark300, template467, [
       (EN.Certificate.SharedKeys.v44006, maskMove746), (EN.Certificate.SharedKeys.v45041,
       maskMove1546)]⟩,
     ⟨(blockIndex 168), (blockIndex 301), mark168, mark301, template467, [
       (EN.Certificate.SharedKeys.v44003, maskMove746), (EN.Certificate.SharedKeys.v45026,
       maskMove1545)]⟩,
     ⟨(blockIndex 169), (blockIndex 169), mark169, mark169, template453, [
       (EN.Certificate.SharedKeys.v23570, maskMove628), (EN.Certificate.SharedKeys.v43813,
       maskMove1413)]⟩,
     ⟨(blockIndex 169), (blockIndex 170), mark169, mark170, template453, [
       (EN.Certificate.SharedKeys.v23571, maskMove628), (EN.Certificate.SharedKeys.v43815,
       maskMove1413)]⟩,
     ⟨(blockIndex 169), (blockIndex 172), mark169, mark172, template453, [
       (EN.Certificate.SharedKeys.v23568, maskMove629), (EN.Certificate.SharedKeys.v43817,
       maskMove1414)]⟩,
     ⟨(blockIndex 169), (blockIndex 173), mark169, mark173, template454, [
       (EN.Certificate.SharedKeys.v28313, maskMove631), (EN.Certificate.SharedKeys.v38447,
       maskMove1419)]⟩,
     ⟨(blockIndex 169), (blockIndex 174), mark169, mark174, template454, [
       (EN.Certificate.SharedKeys.v28319, maskMove631), (EN.Certificate.SharedKeys.v38450,
       maskMove1419)]⟩,
     ⟨(blockIndex 169), (blockIndex 175), mark169, mark175, template454, [
       (EN.Certificate.SharedKeys.v28316, maskMove631), (EN.Certificate.SharedKeys.v38453,
       maskMove1419)]⟩,
     ⟨(blockIndex 169), (blockIndex 176), mark169, mark176, template454, [
       (EN.Certificate.SharedKeys.v28312, maskMove631), (EN.Certificate.SharedKeys.v38446,
       maskMove1419)]⟩,
     ⟨(blockIndex 169), (blockIndex 177), mark169, mark177, template454, [
       (EN.Certificate.SharedKeys.v28314, maskMove631), (EN.Certificate.SharedKeys.v38449,
       maskMove1419)]⟩,
     ⟨(blockIndex 169), (blockIndex 178), mark169, mark178, template454, [
       (EN.Certificate.SharedKeys.v28315, maskMove631), (EN.Certificate.SharedKeys.v38448,
       maskMove1419)]⟩,
     ⟨(blockIndex 169), (blockIndex 179), mark169, mark179, template454, [
       (EN.Certificate.SharedKeys.v28320, maskMove631), (EN.Certificate.SharedKeys.v38451,
       maskMove1419)]⟩,
     ⟨(blockIndex 169), (blockIndex 180), mark169, mark180, template454, [
       (EN.Certificate.SharedKeys.v28318, maskMove631), (EN.Certificate.SharedKeys.v38454,
       maskMove1419)]⟩,
     ⟨(blockIndex 169), (blockIndex 181), mark169, mark181, template455, [
       (EN.Certificate.SharedKeys.v32282, maskMove633), (EN.Certificate.SharedKeys.v43864,
       maskMove1423)]⟩,
     ⟨(blockIndex 169), (blockIndex 182), mark169, mark182, template455, [
       (EN.Certificate.SharedKeys.v32291, maskMove633), (EN.Certificate.SharedKeys.v43867,
       maskMove1423)]⟩,
     ⟨(blockIndex 169), (blockIndex 183), mark169, mark183, template455, [
       (EN.Certificate.SharedKeys.v32272, maskMove633), (EN.Certificate.SharedKeys.v43870,
       maskMove1423)]⟩,
     ⟨(blockIndex 169), (blockIndex 184), mark169, mark184, template455, [
       (EN.Certificate.SharedKeys.v32299, maskMove633), (EN.Certificate.SharedKeys.v43869,
       maskMove1423)]⟩,
     ⟨(blockIndex 169), (blockIndex 185), mark169, mark185, template455, [
       (EN.Certificate.SharedKeys.v32321, maskMove633), (EN.Certificate.SharedKeys.v43863,
       maskMove1423)]⟩,
     ⟨(blockIndex 169), (blockIndex 186), mark169, mark186, template455, [
       (EN.Certificate.SharedKeys.v32322, maskMove633), (EN.Certificate.SharedKeys.v43866,
       maskMove1423)]⟩,
     ⟨(blockIndex 169), (blockIndex 187), mark169, mark187, template455, [
       (EN.Certificate.SharedKeys.v32323, maskMove633), (EN.Certificate.SharedKeys.v43865,
       maskMove1423)]⟩,
     ⟨(blockIndex 169), (blockIndex 188), mark169, mark188, template455, [
       (EN.Certificate.SharedKeys.v32324, maskMove633), (EN.Certificate.SharedKeys.v43868,
       maskMove1423)]⟩,
     ⟨(blockIndex 169), (blockIndex 189), mark169, mark189, template455, [
       (EN.Certificate.SharedKeys.v32312, maskMove633), (EN.Certificate.SharedKeys.v43871,
       maskMove1423)]⟩,
     ⟨(blockIndex 169), (blockIndex 207), mark169, mark207, template458, [
       (EN.Certificate.SharedKeys.v33120, maskMove652), (EN.Certificate.SharedKeys.v40342,
       maskMove1442)]⟩,
     ⟨(blockIndex 169), (blockIndex 209), mark169, mark209, template458, [
       (EN.Certificate.SharedKeys.v33123, maskMove652), (EN.Certificate.SharedKeys.v40345,
       maskMove1442)]⟩] (by checked_rfl)

end Representatives19232

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives19264


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0011

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0014

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 169), (blockIndex 210), mark169, mark210, template458, [
      (EN.Certificate.SharedKeys.v33119, maskMove652), (EN.Certificate.SharedKeys.v40341,
      maskMove1442)]⟩,
     ⟨(blockIndex 169), (blockIndex 211), mark169, mark211, template458, [
       (EN.Certificate.SharedKeys.v33122, maskMove652), (EN.Certificate.SharedKeys.v40343,
       maskMove1442)]⟩,
     ⟨(blockIndex 169), (blockIndex 212), mark169, mark212, template458, [
       (EN.Certificate.SharedKeys.v33121, maskMove652), (EN.Certificate.SharedKeys.v40342,
       maskMove1445)]⟩,
     ⟨(blockIndex 169), (blockIndex 215), mark169, mark215, template458, [
       (EN.Certificate.SharedKeys.v33125, maskMove652), (EN.Certificate.SharedKeys.v40345,
       maskMove1445)]⟩,
     ⟨(blockIndex 169), (blockIndex 216), mark169, mark216, template459, [
       (EN.Certificate.SharedKeys.v38197, maskMove658), (EN.Certificate.SharedKeys.v44149,
       maskMove1450)]⟩,
     ⟨(blockIndex 169), (blockIndex 218), mark169, mark218, template459, [
       (EN.Certificate.SharedKeys.v38188, maskMove658), (EN.Certificate.SharedKeys.v44152,
       maskMove1450)]⟩,
     ⟨(blockIndex 169), (blockIndex 219), mark169, mark219, template459, [
       (EN.Certificate.SharedKeys.v38206, maskMove658), (EN.Certificate.SharedKeys.v44151,
       maskMove1450)]⟩,
     ⟨(blockIndex 169), (blockIndex 220), mark169, mark220, template459, [
       (EN.Certificate.SharedKeys.v38224, maskMove658), (EN.Certificate.SharedKeys.v44148,
       maskMove1450)]⟩,
     ⟨(blockIndex 169), (blockIndex 221), mark169, mark221, template459, [
       (EN.Certificate.SharedKeys.v38226, maskMove658), (EN.Certificate.SharedKeys.v44150,
       maskMove1450)]⟩,
     ⟨(blockIndex 169), (blockIndex 222), mark169, mark222, template459, [
       (EN.Certificate.SharedKeys.v38225, maskMove658), (EN.Certificate.SharedKeys.v44149,
       maskMove1453)]⟩,
     ⟨(blockIndex 169), (blockIndex 225), mark169, mark225, template459, [
       (EN.Certificate.SharedKeys.v38217, maskMove658), (EN.Certificate.SharedKeys.v44152,
       maskMove1453)]⟩,
     ⟨(blockIndex 169), (blockIndex 226), mark169, mark226, template460, [
       (EN.Certificate.SharedKeys.v31337, maskMove681), (EN.Certificate.SharedKeys.v44810,
       maskMove1478)]⟩,
     ⟨(blockIndex 169), (blockIndex 228), mark169, mark228, template460, [
       (EN.Certificate.SharedKeys.v31317, maskMove681), (EN.Certificate.SharedKeys.v44812,
       maskMove1480)]⟩,
     ⟨(blockIndex 169), (blockIndex 229), mark169, mark229, template460, [
       (EN.Certificate.SharedKeys.v31348, maskMove681), (EN.Certificate.SharedKeys.v44821,
       maskMove1478)]⟩,
     ⟨(blockIndex 169), (blockIndex 230), mark169, mark230, template460, [
       (EN.Certificate.SharedKeys.v31345, maskMove681), (EN.Certificate.SharedKeys.v44816,
       maskMove1478)]⟩,
     ⟨(blockIndex 169), (blockIndex 232), mark169, mark232, template460, [
       (EN.Certificate.SharedKeys.v31347, maskMove681), (EN.Certificate.SharedKeys.v44820,
       maskMove1478)]⟩,
     ⟨(blockIndex 169), (blockIndex 233), mark169, mark233, template460, [
       (EN.Certificate.SharedKeys.v31324, maskMove681), (EN.Certificate.SharedKeys.v44818,
       maskMove1480)]⟩,
     ⟨(blockIndex 169), (blockIndex 234), mark169, mark234, template461, [
       (EN.Certificate.SharedKeys.v32388, maskMove685), (EN.Certificate.SharedKeys.v44847,
       maskMove1485)]⟩,
     ⟨(blockIndex 169), (blockIndex 236), mark169, mark236, template461, [
       (EN.Certificate.SharedKeys.v32378, maskMove685), (EN.Certificate.SharedKeys.v44839,
       maskMove1485)]⟩,
     ⟨(blockIndex 169), (blockIndex 237), mark169, mark237, template461, [
       (EN.Certificate.SharedKeys.v32395, maskMove685), (EN.Certificate.SharedKeys.v44830,
       maskMove1485)]⟩,
     ⟨(blockIndex 169), (blockIndex 238), mark169, mark238, template461, [
       (EN.Certificate.SharedKeys.v32417, maskMove685), (EN.Certificate.SharedKeys.v44864,
       maskMove1485)]⟩,
     ⟨(blockIndex 169), (blockIndex 239), mark169, mark239, template461, [
       (EN.Certificate.SharedKeys.v32414, maskMove685), (EN.Certificate.SharedKeys.v44863,
       maskMove1485)]⟩,
     ⟨(blockIndex 169), (blockIndex 241), mark169, mark241, template461, [
       (EN.Certificate.SharedKeys.v32416, maskMove685), (EN.Certificate.SharedKeys.v44857,
       maskMove1485)]⟩,
     ⟨(blockIndex 169), (blockIndex 242), mark169, mark242, template461, [
       (EN.Certificate.SharedKeys.v32406, maskMove685), (EN.Certificate.SharedKeys.v44853,
       maskMove1485)]⟩,
     ⟨(blockIndex 169), (blockIndex 243), mark169, mark243, template462, [
       (EN.Certificate.SharedKeys.v38305, maskMove694), (EN.Certificate.SharedKeys.v44911,
       maskMove1496)]⟩,
     ⟨(blockIndex 169), (blockIndex 244), mark169, mark244, template462, [
       (EN.Certificate.SharedKeys.v38314, maskMove694), (EN.Certificate.SharedKeys.v44917,
       maskMove1496)]⟩,
     ⟨(blockIndex 169), (blockIndex 245), mark169, mark245, template462, [
       (EN.Certificate.SharedKeys.v38295, maskMove694), (EN.Certificate.SharedKeys.v44903,
       maskMove1496)]⟩,
     ⟨(blockIndex 169), (blockIndex 246), mark169, mark246, template462, [
       (EN.Certificate.SharedKeys.v38347, maskMove694), (EN.Certificate.SharedKeys.v44922,
       maskMove1498)]⟩,
     ⟨(blockIndex 169), (blockIndex 247), mark169, mark247, template462, [
       (EN.Certificate.SharedKeys.v38340, maskMove694), (EN.Certificate.SharedKeys.v44923,
       maskMove1496)]⟩,
     ⟨(blockIndex 169), (blockIndex 248), mark169, mark248, template462, [
       (EN.Certificate.SharedKeys.v38344, maskMove694), (EN.Certificate.SharedKeys.v44910,
       maskMove1498)]⟩,
     ⟨(blockIndex 169), (blockIndex 249), mark169, mark249, template462, [
       (EN.Certificate.SharedKeys.v38349, maskMove694), (EN.Certificate.SharedKeys.v44924,
       maskMove1498)]⟩,
     ⟨(blockIndex 169), (blockIndex 250), mark169, mark250, template462, [
       (EN.Certificate.SharedKeys.v38348, maskMove694), (EN.Certificate.SharedKeys.v44916,
       maskMove1498)]⟩] (by checked_rfl)

end Representatives19264

namespace Representatives19296


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0011

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0012

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0014

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 169), (blockIndex 251), mark169, mark251, template462, [
      (EN.Certificate.SharedKeys.v38329, maskMove694), (EN.Certificate.SharedKeys.v44902,
      maskMove1498)]⟩,
     ⟨(blockIndex 169), (blockIndex 252), mark169, mark252, template463, [
       (EN.Certificate.SharedKeys.v38552, maskMove697), (EN.Certificate.SharedKeys.v44951,
       maskMove1500)]⟩,
     ⟨(blockIndex 169), (blockIndex 253), mark169, mark253, template463, [
       (EN.Certificate.SharedKeys.v38571, maskMove697), (EN.Certificate.SharedKeys.v44957,
       maskMove1500)]⟩,
     ⟨(blockIndex 169), (blockIndex 254), mark169, mark254, template463, [
       (EN.Certificate.SharedKeys.v38541, maskMove697), (EN.Certificate.SharedKeys.v44943,
       maskMove1500)]⟩,
     ⟨(blockIndex 169), (blockIndex 255), mark169, mark255, template463, [
       (EN.Certificate.SharedKeys.v38562, maskMove697), (EN.Certificate.SharedKeys.v44931,
       maskMove1502)]⟩,
     ⟨(blockIndex 169), (blockIndex 256), mark169, mark256, template463, [
       (EN.Certificate.SharedKeys.v38604, maskMove697), (EN.Certificate.SharedKeys.v44962,
       maskMove1502)]⟩,
     ⟨(blockIndex 169), (blockIndex 257), mark169, mark257, template463, [
       (EN.Certificate.SharedKeys.v38597, maskMove697), (EN.Certificate.SharedKeys.v44963,
       maskMove1500)]⟩,
     ⟨(blockIndex 169), (blockIndex 258), mark169, mark258, template463, [
       (EN.Certificate.SharedKeys.v38601, maskMove697), (EN.Certificate.SharedKeys.v44950,
       maskMove1502)]⟩,
     ⟨(blockIndex 169), (blockIndex 259), mark169, mark259, template463, [
       (EN.Certificate.SharedKeys.v38606, maskMove697), (EN.Certificate.SharedKeys.v44964,
       maskMove1502)]⟩,
     ⟨(blockIndex 169), (blockIndex 260), mark169, mark260, template463, [
       (EN.Certificate.SharedKeys.v38605, maskMove697), (EN.Certificate.SharedKeys.v44956,
       maskMove1502)]⟩,
     ⟨(blockIndex 169), (blockIndex 261), mark169, mark261, template463, [
       (EN.Certificate.SharedKeys.v38586, maskMove697), (EN.Certificate.SharedKeys.v44942,
       maskMove1502)]⟩,
     ⟨(blockIndex 169), (blockIndex 281), mark169, mark281, template466, [
       (EN.Certificate.SharedKeys.v43938, maskMove742), (EN.Certificate.SharedKeys.v45001,
       maskMove1540)]⟩,
     ⟨(blockIndex 169), (blockIndex 283), mark169, mark283, template466, [
       (EN.Certificate.SharedKeys.v43928, maskMove742), (EN.Certificate.SharedKeys.v44996,
       maskMove1540)]⟩,
     ⟨(blockIndex 169), (blockIndex 284), mark169, mark284, template466, [
       (EN.Certificate.SharedKeys.v43968, maskMove742), (EN.Certificate.SharedKeys.v45007,
       maskMove1540)]⟩,
     ⟨(blockIndex 169), (blockIndex 285), mark169, mark285, template466, [
       (EN.Certificate.SharedKeys.v43969, maskMove742), (EN.Certificate.SharedKeys.v45008,
       maskMove1540)]⟩,
     ⟨(blockIndex 169), (blockIndex 286), mark169, mark286, template466, [
       (EN.Certificate.SharedKeys.v43962, maskMove742), (EN.Certificate.SharedKeys.v44983,
       maskMove1540)]⟩,
     ⟨(blockIndex 169), (blockIndex 289), mark169, mark289, template466, [
       (EN.Certificate.SharedKeys.v43966, maskMove742), (EN.Certificate.SharedKeys.v44990,
       maskMove1540)]⟩,
     ⟨(blockIndex 169), (blockIndex 290), mark169, mark290, template466, [
       (EN.Certificate.SharedKeys.v43952, maskMove742), (EN.Certificate.SharedKeys.v44974,
       maskMove1540)]⟩,
     ⟨(blockIndex 169), (blockIndex 291), mark169, mark291, template467, [
       (EN.Certificate.SharedKeys.v43999, maskMove746), (EN.Certificate.SharedKeys.v45055,
       maskMove1545)]⟩,
     ⟨(blockIndex 169), (blockIndex 293), mark169, mark293, template467, [
       (EN.Certificate.SharedKeys.v43980, maskMove746), (EN.Certificate.SharedKeys.v45050,
       maskMove1545)]⟩,
     ⟨(blockIndex 169), (blockIndex 294), mark169, mark294, template467, [
       (EN.Certificate.SharedKeys.v43989, maskMove746), (EN.Certificate.SharedKeys.v45018,
       maskMove1545)]⟩,
     ⟨(blockIndex 169), (blockIndex 295), mark169, mark295, template467, [
       (EN.Certificate.SharedKeys.v44029, maskMove746), (EN.Certificate.SharedKeys.v45061,
       maskMove1545)]⟩,
     ⟨(blockIndex 169), (blockIndex 296), mark169, mark296, template467, [
       (EN.Certificate.SharedKeys.v44030, maskMove746), (EN.Certificate.SharedKeys.v45062,
       maskMove1545)]⟩,
     ⟨(blockIndex 169), (blockIndex 297), mark169, mark297, template467, [
       (EN.Certificate.SharedKeys.v44023, maskMove746), (EN.Certificate.SharedKeys.v45037,
       maskMove1545)]⟩,
     ⟨(blockIndex 169), (blockIndex 300), mark169, mark300, template467, [
       (EN.Certificate.SharedKeys.v44027, maskMove746), (EN.Certificate.SharedKeys.v45044,
       maskMove1545)]⟩,
     ⟨(blockIndex 169), (blockIndex 301), mark169, mark301, template467, [
       (EN.Certificate.SharedKeys.v44013, maskMove746), (EN.Certificate.SharedKeys.v45028,
       maskMove1545)]⟩,
     ⟨(blockIndex 170), (blockIndex 170), mark170, mark170, template453, [
       (EN.Certificate.SharedKeys.v23572, maskMove628), (EN.Certificate.SharedKeys.v43824,
       maskMove1413)]⟩,
     ⟨(blockIndex 170), (blockIndex 171), mark170, mark171, template453, [
       (EN.Certificate.SharedKeys.v23573, maskMove628), (EN.Certificate.SharedKeys.v43825,
       maskMove1413)]⟩,
     ⟨(blockIndex 170), (blockIndex 172), mark170, mark172, template453, [
       (EN.Certificate.SharedKeys.v23569, maskMove629), (EN.Certificate.SharedKeys.v43827,
       maskMove1414)]⟩,
     ⟨(blockIndex 170), (blockIndex 173), mark170, mark173, template454, [
       (EN.Certificate.SharedKeys.v28323, maskMove631), (EN.Certificate.SharedKeys.v38457,
       maskMove1419)]⟩,
     ⟨(blockIndex 170), (blockIndex 174), mark170, mark174, template454, [
       (EN.Certificate.SharedKeys.v28336, maskMove631), (EN.Certificate.SharedKeys.v38471,
       maskMove1419)]⟩,
     ⟨(blockIndex 170), (blockIndex 175), mark170, mark175, template454, [
       (EN.Certificate.SharedKeys.v28333, maskMove631), (EN.Certificate.SharedKeys.v38474,
       maskMove1419)]⟩] (by checked_rfl)

end Representatives19296

end EN.Certificate.ReplayFlagActions.Block339
end
end
end
end

/- ENReplay.Batches.GroupedProofsBlock339.B0022 -/
section
section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives19328


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0011

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0014

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 170), (blockIndex 176), mark170, mark176, template454, [
      (EN.Certificate.SharedKeys.v28314, maskMove631), (EN.Certificate.SharedKeys.v38449,
      maskMove1419)]⟩,
     ⟨(blockIndex 170), (blockIndex 177), mark170, mark177, template454, [
       (EN.Certificate.SharedKeys.v28331, maskMove631), (EN.Certificate.SharedKeys.v38470,
       maskMove1419)]⟩,
     ⟨(blockIndex 170), (blockIndex 178), mark170, mark178, template454, [
       (EN.Certificate.SharedKeys.v28332, maskMove631), (EN.Certificate.SharedKeys.v38464,
       maskMove1419)]⟩,
     ⟨(blockIndex 170), (blockIndex 179), mark170, mark179, template454, [
       (EN.Certificate.SharedKeys.v28337, maskMove631), (EN.Certificate.SharedKeys.v38472,
       maskMove1419)]⟩,
     ⟨(blockIndex 170), (blockIndex 180), mark170, mark180, template454, [
       (EN.Certificate.SharedKeys.v28335, maskMove631), (EN.Certificate.SharedKeys.v38475,
       maskMove1419)]⟩,
     ⟨(blockIndex 170), (blockIndex 181), mark170, mark181, template455, [
       (EN.Certificate.SharedKeys.v32283, maskMove633), (EN.Certificate.SharedKeys.v43875,
       maskMove1423)]⟩,
     ⟨(blockIndex 170), (blockIndex 182), mark170, mark182, template455, [
       (EN.Certificate.SharedKeys.v32292, maskMove633), (EN.Certificate.SharedKeys.v43891,
       maskMove1423)]⟩,
     ⟨(blockIndex 170), (blockIndex 183), mark170, mark183, template455, [
       (EN.Certificate.SharedKeys.v32273, maskMove633), (EN.Certificate.SharedKeys.v43894,
       maskMove1423)]⟩,
     ⟨(blockIndex 170), (blockIndex 184), mark170, mark184, template455, [
       (EN.Certificate.SharedKeys.v32300, maskMove633), (EN.Certificate.SharedKeys.v43893,
       maskMove1423)]⟩,
     ⟨(blockIndex 170), (blockIndex 185), mark170, mark185, template455, [
       (EN.Certificate.SharedKeys.v32322, maskMove633), (EN.Certificate.SharedKeys.v43866,
       maskMove1423)]⟩,
     ⟨(blockIndex 170), (blockIndex 186), mark170, mark186, template455, [
       (EN.Certificate.SharedKeys.v32325, maskMove633), (EN.Certificate.SharedKeys.v43890,
       maskMove1423)]⟩,
     ⟨(blockIndex 170), (blockIndex 187), mark170, mark187, template455, [
       (EN.Certificate.SharedKeys.v32326, maskMove633), (EN.Certificate.SharedKeys.v43883,
       maskMove1423)]⟩,
     ⟨(blockIndex 170), (blockIndex 188), mark170, mark188, template455, [
       (EN.Certificate.SharedKeys.v32327, maskMove633), (EN.Certificate.SharedKeys.v43892,
       maskMove1423)]⟩,
     ⟨(blockIndex 170), (blockIndex 189), mark170, mark189, template455, [
       (EN.Certificate.SharedKeys.v32313, maskMove633), (EN.Certificate.SharedKeys.v43895,
       maskMove1423)]⟩,
     ⟨(blockIndex 170), (blockIndex 190), mark170, mark190, template456, [
       (EN.Certificate.SharedKeys.v28362, maskMove640), (EN.Certificate.SharedKeys.v38477,
       maskMove1431)]⟩,
     ⟨(blockIndex 170), (blockIndex 191), mark170, mark191, template456, [
       (EN.Certificate.SharedKeys.v28329, maskMove640), (EN.Certificate.SharedKeys.v38459,
       maskMove1431)]⟩,
     ⟨(blockIndex 170), (blockIndex 192), mark170, mark192, template456, [
       (EN.Certificate.SharedKeys.v28350, maskMove640), (EN.Certificate.SharedKeys.v38483,
       maskMove1431)]⟩,
     ⟨(blockIndex 170), (blockIndex 193), mark170, mark193, template456, [
       (EN.Certificate.SharedKeys.v28320, maskMove640), (EN.Certificate.SharedKeys.v38451,
       maskMove1431)]⟩,
     ⟨(blockIndex 170), (blockIndex 194), mark170, mark194, template456, [
       (EN.Certificate.SharedKeys.v28364, maskMove640), (EN.Certificate.SharedKeys.v38481,
       maskMove1431)]⟩,
     ⟨(blockIndex 170), (blockIndex 195), mark170, mark195, template456, [
       (EN.Certificate.SharedKeys.v28337, maskMove640), (EN.Certificate.SharedKeys.v38472,
       maskMove1431)]⟩,
     ⟨(blockIndex 170), (blockIndex 196), mark170, mark196, template456, [
       (EN.Certificate.SharedKeys.v28344, maskMove640), (EN.Certificate.SharedKeys.v38466,
       maskMove1431)]⟩,
     ⟨(blockIndex 170), (blockIndex 197), mark170, mark197, template456, [
       (EN.Certificate.SharedKeys.v28359, maskMove640), (EN.Certificate.SharedKeys.v38484,
       maskMove1431)]⟩,
     ⟨(blockIndex 170), (blockIndex 198), mark170, mark198, template457, [
       (EN.Certificate.SharedKeys.v32294, maskMove642), (EN.Certificate.SharedKeys.v43898,
       maskMove1434)]⟩,
     ⟨(blockIndex 170), (blockIndex 199), mark170, mark199, template457, [
       (EN.Certificate.SharedKeys.v32285, maskMove642), (EN.Certificate.SharedKeys.v43877,
       maskMove1434)]⟩,
     ⟨(blockIndex 170), (blockIndex 200), mark170, mark200, template457, [
       (EN.Certificate.SharedKeys.v32275, maskMove642), (EN.Certificate.SharedKeys.v43905,
       maskMove1434)]⟩,
     ⟨(blockIndex 170), (blockIndex 201), mark170, mark201, template457, [
       (EN.Certificate.SharedKeys.v32302, maskMove642), (EN.Certificate.SharedKeys.v43904,
       maskMove1434)]⟩,
     ⟨(blockIndex 170), (blockIndex 202), mark170, mark202, template457, [
       (EN.Certificate.SharedKeys.v32324, maskMove642), (EN.Certificate.SharedKeys.v43868,
       maskMove1434)]⟩,
     ⟨(blockIndex 170), (blockIndex 203), mark170, mark203, template457, [
       (EN.Certificate.SharedKeys.v32330, maskMove642), (EN.Certificate.SharedKeys.v43903,
       maskMove1434)]⟩,
     ⟨(blockIndex 170), (blockIndex 204), mark170, mark204, template457, [
       (EN.Certificate.SharedKeys.v32327, maskMove642), (EN.Certificate.SharedKeys.v43892,
       maskMove1434)]⟩,
     ⟨(blockIndex 170), (blockIndex 205), mark170, mark205, template457, [
       (EN.Certificate.SharedKeys.v32329, maskMove642), (EN.Certificate.SharedKeys.v43885,
       maskMove1434)]⟩,
     ⟨(blockIndex 170), (blockIndex 206), mark170, mark206, template457, [
       (EN.Certificate.SharedKeys.v32315, maskMove642), (EN.Certificate.SharedKeys.v43906,
       maskMove1434)]⟩,
     ⟨(blockIndex 170), (blockIndex 207), mark170, mark207, template458, [
       (EN.Certificate.SharedKeys.v33129, maskMove652), (EN.Certificate.SharedKeys.v40348,
       maskMove1442)]⟩] (by checked_rfl)

end Representatives19328

namespace Representatives19360


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0011

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0014

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 170), (blockIndex 208), mark170, mark208, template458, [
      (EN.Certificate.SharedKeys.v33132, maskMove653), (EN.Certificate.SharedKeys.v40351,
      maskMove1444)]⟩,
     ⟨(blockIndex 170), (blockIndex 209), mark170, mark209, template458, [
       (EN.Certificate.SharedKeys.v33147, maskMove652), (EN.Certificate.SharedKeys.v40358,
       maskMove1442)]⟩,
     ⟨(blockIndex 170), (blockIndex 210), mark170, mark210, template458, [
       (EN.Certificate.SharedKeys.v33122, maskMove652), (EN.Certificate.SharedKeys.v40343,
       maskMove1442)]⟩,
     ⟨(blockIndex 170), (blockIndex 211), mark170, mark211, template458, [
       (EN.Certificate.SharedKeys.v33145, maskMove652), (EN.Certificate.SharedKeys.v40355,
       maskMove1442)]⟩,
     ⟨(blockIndex 170), (blockIndex 212), mark170, mark212, template458, [
       (EN.Certificate.SharedKeys.v33138, maskMove652), (EN.Certificate.SharedKeys.v40348,
       maskMove1445)]⟩,
     ⟨(blockIndex 170), (blockIndex 213), mark170, mark213, template458, [
       (EN.Certificate.SharedKeys.v33146, maskMove652), (EN.Certificate.SharedKeys.v40356,
       maskMove1442)]⟩,
     ⟨(blockIndex 170), (blockIndex 214), mark170, mark214, template458, [
       (EN.Certificate.SharedKeys.v33140, maskMove653), (EN.Certificate.SharedKeys.v40351,
       maskMove1447)]⟩,
     ⟨(blockIndex 170), (blockIndex 215), mark170, mark215, template458, [
       (EN.Certificate.SharedKeys.v33149, maskMove652), (EN.Certificate.SharedKeys.v40358,
       maskMove1445)]⟩,
     ⟨(blockIndex 170), (blockIndex 216), mark170, mark216, template459, [
       (EN.Certificate.SharedKeys.v38199, maskMove658), (EN.Certificate.SharedKeys.v44156,
       maskMove1450)]⟩,
     ⟨(blockIndex 170), (blockIndex 217), mark170, mark217, template459, [
       (EN.Certificate.SharedKeys.v38201, maskMove659), (EN.Certificate.SharedKeys.v44159,
       maskMove1452)]⟩,
     ⟨(blockIndex 170), (blockIndex 218), mark170, mark218, template459, [
       (EN.Certificate.SharedKeys.v38190, maskMove658), (EN.Certificate.SharedKeys.v44167,
       maskMove1450)]⟩,
     ⟨(blockIndex 170), (blockIndex 219), mark170, mark219, template459, [
       (EN.Certificate.SharedKeys.v38208, maskMove658), (EN.Certificate.SharedKeys.v44166,
       maskMove1450)]⟩,
     ⟨(blockIndex 170), (blockIndex 220), mark170, mark220, template459, [
       (EN.Certificate.SharedKeys.v38226, maskMove658), (EN.Certificate.SharedKeys.v44150,
       maskMove1450)]⟩,
     ⟨(blockIndex 170), (blockIndex 221), mark170, mark221, template459, [
       (EN.Certificate.SharedKeys.v38231, maskMove658), (EN.Certificate.SharedKeys.v44164,
       maskMove1450)]⟩,
     ⟨(blockIndex 170), (blockIndex 222), mark170, mark222, template459, [
       (EN.Certificate.SharedKeys.v38228, maskMove658), (EN.Certificate.SharedKeys.v44156,
       maskMove1453)]⟩,
     ⟨(blockIndex 170), (blockIndex 223), mark170, mark223, template459, [
       (EN.Certificate.SharedKeys.v38232, maskMove658), (EN.Certificate.SharedKeys.v44165,
       maskMove1450)]⟩,
     ⟨(blockIndex 170), (blockIndex 224), mark170, mark224, template459, [
       (EN.Certificate.SharedKeys.v38230, maskMove659), (EN.Certificate.SharedKeys.v44159,
       maskMove1455)]⟩,
     ⟨(blockIndex 170), (blockIndex 225), mark170, mark225, template459, [
       (EN.Certificate.SharedKeys.v38219, maskMove658), (EN.Certificate.SharedKeys.v44167,
       maskMove1453)]⟩,
     ⟨(blockIndex 170), (blockIndex 226), mark170, mark226, template460, [
       (EN.Certificate.SharedKeys.v31334, maskMove681), (EN.Certificate.SharedKeys.v44807,
       maskMove1478)]⟩,
     ⟨(blockIndex 170), (blockIndex 227), mark170, mark227, template460, [
       (EN.Certificate.SharedKeys.v31335, maskMove682), (EN.Certificate.SharedKeys.v44809,
       maskMove1482)]⟩,
     ⟨(blockIndex 170), (blockIndex 228), mark170, mark228, template460, [
       (EN.Certificate.SharedKeys.v31315, maskMove681), (EN.Certificate.SharedKeys.v44811,
       maskMove1480)]⟩,
     ⟨(blockIndex 170), (blockIndex 229), mark170, mark229, template460, [
       (EN.Certificate.SharedKeys.v31345, maskMove681), (EN.Certificate.SharedKeys.v44816,
       maskMove1478)]⟩,
     ⟨(blockIndex 170), (blockIndex 230), mark170, mark230, template460, [
       (EN.Certificate.SharedKeys.v31342, maskMove681), (EN.Certificate.SharedKeys.v44813,
       maskMove1478)]⟩,
     ⟨(blockIndex 170), (blockIndex 231), mark170, mark231, template460, [
       (EN.Certificate.SharedKeys.v31343, maskMove681), (EN.Certificate.SharedKeys.v44815,
       maskMove1478)]⟩,
     ⟨(blockIndex 170), (blockIndex 232), mark170, mark232, template460, [
       (EN.Certificate.SharedKeys.v31344, maskMove681), (EN.Certificate.SharedKeys.v44814,
       maskMove1478)]⟩,
     ⟨(blockIndex 170), (blockIndex 233), mark170, mark233, template460, [
       (EN.Certificate.SharedKeys.v31322, maskMove681), (EN.Certificate.SharedKeys.v44817,
       maskMove1478)]⟩,
     ⟨(blockIndex 170), (blockIndex 234), mark170, mark234, template461, [
       (EN.Certificate.SharedKeys.v32385, maskMove685), (EN.Certificate.SharedKeys.v44845,
       maskMove1485)]⟩,
     ⟨(blockIndex 170), (blockIndex 235), mark170, mark235, template461, [
       (EN.Certificate.SharedKeys.v32386, maskMove686), (EN.Certificate.SharedKeys.v44846,
       maskMove1487)]⟩,
     ⟨(blockIndex 170), (blockIndex 236), mark170, mark236, template461, [
       (EN.Certificate.SharedKeys.v32376, maskMove685), (EN.Certificate.SharedKeys.v44838,
       maskMove1485)]⟩,
     ⟨(blockIndex 170), (blockIndex 237), mark170, mark237, template461, [
       (EN.Certificate.SharedKeys.v32393, maskMove685), (EN.Certificate.SharedKeys.v44829,
       maskMove1485)]⟩,
     ⟨(blockIndex 170), (blockIndex 238), mark170, mark238, template461, [
       (EN.Certificate.SharedKeys.v32414, maskMove685), (EN.Certificate.SharedKeys.v44863,
       maskMove1485)]⟩,
     ⟨(blockIndex 170), (blockIndex 239), mark170, mark239, template461, [
       (EN.Certificate.SharedKeys.v32411, maskMove685), (EN.Certificate.SharedKeys.v44861,
       maskMove1485)]⟩] (by checked_rfl)

end Representatives19360

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives19392


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0011

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0014

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 170), (blockIndex 240), mark170, mark240, template461, [
      (EN.Certificate.SharedKeys.v32412, maskMove685), (EN.Certificate.SharedKeys.v44862,
      maskMove1485)]⟩,
     ⟨(blockIndex 170), (blockIndex 241), mark170, mark241, template461, [
       (EN.Certificate.SharedKeys.v32413, maskMove685), (EN.Certificate.SharedKeys.v44856,
       maskMove1485)]⟩,
     ⟨(blockIndex 170), (blockIndex 242), mark170, mark242, template461, [
       (EN.Certificate.SharedKeys.v32404, maskMove685), (EN.Certificate.SharedKeys.v44852,
       maskMove1485)]⟩,
     ⟨(blockIndex 170), (blockIndex 243), mark170, mark243, template462, [
       (EN.Certificate.SharedKeys.v38303, maskMove694), (EN.Certificate.SharedKeys.v44910,
       maskMove1496)]⟩,
     ⟨(blockIndex 170), (blockIndex 244), mark170, mark244, template462, [
       (EN.Certificate.SharedKeys.v38312, maskMove694), (EN.Certificate.SharedKeys.v44916,
       maskMove1496)]⟩,
     ⟨(blockIndex 170), (blockIndex 245), mark170, mark245, template462, [
       (EN.Certificate.SharedKeys.v38293, maskMove694), (EN.Certificate.SharedKeys.v44902,
       maskMove1496)]⟩,
     ⟨(blockIndex 170), (blockIndex 246), mark170, mark246, template462, [
       (EN.Certificate.SharedKeys.v38340, maskMove694), (EN.Certificate.SharedKeys.v44923,
       maskMove1496)]⟩,
     ⟨(blockIndex 170), (blockIndex 247), mark170, mark247, template462, [
       (EN.Certificate.SharedKeys.v38338, maskMove694), (EN.Certificate.SharedKeys.v44922,
       maskMove1496)]⟩,
     ⟨(blockIndex 170), (blockIndex 248), mark170, mark248, template462, [
       (EN.Certificate.SharedKeys.v38339, maskMove694), (EN.Certificate.SharedKeys.v44911,
       maskMove1498)]⟩,
     ⟨(blockIndex 170), (blockIndex 249), mark170, mark249, template462, [
       (EN.Certificate.SharedKeys.v38342, maskMove694), (EN.Certificate.SharedKeys.v44924,
       maskMove1496)]⟩,
     ⟨(blockIndex 170), (blockIndex 250), mark170, mark250, template462, [
       (EN.Certificate.SharedKeys.v38341, maskMove694), (EN.Certificate.SharedKeys.v44917,
       maskMove1498)]⟩,
     ⟨(blockIndex 170), (blockIndex 251), mark170, mark251, template462, [
       (EN.Certificate.SharedKeys.v38327, maskMove694), (EN.Certificate.SharedKeys.v44903,
       maskMove1498)]⟩,
     ⟨(blockIndex 170), (blockIndex 252), mark170, mark252, template463, [
       (EN.Certificate.SharedKeys.v38550, maskMove697), (EN.Certificate.SharedKeys.v44950,
       maskMove1500)]⟩,
     ⟨(blockIndex 170), (blockIndex 253), mark170, mark253, template463, [
       (EN.Certificate.SharedKeys.v38569, maskMove697), (EN.Certificate.SharedKeys.v44956,
       maskMove1500)]⟩,
     ⟨(blockIndex 170), (blockIndex 254), mark170, mark254, template463, [
       (EN.Certificate.SharedKeys.v38539, maskMove697), (EN.Certificate.SharedKeys.v44942,
       maskMove1500)]⟩,
     ⟨(blockIndex 170), (blockIndex 255), mark170, mark255, template463, [
       (EN.Certificate.SharedKeys.v38560, maskMove697), (EN.Certificate.SharedKeys.v44931,
       maskMove1500)]⟩,
     ⟨(blockIndex 170), (blockIndex 256), mark170, mark256, template463, [
       (EN.Certificate.SharedKeys.v38597, maskMove697), (EN.Certificate.SharedKeys.v44963,
       maskMove1500)]⟩,
     ⟨(blockIndex 170), (blockIndex 257), mark170, mark257, template463, [
       (EN.Certificate.SharedKeys.v38595, maskMove697), (EN.Certificate.SharedKeys.v44962,
       maskMove1500)]⟩,
     ⟨(blockIndex 170), (blockIndex 258), mark170, mark258, template463, [
       (EN.Certificate.SharedKeys.v38596, maskMove697), (EN.Certificate.SharedKeys.v44951,
       maskMove1502)]⟩,
     ⟨(blockIndex 170), (blockIndex 259), mark170, mark259, template463, [
       (EN.Certificate.SharedKeys.v38599, maskMove697), (EN.Certificate.SharedKeys.v44964,
       maskMove1500)]⟩,
     ⟨(blockIndex 170), (blockIndex 260), mark170, mark260, template463, [
       (EN.Certificate.SharedKeys.v38598, maskMove697), (EN.Certificate.SharedKeys.v44957,
       maskMove1502)]⟩,
     ⟨(blockIndex 170), (blockIndex 261), mark170, mark261, template463, [
       (EN.Certificate.SharedKeys.v38584, maskMove697), (EN.Certificate.SharedKeys.v44943,
       maskMove1502)]⟩,
     ⟨(blockIndex 170), (blockIndex 262), mark170, mark262, template464, [
       (EN.Certificate.SharedKeys.v38316, maskMove730), (EN.Certificate.SharedKeys.v44918,
       maskMove1528)]⟩,
     ⟨(blockIndex 170), (blockIndex 263), mark170, mark263, template464, [
       (EN.Certificate.SharedKeys.v38307, maskMove730), (EN.Certificate.SharedKeys.v44912,
       maskMove1528)]⟩,
     ⟨(blockIndex 170), (blockIndex 264), mark170, mark264, template464, [
       (EN.Certificate.SharedKeys.v38297, maskMove730), (EN.Certificate.SharedKeys.v44904,
       maskMove1528)]⟩,
     ⟨(blockIndex 170), (blockIndex 265), mark170, mark265, template464, [
       (EN.Certificate.SharedKeys.v38349, maskMove730), (EN.Certificate.SharedKeys.v44924,
       maskMove1529)]⟩,
     ⟨(blockIndex 170), (blockIndex 266), mark170, mark266, template464, [
       (EN.Certificate.SharedKeys.v38352, maskMove730), (EN.Certificate.SharedKeys.v44925,
       maskMove1528)]⟩,
     ⟨(blockIndex 170), (blockIndex 267), mark170, mark267, template464, [
       (EN.Certificate.SharedKeys.v38342, maskMove730), (EN.Certificate.SharedKeys.v44924,
       maskMove1528)]⟩,
     ⟨(blockIndex 170), (blockIndex 268), mark170, mark268, template464, [
       (EN.Certificate.SharedKeys.v38346, maskMove730), (EN.Certificate.SharedKeys.v44912,
       maskMove1529)]⟩,
     ⟨(blockIndex 170), (blockIndex 269), mark170, mark269, template464, [
       (EN.Certificate.SharedKeys.v38351, maskMove730), (EN.Certificate.SharedKeys.v44918,
       maskMove1529)]⟩,
     ⟨(blockIndex 170), (blockIndex 270), mark170, mark270, template464, [
       (EN.Certificate.SharedKeys.v38331, maskMove730), (EN.Certificate.SharedKeys.v44904,
       maskMove1529)]⟩,
     ⟨(blockIndex 170), (blockIndex 271), mark170, mark271, template465, [
       (EN.Certificate.SharedKeys.v38573, maskMove733), (EN.Certificate.SharedKeys.v44958,
       maskMove1531)]⟩] (by checked_rfl)

end Representatives19392

namespace Representatives19424


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0011

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0012

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0014

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 170), (blockIndex 272), mark170, mark272, template465, [
      (EN.Certificate.SharedKeys.v38554, maskMove733), (EN.Certificate.SharedKeys.v44952,
      maskMove1531)]⟩,
     ⟨(blockIndex 170), (blockIndex 273), mark170, mark273, template465, [
       (EN.Certificate.SharedKeys.v38543, maskMove733), (EN.Certificate.SharedKeys.v44944,
       maskMove1531)]⟩,
     ⟨(blockIndex 170), (blockIndex 274), mark170, mark274, template465, [
       (EN.Certificate.SharedKeys.v38564, maskMove733), (EN.Certificate.SharedKeys.v44932,
       maskMove1531)]⟩,
     ⟨(blockIndex 170), (blockIndex 275), mark170, mark275, template465, [
       (EN.Certificate.SharedKeys.v38606, maskMove733), (EN.Certificate.SharedKeys.v44964,
       maskMove1532)]⟩,
     ⟨(blockIndex 170), (blockIndex 276), mark170, mark276, template465, [
       (EN.Certificate.SharedKeys.v38609, maskMove733), (EN.Certificate.SharedKeys.v44965,
       maskMove1531)]⟩,
     ⟨(blockIndex 170), (blockIndex 277), mark170, mark277, template465, [
       (EN.Certificate.SharedKeys.v38599, maskMove733), (EN.Certificate.SharedKeys.v44964,
       maskMove1531)]⟩,
     ⟨(blockIndex 170), (blockIndex 278), mark170, mark278, template465, [
       (EN.Certificate.SharedKeys.v38603, maskMove733), (EN.Certificate.SharedKeys.v44952,
       maskMove1532)]⟩,
     ⟨(blockIndex 170), (blockIndex 279), mark170, mark279, template465, [
       (EN.Certificate.SharedKeys.v38608, maskMove733), (EN.Certificate.SharedKeys.v44958,
       maskMove1532)]⟩,
     ⟨(blockIndex 170), (blockIndex 280), mark170, mark280, template465, [
       (EN.Certificate.SharedKeys.v38588, maskMove733), (EN.Certificate.SharedKeys.v44944,
       maskMove1532)]⟩,
     ⟨(blockIndex 170), (blockIndex 281), mark170, mark281, template466, [
       (EN.Certificate.SharedKeys.v43939, maskMove742), (EN.Certificate.SharedKeys.v45002,
       maskMove1540)]⟩,
     ⟨(blockIndex 170), (blockIndex 282), mark170, mark282, template466, [
       (EN.Certificate.SharedKeys.v43940, maskMove743), (EN.Certificate.SharedKeys.v45003,
       maskMove1542)]⟩,
     ⟨(blockIndex 170), (blockIndex 283), mark170, mark283, template466, [
       (EN.Certificate.SharedKeys.v43929, maskMove742), (EN.Certificate.SharedKeys.v44997,
       maskMove1540)]⟩,
     ⟨(blockIndex 170), (blockIndex 284), mark170, mark284, template466, [
       (EN.Certificate.SharedKeys.v43969, maskMove742), (EN.Certificate.SharedKeys.v45008,
       maskMove1540)]⟩,
     ⟨(blockIndex 170), (blockIndex 285), mark170, mark285, template466, [
       (EN.Certificate.SharedKeys.v43970, maskMove742), (EN.Certificate.SharedKeys.v45009,
       maskMove1540)]⟩,
     ⟨(blockIndex 170), (blockIndex 286), mark170, mark286, template466, [
       (EN.Certificate.SharedKeys.v43963, maskMove742), (EN.Certificate.SharedKeys.v44984,
       maskMove1540)]⟩,
     ⟨(blockIndex 170), (blockIndex 287), mark170, mark287, template466, [
       (EN.Certificate.SharedKeys.v43971, maskMove742), (EN.Certificate.SharedKeys.v45010,
       maskMove1540)]⟩,
     ⟨(blockIndex 170), (blockIndex 288), mark170, mark288, template466, [
       (EN.Certificate.SharedKeys.v43964, maskMove743), (EN.Certificate.SharedKeys.v44985,
       maskMove1542)]⟩,
     ⟨(blockIndex 170), (blockIndex 289), mark170, mark289, template466, [
       (EN.Certificate.SharedKeys.v43967, maskMove742), (EN.Certificate.SharedKeys.v44991,
       maskMove1540)]⟩,
     ⟨(blockIndex 170), (blockIndex 290), mark170, mark290, template466, [
       (EN.Certificate.SharedKeys.v43953, maskMove742), (EN.Certificate.SharedKeys.v44975,
       maskMove1540)]⟩,
     ⟨(blockIndex 170), (blockIndex 291), mark170, mark291, template467, [
       (EN.Certificate.SharedKeys.v44000, maskMove746), (EN.Certificate.SharedKeys.v45056,
       maskMove1545)]⟩,
     ⟨(blockIndex 170), (blockIndex 292), mark170, mark292, template467, [
       (EN.Certificate.SharedKeys.v44001, maskMove747), (EN.Certificate.SharedKeys.v45057,
       maskMove1547)]⟩,
     ⟨(blockIndex 170), (blockIndex 293), mark170, mark293, template467, [
       (EN.Certificate.SharedKeys.v43981, maskMove746), (EN.Certificate.SharedKeys.v45051,
       maskMove1545)]⟩,
     ⟨(blockIndex 170), (blockIndex 294), mark170, mark294, template467, [
       (EN.Certificate.SharedKeys.v43990, maskMove746), (EN.Certificate.SharedKeys.v45019,
       maskMove1545)]⟩,
     ⟨(blockIndex 170), (blockIndex 295), mark170, mark295, template467, [
       (EN.Certificate.SharedKeys.v44030, maskMove746), (EN.Certificate.SharedKeys.v45062,
       maskMove1545)]⟩,
     ⟨(blockIndex 170), (blockIndex 296), mark170, mark296, template467, [
       (EN.Certificate.SharedKeys.v44031, maskMove746), (EN.Certificate.SharedKeys.v45063,
       maskMove1545)]⟩,
     ⟨(blockIndex 170), (blockIndex 297), mark170, mark297, template467, [
       (EN.Certificate.SharedKeys.v44024, maskMove746), (EN.Certificate.SharedKeys.v45038,
       maskMove1545)]⟩,
     ⟨(blockIndex 170), (blockIndex 298), mark170, mark298, template467, [
       (EN.Certificate.SharedKeys.v44032, maskMove746), (EN.Certificate.SharedKeys.v45064,
       maskMove1545)]⟩,
     ⟨(blockIndex 170), (blockIndex 299), mark170, mark299, template467, [
       (EN.Certificate.SharedKeys.v44025, maskMove747), (EN.Certificate.SharedKeys.v45039,
       maskMove1547)]⟩,
     ⟨(blockIndex 170), (blockIndex 300), mark170, mark300, template467, [
       (EN.Certificate.SharedKeys.v44028, maskMove746), (EN.Certificate.SharedKeys.v45045,
       maskMove1545)]⟩,
     ⟨(blockIndex 170), (blockIndex 301), mark170, mark301, template467, [
       (EN.Certificate.SharedKeys.v44014, maskMove746), (EN.Certificate.SharedKeys.v45029,
       maskMove1545)]⟩,
     ⟨(blockIndex 172), (blockIndex 172), mark172, mark172, template453, [
       (EN.Certificate.SharedKeys.v23567, maskMove628), (EN.Certificate.SharedKeys.v43833,
       maskMove1413)]⟩,
     ⟨(blockIndex 172), (blockIndex 173), mark172, mark173, template454, [
       (EN.Certificate.SharedKeys.v28326, maskMove631), (EN.Certificate.SharedKeys.v38460,
       maskMove1419)]⟩] (by checked_rfl)

end Representatives19424

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives19456


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0011

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0014

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 172), (blockIndex 174), mark172, mark174, template454, [
      (EN.Certificate.SharedKeys.v28354, maskMove631), (EN.Certificate.SharedKeys.v38478,
      maskMove1419)]⟩,
     ⟨(blockIndex 172), (blockIndex 175), mark172, mark175, template454, [
       (EN.Certificate.SharedKeys.v28347, maskMove631), (EN.Certificate.SharedKeys.v38486,
       maskMove1419)]⟩,
     ⟨(blockIndex 172), (blockIndex 176), mark172, mark176, template454, [
       (EN.Certificate.SharedKeys.v28317, maskMove631), (EN.Certificate.SharedKeys.v38452,
       maskMove1419)]⟩,
     ⟨(blockIndex 172), (blockIndex 177), mark172, mark177, template454, [
       (EN.Certificate.SharedKeys.v28334, maskMove631), (EN.Certificate.SharedKeys.v38473,
       maskMove1419)]⟩,
     ⟨(blockIndex 172), (blockIndex 178), mark172, mark178, template454, [
       (EN.Certificate.SharedKeys.v28341, maskMove631), (EN.Certificate.SharedKeys.v38467,
       maskMove1419)]⟩,
     ⟨(blockIndex 172), (blockIndex 179), mark172, mark179, template454, [
       (EN.Certificate.SharedKeys.v28355, maskMove631), (EN.Certificate.SharedKeys.v38482,
       maskMove1419)]⟩,
     ⟨(blockIndex 172), (blockIndex 180), mark172, mark180, template454, [
       (EN.Certificate.SharedKeys.v28353, maskMove631), (EN.Certificate.SharedKeys.v38487,
       maskMove1419)]⟩,
     ⟨(blockIndex 172), (blockIndex 181), mark172, mark181, template455, [
       (EN.Certificate.SharedKeys.v32281, maskMove633), (EN.Certificate.SharedKeys.v43881,
       maskMove1423)]⟩,
     ⟨(blockIndex 172), (blockIndex 182), mark172, mark182, template455, [
       (EN.Certificate.SharedKeys.v32290, maskMove633), (EN.Certificate.SharedKeys.v43902,
       maskMove1423)]⟩,
     ⟨(blockIndex 172), (blockIndex 183), mark172, mark183, template455, [
       (EN.Certificate.SharedKeys.v32271, maskMove633), (EN.Certificate.SharedKeys.v43916,
       maskMove1423)]⟩,
     ⟨(blockIndex 172), (blockIndex 184), mark172, mark184, template455, [
       (EN.Certificate.SharedKeys.v32298, maskMove633), (EN.Certificate.SharedKeys.v43911,
       maskMove1423)]⟩,
     ⟨(blockIndex 172), (blockIndex 185), mark172, mark185, template455, [
       (EN.Certificate.SharedKeys.v32317, maskMove633), (EN.Certificate.SharedKeys.v43872,
       maskMove1423)]⟩,
     ⟨(blockIndex 172), (blockIndex 186), mark172, mark186, template455, [
       (EN.Certificate.SharedKeys.v32318, maskMove633), (EN.Certificate.SharedKeys.v43896,
       maskMove1423)]⟩,
     ⟨(blockIndex 172), (blockIndex 187), mark172, mark187, template455, [
       (EN.Certificate.SharedKeys.v32319, maskMove633), (EN.Certificate.SharedKeys.v43889,
       maskMove1423)]⟩,
     ⟨(blockIndex 172), (blockIndex 188), mark172, mark188, template455, [
       (EN.Certificate.SharedKeys.v32320, maskMove633), (EN.Certificate.SharedKeys.v43907,
       maskMove1423)]⟩,
     ⟨(blockIndex 172), (blockIndex 189), mark172, mark189, template455, [
       (EN.Certificate.SharedKeys.v32311, maskMove633), (EN.Certificate.SharedKeys.v43919,
       maskMove1423)]⟩,
     ⟨(blockIndex 172), (blockIndex 207), mark172, mark207, template458, [
       (EN.Certificate.SharedKeys.v33134, maskMove652), (EN.Certificate.SharedKeys.v40352,
       maskMove1442)]⟩,
     ⟨(blockIndex 172), (blockIndex 209), mark172, mark209, template458, [
       (EN.Certificate.SharedKeys.v33152, maskMove652), (EN.Certificate.SharedKeys.v40360,
       maskMove1442)]⟩,
     ⟨(blockIndex 172), (blockIndex 210), mark172, mark210, template458, [
       (EN.Certificate.SharedKeys.v33124, maskMove652), (EN.Certificate.SharedKeys.v40344,
       maskMove1442)]⟩,
     ⟨(blockIndex 172), (blockIndex 211), mark172, mark211, template458, [
       (EN.Certificate.SharedKeys.v33148, maskMove652), (EN.Certificate.SharedKeys.v40357,
       maskMove1442)]⟩,
     ⟨(blockIndex 172), (blockIndex 212), mark172, mark212, template458, [
       (EN.Certificate.SharedKeys.v33142, maskMove652), (EN.Certificate.SharedKeys.v40352,
       maskMove1445)]⟩,
     ⟨(blockIndex 172), (blockIndex 215), mark172, mark215, template458, [
       (EN.Certificate.SharedKeys.v33156, maskMove652), (EN.Certificate.SharedKeys.v40360,
       maskMove1445)]⟩,
     ⟨(blockIndex 172), (blockIndex 216), mark172, mark216, template459, [
       (EN.Certificate.SharedKeys.v38196, maskMove658), (EN.Certificate.SharedKeys.v44163,
       maskMove1450)]⟩,
     ⟨(blockIndex 172), (blockIndex 218), mark172, mark218, template459, [
       (EN.Certificate.SharedKeys.v38187, maskMove658), (EN.Certificate.SharedKeys.v44176,
       maskMove1450)]⟩,
     ⟨(blockIndex 172), (blockIndex 219), mark172, mark219, template459, [
       (EN.Certificate.SharedKeys.v38205, maskMove658), (EN.Certificate.SharedKeys.v44171,
       maskMove1450)]⟩,
     ⟨(blockIndex 172), (blockIndex 220), mark172, mark220, template459, [
       (EN.Certificate.SharedKeys.v38221, maskMove658), (EN.Certificate.SharedKeys.v44153,
       maskMove1450)]⟩,
     ⟨(blockIndex 172), (blockIndex 221), mark172, mark221, template459, [
       (EN.Certificate.SharedKeys.v38223, maskMove658), (EN.Certificate.SharedKeys.v44168,
       maskMove1450)]⟩,
     ⟨(blockIndex 172), (blockIndex 222), mark172, mark222, template459, [
       (EN.Certificate.SharedKeys.v38222, maskMove658), (EN.Certificate.SharedKeys.v44163,
       maskMove1453)]⟩,
     ⟨(blockIndex 172), (blockIndex 225), mark172, mark225, template459, [
       (EN.Certificate.SharedKeys.v38216, maskMove658), (EN.Certificate.SharedKeys.v44176,
       maskMove1453)]⟩,
     ⟨(blockIndex 172), (blockIndex 226), mark172, mark226, template460, [
       (EN.Certificate.SharedKeys.v31326, maskMove681), (EN.Certificate.SharedKeys.v44812,
       maskMove1478)]⟩,
     ⟨(blockIndex 172), (blockIndex 228), mark172, mark228, template460, [
       (EN.Certificate.SharedKeys.v31312, maskMove681), (EN.Certificate.SharedKeys.v44810,
       maskMove1480)]⟩,
     ⟨(blockIndex 172), (blockIndex 229), mark172, mark229, template460, [
       (EN.Certificate.SharedKeys.v31330, maskMove681), (EN.Certificate.SharedKeys.v44822,
       maskMove1478)]⟩] (by checked_rfl)

end Representatives19456

namespace Representatives19488


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0011

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0012

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0014

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 172), (blockIndex 230), mark172, mark230, template460, [
      (EN.Certificate.SharedKeys.v31328, maskMove681), (EN.Certificate.SharedKeys.v44818,
      maskMove1478)]⟩,
     ⟨(blockIndex 172), (blockIndex 232), mark172, mark232, template460, [
       (EN.Certificate.SharedKeys.v31329, maskMove681), (EN.Certificate.SharedKeys.v44820,
       maskMove1480)]⟩,
     ⟨(blockIndex 172), (blockIndex 233), mark172, mark233, template460, [
       (EN.Certificate.SharedKeys.v31319, maskMove681), (EN.Certificate.SharedKeys.v44816,
       maskMove1480)]⟩,
     ⟨(blockIndex 172), (blockIndex 234), mark172, mark234, template461, [
       (EN.Certificate.SharedKeys.v32384, maskMove685), (EN.Certificate.SharedKeys.v44844,
       maskMove1485)]⟩,
     ⟨(blockIndex 172), (blockIndex 236), mark172, mark236, template461, [
       (EN.Certificate.SharedKeys.v32375, maskMove685), (EN.Certificate.SharedKeys.v44837,
       maskMove1485)]⟩,
     ⟨(blockIndex 172), (blockIndex 237), mark172, mark237, template461, [
       (EN.Certificate.SharedKeys.v32392, maskMove685), (EN.Certificate.SharedKeys.v44828,
       maskMove1485)]⟩,
     ⟨(blockIndex 172), (blockIndex 238), mark172, mark238, template461, [
       (EN.Certificate.SharedKeys.v32410, maskMove685), (EN.Certificate.SharedKeys.v44860,
       maskMove1485)]⟩,
     ⟨(blockIndex 172), (blockIndex 239), mark172, mark239, template461, [
       (EN.Certificate.SharedKeys.v32408, maskMove685), (EN.Certificate.SharedKeys.v44859,
       maskMove1485)]⟩,
     ⟨(blockIndex 172), (blockIndex 241), mark172, mark241, template461, [
       (EN.Certificate.SharedKeys.v32409, maskMove685), (EN.Certificate.SharedKeys.v44855,
       maskMove1485)]⟩,
     ⟨(blockIndex 172), (blockIndex 242), mark172, mark242, template461, [
       (EN.Certificate.SharedKeys.v32403, maskMove685), (EN.Certificate.SharedKeys.v44851,
       maskMove1485)]⟩,
     ⟨(blockIndex 172), (blockIndex 243), mark172, mark243, template462, [
       (EN.Certificate.SharedKeys.v38302, maskMove694), (EN.Certificate.SharedKeys.v44909,
       maskMove1496)]⟩,
     ⟨(blockIndex 172), (blockIndex 244), mark172, mark244, template462, [
       (EN.Certificate.SharedKeys.v38311, maskMove694), (EN.Certificate.SharedKeys.v44915,
       maskMove1496)]⟩,
     ⟨(blockIndex 172), (blockIndex 245), mark172, mark245, template462, [
       (EN.Certificate.SharedKeys.v38292, maskMove694), (EN.Certificate.SharedKeys.v44901,
       maskMove1496)]⟩,
     ⟨(blockIndex 172), (blockIndex 246), mark172, mark246, template462, [
       (EN.Certificate.SharedKeys.v38335, maskMove694), (EN.Certificate.SharedKeys.v44920,
       maskMove1498)]⟩,
     ⟨(blockIndex 172), (blockIndex 247), mark172, mark247, template462, [
       (EN.Certificate.SharedKeys.v38333, maskMove694), (EN.Certificate.SharedKeys.v44920,
       maskMove1496)]⟩,
     ⟨(blockIndex 172), (blockIndex 248), mark172, mark248, template462, [
       (EN.Certificate.SharedKeys.v38334, maskMove694), (EN.Certificate.SharedKeys.v44909,
       maskMove1498)]⟩,
     ⟨(blockIndex 172), (blockIndex 249), mark172, mark249, template462, [
       (EN.Certificate.SharedKeys.v38337, maskMove694), (EN.Certificate.SharedKeys.v44921,
       maskMove1496)]⟩,
     ⟨(blockIndex 172), (blockIndex 250), mark172, mark250, template462, [
       (EN.Certificate.SharedKeys.v38336, maskMove694), (EN.Certificate.SharedKeys.v44915,
       maskMove1498)]⟩,
     ⟨(blockIndex 172), (blockIndex 251), mark172, mark251, template462, [
       (EN.Certificate.SharedKeys.v38326, maskMove694), (EN.Certificate.SharedKeys.v44901,
       maskMove1498)]⟩,
     ⟨(blockIndex 172), (blockIndex 252), mark172, mark252, template463, [
       (EN.Certificate.SharedKeys.v38549, maskMove697), (EN.Certificate.SharedKeys.v44949,
       maskMove1500)]⟩,
     ⟨(blockIndex 172), (blockIndex 253), mark172, mark253, template463, [
       (EN.Certificate.SharedKeys.v38568, maskMove697), (EN.Certificate.SharedKeys.v44955,
       maskMove1500)]⟩,
     ⟨(blockIndex 172), (blockIndex 254), mark172, mark254, template463, [
       (EN.Certificate.SharedKeys.v38538, maskMove697), (EN.Certificate.SharedKeys.v44941,
       maskMove1500)]⟩,
     ⟨(blockIndex 172), (blockIndex 255), mark172, mark255, template463, [
       (EN.Certificate.SharedKeys.v38559, maskMove697), (EN.Certificate.SharedKeys.v44930,
       maskMove1500)]⟩,
     ⟨(blockIndex 172), (blockIndex 256), mark172, mark256, template463, [
       (EN.Certificate.SharedKeys.v38592, maskMove697), (EN.Certificate.SharedKeys.v44960,
       maskMove1502)]⟩,
     ⟨(blockIndex 172), (blockIndex 257), mark172, mark257, template463, [
       (EN.Certificate.SharedKeys.v38590, maskMove697), (EN.Certificate.SharedKeys.v44960,
       maskMove1500)]⟩,
     ⟨(blockIndex 172), (blockIndex 258), mark172, mark258, template463, [
       (EN.Certificate.SharedKeys.v38591, maskMove697), (EN.Certificate.SharedKeys.v44949,
       maskMove1502)]⟩,
     ⟨(blockIndex 172), (blockIndex 259), mark172, mark259, template463, [
       (EN.Certificate.SharedKeys.v38594, maskMove697), (EN.Certificate.SharedKeys.v44961,
       maskMove1500)]⟩,
     ⟨(blockIndex 172), (blockIndex 260), mark172, mark260, template463, [
       (EN.Certificate.SharedKeys.v38593, maskMove697), (EN.Certificate.SharedKeys.v44955,
       maskMove1502)]⟩,
     ⟨(blockIndex 172), (blockIndex 261), mark172, mark261, template463, [
       (EN.Certificate.SharedKeys.v38583, maskMove697), (EN.Certificate.SharedKeys.v44941,
       maskMove1502)]⟩,
     ⟨(blockIndex 172), (blockIndex 281), mark172, mark281, template466, [
       (EN.Certificate.SharedKeys.v43934, maskMove742), (EN.Certificate.SharedKeys.v45000,
       maskMove1540)]⟩,
     ⟨(blockIndex 172), (blockIndex 283), mark172, mark283, template466, [
       (EN.Certificate.SharedKeys.v43925, maskMove742), (EN.Certificate.SharedKeys.v44995,
       maskMove1540)]⟩,
     ⟨(blockIndex 172), (blockIndex 284), mark172, mark284, template466, [
       (EN.Certificate.SharedKeys.v43957, maskMove742), (EN.Certificate.SharedKeys.v45005,
       maskMove1540)]⟩] (by checked_rfl)

end Representatives19488

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives19520


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0011

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0012

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0014

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 172), (blockIndex 285), mark172, mark285, template466, [
      (EN.Certificate.SharedKeys.v43958, maskMove742), (EN.Certificate.SharedKeys.v45006,
      maskMove1540)]⟩,
     ⟨(blockIndex 172), (blockIndex 286), mark172, mark286, template466, [
       (EN.Certificate.SharedKeys.v43955, maskMove742), (EN.Certificate.SharedKeys.v44982,
       maskMove1540)]⟩,
     ⟨(blockIndex 172), (blockIndex 289), mark172, mark289, template466, [
       (EN.Certificate.SharedKeys.v43956, maskMove742), (EN.Certificate.SharedKeys.v44989,
       maskMove1540)]⟩,
     ⟨(blockIndex 172), (blockIndex 290), mark172, mark290, template466, [
       (EN.Certificate.SharedKeys.v43949, maskMove742), (EN.Certificate.SharedKeys.v44973,
       maskMove1540)]⟩,
     ⟨(blockIndex 172), (blockIndex 291), mark172, mark291, template467, [
       (EN.Certificate.SharedKeys.v43995, maskMove746), (EN.Certificate.SharedKeys.v45054,
       maskMove1545)]⟩,
     ⟨(blockIndex 172), (blockIndex 293), mark172, mark293, template467, [
       (EN.Certificate.SharedKeys.v43977, maskMove746), (EN.Certificate.SharedKeys.v45049,
       maskMove1545)]⟩,
     ⟨(blockIndex 172), (blockIndex 294), mark172, mark294, template467, [
       (EN.Certificate.SharedKeys.v43986, maskMove746), (EN.Certificate.SharedKeys.v45017,
       maskMove1545)]⟩,
     ⟨(blockIndex 172), (blockIndex 295), mark172, mark295, template467, [
       (EN.Certificate.SharedKeys.v44018, maskMove746), (EN.Certificate.SharedKeys.v45059,
       maskMove1545)]⟩,
     ⟨(blockIndex 172), (blockIndex 296), mark172, mark296, template467, [
       (EN.Certificate.SharedKeys.v44019, maskMove746), (EN.Certificate.SharedKeys.v45060,
       maskMove1545)]⟩,
     ⟨(blockIndex 172), (blockIndex 297), mark172, mark297, template467, [
       (EN.Certificate.SharedKeys.v44016, maskMove746), (EN.Certificate.SharedKeys.v45036,
       maskMove1545)]⟩,
     ⟨(blockIndex 172), (blockIndex 300), mark172, mark300, template467, [
       (EN.Certificate.SharedKeys.v44017, maskMove746), (EN.Certificate.SharedKeys.v45043,
       maskMove1545)]⟩,
     ⟨(blockIndex 172), (blockIndex 301), mark172, mark301, template467, [
       (EN.Certificate.SharedKeys.v44010, maskMove746), (EN.Certificate.SharedKeys.v45027,
       maskMove1545)]⟩,
     ⟨(blockIndex 173), (blockIndex 173), mark173, mark173, template468, [
       (EN.Certificate.SharedKeys.v20283, maskMove634), (EN.Certificate.SharedKeys.v32389,
       maskMove1425)]⟩,
     ⟨(blockIndex 173), (blockIndex 174), mark173, mark174, template468, [
       (EN.Certificate.SharedKeys.v20288, maskMove634), (EN.Certificate.SharedKeys.v32391,
       maskMove1425)]⟩,
     ⟨(blockIndex 173), (blockIndex 175), mark173, mark175, template468, [
       (EN.Certificate.SharedKeys.v20286, maskMove634), (EN.Certificate.SharedKeys.v32394,
       maskMove1425)]⟩,
     ⟨(blockIndex 173), (blockIndex 176), mark173, mark176, template468, [
       (EN.Certificate.SharedKeys.v20276, maskMove634), (EN.Certificate.SharedKeys.v32372,
       maskMove1425)]⟩,
     ⟨(blockIndex 173), (blockIndex 177), mark173, mark177, template468, [
       (EN.Certificate.SharedKeys.v20284, maskMove634), (EN.Certificate.SharedKeys.v32390,
       maskMove1425)]⟩,
     ⟨(blockIndex 173), (blockIndex 178), mark173, mark178, template468, [
       (EN.Certificate.SharedKeys.v20285, maskMove635), (EN.Certificate.SharedKeys.v32381,
       maskMove1426)]⟩,
     ⟨(blockIndex 173), (blockIndex 179), mark173, mark179, template468, [
       (EN.Certificate.SharedKeys.v20289, maskMove634), (EN.Certificate.SharedKeys.v32392,
       maskMove1425)]⟩,
     ⟨(blockIndex 173), (blockIndex 180), mark173, mark180, template468, [
       (EN.Certificate.SharedKeys.v20287, maskMove635), (EN.Certificate.SharedKeys.v32393,
       maskMove1426)]⟩,
     ⟨(blockIndex 173), (blockIndex 181), mark173, mark181, template469, [
       (EN.Certificate.SharedKeys.v28786, maskMove636), (EN.Certificate.SharedKeys.v38555,
       maskMove1427)]⟩,
     ⟨(blockIndex 173), (blockIndex 182), mark173, mark182, template469, [
       (EN.Certificate.SharedKeys.v28793, maskMove636), (EN.Certificate.SharedKeys.v38558,
       maskMove1427)]⟩,
     ⟨(blockIndex 173), (blockIndex 183), mark173, mark183, template469, [
       (EN.Certificate.SharedKeys.v28790, maskMove636), (EN.Certificate.SharedKeys.v38563,
       maskMove1427)]⟩,
     ⟨(blockIndex 173), (blockIndex 184), mark173, mark184, template469, [
       (EN.Certificate.SharedKeys.v28795, maskMove636), (EN.Certificate.SharedKeys.v38561,
       maskMove1427)]⟩,
     ⟨(blockIndex 173), (blockIndex 185), mark173, mark185, template469, [
       (EN.Certificate.SharedKeys.v28776, maskMove636), (EN.Certificate.SharedKeys.v38534,
       maskMove1427)]⟩,
     ⟨(blockIndex 173), (blockIndex 186), mark173, mark186, template469, [
       (EN.Certificate.SharedKeys.v28788, maskMove636), (EN.Certificate.SharedKeys.v38557,
       maskMove1427)]⟩,
     ⟨(blockIndex 173), (blockIndex 187), mark173, mark187, template469, [
       (EN.Certificate.SharedKeys.v28787, maskMove636), (EN.Certificate.SharedKeys.v38545,
       maskMove1427)]⟩,
     ⟨(blockIndex 173), (blockIndex 188), mark173, mark188, template469, [
       (EN.Certificate.SharedKeys.v28794, maskMove636), (EN.Certificate.SharedKeys.v38559,
       maskMove1427)]⟩,
     ⟨(blockIndex 173), (blockIndex 189), mark173, mark189, template469, [
       (EN.Certificate.SharedKeys.v28791, maskMove636), (EN.Certificate.SharedKeys.v38560,
       maskMove1427)]⟩,
     ⟨(blockIndex 173), (blockIndex 190), mark173, mark190, template470, [
       (EN.Certificate.SharedKeys.v21106, maskMove643), (EN.Certificate.SharedKeys.v33353,
       maskMove1435)]⟩,
     ⟨(blockIndex 173), (blockIndex 191), mark173, mark191, template470, [
       (EN.Certificate.SharedKeys.v21109, maskMove643), (EN.Certificate.SharedKeys.v33355,
       maskMove1435)]⟩,
     ⟨(blockIndex 173), (blockIndex 192), mark173, mark192, template470, [
       (EN.Certificate.SharedKeys.v21112, maskMove643), (EN.Certificate.SharedKeys.v33359,
       maskMove1435)]⟩] (by checked_rfl)

end Representatives19520

namespace Representatives19552


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0011

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0014

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 173), (blockIndex 193), mark173, mark193, template470, [
      (EN.Certificate.SharedKeys.v21101, maskMove643), (EN.Certificate.SharedKeys.v33338,
      maskMove1435)]⟩,
     ⟨(blockIndex 173), (blockIndex 194), mark173, mark194, template470, [
       (EN.Certificate.SharedKeys.v21108, maskMove643), (EN.Certificate.SharedKeys.v33354,
       maskMove1435)]⟩,
     ⟨(blockIndex 173), (blockIndex 195), mark173, mark195, template470, [
       (EN.Certificate.SharedKeys.v21111, maskMove643), (EN.Certificate.SharedKeys.v33356,
       maskMove1435)]⟩,
     ⟨(blockIndex 173), (blockIndex 196), mark173, mark196, template470, [
       (EN.Certificate.SharedKeys.v21110, maskMove643), (EN.Certificate.SharedKeys.v33347,
       maskMove1436)]⟩,
     ⟨(blockIndex 173), (blockIndex 197), mark173, mark197, template470, [
       (EN.Certificate.SharedKeys.v21113, maskMove643), (EN.Certificate.SharedKeys.v33357,
       maskMove1435)]⟩,
     ⟨(blockIndex 173), (blockIndex 198), mark173, mark198, template471, [
       (EN.Certificate.SharedKeys.v31418, maskMove645), (EN.Certificate.SharedKeys.v39201,
       maskMove1437)]⟩,
     ⟨(blockIndex 173), (blockIndex 199), mark173, mark199, template471, [
       (EN.Certificate.SharedKeys.v31421, maskMove645), (EN.Certificate.SharedKeys.v39205,
       maskMove1437)]⟩,
     ⟨(blockIndex 173), (blockIndex 200), mark173, mark200, template471, [
       (EN.Certificate.SharedKeys.v31424, maskMove645), (EN.Certificate.SharedKeys.v39210,
       maskMove1437)]⟩,
     ⟨(blockIndex 173), (blockIndex 201), mark173, mark201, template471, [
       (EN.Certificate.SharedKeys.v31427, maskMove645), (EN.Certificate.SharedKeys.v39208,
       maskMove1437)]⟩,
     ⟨(blockIndex 173), (blockIndex 202), mark173, mark202, template471, [
       (EN.Certificate.SharedKeys.v31408, maskMove645), (EN.Certificate.SharedKeys.v39190,
       maskMove1437)]⟩,
     ⟨(blockIndex 173), (blockIndex 203), mark173, mark203, template471, [
       (EN.Certificate.SharedKeys.v31420, maskMove645), (EN.Certificate.SharedKeys.v39203,
       maskMove1437)]⟩,
     ⟨(blockIndex 173), (blockIndex 204), mark173, mark204, template471, [
       (EN.Certificate.SharedKeys.v31423, maskMove645), (EN.Certificate.SharedKeys.v39206,
       maskMove1437)]⟩,
     ⟨(blockIndex 173), (blockIndex 205), mark173, mark205, template471, [
       (EN.Certificate.SharedKeys.v31422, maskMove645), (EN.Certificate.SharedKeys.v39204,
       maskMove1437)]⟩,
     ⟨(blockIndex 173), (blockIndex 206), mark173, mark206, template471, [
       (EN.Certificate.SharedKeys.v31425, maskMove645), (EN.Certificate.SharedKeys.v39207,
       maskMove1437)]⟩,
     ⟨(blockIndex 173), (blockIndex 207), mark173, mark207, template472, [
       (EN.Certificate.SharedKeys.v21195, maskMove660), (EN.Certificate.SharedKeys.v33617,
       maskMove1456)]⟩,
     ⟨(blockIndex 173), (blockIndex 208), mark173, mark208, template472, [
       (EN.Certificate.SharedKeys.v21199, maskMove660), (EN.Certificate.SharedKeys.v33620,
       maskMove1456)]⟩,
     ⟨(blockIndex 173), (blockIndex 209), mark173, mark209, template472, [
       (EN.Certificate.SharedKeys.v21202, maskMove660), (EN.Certificate.SharedKeys.v33624,
       maskMove1456)]⟩,
     ⟨(blockIndex 173), (blockIndex 210), mark173, mark210, template472, [
       (EN.Certificate.SharedKeys.v21188, maskMove660), (EN.Certificate.SharedKeys.v33587,
       maskMove1456)]⟩,
     ⟨(blockIndex 173), (blockIndex 211), mark173, mark211, template472, [
       (EN.Certificate.SharedKeys.v21198, maskMove660), (EN.Certificate.SharedKeys.v33618,
       maskMove1456)]⟩,
     ⟨(blockIndex 173), (blockIndex 212), mark173, mark212, template472, [
       (EN.Certificate.SharedKeys.v21196, maskMove660), (EN.Certificate.SharedKeys.v33598,
       maskMove1456)]⟩,
     ⟨(blockIndex 173), (blockIndex 213), mark173, mark213, template472, [
       (EN.Certificate.SharedKeys.v21201, maskMove660), (EN.Certificate.SharedKeys.v33621,
       maskMove1456)]⟩,
     ⟨(blockIndex 173), (blockIndex 214), mark173, mark214, template472, [
       (EN.Certificate.SharedKeys.v21200, maskMove660), (EN.Certificate.SharedKeys.v33619,
       maskMove1456)]⟩,
     ⟨(blockIndex 173), (blockIndex 215), mark173, mark215, template472, [
       (EN.Certificate.SharedKeys.v21203, maskMove660), (EN.Certificate.SharedKeys.v33622,
       maskMove1456)]⟩,
     ⟨(blockIndex 173), (blockIndex 216), mark173, mark216, template473, [
       (EN.Certificate.SharedKeys.v31550, maskMove663), (EN.Certificate.SharedKeys.v39370,
       maskMove1459)]⟩,
     ⟨(blockIndex 173), (blockIndex 217), mark173, mark217, template473, [
       (EN.Certificate.SharedKeys.v31554, maskMove663), (EN.Certificate.SharedKeys.v39374,
       maskMove1459)]⟩,
     ⟨(blockIndex 173), (blockIndex 218), mark173, mark218, template473, [
       (EN.Certificate.SharedKeys.v31557, maskMove663), (EN.Certificate.SharedKeys.v39379,
       maskMove1459)]⟩,
     ⟨(blockIndex 173), (blockIndex 219), mark173, mark219, template473, [
       (EN.Certificate.SharedKeys.v31560, maskMove663), (EN.Certificate.SharedKeys.v39377,
       maskMove1459)]⟩,
     ⟨(blockIndex 173), (blockIndex 220), mark173, mark220, template473, [
       (EN.Certificate.SharedKeys.v31542, maskMove663), (EN.Certificate.SharedKeys.v39347,
       maskMove1459)]⟩,
     ⟨(blockIndex 173), (blockIndex 221), mark173, mark221, template473, [
       (EN.Certificate.SharedKeys.v31553, maskMove663), (EN.Certificate.SharedKeys.v39372,
       maskMove1459)]⟩,
     ⟨(blockIndex 173), (blockIndex 222), mark173, mark222, template473, [
       (EN.Certificate.SharedKeys.v31551, maskMove663), (EN.Certificate.SharedKeys.v39359,
       maskMove1459)]⟩,
     ⟨(blockIndex 173), (blockIndex 223), mark173, mark223, template473, [
       (EN.Certificate.SharedKeys.v31556, maskMove663), (EN.Certificate.SharedKeys.v39375,
       maskMove1459)]⟩,
     ⟨(blockIndex 173), (blockIndex 224), mark173, mark224, template473, [
       (EN.Certificate.SharedKeys.v31555, maskMove663), (EN.Certificate.SharedKeys.v39373,
       maskMove1459)]⟩] (by checked_rfl)

end Representatives19552

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives19584


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0011

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0014

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 173), (blockIndex 225), mark173, mark225, template473, [
      (EN.Certificate.SharedKeys.v31558, maskMove663), (EN.Certificate.SharedKeys.v39376,
      maskMove1459)]⟩,
     ⟨(blockIndex 173), (blockIndex 226), mark173, mark226, template474, [
       (EN.Certificate.SharedKeys.v29122, maskMove687), (EN.Certificate.SharedKeys.v40961,
       maskMove1488)]⟩,
     ⟨(blockIndex 173), (blockIndex 227), mark173, mark227, template474, [
       (EN.Certificate.SharedKeys.v29126, maskMove687), (EN.Certificate.SharedKeys.v40969,
       maskMove1488)]⟩,
     ⟨(blockIndex 173), (blockIndex 228), mark173, mark228, template474, [
       (EN.Certificate.SharedKeys.v29087, maskMove687), (EN.Certificate.SharedKeys.v40967,
       maskMove1488)]⟩,
     ⟨(blockIndex 173), (blockIndex 229), mark173, mark229, template474, [
       (EN.Certificate.SharedKeys.v29117, maskMove687), (EN.Certificate.SharedKeys.v40955,
       maskMove1488)]⟩,
     ⟨(blockIndex 173), (blockIndex 230), mark173, mark230, template474, [
       (EN.Certificate.SharedKeys.v29111, maskMove687), (EN.Certificate.SharedKeys.v40962,
       maskMove1489)]⟩,
     ⟨(blockIndex 173), (blockIndex 231), mark173, mark231, template474, [
       (EN.Certificate.SharedKeys.v29124, maskMove687), (EN.Certificate.SharedKeys.v40970,
       maskMove1488)]⟩,
     ⟨(blockIndex 173), (blockIndex 232), mark173, mark232, template474, [
       (EN.Certificate.SharedKeys.v29125, maskMove687), (EN.Certificate.SharedKeys.v40965,
       maskMove1488)]⟩,
     ⟨(blockIndex 173), (blockIndex 233), mark173, mark233, template474, [
       (EN.Certificate.SharedKeys.v29096, maskMove687), (EN.Certificate.SharedKeys.v40964,
       maskMove1488)]⟩,
     ⟨(blockIndex 173), (blockIndex 234), mark173, mark234, template475, [
       (EN.Certificate.SharedKeys.v37250, maskMove690), (EN.Certificate.SharedKeys.v41558,
       maskMove1492)]⟩,
     ⟨(blockIndex 173), (blockIndex 235), mark173, mark235, template475, [
       (EN.Certificate.SharedKeys.v37258, maskMove690), (EN.Certificate.SharedKeys.v41566,
       maskMove1492)]⟩,
     ⟨(blockIndex 173), (blockIndex 236), mark173, mark236, template475, [
       (EN.Certificate.SharedKeys.v37254, maskMove690), (EN.Certificate.SharedKeys.v41564,
       maskMove1492)]⟩,
     ⟨(blockIndex 173), (blockIndex 237), mark173, mark237, template475, [
       (EN.Certificate.SharedKeys.v37257, maskMove690), (EN.Certificate.SharedKeys.v41561,
       maskMove1492)]⟩,
     ⟨(blockIndex 173), (blockIndex 238), mark173, mark238, template475, [
       (EN.Certificate.SharedKeys.v37252, maskMove690), (EN.Certificate.SharedKeys.v41547,
       maskMove1492)]⟩,
     ⟨(blockIndex 173), (blockIndex 239), mark173, mark239, template475, [
       (EN.Certificate.SharedKeys.v37251, maskMove690), (EN.Certificate.SharedKeys.v41559,
       maskMove1492)]⟩,
     ⟨(blockIndex 173), (blockIndex 240), mark173, mark240, template475, [
       (EN.Certificate.SharedKeys.v37260, maskMove690), (EN.Certificate.SharedKeys.v41567,
       maskMove1492)]⟩,
     ⟨(blockIndex 173), (blockIndex 241), mark173, mark241, template475, [
       (EN.Certificate.SharedKeys.v37259, maskMove690), (EN.Certificate.SharedKeys.v41562,
       maskMove1492)]⟩,
     ⟨(blockIndex 173), (blockIndex 242), mark173, mark242, template475, [
       (EN.Certificate.SharedKeys.v37255, maskMove690), (EN.Certificate.SharedKeys.v41551,
       maskMove1493)]⟩,
     ⟨(blockIndex 173), (blockIndex 243), mark173, mark243, template476, [
       (EN.Certificate.SharedKeys.v29831, maskMove698), (EN.Certificate.SharedKeys.v41015,
       maskMove1503)]⟩,
     ⟨(blockIndex 173), (blockIndex 244), mark173, mark244, template476, [
       (EN.Certificate.SharedKeys.v29839, maskMove698), (EN.Certificate.SharedKeys.v41023,
       maskMove1503)]⟩,
     ⟨(blockIndex 173), (blockIndex 245), mark173, mark245, template476, [
       (EN.Certificate.SharedKeys.v29834, maskMove698), (EN.Certificate.SharedKeys.v41021,
       maskMove1503)]⟩,
     ⟨(blockIndex 173), (blockIndex 246), mark173, mark246, template476, [
       (EN.Certificate.SharedKeys.v29823, maskMove699), (EN.Certificate.SharedKeys.v41005,
       maskMove1503)]⟩,
     ⟨(blockIndex 173), (blockIndex 247), mark173, mark247, template476, [
       (EN.Certificate.SharedKeys.v29822, maskMove698), (EN.Certificate.SharedKeys.v41016,
       maskMove1503)]⟩,
     ⟨(blockIndex 173), (blockIndex 248), mark173, mark248, template476, [
       (EN.Certificate.SharedKeys.v29832, maskMove699), (EN.Certificate.SharedKeys.v40994,
       maskMove1503)]⟩,
     ⟨(blockIndex 173), (blockIndex 249), mark173, mark249, template476, [
       (EN.Certificate.SharedKeys.v29837, maskMove698), (EN.Certificate.SharedKeys.v41024,
       maskMove1503)]⟩,
     ⟨(blockIndex 173), (blockIndex 250), mark173, mark250, template476, [
       (EN.Certificate.SharedKeys.v29838, maskMove698), (EN.Certificate.SharedKeys.v41019,
       maskMove1503)]⟩,
     ⟨(blockIndex 173), (blockIndex 251), mark173, mark251, template476, [
       (EN.Certificate.SharedKeys.v29835, maskMove698), (EN.Certificate.SharedKeys.v41018,
       maskMove1503)]⟩,
     ⟨(blockIndex 173), (blockIndex 252), mark173, mark252, template477, [
       (EN.Certificate.SharedKeys.v37394, maskMove701), (EN.Certificate.SharedKeys.v41607,
       maskMove1506)]⟩,
     ⟨(blockIndex 173), (blockIndex 253), mark173, mark253, template477, [
       (EN.Certificate.SharedKeys.v37403, maskMove701), (EN.Certificate.SharedKeys.v41615,
       maskMove1506)]⟩,
     ⟨(blockIndex 173), (blockIndex 254), mark173, mark254, template477, [
       (EN.Certificate.SharedKeys.v37399, maskMove701), (EN.Certificate.SharedKeys.v41613,
       maskMove1506)]⟩,
     ⟨(blockIndex 173), (blockIndex 255), mark173, mark255, template477, [
       (EN.Certificate.SharedKeys.v37402, maskMove701), (EN.Certificate.SharedKeys.v41610,
       maskMove1506)]⟩,
     ⟨(blockIndex 173), (blockIndex 256), mark173, mark256, template477, [
       (EN.Certificate.SharedKeys.v37397, maskMove701), (EN.Certificate.SharedKeys.v41596,
       maskMove1506)]⟩] (by checked_rfl)

end Representatives19584

namespace Representatives19616


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0011

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0012

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0014

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0015

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 173), (blockIndex 257), mark173, mark257, template477, [
      (EN.Certificate.SharedKeys.v37395, maskMove701), (EN.Certificate.SharedKeys.v41608,
      maskMove1506)]⟩,
     ⟨(blockIndex 173), (blockIndex 258), mark173, mark258, template477, [
       (EN.Certificate.SharedKeys.v37396, maskMove701), (EN.Certificate.SharedKeys.v41590,
       maskMove1506)]⟩,
     ⟨(blockIndex 173), (blockIndex 259), mark173, mark259, template477, [
       (EN.Certificate.SharedKeys.v37405, maskMove701), (EN.Certificate.SharedKeys.v41616,
       maskMove1506)]⟩,
     ⟨(blockIndex 173), (blockIndex 260), mark173, mark260, template477, [
       (EN.Certificate.SharedKeys.v37404, maskMove701), (EN.Certificate.SharedKeys.v41611,
       maskMove1506)]⟩,
     ⟨(blockIndex 173), (blockIndex 261), mark173, mark261, template477, [
       (EN.Certificate.SharedKeys.v37400, maskMove701), (EN.Certificate.SharedKeys.v41600,
       maskMove1507)]⟩,
     ⟨(blockIndex 173), (blockIndex 262), mark173, mark262, template478, [
       (EN.Certificate.SharedKeys.v33395, maskMove734), (EN.Certificate.SharedKeys.v41198,
       maskMove1533)]⟩,
     ⟨(blockIndex 173), (blockIndex 263), mark173, mark263, template478, [
       (EN.Certificate.SharedKeys.v33402, maskMove734), (EN.Certificate.SharedKeys.v41205,
       maskMove1533)]⟩,
     ⟨(blockIndex 173), (blockIndex 264), mark173, mark264, template478, [
       (EN.Certificate.SharedKeys.v33398, maskMove734), (EN.Certificate.SharedKeys.v41207,
       maskMove1533)]⟩,
     ⟨(blockIndex 173), (blockIndex 265), mark173, mark265, template478, [
       (EN.Certificate.SharedKeys.v33376, maskMove734), (EN.Certificate.SharedKeys.v41187,
       maskMove1533)]⟩,
     ⟨(blockIndex 173), (blockIndex 266), mark173, mark266, template478, [
       (EN.Certificate.SharedKeys.v33386, maskMove734), (EN.Certificate.SharedKeys.v41200,
       maskMove1533)]⟩,
     ⟨(blockIndex 173), (blockIndex 267), mark173, mark267, template478, [
       (EN.Certificate.SharedKeys.v33401, maskMove734), (EN.Certificate.SharedKeys.v41206,
       maskMove1533)]⟩,
     ⟨(blockIndex 173), (blockIndex 268), mark173, mark268, template478, [
       (EN.Certificate.SharedKeys.v33400, maskMove734), (EN.Certificate.SharedKeys.v41201,
       maskMove1533)]⟩,
     ⟨(blockIndex 173), (blockIndex 269), mark173, mark269, template478, [
       (EN.Certificate.SharedKeys.v33403, maskMove734), (EN.Certificate.SharedKeys.v41204,
       maskMove1533)]⟩,
     ⟨(blockIndex 173), (blockIndex 270), mark173, mark270, template478, [
       (EN.Certificate.SharedKeys.v33397, maskMove734), (EN.Certificate.SharedKeys.v41202,
       maskMove1533)]⟩,
     ⟨(blockIndex 173), (blockIndex 271), mark173, mark271, template479, [
       (EN.Certificate.SharedKeys.v39448, maskMove737), (EN.Certificate.SharedKeys.v41700,
       maskMove1536)]⟩,
     ⟨(blockIndex 173), (blockIndex 272), mark173, mark272, template479, [
       (EN.Certificate.SharedKeys.v39457, maskMove737), (EN.Certificate.SharedKeys.v41703,
       maskMove1536)]⟩,
     ⟨(blockIndex 173), (blockIndex 273), mark173, mark273, template479, [
       (EN.Certificate.SharedKeys.v39452, maskMove737), (EN.Certificate.SharedKeys.v41705,
       maskMove1536)]⟩,
     ⟨(blockIndex 173), (blockIndex 274), mark173, mark274, template479, [
       (EN.Certificate.SharedKeys.v39455, maskMove737), (EN.Certificate.SharedKeys.v41666,
       maskMove1536)]⟩,
     ⟨(blockIndex 173), (blockIndex 275), mark173, mark275, template479, [
       (EN.Certificate.SharedKeys.v39437, maskMove737), (EN.Certificate.SharedKeys.v41693,
       maskMove1536)]⟩,
     ⟨(blockIndex 173), (blockIndex 276), mark173, mark276, template479, [
       (EN.Certificate.SharedKeys.v39449, maskMove737), (EN.Certificate.SharedKeys.v41702,
       maskMove1536)]⟩,
     ⟨(blockIndex 173), (blockIndex 277), mark173, mark277, template479, [
       (EN.Certificate.SharedKeys.v39458, maskMove737), (EN.Certificate.SharedKeys.v41704,
       maskMove1536)]⟩,
     ⟨(blockIndex 173), (blockIndex 278), mark173, mark278, template479, [
       (EN.Certificate.SharedKeys.v39454, maskMove737), (EN.Certificate.SharedKeys.v41643,
       maskMove1536)]⟩,
     ⟨(blockIndex 173), (blockIndex 279), mark173, mark279, template479, [
       (EN.Certificate.SharedKeys.v39456, maskMove737), (EN.Certificate.SharedKeys.v41685,
       maskMove1536)]⟩,
     ⟨(blockIndex 173), (blockIndex 280), mark173, mark280, template479, [
       (EN.Certificate.SharedKeys.v39451, maskMove737), (EN.Certificate.SharedKeys.v41655,
       maskMove1536)]⟩,
     ⟨(blockIndex 173), (blockIndex 281), mark173, mark281, template480, [
       (EN.Certificate.SharedKeys.v33695, maskMove748), (EN.Certificate.SharedKeys.v41289,
       maskMove1548)]⟩,
     ⟨(blockIndex 173), (blockIndex 282), mark173, mark282, template480, [
       (EN.Certificate.SharedKeys.v33702, maskMove748), (EN.Certificate.SharedKeys.v41296,
       maskMove1548)]⟩,
     ⟨(blockIndex 173), (blockIndex 283), mark173, mark283, template480, [
       (EN.Certificate.SharedKeys.v33698, maskMove748), (EN.Certificate.SharedKeys.v41298,
       maskMove1548)]⟩,
     ⟨(blockIndex 173), (blockIndex 284), mark173, mark284, template480, [
       (EN.Certificate.SharedKeys.v33665, maskMove748), (EN.Certificate.SharedKeys.v41278,
       maskMove1548)]⟩,
     ⟨(blockIndex 173), (blockIndex 285), mark173, mark285, template480, [
       (EN.Certificate.SharedKeys.v33686, maskMove748), (EN.Certificate.SharedKeys.v41291,
       maskMove1548)]⟩,
     ⟨(blockIndex 173), (blockIndex 286), mark173, mark286, template480, [
       (EN.Certificate.SharedKeys.v33676, maskMove748), (EN.Certificate.SharedKeys.v41266,
       maskMove1548)]⟩,
     ⟨(blockIndex 173), (blockIndex 287), mark173, mark287, template480, [
       (EN.Certificate.SharedKeys.v33701, maskMove748), (EN.Certificate.SharedKeys.v41297,
       maskMove1548)]⟩,
     ⟨(blockIndex 173), (blockIndex 288), mark173, mark288, template480, [
       (EN.Certificate.SharedKeys.v33700, maskMove748), (EN.Certificate.SharedKeys.v41292,
       maskMove1548)]⟩] (by checked_rfl)

end Representatives19616

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives19648


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0011

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0012

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0014

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0015

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 173), (blockIndex 289), mark173, mark289, template480, [
      (EN.Certificate.SharedKeys.v33703, maskMove748), (EN.Certificate.SharedKeys.v41295,
      maskMove1548)]⟩,
     ⟨(blockIndex 173), (blockIndex 290), mark173, mark290, template480, [
       (EN.Certificate.SharedKeys.v33697, maskMove748), (EN.Certificate.SharedKeys.v41293,
       maskMove1548)]⟩,
     ⟨(blockIndex 173), (blockIndex 291), mark173, mark291, template481, [
       (EN.Certificate.SharedKeys.v39630, maskMove750), (EN.Certificate.SharedKeys.v41805,
       maskMove1550)]⟩,
     ⟨(blockIndex 173), (blockIndex 292), mark173, mark292, template481, [
       (EN.Certificate.SharedKeys.v39639, maskMove750), (EN.Certificate.SharedKeys.v41808,
       maskMove1550)]⟩,
     ⟨(blockIndex 173), (blockIndex 293), mark173, mark293, template481, [
       (EN.Certificate.SharedKeys.v39634, maskMove750), (EN.Certificate.SharedKeys.v41810,
       maskMove1550)]⟩,
     ⟨(blockIndex 173), (blockIndex 294), mark173, mark294, template481, [
       (EN.Certificate.SharedKeys.v39637, maskMove750), (EN.Certificate.SharedKeys.v41771,
       maskMove1550)]⟩,
     ⟨(blockIndex 173), (blockIndex 295), mark173, mark295, template481, [
       (EN.Certificate.SharedKeys.v39619, maskMove750), (EN.Certificate.SharedKeys.v41798,
       maskMove1550)]⟩,
     ⟨(blockIndex 173), (blockIndex 296), mark173, mark296, template481, [
       (EN.Certificate.SharedKeys.v39631, maskMove750), (EN.Certificate.SharedKeys.v41807,
       maskMove1550)]⟩,
     ⟨(blockIndex 173), (blockIndex 297), mark173, mark297, template481, [
       (EN.Certificate.SharedKeys.v39607, maskMove750), (EN.Certificate.SharedKeys.v41735,
       maskMove1550)]⟩,
     ⟨(blockIndex 173), (blockIndex 298), mark173, mark298, template481, [
       (EN.Certificate.SharedKeys.v39640, maskMove750), (EN.Certificate.SharedKeys.v41809,
       maskMove1550)]⟩,
     ⟨(blockIndex 173), (blockIndex 299), mark173, mark299, template481, [
       (EN.Certificate.SharedKeys.v39636, maskMove750), (EN.Certificate.SharedKeys.v41748,
       maskMove1550)]⟩,
     ⟨(blockIndex 173), (blockIndex 300), mark173, mark300, template481, [
       (EN.Certificate.SharedKeys.v39638, maskMove750), (EN.Certificate.SharedKeys.v41790,
       maskMove1550)]⟩,
     ⟨(blockIndex 173), (blockIndex 301), mark173, mark301, template481, [
       (EN.Certificate.SharedKeys.v39633, maskMove750), (EN.Certificate.SharedKeys.v41760,
       maskMove1550)]⟩,
     ⟨(blockIndex 174), (blockIndex 174), mark174, mark174, template468, [
       (EN.Certificate.SharedKeys.v20311, maskMove634), (EN.Certificate.SharedKeys.v32402,
       maskMove1425)]⟩,
     ⟨(blockIndex 174), (blockIndex 175), mark174, mark175, template468, [
       (EN.Certificate.SharedKeys.v20305, maskMove634), (EN.Certificate.SharedKeys.v32405,
       maskMove1425)]⟩,
     ⟨(blockIndex 174), (blockIndex 176), mark174, mark176, template468, [
       (EN.Certificate.SharedKeys.v20281, maskMove634), (EN.Certificate.SharedKeys.v32374,
       maskMove1425)]⟩,
     ⟨(blockIndex 174), (blockIndex 177), mark174, mark177, template468, [
       (EN.Certificate.SharedKeys.v20294, maskMove634), (EN.Certificate.SharedKeys.v32397,
       maskMove1425)]⟩,
     ⟨(blockIndex 174), (blockIndex 178), mark174, mark178, template468, [
       (EN.Certificate.SharedKeys.v20301, maskMove635), (EN.Certificate.SharedKeys.v32383,
       maskMove1426)]⟩,
     ⟨(blockIndex 174), (blockIndex 179), mark174, mark179, template468, [
       (EN.Certificate.SharedKeys.v20312, maskMove634), (EN.Certificate.SharedKeys.v32403,
       maskMove1425)]⟩,
     ⟨(blockIndex 174), (blockIndex 180), mark174, mark180, template468, [
       (EN.Certificate.SharedKeys.v20309, maskMove635), (EN.Certificate.SharedKeys.v32404,
       maskMove1426)]⟩,
     ⟨(blockIndex 174), (blockIndex 181), mark174, mark181, template469, [
       (EN.Certificate.SharedKeys.v28793, maskMove636), (EN.Certificate.SharedKeys.v38558,
       maskMove1427)]⟩,
     ⟨(blockIndex 174), (blockIndex 182), mark174, mark182, template469, [
       (EN.Certificate.SharedKeys.v28835, maskMove636), (EN.Certificate.SharedKeys.v38582,
       maskMove1427)]⟩,
     ⟨(blockIndex 174), (blockIndex 183), mark174, mark183, template469, [
       (EN.Certificate.SharedKeys.v28823, maskMove636), (EN.Certificate.SharedKeys.v38587,
       maskMove1427)]⟩,
     ⟨(blockIndex 174), (blockIndex 184), mark174, mark184, template469, [
       (EN.Certificate.SharedKeys.v28837, maskMove636), (EN.Certificate.SharedKeys.v38585,
       maskMove1427)]⟩,
     ⟨(blockIndex 174), (blockIndex 185), mark174, mark185, template469, [
       (EN.Certificate.SharedKeys.v28783, maskMove636), (EN.Certificate.SharedKeys.v38537,
       maskMove1427)]⟩,
     ⟨(blockIndex 174), (blockIndex 186), mark174, mark186, template469, [
       (EN.Certificate.SharedKeys.v28810, maskMove636), (EN.Certificate.SharedKeys.v38575,
       maskMove1427)]⟩,
     ⟨(blockIndex 174), (blockIndex 187), mark174, mark187, template469, [
       (EN.Certificate.SharedKeys.v28802, maskMove636), (EN.Certificate.SharedKeys.v38548,
       maskMove1427)]⟩,
     ⟨(blockIndex 174), (blockIndex 188), mark174, mark188, template469, [
       (EN.Certificate.SharedKeys.v28836, maskMove636), (EN.Certificate.SharedKeys.v38583,
       maskMove1427)]⟩,
     ⟨(blockIndex 174), (blockIndex 189), mark174, mark189, template469, [
       (EN.Certificate.SharedKeys.v28828, maskMove636), (EN.Certificate.SharedKeys.v38584,
       maskMove1427)]⟩,
     ⟨(blockIndex 174), (blockIndex 190), mark174, mark190, template470, [
       (EN.Certificate.SharedKeys.v21109, maskMove643), (EN.Certificate.SharedKeys.v33355,
       maskMove1435)]⟩,
     ⟨(blockIndex 174), (blockIndex 192), mark174, mark192, template470, [
       (EN.Certificate.SharedKeys.v21112, maskMove644), (EN.Certificate.SharedKeys.v33359,
       maskMove1436)]⟩,
     ⟨(blockIndex 174), (blockIndex 193), mark174, mark193, template470, [
       (EN.Certificate.SharedKeys.v21101, maskMove644), (EN.Certificate.SharedKeys.v33338,
       maskMove1436)]⟩] (by checked_rfl)

end Representatives19648

namespace Representatives19680


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0011

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0014

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 174), (blockIndex 194), mark174, mark194, template470, [
      (EN.Certificate.SharedKeys.v21111, maskMove644), (EN.Certificate.SharedKeys.v33356,
      maskMove1436)]⟩,
     ⟨(blockIndex 174), (blockIndex 195), mark174, mark195, template470, [
       (EN.Certificate.SharedKeys.v21108, maskMove644), (EN.Certificate.SharedKeys.v33354,
       maskMove1436)]⟩,
     ⟨(blockIndex 174), (blockIndex 196), mark174, mark196, template470, [
       (EN.Certificate.SharedKeys.v21107, maskMove644), (EN.Certificate.SharedKeys.v33344,
       maskMove1436)]⟩,
     ⟨(blockIndex 174), (blockIndex 197), mark174, mark197, template470, [
       (EN.Certificate.SharedKeys.v21114, maskMove644), (EN.Certificate.SharedKeys.v33358,
       maskMove1436)]⟩,
     ⟨(blockIndex 174), (blockIndex 198), mark174, mark198, template471, [
       (EN.Certificate.SharedKeys.v31421, maskMove645), (EN.Certificate.SharedKeys.v39205,
       maskMove1437)]⟩,
     ⟨(blockIndex 174), (blockIndex 199), mark174, mark199, template471, [
       (EN.Certificate.SharedKeys.v31445, maskMove645), (EN.Certificate.SharedKeys.v39239,
       maskMove1437)]⟩,
     ⟨(blockIndex 174), (blockIndex 200), mark174, mark200, template471, [
       (EN.Certificate.SharedKeys.v31448, maskMove645), (EN.Certificate.SharedKeys.v39244,
       maskMove1437)]⟩,
     ⟨(blockIndex 174), (blockIndex 201), mark174, mark201, template471, [
       (EN.Certificate.SharedKeys.v31451, maskMove645), (EN.Certificate.SharedKeys.v39242,
       maskMove1437)]⟩,
     ⟨(blockIndex 174), (blockIndex 202), mark174, mark202, template471, [
       (EN.Certificate.SharedKeys.v31411, maskMove645), (EN.Certificate.SharedKeys.v39194,
       maskMove1437)]⟩,
     ⟨(blockIndex 174), (blockIndex 203), mark174, mark203, template471, [
       (EN.Certificate.SharedKeys.v31438, maskMove645), (EN.Certificate.SharedKeys.v39224,
       maskMove1437)]⟩,
     ⟨(blockIndex 174), (blockIndex 204), mark174, mark204, template471, [
       (EN.Certificate.SharedKeys.v31447, maskMove645), (EN.Certificate.SharedKeys.v39240,
       maskMove1437)]⟩,
     ⟨(blockIndex 174), (blockIndex 205), mark174, mark205, template471, [
       (EN.Certificate.SharedKeys.v31446, maskMove645), (EN.Certificate.SharedKeys.v39232,
       maskMove1437)]⟩,
     ⟨(blockIndex 174), (blockIndex 206), mark174, mark206, template471, [
       (EN.Certificate.SharedKeys.v31449, maskMove645), (EN.Certificate.SharedKeys.v39241,
       maskMove1437)]⟩,
     ⟨(blockIndex 174), (blockIndex 207), mark174, mark207, template472, [
       (EN.Certificate.SharedKeys.v21199, maskMove660), (EN.Certificate.SharedKeys.v33620,
       maskMove1456)]⟩,
     ⟨(blockIndex 174), (blockIndex 208), mark174, mark208, template472, [
       (EN.Certificate.SharedKeys.v21216, maskMove660), (EN.Certificate.SharedKeys.v33641,
       maskMove1456)]⟩,
     ⟨(blockIndex 174), (blockIndex 209), mark174, mark209, template472, [
       (EN.Certificate.SharedKeys.v21219, maskMove660), (EN.Certificate.SharedKeys.v33645,
       maskMove1456)]⟩,
     ⟨(blockIndex 174), (blockIndex 210), mark174, mark210, template472, [
       (EN.Certificate.SharedKeys.v21191, maskMove660), (EN.Certificate.SharedKeys.v33590,
       maskMove1456)]⟩,
     ⟨(blockIndex 174), (blockIndex 211), mark174, mark211, template472, [
       (EN.Certificate.SharedKeys.v21212, maskMove660), (EN.Certificate.SharedKeys.v33628,
       maskMove1456)]⟩,
     ⟨(blockIndex 174), (blockIndex 212), mark174, mark212, template472, [
       (EN.Certificate.SharedKeys.v21200, maskMove661), (EN.Certificate.SharedKeys.v33601,
       maskMove1456)]⟩,
     ⟨(blockIndex 174), (blockIndex 213), mark174, mark213, template472, [
       (EN.Certificate.SharedKeys.v21218, maskMove660), (EN.Certificate.SharedKeys.v33642,
       maskMove1456)]⟩,
     ⟨(blockIndex 174), (blockIndex 214), mark174, mark214, template472, [
       (EN.Certificate.SharedKeys.v21217, maskMove660), (EN.Certificate.SharedKeys.v33635,
       maskMove1456)]⟩,
     ⟨(blockIndex 174), (blockIndex 215), mark174, mark215, template472, [
       (EN.Certificate.SharedKeys.v21220, maskMove660), (EN.Certificate.SharedKeys.v33643,
       maskMove1456)]⟩,
     ⟨(blockIndex 174), (blockIndex 216), mark174, mark216, template473, [
       (EN.Certificate.SharedKeys.v31554, maskMove663), (EN.Certificate.SharedKeys.v39374,
       maskMove1459)]⟩,
     ⟨(blockIndex 174), (blockIndex 217), mark174, mark217, template473, [
       (EN.Certificate.SharedKeys.v31574, maskMove663), (EN.Certificate.SharedKeys.v39408,
       maskMove1459)]⟩,
     ⟨(blockIndex 174), (blockIndex 218), mark174, mark218, template473, [
       (EN.Certificate.SharedKeys.v31577, maskMove663), (EN.Certificate.SharedKeys.v39413,
       maskMove1459)]⟩,
     ⟨(blockIndex 174), (blockIndex 219), mark174, mark219, template473, [
       (EN.Certificate.SharedKeys.v31580, maskMove663), (EN.Certificate.SharedKeys.v39411,
       maskMove1459)]⟩,
     ⟨(blockIndex 174), (blockIndex 220), mark174, mark220, template473, [
       (EN.Certificate.SharedKeys.v31545, maskMove663), (EN.Certificate.SharedKeys.v39351,
       maskMove1459)]⟩,
     ⟨(blockIndex 174), (blockIndex 221), mark174, mark221, template473, [
       (EN.Certificate.SharedKeys.v31569, maskMove663), (EN.Certificate.SharedKeys.v39393,
       maskMove1459)]⟩,
     ⟨(blockIndex 174), (blockIndex 222), mark174, mark222, template473, [
       (EN.Certificate.SharedKeys.v31555, maskMove664), (EN.Certificate.SharedKeys.v39363,
       maskMove1459)]⟩,
     ⟨(blockIndex 174), (blockIndex 223), mark174, mark223, template473, [
       (EN.Certificate.SharedKeys.v31576, maskMove663), (EN.Certificate.SharedKeys.v39409,
       maskMove1459)]⟩,
     ⟨(blockIndex 174), (blockIndex 224), mark174, mark224, template473, [
       (EN.Certificate.SharedKeys.v31575, maskMove663), (EN.Certificate.SharedKeys.v39401,
       maskMove1459)]⟩,
     ⟨(blockIndex 174), (blockIndex 225), mark174, mark225, template473, [
       (EN.Certificate.SharedKeys.v31578, maskMove663), (EN.Certificate.SharedKeys.v39410,
       maskMove1459)]⟩] (by checked_rfl)

end Representatives19680

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives19712


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0011

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0014

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 174), (blockIndex 226), mark174, mark226, template474, [
      (EN.Certificate.SharedKeys.v29126, maskMove687), (EN.Certificate.SharedKeys.v40969,
      maskMove1488)]⟩,
     ⟨(blockIndex 174), (blockIndex 227), mark174, mark227, template474, [
       (EN.Certificate.SharedKeys.v29136, maskMove687), (EN.Certificate.SharedKeys.v40990,
       maskMove1488)]⟩,
     ⟨(blockIndex 174), (blockIndex 228), mark174, mark228, template474, [
       (EN.Certificate.SharedKeys.v29091, maskMove687), (EN.Certificate.SharedKeys.v40985,
       maskMove1489)]⟩,
     ⟨(blockIndex 174), (blockIndex 229), mark174, mark229, template474, [
       (EN.Certificate.SharedKeys.v29121, maskMove687), (EN.Certificate.SharedKeys.v40960,
       maskMove1488)]⟩,
     ⟨(blockIndex 174), (blockIndex 230), mark174, mark230, template474, [
       (EN.Certificate.SharedKeys.v29115, maskMove687), (EN.Certificate.SharedKeys.v40970,
       maskMove1489)]⟩,
     ⟨(blockIndex 174), (blockIndex 231), mark174, mark231, template474, [
       (EN.Certificate.SharedKeys.v29133, maskMove687), (EN.Certificate.SharedKeys.v40991,
       maskMove1489)]⟩,
     ⟨(blockIndex 174), (blockIndex 232), mark174, mark232, template474, [
       (EN.Certificate.SharedKeys.v29135, maskMove687), (EN.Certificate.SharedKeys.v40984,
       maskMove1488)]⟩,
     ⟨(blockIndex 174), (blockIndex 233), mark174, mark233, template474, [
       (EN.Certificate.SharedKeys.v29100, maskMove687), (EN.Certificate.SharedKeys.v40979,
       maskMove1488)]⟩,
     ⟨(blockIndex 174), (blockIndex 234), mark174, mark234, template475, [
       (EN.Certificate.SharedKeys.v37258, maskMove690), (EN.Certificate.SharedKeys.v41566,
       maskMove1492)]⟩,
     ⟨(blockIndex 174), (blockIndex 235), mark174, mark235, template475, [
       (EN.Certificate.SharedKeys.v37310, maskMove690), (EN.Certificate.SharedKeys.v41582,
       maskMove1493)]⟩,
     ⟨(blockIndex 174), (blockIndex 236), mark174, mark236, template475, [
       (EN.Certificate.SharedKeys.v37292, maskMove690), (EN.Certificate.SharedKeys.v41584,
       maskMove1492)]⟩,
     ⟨(blockIndex 174), (blockIndex 237), mark174, mark237, template475, [
       (EN.Certificate.SharedKeys.v37307, maskMove690), (EN.Certificate.SharedKeys.v41564,
       maskMove1493)]⟩,
     ⟨(blockIndex 174), (blockIndex 238), mark174, mark238, template475, [
       (EN.Certificate.SharedKeys.v37277, maskMove690), (EN.Certificate.SharedKeys.v41556,
       maskMove1492)]⟩,
     ⟨(blockIndex 174), (blockIndex 239), mark174, mark239, template475, [
       (EN.Certificate.SharedKeys.v37268, maskMove690), (EN.Certificate.SharedKeys.v41574,
       maskMove1492)]⟩,
     ⟨(blockIndex 174), (blockIndex 240), mark174, mark240, template475, [
       (EN.Certificate.SharedKeys.v37312, maskMove690), (EN.Certificate.SharedKeys.v41583,
       maskMove1493)]⟩,
     ⟨(blockIndex 174), (blockIndex 241), mark174, mark241, template475, [
       (EN.Certificate.SharedKeys.v37311, maskMove690), (EN.Certificate.SharedKeys.v41578,
       maskMove1493)]⟩,
     ⟨(blockIndex 174), (blockIndex 242), mark174, mark242, template475, [
       (EN.Certificate.SharedKeys.v37298, maskMove690), (EN.Certificate.SharedKeys.v41554,
       maskMove1493)]⟩,
     ⟨(blockIndex 174), (blockIndex 243), mark174, mark243, template476, [
       (EN.Certificate.SharedKeys.v29839, maskMove698), (EN.Certificate.SharedKeys.v41023,
       maskMove1503)]⟩,
     ⟨(blockIndex 174), (blockIndex 244), mark174, mark244, template476, [
       (EN.Certificate.SharedKeys.v29856, maskMove699), (EN.Certificate.SharedKeys.v41067,
       maskMove1503)]⟩,
     ⟨(blockIndex 174), (blockIndex 245), mark174, mark245, template476, [
       (EN.Certificate.SharedKeys.v29850, maskMove698), (EN.Certificate.SharedKeys.v41062,
       maskMove1503)]⟩,
     ⟨(blockIndex 174), (blockIndex 246), mark174, mark246, template476, [
       (EN.Certificate.SharedKeys.v29829, maskMove699), (EN.Certificate.SharedKeys.v41013,
       maskMove1503)]⟩,
     ⟨(blockIndex 174), (blockIndex 247), mark174, mark247, template476, [
       (EN.Certificate.SharedKeys.v29830, maskMove698), (EN.Certificate.SharedKeys.v41032,
       maskMove1503)]⟩,
     ⟨(blockIndex 174), (blockIndex 248), mark174, mark248, template476, [
       (EN.Certificate.SharedKeys.v29838, maskMove699), (EN.Certificate.SharedKeys.v41002,
       maskMove1503)]⟩,
     ⟨(blockIndex 174), (blockIndex 249), mark174, mark249, template476, [
       (EN.Certificate.SharedKeys.v29855, maskMove699), (EN.Certificate.SharedKeys.v41068,
       maskMove1503)]⟩,
     ⟨(blockIndex 174), (blockIndex 250), mark174, mark250, template476, [
       (EN.Certificate.SharedKeys.v29857, maskMove699), (EN.Certificate.SharedKeys.v41053,
       maskMove1503)]⟩,
     ⟨(blockIndex 174), (blockIndex 251), mark174, mark251, template476, [
       (EN.Certificate.SharedKeys.v29849, maskMove699), (EN.Certificate.SharedKeys.v41047,
       maskMove1503)]⟩,
     ⟨(blockIndex 174), (blockIndex 252), mark174, mark252, template477, [
       (EN.Certificate.SharedKeys.v37403, maskMove701), (EN.Certificate.SharedKeys.v41615,
       maskMove1506)]⟩,
     ⟨(blockIndex 174), (blockIndex 253), mark174, mark253, template477, [
       (EN.Certificate.SharedKeys.v37436, maskMove701), (EN.Certificate.SharedKeys.v41631,
       maskMove1507)]⟩,
     ⟨(blockIndex 174), (blockIndex 254), mark174, mark254, template477, [
       (EN.Certificate.SharedKeys.v37426, maskMove701), (EN.Certificate.SharedKeys.v41633,
       maskMove1506)]⟩,
     ⟨(blockIndex 174), (blockIndex 255), mark174, mark255, template477, [
       (EN.Certificate.SharedKeys.v37434, maskMove701), (EN.Certificate.SharedKeys.v41613,
       maskMove1507)]⟩,
     ⟨(blockIndex 174), (blockIndex 256), mark174, mark256, template477, [
       (EN.Certificate.SharedKeys.v37414, maskMove702), (EN.Certificate.SharedKeys.v41605,
       maskMove1506)]⟩,
     ⟨(blockIndex 174), (blockIndex 257), mark174, mark257, template477, [
       (EN.Certificate.SharedKeys.v37413, maskMove701), (EN.Certificate.SharedKeys.v41623,
       maskMove1506)]⟩] (by checked_rfl)

end Representatives19712

namespace Representatives19744


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0011

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0012

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0014

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0015

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 174), (blockIndex 258), mark174, mark258, template477, [
      (EN.Certificate.SharedKeys.v37404, maskMove702), (EN.Certificate.SharedKeys.v41593,
      maskMove1507)]⟩,
     ⟨(blockIndex 174), (blockIndex 259), mark174, mark259, template477, [
       (EN.Certificate.SharedKeys.v37438, maskMove701), (EN.Certificate.SharedKeys.v41632,
       maskMove1507)]⟩,
     ⟨(blockIndex 174), (blockIndex 260), mark174, mark260, template477, [
       (EN.Certificate.SharedKeys.v37437, maskMove701), (EN.Certificate.SharedKeys.v41627,
       maskMove1507)]⟩,
     ⟨(blockIndex 174), (blockIndex 261), mark174, mark261, template477, [
       (EN.Certificate.SharedKeys.v37427, maskMove702), (EN.Certificate.SharedKeys.v41603,
       maskMove1507)]⟩,
     ⟨(blockIndex 174), (blockIndex 262), mark174, mark262, template478, [
       (EN.Certificate.SharedKeys.v33402, maskMove734), (EN.Certificate.SharedKeys.v41205,
       maskMove1533)]⟩,
     ⟨(blockIndex 174), (blockIndex 263), mark174, mark263, template478, [
       (EN.Certificate.SharedKeys.v33437, maskMove734), (EN.Certificate.SharedKeys.v41254,
       maskMove1533)]⟩,
     ⟨(blockIndex 174), (blockIndex 264), mark174, mark264, template478, [
       (EN.Certificate.SharedKeys.v33423, maskMove734), (EN.Certificate.SharedKeys.v41256,
       maskMove1533)]⟩,
     ⟨(blockIndex 174), (blockIndex 265), mark174, mark265, template478, [
       (EN.Certificate.SharedKeys.v33383, maskMove734), (EN.Certificate.SharedKeys.v41194,
       maskMove1533)]⟩,
     ⟨(blockIndex 174), (blockIndex 266), mark174, mark266, template478, [
       (EN.Certificate.SharedKeys.v33393, maskMove734), (EN.Certificate.SharedKeys.v41224,
       maskMove1533)]⟩,
     ⟨(blockIndex 174), (blockIndex 267), mark174, mark267, template478, [
       (EN.Certificate.SharedKeys.v33435, maskMove734), (EN.Certificate.SharedKeys.v41255,
       maskMove1533)]⟩,
     ⟨(blockIndex 174), (blockIndex 268), mark174, mark268, template478, [
       (EN.Certificate.SharedKeys.v33432, maskMove734), (EN.Certificate.SharedKeys.v41232,
       maskMove1533)]⟩,
     ⟨(blockIndex 174), (blockIndex 269), mark174, mark269, template478, [
       (EN.Certificate.SharedKeys.v33438, maskMove734), (EN.Certificate.SharedKeys.v41250,
       maskMove1533)]⟩,
     ⟨(blockIndex 174), (blockIndex 270), mark174, mark270, template478, [
       (EN.Certificate.SharedKeys.v33417, maskMove734), (EN.Certificate.SharedKeys.v41239,
       maskMove1533)]⟩,
     ⟨(blockIndex 174), (blockIndex 271), mark174, mark271, template479, [
       (EN.Certificate.SharedKeys.v39457, maskMove737), (EN.Certificate.SharedKeys.v41703,
       maskMove1536)]⟩,
     ⟨(blockIndex 174), (blockIndex 272), mark174, mark272, template479, [
       (EN.Certificate.SharedKeys.v39511, maskMove737), (EN.Certificate.SharedKeys.v41718,
       maskMove1536)]⟩,
     ⟨(blockIndex 174), (blockIndex 273), mark174, mark273, template479, [
       (EN.Certificate.SharedKeys.v39491, maskMove737), (EN.Certificate.SharedKeys.v41720,
       maskMove1536)]⟩,
     ⟨(blockIndex 174), (blockIndex 274), mark174, mark274, template479, [
       (EN.Certificate.SharedKeys.v39506, maskMove737), (EN.Certificate.SharedKeys.v41669,
       maskMove1536)]⟩,
     ⟨(blockIndex 174), (blockIndex 275), mark174, mark275, template479, [
       (EN.Certificate.SharedKeys.v39446, maskMove737), (EN.Certificate.SharedKeys.v41696,
       maskMove1536)]⟩,
     ⟨(blockIndex 174), (blockIndex 276), mark174, mark276, template479, [
       (EN.Certificate.SharedKeys.v39467, maskMove737), (EN.Certificate.SharedKeys.v41714,
       maskMove1536)]⟩,
     ⟨(blockIndex 174), (blockIndex 277), mark174, mark277, template479, [
       (EN.Certificate.SharedKeys.v39512, maskMove737), (EN.Certificate.SharedKeys.v41719,
       maskMove1536)]⟩,
     ⟨(blockIndex 174), (blockIndex 278), mark174, mark278, template479, [
       (EN.Certificate.SharedKeys.v39502, maskMove737), (EN.Certificate.SharedKeys.v41646,
       maskMove1536)]⟩,
     ⟨(blockIndex 174), (blockIndex 279), mark174, mark279, template479, [
       (EN.Certificate.SharedKeys.v39509, maskMove737), (EN.Certificate.SharedKeys.v41688,
       maskMove1536)]⟩,
     ⟨(blockIndex 174), (blockIndex 280), mark174, mark280, template479, [
       (EN.Certificate.SharedKeys.v39484, maskMove737), (EN.Certificate.SharedKeys.v41658,
       maskMove1536)]⟩,
     ⟨(blockIndex 174), (blockIndex 281), mark174, mark281, template480, [
       (EN.Certificate.SharedKeys.v33702, maskMove748), (EN.Certificate.SharedKeys.v41296,
       maskMove1548)]⟩,
     ⟨(blockIndex 174), (blockIndex 282), mark174, mark282, template480, [
       (EN.Certificate.SharedKeys.v33737, maskMove748), (EN.Certificate.SharedKeys.v41345,
       maskMove1548)]⟩,
     ⟨(blockIndex 174), (blockIndex 283), mark174, mark283, template480, [
       (EN.Certificate.SharedKeys.v33723, maskMove748), (EN.Certificate.SharedKeys.v41347,
       maskMove1548)]⟩,
     ⟨(blockIndex 174), (blockIndex 284), mark174, mark284, template480, [
       (EN.Certificate.SharedKeys.v33672, maskMove748), (EN.Certificate.SharedKeys.v41285,
       maskMove1548)]⟩,
     ⟨(blockIndex 174), (blockIndex 285), mark174, mark285, template480, [
       (EN.Certificate.SharedKeys.v33693, maskMove748), (EN.Certificate.SharedKeys.v41315,
       maskMove1548)]⟩,
     ⟨(blockIndex 174), (blockIndex 286), mark174, mark286, template480, [
       (EN.Certificate.SharedKeys.v33683, maskMove748), (EN.Certificate.SharedKeys.v41273,
       maskMove1548)]⟩,
     ⟨(blockIndex 174), (blockIndex 287), mark174, mark287, template480, [
       (EN.Certificate.SharedKeys.v33735, maskMove748), (EN.Certificate.SharedKeys.v41346,
       maskMove1548)]⟩,
     ⟨(blockIndex 174), (blockIndex 288), mark174, mark288, template480, [
       (EN.Certificate.SharedKeys.v33732, maskMove748), (EN.Certificate.SharedKeys.v41323,
       maskMove1548)]⟩,
     ⟨(blockIndex 174), (blockIndex 289), mark174, mark289, template480, [
       (EN.Certificate.SharedKeys.v33738, maskMove748), (EN.Certificate.SharedKeys.v41341,
       maskMove1548)]⟩] (by checked_rfl)

end Representatives19744

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives19776


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0011

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0012

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0014

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0015

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 174), (blockIndex 290), mark174, mark290, template480, [
      (EN.Certificate.SharedKeys.v33717, maskMove748), (EN.Certificate.SharedKeys.v41330,
      maskMove1548)]⟩,
     ⟨(blockIndex 174), (blockIndex 291), mark174, mark291, template481, [
       (EN.Certificate.SharedKeys.v39639, maskMove750), (EN.Certificate.SharedKeys.v41808,
       maskMove1550)]⟩,
     ⟨(blockIndex 174), (blockIndex 292), mark174, mark292, template481, [
       (EN.Certificate.SharedKeys.v39693, maskMove750), (EN.Certificate.SharedKeys.v41823,
       maskMove1550)]⟩,
     ⟨(blockIndex 174), (blockIndex 293), mark174, mark293, template481, [
       (EN.Certificate.SharedKeys.v39673, maskMove750), (EN.Certificate.SharedKeys.v41825,
       maskMove1550)]⟩,
     ⟨(blockIndex 174), (blockIndex 294), mark174, mark294, template481, [
       (EN.Certificate.SharedKeys.v39688, maskMove750), (EN.Certificate.SharedKeys.v41774,
       maskMove1550)]⟩,
     ⟨(blockIndex 174), (blockIndex 295), mark174, mark295, template481, [
       (EN.Certificate.SharedKeys.v39628, maskMove750), (EN.Certificate.SharedKeys.v41801,
       maskMove1550)]⟩,
     ⟨(blockIndex 174), (blockIndex 296), mark174, mark296, template481, [
       (EN.Certificate.SharedKeys.v39649, maskMove750), (EN.Certificate.SharedKeys.v41819,
       maskMove1550)]⟩,
     ⟨(blockIndex 174), (blockIndex 297), mark174, mark297, template481, [
       (EN.Certificate.SharedKeys.v39616, maskMove750), (EN.Certificate.SharedKeys.v41738,
       maskMove1550)]⟩,
     ⟨(blockIndex 174), (blockIndex 298), mark174, mark298, template481, [
       (EN.Certificate.SharedKeys.v39694, maskMove750), (EN.Certificate.SharedKeys.v41824,
       maskMove1550)]⟩,
     ⟨(blockIndex 174), (blockIndex 299), mark174, mark299, template481, [
       (EN.Certificate.SharedKeys.v39684, maskMove750), (EN.Certificate.SharedKeys.v41751,
       maskMove1550)]⟩,
     ⟨(blockIndex 174), (blockIndex 300), mark174, mark300, template481, [
       (EN.Certificate.SharedKeys.v39691, maskMove750), (EN.Certificate.SharedKeys.v41793,
       maskMove1550)]⟩,
     ⟨(blockIndex 174), (blockIndex 301), mark174, mark301, template481, [
       (EN.Certificate.SharedKeys.v39666, maskMove750), (EN.Certificate.SharedKeys.v41763,
       maskMove1550)]⟩,
     ⟨(blockIndex 175), (blockIndex 175), mark175, mark175, template468, [
       (EN.Certificate.SharedKeys.v20303, maskMove634), (EN.Certificate.SharedKeys.v32415,
       maskMove1425)]⟩,
     ⟨(blockIndex 175), (blockIndex 176), mark175, mark176, template468, [
       (EN.Certificate.SharedKeys.v20279, maskMove634), (EN.Certificate.SharedKeys.v32377,
       maskMove1425)]⟩,
     ⟨(blockIndex 175), (blockIndex 177), mark175, mark177, template468, [
       (EN.Certificate.SharedKeys.v20292, maskMove634), (EN.Certificate.SharedKeys.v32400,
       maskMove1425)]⟩,
     ⟨(blockIndex 175), (blockIndex 178), mark175, mark178, template468, [
       (EN.Certificate.SharedKeys.v20298, maskMove635), (EN.Certificate.SharedKeys.v32387,
       maskMove1426)]⟩,
     ⟨(blockIndex 175), (blockIndex 179), mark175, mark179, template468, [
       (EN.Certificate.SharedKeys.v20306, maskMove634), (EN.Certificate.SharedKeys.v32409,
       maskMove1425)]⟩,
     ⟨(blockIndex 175), (blockIndex 180), mark175, mark180, template468, [
       (EN.Certificate.SharedKeys.v20304, maskMove635), (EN.Certificate.SharedKeys.v32413,
       maskMove1426)]⟩,
     ⟨(blockIndex 175), (blockIndex 181), mark175, mark181, template469, [
       (EN.Certificate.SharedKeys.v28790, maskMove636), (EN.Certificate.SharedKeys.v38563,
       maskMove1427)]⟩,
     ⟨(blockIndex 175), (blockIndex 182), mark175, mark182, template469, [
       (EN.Certificate.SharedKeys.v28823, maskMove636), (EN.Certificate.SharedKeys.v38587,
       maskMove1427)]⟩,
     ⟨(blockIndex 175), (blockIndex 183), mark175, mark183, template469, [
       (EN.Certificate.SharedKeys.v28820, maskMove636), (EN.Certificate.SharedKeys.v38607,
       maskMove1427)]⟩,
     ⟨(blockIndex 175), (blockIndex 184), mark175, mark184, template469, [
       (EN.Certificate.SharedKeys.v28825, maskMove636), (EN.Certificate.SharedKeys.v38602,
       maskMove1427)]⟩,
     ⟨(blockIndex 175), (blockIndex 185), mark175, mark185, template469, [
       (EN.Certificate.SharedKeys.v28780, maskMove636), (EN.Certificate.SharedKeys.v38542,
       maskMove1427)]⟩,
     ⟨(blockIndex 175), (blockIndex 186), mark175, mark186, template469, [
       (EN.Certificate.SharedKeys.v28807, maskMove636), (EN.Certificate.SharedKeys.v38580,
       maskMove1427)]⟩,
     ⟨(blockIndex 175), (blockIndex 187), mark175, mark187, template469, [
       (EN.Certificate.SharedKeys.v28799, maskMove636), (EN.Certificate.SharedKeys.v38553,
       maskMove1427)]⟩,
     ⟨(blockIndex 175), (blockIndex 188), mark175, mark188, template469, [
       (EN.Certificate.SharedKeys.v28824, maskMove636), (EN.Certificate.SharedKeys.v38593,
       maskMove1427)]⟩,
     ⟨(blockIndex 175), (blockIndex 189), mark175, mark189, template469, [
       (EN.Certificate.SharedKeys.v28821, maskMove636), (EN.Certificate.SharedKeys.v38598,
       maskMove1427)]⟩,
     ⟨(blockIndex 175), (blockIndex 192), mark175, mark192, template470, [
       (EN.Certificate.SharedKeys.v21127, maskMove643), (EN.Certificate.SharedKeys.v33371,
       maskMove1435)]⟩,
     ⟨(blockIndex 175), (blockIndex 193), mark175, mark193, template470, [
       (EN.Certificate.SharedKeys.v21104, maskMove643), (EN.Certificate.SharedKeys.v33341,
       maskMove1435)]⟩,
     ⟨(blockIndex 175), (blockIndex 194), mark175, mark194, template470, [
       (EN.Certificate.SharedKeys.v21124, maskMove643), (EN.Certificate.SharedKeys.v33365,
       maskMove1435)]⟩,
     ⟨(blockIndex 175), (blockIndex 195), mark175, mark195, template470, [
       (EN.Certificate.SharedKeys.v21124, maskMove644), (EN.Certificate.SharedKeys.v33365,
       maskMove1436)]⟩,
     ⟨(blockIndex 175), (blockIndex 196), mark175, mark196, template470, [
       (EN.Certificate.SharedKeys.v21119, maskMove644), (EN.Certificate.SharedKeys.v33351,
       maskMove1436)]⟩] (by checked_rfl)

end Representatives19776

namespace Representatives19808


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0011

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0014

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 175), (blockIndex 197), mark175, mark197, template470, [
      (EN.Certificate.SharedKeys.v21128, maskMove643), (EN.Certificate.SharedKeys.v33369,
      maskMove1435)]⟩,
     ⟨(blockIndex 175), (blockIndex 198), mark175, mark198, template471, [
       (EN.Certificate.SharedKeys.v31424, maskMove645), (EN.Certificate.SharedKeys.v39210,
       maskMove1437)]⟩,
     ⟨(blockIndex 175), (blockIndex 199), mark175, mark199, template471, [
       (EN.Certificate.SharedKeys.v31448, maskMove645), (EN.Certificate.SharedKeys.v39244,
       maskMove1437)]⟩,
     ⟨(blockIndex 175), (blockIndex 200), mark175, mark200, template471, [
       (EN.Certificate.SharedKeys.v31463, maskMove645), (EN.Certificate.SharedKeys.v39264,
       maskMove1437)]⟩,
     ⟨(blockIndex 175), (blockIndex 201), mark175, mark201, template471, [
       (EN.Certificate.SharedKeys.v31466, maskMove645), (EN.Certificate.SharedKeys.v39259,
       maskMove1437)]⟩,
     ⟨(blockIndex 175), (blockIndex 202), mark175, mark202, template471, [
       (EN.Certificate.SharedKeys.v31414, maskMove645), (EN.Certificate.SharedKeys.v39199,
       maskMove1437)]⟩,
     ⟨(blockIndex 175), (blockIndex 203), mark175, mark203, template471, [
       (EN.Certificate.SharedKeys.v31441, maskMove645), (EN.Certificate.SharedKeys.v39229,
       maskMove1437)]⟩,
     ⟨(blockIndex 175), (blockIndex 204), mark175, mark204, template471, [
       (EN.Certificate.SharedKeys.v31459, maskMove645), (EN.Certificate.SharedKeys.v39250,
       maskMove1437)]⟩,
     ⟨(blockIndex 175), (blockIndex 205), mark175, mark205, template471, [
       (EN.Certificate.SharedKeys.v31454, maskMove645), (EN.Certificate.SharedKeys.v39237,
       maskMove1437)]⟩,
     ⟨(blockIndex 175), (blockIndex 206), mark175, mark206, template471, [
       (EN.Certificate.SharedKeys.v31464, maskMove645), (EN.Certificate.SharedKeys.v39255,
       maskMove1437)]⟩,
     ⟨(blockIndex 175), (blockIndex 207), mark175, mark207, template472, [
       (EN.Certificate.SharedKeys.v21202, maskMove660), (EN.Certificate.SharedKeys.v33624,
       maskMove1456)]⟩,
     ⟨(blockIndex 175), (blockIndex 208), mark175, mark208, template472, [
       (EN.Certificate.SharedKeys.v21219, maskMove660), (EN.Certificate.SharedKeys.v33645,
       maskMove1456)]⟩,
     ⟨(blockIndex 175), (blockIndex 209), mark175, mark209, template472, [
       (EN.Certificate.SharedKeys.v21225, maskMove660), (EN.Certificate.SharedKeys.v33659,
       maskMove1456)]⟩,
     ⟨(blockIndex 175), (blockIndex 210), mark175, mark210, template472, [
       (EN.Certificate.SharedKeys.v21193, maskMove660), (EN.Certificate.SharedKeys.v33594,
       maskMove1456)]⟩,
     ⟨(blockIndex 175), (blockIndex 211), mark175, mark211, template472, [
       (EN.Certificate.SharedKeys.v21214, maskMove660), (EN.Certificate.SharedKeys.v33632,
       maskMove1456)]⟩,
     ⟨(blockIndex 175), (blockIndex 212), mark175, mark212, template472, [
       (EN.Certificate.SharedKeys.v21203, maskMove661), (EN.Certificate.SharedKeys.v33605,
       maskMove1456)]⟩,
     ⟨(blockIndex 175), (blockIndex 213), mark175, mark213, template472, [
       (EN.Certificate.SharedKeys.v21223, maskMove660), (EN.Certificate.SharedKeys.v33650,
       maskMove1456)]⟩,
     ⟨(blockIndex 175), (blockIndex 214), mark175, mark214, template472, [
       (EN.Certificate.SharedKeys.v21220, maskMove661), (EN.Certificate.SharedKeys.v33639,
       maskMove1456)]⟩,
     ⟨(blockIndex 175), (blockIndex 215), mark175, mark215, template472, [
       (EN.Certificate.SharedKeys.v21226, maskMove660), (EN.Certificate.SharedKeys.v33654,
       maskMove1456)]⟩,
     ⟨(blockIndex 175), (blockIndex 216), mark175, mark216, template473, [
       (EN.Certificate.SharedKeys.v31557, maskMove663), (EN.Certificate.SharedKeys.v39379,
       maskMove1459)]⟩,
     ⟨(blockIndex 175), (blockIndex 217), mark175, mark217, template473, [
       (EN.Certificate.SharedKeys.v31577, maskMove663), (EN.Certificate.SharedKeys.v39413,
       maskMove1459)]⟩,
     ⟨(blockIndex 175), (blockIndex 218), mark175, mark218, template473, [
       (EN.Certificate.SharedKeys.v31585, maskMove663), (EN.Certificate.SharedKeys.v39433,
       maskMove1459)]⟩,
     ⟨(blockIndex 175), (blockIndex 219), mark175, mark219, template473, [
       (EN.Certificate.SharedKeys.v31588, maskMove663), (EN.Certificate.SharedKeys.v39428,
       maskMove1459)]⟩,
     ⟨(blockIndex 175), (blockIndex 220), mark175, mark220, template473, [
       (EN.Certificate.SharedKeys.v31547, maskMove663), (EN.Certificate.SharedKeys.v39356,
       maskMove1459)]⟩,
     ⟨(blockIndex 175), (blockIndex 221), mark175, mark221, template473, [
       (EN.Certificate.SharedKeys.v31571, maskMove663), (EN.Certificate.SharedKeys.v39398,
       maskMove1459)]⟩,
     ⟨(blockIndex 175), (blockIndex 222), mark175, mark222, template473, [
       (EN.Certificate.SharedKeys.v31558, maskMove664), (EN.Certificate.SharedKeys.v39368,
       maskMove1459)]⟩,
     ⟨(blockIndex 175), (blockIndex 223), mark175, mark223, template473, [
       (EN.Certificate.SharedKeys.v31582, maskMove663), (EN.Certificate.SharedKeys.v39419,
       maskMove1459)]⟩,
     ⟨(blockIndex 175), (blockIndex 224), mark175, mark224, template473, [
       (EN.Certificate.SharedKeys.v31578, maskMove664), (EN.Certificate.SharedKeys.v39406,
       maskMove1459)]⟩,
     ⟨(blockIndex 175), (blockIndex 225), mark175, mark225, template473, [
       (EN.Certificate.SharedKeys.v31586, maskMove663), (EN.Certificate.SharedKeys.v39424,
       maskMove1459)]⟩,
     ⟨(blockIndex 175), (blockIndex 226), mark175, mark226, template474, [
       (EN.Certificate.SharedKeys.v29087, maskMove687), (EN.Certificate.SharedKeys.v40967,
       maskMove1488)]⟩,
     ⟨(blockIndex 175), (blockIndex 227), mark175, mark227, template474, [
       (EN.Certificate.SharedKeys.v29091, maskMove687), (EN.Certificate.SharedKeys.v40985,
       maskMove1489)]⟩,
     ⟨(blockIndex 175), (blockIndex 228), mark175, mark228, template474, [
       (EN.Certificate.SharedKeys.v29082, maskMove687), (EN.Certificate.SharedKeys.v40980,
       maskMove1489)]⟩] (by checked_rfl)

end Representatives19808

end EN.Certificate.ReplayFlagActions.Block339
end
end
end

section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives1984


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0002

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0003

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 12), (blockIndex 152), mark12, mark152, template92, [
      (EN.Certificate.SharedKeys.v04572, maskMove3)]⟩,
     ⟨(blockIndex 12), (blockIndex 153), mark12, mark153, template93, [
       (EN.Certificate.SharedKeys.v21651, maskMove276), (EN.Certificate.SharedKeys.v23528,
       maskMove1035)]⟩,
     ⟨(blockIndex 12), (blockIndex 156), mark12, mark156, template92, [
       (EN.Certificate.SharedKeys.v04603, maskMove3)]⟩,
     ⟨(blockIndex 12), (blockIndex 157), mark12, mark157, template93, [
       (EN.Certificate.SharedKeys.v21645, maskMove276), (EN.Certificate.SharedKeys.v23534,
       maskMove1034)]⟩,
     ⟨(blockIndex 12), (blockIndex 158), mark12, mark158, template92, [
       (EN.Certificate.SharedKeys.v04608, maskMove3)]⟩,
     ⟨(blockIndex 12), (blockIndex 159), mark12, mark159, template93, [
       (EN.Certificate.SharedKeys.v21658, maskMove276), (EN.Certificate.SharedKeys.v23537,
       maskMove1035)]⟩,
     ⟨(blockIndex 12), (blockIndex 160), mark12, mark160, template92, [
       (EN.Certificate.SharedKeys.v04614, maskMove3)]⟩,
     ⟨(blockIndex 12), (blockIndex 161), mark12, mark161, template93, [
       (EN.Certificate.SharedKeys.v21659, maskMove276), (EN.Certificate.SharedKeys.v23538,
       maskMove1035)]⟩,
     ⟨(blockIndex 12), (blockIndex 164), mark12, mark164, template93, [
       (EN.Certificate.SharedKeys.v21657, maskMove276), (EN.Certificate.SharedKeys.v23536,
       maskMove1035)]⟩,
     ⟨(blockIndex 12), (blockIndex 165), mark12, mark165, template94, [
       (EN.Certificate.SharedKeys.v21717, maskMove278), (EN.Certificate.SharedKeys.v23555,
       maskMove1038)]⟩,
     ⟨(blockIndex 12), (blockIndex 167), mark12, mark167, template94, [
       (EN.Certificate.SharedKeys.v21711, maskMove278), (EN.Certificate.SharedKeys.v23561,
       maskMove1037)]⟩,
     ⟨(blockIndex 12), (blockIndex 168), mark12, mark168, template94, [
       (EN.Certificate.SharedKeys.v21711, maskMove279), (EN.Certificate.SharedKeys.v23549,
       maskMove1038)]⟩,
     ⟨(blockIndex 12), (blockIndex 169), mark12, mark169, template94, [
       (EN.Certificate.SharedKeys.v21724, maskMove278), (EN.Certificate.SharedKeys.v23564,
       maskMove1038)]⟩,
     ⟨(blockIndex 12), (blockIndex 170), mark12, mark170, template94, [
       (EN.Certificate.SharedKeys.v21725, maskMove278), (EN.Certificate.SharedKeys.v23565,
       maskMove1038)]⟩,
     ⟨(blockIndex 12), (blockIndex 172), mark12, mark172, template94, [
       (EN.Certificate.SharedKeys.v21723, maskMove278), (EN.Certificate.SharedKeys.v23563,
       maskMove1038)]⟩,
     ⟨(blockIndex 12), (blockIndex 173), mark12, mark173, template95, [
       (EN.Certificate.SharedKeys.v22229, maskMove287), (EN.Certificate.SharedKeys.v23691,
       maskMove1045)]⟩,
     ⟨(blockIndex 12), (blockIndex 174), mark12, mark174, template95, [
       (EN.Certificate.SharedKeys.v22237, maskMove287), (EN.Certificate.SharedKeys.v23698,
       maskMove1045)]⟩,
     ⟨(blockIndex 12), (blockIndex 175), mark12, mark175, template95, [
       (EN.Certificate.SharedKeys.v22244, maskMove287), (EN.Certificate.SharedKeys.v23705,
       maskMove1044)]⟩,
     ⟨(blockIndex 12), (blockIndex 176), mark12, mark176, template95, [
       (EN.Certificate.SharedKeys.v22253, maskMove287), (EN.Certificate.SharedKeys.v23709,
       maskMove1045)]⟩,
     ⟨(blockIndex 12), (blockIndex 177), mark12, mark177, template95, [
       (EN.Certificate.SharedKeys.v22254, maskMove287), (EN.Certificate.SharedKeys.v23710,
       maskMove1045)]⟩,
     ⟨(blockIndex 12), (blockIndex 178), mark12, mark178, template95, [
       (EN.Certificate.SharedKeys.v22251, maskMove287), (EN.Certificate.SharedKeys.v23706,
       maskMove1045)]⟩,
     ⟨(blockIndex 12), (blockIndex 179), mark12, mark179, template95, [
       (EN.Certificate.SharedKeys.v22255, maskMove287), (EN.Certificate.SharedKeys.v23711,
       maskMove1045)]⟩,
     ⟨(blockIndex 12), (blockIndex 180), mark12, mark180, template95, [
       (EN.Certificate.SharedKeys.v22252, maskMove287), (EN.Certificate.SharedKeys.v23708,
       maskMove1045)]⟩,
     ⟨(blockIndex 12), (blockIndex 181), mark12, mark181, template96, [
       (EN.Certificate.SharedKeys.v22284, maskMove288), (EN.Certificate.SharedKeys.v23739,
       maskMove1047)]⟩,
     ⟨(blockIndex 12), (blockIndex 182), mark12, mark182, template96, [
       (EN.Certificate.SharedKeys.v22292, maskMove288), (EN.Certificate.SharedKeys.v23746,
       maskMove1047)]⟩,
     ⟨(blockIndex 12), (blockIndex 183), mark12, mark183, template96, [
       (EN.Certificate.SharedKeys.v22299, maskMove288), (EN.Certificate.SharedKeys.v23753,
       maskMove1046)]⟩,
     ⟨(blockIndex 12), (blockIndex 184), mark12, mark184, template96, [
       (EN.Certificate.SharedKeys.v22275, maskMove288), (EN.Certificate.SharedKeys.v23731,
       maskMove1047)]⟩,
     ⟨(blockIndex 12), (blockIndex 185), mark12, mark185, template96, [
       (EN.Certificate.SharedKeys.v22308, maskMove288), (EN.Certificate.SharedKeys.v23757,
       maskMove1047)]⟩,
     ⟨(blockIndex 12), (blockIndex 186), mark12, mark186, template96, [
       (EN.Certificate.SharedKeys.v22309, maskMove288), (EN.Certificate.SharedKeys.v23758,
       maskMove1047)]⟩,
     ⟨(blockIndex 12), (blockIndex 187), mark12, mark187, template96, [
       (EN.Certificate.SharedKeys.v22306, maskMove288), (EN.Certificate.SharedKeys.v23754,
       maskMove1047)]⟩,
     ⟨(blockIndex 12), (blockIndex 188), mark12, mark188, template96, [
       (EN.Certificate.SharedKeys.v22310, maskMove288), (EN.Certificate.SharedKeys.v23759,
       maskMove1047)]⟩,
     ⟨(blockIndex 12), (blockIndex 189), mark12, mark189, template96, [
       (EN.Certificate.SharedKeys.v22307, maskMove288), (EN.Certificate.SharedKeys.v23756,
       maskMove1047)]⟩] (by checked_rfl)

end Representatives1984

namespace Representatives2016


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part008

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
    [⟨(blockIndex 12), (blockIndex 207), mark12, mark207, template99, [
      (EN.Certificate.SharedKeys.v22812, maskMove322), (EN.Certificate.SharedKeys.v23915,
      maskMove1075)]⟩,
     ⟨(blockIndex 12), (blockIndex 209), mark12, mark209, template99, [
       (EN.Certificate.SharedKeys.v22820, maskMove322), (EN.Certificate.SharedKeys.v23923,
       maskMove1074)]⟩,
     ⟨(blockIndex 12), (blockIndex 210), mark12, mark210, template99, [
       (EN.Certificate.SharedKeys.v22828, maskMove322), (EN.Certificate.SharedKeys.v23926,
       maskMove1075)]⟩,
     ⟨(blockIndex 12), (blockIndex 211), mark12, mark211, template99, [
       (EN.Certificate.SharedKeys.v22829, maskMove322), (EN.Certificate.SharedKeys.v23927,
       maskMove1075)]⟩,
     ⟨(blockIndex 12), (blockIndex 212), mark12, mark212, template99, [
       (EN.Certificate.SharedKeys.v22826, maskMove322), (EN.Certificate.SharedKeys.v23918,
       maskMove1078)]⟩,
     ⟨(blockIndex 12), (blockIndex 215), mark12, mark215, template99, [
       (EN.Certificate.SharedKeys.v22827, maskMove322), (EN.Certificate.SharedKeys.v23925,
       maskMove1075)]⟩,
     ⟨(blockIndex 12), (blockIndex 216), mark12, mark216, template100, [
       (EN.Certificate.SharedKeys.v22854, maskMove324), (EN.Certificate.SharedKeys.v23939,
       maskMove1081)]⟩,
     ⟨(blockIndex 12), (blockIndex 218), mark12, mark218, template100, [
       (EN.Certificate.SharedKeys.v22862, maskMove324), (EN.Certificate.SharedKeys.v23947,
       maskMove1080)]⟩,
     ⟨(blockIndex 12), (blockIndex 219), mark12, mark219, template100, [
       (EN.Certificate.SharedKeys.v22846, maskMove324), (EN.Certificate.SharedKeys.v23934,
       maskMove1081)]⟩,
     ⟨(blockIndex 12), (blockIndex 220), mark12, mark220, template100, [
       (EN.Certificate.SharedKeys.v22870, maskMove324), (EN.Certificate.SharedKeys.v23950,
       maskMove1081)]⟩,
     ⟨(blockIndex 12), (blockIndex 221), mark12, mark221, template100, [
       (EN.Certificate.SharedKeys.v22871, maskMove324), (EN.Certificate.SharedKeys.v23951,
       maskMove1081)]⟩,
     ⟨(blockIndex 12), (blockIndex 222), mark12, mark222, template100, [
       (EN.Certificate.SharedKeys.v22868, maskMove324), (EN.Certificate.SharedKeys.v23942,
       maskMove1084)]⟩,
     ⟨(blockIndex 12), (blockIndex 225), mark12, mark225, template100, [
       (EN.Certificate.SharedKeys.v22869, maskMove324), (EN.Certificate.SharedKeys.v23949,
       maskMove1081)]⟩,
     ⟨(blockIndex 12), (blockIndex 226), mark12, mark226, template101, [
       (EN.Certificate.SharedKeys.v22329, maskMove466), (EN.Certificate.SharedKeys.v23778,
       maskMove1218)]⟩,
     ⟨(blockIndex 12), (blockIndex 228), mark12, mark228, template101, [
       (EN.Certificate.SharedKeys.v22336, maskMove466), (EN.Certificate.SharedKeys.v23785,
       maskMove1217)]⟩,
     ⟨(blockIndex 12), (blockIndex 229), mark12, mark229, template101, [
       (EN.Certificate.SharedKeys.v22345, maskMove466), (EN.Certificate.SharedKeys.v23790,
       maskMove1218)]⟩,
     ⟨(blockIndex 12), (blockIndex 230), mark12, mark230, template101, [
       (EN.Certificate.SharedKeys.v22344, maskMove466), (EN.Certificate.SharedKeys.v23789,
       maskMove1218)]⟩,
     ⟨(blockIndex 12), (blockIndex 232), mark12, mark232, template101, [
       (EN.Certificate.SharedKeys.v22342, maskMove466), (EN.Certificate.SharedKeys.v23786,
       maskMove1218)]⟩,
     ⟨(blockIndex 12), (blockIndex 233), mark12, mark233, template101, [
       (EN.Certificate.SharedKeys.v22343, maskMove466), (EN.Certificate.SharedKeys.v23788,
       maskMove1218)]⟩,
     ⟨(blockIndex 12), (blockIndex 234), mark12, mark234, template102, [
       (EN.Certificate.SharedKeys.v22368, maskMove468), (EN.Certificate.SharedKeys.v23812,
       maskMove1221)]⟩,
     ⟨(blockIndex 12), (blockIndex 236), mark12, mark236, template102, [
       (EN.Certificate.SharedKeys.v22375, maskMove468), (EN.Certificate.SharedKeys.v23819,
       maskMove1220)]⟩,
     ⟨(blockIndex 12), (blockIndex 237), mark12, mark237, template102, [
       (EN.Certificate.SharedKeys.v22360, maskMove468), (EN.Certificate.SharedKeys.v23805,
       maskMove1221)]⟩,
     ⟨(blockIndex 12), (blockIndex 238), mark12, mark238, template102, [
       (EN.Certificate.SharedKeys.v22384, maskMove468), (EN.Certificate.SharedKeys.v23824,
       maskMove1221)]⟩,
     ⟨(blockIndex 12), (blockIndex 239), mark12, mark239, template102, [
       (EN.Certificate.SharedKeys.v22383, maskMove468), (EN.Certificate.SharedKeys.v23823,
       maskMove1221)]⟩,
     ⟨(blockIndex 12), (blockIndex 241), mark12, mark241, template102, [
       (EN.Certificate.SharedKeys.v22381, maskMove468), (EN.Certificate.SharedKeys.v23820,
       maskMove1221)]⟩,
     ⟨(blockIndex 12), (blockIndex 242), mark12, mark242, template102, [
       (EN.Certificate.SharedKeys.v22382, maskMove468), (EN.Certificate.SharedKeys.v23822,
       maskMove1221)]⟩,
     ⟨(blockIndex 12), (blockIndex 243), mark12, mark243, template103, [
       (EN.Certificate.SharedKeys.v22958, maskMove475), (EN.Certificate.SharedKeys.v23958,
       maskMove1228)]⟩,
     ⟨(blockIndex 12), (blockIndex 244), mark12, mark244, template103, [
       (EN.Certificate.SharedKeys.v22967, maskMove475), (EN.Certificate.SharedKeys.v23966,
       maskMove1228)]⟩,
     ⟨(blockIndex 12), (blockIndex 245), mark12, mark245, template103, [
       (EN.Certificate.SharedKeys.v22975, maskMove475), (EN.Certificate.SharedKeys.v23973,
       maskMove1227)]⟩,
     ⟨(blockIndex 12), (blockIndex 246), mark12, mark246, template103, [
       (EN.Certificate.SharedKeys.v22987, maskMove475), (EN.Certificate.SharedKeys.v23977,
       maskMove1228)]⟩,
     ⟨(blockIndex 12), (blockIndex 247), mark12, mark247, template103, [
       (EN.Certificate.SharedKeys.v22986, maskMove475), (EN.Certificate.SharedKeys.v23976,
       maskMove1228)]⟩,
     ⟨(blockIndex 12), (blockIndex 248), mark12, mark248, template103, [
       (EN.Certificate.SharedKeys.v22983, maskMove475), (EN.Certificate.SharedKeys.v23961,
       maskMove1230)]⟩] (by checked_rfl)

end Representatives2016

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives19840


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0011

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0014

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 175), (blockIndex 229), mark175, mark229, template474, [
      (EN.Certificate.SharedKeys.v29086, maskMove687), (EN.Certificate.SharedKeys.v40958,
      maskMove1489)]⟩,
     ⟨(blockIndex 175), (blockIndex 230), mark175, mark230, template474, [
       (EN.Certificate.SharedKeys.v29085, maskMove687), (EN.Certificate.SharedKeys.v40965,
       maskMove1489)]⟩,
     ⟨(blockIndex 175), (blockIndex 231), mark175, mark231, template474, [
       (EN.Certificate.SharedKeys.v29089, maskMove687), (EN.Certificate.SharedKeys.v40984,
       maskMove1489)]⟩,
     ⟨(blockIndex 175), (blockIndex 232), mark175, mark232, template474, [
       (EN.Certificate.SharedKeys.v29090, maskMove687), (EN.Certificate.SharedKeys.v40982,
       maskMove1489)]⟩,
     ⟨(blockIndex 175), (blockIndex 233), mark175, mark233, template474, [
       (EN.Certificate.SharedKeys.v29083, maskMove687), (EN.Certificate.SharedKeys.v40977,
       maskMove1489)]⟩,
     ⟨(blockIndex 175), (blockIndex 234), mark175, mark234, template475, [
       (EN.Certificate.SharedKeys.v37254, maskMove690), (EN.Certificate.SharedKeys.v41564,
       maskMove1492)]⟩,
     ⟨(blockIndex 175), (blockIndex 235), mark175, mark235, template475, [
       (EN.Certificate.SharedKeys.v37292, maskMove690), (EN.Certificate.SharedKeys.v41584,
       maskMove1492)]⟩,
     ⟨(blockIndex 175), (blockIndex 236), mark175, mark236, template475, [
       (EN.Certificate.SharedKeys.v37288, maskMove690), (EN.Certificate.SharedKeys.v41582,
       maskMove1492)]⟩,
     ⟨(blockIndex 175), (blockIndex 237), mark175, mark237, template475, [
       (EN.Certificate.SharedKeys.v37291, maskMove690), (EN.Certificate.SharedKeys.v41566,
       maskMove1493)]⟩,
     ⟨(blockIndex 175), (blockIndex 238), mark175, mark238, template475, [
       (EN.Certificate.SharedKeys.v37273, maskMove690), (EN.Certificate.SharedKeys.v41554,
       maskMove1492)]⟩,
     ⟨(blockIndex 175), (blockIndex 239), mark175, mark239, template475, [
       (EN.Certificate.SharedKeys.v37264, maskMove690), (EN.Certificate.SharedKeys.v41572,
       maskMove1492)]⟩,
     ⟨(blockIndex 175), (blockIndex 240), mark175, mark240, template475, [
       (EN.Certificate.SharedKeys.v37294, maskMove690), (EN.Certificate.SharedKeys.v41585,
       maskMove1492)]⟩,
     ⟨(blockIndex 175), (blockIndex 241), mark175, mark241, template475, [
       (EN.Certificate.SharedKeys.v37293, maskMove690), (EN.Certificate.SharedKeys.v41580,
       maskMove1493)]⟩,
     ⟨(blockIndex 175), (blockIndex 242), mark175, mark242, template475, [
       (EN.Certificate.SharedKeys.v37289, maskMove690), (EN.Certificate.SharedKeys.v41556,
       maskMove1493)]⟩,
     ⟨(blockIndex 175), (blockIndex 243), mark175, mark243, template476, [
       (EN.Certificate.SharedKeys.v29834, maskMove698), (EN.Certificate.SharedKeys.v41021,
       maskMove1503)]⟩,
     ⟨(blockIndex 175), (blockIndex 244), mark175, mark244, template476, [
       (EN.Certificate.SharedKeys.v29850, maskMove698), (EN.Certificate.SharedKeys.v41062,
       maskMove1503)]⟩,
     ⟨(blockIndex 175), (blockIndex 245), mark175, mark245, template476, [
       (EN.Certificate.SharedKeys.v29845, maskMove698), (EN.Certificate.SharedKeys.v41060,
       maskMove1503)]⟩,
     ⟨(blockIndex 175), (blockIndex 246), mark175, mark246, template476, [
       (EN.Certificate.SharedKeys.v29826, maskMove699), (EN.Certificate.SharedKeys.v41011,
       maskMove1503)]⟩,
     ⟨(blockIndex 175), (blockIndex 247), mark175, mark247, template476, [
       (EN.Certificate.SharedKeys.v29825, maskMove698), (EN.Certificate.SharedKeys.v41030,
       maskMove1503)]⟩,
     ⟨(blockIndex 175), (blockIndex 248), mark175, mark248, template476, [
       (EN.Certificate.SharedKeys.v29835, maskMove699), (EN.Certificate.SharedKeys.v41000,
       maskMove1503)]⟩,
     ⟨(blockIndex 175), (blockIndex 249), mark175, mark249, template476, [
       (EN.Certificate.SharedKeys.v29848, maskMove698), (EN.Certificate.SharedKeys.v41063,
       maskMove1503)]⟩,
     ⟨(blockIndex 175), (blockIndex 250), mark175, mark250, template476, [
       (EN.Certificate.SharedKeys.v29849, maskMove698), (EN.Certificate.SharedKeys.v41051,
       maskMove1503)]⟩,
     ⟨(blockIndex 175), (blockIndex 251), mark175, mark251, template476, [
       (EN.Certificate.SharedKeys.v29846, maskMove699), (EN.Certificate.SharedKeys.v41045,
       maskMove1503)]⟩,
     ⟨(blockIndex 175), (blockIndex 252), mark175, mark252, template477, [
       (EN.Certificate.SharedKeys.v37399, maskMove701), (EN.Certificate.SharedKeys.v41613,
       maskMove1506)]⟩,
     ⟨(blockIndex 175), (blockIndex 253), mark175, mark253, template477, [
       (EN.Certificate.SharedKeys.v37426, maskMove701), (EN.Certificate.SharedKeys.v41633,
       maskMove1506)]⟩,
     ⟨(blockIndex 175), (blockIndex 254), mark175, mark254, template477, [
       (EN.Certificate.SharedKeys.v37422, maskMove701), (EN.Certificate.SharedKeys.v41631,
       maskMove1506)]⟩,
     ⟨(blockIndex 175), (blockIndex 255), mark175, mark255, template477, [
       (EN.Certificate.SharedKeys.v37425, maskMove701), (EN.Certificate.SharedKeys.v41615,
       maskMove1507)]⟩,
     ⟨(blockIndex 175), (blockIndex 256), mark175, mark256, template477, [
       (EN.Certificate.SharedKeys.v37410, maskMove702), (EN.Certificate.SharedKeys.v41603,
       maskMove1506)]⟩,
     ⟨(blockIndex 175), (blockIndex 257), mark175, mark257, template477, [
       (EN.Certificate.SharedKeys.v37409, maskMove701), (EN.Certificate.SharedKeys.v41621,
       maskMove1506)]⟩,
     ⟨(blockIndex 175), (blockIndex 258), mark175, mark258, template477, [
       (EN.Certificate.SharedKeys.v37400, maskMove702), (EN.Certificate.SharedKeys.v41593,
       maskMove1506)]⟩,
     ⟨(blockIndex 175), (blockIndex 259), mark175, mark259, template477, [
       (EN.Certificate.SharedKeys.v37428, maskMove701), (EN.Certificate.SharedKeys.v41634,
       maskMove1506)]⟩,
     ⟨(blockIndex 175), (blockIndex 260), mark175, mark260, template477, [
       (EN.Certificate.SharedKeys.v37427, maskMove701), (EN.Certificate.SharedKeys.v41629,
       maskMove1507)]⟩] (by checked_rfl)

end Representatives19840

namespace Representatives19872


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0011

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0012

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0014

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0015

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 175), (blockIndex 261), mark175, mark261, template477, [
      (EN.Certificate.SharedKeys.v37423, maskMove701), (EN.Certificate.SharedKeys.v41605,
      maskMove1507)]⟩,
     ⟨(blockIndex 175), (blockIndex 262), mark175, mark262, template478, [
       (EN.Certificate.SharedKeys.v33398, maskMove734), (EN.Certificate.SharedKeys.v41207,
       maskMove1533)]⟩,
     ⟨(blockIndex 175), (blockIndex 263), mark175, mark263, template478, [
       (EN.Certificate.SharedKeys.v33423, maskMove734), (EN.Certificate.SharedKeys.v41256,
       maskMove1533)]⟩,
     ⟨(blockIndex 175), (blockIndex 264), mark175, mark264, template478, [
       (EN.Certificate.SharedKeys.v33419, maskMove734), (EN.Certificate.SharedKeys.v41261,
       maskMove1533)]⟩,
     ⟨(blockIndex 175), (blockIndex 265), mark175, mark265, template478, [
       (EN.Certificate.SharedKeys.v33379, maskMove734), (EN.Certificate.SharedKeys.v41196,
       maskMove1533)]⟩,
     ⟨(blockIndex 175), (blockIndex 266), mark175, mark266, template478, [
       (EN.Certificate.SharedKeys.v33389, maskMove734), (EN.Certificate.SharedKeys.v41226,
       maskMove1533)]⟩,
     ⟨(blockIndex 175), (blockIndex 267), mark175, mark267, template478, [
       (EN.Certificate.SharedKeys.v33422, maskMove734), (EN.Certificate.SharedKeys.v41259,
       maskMove1533)]⟩,
     ⟨(blockIndex 175), (blockIndex 268), mark175, mark268, template478, [
       (EN.Certificate.SharedKeys.v33421, maskMove734), (EN.Certificate.SharedKeys.v41234,
       maskMove1533)]⟩,
     ⟨(blockIndex 175), (blockIndex 269), mark175, mark269, template478, [
       (EN.Certificate.SharedKeys.v33424, maskMove734), (EN.Certificate.SharedKeys.v41252,
       maskMove1533)]⟩,
     ⟨(blockIndex 175), (blockIndex 270), mark175, mark270, template478, [
       (EN.Certificate.SharedKeys.v33413, maskMove734), (EN.Certificate.SharedKeys.v41241,
       maskMove1533)]⟩,
     ⟨(blockIndex 175), (blockIndex 271), mark175, mark271, template479, [
       (EN.Certificate.SharedKeys.v39452, maskMove737), (EN.Certificate.SharedKeys.v41705,
       maskMove1536)]⟩,
     ⟨(blockIndex 175), (blockIndex 272), mark175, mark272, template479, [
       (EN.Certificate.SharedKeys.v39491, maskMove737), (EN.Certificate.SharedKeys.v41720,
       maskMove1536)]⟩,
     ⟨(blockIndex 175), (blockIndex 273), mark175, mark273, template479, [
       (EN.Certificate.SharedKeys.v39486, maskMove737), (EN.Certificate.SharedKeys.v41725,
       maskMove1536)]⟩,
     ⟨(blockIndex 175), (blockIndex 274), mark175, mark274, template479, [
       (EN.Certificate.SharedKeys.v39489, maskMove737), (EN.Certificate.SharedKeys.v41671,
       maskMove1536)]⟩,
     ⟨(blockIndex 175), (blockIndex 275), mark175, mark275, template479, [
       (EN.Certificate.SharedKeys.v39441, maskMove737), (EN.Certificate.SharedKeys.v41698,
       maskMove1536)]⟩,
     ⟨(blockIndex 175), (blockIndex 276), mark175, mark276, template479, [
       (EN.Certificate.SharedKeys.v39462, maskMove737), (EN.Certificate.SharedKeys.v41716,
       maskMove1536)]⟩,
     ⟨(blockIndex 175), (blockIndex 277), mark175, mark277, template479, [
       (EN.Certificate.SharedKeys.v39492, maskMove737), (EN.Certificate.SharedKeys.v41723,
       maskMove1536)]⟩,
     ⟨(blockIndex 175), (blockIndex 278), mark175, mark278, template479, [
       (EN.Certificate.SharedKeys.v39488, maskMove737), (EN.Certificate.SharedKeys.v41648,
       maskMove1536)]⟩,
     ⟨(blockIndex 175), (blockIndex 279), mark175, mark279, template479, [
       (EN.Certificate.SharedKeys.v39490, maskMove737), (EN.Certificate.SharedKeys.v41690,
       maskMove1536)]⟩,
     ⟨(blockIndex 175), (blockIndex 280), mark175, mark280, template479, [
       (EN.Certificate.SharedKeys.v39479, maskMove737), (EN.Certificate.SharedKeys.v41660,
       maskMove1536)]⟩,
     ⟨(blockIndex 175), (blockIndex 281), mark175, mark281, template480, [
       (EN.Certificate.SharedKeys.v33698, maskMove748), (EN.Certificate.SharedKeys.v41298,
       maskMove1548)]⟩,
     ⟨(blockIndex 175), (blockIndex 282), mark175, mark282, template480, [
       (EN.Certificate.SharedKeys.v33723, maskMove748), (EN.Certificate.SharedKeys.v41347,
       maskMove1548)]⟩,
     ⟨(blockIndex 175), (blockIndex 283), mark175, mark283, template480, [
       (EN.Certificate.SharedKeys.v33719, maskMove748), (EN.Certificate.SharedKeys.v41352,
       maskMove1548)]⟩,
     ⟨(blockIndex 175), (blockIndex 284), mark175, mark284, template480, [
       (EN.Certificate.SharedKeys.v33668, maskMove748), (EN.Certificate.SharedKeys.v41287,
       maskMove1548)]⟩,
     ⟨(blockIndex 175), (blockIndex 285), mark175, mark285, template480, [
       (EN.Certificate.SharedKeys.v33689, maskMove748), (EN.Certificate.SharedKeys.v41317,
       maskMove1548)]⟩,
     ⟨(blockIndex 175), (blockIndex 286), mark175, mark286, template480, [
       (EN.Certificate.SharedKeys.v33679, maskMove748), (EN.Certificate.SharedKeys.v41275,
       maskMove1548)]⟩,
     ⟨(blockIndex 175), (blockIndex 287), mark175, mark287, template480, [
       (EN.Certificate.SharedKeys.v33722, maskMove748), (EN.Certificate.SharedKeys.v41350,
       maskMove1548)]⟩,
     ⟨(blockIndex 175), (blockIndex 288), mark175, mark288, template480, [
       (EN.Certificate.SharedKeys.v33721, maskMove748), (EN.Certificate.SharedKeys.v41325,
       maskMove1548)]⟩,
     ⟨(blockIndex 175), (blockIndex 289), mark175, mark289, template480, [
       (EN.Certificate.SharedKeys.v33724, maskMove748), (EN.Certificate.SharedKeys.v41343,
       maskMove1548)]⟩,
     ⟨(blockIndex 175), (blockIndex 290), mark175, mark290, template480, [
       (EN.Certificate.SharedKeys.v33713, maskMove748), (EN.Certificate.SharedKeys.v41332,
       maskMove1548)]⟩,
     ⟨(blockIndex 175), (blockIndex 291), mark175, mark291, template481, [
       (EN.Certificate.SharedKeys.v39634, maskMove750), (EN.Certificate.SharedKeys.v41810,
       maskMove1550)]⟩,
     ⟨(blockIndex 175), (blockIndex 292), mark175, mark292, template481, [
       (EN.Certificate.SharedKeys.v39673, maskMove750), (EN.Certificate.SharedKeys.v41825,
       maskMove1550)]⟩] (by checked_rfl)

end Representatives19872

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives19904


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0011

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0012

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0014

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0015

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 175), (blockIndex 293), mark175, mark293, template481, [
      (EN.Certificate.SharedKeys.v39668, maskMove750), (EN.Certificate.SharedKeys.v41830,
      maskMove1550)]⟩,
     ⟨(blockIndex 175), (blockIndex 294), mark175, mark294, template481, [
       (EN.Certificate.SharedKeys.v39671, maskMove750), (EN.Certificate.SharedKeys.v41776,
       maskMove1550)]⟩,
     ⟨(blockIndex 175), (blockIndex 295), mark175, mark295, template481, [
       (EN.Certificate.SharedKeys.v39623, maskMove750), (EN.Certificate.SharedKeys.v41803,
       maskMove1550)]⟩,
     ⟨(blockIndex 175), (blockIndex 296), mark175, mark296, template481, [
       (EN.Certificate.SharedKeys.v39644, maskMove750), (EN.Certificate.SharedKeys.v41821,
       maskMove1550)]⟩,
     ⟨(blockIndex 175), (blockIndex 297), mark175, mark297, template481, [
       (EN.Certificate.SharedKeys.v39611, maskMove750), (EN.Certificate.SharedKeys.v41740,
       maskMove1550)]⟩,
     ⟨(blockIndex 175), (blockIndex 298), mark175, mark298, template481, [
       (EN.Certificate.SharedKeys.v39674, maskMove750), (EN.Certificate.SharedKeys.v41828,
       maskMove1550)]⟩,
     ⟨(blockIndex 175), (blockIndex 299), mark175, mark299, template481, [
       (EN.Certificate.SharedKeys.v39670, maskMove750), (EN.Certificate.SharedKeys.v41753,
       maskMove1550)]⟩,
     ⟨(blockIndex 175), (blockIndex 300), mark175, mark300, template481, [
       (EN.Certificate.SharedKeys.v39672, maskMove750), (EN.Certificate.SharedKeys.v41795,
       maskMove1550)]⟩,
     ⟨(blockIndex 175), (blockIndex 301), mark175, mark301, template481, [
       (EN.Certificate.SharedKeys.v39661, maskMove750), (EN.Certificate.SharedKeys.v41765,
       maskMove1550)]⟩,
     ⟨(blockIndex 176), (blockIndex 176), mark176, mark176, template468, [
       (EN.Certificate.SharedKeys.v20275, maskMove634), (EN.Certificate.SharedKeys.v32370,
       maskMove1425)]⟩,
     ⟨(blockIndex 176), (blockIndex 177), mark176, mark177, template468, [
       (EN.Certificate.SharedKeys.v20277, maskMove634), (EN.Certificate.SharedKeys.v32373,
       maskMove1425)]⟩,
     ⟨(blockIndex 176), (blockIndex 178), mark176, mark178, template468, [
       (EN.Certificate.SharedKeys.v20278, maskMove635), (EN.Certificate.SharedKeys.v32371,
       maskMove1426)]⟩,
     ⟨(blockIndex 176), (blockIndex 179), mark176, mark179, template468, [
       (EN.Certificate.SharedKeys.v20282, maskMove634), (EN.Certificate.SharedKeys.v32375,
       maskMove1425)]⟩,
     ⟨(blockIndex 176), (blockIndex 180), mark176, mark180, template468, [
       (EN.Certificate.SharedKeys.v20280, maskMove635), (EN.Certificate.SharedKeys.v32376,
       maskMove1426)]⟩,
     ⟨(blockIndex 176), (blockIndex 181), mark176, mark181, template469, [
       (EN.Certificate.SharedKeys.v28776, maskMove636), (EN.Certificate.SharedKeys.v38534,
       maskMove1427)]⟩,
     ⟨(blockIndex 176), (blockIndex 182), mark176, mark182, template469, [
       (EN.Certificate.SharedKeys.v28783, maskMove636), (EN.Certificate.SharedKeys.v38537,
       maskMove1427)]⟩,
     ⟨(blockIndex 176), (blockIndex 183), mark176, mark183, template469, [
       (EN.Certificate.SharedKeys.v28780, maskMove636), (EN.Certificate.SharedKeys.v38542,
       maskMove1427)]⟩,
     ⟨(blockIndex 176), (blockIndex 184), mark176, mark184, template469, [
       (EN.Certificate.SharedKeys.v28785, maskMove636), (EN.Certificate.SharedKeys.v38540,
       maskMove1427)]⟩,
     ⟨(blockIndex 176), (blockIndex 185), mark176, mark185, template469, [
       (EN.Certificate.SharedKeys.v28775, maskMove636), (EN.Certificate.SharedKeys.v38532,
       maskMove1427)]⟩,
     ⟨(blockIndex 176), (blockIndex 186), mark176, mark186, template469, [
       (EN.Certificate.SharedKeys.v28778, maskMove636), (EN.Certificate.SharedKeys.v38536,
       maskMove1427)]⟩,
     ⟨(blockIndex 176), (blockIndex 187), mark176, mark187, template469, [
       (EN.Certificate.SharedKeys.v28777, maskMove636), (EN.Certificate.SharedKeys.v38533,
       maskMove1427)]⟩,
     ⟨(blockIndex 176), (blockIndex 188), mark176, mark188, template469, [
       (EN.Certificate.SharedKeys.v28784, maskMove636), (EN.Certificate.SharedKeys.v38538,
       maskMove1427)]⟩,
     ⟨(blockIndex 176), (blockIndex 189), mark176, mark189, template469, [
       (EN.Certificate.SharedKeys.v28781, maskMove636), (EN.Certificate.SharedKeys.v38539,
       maskMove1427)]⟩,
     ⟨(blockIndex 176), (blockIndex 193), mark176, mark193, template470, [
       (EN.Certificate.SharedKeys.v21100, maskMove643), (EN.Certificate.SharedKeys.v33336,
       maskMove1435)]⟩,
     ⟨(blockIndex 176), (blockIndex 194), mark176, mark194, template470, [
       (EN.Certificate.SharedKeys.v21103, maskMove643), (EN.Certificate.SharedKeys.v33339,
       maskMove1435)]⟩,
     ⟨(blockIndex 176), (blockIndex 195), mark176, mark195, template470, [
       (EN.Certificate.SharedKeys.v21103, maskMove644), (EN.Certificate.SharedKeys.v33339,
       maskMove1436)]⟩,
     ⟨(blockIndex 176), (blockIndex 196), mark176, mark196, template470, [
       (EN.Certificate.SharedKeys.v21102, maskMove644), (EN.Certificate.SharedKeys.v33337,
       maskMove1436)]⟩,
     ⟨(blockIndex 176), (blockIndex 197), mark176, mark197, template470, [
       (EN.Certificate.SharedKeys.v21105, maskMove643), (EN.Certificate.SharedKeys.v33340,
       maskMove1435)]⟩,
     ⟨(blockIndex 176), (blockIndex 198), mark176, mark198, template471, [
       (EN.Certificate.SharedKeys.v31408, maskMove645), (EN.Certificate.SharedKeys.v39190,
       maskMove1437)]⟩,
     ⟨(blockIndex 176), (blockIndex 199), mark176, mark199, template471, [
       (EN.Certificate.SharedKeys.v31411, maskMove645), (EN.Certificate.SharedKeys.v39194,
       maskMove1437)]⟩,
     ⟨(blockIndex 176), (blockIndex 200), mark176, mark200, template471, [
       (EN.Certificate.SharedKeys.v31414, maskMove645), (EN.Certificate.SharedKeys.v39199,
       maskMove1437)]⟩,
     ⟨(blockIndex 176), (blockIndex 201), mark176, mark201, template471, [
       (EN.Certificate.SharedKeys.v31417, maskMove645), (EN.Certificate.SharedKeys.v39197,
       maskMove1437)]⟩] (by checked_rfl)

end Representatives19904

namespace Representatives19936


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0011

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0014

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 176), (blockIndex 202), mark176, mark202, template471, [
      (EN.Certificate.SharedKeys.v31407, maskMove645), (EN.Certificate.SharedKeys.v39189,
      maskMove1437)]⟩,
     ⟨(blockIndex 176), (blockIndex 203), mark176, mark203, template471, [
       (EN.Certificate.SharedKeys.v31410, maskMove645), (EN.Certificate.SharedKeys.v39192,
       maskMove1437)]⟩,
     ⟨(blockIndex 176), (blockIndex 204), mark176, mark204, template471, [
       (EN.Certificate.SharedKeys.v31413, maskMove645), (EN.Certificate.SharedKeys.v39195,
       maskMove1437)]⟩,
     ⟨(blockIndex 176), (blockIndex 205), mark176, mark205, template471, [
       (EN.Certificate.SharedKeys.v31412, maskMove645), (EN.Certificate.SharedKeys.v39193,
       maskMove1437)]⟩,
     ⟨(blockIndex 176), (blockIndex 206), mark176, mark206, template471, [
       (EN.Certificate.SharedKeys.v31415, maskMove645), (EN.Certificate.SharedKeys.v39196,
       maskMove1437)]⟩,
     ⟨(blockIndex 176), (blockIndex 207), mark176, mark207, template472, [
       (EN.Certificate.SharedKeys.v21188, maskMove660), (EN.Certificate.SharedKeys.v33587,
       maskMove1456)]⟩,
     ⟨(blockIndex 176), (blockIndex 208), mark176, mark208, template472, [
       (EN.Certificate.SharedKeys.v21191, maskMove660), (EN.Certificate.SharedKeys.v33590,
       maskMove1456)]⟩,
     ⟨(blockIndex 176), (blockIndex 209), mark176, mark209, template472, [
       (EN.Certificate.SharedKeys.v21193, maskMove660), (EN.Certificate.SharedKeys.v33594,
       maskMove1456)]⟩,
     ⟨(blockIndex 176), (blockIndex 210), mark176, mark210, template472, [
       (EN.Certificate.SharedKeys.v21187, maskMove660), (EN.Certificate.SharedKeys.v33584,
       maskMove1456)]⟩,
     ⟨(blockIndex 176), (blockIndex 211), mark176, mark211, template472, [
       (EN.Certificate.SharedKeys.v21190, maskMove660), (EN.Certificate.SharedKeys.v33588,
       maskMove1456)]⟩,
     ⟨(blockIndex 176), (blockIndex 212), mark176, mark212, template472, [
       (EN.Certificate.SharedKeys.v21188, maskMove661), (EN.Certificate.SharedKeys.v33585,
       maskMove1456)]⟩,
     ⟨(blockIndex 176), (blockIndex 213), mark176, mark213, template472, [
       (EN.Certificate.SharedKeys.v21192, maskMove660), (EN.Certificate.SharedKeys.v33591,
       maskMove1456)]⟩,
     ⟨(blockIndex 176), (blockIndex 214), mark176, mark214, template472, [
       (EN.Certificate.SharedKeys.v21191, maskMove661), (EN.Certificate.SharedKeys.v33589,
       maskMove1456)]⟩,
     ⟨(blockIndex 176), (blockIndex 215), mark176, mark215, template472, [
       (EN.Certificate.SharedKeys.v21193, maskMove661), (EN.Certificate.SharedKeys.v33592,
       maskMove1456)]⟩,
     ⟨(blockIndex 176), (blockIndex 216), mark176, mark216, template473, [
       (EN.Certificate.SharedKeys.v31542, maskMove663), (EN.Certificate.SharedKeys.v39347,
       maskMove1459)]⟩,
     ⟨(blockIndex 176), (blockIndex 217), mark176, mark217, template473, [
       (EN.Certificate.SharedKeys.v31545, maskMove663), (EN.Certificate.SharedKeys.v39351,
       maskMove1459)]⟩,
     ⟨(blockIndex 176), (blockIndex 218), mark176, mark218, template473, [
       (EN.Certificate.SharedKeys.v31547, maskMove663), (EN.Certificate.SharedKeys.v39356,
       maskMove1459)]⟩,
     ⟨(blockIndex 176), (blockIndex 219), mark176, mark219, template473, [
       (EN.Certificate.SharedKeys.v31549, maskMove663), (EN.Certificate.SharedKeys.v39354,
       maskMove1459)]⟩,
     ⟨(blockIndex 176), (blockIndex 220), mark176, mark220, template473, [
       (EN.Certificate.SharedKeys.v31541, maskMove663), (EN.Certificate.SharedKeys.v39345,
       maskMove1459)]⟩,
     ⟨(blockIndex 176), (blockIndex 221), mark176, mark221, template473, [
       (EN.Certificate.SharedKeys.v31544, maskMove663), (EN.Certificate.SharedKeys.v39349,
       maskMove1459)]⟩,
     ⟨(blockIndex 176), (blockIndex 222), mark176, mark222, template473, [
       (EN.Certificate.SharedKeys.v31542, maskMove664), (EN.Certificate.SharedKeys.v39346,
       maskMove1459)]⟩,
     ⟨(blockIndex 176), (blockIndex 223), mark176, mark223, template473, [
       (EN.Certificate.SharedKeys.v31546, maskMove663), (EN.Certificate.SharedKeys.v39352,
       maskMove1459)]⟩,
     ⟨(blockIndex 176), (blockIndex 224), mark176, mark224, template473, [
       (EN.Certificate.SharedKeys.v31545, maskMove664), (EN.Certificate.SharedKeys.v39350,
       maskMove1459)]⟩,
     ⟨(blockIndex 176), (blockIndex 225), mark176, mark225, template473, [
       (EN.Certificate.SharedKeys.v31547, maskMove664), (EN.Certificate.SharedKeys.v39353,
       maskMove1459)]⟩,
     ⟨(blockIndex 176), (blockIndex 226), mark176, mark226, template474, [
       (EN.Certificate.SharedKeys.v29117, maskMove687), (EN.Certificate.SharedKeys.v40955,
       maskMove1488)]⟩,
     ⟨(blockIndex 176), (blockIndex 227), mark176, mark227, template474, [
       (EN.Certificate.SharedKeys.v29121, maskMove687), (EN.Certificate.SharedKeys.v40960,
       maskMove1488)]⟩,
     ⟨(blockIndex 176), (blockIndex 228), mark176, mark228, template474, [
       (EN.Certificate.SharedKeys.v29086, maskMove687), (EN.Certificate.SharedKeys.v40958,
       maskMove1489)]⟩,
     ⟨(blockIndex 176), (blockIndex 229), mark176, mark229, template474, [
       (EN.Certificate.SharedKeys.v29116, maskMove687), (EN.Certificate.SharedKeys.v40954,
       maskMove1489)]⟩,
     ⟨(blockIndex 176), (blockIndex 230), mark176, mark230, template474, [
       (EN.Certificate.SharedKeys.v29110, maskMove687), (EN.Certificate.SharedKeys.v40955,
       maskMove1489)]⟩,
     ⟨(blockIndex 176), (blockIndex 231), mark176, mark231, template474, [
       (EN.Certificate.SharedKeys.v29119, maskMove687), (EN.Certificate.SharedKeys.v40960,
       maskMove1489)]⟩,
     ⟨(blockIndex 176), (blockIndex 232), mark176, mark232, template474, [
       (EN.Certificate.SharedKeys.v29120, maskMove687), (EN.Certificate.SharedKeys.v40958,
       maskMove1488)]⟩,
     ⟨(blockIndex 176), (blockIndex 233), mark176, mark233, template474, [
       (EN.Certificate.SharedKeys.v29095, maskMove687), (EN.Certificate.SharedKeys.v40957,
       maskMove1489)]⟩] (by checked_rfl)

end Representatives19936

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives19968


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0011

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0014

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 176), (blockIndex 234), mark176, mark234, template475, [
      (EN.Certificate.SharedKeys.v37252, maskMove690), (EN.Certificate.SharedKeys.v41547,
      maskMove1492)]⟩,
     ⟨(blockIndex 176), (blockIndex 235), mark176, mark235, template475, [
       (EN.Certificate.SharedKeys.v37277, maskMove690), (EN.Certificate.SharedKeys.v41556,
       maskMove1492)]⟩,
     ⟨(blockIndex 176), (blockIndex 236), mark176, mark236, template475, [
       (EN.Certificate.SharedKeys.v37273, maskMove690), (EN.Certificate.SharedKeys.v41554,
       maskMove1492)]⟩,
     ⟨(blockIndex 176), (blockIndex 237), mark176, mark237, template475, [
       (EN.Certificate.SharedKeys.v37276, maskMove690), (EN.Certificate.SharedKeys.v41551,
       maskMove1492)]⟩,
     ⟨(blockIndex 176), (blockIndex 238), mark176, mark238, template475, [
       (EN.Certificate.SharedKeys.v37271, maskMove690), (EN.Certificate.SharedKeys.v41546,
       maskMove1492)]⟩,
     ⟨(blockIndex 176), (blockIndex 239), mark176, mark239, template475, [
       (EN.Certificate.SharedKeys.v37262, maskMove690), (EN.Certificate.SharedKeys.v41548,
       maskMove1492)]⟩,
     ⟨(blockIndex 176), (blockIndex 240), mark176, mark240, template475, [
       (EN.Certificate.SharedKeys.v37279, maskMove690), (EN.Certificate.SharedKeys.v41557,
       maskMove1492)]⟩,
     ⟨(blockIndex 176), (blockIndex 241), mark176, mark241, template475, [
       (EN.Certificate.SharedKeys.v37278, maskMove690), (EN.Certificate.SharedKeys.v41552,
       maskMove1492)]⟩,
     ⟨(blockIndex 176), (blockIndex 242), mark176, mark242, template475, [
       (EN.Certificate.SharedKeys.v37274, maskMove690), (EN.Certificate.SharedKeys.v41550,
       maskMove1492)]⟩,
     ⟨(blockIndex 176), (blockIndex 243), mark176, mark243, template476, [
       (EN.Certificate.SharedKeys.v29823, maskMove699), (EN.Certificate.SharedKeys.v41005,
       maskMove1503)]⟩,
     ⟨(blockIndex 176), (blockIndex 244), mark176, mark244, template476, [
       (EN.Certificate.SharedKeys.v29829, maskMove699), (EN.Certificate.SharedKeys.v41013,
       maskMove1503)]⟩,
     ⟨(blockIndex 176), (blockIndex 245), mark176, mark245, template476, [
       (EN.Certificate.SharedKeys.v29826, maskMove699), (EN.Certificate.SharedKeys.v41011,
       maskMove1503)]⟩,
     ⟨(blockIndex 176), (blockIndex 246), mark176, mark246, template476, [
       (EN.Certificate.SharedKeys.v29820, maskMove699), (EN.Certificate.SharedKeys.v41004,
       maskMove1503)]⟩,
     ⟨(blockIndex 176), (blockIndex 247), mark176, mark247, template476, [
       (EN.Certificate.SharedKeys.v29821, maskMove699), (EN.Certificate.SharedKeys.v41006,
       maskMove1503)]⟩,
     ⟨(blockIndex 176), (blockIndex 248), mark176, mark248, template476, [
       (EN.Certificate.SharedKeys.v29822, maskMove699), (EN.Certificate.SharedKeys.v40993,
       maskMove1503)]⟩,
     ⟨(blockIndex 176), (blockIndex 249), mark176, mark249, template476, [
       (EN.Certificate.SharedKeys.v29828, maskMove699), (EN.Certificate.SharedKeys.v41014,
       maskMove1503)]⟩,
     ⟨(blockIndex 176), (blockIndex 250), mark176, mark250, template476, [
       (EN.Certificate.SharedKeys.v29830, maskMove699), (EN.Certificate.SharedKeys.v41009,
       maskMove1503)]⟩,
     ⟨(blockIndex 176), (blockIndex 251), mark176, mark251, template476, [
       (EN.Certificate.SharedKeys.v29825, maskMove699), (EN.Certificate.SharedKeys.v41008,
       maskMove1503)]⟩,
     ⟨(blockIndex 176), (blockIndex 252), mark176, mark252, template477, [
       (EN.Certificate.SharedKeys.v37397, maskMove701), (EN.Certificate.SharedKeys.v41596,
       maskMove1506)]⟩,
     ⟨(blockIndex 176), (blockIndex 253), mark176, mark253, template477, [
       (EN.Certificate.SharedKeys.v37414, maskMove702), (EN.Certificate.SharedKeys.v41605,
       maskMove1506)]⟩,
     ⟨(blockIndex 176), (blockIndex 254), mark176, mark254, template477, [
       (EN.Certificate.SharedKeys.v37410, maskMove702), (EN.Certificate.SharedKeys.v41603,
       maskMove1506)]⟩,
     ⟨(blockIndex 176), (blockIndex 255), mark176, mark255, template477, [
       (EN.Certificate.SharedKeys.v37412, maskMove702), (EN.Certificate.SharedKeys.v41600,
       maskMove1506)]⟩,
     ⟨(blockIndex 176), (blockIndex 256), mark176, mark256, template477, [
       (EN.Certificate.SharedKeys.v37406, maskMove702), (EN.Certificate.SharedKeys.v41595,
       maskMove1506)]⟩,
     ⟨(blockIndex 176), (blockIndex 257), mark176, mark257, template477, [
       (EN.Certificate.SharedKeys.v37407, maskMove701), (EN.Certificate.SharedKeys.v41597,
       maskMove1506)]⟩,
     ⟨(blockIndex 176), (blockIndex 258), mark176, mark258, template477, [
       (EN.Certificate.SharedKeys.v37395, maskMove702), (EN.Certificate.SharedKeys.v41589,
       maskMove1506)]⟩,
     ⟨(blockIndex 176), (blockIndex 259), mark176, mark259, template477, [
       (EN.Certificate.SharedKeys.v37415, maskMove702), (EN.Certificate.SharedKeys.v41606,
       maskMove1506)]⟩,
     ⟨(blockIndex 176), (blockIndex 260), mark176, mark260, template477, [
       (EN.Certificate.SharedKeys.v37413, maskMove702), (EN.Certificate.SharedKeys.v41601,
       maskMove1506)]⟩,
     ⟨(blockIndex 176), (blockIndex 261), mark176, mark261, template477, [
       (EN.Certificate.SharedKeys.v37409, maskMove702), (EN.Certificate.SharedKeys.v41599,
       maskMove1506)]⟩,
     ⟨(blockIndex 176), (blockIndex 262), mark176, mark262, template478, [
       (EN.Certificate.SharedKeys.v33376, maskMove734), (EN.Certificate.SharedKeys.v41187,
       maskMove1533)]⟩,
     ⟨(blockIndex 176), (blockIndex 263), mark176, mark263, template478, [
       (EN.Certificate.SharedKeys.v33383, maskMove734), (EN.Certificate.SharedKeys.v41194,
       maskMove1533)]⟩,
     ⟨(blockIndex 176), (blockIndex 264), mark176, mark264, template478, [
       (EN.Certificate.SharedKeys.v33379, maskMove734), (EN.Certificate.SharedKeys.v41196,
       maskMove1533)]⟩,
     ⟨(blockIndex 176), (blockIndex 265), mark176, mark265, template478, [
       (EN.Certificate.SharedKeys.v33374, maskMove734), (EN.Certificate.SharedKeys.v41186,
       maskMove1533)]⟩] (by checked_rfl)

end Representatives19968

namespace Representatives20000


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0011

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0012

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0014

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0015

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 176), (blockIndex 266), mark176, mark266, template478, [
      (EN.Certificate.SharedKeys.v33375, maskMove734), (EN.Certificate.SharedKeys.v41189,
      maskMove1533)]⟩,
     ⟨(blockIndex 176), (blockIndex 267), mark176, mark267, template478, [
       (EN.Certificate.SharedKeys.v33382, maskMove734), (EN.Certificate.SharedKeys.v41195,
       maskMove1533)]⟩,
     ⟨(blockIndex 176), (blockIndex 268), mark176, mark268, template478, [
       (EN.Certificate.SharedKeys.v33381, maskMove734), (EN.Certificate.SharedKeys.v41190,
       maskMove1533)]⟩,
     ⟨(blockIndex 176), (blockIndex 269), mark176, mark269, template478, [
       (EN.Certificate.SharedKeys.v33384, maskMove734), (EN.Certificate.SharedKeys.v41193,
       maskMove1533)]⟩,
     ⟨(blockIndex 176), (blockIndex 270), mark176, mark270, template478, [
       (EN.Certificate.SharedKeys.v33378, maskMove734), (EN.Certificate.SharedKeys.v41191,
       maskMove1533)]⟩,
     ⟨(blockIndex 176), (blockIndex 271), mark176, mark271, template479, [
       (EN.Certificate.SharedKeys.v39437, maskMove737), (EN.Certificate.SharedKeys.v41693,
       maskMove1536)]⟩,
     ⟨(blockIndex 176), (blockIndex 272), mark176, mark272, template479, [
       (EN.Certificate.SharedKeys.v39446, maskMove737), (EN.Certificate.SharedKeys.v41696,
       maskMove1536)]⟩,
     ⟨(blockIndex 176), (blockIndex 273), mark176, mark273, template479, [
       (EN.Certificate.SharedKeys.v39441, maskMove737), (EN.Certificate.SharedKeys.v41698,
       maskMove1536)]⟩,
     ⟨(blockIndex 176), (blockIndex 274), mark176, mark274, template479, [
       (EN.Certificate.SharedKeys.v39444, maskMove737), (EN.Certificate.SharedKeys.v41665,
       maskMove1536)]⟩,
     ⟨(blockIndex 176), (blockIndex 275), mark176, mark275, template479, [
       (EN.Certificate.SharedKeys.v39436, maskMove737), (EN.Certificate.SharedKeys.v41692,
       maskMove1536)]⟩,
     ⟨(blockIndex 176), (blockIndex 276), mark176, mark276, template479, [
       (EN.Certificate.SharedKeys.v39438, maskMove737), (EN.Certificate.SharedKeys.v41695,
       maskMove1536)]⟩,
     ⟨(blockIndex 176), (blockIndex 277), mark176, mark277, template479, [
       (EN.Certificate.SharedKeys.v39447, maskMove737), (EN.Certificate.SharedKeys.v41697,
       maskMove1536)]⟩,
     ⟨(blockIndex 176), (blockIndex 278), mark176, mark278, template479, [
       (EN.Certificate.SharedKeys.v39443, maskMove737), (EN.Certificate.SharedKeys.v41642,
       maskMove1536)]⟩,
     ⟨(blockIndex 176), (blockIndex 279), mark176, mark279, template479, [
       (EN.Certificate.SharedKeys.v39445, maskMove737), (EN.Certificate.SharedKeys.v41684,
       maskMove1536)]⟩,
     ⟨(blockIndex 176), (blockIndex 280), mark176, mark280, template479, [
       (EN.Certificate.SharedKeys.v39440, maskMove737), (EN.Certificate.SharedKeys.v41654,
       maskMove1536)]⟩,
     ⟨(blockIndex 176), (blockIndex 281), mark176, mark281, template480, [
       (EN.Certificate.SharedKeys.v33665, maskMove748), (EN.Certificate.SharedKeys.v41278,
       maskMove1548)]⟩,
     ⟨(blockIndex 176), (blockIndex 282), mark176, mark282, template480, [
       (EN.Certificate.SharedKeys.v33672, maskMove748), (EN.Certificate.SharedKeys.v41285,
       maskMove1548)]⟩,
     ⟨(blockIndex 176), (blockIndex 283), mark176, mark283, template480, [
       (EN.Certificate.SharedKeys.v33668, maskMove748), (EN.Certificate.SharedKeys.v41287,
       maskMove1548)]⟩,
     ⟨(blockIndex 176), (blockIndex 284), mark176, mark284, template480, [
       (EN.Certificate.SharedKeys.v33662, maskMove748), (EN.Certificate.SharedKeys.v41277,
       maskMove1548)]⟩,
     ⟨(blockIndex 176), (blockIndex 285), mark176, mark285, template480, [
       (EN.Certificate.SharedKeys.v33664, maskMove748), (EN.Certificate.SharedKeys.v41280,
       maskMove1548)]⟩,
     ⟨(blockIndex 176), (blockIndex 286), mark176, mark286, template480, [
       (EN.Certificate.SharedKeys.v33663, maskMove748), (EN.Certificate.SharedKeys.v41265,
       maskMove1548)]⟩,
     ⟨(blockIndex 176), (blockIndex 287), mark176, mark287, template480, [
       (EN.Certificate.SharedKeys.v33671, maskMove748), (EN.Certificate.SharedKeys.v41286,
       maskMove1548)]⟩,
     ⟨(blockIndex 176), (blockIndex 288), mark176, mark288, template480, [
       (EN.Certificate.SharedKeys.v33670, maskMove748), (EN.Certificate.SharedKeys.v41281,
       maskMove1548)]⟩,
     ⟨(blockIndex 176), (blockIndex 289), mark176, mark289, template480, [
       (EN.Certificate.SharedKeys.v33673, maskMove748), (EN.Certificate.SharedKeys.v41284,
       maskMove1548)]⟩,
     ⟨(blockIndex 176), (blockIndex 290), mark176, mark290, template480, [
       (EN.Certificate.SharedKeys.v33667, maskMove748), (EN.Certificate.SharedKeys.v41282,
       maskMove1548)]⟩,
     ⟨(blockIndex 176), (blockIndex 291), mark176, mark291, template481, [
       (EN.Certificate.SharedKeys.v39619, maskMove750), (EN.Certificate.SharedKeys.v41798,
       maskMove1550)]⟩,
     ⟨(blockIndex 176), (blockIndex 292), mark176, mark292, template481, [
       (EN.Certificate.SharedKeys.v39628, maskMove750), (EN.Certificate.SharedKeys.v41801,
       maskMove1550)]⟩,
     ⟨(blockIndex 176), (blockIndex 293), mark176, mark293, template481, [
       (EN.Certificate.SharedKeys.v39623, maskMove750), (EN.Certificate.SharedKeys.v41803,
       maskMove1550)]⟩,
     ⟨(blockIndex 176), (blockIndex 294), mark176, mark294, template481, [
       (EN.Certificate.SharedKeys.v39626, maskMove750), (EN.Certificate.SharedKeys.v41770,
       maskMove1550)]⟩,
     ⟨(blockIndex 176), (blockIndex 295), mark176, mark295, template481, [
       (EN.Certificate.SharedKeys.v39618, maskMove750), (EN.Certificate.SharedKeys.v41797,
       maskMove1550)]⟩,
     ⟨(blockIndex 176), (blockIndex 296), mark176, mark296, template481, [
       (EN.Certificate.SharedKeys.v39620, maskMove750), (EN.Certificate.SharedKeys.v41800,
       maskMove1550)]⟩,
     ⟨(blockIndex 176), (blockIndex 297), mark176, mark297, template481, [
       (EN.Certificate.SharedKeys.v39606, maskMove750), (EN.Certificate.SharedKeys.v41734,
       maskMove1550)]⟩] (by checked_rfl)

end Representatives20000

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives20032


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0011

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0012

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0014

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0015

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 176), (blockIndex 298), mark176, mark298, template481, [
      (EN.Certificate.SharedKeys.v39629, maskMove750), (EN.Certificate.SharedKeys.v41802,
      maskMove1550)]⟩,
     ⟨(blockIndex 176), (blockIndex 299), mark176, mark299, template481, [
       (EN.Certificate.SharedKeys.v39625, maskMove750), (EN.Certificate.SharedKeys.v41747,
       maskMove1550)]⟩,
     ⟨(blockIndex 176), (blockIndex 300), mark176, mark300, template481, [
       (EN.Certificate.SharedKeys.v39627, maskMove750), (EN.Certificate.SharedKeys.v41789,
       maskMove1550)]⟩,
     ⟨(blockIndex 176), (blockIndex 301), mark176, mark301, template481, [
       (EN.Certificate.SharedKeys.v39622, maskMove750), (EN.Certificate.SharedKeys.v41759,
       maskMove1550)]⟩,
     ⟨(blockIndex 177), (blockIndex 177), mark177, mark177, template468, [
       (EN.Certificate.SharedKeys.v20290, maskMove634), (EN.Certificate.SharedKeys.v32396,
       maskMove1425)]⟩,
     ⟨(blockIndex 177), (blockIndex 178), mark177, mark178, template468, [
       (EN.Certificate.SharedKeys.v20291, maskMove635), (EN.Certificate.SharedKeys.v32382,
       maskMove1426)]⟩,
     ⟨(blockIndex 177), (blockIndex 179), mark177, mark179, template468, [
       (EN.Certificate.SharedKeys.v20295, maskMove634), (EN.Certificate.SharedKeys.v32398,
       maskMove1425)]⟩,
     ⟨(blockIndex 177), (blockIndex 180), mark177, mark180, template468, [
       (EN.Certificate.SharedKeys.v20293, maskMove635), (EN.Certificate.SharedKeys.v32399,
       maskMove1426)]⟩,
     ⟨(blockIndex 177), (blockIndex 181), mark177, mark181, template469, [
       (EN.Certificate.SharedKeys.v28788, maskMove636), (EN.Certificate.SharedKeys.v38557,
       maskMove1427)]⟩,
     ⟨(blockIndex 177), (blockIndex 182), mark177, mark182, template469, [
       (EN.Certificate.SharedKeys.v28810, maskMove636), (EN.Certificate.SharedKeys.v38575,
       maskMove1427)]⟩,
     ⟨(blockIndex 177), (blockIndex 183), mark177, mark183, template469, [
       (EN.Certificate.SharedKeys.v28807, maskMove636), (EN.Certificate.SharedKeys.v38580,
       maskMove1427)]⟩,
     ⟨(blockIndex 177), (blockIndex 184), mark177, mark184, template469, [
       (EN.Certificate.SharedKeys.v28812, maskMove636), (EN.Certificate.SharedKeys.v38578,
       maskMove1427)]⟩,
     ⟨(blockIndex 177), (blockIndex 185), mark177, mark185, template469, [
       (EN.Certificate.SharedKeys.v28778, maskMove636), (EN.Certificate.SharedKeys.v38536,
       maskMove1427)]⟩,
     ⟨(blockIndex 177), (blockIndex 186), mark177, mark186, template469, [
       (EN.Certificate.SharedKeys.v28805, maskMove636), (EN.Certificate.SharedKeys.v38574,
       maskMove1427)]⟩,
     ⟨(blockIndex 177), (blockIndex 187), mark177, mark187, template469, [
       (EN.Certificate.SharedKeys.v28797, maskMove636), (EN.Certificate.SharedKeys.v38547,
       maskMove1427)]⟩,
     ⟨(blockIndex 177), (blockIndex 188), mark177, mark188, template469, [
       (EN.Certificate.SharedKeys.v28811, maskMove636), (EN.Certificate.SharedKeys.v38576,
       maskMove1427)]⟩,
     ⟨(blockIndex 177), (blockIndex 189), mark177, mark189, template469, [
       (EN.Certificate.SharedKeys.v28808, maskMove636), (EN.Certificate.SharedKeys.v38577,
       maskMove1427)]⟩,
     ⟨(blockIndex 177), (blockIndex 194), mark177, mark194, template470, [
       (EN.Certificate.SharedKeys.v21122, maskMove643), (EN.Certificate.SharedKeys.v33361,
       maskMove1435)]⟩,
     ⟨(blockIndex 177), (blockIndex 195), mark177, mark195, template470, [
       (EN.Certificate.SharedKeys.v21123, maskMove643), (EN.Certificate.SharedKeys.v33362,
       maskMove1435)]⟩,
     ⟨(blockIndex 177), (blockIndex 196), mark177, mark196, template470, [
       (EN.Certificate.SharedKeys.v21118, maskMove644), (EN.Certificate.SharedKeys.v33348,
       maskMove1436)]⟩,
     ⟨(blockIndex 177), (blockIndex 197), mark177, mark197, template470, [
       (EN.Certificate.SharedKeys.v21125, maskMove643), (EN.Certificate.SharedKeys.v33363,
       maskMove1435)]⟩,
     ⟨(blockIndex 177), (blockIndex 198), mark177, mark198, template471, [
       (EN.Certificate.SharedKeys.v31420, maskMove645), (EN.Certificate.SharedKeys.v39203,
       maskMove1437)]⟩,
     ⟨(blockIndex 177), (blockIndex 199), mark177, mark199, template471, [
       (EN.Certificate.SharedKeys.v31438, maskMove645), (EN.Certificate.SharedKeys.v39224,
       maskMove1437)]⟩,
     ⟨(blockIndex 177), (blockIndex 200), mark177, mark200, template471, [
       (EN.Certificate.SharedKeys.v31441, maskMove645), (EN.Certificate.SharedKeys.v39229,
       maskMove1437)]⟩,
     ⟨(blockIndex 177), (blockIndex 201), mark177, mark201, template471, [
       (EN.Certificate.SharedKeys.v31444, maskMove645), (EN.Certificate.SharedKeys.v39227,
       maskMove1437)]⟩,
     ⟨(blockIndex 177), (blockIndex 202), mark177, mark202, template471, [
       (EN.Certificate.SharedKeys.v31410, maskMove645), (EN.Certificate.SharedKeys.v39192,
       maskMove1437)]⟩,
     ⟨(blockIndex 177), (blockIndex 203), mark177, mark203, template471, [
       (EN.Certificate.SharedKeys.v31437, maskMove645), (EN.Certificate.SharedKeys.v39222,
       maskMove1437)]⟩,
     ⟨(blockIndex 177), (blockIndex 204), mark177, mark204, template471, [
       (EN.Certificate.SharedKeys.v31440, maskMove645), (EN.Certificate.SharedKeys.v39225,
       maskMove1437)]⟩,
     ⟨(blockIndex 177), (blockIndex 205), mark177, mark205, template471, [
       (EN.Certificate.SharedKeys.v31439, maskMove645), (EN.Certificate.SharedKeys.v39223,
       maskMove1437)]⟩,
     ⟨(blockIndex 177), (blockIndex 206), mark177, mark206, template471, [
       (EN.Certificate.SharedKeys.v31442, maskMove645), (EN.Certificate.SharedKeys.v39226,
       maskMove1437)]⟩,
     ⟨(blockIndex 177), (blockIndex 207), mark177, mark207, template472, [
       (EN.Certificate.SharedKeys.v21198, maskMove660), (EN.Certificate.SharedKeys.v33618,
       maskMove1456)]⟩,
     ⟨(blockIndex 177), (blockIndex 208), mark177, mark208, template472, [
       (EN.Certificate.SharedKeys.v21212, maskMove660), (EN.Certificate.SharedKeys.v33628,
       maskMove1456)]⟩] (by checked_rfl)

end Representatives20032

namespace Representatives20064


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0011

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0014

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 177), (blockIndex 209), mark177, mark209, template472, [
      (EN.Certificate.SharedKeys.v21214, maskMove660), (EN.Certificate.SharedKeys.v33632,
      maskMove1456)]⟩,
     ⟨(blockIndex 177), (blockIndex 210), mark177, mark210, template472, [
       (EN.Certificate.SharedKeys.v21190, maskMove660), (EN.Certificate.SharedKeys.v33588,
       maskMove1456)]⟩,
     ⟨(blockIndex 177), (blockIndex 211), mark177, mark211, template472, [
       (EN.Certificate.SharedKeys.v21211, maskMove660), (EN.Certificate.SharedKeys.v33626,
       maskMove1456)]⟩,
     ⟨(blockIndex 177), (blockIndex 212), mark177, mark212, template472, [
       (EN.Certificate.SharedKeys.v21198, maskMove661), (EN.Certificate.SharedKeys.v33599,
       maskMove1456)]⟩,
     ⟨(blockIndex 177), (blockIndex 213), mark177, mark213, template472, [
       (EN.Certificate.SharedKeys.v21213, maskMove660), (EN.Certificate.SharedKeys.v33629,
       maskMove1456)]⟩,
     ⟨(blockIndex 177), (blockIndex 214), mark177, mark214, template472, [
       (EN.Certificate.SharedKeys.v21212, maskMove661), (EN.Certificate.SharedKeys.v33627,
       maskMove1456)]⟩,
     ⟨(blockIndex 177), (blockIndex 215), mark177, mark215, template472, [
       (EN.Certificate.SharedKeys.v21214, maskMove661), (EN.Certificate.SharedKeys.v33630,
       maskMove1456)]⟩,
     ⟨(blockIndex 177), (blockIndex 216), mark177, mark216, template473, [
       (EN.Certificate.SharedKeys.v31553, maskMove663), (EN.Certificate.SharedKeys.v39372,
       maskMove1459)]⟩,
     ⟨(blockIndex 177), (blockIndex 217), mark177, mark217, template473, [
       (EN.Certificate.SharedKeys.v31569, maskMove663), (EN.Certificate.SharedKeys.v39393,
       maskMove1459)]⟩,
     ⟨(blockIndex 177), (blockIndex 218), mark177, mark218, template473, [
       (EN.Certificate.SharedKeys.v31571, maskMove663), (EN.Certificate.SharedKeys.v39398,
       maskMove1459)]⟩,
     ⟨(blockIndex 177), (blockIndex 219), mark177, mark219, template473, [
       (EN.Certificate.SharedKeys.v31573, maskMove663), (EN.Certificate.SharedKeys.v39396,
       maskMove1459)]⟩,
     ⟨(blockIndex 177), (blockIndex 220), mark177, mark220, template473, [
       (EN.Certificate.SharedKeys.v31544, maskMove663), (EN.Certificate.SharedKeys.v39349,
       maskMove1459)]⟩,
     ⟨(blockIndex 177), (blockIndex 221), mark177, mark221, template473, [
       (EN.Certificate.SharedKeys.v31568, maskMove663), (EN.Certificate.SharedKeys.v39391,
       maskMove1459)]⟩,
     ⟨(blockIndex 177), (blockIndex 222), mark177, mark222, template473, [
       (EN.Certificate.SharedKeys.v31553, maskMove664), (EN.Certificate.SharedKeys.v39361,
       maskMove1459)]⟩,
     ⟨(blockIndex 177), (blockIndex 223), mark177, mark223, template473, [
       (EN.Certificate.SharedKeys.v31570, maskMove663), (EN.Certificate.SharedKeys.v39394,
       maskMove1459)]⟩,
     ⟨(blockIndex 177), (blockIndex 224), mark177, mark224, template473, [
       (EN.Certificate.SharedKeys.v31569, maskMove664), (EN.Certificate.SharedKeys.v39392,
       maskMove1459)]⟩,
     ⟨(blockIndex 177), (blockIndex 225), mark177, mark225, template473, [
       (EN.Certificate.SharedKeys.v31571, maskMove664), (EN.Certificate.SharedKeys.v39395,
       maskMove1459)]⟩,
     ⟨(blockIndex 177), (blockIndex 226), mark177, mark226, template474, [
       (EN.Certificate.SharedKeys.v29111, maskMove687), (EN.Certificate.SharedKeys.v40962,
       maskMove1489)]⟩,
     ⟨(blockIndex 177), (blockIndex 227), mark177, mark227, template474, [
       (EN.Certificate.SharedKeys.v29115, maskMove687), (EN.Certificate.SharedKeys.v40970,
       maskMove1489)]⟩,
     ⟨(blockIndex 177), (blockIndex 228), mark177, mark228, template474, [
       (EN.Certificate.SharedKeys.v29085, maskMove687), (EN.Certificate.SharedKeys.v40965,
       maskMove1489)]⟩,
     ⟨(blockIndex 177), (blockIndex 229), mark177, mark229, template474, [
       (EN.Certificate.SharedKeys.v29110, maskMove687), (EN.Certificate.SharedKeys.v40955,
       maskMove1489)]⟩,
     ⟨(blockIndex 177), (blockIndex 230), mark177, mark230, template474, [
       (EN.Certificate.SharedKeys.v29109, maskMove687), (EN.Certificate.SharedKeys.v40961,
       maskMove1489)]⟩,
     ⟨(blockIndex 177), (blockIndex 231), mark177, mark231, template474, [
       (EN.Certificate.SharedKeys.v29113, maskMove687), (EN.Certificate.SharedKeys.v40969,
       maskMove1489)]⟩,
     ⟨(blockIndex 177), (blockIndex 232), mark177, mark232, template474, [
       (EN.Certificate.SharedKeys.v29114, maskMove687), (EN.Certificate.SharedKeys.v40967,
       maskMove1489)]⟩,
     ⟨(blockIndex 177), (blockIndex 233), mark177, mark233, template474, [
       (EN.Certificate.SharedKeys.v29094, maskMove687), (EN.Certificate.SharedKeys.v40964,
       maskMove1489)]⟩,
     ⟨(blockIndex 177), (blockIndex 234), mark177, mark234, template475, [
       (EN.Certificate.SharedKeys.v37251, maskMove690), (EN.Certificate.SharedKeys.v41559,
       maskMove1492)]⟩,
     ⟨(blockIndex 177), (blockIndex 235), mark177, mark235, template475, [
       (EN.Certificate.SharedKeys.v37268, maskMove690), (EN.Certificate.SharedKeys.v41574,
       maskMove1492)]⟩,
     ⟨(blockIndex 177), (blockIndex 236), mark177, mark236, template475, [
       (EN.Certificate.SharedKeys.v37264, maskMove690), (EN.Certificate.SharedKeys.v41572,
       maskMove1492)]⟩,
     ⟨(blockIndex 177), (blockIndex 237), mark177, mark237, template475, [
       (EN.Certificate.SharedKeys.v37267, maskMove690), (EN.Certificate.SharedKeys.v41563,
       maskMove1493)]⟩,
     ⟨(blockIndex 177), (blockIndex 238), mark177, mark238, template475, [
       (EN.Certificate.SharedKeys.v37262, maskMove690), (EN.Certificate.SharedKeys.v41548,
       maskMove1492)]⟩,
     ⟨(blockIndex 177), (blockIndex 239), mark177, mark239, template475, [
       (EN.Certificate.SharedKeys.v37261, maskMove690), (EN.Certificate.SharedKeys.v41568,
       maskMove1492)]⟩,
     ⟨(blockIndex 177), (blockIndex 240), mark177, mark240, template475, [
       (EN.Certificate.SharedKeys.v37270, maskMove690), (EN.Certificate.SharedKeys.v41575,
       maskMove1492)]⟩] (by checked_rfl)

end Representatives20064

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives20096


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0011

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0012

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0014

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 177), (blockIndex 241), mark177, mark241, template475, [
      (EN.Certificate.SharedKeys.v37269, maskMove690), (EN.Certificate.SharedKeys.v41570,
      maskMove1492)]⟩,
     ⟨(blockIndex 177), (blockIndex 242), mark177, mark242, template475, [
       (EN.Certificate.SharedKeys.v37265, maskMove690), (EN.Certificate.SharedKeys.v41553,
       maskMove1493)]⟩,
     ⟨(blockIndex 177), (blockIndex 243), mark177, mark243, template476, [
       (EN.Certificate.SharedKeys.v29822, maskMove698), (EN.Certificate.SharedKeys.v41016,
       maskMove1503)]⟩,
     ⟨(blockIndex 177), (blockIndex 244), mark177, mark244, template476, [
       (EN.Certificate.SharedKeys.v29830, maskMove698), (EN.Certificate.SharedKeys.v41032,
       maskMove1503)]⟩,
     ⟨(blockIndex 177), (blockIndex 245), mark177, mark245, template476, [
       (EN.Certificate.SharedKeys.v29825, maskMove698), (EN.Certificate.SharedKeys.v41030,
       maskMove1503)]⟩,
     ⟨(blockIndex 177), (blockIndex 246), mark177, mark246, template476, [
       (EN.Certificate.SharedKeys.v29821, maskMove699), (EN.Certificate.SharedKeys.v41006,
       maskMove1503)]⟩,
     ⟨(blockIndex 177), (blockIndex 247), mark177, mark247, template476, [
       (EN.Certificate.SharedKeys.v29820, maskMove698), (EN.Certificate.SharedKeys.v41025,
       maskMove1503)]⟩,
     ⟨(blockIndex 177), (blockIndex 248), mark177, mark248, template476, [
       (EN.Certificate.SharedKeys.v29823, maskMove698), (EN.Certificate.SharedKeys.v40995,
       maskMove1503)]⟩,
     ⟨(blockIndex 177), (blockIndex 249), mark177, mark249, template476, [
       (EN.Certificate.SharedKeys.v29828, maskMove698), (EN.Certificate.SharedKeys.v41033,
       maskMove1503)]⟩,
     ⟨(blockIndex 177), (blockIndex 250), mark177, mark250, template476, [
       (EN.Certificate.SharedKeys.v29829, maskMove698), (EN.Certificate.SharedKeys.v41028,
       maskMove1503)]⟩,
     ⟨(blockIndex 177), (blockIndex 251), mark177, mark251, template476, [
       (EN.Certificate.SharedKeys.v29826, maskMove698), (EN.Certificate.SharedKeys.v41027,
       maskMove1503)]⟩,
     ⟨(blockIndex 177), (blockIndex 252), mark177, mark252, template477, [
       (EN.Certificate.SharedKeys.v37395, maskMove701), (EN.Certificate.SharedKeys.v41608,
       maskMove1506)]⟩,
     ⟨(blockIndex 177), (blockIndex 253), mark177, mark253, template477, [
       (EN.Certificate.SharedKeys.v37413, maskMove701), (EN.Certificate.SharedKeys.v41623,
       maskMove1506)]⟩,
     ⟨(blockIndex 177), (blockIndex 254), mark177, mark254, template477, [
       (EN.Certificate.SharedKeys.v37409, maskMove701), (EN.Certificate.SharedKeys.v41621,
       maskMove1506)]⟩,
     ⟨(blockIndex 177), (blockIndex 255), mark177, mark255, template477, [
       (EN.Certificate.SharedKeys.v37412, maskMove701), (EN.Certificate.SharedKeys.v41612,
       maskMove1507)]⟩,
     ⟨(blockIndex 177), (blockIndex 256), mark177, mark256, template477, [
       (EN.Certificate.SharedKeys.v37407, maskMove701), (EN.Certificate.SharedKeys.v41597,
       maskMove1506)]⟩,
     ⟨(blockIndex 177), (blockIndex 257), mark177, mark257, template477, [
       (EN.Certificate.SharedKeys.v37406, maskMove701), (EN.Certificate.SharedKeys.v41617,
       maskMove1506)]⟩,
     ⟨(blockIndex 177), (blockIndex 258), mark177, mark258, template477, [
       (EN.Certificate.SharedKeys.v37397, maskMove702), (EN.Certificate.SharedKeys.v41591,
       maskMove1506)]⟩,
     ⟨(blockIndex 177), (blockIndex 259), mark177, mark259, template477, [
       (EN.Certificate.SharedKeys.v37415, maskMove701), (EN.Certificate.SharedKeys.v41624,
       maskMove1506)]⟩,
     ⟨(blockIndex 177), (blockIndex 260), mark177, mark260, template477, [
       (EN.Certificate.SharedKeys.v37414, maskMove701), (EN.Certificate.SharedKeys.v41619,
       maskMove1506)]⟩,
     ⟨(blockIndex 177), (blockIndex 261), mark177, mark261, template477, [
       (EN.Certificate.SharedKeys.v37410, maskMove701), (EN.Certificate.SharedKeys.v41602,
       maskMove1507)]⟩,
     ⟨(blockIndex 177), (blockIndex 262), mark177, mark262, template478, [
       (EN.Certificate.SharedKeys.v33386, maskMove734), (EN.Certificate.SharedKeys.v41200,
       maskMove1533)]⟩,
     ⟨(blockIndex 177), (blockIndex 263), mark177, mark263, template478, [
       (EN.Certificate.SharedKeys.v33393, maskMove734), (EN.Certificate.SharedKeys.v41224,
       maskMove1533)]⟩,
     ⟨(blockIndex 177), (blockIndex 264), mark177, mark264, template478, [
       (EN.Certificate.SharedKeys.v33389, maskMove734), (EN.Certificate.SharedKeys.v41226,
       maskMove1533)]⟩,
     ⟨(blockIndex 177), (blockIndex 265), mark177, mark265, template478, [
       (EN.Certificate.SharedKeys.v33375, maskMove734), (EN.Certificate.SharedKeys.v41189,
       maskMove1533)]⟩,
     ⟨(blockIndex 177), (blockIndex 266), mark177, mark266, template478, [
       (EN.Certificate.SharedKeys.v33385, maskMove734), (EN.Certificate.SharedKeys.v41219,
       maskMove1533)]⟩,
     ⟨(blockIndex 177), (blockIndex 267), mark177, mark267, template478, [
       (EN.Certificate.SharedKeys.v33392, maskMove734), (EN.Certificate.SharedKeys.v41225,
       maskMove1533)]⟩,
     ⟨(blockIndex 177), (blockIndex 268), mark177, mark268, template478, [
       (EN.Certificate.SharedKeys.v33391, maskMove734), (EN.Certificate.SharedKeys.v41220,
       maskMove1533)]⟩,
     ⟨(blockIndex 177), (blockIndex 269), mark177, mark269, template478, [
       (EN.Certificate.SharedKeys.v33394, maskMove734), (EN.Certificate.SharedKeys.v41223,
       maskMove1533)]⟩,
     ⟨(blockIndex 177), (blockIndex 270), mark177, mark270, template478, [
       (EN.Certificate.SharedKeys.v33388, maskMove734), (EN.Certificate.SharedKeys.v41221,
       maskMove1533)]⟩,
     ⟨(blockIndex 177), (blockIndex 271), mark177, mark271, template479, [
       (EN.Certificate.SharedKeys.v39449, maskMove737), (EN.Certificate.SharedKeys.v41702,
       maskMove1536)]⟩,
     ⟨(blockIndex 177), (blockIndex 272), mark177, mark272, template479, [
       (EN.Certificate.SharedKeys.v39467, maskMove737), (EN.Certificate.SharedKeys.v41714,
       maskMove1536)]⟩] (by checked_rfl)

end Representatives20096

namespace Representatives20128


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0011

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0012

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0014

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0015

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 177), (blockIndex 273), mark177, mark273, template479, [
      (EN.Certificate.SharedKeys.v39462, maskMove737), (EN.Certificate.SharedKeys.v41716,
      maskMove1536)]⟩,
     ⟨(blockIndex 177), (blockIndex 274), mark177, mark274, template479, [
       (EN.Certificate.SharedKeys.v39465, maskMove737), (EN.Certificate.SharedKeys.v41668,
       maskMove1536)]⟩,
     ⟨(blockIndex 177), (blockIndex 275), mark177, mark275, template479, [
       (EN.Certificate.SharedKeys.v39438, maskMove737), (EN.Certificate.SharedKeys.v41695,
       maskMove1536)]⟩,
     ⟨(blockIndex 177), (blockIndex 276), mark177, mark276, template479, [
       (EN.Certificate.SharedKeys.v39459, maskMove737), (EN.Certificate.SharedKeys.v41713,
       maskMove1536)]⟩,
     ⟨(blockIndex 177), (blockIndex 277), mark177, mark277, template479, [
       (EN.Certificate.SharedKeys.v39468, maskMove737), (EN.Certificate.SharedKeys.v41715,
       maskMove1536)]⟩,
     ⟨(blockIndex 177), (blockIndex 278), mark177, mark278, template479, [
       (EN.Certificate.SharedKeys.v39464, maskMove737), (EN.Certificate.SharedKeys.v41645,
       maskMove1536)]⟩,
     ⟨(blockIndex 177), (blockIndex 279), mark177, mark279, template479, [
       (EN.Certificate.SharedKeys.v39466, maskMove737), (EN.Certificate.SharedKeys.v41687,
       maskMove1536)]⟩,
     ⟨(blockIndex 177), (blockIndex 280), mark177, mark280, template479, [
       (EN.Certificate.SharedKeys.v39461, maskMove737), (EN.Certificate.SharedKeys.v41657,
       maskMove1536)]⟩,
     ⟨(blockIndex 177), (blockIndex 281), mark177, mark281, template480, [
       (EN.Certificate.SharedKeys.v33686, maskMove748), (EN.Certificate.SharedKeys.v41291,
       maskMove1548)]⟩,
     ⟨(blockIndex 177), (blockIndex 282), mark177, mark282, template480, [
       (EN.Certificate.SharedKeys.v33693, maskMove748), (EN.Certificate.SharedKeys.v41315,
       maskMove1548)]⟩,
     ⟨(blockIndex 177), (blockIndex 283), mark177, mark283, template480, [
       (EN.Certificate.SharedKeys.v33689, maskMove748), (EN.Certificate.SharedKeys.v41317,
       maskMove1548)]⟩,
     ⟨(blockIndex 177), (blockIndex 284), mark177, mark284, template480, [
       (EN.Certificate.SharedKeys.v33664, maskMove748), (EN.Certificate.SharedKeys.v41280,
       maskMove1548)]⟩,
     ⟨(blockIndex 177), (blockIndex 285), mark177, mark285, template480, [
       (EN.Certificate.SharedKeys.v33685, maskMove748), (EN.Certificate.SharedKeys.v41310,
       maskMove1548)]⟩,
     ⟨(blockIndex 177), (blockIndex 286), mark177, mark286, template480, [
       (EN.Certificate.SharedKeys.v33675, maskMove748), (EN.Certificate.SharedKeys.v41268,
       maskMove1548)]⟩,
     ⟨(blockIndex 177), (blockIndex 287), mark177, mark287, template480, [
       (EN.Certificate.SharedKeys.v33692, maskMove748), (EN.Certificate.SharedKeys.v41316,
       maskMove1548)]⟩,
     ⟨(blockIndex 177), (blockIndex 288), mark177, mark288, template480, [
       (EN.Certificate.SharedKeys.v33691, maskMove748), (EN.Certificate.SharedKeys.v41311,
       maskMove1548)]⟩,
     ⟨(blockIndex 177), (blockIndex 289), mark177, mark289, template480, [
       (EN.Certificate.SharedKeys.v33694, maskMove748), (EN.Certificate.SharedKeys.v41314,
       maskMove1548)]⟩,
     ⟨(blockIndex 177), (blockIndex 290), mark177, mark290, template480, [
       (EN.Certificate.SharedKeys.v33688, maskMove748), (EN.Certificate.SharedKeys.v41312,
       maskMove1548)]⟩,
     ⟨(blockIndex 177), (blockIndex 291), mark177, mark291, template481, [
       (EN.Certificate.SharedKeys.v39631, maskMove750), (EN.Certificate.SharedKeys.v41807,
       maskMove1550)]⟩,
     ⟨(blockIndex 177), (blockIndex 292), mark177, mark292, template481, [
       (EN.Certificate.SharedKeys.v39649, maskMove750), (EN.Certificate.SharedKeys.v41819,
       maskMove1550)]⟩,
     ⟨(blockIndex 177), (blockIndex 293), mark177, mark293, template481, [
       (EN.Certificate.SharedKeys.v39644, maskMove750), (EN.Certificate.SharedKeys.v41821,
       maskMove1550)]⟩,
     ⟨(blockIndex 177), (blockIndex 294), mark177, mark294, template481, [
       (EN.Certificate.SharedKeys.v39647, maskMove750), (EN.Certificate.SharedKeys.v41773,
       maskMove1550)]⟩,
     ⟨(blockIndex 177), (blockIndex 295), mark177, mark295, template481, [
       (EN.Certificate.SharedKeys.v39620, maskMove750), (EN.Certificate.SharedKeys.v41800,
       maskMove1550)]⟩,
     ⟨(blockIndex 177), (blockIndex 296), mark177, mark296, template481, [
       (EN.Certificate.SharedKeys.v39641, maskMove750), (EN.Certificate.SharedKeys.v41818,
       maskMove1550)]⟩,
     ⟨(blockIndex 177), (blockIndex 297), mark177, mark297, template481, [
       (EN.Certificate.SharedKeys.v39608, maskMove750), (EN.Certificate.SharedKeys.v41737,
       maskMove1550)]⟩,
     ⟨(blockIndex 177), (blockIndex 298), mark177, mark298, template481, [
       (EN.Certificate.SharedKeys.v39650, maskMove750), (EN.Certificate.SharedKeys.v41820,
       maskMove1550)]⟩,
     ⟨(blockIndex 177), (blockIndex 299), mark177, mark299, template481, [
       (EN.Certificate.SharedKeys.v39646, maskMove750), (EN.Certificate.SharedKeys.v41750,
       maskMove1550)]⟩,
     ⟨(blockIndex 177), (blockIndex 300), mark177, mark300, template481, [
       (EN.Certificate.SharedKeys.v39648, maskMove750), (EN.Certificate.SharedKeys.v41792,
       maskMove1550)]⟩,
     ⟨(blockIndex 177), (blockIndex 301), mark177, mark301, template481, [
       (EN.Certificate.SharedKeys.v39643, maskMove750), (EN.Certificate.SharedKeys.v41762,
       maskMove1550)]⟩,
     ⟨(blockIndex 178), (blockIndex 178), mark178, mark178, template468, [
       (EN.Certificate.SharedKeys.v20297, maskMove634), (EN.Certificate.SharedKeys.v32380,
       maskMove1425)]⟩,
     ⟨(blockIndex 178), (blockIndex 179), mark178, mark179, template468, [
       (EN.Certificate.SharedKeys.v20302, maskMove634), (EN.Certificate.SharedKeys.v32384,
       maskMove1425)]⟩,
     ⟨(blockIndex 178), (blockIndex 180), mark178, mark180, template468, [
       (EN.Certificate.SharedKeys.v20300, maskMove634), (EN.Certificate.SharedKeys.v32386,
       maskMove1425)]⟩] (by checked_rfl)

end Representatives20128

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives20160


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0011

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0014

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 178), (blockIndex 181), mark178, mark181, template469, [
      (EN.Certificate.SharedKeys.v28789, maskMove636), (EN.Certificate.SharedKeys.v38556,
      maskMove1427)]⟩,
     ⟨(blockIndex 178), (blockIndex 182), mark178, mark182, template469, [
       (EN.Certificate.SharedKeys.v28817, maskMove636), (EN.Certificate.SharedKeys.v38567,
       maskMove1427)]⟩,
     ⟨(blockIndex 178), (blockIndex 183), mark178, mark183, template469, [
       (EN.Certificate.SharedKeys.v28814, maskMove636), (EN.Certificate.SharedKeys.v38572,
       maskMove1427)]⟩,
     ⟨(blockIndex 178), (blockIndex 184), mark178, mark184, template469, [
       (EN.Certificate.SharedKeys.v28819, maskMove636), (EN.Certificate.SharedKeys.v38570,
       maskMove1427)]⟩,
     ⟨(blockIndex 178), (blockIndex 185), mark178, mark185, template469, [
       (EN.Certificate.SharedKeys.v28779, maskMove636), (EN.Certificate.SharedKeys.v38535,
       maskMove1427)]⟩,
     ⟨(blockIndex 178), (blockIndex 186), mark178, mark186, template469, [
       (EN.Certificate.SharedKeys.v28806, maskMove636), (EN.Certificate.SharedKeys.v38566,
       maskMove1427)]⟩,
     ⟨(blockIndex 178), (blockIndex 187), mark178, mark187, template469, [
       (EN.Certificate.SharedKeys.v28798, maskMove636), (EN.Certificate.SharedKeys.v38546,
       maskMove1427)]⟩,
     ⟨(blockIndex 178), (blockIndex 188), mark178, mark188, template469, [
       (EN.Certificate.SharedKeys.v28818, maskMove636), (EN.Certificate.SharedKeys.v38568,
       maskMove1427)]⟩,
     ⟨(blockIndex 178), (blockIndex 189), mark178, mark189, template469, [
       (EN.Certificate.SharedKeys.v28815, maskMove636), (EN.Certificate.SharedKeys.v38569,
       maskMove1427)]⟩,
     ⟨(blockIndex 178), (blockIndex 194), mark178, mark194, template470, [
       (EN.Certificate.SharedKeys.v21116, maskMove643), (EN.Certificate.SharedKeys.v33345,
       maskMove1435)]⟩,
     ⟨(blockIndex 178), (blockIndex 196), mark178, mark196, template470, [
       (EN.Certificate.SharedKeys.v21117, maskMove643), (EN.Certificate.SharedKeys.v33346,
       maskMove1435)]⟩,
     ⟨(blockIndex 178), (blockIndex 197), mark178, mark197, template470, [
       (EN.Certificate.SharedKeys.v21120, maskMove643), (EN.Certificate.SharedKeys.v33349,
       maskMove1435)]⟩,
     ⟨(blockIndex 178), (blockIndex 198), mark178, mark198, template471, [
       (EN.Certificate.SharedKeys.v31419, maskMove645), (EN.Certificate.SharedKeys.v39202,
       maskMove1437)]⟩,
     ⟨(blockIndex 178), (blockIndex 199), mark178, mark199, template471, [
       (EN.Certificate.SharedKeys.v31430, maskMove645), (EN.Certificate.SharedKeys.v39215,
       maskMove1437)]⟩,
     ⟨(blockIndex 178), (blockIndex 200), mark178, mark200, template471, [
       (EN.Certificate.SharedKeys.v31433, maskMove645), (EN.Certificate.SharedKeys.v39220,
       maskMove1437)]⟩,
     ⟨(blockIndex 178), (blockIndex 201), mark178, mark201, template471, [
       (EN.Certificate.SharedKeys.v31436, maskMove645), (EN.Certificate.SharedKeys.v39218,
       maskMove1437)]⟩,
     ⟨(blockIndex 178), (blockIndex 202), mark178, mark202, template471, [
       (EN.Certificate.SharedKeys.v31409, maskMove645), (EN.Certificate.SharedKeys.v39191,
       maskMove1437)]⟩,
     ⟨(blockIndex 178), (blockIndex 203), mark178, mark203, template471, [
       (EN.Certificate.SharedKeys.v31429, maskMove645), (EN.Certificate.SharedKeys.v39213,
       maskMove1437)]⟩,
     ⟨(blockIndex 178), (blockIndex 204), mark178, mark204, template471, [
       (EN.Certificate.SharedKeys.v31432, maskMove645), (EN.Certificate.SharedKeys.v39216,
       maskMove1437)]⟩,
     ⟨(blockIndex 178), (blockIndex 205), mark178, mark205, template471, [
       (EN.Certificate.SharedKeys.v31431, maskMove645), (EN.Certificate.SharedKeys.v39214,
       maskMove1437)]⟩,
     ⟨(blockIndex 178), (blockIndex 206), mark178, mark206, template471, [
       (EN.Certificate.SharedKeys.v31434, maskMove645), (EN.Certificate.SharedKeys.v39217,
       maskMove1437)]⟩,
     ⟨(blockIndex 178), (blockIndex 207), mark178, mark207, template472, [
       (EN.Certificate.SharedKeys.v21197, maskMove660), (EN.Certificate.SharedKeys.v33608,
       maskMove1456)]⟩,
     ⟨(blockIndex 178), (blockIndex 208), mark178, mark208, template472, [
       (EN.Certificate.SharedKeys.v21207, maskMove660), (EN.Certificate.SharedKeys.v33611,
       maskMove1456)]⟩,
     ⟨(blockIndex 178), (blockIndex 209), mark178, mark209, template472, [
       (EN.Certificate.SharedKeys.v21209, maskMove660), (EN.Certificate.SharedKeys.v33615,
       maskMove1456)]⟩,
     ⟨(blockIndex 178), (blockIndex 210), mark178, mark210, template472, [
       (EN.Certificate.SharedKeys.v21189, maskMove660), (EN.Certificate.SharedKeys.v33586,
       maskMove1456)]⟩,
     ⟨(blockIndex 178), (blockIndex 211), mark178, mark211, template472, [
       (EN.Certificate.SharedKeys.v21206, maskMove660), (EN.Certificate.SharedKeys.v33609,
       maskMove1456)]⟩,
     ⟨(blockIndex 178), (blockIndex 212), mark178, mark212, template472, [
       (EN.Certificate.SharedKeys.v21197, maskMove661), (EN.Certificate.SharedKeys.v33597,
       maskMove1456)]⟩,
     ⟨(blockIndex 178), (blockIndex 213), mark178, mark213, template472, [
       (EN.Certificate.SharedKeys.v21208, maskMove660), (EN.Certificate.SharedKeys.v33612,
       maskMove1456)]⟩,
     ⟨(blockIndex 178), (blockIndex 214), mark178, mark214, template472, [
       (EN.Certificate.SharedKeys.v21207, maskMove661), (EN.Certificate.SharedKeys.v33610,
       maskMove1456)]⟩,
     ⟨(blockIndex 178), (blockIndex 215), mark178, mark215, template472, [
       (EN.Certificate.SharedKeys.v21209, maskMove661), (EN.Certificate.SharedKeys.v33613,
       maskMove1456)]⟩,
     ⟨(blockIndex 178), (blockIndex 216), mark178, mark216, template473, [
       (EN.Certificate.SharedKeys.v31552, maskMove663), (EN.Certificate.SharedKeys.v39371,
       maskMove1459)]⟩,
     ⟨(blockIndex 178), (blockIndex 217), mark178, mark217, template473, [
       (EN.Certificate.SharedKeys.v31563, maskMove663), (EN.Certificate.SharedKeys.v39384,
       maskMove1459)]⟩] (by checked_rfl)

end Representatives20160

namespace Representatives20192


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0011

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0014

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 178), (blockIndex 218), mark178, mark218, template473, [
      (EN.Certificate.SharedKeys.v31565, maskMove663), (EN.Certificate.SharedKeys.v39389,
      maskMove1459)]⟩,
     ⟨(blockIndex 178), (blockIndex 219), mark178, mark219, template473, [
       (EN.Certificate.SharedKeys.v31567, maskMove663), (EN.Certificate.SharedKeys.v39387,
       maskMove1459)]⟩,
     ⟨(blockIndex 178), (blockIndex 220), mark178, mark220, template473, [
       (EN.Certificate.SharedKeys.v31543, maskMove663), (EN.Certificate.SharedKeys.v39348,
       maskMove1459)]⟩,
     ⟨(blockIndex 178), (blockIndex 221), mark178, mark221, template473, [
       (EN.Certificate.SharedKeys.v31562, maskMove663), (EN.Certificate.SharedKeys.v39382,
       maskMove1459)]⟩,
     ⟨(blockIndex 178), (blockIndex 222), mark178, mark222, template473, [
       (EN.Certificate.SharedKeys.v31552, maskMove664), (EN.Certificate.SharedKeys.v39360,
       maskMove1459)]⟩,
     ⟨(blockIndex 178), (blockIndex 223), mark178, mark223, template473, [
       (EN.Certificate.SharedKeys.v31564, maskMove663), (EN.Certificate.SharedKeys.v39385,
       maskMove1459)]⟩,
     ⟨(blockIndex 178), (blockIndex 224), mark178, mark224, template473, [
       (EN.Certificate.SharedKeys.v31563, maskMove664), (EN.Certificate.SharedKeys.v39383,
       maskMove1459)]⟩,
     ⟨(blockIndex 178), (blockIndex 225), mark178, mark225, template473, [
       (EN.Certificate.SharedKeys.v31565, maskMove664), (EN.Certificate.SharedKeys.v39386,
       maskMove1459)]⟩,
     ⟨(blockIndex 178), (blockIndex 226), mark178, mark226, template474, [
       (EN.Certificate.SharedKeys.v29123, maskMove687), (EN.Certificate.SharedKeys.v40963,
       maskMove1488)]⟩,
     ⟨(blockIndex 178), (blockIndex 227), mark178, mark227, template474, [
       (EN.Certificate.SharedKeys.v29130, maskMove687), (EN.Certificate.SharedKeys.v40975,
       maskMove1488)]⟩,
     ⟨(blockIndex 178), (blockIndex 228), mark178, mark228, template474, [
       (EN.Certificate.SharedKeys.v29088, maskMove687), (EN.Certificate.SharedKeys.v40973,
       maskMove1489)]⟩,
     ⟨(blockIndex 178), (blockIndex 229), mark178, mark229, template474, [
       (EN.Certificate.SharedKeys.v29118, maskMove687), (EN.Certificate.SharedKeys.v40956,
       maskMove1489)]⟩,
     ⟨(blockIndex 178), (blockIndex 230), mark178, mark230, template474, [
       (EN.Certificate.SharedKeys.v29112, maskMove687), (EN.Certificate.SharedKeys.v40963,
       maskMove1489)]⟩,
     ⟨(blockIndex 178), (blockIndex 231), mark178, mark231, template474, [
       (EN.Certificate.SharedKeys.v29128, maskMove687), (EN.Certificate.SharedKeys.v40975,
       maskMove1489)]⟩,
     ⟨(blockIndex 178), (blockIndex 232), mark178, mark232, template474, [
       (EN.Certificate.SharedKeys.v29129, maskMove687), (EN.Certificate.SharedKeys.v40973,
       maskMove1488)]⟩,
     ⟨(blockIndex 178), (blockIndex 233), mark178, mark233, template474, [
       (EN.Certificate.SharedKeys.v29097, maskMove687), (EN.Certificate.SharedKeys.v40972,
       maskMove1489)]⟩,
     ⟨(blockIndex 178), (blockIndex 234), mark178, mark234, template475, [
       (EN.Certificate.SharedKeys.v37253, maskMove690), (EN.Certificate.SharedKeys.v41560,
       maskMove1492)]⟩,
     ⟨(blockIndex 178), (blockIndex 235), mark178, mark235, template475, [
       (EN.Certificate.SharedKeys.v37285, maskMove690), (EN.Certificate.SharedKeys.v41580,
       maskMove1492)]⟩,
     ⟨(blockIndex 178), (blockIndex 236), mark178, mark236, template475, [
       (EN.Certificate.SharedKeys.v37281, maskMove690), (EN.Certificate.SharedKeys.v41578,
       maskMove1492)]⟩,
     ⟨(blockIndex 178), (blockIndex 237), mark178, mark237, template475, [
       (EN.Certificate.SharedKeys.v37284, maskMove690), (EN.Certificate.SharedKeys.v41562,
       maskMove1493)]⟩,
     ⟨(blockIndex 178), (blockIndex 238), mark178, mark238, template475, [
       (EN.Certificate.SharedKeys.v37272, maskMove690), (EN.Certificate.SharedKeys.v41549,
       maskMove1492)]⟩,
     ⟨(blockIndex 178), (blockIndex 239), mark178, mark239, template475, [
       (EN.Certificate.SharedKeys.v37263, maskMove690), (EN.Certificate.SharedKeys.v41569,
       maskMove1492)]⟩,
     ⟨(blockIndex 178), (blockIndex 240), mark178, mark240, template475, [
       (EN.Certificate.SharedKeys.v37287, maskMove690), (EN.Certificate.SharedKeys.v41581,
       maskMove1492)]⟩,
     ⟨(blockIndex 178), (blockIndex 241), mark178, mark241, template475, [
       (EN.Certificate.SharedKeys.v37286, maskMove690), (EN.Certificate.SharedKeys.v41577,
       maskMove1492)]⟩,
     ⟨(blockIndex 178), (blockIndex 242), mark178, mark242, template475, [
       (EN.Certificate.SharedKeys.v37282, maskMove690), (EN.Certificate.SharedKeys.v41552,
       maskMove1493)]⟩,
     ⟨(blockIndex 178), (blockIndex 243), mark178, mark243, template476, [
       (EN.Certificate.SharedKeys.v29833, maskMove698), (EN.Certificate.SharedKeys.v41017,
       maskMove1503)]⟩,
     ⟨(blockIndex 178), (blockIndex 244), mark178, mark244, template476, [
       (EN.Certificate.SharedKeys.v29844, maskMove699), (EN.Certificate.SharedKeys.v41040,
       maskMove1503)]⟩,
     ⟨(blockIndex 178), (blockIndex 245), mark178, mark245, template476, [
       (EN.Certificate.SharedKeys.v29841, maskMove698), (EN.Certificate.SharedKeys.v41038,
       maskMove1503)]⟩,
     ⟨(blockIndex 178), (blockIndex 246), mark178, mark246, template476, [
       (EN.Certificate.SharedKeys.v29824, maskMove699), (EN.Certificate.SharedKeys.v41007,
       maskMove1503)]⟩,
     ⟨(blockIndex 178), (blockIndex 247), mark178, mark247, template476, [
       (EN.Certificate.SharedKeys.v29824, maskMove698), (EN.Certificate.SharedKeys.v41026,
       maskMove1503)]⟩,
     ⟨(blockIndex 178), (blockIndex 248), mark178, mark248, template476, [
       (EN.Certificate.SharedKeys.v29833, maskMove699), (EN.Certificate.SharedKeys.v40996,
       maskMove1503)]⟩,
     ⟨(blockIndex 178), (blockIndex 249), mark178, mark249, template476, [
       (EN.Certificate.SharedKeys.v29843, maskMove699), (EN.Certificate.SharedKeys.v41041,
       maskMove1503)]⟩] (by checked_rfl)

end Representatives20192

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives20224


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0011

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0012

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0014

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0015

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 178), (blockIndex 250), mark178, mark250, template476, [
      (EN.Certificate.SharedKeys.v29844, maskMove698), (EN.Certificate.SharedKeys.v41036,
      maskMove1503)]⟩,
     ⟨(blockIndex 178), (blockIndex 251), mark178, mark251, template476, [
       (EN.Certificate.SharedKeys.v29841, maskMove699), (EN.Certificate.SharedKeys.v41035,
       maskMove1503)]⟩,
     ⟨(blockIndex 178), (blockIndex 252), mark178, mark252, template477, [
       (EN.Certificate.SharedKeys.v37398, maskMove701), (EN.Certificate.SharedKeys.v41609,
       maskMove1506)]⟩,
     ⟨(blockIndex 178), (blockIndex 253), mark178, mark253, template477, [
       (EN.Certificate.SharedKeys.v37420, maskMove701), (EN.Certificate.SharedKeys.v41629,
       maskMove1506)]⟩,
     ⟨(blockIndex 178), (blockIndex 254), mark178, mark254, template477, [
       (EN.Certificate.SharedKeys.v37417, maskMove701), (EN.Certificate.SharedKeys.v41627,
       maskMove1506)]⟩,
     ⟨(blockIndex 178), (blockIndex 255), mark178, mark255, template477, [
       (EN.Certificate.SharedKeys.v37419, maskMove701), (EN.Certificate.SharedKeys.v41611,
       maskMove1507)]⟩,
     ⟨(blockIndex 178), (blockIndex 256), mark178, mark256, template477, [
       (EN.Certificate.SharedKeys.v37408, maskMove702), (EN.Certificate.SharedKeys.v41598,
       maskMove1506)]⟩,
     ⟨(blockIndex 178), (blockIndex 257), mark178, mark257, template477, [
       (EN.Certificate.SharedKeys.v37408, maskMove701), (EN.Certificate.SharedKeys.v41618,
       maskMove1506)]⟩,
     ⟨(blockIndex 178), (blockIndex 258), mark178, mark258, template477, [
       (EN.Certificate.SharedKeys.v37398, maskMove702), (EN.Certificate.SharedKeys.v41592,
       maskMove1506)]⟩,
     ⟨(blockIndex 178), (blockIndex 259), mark178, mark259, template477, [
       (EN.Certificate.SharedKeys.v37421, maskMove701), (EN.Certificate.SharedKeys.v41630,
       maskMove1506)]⟩,
     ⟨(blockIndex 178), (blockIndex 260), mark178, mark260, template477, [
       (EN.Certificate.SharedKeys.v37420, maskMove702), (EN.Certificate.SharedKeys.v41626,
       maskMove1506)]⟩,
     ⟨(blockIndex 178), (blockIndex 261), mark178, mark261, template477, [
       (EN.Certificate.SharedKeys.v37417, maskMove702), (EN.Certificate.SharedKeys.v41601,
       maskMove1507)]⟩,
     ⟨(blockIndex 178), (blockIndex 262), mark178, mark262, template478, [
       (EN.Certificate.SharedKeys.v33396, maskMove734), (EN.Certificate.SharedKeys.v41199,
       maskMove1533)]⟩,
     ⟨(blockIndex 178), (blockIndex 263), mark178, mark263, template478, [
       (EN.Certificate.SharedKeys.v33410, maskMove734), (EN.Certificate.SharedKeys.v41215,
       maskMove1533)]⟩,
     ⟨(blockIndex 178), (blockIndex 264), mark178, mark264, template478, [
       (EN.Certificate.SharedKeys.v33406, maskMove734), (EN.Certificate.SharedKeys.v41217,
       maskMove1533)]⟩,
     ⟨(blockIndex 178), (blockIndex 265), mark178, mark265, template478, [
       (EN.Certificate.SharedKeys.v33377, maskMove734), (EN.Certificate.SharedKeys.v41188,
       maskMove1533)]⟩,
     ⟨(blockIndex 178), (blockIndex 266), mark178, mark266, template478, [
       (EN.Certificate.SharedKeys.v33387, maskMove734), (EN.Certificate.SharedKeys.v41210,
       maskMove1533)]⟩,
     ⟨(blockIndex 178), (blockIndex 267), mark178, mark267, template478, [
       (EN.Certificate.SharedKeys.v33409, maskMove734), (EN.Certificate.SharedKeys.v41216,
       maskMove1533)]⟩,
     ⟨(blockIndex 178), (blockIndex 268), mark178, mark268, template478, [
       (EN.Certificate.SharedKeys.v33408, maskMove734), (EN.Certificate.SharedKeys.v41211,
       maskMove1533)]⟩,
     ⟨(blockIndex 178), (blockIndex 269), mark178, mark269, template478, [
       (EN.Certificate.SharedKeys.v33411, maskMove734), (EN.Certificate.SharedKeys.v41214,
       maskMove1533)]⟩,
     ⟨(blockIndex 178), (blockIndex 270), mark178, mark270, template478, [
       (EN.Certificate.SharedKeys.v33405, maskMove734), (EN.Certificate.SharedKeys.v41212,
       maskMove1533)]⟩,
     ⟨(blockIndex 178), (blockIndex 271), mark178, mark271, template479, [
       (EN.Certificate.SharedKeys.v39450, maskMove737), (EN.Certificate.SharedKeys.v41701,
       maskMove1536)]⟩,
     ⟨(blockIndex 178), (blockIndex 272), mark178, mark272, template479, [
       (EN.Certificate.SharedKeys.v39476, maskMove737), (EN.Certificate.SharedKeys.v41709,
       maskMove1536)]⟩,
     ⟨(blockIndex 178), (blockIndex 273), mark178, mark273, template479, [
       (EN.Certificate.SharedKeys.v39471, maskMove737), (EN.Certificate.SharedKeys.v41711,
       maskMove1536)]⟩,
     ⟨(blockIndex 178), (blockIndex 274), mark178, mark274, template479, [
       (EN.Certificate.SharedKeys.v39474, maskMove737), (EN.Certificate.SharedKeys.v41667,
       maskMove1536)]⟩,
     ⟨(blockIndex 178), (blockIndex 275), mark178, mark275, template479, [
       (EN.Certificate.SharedKeys.v39439, maskMove737), (EN.Certificate.SharedKeys.v41694,
       maskMove1536)]⟩,
     ⟨(blockIndex 178), (blockIndex 276), mark178, mark276, template479, [
       (EN.Certificate.SharedKeys.v39460, maskMove737), (EN.Certificate.SharedKeys.v41708,
       maskMove1536)]⟩,
     ⟨(blockIndex 178), (blockIndex 277), mark178, mark277, template479, [
       (EN.Certificate.SharedKeys.v39477, maskMove737), (EN.Certificate.SharedKeys.v41710,
       maskMove1536)]⟩,
     ⟨(blockIndex 178), (blockIndex 278), mark178, mark278, template479, [
       (EN.Certificate.SharedKeys.v39473, maskMove737), (EN.Certificate.SharedKeys.v41644,
       maskMove1536)]⟩,
     ⟨(blockIndex 178), (blockIndex 279), mark178, mark279, template479, [
       (EN.Certificate.SharedKeys.v39475, maskMove737), (EN.Certificate.SharedKeys.v41686,
       maskMove1536)]⟩,
     ⟨(blockIndex 178), (blockIndex 280), mark178, mark280, template479, [
       (EN.Certificate.SharedKeys.v39470, maskMove737), (EN.Certificate.SharedKeys.v41656,
       maskMove1536)]⟩,
     ⟨(blockIndex 178), (blockIndex 281), mark178, mark281, template480, [
       (EN.Certificate.SharedKeys.v33696, maskMove748), (EN.Certificate.SharedKeys.v41290,
       maskMove1548)]⟩] (by checked_rfl)

end Representatives20224

namespace Representatives20256


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0005

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0011

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0012

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0014

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0015

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 178), (blockIndex 282), mark178, mark282, template480, [
      (EN.Certificate.SharedKeys.v33710, maskMove748), (EN.Certificate.SharedKeys.v41306,
      maskMove1548)]⟩,
     ⟨(blockIndex 178), (blockIndex 283), mark178, mark283, template480, [
       (EN.Certificate.SharedKeys.v33706, maskMove748), (EN.Certificate.SharedKeys.v41308,
       maskMove1548)]⟩,
     ⟨(blockIndex 178), (blockIndex 284), mark178, mark284, template480, [
       (EN.Certificate.SharedKeys.v33666, maskMove748), (EN.Certificate.SharedKeys.v41279,
       maskMove1548)]⟩,
     ⟨(blockIndex 178), (blockIndex 285), mark178, mark285, template480, [
       (EN.Certificate.SharedKeys.v33687, maskMove748), (EN.Certificate.SharedKeys.v41301,
       maskMove1548)]⟩,
     ⟨(blockIndex 178), (blockIndex 286), mark178, mark286, template480, [
       (EN.Certificate.SharedKeys.v33677, maskMove748), (EN.Certificate.SharedKeys.v41267,
       maskMove1548)]⟩,
     ⟨(blockIndex 178), (blockIndex 287), mark178, mark287, template480, [
       (EN.Certificate.SharedKeys.v33709, maskMove748), (EN.Certificate.SharedKeys.v41307,
       maskMove1548)]⟩,
     ⟨(blockIndex 178), (blockIndex 288), mark178, mark288, template480, [
       (EN.Certificate.SharedKeys.v33708, maskMove748), (EN.Certificate.SharedKeys.v41302,
       maskMove1548)]⟩,
     ⟨(blockIndex 178), (blockIndex 289), mark178, mark289, template480, [
       (EN.Certificate.SharedKeys.v33711, maskMove748), (EN.Certificate.SharedKeys.v41305,
       maskMove1548)]⟩,
     ⟨(blockIndex 178), (blockIndex 290), mark178, mark290, template480, [
       (EN.Certificate.SharedKeys.v33705, maskMove748), (EN.Certificate.SharedKeys.v41303,
       maskMove1548)]⟩,
     ⟨(blockIndex 178), (blockIndex 291), mark178, mark291, template481, [
       (EN.Certificate.SharedKeys.v39632, maskMove750), (EN.Certificate.SharedKeys.v41806,
       maskMove1550)]⟩,
     ⟨(blockIndex 178), (blockIndex 292), mark178, mark292, template481, [
       (EN.Certificate.SharedKeys.v39658, maskMove750), (EN.Certificate.SharedKeys.v41814,
       maskMove1550)]⟩,
     ⟨(blockIndex 178), (blockIndex 293), mark178, mark293, template481, [
       (EN.Certificate.SharedKeys.v39653, maskMove750), (EN.Certificate.SharedKeys.v41816,
       maskMove1550)]⟩,
     ⟨(blockIndex 178), (blockIndex 294), mark178, mark294, template481, [
       (EN.Certificate.SharedKeys.v39656, maskMove750), (EN.Certificate.SharedKeys.v41772,
       maskMove1550)]⟩,
     ⟨(blockIndex 178), (blockIndex 295), mark178, mark295, template481, [
       (EN.Certificate.SharedKeys.v39621, maskMove750), (EN.Certificate.SharedKeys.v41799,
       maskMove1550)]⟩,
     ⟨(blockIndex 178), (blockIndex 296), mark178, mark296, template481, [
       (EN.Certificate.SharedKeys.v39642, maskMove750), (EN.Certificate.SharedKeys.v41813,
       maskMove1550)]⟩,
     ⟨(blockIndex 178), (blockIndex 297), mark178, mark297, template481, [
       (EN.Certificate.SharedKeys.v39609, maskMove750), (EN.Certificate.SharedKeys.v41736,
       maskMove1550)]⟩,
     ⟨(blockIndex 178), (blockIndex 298), mark178, mark298, template481, [
       (EN.Certificate.SharedKeys.v39659, maskMove750), (EN.Certificate.SharedKeys.v41815,
       maskMove1550)]⟩,
     ⟨(blockIndex 178), (blockIndex 299), mark178, mark299, template481, [
       (EN.Certificate.SharedKeys.v39655, maskMove750), (EN.Certificate.SharedKeys.v41749,
       maskMove1550)]⟩,
     ⟨(blockIndex 178), (blockIndex 300), mark178, mark300, template481, [
       (EN.Certificate.SharedKeys.v39657, maskMove750), (EN.Certificate.SharedKeys.v41791,
       maskMove1550)]⟩,
     ⟨(blockIndex 178), (blockIndex 301), mark178, mark301, template481, [
       (EN.Certificate.SharedKeys.v39652, maskMove750), (EN.Certificate.SharedKeys.v41761,
       maskMove1550)]⟩,
     ⟨(blockIndex 179), (blockIndex 179), mark179, mark179, template468, [
       (EN.Certificate.SharedKeys.v20313, maskMove634), (EN.Certificate.SharedKeys.v32407,
       maskMove1425)]⟩,
     ⟨(blockIndex 179), (blockIndex 180), mark179, mark180, template468, [
       (EN.Certificate.SharedKeys.v20310, maskMove635), (EN.Certificate.SharedKeys.v32408,
       maskMove1426)]⟩,
     ⟨(blockIndex 179), (blockIndex 181), mark179, mark181, template469, [
       (EN.Certificate.SharedKeys.v28794, maskMove636), (EN.Certificate.SharedKeys.v38559,
       maskMove1427)]⟩,
     ⟨(blockIndex 179), (blockIndex 182), mark179, mark182, template469, [
       (EN.Certificate.SharedKeys.v28836, maskMove636), (EN.Certificate.SharedKeys.v38583,
       maskMove1427)]⟩,
     ⟨(blockIndex 179), (blockIndex 183), mark179, mark183, template469, [
       (EN.Certificate.SharedKeys.v28824, maskMove636), (EN.Certificate.SharedKeys.v38593,
       maskMove1427)]⟩,
     ⟨(blockIndex 179), (blockIndex 184), mark179, mark184, template469, [
       (EN.Certificate.SharedKeys.v28839, maskMove636), (EN.Certificate.SharedKeys.v38591,
       maskMove1427)]⟩,
     ⟨(blockIndex 179), (blockIndex 185), mark179, mark185, template469, [
       (EN.Certificate.SharedKeys.v28784, maskMove636), (EN.Certificate.SharedKeys.v38538,
       maskMove1427)]⟩,
     ⟨(blockIndex 179), (blockIndex 186), mark179, mark186, template469, [
       (EN.Certificate.SharedKeys.v28811, maskMove636), (EN.Certificate.SharedKeys.v38576,
       maskMove1427)]⟩,
     ⟨(blockIndex 179), (blockIndex 187), mark179, mark187, template469, [
       (EN.Certificate.SharedKeys.v28803, maskMove636), (EN.Certificate.SharedKeys.v38549,
       maskMove1427)]⟩,
     ⟨(blockIndex 179), (blockIndex 188), mark179, mark188, template469, [
       (EN.Certificate.SharedKeys.v28838, maskMove636), (EN.Certificate.SharedKeys.v38589,
       maskMove1427)]⟩,
     ⟨(blockIndex 179), (blockIndex 189), mark179, mark189, template469, [
       (EN.Certificate.SharedKeys.v28829, maskMove636), (EN.Certificate.SharedKeys.v38590,
       maskMove1427)]⟩,
     ⟨(blockIndex 179), (blockIndex 194), mark179, mark194, template470, [
       (EN.Certificate.SharedKeys.v21123, maskMove643), (EN.Certificate.SharedKeys.v33362,
       maskMove1435)]⟩] (by checked_rfl)

end Representatives20256

end EN.Certificate.ReplayFlagActions.Block339
end
end
end
end
