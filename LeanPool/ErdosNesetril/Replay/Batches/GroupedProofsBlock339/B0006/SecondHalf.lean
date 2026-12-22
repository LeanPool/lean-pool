/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Replay.Batches.GroupedProofsBlock339.B0006.FirstHalf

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
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part060
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part067
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0048115
public import LeanPool.ErdosNesetril.Certificate.ReplayFastTargetImages
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0048565
public import LeanPool.ErdosNesetril.Certificate.ReplayRepresentativeBuilders
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock339FlagMarksPart.B0000
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock339MaskMovesPart.B0000
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock339MaskMovesPart.B0001
public import LeanPool.ErdosNesetril.Replay.Batches.FlagBlock339TemplatesPart.B0000
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0044539
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0045055
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0048627
public import LeanPool.ErdosNesetril.Replay.Keys.P037
public import LeanPool.ErdosNesetril.Replay.Keys.P038
public import LeanPool.ErdosNesetril.Replay.Keys.P041
public import LeanPool.ErdosNesetril.Replay.Keys.P044
public import LeanPool.ErdosNesetril.Replay.Keys.P045
public import LeanPool.ErdosNesetril.Replay.Keys.P050
public import LeanPool.ErdosNesetril.Replay.Keys.P051
public import LeanPool.ErdosNesetril.Replay.Keys.P052
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0044287
public import LeanPool.ErdosNesetril.Certificate.ReplayFlagActions.Block339.FlagMarks.Part012
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part019
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part010
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part018
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part025
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part032
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum5
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum6
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size5Part002
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part005
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part007
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part008
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part010
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part011
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part053
public import LeanPool.ErdosNesetril.Replay.Keys.P012
public import LeanPool.ErdosNesetril.Replay.Keys.P029
public import LeanPool.ErdosNesetril.Replay.Keys.P030
public import LeanPool.ErdosNesetril.Replay.Keys.P032
public import LeanPool.ErdosNesetril.Replay.Keys.P034
public import LeanPool.ErdosNesetril.Replay.Keys.P039
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part008
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part039
public import LeanPool.ErdosNesetril.Replay.Keys.P010
public import LeanPool.ErdosNesetril.Replay.Keys.P025
public import LeanPool.ErdosNesetril.Replay.Keys.P026
public import LeanPool.ErdosNesetril.Replay.Keys.P031
public import LeanPool.ErdosNesetril.Replay.Keys.P040
public import LeanPool.ErdosNesetril.Replay.Keys.P046
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts7Part075
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0044470
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0048754
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0048694
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0048828
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0048892
public import LeanPool.ErdosNesetril.Replay.Keys.P013
public import LeanPool.ErdosNesetril.Replay.Keys.P042
public import LeanPool.ErdosNesetril.Replay.Keys.P043
public import LeanPool.ErdosNesetril.Replay.Keys.P048
public import LeanPool.ErdosNesetril.Replay.Keys.P053
public import LeanPool.ErdosNesetril.Replay.Keys.P055
public import LeanPool.ErdosNesetril.Replay.Keys.P056
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0048756
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0044536
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0044539
public import LeanPool.ErdosNesetril.Replay.Keys.P049
public import LeanPool.ErdosNesetril.Replay.Keys.P054
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0058935
public import LeanPool.ErdosNesetril.Replay.Keys.P057
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0061176
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0065468
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0111991
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0111981
public import LeanPool.ErdosNesetril.Replay.Keys.P035
public import LeanPool.ErdosNesetril.Replay.Keys.P036
public import LeanPool.ErdosNesetril.Replay.Keys.P060
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part012
public import LeanPool.ErdosNesetril.Certificate.ReplayCatalogueKeys.Size6Part013
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0113657
public import LeanPool.ErdosNesetril.Certificate.ReplayFastImages.Mask0114034
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0114040
public import LeanPool.ErdosNesetril.Replay.Keys.P017
public import LeanPool.ErdosNesetril.Replay.Keys.P047
public import LeanPool.ErdosNesetril.Replay.Keys.P062
public import LeanPool.ErdosNesetril.Replay.Keys.P063
public import LeanPool.ErdosNesetril.Replay.Keys.P064
public import LeanPool.ErdosNesetril.Replay.Keys.P061
public import LeanPool.ErdosNesetril.Replay.Keys.P065
public import LeanPool.ErdosNesetril.Certificate.ReplayTargetKeys.Mask0040698
public import LeanPool.ErdosNesetril.Replay.Keys.P018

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

namespace Representatives13312


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0010

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 100), (blockIndex 121), mark100, mark121, template340, [
      (EN.Certificate.SharedKeys.v26431, maskMove244), (EN.Certificate.SharedKeys.v36782,
      maskMove974)]⟩,
     ⟨(blockIndex 100), (blockIndex 122), mark100, mark122, template340, [
       (EN.Certificate.SharedKeys.v26436, maskMove244), (EN.Certificate.SharedKeys.v36787,
       maskMove974)]⟩,
     ⟨(blockIndex 100), (blockIndex 123), mark100, mark123, template340, [
       (EN.Certificate.SharedKeys.v26434, maskMove244), (EN.Certificate.SharedKeys.v36785,
       maskMove974)]⟩,
     ⟨(blockIndex 100), (blockIndex 124), mark100, mark124, template341, [
       (EN.Certificate.SharedKeys.v26840, maskMove245), (EN.Certificate.SharedKeys.v36865,
       maskMove975)]⟩,
     ⟨(blockIndex 100), (blockIndex 125), mark100, mark125, template341, [
       (EN.Certificate.SharedKeys.v26850, maskMove245), (EN.Certificate.SharedKeys.v36875,
       maskMove975)]⟩,
     ⟨(blockIndex 100), (blockIndex 126), mark100, mark126, template341, [
       (EN.Certificate.SharedKeys.v26852, maskMove245), (EN.Certificate.SharedKeys.v36876,
       maskMove975)]⟩,
     ⟨(blockIndex 100), (blockIndex 127), mark100, mark127, template341, [
       (EN.Certificate.SharedKeys.v26851, maskMove245), (EN.Certificate.SharedKeys.v36865,
       maskMove976)]⟩,
     ⟨(blockIndex 100), (blockIndex 128), mark100, mark128, template341, [
       (EN.Certificate.SharedKeys.v26857, maskMove245), (EN.Certificate.SharedKeys.v36880,
       maskMove975)]⟩,
     ⟨(blockIndex 100), (blockIndex 129), mark100, mark129, template341, [
       (EN.Certificate.SharedKeys.v26853, maskMove245), (EN.Certificate.SharedKeys.v36877,
       maskMove975)]⟩,
     ⟨(blockIndex 100), (blockIndex 130), mark100, mark130, template341, [
       (EN.Certificate.SharedKeys.v26854, maskMove245), (EN.Certificate.SharedKeys.v36878,
       maskMove975)]⟩,
     ⟨(blockIndex 100), (blockIndex 131), mark100, mark131, template341, [
       (EN.Certificate.SharedKeys.v26859, maskMove245), (EN.Certificate.SharedKeys.v36880,
       maskMove976)]⟩,
     ⟨(blockIndex 100), (blockIndex 132), mark100, mark132, template341, [
       (EN.Certificate.SharedKeys.v26855, maskMove245), (EN.Certificate.SharedKeys.v36877,
       maskMove976)]⟩,
     ⟨(blockIndex 100), (blockIndex 133), mark100, mark133, template342, [
       (EN.Certificate.SharedKeys.v28208, maskMove263), (EN.Certificate.SharedKeys.v37874,
       maskMove995)]⟩,
     ⟨(blockIndex 100), (blockIndex 134), mark100, mark134, template342, [
       (EN.Certificate.SharedKeys.v28250, maskMove263), (EN.Certificate.SharedKeys.v37882,
       maskMove995)]⟩,
     ⟨(blockIndex 100), (blockIndex 135), mark100, mark135, template342, [
       (EN.Certificate.SharedKeys.v28251, maskMove263), (EN.Certificate.SharedKeys.v37883,
       maskMove995)]⟩,
     ⟨(blockIndex 100), (blockIndex 136), mark100, mark136, template342, [
       (EN.Certificate.SharedKeys.v28217, maskMove263), (EN.Certificate.SharedKeys.v37885,
       maskMove995)]⟩,
     ⟨(blockIndex 100), (blockIndex 137), mark100, mark137, template342, [
       (EN.Certificate.SharedKeys.v28198, maskMove263), (EN.Certificate.SharedKeys.v37884,
       maskMove995)]⟩,
     ⟨(blockIndex 100), (blockIndex 138), mark100, mark138, template342, [
       (EN.Certificate.SharedKeys.v28225, maskMove263), (EN.Certificate.SharedKeys.v37884,
       maskMove996)]⟩,
     ⟨(blockIndex 100), (blockIndex 139), mark100, mark139, template342, [
       (EN.Certificate.SharedKeys.v28238, maskMove263), (EN.Certificate.SharedKeys.v37888,
       maskMove995)]⟩,
     ⟨(blockIndex 100), (blockIndex 140), mark100, mark140, template342, [
       (EN.Certificate.SharedKeys.v28252, maskMove263), (EN.Certificate.SharedKeys.v37888,
       maskMove996)]⟩,
     ⟨(blockIndex 100), (blockIndex 141), mark100, mark141, template342, [
       (EN.Certificate.SharedKeys.v28243, maskMove263), (EN.Certificate.SharedKeys.v37887,
       maskMove995)]⟩,
     ⟨(blockIndex 100), (blockIndex 142), mark100, mark142, template343, [
       (EN.Certificate.SharedKeys.v30777, maskMove265), (EN.Certificate.SharedKeys.v37926,
       maskMove1001)]⟩,
     ⟨(blockIndex 100), (blockIndex 143), mark100, mark143, template343, [
       (EN.Certificate.SharedKeys.v30785, maskMove265), (EN.Certificate.SharedKeys.v37937,
       maskMove1001)]⟩,
     ⟨(blockIndex 100), (blockIndex 144), mark100, mark144, template343, [
       (EN.Certificate.SharedKeys.v30787, maskMove265), (EN.Certificate.SharedKeys.v37938,
       maskMove1001)]⟩,
     ⟨(blockIndex 100), (blockIndex 145), mark100, mark145, template343, [
       (EN.Certificate.SharedKeys.v30786, maskMove265), (EN.Certificate.SharedKeys.v37926,
       maskMove1002)]⟩,
     ⟨(blockIndex 100), (blockIndex 146), mark100, mark146, template343, [
       (EN.Certificate.SharedKeys.v30789, maskMove265), (EN.Certificate.SharedKeys.v37941,
       maskMove1001)]⟩,
     ⟨(blockIndex 100), (blockIndex 147), mark100, mark147, template343, [
       (EN.Certificate.SharedKeys.v30788, maskMove265), (EN.Certificate.SharedKeys.v37940,
       maskMove1001)]⟩,
     ⟨(blockIndex 100), (blockIndex 148), mark100, mark148, template343, [
       (EN.Certificate.SharedKeys.v30790, maskMove265), (EN.Certificate.SharedKeys.v37939,
       maskMove1001)]⟩,
     ⟨(blockIndex 100), (blockIndex 149), mark100, mark149, template343, [
       (EN.Certificate.SharedKeys.v30792, maskMove265), (EN.Certificate.SharedKeys.v37943,
       maskMove1001)]⟩,
     ⟨(blockIndex 100), (blockIndex 150), mark100, mark150, template343, [
       (EN.Certificate.SharedKeys.v30795, maskMove265), (EN.Certificate.SharedKeys.v37941,
       maskMove1002)]⟩,
     ⟨(blockIndex 100), (blockIndex 151), mark100, mark151, template343, [
       (EN.Certificate.SharedKeys.v30793, maskMove265), (EN.Certificate.SharedKeys.v37940,
       maskMove1002)]⟩,
     ⟨(blockIndex 100), (blockIndex 152), mark100, mark152, template344, [
       (EN.Certificate.SharedKeys.v08664, maskMove22)]⟩] (by checked_rfl)

end Representatives13312

namespace Representatives13344


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0010

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 100), (blockIndex 153), mark100, mark153, template345, [
      (EN.Certificate.SharedKeys.v26531, maskMove369), (EN.Certificate.SharedKeys.v38257,
      maskMove1121)]⟩,
     ⟨(blockIndex 100), (blockIndex 154), mark100, mark154, template344, [
       (EN.Certificate.SharedKeys.v08713, maskMove22)]⟩,
     ⟨(blockIndex 100), (blockIndex 155), mark100, mark155, template345, [
       (EN.Certificate.SharedKeys.v26541, maskMove369), (EN.Certificate.SharedKeys.v38266,
       maskMove1121)]⟩,
     ⟨(blockIndex 100), (blockIndex 156), mark100, mark156, template344, [
       (EN.Certificate.SharedKeys.v08720, maskMove22)]⟩,
     ⟨(blockIndex 100), (blockIndex 157), mark100, mark157, template345, [
       (EN.Certificate.SharedKeys.v26505, maskMove369), (EN.Certificate.SharedKeys.v38267,
       maskMove1121)]⟩,
     ⟨(blockIndex 100), (blockIndex 158), mark100, mark158, template344, [
       (EN.Certificate.SharedKeys.v08734, maskMove22)]⟩,
     ⟨(blockIndex 100), (blockIndex 159), mark100, mark159, template345, [
       (EN.Certificate.SharedKeys.v26526, maskMove369), (EN.Certificate.SharedKeys.v38271,
       maskMove1121)]⟩,
     ⟨(blockIndex 100), (blockIndex 160), mark100, mark160, template344, [
       (EN.Certificate.SharedKeys.v08727, maskMove22)]⟩,
     ⟨(blockIndex 100), (blockIndex 161), mark100, mark161, template345, [
       (EN.Certificate.SharedKeys.v26520, maskMove369), (EN.Certificate.SharedKeys.v38270,
       maskMove1121)]⟩,
     ⟨(blockIndex 100), (blockIndex 162), mark100, mark162, template344, [
       (EN.Certificate.SharedKeys.v08748, maskMove22)]⟩,
     ⟨(blockIndex 100), (blockIndex 163), mark100, mark163, template345, [
       (EN.Certificate.SharedKeys.v26538, maskMove369), (EN.Certificate.SharedKeys.v38273,
       maskMove1121)]⟩,
     ⟨(blockIndex 100), (blockIndex 164), mark100, mark164, template345, [
       (EN.Certificate.SharedKeys.v26513, maskMove369), (EN.Certificate.SharedKeys.v38269,
       maskMove1121)]⟩,
     ⟨(blockIndex 100), (blockIndex 165), mark100, mark165, template346, [
       (EN.Certificate.SharedKeys.v32097, maskMove372), (EN.Certificate.SharedKeys.v38299,
       maskMove1125)]⟩,
     ⟨(blockIndex 100), (blockIndex 166), mark100, mark166, template346, [
       (EN.Certificate.SharedKeys.v32125, maskMove372), (EN.Certificate.SharedKeys.v38308,
       maskMove1125)]⟩,
     ⟨(blockIndex 100), (blockIndex 167), mark100, mark167, template346, [
       (EN.Certificate.SharedKeys.v32123, maskMove372), (EN.Certificate.SharedKeys.v38309,
       maskMove1125)]⟩,
     ⟨(blockIndex 100), (blockIndex 168), mark100, mark168, template346, [
       (EN.Certificate.SharedKeys.v32123, maskMove373), (EN.Certificate.SharedKeys.v38289,
       maskMove1125)]⟩,
     ⟨(blockIndex 100), (blockIndex 169), mark100, mark169, template346, [
       (EN.Certificate.SharedKeys.v32104, maskMove372), (EN.Certificate.SharedKeys.v38314,
       maskMove1125)]⟩,
     ⟨(blockIndex 100), (blockIndex 170), mark100, mark170, template346, [
       (EN.Certificate.SharedKeys.v32089, maskMove372), (EN.Certificate.SharedKeys.v38312,
       maskMove1125)]⟩,
     ⟨(blockIndex 100), (blockIndex 171), mark100, mark171, template346, [
       (EN.Certificate.SharedKeys.v32115, maskMove372), (EN.Certificate.SharedKeys.v38316,
       maskMove1125)]⟩,
     ⟨(blockIndex 100), (blockIndex 172), mark100, mark172, template346, [
       (EN.Certificate.SharedKeys.v32126, maskMove372), (EN.Certificate.SharedKeys.v38311,
       maskMove1125)]⟩,
     ⟨(blockIndex 100), (blockIndex 173), mark100, mark173, template347, [
       (EN.Certificate.SharedKeys.v27653, maskMove382), (EN.Certificate.SharedKeys.v38797,
       maskMove1132)]⟩,
     ⟨(blockIndex 100), (blockIndex 174), mark100, mark174, template347, [
       (EN.Certificate.SharedKeys.v27689, maskMove382), (EN.Certificate.SharedKeys.v38807,
       maskMove1132)]⟩,
     ⟨(blockIndex 100), (blockIndex 175), mark100, mark175, template347, [
       (EN.Certificate.SharedKeys.v27686, maskMove382), (EN.Certificate.SharedKeys.v38808,
       maskMove1132)]⟩,
     ⟨(blockIndex 100), (blockIndex 176), mark100, mark176, template347, [
       (EN.Certificate.SharedKeys.v27661, maskMove382), (EN.Certificate.SharedKeys.v38813,
       maskMove1132)]⟩,
     ⟨(blockIndex 100), (blockIndex 177), mark100, mark177, template347, [
       (EN.Certificate.SharedKeys.v27644, maskMove382), (EN.Certificate.SharedKeys.v38811,
       maskMove1132)]⟩,
     ⟨(blockIndex 100), (blockIndex 178), mark100, mark178, template347, [
       (EN.Certificate.SharedKeys.v27668, maskMove382), (EN.Certificate.SharedKeys.v38800,
       maskMove1133)]⟩,
     ⟨(blockIndex 100), (blockIndex 179), mark100, mark179, template347, [
       (EN.Certificate.SharedKeys.v27679, maskMove382), (EN.Certificate.SharedKeys.v38815,
       maskMove1132)]⟩,
     ⟨(blockIndex 100), (blockIndex 180), mark100, mark180, template347, [
       (EN.Certificate.SharedKeys.v27688, maskMove382), (EN.Certificate.SharedKeys.v38810,
       maskMove1132)]⟩,
     ⟨(blockIndex 100), (blockIndex 181), mark100, mark181, template348, [
       (EN.Certificate.SharedKeys.v32284, maskMove385), (EN.Certificate.SharedKeys.v38840,
       maskMove1135)]⟩,
     ⟨(blockIndex 100), (blockIndex 182), mark100, mark182, template348, [
       (EN.Certificate.SharedKeys.v32328, maskMove385), (EN.Certificate.SharedKeys.v38850,
       maskMove1135)]⟩,
     ⟨(blockIndex 100), (blockIndex 183), mark100, mark183, template348, [
       (EN.Certificate.SharedKeys.v32326, maskMove385), (EN.Certificate.SharedKeys.v38851,
       maskMove1135)]⟩,
     ⟨(blockIndex 100), (blockIndex 184), mark100, mark184, template348, [
       (EN.Certificate.SharedKeys.v32323, maskMove385), (EN.Certificate.SharedKeys.v38834,
       maskMove1135)]⟩] (by checked_rfl)

end Representatives13344

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives13376


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0010

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 100), (blockIndex 185), mark100, mark185, template348, [
      (EN.Certificate.SharedKeys.v32301, maskMove385), (EN.Certificate.SharedKeys.v38856,
      maskMove1135)]⟩,
     ⟨(blockIndex 100), (blockIndex 186), mark100, mark186, template348, [
       (EN.Certificate.SharedKeys.v32274, maskMove385), (EN.Certificate.SharedKeys.v38854,
       maskMove1135)]⟩,
     ⟨(blockIndex 100), (blockIndex 187), mark100, mark187, template348, [
       (EN.Certificate.SharedKeys.v32293, maskMove385), (EN.Certificate.SharedKeys.v38843,
       maskMove1136)]⟩,
     ⟨(blockIndex 100), (blockIndex 188), mark100, mark188, template348, [
       (EN.Certificate.SharedKeys.v32314, maskMove385), (EN.Certificate.SharedKeys.v38858,
       maskMove1135)]⟩,
     ⟨(blockIndex 100), (blockIndex 189), mark100, mark189, template348, [
       (EN.Certificate.SharedKeys.v32329, maskMove385), (EN.Certificate.SharedKeys.v38853,
       maskMove1135)]⟩,
     ⟨(blockIndex 100), (blockIndex 190), mark100, mark190, template349, [
       (EN.Certificate.SharedKeys.v32235, maskMove420), (EN.Certificate.SharedKeys.v39154,
       maskMove1159)]⟩,
     ⟨(blockIndex 100), (blockIndex 191), mark100, mark191, template349, [
       (EN.Certificate.SharedKeys.v32229, maskMove420), (EN.Certificate.SharedKeys.v39161,
       maskMove1159)]⟩,
     ⟨(blockIndex 100), (blockIndex 192), mark100, mark192, template349, [
       (EN.Certificate.SharedKeys.v32231, maskMove420), (EN.Certificate.SharedKeys.v39162,
       maskMove1159)]⟩,
     ⟨(blockIndex 100), (blockIndex 193), mark100, mark193, template349, [
       (EN.Certificate.SharedKeys.v32212, maskMove420), (EN.Certificate.SharedKeys.v39164,
       maskMove1159)]⟩,
     ⟨(blockIndex 100), (blockIndex 194), mark100, mark194, template349, [
       (EN.Certificate.SharedKeys.v32233, maskMove420), (EN.Certificate.SharedKeys.v39163,
       maskMove1159)]⟩,
     ⟨(blockIndex 100), (blockIndex 195), mark100, mark195, template349, [
       (EN.Certificate.SharedKeys.v32221, maskMove420), (EN.Certificate.SharedKeys.v39166,
       maskMove1159)]⟩,
     ⟨(blockIndex 100), (blockIndex 196), mark100, mark196, template349, [
       (EN.Certificate.SharedKeys.v32230, maskMove420), (EN.Certificate.SharedKeys.v39127,
       maskMove1159)]⟩,
     ⟨(blockIndex 100), (blockIndex 197), mark100, mark197, template349, [
       (EN.Certificate.SharedKeys.v32232, maskMove420), (EN.Certificate.SharedKeys.v39146,
       maskMove1159)]⟩,
     ⟨(blockIndex 100), (blockIndex 198), mark100, mark198, template350, [
       (EN.Certificate.SharedKeys.v38158, maskMove423), (EN.Certificate.SharedKeys.v39232,
       maskMove1162)]⟩,
     ⟨(blockIndex 100), (blockIndex 199), mark100, mark199, template350, [
       (EN.Certificate.SharedKeys.v38162, maskMove423), (EN.Certificate.SharedKeys.v39239,
       maskMove1162)]⟩,
     ⟨(blockIndex 100), (blockIndex 200), mark100, mark200, template350, [
       (EN.Certificate.SharedKeys.v38163, maskMove423), (EN.Certificate.SharedKeys.v39240,
       maskMove1162)]⟩,
     ⟨(blockIndex 100), (blockIndex 201), mark100, mark201, template350, [
       (EN.Certificate.SharedKeys.v38148, maskMove423), (EN.Certificate.SharedKeys.v39194,
       maskMove1162)]⟩,
     ⟨(blockIndex 100), (blockIndex 202), mark100, mark202, template350, [
       (EN.Certificate.SharedKeys.v38166, maskMove424), (EN.Certificate.SharedKeys.v39242,
       maskMove1162)]⟩,
     ⟨(blockIndex 100), (blockIndex 203), mark100, mark203, template350, [
       (EN.Certificate.SharedKeys.v38153, maskMove424), (EN.Certificate.SharedKeys.v39241,
       maskMove1162)]⟩,
     ⟨(blockIndex 100), (blockIndex 204), mark100, mark204, template350, [
       (EN.Certificate.SharedKeys.v38168, maskMove423), (EN.Certificate.SharedKeys.v39244,
       maskMove1162)]⟩,
     ⟨(blockIndex 100), (blockIndex 205), mark100, mark205, template350, [
       (EN.Certificate.SharedKeys.v38164, maskMove423), (EN.Certificate.SharedKeys.v39205,
       maskMove1162)]⟩,
     ⟨(blockIndex 100), (blockIndex 206), mark100, mark206, template350, [
       (EN.Certificate.SharedKeys.v38165, maskMove423), (EN.Certificate.SharedKeys.v39224,
       maskMove1162)]⟩,
     ⟨(blockIndex 100), (blockIndex 207), mark100, mark207, template351, [
       (EN.Certificate.SharedKeys.v35027, maskMove437), (EN.Certificate.SharedKeys.v39310,
       maskMove1179)]⟩,
     ⟨(blockIndex 100), (blockIndex 208), mark100, mark208, template351, [
       (EN.Certificate.SharedKeys.v35036, maskMove437), (EN.Certificate.SharedKeys.v39317,
       maskMove1179)]⟩,
     ⟨(blockIndex 100), (blockIndex 209), mark100, mark209, template351, [
       (EN.Certificate.SharedKeys.v35038, maskMove437), (EN.Certificate.SharedKeys.v39318,
       maskMove1179)]⟩,
     ⟨(blockIndex 100), (blockIndex 210), mark100, mark210, template351, [
       (EN.Certificate.SharedKeys.v35008, maskMove437), (EN.Certificate.SharedKeys.v39320,
       maskMove1179)]⟩,
     ⟨(blockIndex 100), (blockIndex 211), mark100, mark211, template351, [
       (EN.Certificate.SharedKeys.v35015, maskMove437), (EN.Certificate.SharedKeys.v39319,
       maskMove1179)]⟩,
     ⟨(blockIndex 100), (blockIndex 212), mark100, mark212, template351, [
       (EN.Certificate.SharedKeys.v35028, maskMove438), (EN.Certificate.SharedKeys.v39272,
       maskMove1179)]⟩,
     ⟨(blockIndex 100), (blockIndex 213), mark100, mark213, template351, [
       (EN.Certificate.SharedKeys.v35033, maskMove437), (EN.Certificate.SharedKeys.v39322,
       maskMove1179)]⟩,
     ⟨(blockIndex 100), (blockIndex 214), mark100, mark214, template351, [
       (EN.Certificate.SharedKeys.v35037, maskMove437), (EN.Certificate.SharedKeys.v39283,
       maskMove1179)]⟩,
     ⟨(blockIndex 100), (blockIndex 215), mark100, mark215, template351, [
       (EN.Certificate.SharedKeys.v35039, maskMove437), (EN.Certificate.SharedKeys.v39302,
       maskMove1179)]⟩,
     ⟨(blockIndex 100), (blockIndex 216), mark100, mark216, template352, [
       (EN.Certificate.SharedKeys.v38198, maskMove440), (EN.Certificate.SharedKeys.v39401,
       maskMove1184)]⟩] (by checked_rfl)

end Representatives13376

namespace Representatives13408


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
    [⟨(blockIndex 100), (blockIndex 217), mark100, mark217, template352, [
      (EN.Certificate.SharedKeys.v38227, maskMove440), (EN.Certificate.SharedKeys.v39408,
      maskMove1184)]⟩,
     ⟨(blockIndex 100), (blockIndex 218), mark100, mark218, template352, [
       (EN.Certificate.SharedKeys.v38228, maskMove440), (EN.Certificate.SharedKeys.v39409,
       maskMove1184)]⟩,
     ⟨(blockIndex 100), (blockIndex 219), mark100, mark219, template352, [
       (EN.Certificate.SharedKeys.v38225, maskMove440), (EN.Certificate.SharedKeys.v39351,
       maskMove1184)]⟩,
     ⟨(blockIndex 100), (blockIndex 220), mark100, mark220, template352, [
       (EN.Certificate.SharedKeys.v38207, maskMove440), (EN.Certificate.SharedKeys.v39411,
       maskMove1184)]⟩,
     ⟨(blockIndex 100), (blockIndex 221), mark100, mark221, template352, [
       (EN.Certificate.SharedKeys.v38189, maskMove440), (EN.Certificate.SharedKeys.v39410,
       maskMove1184)]⟩,
     ⟨(blockIndex 100), (blockIndex 222), mark100, mark222, template352, [
       (EN.Certificate.SharedKeys.v38200, maskMove441), (EN.Certificate.SharedKeys.v39363,
       maskMove1184)]⟩,
     ⟨(blockIndex 100), (blockIndex 223), mark100, mark223, template352, [
       (EN.Certificate.SharedKeys.v38218, maskMove440), (EN.Certificate.SharedKeys.v39413,
       maskMove1184)]⟩,
     ⟨(blockIndex 100), (blockIndex 224), mark100, mark224, template352, [
       (EN.Certificate.SharedKeys.v38229, maskMove440), (EN.Certificate.SharedKeys.v39374,
       maskMove1184)]⟩,
     ⟨(blockIndex 100), (blockIndex 225), mark100, mark225, template352, [
       (EN.Certificate.SharedKeys.v38230, maskMove440), (EN.Certificate.SharedKeys.v39393,
       maskMove1184)]⟩,
     ⟨(blockIndex 100), (blockIndex 226), mark100, mark226, template353, [
       (EN.Certificate.SharedKeys.v28517, maskMove538), (EN.Certificate.SharedKeys.v38876,
       maskMove1304)]⟩,
     ⟨(blockIndex 100), (blockIndex 227), mark100, mark227, template353, [
       (EN.Certificate.SharedKeys.v28532, maskMove538), (EN.Certificate.SharedKeys.v38886,
       maskMove1304)]⟩,
     ⟨(blockIndex 100), (blockIndex 228), mark100, mark228, template353, [
       (EN.Certificate.SharedKeys.v28529, maskMove538), (EN.Certificate.SharedKeys.v38887,
       maskMove1304)]⟩,
     ⟨(blockIndex 100), (blockIndex 229), mark100, mark229, template353, [
       (EN.Certificate.SharedKeys.v28522, maskMove538), (EN.Certificate.SharedKeys.v38894,
       maskMove1304)]⟩,
     ⟨(blockIndex 100), (blockIndex 230), mark100, mark230, template353, [
       (EN.Certificate.SharedKeys.v28487, maskMove538), (EN.Certificate.SharedKeys.v38890,
       maskMove1304)]⟩,
     ⟨(blockIndex 100), (blockIndex 231), mark100, mark231, template353, [
       (EN.Certificate.SharedKeys.v28496, maskMove538), (EN.Certificate.SharedKeys.v38892,
       maskMove1304)]⟩,
     ⟨(blockIndex 100), (blockIndex 232), mark100, mark232, template353, [
       (EN.Certificate.SharedKeys.v28504, maskMove538), (EN.Certificate.SharedKeys.v38879,
       maskMove1305)]⟩,
     ⟨(blockIndex 100), (blockIndex 233), mark100, mark233, template353, [
       (EN.Certificate.SharedKeys.v28531, maskMove538), (EN.Certificate.SharedKeys.v38889,
       maskMove1304)]⟩,
     ⟨(blockIndex 100), (blockIndex 234), mark100, mark234, template354, [
       (EN.Certificate.SharedKeys.v32685, maskMove543), (EN.Certificate.SharedKeys.v38919,
       maskMove1307)]⟩,
     ⟨(blockIndex 100), (blockIndex 235), mark100, mark235, template354, [
       (EN.Certificate.SharedKeys.v32705, maskMove543), (EN.Certificate.SharedKeys.v38929,
       maskMove1307)]⟩,
     ⟨(blockIndex 100), (blockIndex 236), mark100, mark236, template354, [
       (EN.Certificate.SharedKeys.v32703, maskMove543), (EN.Certificate.SharedKeys.v38930,
       maskMove1307)]⟩,
     ⟨(blockIndex 100), (blockIndex 237), mark100, mark237, template354, [
       (EN.Certificate.SharedKeys.v32700, maskMove543), (EN.Certificate.SharedKeys.v38913,
       maskMove1307)]⟩,
     ⟨(blockIndex 100), (blockIndex 238), mark100, mark238, template354, [
       (EN.Certificate.SharedKeys.v32691, maskMove543), (EN.Certificate.SharedKeys.v38937,
       maskMove1307)]⟩,
     ⟨(blockIndex 100), (blockIndex 239), mark100, mark239, template354, [
       (EN.Certificate.SharedKeys.v32651, maskMove543), (EN.Certificate.SharedKeys.v38933,
       maskMove1307)]⟩,
     ⟨(blockIndex 100), (blockIndex 240), mark100, mark240, template354, [
       (EN.Certificate.SharedKeys.v32670, maskMove543), (EN.Certificate.SharedKeys.v38935,
       maskMove1307)]⟩,
     ⟨(blockIndex 100), (blockIndex 241), mark100, mark241, template354, [
       (EN.Certificate.SharedKeys.v32661, maskMove543), (EN.Certificate.SharedKeys.v38922,
       maskMove1308)]⟩,
     ⟨(blockIndex 100), (blockIndex 242), mark100, mark242, template354, [
       (EN.Certificate.SharedKeys.v32706, maskMove543), (EN.Certificate.SharedKeys.v38932,
       maskMove1307)]⟩,
     ⟨(blockIndex 100), (blockIndex 243), mark100, mark243, template355, [
       (EN.Certificate.SharedKeys.v29773, maskMove550), (EN.Certificate.SharedKeys.v38997,
       maskMove1315)]⟩,
     ⟨(blockIndex 100), (blockIndex 244), mark100, mark244, template355, [
       (EN.Certificate.SharedKeys.v29817, maskMove550), (EN.Certificate.SharedKeys.v39004,
       maskMove1315)]⟩,
     ⟨(blockIndex 100), (blockIndex 245), mark100, mark245, template355, [
       (EN.Certificate.SharedKeys.v29815, maskMove550), (EN.Certificate.SharedKeys.v39005,
       maskMove1315)]⟩,
     ⟨(blockIndex 100), (blockIndex 246), mark100, mark246, template355, [
       (EN.Certificate.SharedKeys.v29790, maskMove550), (EN.Certificate.SharedKeys.v39007,
       maskMove1315)]⟩,
     ⟨(blockIndex 100), (blockIndex 247), mark100, mark247, template355, [
       (EN.Certificate.SharedKeys.v29763, maskMove550), (EN.Certificate.SharedKeys.v39006,
       maskMove1315)]⟩,
     ⟨(blockIndex 100), (blockIndex 248), mark100, mark248, template355, [
       (EN.Certificate.SharedKeys.v29782, maskMove550), (EN.Certificate.SharedKeys.v38959,
       maskMove1315)]⟩] (by checked_rfl)

end Representatives13408

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives1344


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part003

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0006

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0002

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 7), (blockIndex 95), mark7, mark95, template85, [
      (EN.Certificate.SharedKeys.v16623, maskMove131), (EN.Certificate.SharedKeys.v22373,
      maskMove866)]⟩,
     ⟨(blockIndex 7), (blockIndex 96), mark7, mark96, template85, [
       (EN.Certificate.SharedKeys.v16620, maskMove131), (EN.Certificate.SharedKeys.v22371,
       maskMove866)]⟩,
     ⟨(blockIndex 7), (blockIndex 97), mark7, mark97, template85, [
       (EN.Certificate.SharedKeys.v16621, maskMove131), (EN.Certificate.SharedKeys.v22372,
       maskMove866)]⟩,
     ⟨(blockIndex 7), (blockIndex 98), mark7, mark98, template85, [
       (EN.Certificate.SharedKeys.v16622, maskMove131), (EN.Certificate.SharedKeys.v22369,
       maskMove866)]⟩,
     ⟨(blockIndex 7), (blockIndex 99), mark7, mark99, template86, [
       (EN.Certificate.SharedKeys.v17786, maskMove139), (EN.Certificate.SharedKeys.v22955,
       maskMove872)]⟩,
     ⟨(blockIndex 7), (blockIndex 100), mark7, mark100, template86, [
       (EN.Certificate.SharedKeys.v17787, maskMove139), (EN.Certificate.SharedKeys.v22956,
       maskMove872)]⟩,
     ⟨(blockIndex 7), (blockIndex 101), mark7, mark101, template86, [
       (EN.Certificate.SharedKeys.v17788, maskMove139), (EN.Certificate.SharedKeys.v22958,
       maskMove872)]⟩,
     ⟨(blockIndex 7), (blockIndex 102), mark7, mark102, template86, [
       (EN.Certificate.SharedKeys.v17790, maskMove139), (EN.Certificate.SharedKeys.v22963,
       maskMove872)]⟩,
     ⟨(blockIndex 7), (blockIndex 103), mark7, mark103, template86, [
       (EN.Certificate.SharedKeys.v17789, maskMove139), (EN.Certificate.SharedKeys.v22962,
       maskMove872)]⟩,
     ⟨(blockIndex 7), (blockIndex 104), mark7, mark104, template86, [
       (EN.Certificate.SharedKeys.v17791, maskMove139), (EN.Certificate.SharedKeys.v22959,
       maskMove872)]⟩,
     ⟨(blockIndex 7), (blockIndex 105), mark7, mark105, template86, [
       (EN.Certificate.SharedKeys.v17792, maskMove139), (EN.Certificate.SharedKeys.v22964,
       maskMove872)]⟩,
     ⟨(blockIndex 7), (blockIndex 106), mark7, mark106, template86, [
       (EN.Certificate.SharedKeys.v17793, maskMove139), (EN.Certificate.SharedKeys.v22960,
       maskMove872)]⟩,
     ⟨(blockIndex 7), (blockIndex 107), mark7, mark107, template87, [
       (EN.Certificate.SharedKeys.v17867, maskMove141), (EN.Certificate.SharedKeys.v23021,
       maskMove873)]⟩,
     ⟨(blockIndex 7), (blockIndex 108), mark7, mark108, template87, [
       (EN.Certificate.SharedKeys.v17868, maskMove141), (EN.Certificate.SharedKeys.v23022,
       maskMove873)]⟩,
     ⟨(blockIndex 7), (blockIndex 109), mark7, mark109, template87, [
       (EN.Certificate.SharedKeys.v17869, maskMove141), (EN.Certificate.SharedKeys.v23024,
       maskMove873)]⟩,
     ⟨(blockIndex 7), (blockIndex 110), mark7, mark110, template87, [
       (EN.Certificate.SharedKeys.v17868, maskMove143), (EN.Certificate.SharedKeys.v23011,
       maskMove873)]⟩,
     ⟨(blockIndex 7), (blockIndex 111), mark7, mark111, template87, [
       (EN.Certificate.SharedKeys.v17871, maskMove141), (EN.Certificate.SharedKeys.v23029,
       maskMove873)]⟩,
     ⟨(blockIndex 7), (blockIndex 112), mark7, mark112, template87, [
       (EN.Certificate.SharedKeys.v17870, maskMove141), (EN.Certificate.SharedKeys.v23028,
       maskMove873)]⟩,
     ⟨(blockIndex 7), (blockIndex 113), mark7, mark113, template87, [
       (EN.Certificate.SharedKeys.v17871, maskMove143), (EN.Certificate.SharedKeys.v23025,
       maskMove873)]⟩,
     ⟨(blockIndex 7), (blockIndex 114), mark7, mark114, template87, [
       (EN.Certificate.SharedKeys.v17872, maskMove141), (EN.Certificate.SharedKeys.v23030,
       maskMove873)]⟩,
     ⟨(blockIndex 7), (blockIndex 115), mark7, mark115, template87, [
       (EN.Certificate.SharedKeys.v17872, maskMove143), (EN.Certificate.SharedKeys.v23026,
       maskMove873)]⟩,
     ⟨(blockIndex 7), (blockIndex 116), mark7, mark116, template88, [
       (EN.Certificate.SharedKeys.v17794, maskMove165), (EN.Certificate.SharedKeys.v22965,
       maskMove901)]⟩,
     ⟨(blockIndex 7), (blockIndex 117), mark7, mark117, template88, [
       (EN.Certificate.SharedKeys.v17787, maskMove165), (EN.Certificate.SharedKeys.v22956,
       maskMove901)]⟩,
     ⟨(blockIndex 7), (blockIndex 118), mark7, mark118, template88, [
       (EN.Certificate.SharedKeys.v17795, maskMove165), (EN.Certificate.SharedKeys.v22967,
       maskMove901)]⟩,
     ⟨(blockIndex 7), (blockIndex 119), mark7, mark119, template88, [
       (EN.Certificate.SharedKeys.v17797, maskMove165), (EN.Certificate.SharedKeys.v22972,
       maskMove901)]⟩,
     ⟨(blockIndex 7), (blockIndex 120), mark7, mark120, template88, [
       (EN.Certificate.SharedKeys.v17799, maskMove165), (EN.Certificate.SharedKeys.v22973,
       maskMove901)]⟩,
     ⟨(blockIndex 7), (blockIndex 121), mark7, mark121, template88, [
       (EN.Certificate.SharedKeys.v17796, maskMove165), (EN.Certificate.SharedKeys.v22971,
       maskMove901)]⟩,
     ⟨(blockIndex 7), (blockIndex 122), mark7, mark122, template88, [
       (EN.Certificate.SharedKeys.v17798, maskMove165), (EN.Certificate.SharedKeys.v22968,
       maskMove901)]⟩,
     ⟨(blockIndex 7), (blockIndex 123), mark7, mark123, template88, [
       (EN.Certificate.SharedKeys.v17800, maskMove165), (EN.Certificate.SharedKeys.v22969,
       maskMove901)]⟩,
     ⟨(blockIndex 7), (blockIndex 124), mark7, mark124, template89, [
       (EN.Certificate.SharedKeys.v17873, maskMove166), (EN.Certificate.SharedKeys.v23031,
       maskMove902)]⟩,
     ⟨(blockIndex 7), (blockIndex 125), mark7, mark125, template89, [
       (EN.Certificate.SharedKeys.v17868, maskMove166), (EN.Certificate.SharedKeys.v23022,
       maskMove902)]⟩,
     ⟨(blockIndex 7), (blockIndex 126), mark7, mark126, template89, [
       (EN.Certificate.SharedKeys.v17875, maskMove166), (EN.Certificate.SharedKeys.v23033,
       maskMove902)]⟩] (by checked_rfl)

end Representatives1344

namespace Representatives1376


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0002

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 7), (blockIndex 127), mark7, mark127, template89, [
      (EN.Certificate.SharedKeys.v17874, maskMove166), (EN.Certificate.SharedKeys.v23012,
      maskMove902)]⟩,
     ⟨(blockIndex 7), (blockIndex 128), mark7, mark128, template89, [
       (EN.Certificate.SharedKeys.v17877, maskMove166), (EN.Certificate.SharedKeys.v23038,
       maskMove902)]⟩,
     ⟨(blockIndex 7), (blockIndex 129), mark7, mark129, template89, [
       (EN.Certificate.SharedKeys.v17879, maskMove166), (EN.Certificate.SharedKeys.v23039,
       maskMove902)]⟩,
     ⟨(blockIndex 7), (blockIndex 130), mark7, mark130, template89, [
       (EN.Certificate.SharedKeys.v17876, maskMove166), (EN.Certificate.SharedKeys.v23037,
       maskMove902)]⟩,
     ⟨(blockIndex 7), (blockIndex 131), mark7, mark131, template89, [
       (EN.Certificate.SharedKeys.v17878, maskMove166), (EN.Certificate.SharedKeys.v23034,
       maskMove902)]⟩,
     ⟨(blockIndex 7), (blockIndex 132), mark7, mark132, template89, [
       (EN.Certificate.SharedKeys.v17880, maskMove166), (EN.Certificate.SharedKeys.v23035,
       maskMove902)]⟩,
     ⟨(blockIndex 7), (blockIndex 133), mark7, mark133, template90, [
       (EN.Certificate.SharedKeys.v21572, maskMove173), (EN.Certificate.SharedKeys.v23328,
       maskMove909)]⟩,
     ⟨(blockIndex 7), (blockIndex 134), mark7, mark134, template90, [
       (EN.Certificate.SharedKeys.v21573, maskMove173), (EN.Certificate.SharedKeys.v23329,
       maskMove909)]⟩,
     ⟨(blockIndex 7), (blockIndex 135), mark7, mark135, template90, [
       (EN.Certificate.SharedKeys.v21574, maskMove173), (EN.Certificate.SharedKeys.v23331,
       maskMove909)]⟩,
     ⟨(blockIndex 7), (blockIndex 136), mark7, mark136, template90, [
       (EN.Certificate.SharedKeys.v21575, maskMove173), (EN.Certificate.SharedKeys.v23336,
       maskMove909)]⟩,
     ⟨(blockIndex 7), (blockIndex 137), mark7, mark137, template90, [
       (EN.Certificate.SharedKeys.v21576, maskMove173), (EN.Certificate.SharedKeys.v23337,
       maskMove909)]⟩,
     ⟨(blockIndex 7), (blockIndex 138), mark7, mark138, template90, [
       (EN.Certificate.SharedKeys.v21576, maskMove175), (EN.Certificate.SharedKeys.v23332,
       maskMove909)]⟩,
     ⟨(blockIndex 7), (blockIndex 139), mark7, mark139, template90, [
       (EN.Certificate.SharedKeys.v21577, maskMove173), (EN.Certificate.SharedKeys.v23338,
       maskMove909)]⟩,
     ⟨(blockIndex 7), (blockIndex 140), mark7, mark140, template90, [
       (EN.Certificate.SharedKeys.v21577, maskMove175), (EN.Certificate.SharedKeys.v23333,
       maskMove909)]⟩,
     ⟨(blockIndex 7), (blockIndex 141), mark7, mark141, template90, [
       (EN.Certificate.SharedKeys.v21578, maskMove173), (EN.Certificate.SharedKeys.v23334,
       maskMove909)]⟩,
     ⟨(blockIndex 7), (blockIndex 142), mark7, mark142, template91, [
       (EN.Certificate.SharedKeys.v21593, maskMove178), (EN.Certificate.SharedKeys.v23379,
       maskMove911)]⟩,
     ⟨(blockIndex 7), (blockIndex 143), mark7, mark143, template91, [
       (EN.Certificate.SharedKeys.v21594, maskMove178), (EN.Certificate.SharedKeys.v23380,
       maskMove911)]⟩,
     ⟨(blockIndex 7), (blockIndex 144), mark7, mark144, template91, [
       (EN.Certificate.SharedKeys.v21595, maskMove178), (EN.Certificate.SharedKeys.v23382,
       maskMove911)]⟩,
     ⟨(blockIndex 7), (blockIndex 145), mark7, mark145, template91, [
       (EN.Certificate.SharedKeys.v21594, maskMove180), (EN.Certificate.SharedKeys.v23371,
       maskMove911)]⟩,
     ⟨(blockIndex 7), (blockIndex 146), mark7, mark146, template91, [
       (EN.Certificate.SharedKeys.v21596, maskMove178), (EN.Certificate.SharedKeys.v23387,
       maskMove911)]⟩,
     ⟨(blockIndex 7), (blockIndex 147), mark7, mark147, template91, [
       (EN.Certificate.SharedKeys.v21597, maskMove178), (EN.Certificate.SharedKeys.v23388,
       maskMove911)]⟩,
     ⟨(blockIndex 7), (blockIndex 148), mark7, mark148, template91, [
       (EN.Certificate.SharedKeys.v21596, maskMove180), (EN.Certificate.SharedKeys.v23383,
       maskMove911)]⟩,
     ⟨(blockIndex 7), (blockIndex 149), mark7, mark149, template91, [
       (EN.Certificate.SharedKeys.v21599, maskMove178), (EN.Certificate.SharedKeys.v23389,
       maskMove911)]⟩,
     ⟨(blockIndex 7), (blockIndex 150), mark7, mark150, template91, [
       (EN.Certificate.SharedKeys.v21598, maskMove178), (EN.Certificate.SharedKeys.v23384,
       maskMove911)]⟩,
     ⟨(blockIndex 7), (blockIndex 151), mark7, mark151, template91, [
       (EN.Certificate.SharedKeys.v21599, maskMove180), (EN.Certificate.SharedKeys.v23385,
       maskMove911)]⟩,
     ⟨(blockIndex 7), (blockIndex 152), mark7, mark152, template92, [
       (EN.Certificate.SharedKeys.v04561, maskMove3)]⟩,
     ⟨(blockIndex 7), (blockIndex 153), mark7, mark153, template93, [
       (EN.Certificate.SharedKeys.v21649, maskMove276), (EN.Certificate.SharedKeys.v23526,
       maskMove1034)]⟩,
     ⟨(blockIndex 7), (blockIndex 154), mark7, mark154, template92, [
       (EN.Certificate.SharedKeys.v04567, maskMove3)]⟩,
     ⟨(blockIndex 7), (blockIndex 155), mark7, mark155, template93, [
       (EN.Certificate.SharedKeys.v21650, maskMove276), (EN.Certificate.SharedKeys.v23527,
       maskMove1034)]⟩,
     ⟨(blockIndex 7), (blockIndex 156), mark7, mark156, template92, [
       (EN.Certificate.SharedKeys.v04573, maskMove2)]⟩,
     ⟨(blockIndex 7), (blockIndex 157), mark7, mark157, template93, [
       (EN.Certificate.SharedKeys.v21644, maskMove276), (EN.Certificate.SharedKeys.v23528,
       maskMove1034)]⟩,
     ⟨(blockIndex 7), (blockIndex 158), mark7, mark158, template92, [
       (EN.Certificate.SharedKeys.v04579, maskMove3)]⟩] (by checked_rfl)

end Representatives1376

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives13440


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
    [⟨(blockIndex 100), (blockIndex 249), mark100, mark249, template355, [
      (EN.Certificate.SharedKeys.v29808, maskMove550), (EN.Certificate.SharedKeys.v39009,
      maskMove1315)]⟩,
     ⟨(blockIndex 100), (blockIndex 250), mark100, mark250, template355, [
       (EN.Certificate.SharedKeys.v29803, maskMove550), (EN.Certificate.SharedKeys.v38970,
       maskMove1315)]⟩,
     ⟨(blockIndex 100), (blockIndex 251), mark100, mark251, template355, [
       (EN.Certificate.SharedKeys.v29818, maskMove550), (EN.Certificate.SharedKeys.v38989,
       maskMove1315)]⟩,
     ⟨(blockIndex 100), (blockIndex 252), mark100, mark252, template356, [
       (EN.Certificate.SharedKeys.v33248, maskMove553), (EN.Certificate.SharedKeys.v39088,
       maskMove1317)]⟩,
     ⟨(blockIndex 100), (blockIndex 253), mark100, mark253, template356, [
       (EN.Certificate.SharedKeys.v33302, maskMove553), (EN.Certificate.SharedKeys.v39095,
       maskMove1317)]⟩,
     ⟨(blockIndex 100), (blockIndex 254), mark100, mark254, template356, [
       (EN.Certificate.SharedKeys.v33300, maskMove553), (EN.Certificate.SharedKeys.v39096,
       maskMove1317)]⟩,
     ⟨(blockIndex 100), (blockIndex 255), mark100, mark255, template356, [
       (EN.Certificate.SharedKeys.v33297, maskMove553), (EN.Certificate.SharedKeys.v39038,
       maskMove1317)]⟩,
     ⟨(blockIndex 100), (blockIndex 256), mark100, mark256, template356, [
       (EN.Certificate.SharedKeys.v33267, maskMove553), (EN.Certificate.SharedKeys.v39098,
       maskMove1317)]⟩,
     ⟨(blockIndex 100), (blockIndex 257), mark100, mark257, template356, [
       (EN.Certificate.SharedKeys.v33237, maskMove553), (EN.Certificate.SharedKeys.v39097,
       maskMove1317)]⟩,
     ⟨(blockIndex 100), (blockIndex 258), mark100, mark258, template356, [
       (EN.Certificate.SharedKeys.v33258, maskMove553), (EN.Certificate.SharedKeys.v39050,
       maskMove1317)]⟩,
     ⟨(blockIndex 100), (blockIndex 259), mark100, mark259, template356, [
       (EN.Certificate.SharedKeys.v33288, maskMove553), (EN.Certificate.SharedKeys.v39100,
       maskMove1317)]⟩,
     ⟨(blockIndex 100), (blockIndex 260), mark100, mark260, template356, [
       (EN.Certificate.SharedKeys.v33282, maskMove553), (EN.Certificate.SharedKeys.v39061,
       maskMove1317)]⟩,
     ⟨(blockIndex 100), (blockIndex 261), mark100, mark261, template356, [
       (EN.Certificate.SharedKeys.v33303, maskMove553), (EN.Certificate.SharedKeys.v39080,
       maskMove1317)]⟩,
     ⟨(blockIndex 100), (blockIndex 262), mark100, mark262, template357, [
       (EN.Certificate.SharedKeys.v37069, maskMove585), (EN.Certificate.SharedKeys.v39479,
       maskMove1352)]⟩,
     ⟨(blockIndex 100), (blockIndex 263), mark100, mark263, template357, [
       (EN.Certificate.SharedKeys.v37085, maskMove584), (EN.Certificate.SharedKeys.v39486,
       maskMove1352)]⟩,
     ⟨(blockIndex 100), (blockIndex 264), mark100, mark264, template357, [
       (EN.Certificate.SharedKeys.v37086, maskMove584), (EN.Certificate.SharedKeys.v39487,
       maskMove1352)]⟩,
     ⟨(blockIndex 100), (blockIndex 265), mark100, mark265, template357, [
       (EN.Certificate.SharedKeys.v37077, maskMove585), (EN.Certificate.SharedKeys.v39489,
       maskMove1352)]⟩,
     ⟨(blockIndex 100), (blockIndex 266), mark100, mark266, template357, [
       (EN.Certificate.SharedKeys.v37059, maskMove584), (EN.Certificate.SharedKeys.v39488,
       maskMove1352)]⟩,
     ⟨(blockIndex 100), (blockIndex 267), mark100, mark267, template357, [
       (EN.Certificate.SharedKeys.v37075, maskMove584), (EN.Certificate.SharedKeys.v39491,
       maskMove1352)]⟩,
     ⟨(blockIndex 100), (blockIndex 268), mark100, mark268, template357, [
       (EN.Certificate.SharedKeys.v37087, maskMove585), (EN.Certificate.SharedKeys.v39452,
       maskMove1352)]⟩,
     ⟨(blockIndex 100), (blockIndex 269), mark100, mark269, template357, [
       (EN.Certificate.SharedKeys.v37067, maskMove584), (EN.Certificate.SharedKeys.v39441,
       maskMove1352)]⟩,
     ⟨(blockIndex 100), (blockIndex 270), mark100, mark270, template357, [
       (EN.Certificate.SharedKeys.v37088, maskMove584), (EN.Certificate.SharedKeys.v39471,
       maskMove1352)]⟩,
     ⟨(blockIndex 100), (blockIndex 271), mark100, mark271, template358, [
       (EN.Certificate.SharedKeys.v38730, maskMove587), (EN.Certificate.SharedKeys.v39570,
       maskMove1357)]⟩,
     ⟨(blockIndex 100), (blockIndex 272), mark100, mark272, template358, [
       (EN.Certificate.SharedKeys.v38735, maskMove587), (EN.Certificate.SharedKeys.v39577,
       maskMove1357)]⟩,
     ⟨(blockIndex 100), (blockIndex 273), mark100, mark273, template358, [
       (EN.Certificate.SharedKeys.v38736, maskMove587), (EN.Certificate.SharedKeys.v39578,
       maskMove1357)]⟩,
     ⟨(blockIndex 100), (blockIndex 274), mark100, mark274, template358, [
       (EN.Certificate.SharedKeys.v38724, maskMove587), (EN.Certificate.SharedKeys.v39520,
       maskMove1357)]⟩,
     ⟨(blockIndex 100), (blockIndex 275), mark100, mark275, template358, [
       (EN.Certificate.SharedKeys.v38741, maskMove590), (EN.Certificate.SharedKeys.v39580,
       maskMove1357)]⟩,
     ⟨(blockIndex 100), (blockIndex 276), mark100, mark276, template358, [
       (EN.Certificate.SharedKeys.v38727, maskMove589), (EN.Certificate.SharedKeys.v39579,
       maskMove1357)]⟩,
     ⟨(blockIndex 100), (blockIndex 277), mark100, mark277, template358, [
       (EN.Certificate.SharedKeys.v38739, maskMove589), (EN.Certificate.SharedKeys.v39582,
       maskMove1357)]⟩,
     ⟨(blockIndex 100), (blockIndex 278), mark100, mark278, template358, [
       (EN.Certificate.SharedKeys.v38737, maskMove587), (EN.Certificate.SharedKeys.v39543,
       maskMove1357)]⟩,
     ⟨(blockIndex 100), (blockIndex 279), mark100, mark279, template358, [
       (EN.Certificate.SharedKeys.v38733, maskMove588), (EN.Certificate.SharedKeys.v39532,
       maskMove1357)]⟩,
     ⟨(blockIndex 100), (blockIndex 280), mark100, mark280, template358, [
       (EN.Certificate.SharedKeys.v38738, maskMove587), (EN.Certificate.SharedKeys.v39562,
       maskMove1357)]⟩] (by checked_rfl)

end Representatives13440

namespace Representatives13472


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0010

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 100), (blockIndex 281), mark100, mark281, template359, [
      (EN.Certificate.SharedKeys.v37158, maskMove601), (EN.Certificate.SharedKeys.v39661,
      maskMove1372)]⟩,
     ⟨(blockIndex 100), (blockIndex 282), mark100, mark282, template359, [
       (EN.Certificate.SharedKeys.v37202, maskMove601), (EN.Certificate.SharedKeys.v39668,
       maskMove1372)]⟩,
     ⟨(blockIndex 100), (blockIndex 283), mark100, mark283, template359, [
       (EN.Certificate.SharedKeys.v37203, maskMove601), (EN.Certificate.SharedKeys.v39669,
       maskMove1372)]⟩,
     ⟨(blockIndex 100), (blockIndex 284), mark100, mark284, template359, [
       (EN.Certificate.SharedKeys.v37167, maskMove601), (EN.Certificate.SharedKeys.v39671,
       maskMove1372)]⟩,
     ⟨(blockIndex 100), (blockIndex 285), mark100, mark285, template359, [
       (EN.Certificate.SharedKeys.v37137, maskMove601), (EN.Certificate.SharedKeys.v39670,
       maskMove1372)]⟩,
     ⟨(blockIndex 100), (blockIndex 286), mark100, mark286, template359, [
       (EN.Certificate.SharedKeys.v37148, maskMove601), (EN.Certificate.SharedKeys.v39611,
       maskMove1372)]⟩,
     ⟨(blockIndex 100), (blockIndex 287), mark100, mark287, template359, [
       (EN.Certificate.SharedKeys.v37188, maskMove601), (EN.Certificate.SharedKeys.v39673,
       maskMove1372)]⟩,
     ⟨(blockIndex 100), (blockIndex 288), mark100, mark288, template359, [
       (EN.Certificate.SharedKeys.v37197, maskMove601), (EN.Certificate.SharedKeys.v39634,
       maskMove1372)]⟩,
     ⟨(blockIndex 100), (blockIndex 289), mark100, mark289, template359, [
       (EN.Certificate.SharedKeys.v37182, maskMove601), (EN.Certificate.SharedKeys.v39623,
       maskMove1372)]⟩,
     ⟨(blockIndex 100), (blockIndex 290), mark100, mark290, template359, [
       (EN.Certificate.SharedKeys.v37200, maskMove601), (EN.Certificate.SharedKeys.v39653,
       maskMove1372)]⟩,
     ⟨(blockIndex 100), (blockIndex 291), mark100, mark291, template360, [
       (EN.Certificate.SharedKeys.v38774, maskMove604), (EN.Certificate.SharedKeys.v39766,
       maskMove1375)]⟩,
     ⟨(blockIndex 100), (blockIndex 292), mark100, mark292, template360, [
       (EN.Certificate.SharedKeys.v38790, maskMove603), (EN.Certificate.SharedKeys.v39773,
       maskMove1375)]⟩,
     ⟨(blockIndex 100), (blockIndex 293), mark100, mark293, template360, [
       (EN.Certificate.SharedKeys.v38791, maskMove603), (EN.Certificate.SharedKeys.v39774,
       maskMove1375)]⟩,
     ⟨(blockIndex 100), (blockIndex 294), mark100, mark294, template360, [
       (EN.Certificate.SharedKeys.v38753, maskMove603), (EN.Certificate.SharedKeys.v39703,
       maskMove1375)]⟩,
     ⟨(blockIndex 100), (blockIndex 295), mark100, mark295, template360, [
       (EN.Certificate.SharedKeys.v38782, maskMove604), (EN.Certificate.SharedKeys.v39776,
       maskMove1375)]⟩,
     ⟨(blockIndex 100), (blockIndex 296), mark100, mark296, template360, [
       (EN.Certificate.SharedKeys.v38758, maskMove604), (EN.Certificate.SharedKeys.v39775,
       maskMove1375)]⟩,
     ⟨(blockIndex 100), (blockIndex 297), mark100, mark297, template360, [
       (EN.Certificate.SharedKeys.v38764, maskMove603), (EN.Certificate.SharedKeys.v39716,
       maskMove1375)]⟩,
     ⟨(blockIndex 100), (blockIndex 298), mark100, mark298, template360, [
       (EN.Certificate.SharedKeys.v38792, maskMove603), (EN.Certificate.SharedKeys.v39778,
       maskMove1375)]⟩,
     ⟨(blockIndex 100), (blockIndex 299), mark100, mark299, template360, [
       (EN.Certificate.SharedKeys.v38778, maskMove603), (EN.Certificate.SharedKeys.v39739,
       maskMove1375)]⟩,
     ⟨(blockIndex 100), (blockIndex 300), mark100, mark300, template360, [
       (EN.Certificate.SharedKeys.v38770, maskMove603), (EN.Certificate.SharedKeys.v39728,
       maskMove1375)]⟩,
     ⟨(blockIndex 100), (blockIndex 301), mark100, mark301, template360, [
       (EN.Certificate.SharedKeys.v38785, maskMove603), (EN.Certificate.SharedKeys.v39758,
       maskMove1375)]⟩,
     ⟨(blockIndex 101), (blockIndex 101), mark101, mark101, template338, [
       (EN.Certificate.SharedKeys.v20102, maskMove226), (EN.Certificate.SharedKeys.v30908,
       maskMove963)]⟩,
     ⟨(blockIndex 101), (blockIndex 102), mark101, mark102, template338, [
       (EN.Certificate.SharedKeys.v20084, maskMove226), (EN.Certificate.SharedKeys.v30911,
       maskMove963)]⟩,
     ⟨(blockIndex 101), (blockIndex 103), mark101, mark103, template338, [
       (EN.Certificate.SharedKeys.v20071, maskMove226), (EN.Certificate.SharedKeys.v30909,
       maskMove963)]⟩,
     ⟨(blockIndex 101), (blockIndex 104), mark101, mark104, template338, [
       (EN.Certificate.SharedKeys.v20091, maskMove227), (EN.Certificate.SharedKeys.v30910,
       maskMove964)]⟩,
     ⟨(blockIndex 101), (blockIndex 105), mark101, mark105, template338, [
       (EN.Certificate.SharedKeys.v20095, maskMove226), (EN.Certificate.SharedKeys.v30913,
       maskMove963)]⟩,
     ⟨(blockIndex 101), (blockIndex 106), mark101, mark106, template338, [
       (EN.Certificate.SharedKeys.v20099, maskMove227), (EN.Certificate.SharedKeys.v30912,
       maskMove964)]⟩,
     ⟨(blockIndex 101), (blockIndex 107), mark101, mark107, template339, [
       (EN.Certificate.SharedKeys.v20955, maskMove228), (EN.Certificate.SharedKeys.v31020,
       maskMove965)]⟩,
     ⟨(blockIndex 101), (blockIndex 108), mark101, mark108, template339, [
       (EN.Certificate.SharedKeys.v20963, maskMove228), (EN.Certificate.SharedKeys.v31041,
       maskMove965)]⟩,
     ⟨(blockIndex 101), (blockIndex 109), mark101, mark109, template339, [
       (EN.Certificate.SharedKeys.v20971, maskMove228), (EN.Certificate.SharedKeys.v31050,
       maskMove965)]⟩,
     ⟨(blockIndex 101), (blockIndex 110), mark101, mark110, template339, [
       (EN.Certificate.SharedKeys.v20963, maskMove229), (EN.Certificate.SharedKeys.v31031,
       maskMove965)]⟩,
     ⟨(blockIndex 101), (blockIndex 111), mark101, mark111, template339, [
       (EN.Certificate.SharedKeys.v20973, maskMove228), (EN.Certificate.SharedKeys.v31054,
       maskMove965)]⟩] (by checked_rfl)

end Representatives13472

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives13504


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0010

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 101), (blockIndex 112), mark101, mark112, template339, [
      (EN.Certificate.SharedKeys.v20972, maskMove228), (EN.Certificate.SharedKeys.v31051,
      maskMove965)]⟩,
     ⟨(blockIndex 101), (blockIndex 113), mark101, mark113, template339, [
       (EN.Certificate.SharedKeys.v20973, maskMove229), (EN.Certificate.SharedKeys.v31052,
       maskMove965)]⟩,
     ⟨(blockIndex 101), (blockIndex 114), mark101, mark114, template339, [
       (EN.Certificate.SharedKeys.v20975, maskMove228), (EN.Certificate.SharedKeys.v31057,
       maskMove965)]⟩,
     ⟨(blockIndex 101), (blockIndex 115), mark101, mark115, template339, [
       (EN.Certificate.SharedKeys.v20975, maskMove229), (EN.Certificate.SharedKeys.v31055,
       maskMove965)]⟩,
     ⟨(blockIndex 101), (blockIndex 118), mark101, mark118, template340, [
       (EN.Certificate.SharedKeys.v26438, maskMove243), (EN.Certificate.SharedKeys.v36790,
       maskMove973)]⟩,
     ⟨(blockIndex 101), (blockIndex 119), mark101, mark119, template340, [
       (EN.Certificate.SharedKeys.v26441, maskMove243), (EN.Certificate.SharedKeys.v36793,
       maskMove973)]⟩,
     ⟨(blockIndex 101), (blockIndex 120), mark101, mark120, template340, [
       (EN.Certificate.SharedKeys.v26439, maskMove243), (EN.Certificate.SharedKeys.v36791,
       maskMove973)]⟩,
     ⟨(blockIndex 101), (blockIndex 121), mark101, mark121, template340, [
       (EN.Certificate.SharedKeys.v26439, maskMove244), (EN.Certificate.SharedKeys.v36791,
       maskMove974)]⟩,
     ⟨(blockIndex 101), (blockIndex 122), mark101, mark122, template340, [
       (EN.Certificate.SharedKeys.v26442, maskMove244), (EN.Certificate.SharedKeys.v36794,
       maskMove974)]⟩,
     ⟨(blockIndex 101), (blockIndex 123), mark101, mark123, template340, [
       (EN.Certificate.SharedKeys.v26440, maskMove243), (EN.Certificate.SharedKeys.v36792,
       maskMove973)]⟩,
     ⟨(blockIndex 101), (blockIndex 124), mark101, mark124, template341, [
       (EN.Certificate.SharedKeys.v26842, maskMove245), (EN.Certificate.SharedKeys.v36866,
       maskMove975)]⟩,
     ⟨(blockIndex 101), (blockIndex 125), mark101, mark125, template341, [
       (EN.Certificate.SharedKeys.v26852, maskMove245), (EN.Certificate.SharedKeys.v36876,
       maskMove975)]⟩,
     ⟨(blockIndex 101), (blockIndex 126), mark101, mark126, template341, [
       (EN.Certificate.SharedKeys.v26869, maskMove245), (EN.Certificate.SharedKeys.v36882,
       maskMove975)]⟩,
     ⟨(blockIndex 101), (blockIndex 127), mark101, mark127, template341, [
       (EN.Certificate.SharedKeys.v26861, maskMove245), (EN.Certificate.SharedKeys.v36866,
       maskMove976)]⟩,
     ⟨(blockIndex 101), (blockIndex 128), mark101, mark128, template341, [
       (EN.Certificate.SharedKeys.v26874, maskMove245), (EN.Certificate.SharedKeys.v36886,
       maskMove975)]⟩,
     ⟨(blockIndex 101), (blockIndex 129), mark101, mark129, template341, [
       (EN.Certificate.SharedKeys.v26870, maskMove245), (EN.Certificate.SharedKeys.v36883,
       maskMove975)]⟩,
     ⟨(blockIndex 101), (blockIndex 130), mark101, mark130, template341, [
       (EN.Certificate.SharedKeys.v26871, maskMove245), (EN.Certificate.SharedKeys.v36884,
       maskMove975)]⟩,
     ⟨(blockIndex 101), (blockIndex 131), mark101, mark131, template341, [
       (EN.Certificate.SharedKeys.v26876, maskMove245), (EN.Certificate.SharedKeys.v36886,
       maskMove976)]⟩,
     ⟨(blockIndex 101), (blockIndex 132), mark101, mark132, template341, [
       (EN.Certificate.SharedKeys.v26872, maskMove245), (EN.Certificate.SharedKeys.v36883,
       maskMove976)]⟩,
     ⟨(blockIndex 101), (blockIndex 133), mark101, mark133, template342, [
       (EN.Certificate.SharedKeys.v28209, maskMove263), (EN.Certificate.SharedKeys.v37875,
       maskMove995)]⟩,
     ⟨(blockIndex 101), (blockIndex 134), mark101, mark134, template342, [
       (EN.Certificate.SharedKeys.v28251, maskMove263), (EN.Certificate.SharedKeys.v37883,
       maskMove995)]⟩,
     ⟨(blockIndex 101), (blockIndex 135), mark101, mark135, template342, [
       (EN.Certificate.SharedKeys.v28253, maskMove263), (EN.Certificate.SharedKeys.v37890,
       maskMove995)]⟩,
     ⟨(blockIndex 101), (blockIndex 136), mark101, mark136, template342, [
       (EN.Certificate.SharedKeys.v28218, maskMove263), (EN.Certificate.SharedKeys.v37892,
       maskMove995)]⟩,
     ⟨(blockIndex 101), (blockIndex 137), mark101, mark137, template342, [
       (EN.Certificate.SharedKeys.v28199, maskMove263), (EN.Certificate.SharedKeys.v37891,
       maskMove995)]⟩,
     ⟨(blockIndex 101), (blockIndex 138), mark101, mark138, template342, [
       (EN.Certificate.SharedKeys.v28226, maskMove263), (EN.Certificate.SharedKeys.v37891,
       maskMove996)]⟩,
     ⟨(blockIndex 101), (blockIndex 139), mark101, mark139, template342, [
       (EN.Certificate.SharedKeys.v28239, maskMove263), (EN.Certificate.SharedKeys.v37895,
       maskMove995)]⟩,
     ⟨(blockIndex 101), (blockIndex 140), mark101, mark140, template342, [
       (EN.Certificate.SharedKeys.v28254, maskMove263), (EN.Certificate.SharedKeys.v37895,
       maskMove996)]⟩,
     ⟨(blockIndex 101), (blockIndex 141), mark101, mark141, template342, [
       (EN.Certificate.SharedKeys.v28244, maskMove263), (EN.Certificate.SharedKeys.v37894,
       maskMove995)]⟩,
     ⟨(blockIndex 101), (blockIndex 142), mark101, mark142, template343, [
       (EN.Certificate.SharedKeys.v30778, maskMove265), (EN.Certificate.SharedKeys.v37927,
       maskMove1001)]⟩,
     ⟨(blockIndex 101), (blockIndex 143), mark101, mark143, template343, [
       (EN.Certificate.SharedKeys.v30787, maskMove265), (EN.Certificate.SharedKeys.v37938,
       maskMove1001)]⟩,
     ⟨(blockIndex 101), (blockIndex 144), mark101, mark144, template343, [
       (EN.Certificate.SharedKeys.v30796, maskMove265), (EN.Certificate.SharedKeys.v37945,
       maskMove1001)]⟩,
     ⟨(blockIndex 101), (blockIndex 145), mark101, mark145, template343, [
       (EN.Certificate.SharedKeys.v30787, maskMove266), (EN.Certificate.SharedKeys.v37927,
       maskMove1002)]⟩] (by checked_rfl)

end Representatives13504

namespace Representatives13536


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0010

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 101), (blockIndex 146), mark101, mark146, template343, [
      (EN.Certificate.SharedKeys.v30798, maskMove265), (EN.Certificate.SharedKeys.v37948,
      maskMove1001)]⟩,
     ⟨(blockIndex 101), (blockIndex 147), mark101, mark147, template343, [
       (EN.Certificate.SharedKeys.v30797, maskMove265), (EN.Certificate.SharedKeys.v37947,
       maskMove1001)]⟩,
     ⟨(blockIndex 101), (blockIndex 148), mark101, mark148, template343, [
       (EN.Certificate.SharedKeys.v30798, maskMove266), (EN.Certificate.SharedKeys.v37946,
       maskMove1001)]⟩,
     ⟨(blockIndex 101), (blockIndex 149), mark101, mark149, template343, [
       (EN.Certificate.SharedKeys.v30800, maskMove265), (EN.Certificate.SharedKeys.v37950,
       maskMove1001)]⟩,
     ⟨(blockIndex 101), (blockIndex 150), mark101, mark150, template343, [
       (EN.Certificate.SharedKeys.v30802, maskMove265), (EN.Certificate.SharedKeys.v37948,
       maskMove1002)]⟩,
     ⟨(blockIndex 101), (blockIndex 151), mark101, mark151, template343, [
       (EN.Certificate.SharedKeys.v30800, maskMove266), (EN.Certificate.SharedKeys.v37947,
       maskMove1002)]⟩,
     ⟨(blockIndex 101), (blockIndex 152), mark101, mark152, template344, [
       (EN.Certificate.SharedKeys.v08671, maskMove22)]⟩,
     ⟨(blockIndex 101), (blockIndex 153), mark101, mark153, template345, [
       (EN.Certificate.SharedKeys.v26501, maskMove369), (EN.Certificate.SharedKeys.v38258,
       maskMove1121)]⟩,
     ⟨(blockIndex 101), (blockIndex 154), mark101, mark154, template344, [
       (EN.Certificate.SharedKeys.v08720, maskMove22)]⟩,
     ⟨(blockIndex 101), (blockIndex 155), mark101, mark155, template345, [
       (EN.Certificate.SharedKeys.v26505, maskMove369), (EN.Certificate.SharedKeys.v38267,
       maskMove1121)]⟩,
     ⟨(blockIndex 101), (blockIndex 156), mark101, mark156, template344, [
       (EN.Certificate.SharedKeys.v08762, maskMove22)]⟩,
     ⟨(blockIndex 101), (blockIndex 157), mark101, mark157, template345, [
       (EN.Certificate.SharedKeys.v26497, maskMove369), (EN.Certificate.SharedKeys.v38274,
       maskMove1121)]⟩,
     ⟨(blockIndex 101), (blockIndex 158), mark101, mark158, template344, [
       (EN.Certificate.SharedKeys.v08776, maskMove22)]⟩,
     ⟨(blockIndex 101), (blockIndex 159), mark101, mark159, template345, [
       (EN.Certificate.SharedKeys.v26500, maskMove369), (EN.Certificate.SharedKeys.v38278,
       maskMove1121)]⟩,
     ⟨(blockIndex 101), (blockIndex 160), mark101, mark160, template344, [
       (EN.Certificate.SharedKeys.v08769, maskMove22)]⟩,
     ⟨(blockIndex 101), (blockIndex 161), mark101, mark161, template345, [
       (EN.Certificate.SharedKeys.v26499, maskMove369), (EN.Certificate.SharedKeys.v38277,
       maskMove1121)]⟩,
     ⟨(blockIndex 101), (blockIndex 162), mark101, mark162, template344, [
       (EN.Certificate.SharedKeys.v08790, maskMove22)]⟩,
     ⟨(blockIndex 101), (blockIndex 163), mark101, mark163, template345, [
       (EN.Certificate.SharedKeys.v26503, maskMove369), (EN.Certificate.SharedKeys.v38279,
       maskMove1121)]⟩,
     ⟨(blockIndex 101), (blockIndex 164), mark101, mark164, template345, [
       (EN.Certificate.SharedKeys.v26498, maskMove369), (EN.Certificate.SharedKeys.v38276,
       maskMove1121)]⟩,
     ⟨(blockIndex 101), (blockIndex 165), mark101, mark165, template346, [
       (EN.Certificate.SharedKeys.v32096, maskMove372), (EN.Certificate.SharedKeys.v38300,
       maskMove1125)]⟩,
     ⟨(blockIndex 101), (blockIndex 166), mark101, mark166, template346, [
       (EN.Certificate.SharedKeys.v32123, maskMove372), (EN.Certificate.SharedKeys.v38309,
       maskMove1125)]⟩,
     ⟨(blockIndex 101), (blockIndex 167), mark101, mark167, template346, [
       (EN.Certificate.SharedKeys.v32121, maskMove372), (EN.Certificate.SharedKeys.v38317,
       maskMove1125)]⟩,
     ⟨(blockIndex 101), (blockIndex 168), mark101, mark168, template346, [
       (EN.Certificate.SharedKeys.v32122, maskMove372), (EN.Certificate.SharedKeys.v38290,
       maskMove1125)]⟩,
     ⟨(blockIndex 101), (blockIndex 169), mark101, mark169, template346, [
       (EN.Certificate.SharedKeys.v32103, maskMove372), (EN.Certificate.SharedKeys.v38322,
       maskMove1125)]⟩,
     ⟨(blockIndex 101), (blockIndex 170), mark101, mark170, template346, [
       (EN.Certificate.SharedKeys.v32088, maskMove372), (EN.Certificate.SharedKeys.v38320,
       maskMove1125)]⟩,
     ⟨(blockIndex 101), (blockIndex 171), mark101, mark171, template346, [
       (EN.Certificate.SharedKeys.v32114, maskMove372), (EN.Certificate.SharedKeys.v38324,
       maskMove1125)]⟩,
     ⟨(blockIndex 101), (blockIndex 172), mark101, mark172, template346, [
       (EN.Certificate.SharedKeys.v32124, maskMove372), (EN.Certificate.SharedKeys.v38319,
       maskMove1125)]⟩,
     ⟨(blockIndex 101), (blockIndex 173), mark101, mark173, template347, [
       (EN.Certificate.SharedKeys.v27651, maskMove382), (EN.Certificate.SharedKeys.v38798,
       maskMove1132)]⟩,
     ⟨(blockIndex 101), (blockIndex 174), mark101, mark174, template347, [
       (EN.Certificate.SharedKeys.v27686, maskMove382), (EN.Certificate.SharedKeys.v38808,
       maskMove1132)]⟩,
     ⟨(blockIndex 101), (blockIndex 175), mark101, mark175, template347, [
       (EN.Certificate.SharedKeys.v27684, maskMove382), (EN.Certificate.SharedKeys.v38816,
       maskMove1132)]⟩,
     ⟨(blockIndex 101), (blockIndex 176), mark101, mark176, template347, [
       (EN.Certificate.SharedKeys.v27659, maskMove382), (EN.Certificate.SharedKeys.v38820,
       maskMove1132)]⟩,
     ⟨(blockIndex 101), (blockIndex 177), mark101, mark177, template347, [
       (EN.Certificate.SharedKeys.v27642, maskMove382), (EN.Certificate.SharedKeys.v38818,
       maskMove1132)]⟩] (by checked_rfl)

end Representatives13536

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives13568


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0010

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 101), (blockIndex 178), mark101, mark178, template347, [
      (EN.Certificate.SharedKeys.v27666, maskMove382), (EN.Certificate.SharedKeys.v38801,
      maskMove1133)]⟩,
     ⟨(blockIndex 101), (blockIndex 179), mark101, mark179, template347, [
       (EN.Certificate.SharedKeys.v27677, maskMove382), (EN.Certificate.SharedKeys.v38822,
       maskMove1132)]⟩,
     ⟨(blockIndex 101), (blockIndex 180), mark101, mark180, template347, [
       (EN.Certificate.SharedKeys.v27685, maskMove382), (EN.Certificate.SharedKeys.v38817,
       maskMove1132)]⟩,
     ⟨(blockIndex 101), (blockIndex 181), mark101, mark181, template348, [
       (EN.Certificate.SharedKeys.v32283, maskMove385), (EN.Certificate.SharedKeys.v38841,
       maskMove1135)]⟩,
     ⟨(blockIndex 101), (blockIndex 182), mark101, mark182, template348, [
       (EN.Certificate.SharedKeys.v32326, maskMove385), (EN.Certificate.SharedKeys.v38851,
       maskMove1135)]⟩,
     ⟨(blockIndex 101), (blockIndex 183), mark101, mark183, template348, [
       (EN.Certificate.SharedKeys.v32325, maskMove385), (EN.Certificate.SharedKeys.v38859,
       maskMove1135)]⟩,
     ⟨(blockIndex 101), (blockIndex 184), mark101, mark184, template348, [
       (EN.Certificate.SharedKeys.v32322, maskMove385), (EN.Certificate.SharedKeys.v38835,
       maskMove1135)]⟩,
     ⟨(blockIndex 101), (blockIndex 185), mark101, mark185, template348, [
       (EN.Certificate.SharedKeys.v32300, maskMove385), (EN.Certificate.SharedKeys.v38863,
       maskMove1135)]⟩,
     ⟨(blockIndex 101), (blockIndex 186), mark101, mark186, template348, [
       (EN.Certificate.SharedKeys.v32273, maskMove385), (EN.Certificate.SharedKeys.v38861,
       maskMove1135)]⟩,
     ⟨(blockIndex 101), (blockIndex 187), mark101, mark187, template348, [
       (EN.Certificate.SharedKeys.v32292, maskMove385), (EN.Certificate.SharedKeys.v38844,
       maskMove1136)]⟩,
     ⟨(blockIndex 101), (blockIndex 188), mark101, mark188, template348, [
       (EN.Certificate.SharedKeys.v32313, maskMove385), (EN.Certificate.SharedKeys.v38865,
       maskMove1135)]⟩,
     ⟨(blockIndex 101), (blockIndex 189), mark101, mark189, template348, [
       (EN.Certificate.SharedKeys.v32327, maskMove385), (EN.Certificate.SharedKeys.v38860,
       maskMove1135)]⟩,
     ⟨(blockIndex 101), (blockIndex 190), mark101, mark190, template349, [
       (EN.Certificate.SharedKeys.v32248, maskMove420), (EN.Certificate.SharedKeys.v39155,
       maskMove1159)]⟩,
     ⟨(blockIndex 101), (blockIndex 191), mark101, mark191, template349, [
       (EN.Certificate.SharedKeys.v32231, maskMove420), (EN.Certificate.SharedKeys.v39162,
       maskMove1159)]⟩,
     ⟨(blockIndex 101), (blockIndex 192), mark101, mark192, template349, [
       (EN.Certificate.SharedKeys.v32244, maskMove420), (EN.Certificate.SharedKeys.v39168,
       maskMove1159)]⟩,
     ⟨(blockIndex 101), (blockIndex 193), mark101, mark193, template349, [
       (EN.Certificate.SharedKeys.v32214, maskMove420), (EN.Certificate.SharedKeys.v39170,
       maskMove1159)]⟩,
     ⟨(blockIndex 101), (blockIndex 194), mark101, mark194, template349, [
       (EN.Certificate.SharedKeys.v32246, maskMove420), (EN.Certificate.SharedKeys.v39169,
       maskMove1159)]⟩,
     ⟨(blockIndex 101), (blockIndex 195), mark101, mark195, template349, [
       (EN.Certificate.SharedKeys.v32223, maskMove420), (EN.Certificate.SharedKeys.v39172,
       maskMove1159)]⟩,
     ⟨(blockIndex 101), (blockIndex 196), mark101, mark196, template349, [
       (EN.Certificate.SharedKeys.v32238, maskMove420), (EN.Certificate.SharedKeys.v39128,
       maskMove1159)]⟩,
     ⟨(blockIndex 101), (blockIndex 197), mark101, mark197, template349, [
       (EN.Certificate.SharedKeys.v32245, maskMove420), (EN.Certificate.SharedKeys.v39147,
       maskMove1159)]⟩,
     ⟨(blockIndex 101), (blockIndex 198), mark101, mark198, template350, [
       (EN.Certificate.SharedKeys.v38159, maskMove423), (EN.Certificate.SharedKeys.v39233,
       maskMove1162)]⟩,
     ⟨(blockIndex 101), (blockIndex 199), mark101, mark199, template350, [
       (EN.Certificate.SharedKeys.v38163, maskMove423), (EN.Certificate.SharedKeys.v39240,
       maskMove1162)]⟩,
     ⟨(blockIndex 101), (blockIndex 200), mark101, mark200, template350, [
       (EN.Certificate.SharedKeys.v38170, maskMove423), (EN.Certificate.SharedKeys.v39246,
       maskMove1162)]⟩,
     ⟨(blockIndex 101), (blockIndex 201), mark101, mark201, template350, [
       (EN.Certificate.SharedKeys.v38149, maskMove423), (EN.Certificate.SharedKeys.v39195,
       maskMove1162)]⟩,
     ⟨(blockIndex 101), (blockIndex 202), mark101, mark202, template350, [
       (EN.Certificate.SharedKeys.v38167, maskMove424), (EN.Certificate.SharedKeys.v39248,
       maskMove1162)]⟩,
     ⟨(blockIndex 101), (blockIndex 203), mark101, mark203, template350, [
       (EN.Certificate.SharedKeys.v38154, maskMove424), (EN.Certificate.SharedKeys.v39247,
       maskMove1162)]⟩,
     ⟨(blockIndex 101), (blockIndex 204), mark101, mark204, template350, [
       (EN.Certificate.SharedKeys.v38174, maskMove423), (EN.Certificate.SharedKeys.v39250,
       maskMove1162)]⟩,
     ⟨(blockIndex 101), (blockIndex 205), mark101, mark205, template350, [
       (EN.Certificate.SharedKeys.v38171, maskMove423), (EN.Certificate.SharedKeys.v39206,
       maskMove1162)]⟩,
     ⟨(blockIndex 101), (blockIndex 206), mark101, mark206, template350, [
       (EN.Certificate.SharedKeys.v38172, maskMove423), (EN.Certificate.SharedKeys.v39225,
       maskMove1162)]⟩,
     ⟨(blockIndex 101), (blockIndex 207), mark101, mark207, template351, [
       (EN.Certificate.SharedKeys.v35029, maskMove437), (EN.Certificate.SharedKeys.v39311,
       maskMove1179)]⟩,
     ⟨(blockIndex 101), (blockIndex 208), mark101, mark208, template351, [
       (EN.Certificate.SharedKeys.v35038, maskMove437), (EN.Certificate.SharedKeys.v39318,
       maskMove1179)]⟩,
     ⟨(blockIndex 101), (blockIndex 209), mark101, mark209, template351, [
       (EN.Certificate.SharedKeys.v35041, maskMove437), (EN.Certificate.SharedKeys.v39324,
       maskMove1179)]⟩] (by checked_rfl)

end Representatives13568

namespace Representatives13600


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part010

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0010

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 101), (blockIndex 210), mark101, mark210, template351, [
      (EN.Certificate.SharedKeys.v35009, maskMove437), (EN.Certificate.SharedKeys.v39326,
      maskMove1179)]⟩,
     ⟨(blockIndex 101), (blockIndex 211), mark101, mark211, template351, [
       (EN.Certificate.SharedKeys.v35016, maskMove437), (EN.Certificate.SharedKeys.v39325,
       maskMove1179)]⟩,
     ⟨(blockIndex 101), (blockIndex 212), mark101, mark212, template351, [
       (EN.Certificate.SharedKeys.v35030, maskMove438), (EN.Certificate.SharedKeys.v39273,
       maskMove1179)]⟩,
     ⟨(blockIndex 101), (blockIndex 213), mark101, mark213, template351, [
       (EN.Certificate.SharedKeys.v35034, maskMove437), (EN.Certificate.SharedKeys.v39328,
       maskMove1179)]⟩,
     ⟨(blockIndex 101), (blockIndex 214), mark101, mark214, template351, [
       (EN.Certificate.SharedKeys.v35039, maskMove438), (EN.Certificate.SharedKeys.v39284,
       maskMove1179)]⟩,
     ⟨(blockIndex 101), (blockIndex 215), mark101, mark215, template351, [
       (EN.Certificate.SharedKeys.v35042, maskMove437), (EN.Certificate.SharedKeys.v39303,
       maskMove1179)]⟩,
     ⟨(blockIndex 101), (blockIndex 216), mark101, mark216, template352, [
       (EN.Certificate.SharedKeys.v38199, maskMove440), (EN.Certificate.SharedKeys.v39402,
       maskMove1184)]⟩,
     ⟨(blockIndex 101), (blockIndex 217), mark101, mark217, template352, [
       (EN.Certificate.SharedKeys.v38228, maskMove440), (EN.Certificate.SharedKeys.v39409,
       maskMove1184)]⟩,
     ⟨(blockIndex 101), (blockIndex 218), mark101, mark218, template352, [
       (EN.Certificate.SharedKeys.v38231, maskMove440), (EN.Certificate.SharedKeys.v39415,
       maskMove1184)]⟩,
     ⟨(blockIndex 101), (blockIndex 219), mark101, mark219, template352, [
       (EN.Certificate.SharedKeys.v38226, maskMove440), (EN.Certificate.SharedKeys.v39352,
       maskMove1184)]⟩,
     ⟨(blockIndex 101), (blockIndex 220), mark101, mark220, template352, [
       (EN.Certificate.SharedKeys.v38208, maskMove440), (EN.Certificate.SharedKeys.v39417,
       maskMove1184)]⟩,
     ⟨(blockIndex 101), (blockIndex 221), mark101, mark221, template352, [
       (EN.Certificate.SharedKeys.v38190, maskMove440), (EN.Certificate.SharedKeys.v39416,
       maskMove1184)]⟩,
     ⟨(blockIndex 101), (blockIndex 222), mark101, mark222, template352, [
       (EN.Certificate.SharedKeys.v38201, maskMove441), (EN.Certificate.SharedKeys.v39364,
       maskMove1184)]⟩,
     ⟨(blockIndex 101), (blockIndex 223), mark101, mark223, template352, [
       (EN.Certificate.SharedKeys.v38219, maskMove440), (EN.Certificate.SharedKeys.v39419,
       maskMove1184)]⟩,
     ⟨(blockIndex 101), (blockIndex 224), mark101, mark224, template352, [
       (EN.Certificate.SharedKeys.v38230, maskMove441), (EN.Certificate.SharedKeys.v39375,
       maskMove1184)]⟩,
     ⟨(blockIndex 101), (blockIndex 225), mark101, mark225, template352, [
       (EN.Certificate.SharedKeys.v38232, maskMove440), (EN.Certificate.SharedKeys.v39394,
       maskMove1184)]⟩,
     ⟨(blockIndex 101), (blockIndex 226), mark101, mark226, template353, [
       (EN.Certificate.SharedKeys.v28515, maskMove538), (EN.Certificate.SharedKeys.v38877,
       maskMove1304)]⟩,
     ⟨(blockIndex 101), (blockIndex 227), mark101, mark227, template353, [
       (EN.Certificate.SharedKeys.v28529, maskMove538), (EN.Certificate.SharedKeys.v38887,
       maskMove1304)]⟩,
     ⟨(blockIndex 101), (blockIndex 228), mark101, mark228, template353, [
       (EN.Certificate.SharedKeys.v28527, maskMove538), (EN.Certificate.SharedKeys.v38895,
       maskMove1304)]⟩,
     ⟨(blockIndex 101), (blockIndex 229), mark101, mark229, template353, [
       (EN.Certificate.SharedKeys.v28520, maskMove538), (EN.Certificate.SharedKeys.v38901,
       maskMove1304)]⟩,
     ⟨(blockIndex 101), (blockIndex 230), mark101, mark230, template353, [
       (EN.Certificate.SharedKeys.v28485, maskMove538), (EN.Certificate.SharedKeys.v38897,
       maskMove1304)]⟩,
     ⟨(blockIndex 101), (blockIndex 231), mark101, mark231, template353, [
       (EN.Certificate.SharedKeys.v28494, maskMove538), (EN.Certificate.SharedKeys.v38899,
       maskMove1304)]⟩,
     ⟨(blockIndex 101), (blockIndex 232), mark101, mark232, template353, [
       (EN.Certificate.SharedKeys.v28502, maskMove538), (EN.Certificate.SharedKeys.v38880,
       maskMove1305)]⟩,
     ⟨(blockIndex 101), (blockIndex 233), mark101, mark233, template353, [
       (EN.Certificate.SharedKeys.v28528, maskMove538), (EN.Certificate.SharedKeys.v38896,
       maskMove1304)]⟩,
     ⟨(blockIndex 101), (blockIndex 234), mark101, mark234, template354, [
       (EN.Certificate.SharedKeys.v32684, maskMove543), (EN.Certificate.SharedKeys.v38920,
       maskMove1307)]⟩,
     ⟨(blockIndex 101), (blockIndex 235), mark101, mark235, template354, [
       (EN.Certificate.SharedKeys.v32703, maskMove543), (EN.Certificate.SharedKeys.v38930,
       maskMove1307)]⟩,
     ⟨(blockIndex 101), (blockIndex 236), mark101, mark236, template354, [
       (EN.Certificate.SharedKeys.v32702, maskMove543), (EN.Certificate.SharedKeys.v38938,
       maskMove1307)]⟩,
     ⟨(blockIndex 101), (blockIndex 237), mark101, mark237, template354, [
       (EN.Certificate.SharedKeys.v32699, maskMove543), (EN.Certificate.SharedKeys.v38914,
       maskMove1307)]⟩,
     ⟨(blockIndex 101), (blockIndex 238), mark101, mark238, template354, [
       (EN.Certificate.SharedKeys.v32690, maskMove543), (EN.Certificate.SharedKeys.v38944,
       maskMove1307)]⟩,
     ⟨(blockIndex 101), (blockIndex 239), mark101, mark239, template354, [
       (EN.Certificate.SharedKeys.v32650, maskMove543), (EN.Certificate.SharedKeys.v38940,
       maskMove1307)]⟩,
     ⟨(blockIndex 101), (blockIndex 240), mark101, mark240, template354, [
       (EN.Certificate.SharedKeys.v32669, maskMove543), (EN.Certificate.SharedKeys.v38942,
       maskMove1307)]⟩,
     ⟨(blockIndex 101), (blockIndex 241), mark101, mark241, template354, [
       (EN.Certificate.SharedKeys.v32660, maskMove543), (EN.Certificate.SharedKeys.v38923,
       maskMove1308)]⟩] (by checked_rfl)

end Representatives13600

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives13632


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
    [⟨(blockIndex 101), (blockIndex 242), mark101, mark242, template354, [
      (EN.Certificate.SharedKeys.v32704, maskMove543), (EN.Certificate.SharedKeys.v38939,
      maskMove1307)]⟩,
     ⟨(blockIndex 101), (blockIndex 243), mark101, mark243, template355, [
       (EN.Certificate.SharedKeys.v29772, maskMove550), (EN.Certificate.SharedKeys.v38998,
       maskMove1315)]⟩,
     ⟨(blockIndex 101), (blockIndex 244), mark101, mark244, template355, [
       (EN.Certificate.SharedKeys.v29815, maskMove550), (EN.Certificate.SharedKeys.v39005,
       maskMove1315)]⟩,
     ⟨(blockIndex 101), (blockIndex 245), mark101, mark245, template355, [
       (EN.Certificate.SharedKeys.v29814, maskMove550), (EN.Certificate.SharedKeys.v39011,
       maskMove1315)]⟩,
     ⟨(blockIndex 101), (blockIndex 246), mark101, mark246, template355, [
       (EN.Certificate.SharedKeys.v29789, maskMove550), (EN.Certificate.SharedKeys.v39013,
       maskMove1315)]⟩,
     ⟨(blockIndex 101), (blockIndex 247), mark101, mark247, template355, [
       (EN.Certificate.SharedKeys.v29762, maskMove550), (EN.Certificate.SharedKeys.v39012,
       maskMove1315)]⟩,
     ⟨(blockIndex 101), (blockIndex 248), mark101, mark248, template355, [
       (EN.Certificate.SharedKeys.v29781, maskMove550), (EN.Certificate.SharedKeys.v38960,
       maskMove1315)]⟩,
     ⟨(blockIndex 101), (blockIndex 249), mark101, mark249, template355, [
       (EN.Certificate.SharedKeys.v29807, maskMove550), (EN.Certificate.SharedKeys.v39015,
       maskMove1315)]⟩,
     ⟨(blockIndex 101), (blockIndex 250), mark101, mark250, template355, [
       (EN.Certificate.SharedKeys.v29802, maskMove550), (EN.Certificate.SharedKeys.v38971,
       maskMove1315)]⟩,
     ⟨(blockIndex 101), (blockIndex 251), mark101, mark251, template355, [
       (EN.Certificate.SharedKeys.v29816, maskMove550), (EN.Certificate.SharedKeys.v38990,
       maskMove1315)]⟩,
     ⟨(blockIndex 101), (blockIndex 252), mark101, mark252, template356, [
       (EN.Certificate.SharedKeys.v33247, maskMove553), (EN.Certificate.SharedKeys.v39089,
       maskMove1317)]⟩,
     ⟨(blockIndex 101), (blockIndex 253), mark101, mark253, template356, [
       (EN.Certificate.SharedKeys.v33300, maskMove553), (EN.Certificate.SharedKeys.v39096,
       maskMove1317)]⟩,
     ⟨(blockIndex 101), (blockIndex 254), mark101, mark254, template356, [
       (EN.Certificate.SharedKeys.v33299, maskMove553), (EN.Certificate.SharedKeys.v39102,
       maskMove1317)]⟩,
     ⟨(blockIndex 101), (blockIndex 255), mark101, mark255, template356, [
       (EN.Certificate.SharedKeys.v33296, maskMove553), (EN.Certificate.SharedKeys.v39039,
       maskMove1317)]⟩,
     ⟨(blockIndex 101), (blockIndex 256), mark101, mark256, template356, [
       (EN.Certificate.SharedKeys.v33266, maskMove553), (EN.Certificate.SharedKeys.v39104,
       maskMove1317)]⟩,
     ⟨(blockIndex 101), (blockIndex 257), mark101, mark257, template356, [
       (EN.Certificate.SharedKeys.v33236, maskMove553), (EN.Certificate.SharedKeys.v39103,
       maskMove1317)]⟩,
     ⟨(blockIndex 101), (blockIndex 258), mark101, mark258, template356, [
       (EN.Certificate.SharedKeys.v33257, maskMove553), (EN.Certificate.SharedKeys.v39051,
       maskMove1317)]⟩,
     ⟨(blockIndex 101), (blockIndex 259), mark101, mark259, template356, [
       (EN.Certificate.SharedKeys.v33287, maskMove553), (EN.Certificate.SharedKeys.v39106,
       maskMove1317)]⟩,
     ⟨(blockIndex 101), (blockIndex 260), mark101, mark260, template356, [
       (EN.Certificate.SharedKeys.v33281, maskMove553), (EN.Certificate.SharedKeys.v39062,
       maskMove1317)]⟩,
     ⟨(blockIndex 101), (blockIndex 261), mark101, mark261, template356, [
       (EN.Certificate.SharedKeys.v33301, maskMove553), (EN.Certificate.SharedKeys.v39081,
       maskMove1317)]⟩,
     ⟨(blockIndex 101), (blockIndex 262), mark101, mark262, template357, [
       (EN.Certificate.SharedKeys.v37070, maskMove585), (EN.Certificate.SharedKeys.v39480,
       maskMove1352)]⟩,
     ⟨(blockIndex 101), (blockIndex 263), mark101, mark263, template357, [
       (EN.Certificate.SharedKeys.v37086, maskMove584), (EN.Certificate.SharedKeys.v39487,
       maskMove1352)]⟩,
     ⟨(blockIndex 101), (blockIndex 264), mark101, mark264, template357, [
       (EN.Certificate.SharedKeys.v37089, maskMove584), (EN.Certificate.SharedKeys.v39493,
       maskMove1352)]⟩,
     ⟨(blockIndex 101), (blockIndex 265), mark101, mark265, template357, [
       (EN.Certificate.SharedKeys.v37078, maskMove585), (EN.Certificate.SharedKeys.v39495,
       maskMove1352)]⟩,
     ⟨(blockIndex 101), (blockIndex 266), mark101, mark266, template357, [
       (EN.Certificate.SharedKeys.v37060, maskMove584), (EN.Certificate.SharedKeys.v39494,
       maskMove1352)]⟩,
     ⟨(blockIndex 101), (blockIndex 267), mark101, mark267, template357, [
       (EN.Certificate.SharedKeys.v37076, maskMove584), (EN.Certificate.SharedKeys.v39497,
       maskMove1352)]⟩,
     ⟨(blockIndex 101), (blockIndex 268), mark101, mark268, template357, [
       (EN.Certificate.SharedKeys.v37088, maskMove585), (EN.Certificate.SharedKeys.v39453,
       maskMove1352)]⟩,
     ⟨(blockIndex 101), (blockIndex 269), mark101, mark269, template357, [
       (EN.Certificate.SharedKeys.v37068, maskMove584), (EN.Certificate.SharedKeys.v39442,
       maskMove1352)]⟩,
     ⟨(blockIndex 101), (blockIndex 270), mark101, mark270, template357, [
       (EN.Certificate.SharedKeys.v37090, maskMove585), (EN.Certificate.SharedKeys.v39472,
       maskMove1352)]⟩,
     ⟨(blockIndex 101), (blockIndex 271), mark101, mark271, template358, [
       (EN.Certificate.SharedKeys.v38731, maskMove587), (EN.Certificate.SharedKeys.v39571,
       maskMove1357)]⟩,
     ⟨(blockIndex 101), (blockIndex 272), mark101, mark272, template358, [
       (EN.Certificate.SharedKeys.v38736, maskMove587), (EN.Certificate.SharedKeys.v39578,
       maskMove1357)]⟩,
     ⟨(blockIndex 101), (blockIndex 273), mark101, mark273, template358, [
       (EN.Certificate.SharedKeys.v38743, maskMove587), (EN.Certificate.SharedKeys.v39584,
       maskMove1357)]⟩] (by checked_rfl)

end Representatives13632

namespace Representatives13664


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part011

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0010

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 101), (blockIndex 274), mark101, mark274, template358, [
      (EN.Certificate.SharedKeys.v38725, maskMove587), (EN.Certificate.SharedKeys.v39521,
      maskMove1357)]⟩,
     ⟨(blockIndex 101), (blockIndex 275), mark101, mark275, template358, [
       (EN.Certificate.SharedKeys.v38742, maskMove590), (EN.Certificate.SharedKeys.v39586,
       maskMove1357)]⟩,
     ⟨(blockIndex 101), (blockIndex 276), mark101, mark276, template358, [
       (EN.Certificate.SharedKeys.v38728, maskMove589), (EN.Certificate.SharedKeys.v39585,
       maskMove1357)]⟩,
     ⟨(blockIndex 101), (blockIndex 277), mark101, mark277, template358, [
       (EN.Certificate.SharedKeys.v38740, maskMove589), (EN.Certificate.SharedKeys.v39588,
       maskMove1357)]⟩,
     ⟨(blockIndex 101), (blockIndex 278), mark101, mark278, template358, [
       (EN.Certificate.SharedKeys.v38738, maskMove588), (EN.Certificate.SharedKeys.v39544,
       maskMove1357)]⟩,
     ⟨(blockIndex 101), (blockIndex 279), mark101, mark279, template358, [
       (EN.Certificate.SharedKeys.v38734, maskMove588), (EN.Certificate.SharedKeys.v39533,
       maskMove1357)]⟩,
     ⟨(blockIndex 101), (blockIndex 280), mark101, mark280, template358, [
       (EN.Certificate.SharedKeys.v38744, maskMove587), (EN.Certificate.SharedKeys.v39563,
       maskMove1357)]⟩,
     ⟨(blockIndex 101), (blockIndex 281), mark101, mark281, template359, [
       (EN.Certificate.SharedKeys.v37159, maskMove601), (EN.Certificate.SharedKeys.v39662,
       maskMove1372)]⟩,
     ⟨(blockIndex 101), (blockIndex 282), mark101, mark282, template359, [
       (EN.Certificate.SharedKeys.v37203, maskMove601), (EN.Certificate.SharedKeys.v39669,
       maskMove1372)]⟩,
     ⟨(blockIndex 101), (blockIndex 283), mark101, mark283, template359, [
       (EN.Certificate.SharedKeys.v37204, maskMove601), (EN.Certificate.SharedKeys.v39675,
       maskMove1372)]⟩,
     ⟨(blockIndex 101), (blockIndex 284), mark101, mark284, template359, [
       (EN.Certificate.SharedKeys.v37168, maskMove601), (EN.Certificate.SharedKeys.v39677,
       maskMove1372)]⟩,
     ⟨(blockIndex 101), (blockIndex 285), mark101, mark285, template359, [
       (EN.Certificate.SharedKeys.v37138, maskMove601), (EN.Certificate.SharedKeys.v39676,
       maskMove1372)]⟩,
     ⟨(blockIndex 101), (blockIndex 286), mark101, mark286, template359, [
       (EN.Certificate.SharedKeys.v37149, maskMove601), (EN.Certificate.SharedKeys.v39612,
       maskMove1372)]⟩,
     ⟨(blockIndex 101), (blockIndex 287), mark101, mark287, template359, [
       (EN.Certificate.SharedKeys.v37189, maskMove601), (EN.Certificate.SharedKeys.v39679,
       maskMove1372)]⟩,
     ⟨(blockIndex 101), (blockIndex 288), mark101, mark288, template359, [
       (EN.Certificate.SharedKeys.v37198, maskMove601), (EN.Certificate.SharedKeys.v39635,
       maskMove1372)]⟩,
     ⟨(blockIndex 101), (blockIndex 289), mark101, mark289, template359, [
       (EN.Certificate.SharedKeys.v37183, maskMove601), (EN.Certificate.SharedKeys.v39624,
       maskMove1372)]⟩,
     ⟨(blockIndex 101), (blockIndex 290), mark101, mark290, template359, [
       (EN.Certificate.SharedKeys.v37201, maskMove601), (EN.Certificate.SharedKeys.v39654,
       maskMove1372)]⟩,
     ⟨(blockIndex 101), (blockIndex 291), mark101, mark291, template360, [
       (EN.Certificate.SharedKeys.v38775, maskMove604), (EN.Certificate.SharedKeys.v39767,
       maskMove1375)]⟩,
     ⟨(blockIndex 101), (blockIndex 292), mark101, mark292, template360, [
       (EN.Certificate.SharedKeys.v38791, maskMove603), (EN.Certificate.SharedKeys.v39774,
       maskMove1375)]⟩,
     ⟨(blockIndex 101), (blockIndex 293), mark101, mark293, template360, [
       (EN.Certificate.SharedKeys.v38794, maskMove603), (EN.Certificate.SharedKeys.v39780,
       maskMove1375)]⟩,
     ⟨(blockIndex 101), (blockIndex 294), mark101, mark294, template360, [
       (EN.Certificate.SharedKeys.v38754, maskMove603), (EN.Certificate.SharedKeys.v39704,
       maskMove1375)]⟩,
     ⟨(blockIndex 101), (blockIndex 295), mark101, mark295, template360, [
       (EN.Certificate.SharedKeys.v38783, maskMove604), (EN.Certificate.SharedKeys.v39782,
       maskMove1375)]⟩,
     ⟨(blockIndex 101), (blockIndex 296), mark101, mark296, template360, [
       (EN.Certificate.SharedKeys.v38759, maskMove604), (EN.Certificate.SharedKeys.v39781,
       maskMove1375)]⟩,
     ⟨(blockIndex 101), (blockIndex 297), mark101, mark297, template360, [
       (EN.Certificate.SharedKeys.v38765, maskMove603), (EN.Certificate.SharedKeys.v39717,
       maskMove1375)]⟩,
     ⟨(blockIndex 101), (blockIndex 298), mark101, mark298, template360, [
       (EN.Certificate.SharedKeys.v38793, maskMove604), (EN.Certificate.SharedKeys.v39784,
       maskMove1375)]⟩,
     ⟨(blockIndex 101), (blockIndex 299), mark101, mark299, template360, [
       (EN.Certificate.SharedKeys.v38779, maskMove603), (EN.Certificate.SharedKeys.v39740,
       maskMove1375)]⟩,
     ⟨(blockIndex 101), (blockIndex 300), mark101, mark300, template360, [
       (EN.Certificate.SharedKeys.v38771, maskMove603), (EN.Certificate.SharedKeys.v39729,
       maskMove1375)]⟩,
     ⟨(blockIndex 101), (blockIndex 301), mark101, mark301, template360, [
       (EN.Certificate.SharedKeys.v38786, maskMove603), (EN.Certificate.SharedKeys.v39759,
       maskMove1375)]⟩,
     ⟨(blockIndex 102), (blockIndex 102), mark102, mark102, template338, [
       (EN.Certificate.SharedKeys.v20079, maskMove226), (EN.Certificate.SharedKeys.v30928,
       maskMove963)]⟩,
     ⟨(blockIndex 102), (blockIndex 103), mark102, mark103, template338, [
       (EN.Certificate.SharedKeys.v20066, maskMove226), (EN.Certificate.SharedKeys.v30917,
       maskMove963)]⟩,
     ⟨(blockIndex 102), (blockIndex 104), mark102, mark104, template338, [
       (EN.Certificate.SharedKeys.v20080, maskMove227), (EN.Certificate.SharedKeys.v30923,
       maskMove964)]⟩,
     ⟨(blockIndex 102), (blockIndex 105), mark102, mark105, template338, [
       (EN.Certificate.SharedKeys.v20081, maskMove226), (EN.Certificate.SharedKeys.v30930,
       maskMove963)]⟩] (by checked_rfl)

end Representatives13664

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives13696


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0010

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 102), (blockIndex 106), mark102, mark106, template338, [
      (EN.Certificate.SharedKeys.v20082, maskMove227), (EN.Certificate.SharedKeys.v30929,
      maskMove964)]⟩,
     ⟨(blockIndex 102), (blockIndex 107), mark102, mark107, template339, [
       (EN.Certificate.SharedKeys.v20957, maskMove228), (EN.Certificate.SharedKeys.v31024,
       maskMove965)]⟩,
     ⟨(blockIndex 102), (blockIndex 108), mark102, mark108, template339, [
       (EN.Certificate.SharedKeys.v20965, maskMove228), (EN.Certificate.SharedKeys.v31045,
       maskMove965)]⟩,
     ⟨(blockIndex 102), (blockIndex 109), mark102, mark109, template339, [
       (EN.Certificate.SharedKeys.v20973, maskMove228), (EN.Certificate.SharedKeys.v31054,
       maskMove965)]⟩,
     ⟨(blockIndex 102), (blockIndex 110), mark102, mark110, template339, [
       (EN.Certificate.SharedKeys.v20966, maskMove229), (EN.Certificate.SharedKeys.v31035,
       maskMove965)]⟩,
     ⟨(blockIndex 102), (blockIndex 111), mark102, mark111, template339, [
       (EN.Certificate.SharedKeys.v20982, maskMove228), (EN.Certificate.SharedKeys.v31080,
       maskMove965)]⟩,
     ⟨(blockIndex 102), (blockIndex 112), mark102, mark112, template339, [
       (EN.Certificate.SharedKeys.v20978, maskMove228), (EN.Certificate.SharedKeys.v31062,
       maskMove965)]⟩,
     ⟨(blockIndex 102), (blockIndex 113), mark102, mark113, template339, [
       (EN.Certificate.SharedKeys.v20983, maskMove228), (EN.Certificate.SharedKeys.v31069,
       maskMove965)]⟩,
     ⟨(blockIndex 102), (blockIndex 114), mark102, mark114, template339, [
       (EN.Certificate.SharedKeys.v20985, maskMove228), (EN.Certificate.SharedKeys.v31083,
       maskMove965)]⟩,
     ⟨(blockIndex 102), (blockIndex 115), mark102, mark115, template339, [
       (EN.Certificate.SharedKeys.v20986, maskMove228), (EN.Certificate.SharedKeys.v31081,
       maskMove965)]⟩,
     ⟨(blockIndex 102), (blockIndex 119), mark102, mark119, template340, [
       (EN.Certificate.SharedKeys.v26455, maskMove243), (EN.Certificate.SharedKeys.v36810,
       maskMove973)]⟩,
     ⟨(blockIndex 102), (blockIndex 120), mark102, mark120, template340, [
       (EN.Certificate.SharedKeys.v26447, maskMove243), (EN.Certificate.SharedKeys.v36800,
       maskMove973)]⟩,
     ⟨(blockIndex 102), (blockIndex 121), mark102, mark121, template340, [
       (EN.Certificate.SharedKeys.v26447, maskMove244), (EN.Certificate.SharedKeys.v36800,
       maskMove974)]⟩,
     ⟨(blockIndex 102), (blockIndex 122), mark102, mark122, template340, [
       (EN.Certificate.SharedKeys.v26456, maskMove244), (EN.Certificate.SharedKeys.v36811,
       maskMove974)]⟩,
     ⟨(blockIndex 102), (blockIndex 123), mark102, mark123, template340, [
       (EN.Certificate.SharedKeys.v26452, maskMove243), (EN.Certificate.SharedKeys.v36806,
       maskMove973)]⟩,
     ⟨(blockIndex 102), (blockIndex 124), mark102, mark124, template341, [
       (EN.Certificate.SharedKeys.v26847, maskMove245), (EN.Certificate.SharedKeys.v36871,
       maskMove975)]⟩,
     ⟨(blockIndex 102), (blockIndex 125), mark102, mark125, template341, [
       (EN.Certificate.SharedKeys.v26857, maskMove245), (EN.Certificate.SharedKeys.v36880,
       maskMove975)]⟩,
     ⟨(blockIndex 102), (blockIndex 126), mark102, mark126, template341, [
       (EN.Certificate.SharedKeys.v26874, maskMove245), (EN.Certificate.SharedKeys.v36886,
       maskMove975)]⟩,
     ⟨(blockIndex 102), (blockIndex 127), mark102, mark127, template341, [
       (EN.Certificate.SharedKeys.v26866, maskMove245), (EN.Certificate.SharedKeys.v36873,
       maskMove976)]⟩,
     ⟨(blockIndex 102), (blockIndex 128), mark102, mark128, template341, [
       (EN.Certificate.SharedKeys.v26899, maskMove245), (EN.Certificate.SharedKeys.v36903,
       maskMove975)]⟩,
     ⟨(blockIndex 102), (blockIndex 129), mark102, mark129, template341, [
       (EN.Certificate.SharedKeys.v26881, maskMove245), (EN.Certificate.SharedKeys.v36892,
       maskMove975)]⟩,
     ⟨(blockIndex 102), (blockIndex 130), mark102, mark130, template341, [
       (EN.Certificate.SharedKeys.v26887, maskMove245), (EN.Certificate.SharedKeys.v36898,
       maskMove975)]⟩,
     ⟨(blockIndex 102), (blockIndex 131), mark102, mark131, template341, [
       (EN.Certificate.SharedKeys.v26901, maskMove245), (EN.Certificate.SharedKeys.v36905,
       maskMove975)]⟩,
     ⟨(blockIndex 102), (blockIndex 132), mark102, mark132, template341, [
       (EN.Certificate.SharedKeys.v26892, maskMove245), (EN.Certificate.SharedKeys.v36894,
       maskMove976)]⟩,
     ⟨(blockIndex 102), (blockIndex 133), mark102, mark133, template342, [
       (EN.Certificate.SharedKeys.v28202, maskMove263), (EN.Certificate.SharedKeys.v37877,
       maskMove995)]⟩,
     ⟨(blockIndex 102), (blockIndex 134), mark102, mark134, template342, [
       (EN.Certificate.SharedKeys.v28217, maskMove263), (EN.Certificate.SharedKeys.v37885,
       maskMove995)]⟩,
     ⟨(blockIndex 102), (blockIndex 135), mark102, mark135, template342, [
       (EN.Certificate.SharedKeys.v28218, maskMove263), (EN.Certificate.SharedKeys.v37892,
       maskMove995)]⟩,
     ⟨(blockIndex 102), (blockIndex 136), mark102, mark136, template342, [
       (EN.Certificate.SharedKeys.v28211, maskMove263), (EN.Certificate.SharedKeys.v37906,
       maskMove995)]⟩,
     ⟨(blockIndex 102), (blockIndex 137), mark102, mark137, template342, [
       (EN.Certificate.SharedKeys.v28192, maskMove263), (EN.Certificate.SharedKeys.v37899,
       maskMove995)]⟩,
     ⟨(blockIndex 102), (blockIndex 138), mark102, mark138, template342, [
       (EN.Certificate.SharedKeys.v28212, maskMove263), (EN.Certificate.SharedKeys.v37899,
       maskMove996)]⟩,
     ⟨(blockIndex 102), (blockIndex 139), mark102, mark139, template342, [
       (EN.Certificate.SharedKeys.v28214, maskMove263), (EN.Certificate.SharedKeys.v37909,
       maskMove995)]⟩,
     ⟨(blockIndex 102), (blockIndex 140), mark102, mark140, template342, [
       (EN.Certificate.SharedKeys.v28219, maskMove263), (EN.Certificate.SharedKeys.v37909,
       maskMove996)]⟩] (by checked_rfl)

end Representatives13696

namespace Representatives13728


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0010

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 102), (blockIndex 141), mark102, mark141, template342, [
      (EN.Certificate.SharedKeys.v28215, maskMove263), (EN.Certificate.SharedKeys.v37908,
      maskMove995)]⟩,
     ⟨(blockIndex 102), (blockIndex 142), mark102, mark142, template343, [
       (EN.Certificate.SharedKeys.v30780, maskMove265), (EN.Certificate.SharedKeys.v37930,
       maskMove1001)]⟩,
     ⟨(blockIndex 102), (blockIndex 143), mark102, mark143, template343, [
       (EN.Certificate.SharedKeys.v30789, maskMove265), (EN.Certificate.SharedKeys.v37941,
       maskMove1001)]⟩,
     ⟨(blockIndex 102), (blockIndex 144), mark102, mark144, template343, [
       (EN.Certificate.SharedKeys.v30798, maskMove265), (EN.Certificate.SharedKeys.v37948,
       maskMove1001)]⟩,
     ⟨(blockIndex 102), (blockIndex 145), mark102, mark145, template343, [
       (EN.Certificate.SharedKeys.v30790, maskMove266), (EN.Certificate.SharedKeys.v37933,
       maskMove1002)]⟩,
     ⟨(blockIndex 102), (blockIndex 146), mark102, mark146, template343, [
       (EN.Certificate.SharedKeys.v30809, maskMove265), (EN.Certificate.SharedKeys.v37966,
       maskMove1001)]⟩,
     ⟨(blockIndex 102), (blockIndex 147), mark102, mark147, template343, [
       (EN.Certificate.SharedKeys.v30804, maskMove265), (EN.Certificate.SharedKeys.v37959,
       maskMove1001)]⟩,
     ⟨(blockIndex 102), (blockIndex 148), mark102, mark148, template343, [
       (EN.Certificate.SharedKeys.v30810, maskMove265), (EN.Certificate.SharedKeys.v37954,
       maskMove1001)]⟩,
     ⟨(blockIndex 102), (blockIndex 149), mark102, mark149, template343, [
       (EN.Certificate.SharedKeys.v30812, maskMove265), (EN.Certificate.SharedKeys.v37970,
       maskMove1001)]⟩,
     ⟨(blockIndex 102), (blockIndex 150), mark102, mark150, template343, [
       (EN.Certificate.SharedKeys.v30815, maskMove265), (EN.Certificate.SharedKeys.v37968,
       maskMove1001)]⟩,
     ⟨(blockIndex 102), (blockIndex 151), mark102, mark151, template343, [
       (EN.Certificate.SharedKeys.v30813, maskMove265), (EN.Certificate.SharedKeys.v37962,
       maskMove1002)]⟩,
     ⟨(blockIndex 102), (blockIndex 152), mark102, mark152, template344, [
       (EN.Certificate.SharedKeys.v08685, maskMove22)]⟩,
     ⟨(blockIndex 102), (blockIndex 153), mark102, mark153, template345, [
       (EN.Certificate.SharedKeys.v26522, maskMove369), (EN.Certificate.SharedKeys.v38263,
       maskMove1121)]⟩,
     ⟨(blockIndex 102), (blockIndex 154), mark102, mark154, template344, [
       (EN.Certificate.SharedKeys.v08734, maskMove22)]⟩,
     ⟨(blockIndex 102), (blockIndex 155), mark102, mark155, template345, [
       (EN.Certificate.SharedKeys.v26526, maskMove369), (EN.Certificate.SharedKeys.v38271,
       maskMove1121)]⟩,
     ⟨(blockIndex 102), (blockIndex 156), mark102, mark156, template344, [
       (EN.Certificate.SharedKeys.v08776, maskMove22)]⟩,
     ⟨(blockIndex 102), (blockIndex 157), mark102, mark157, template345, [
       (EN.Certificate.SharedKeys.v26500, maskMove369), (EN.Certificate.SharedKeys.v38278,
       maskMove1121)]⟩,
     ⟨(blockIndex 102), (blockIndex 158), mark102, mark158, template344, [
       (EN.Certificate.SharedKeys.v08839, maskMove22)]⟩,
     ⟨(blockIndex 102), (blockIndex 159), mark102, mark159, template345, [
       (EN.Certificate.SharedKeys.v26521, maskMove369), (EN.Certificate.SharedKeys.v38283,
       maskMove1122)]⟩,
     ⟨(blockIndex 102), (blockIndex 160), mark102, mark160, template344, [
       (EN.Certificate.SharedKeys.v08811, maskMove22)]⟩,
     ⟨(blockIndex 102), (blockIndex 161), mark102, mark161, template345, [
       (EN.Certificate.SharedKeys.v26515, maskMove369), (EN.Certificate.SharedKeys.v38284,
       maskMove1122)]⟩,
     ⟨(blockIndex 102), (blockIndex 162), mark102, mark162, template344, [
       (EN.Certificate.SharedKeys.v08853, maskMove22)]⟩,
     ⟨(blockIndex 102), (blockIndex 163), mark102, mark163, template345, [
       (EN.Certificate.SharedKeys.v26524, maskMove369), (EN.Certificate.SharedKeys.v38285,
       maskMove1122)]⟩,
     ⟨(blockIndex 102), (blockIndex 164), mark102, mark164, template345, [
       (EN.Certificate.SharedKeys.v26508, maskMove369), (EN.Certificate.SharedKeys.v38281,
       maskMove1122)]⟩,
     ⟨(blockIndex 102), (blockIndex 165), mark102, mark165, template346, [
       (EN.Certificate.SharedKeys.v32092, maskMove372), (EN.Certificate.SharedKeys.v38305,
       maskMove1125)]⟩,
     ⟨(blockIndex 102), (blockIndex 166), mark102, mark166, template346, [
       (EN.Certificate.SharedKeys.v32104, maskMove372), (EN.Certificate.SharedKeys.v38314,
       maskMove1125)]⟩,
     ⟨(blockIndex 102), (blockIndex 167), mark102, mark167, template346, [
       (EN.Certificate.SharedKeys.v32103, maskMove372), (EN.Certificate.SharedKeys.v38322,
       maskMove1125)]⟩,
     ⟨(blockIndex 102), (blockIndex 168), mark102, mark168, template346, [
       (EN.Certificate.SharedKeys.v32103, maskMove373), (EN.Certificate.SharedKeys.v38295,
       maskMove1125)]⟩,
     ⟨(blockIndex 102), (blockIndex 169), mark102, mark169, template346, [
       (EN.Certificate.SharedKeys.v32099, maskMove372), (EN.Certificate.SharedKeys.v38347,
       maskMove1125)]⟩,
     ⟨(blockIndex 102), (blockIndex 170), mark102, mark170, template346, [
       (EN.Certificate.SharedKeys.v32084, maskMove372), (EN.Certificate.SharedKeys.v38340,
       maskMove1125)]⟩,
     ⟨(blockIndex 102), (blockIndex 171), mark102, mark171, template346, [
       (EN.Certificate.SharedKeys.v32101, maskMove372), (EN.Certificate.SharedKeys.v38349,
       maskMove1125)]⟩,
     ⟨(blockIndex 102), (blockIndex 172), mark102, mark172, template346, [
       (EN.Certificate.SharedKeys.v32105, maskMove372), (EN.Certificate.SharedKeys.v38335,
       maskMove1125)]⟩] (by checked_rfl)

end Representatives13728

end EN.Certificate.ReplayFlagActions.Block339
end
end
end
end

/- ENReplay.Batches.GroupedProofsBlock339.B0010 -/
section
section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives13760


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0010

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 102), (blockIndex 173), mark102, mark173, template347, [
      (EN.Certificate.SharedKeys.v27646, maskMove382), (EN.Certificate.SharedKeys.v38804,
      maskMove1132)]⟩,
     ⟨(blockIndex 102), (blockIndex 174), mark102, mark174, template347, [
       (EN.Certificate.SharedKeys.v27661, maskMove382), (EN.Certificate.SharedKeys.v38813,
       maskMove1132)]⟩,
     ⟨(blockIndex 102), (blockIndex 175), mark102, mark175, template347, [
       (EN.Certificate.SharedKeys.v27659, maskMove382), (EN.Certificate.SharedKeys.v38820,
       maskMove1132)]⟩,
     ⟨(blockIndex 102), (blockIndex 176), mark102, mark176, template347, [
       (EN.Certificate.SharedKeys.v27654, maskMove382), (EN.Certificate.SharedKeys.v38826,
       maskMove1133)]⟩,
     ⟨(blockIndex 102), (blockIndex 177), mark102, mark177, template347, [
       (EN.Certificate.SharedKeys.v27637, maskMove382), (EN.Certificate.SharedKeys.v38824,
       maskMove1133)]⟩,
     ⟨(blockIndex 102), (blockIndex 178), mark102, mark178, template347, [
       (EN.Certificate.SharedKeys.v27655, maskMove382), (EN.Certificate.SharedKeys.v38803,
       maskMove1133)]⟩,
     ⟨(blockIndex 102), (blockIndex 179), mark102, mark179, template347, [
       (EN.Certificate.SharedKeys.v27657, maskMove382), (EN.Certificate.SharedKeys.v38828,
       maskMove1133)]⟩,
     ⟨(blockIndex 102), (blockIndex 180), mark102, mark180, template347, [
       (EN.Certificate.SharedKeys.v27660, maskMove382), (EN.Certificate.SharedKeys.v38819,
       maskMove1133)]⟩,
     ⟨(blockIndex 102), (blockIndex 181), mark102, mark181, template348, [
       (EN.Certificate.SharedKeys.v32278, maskMove385), (EN.Certificate.SharedKeys.v38847,
       maskMove1135)]⟩,
     ⟨(blockIndex 102), (blockIndex 182), mark102, mark182, template348, [
       (EN.Certificate.SharedKeys.v32301, maskMove385), (EN.Certificate.SharedKeys.v38856,
       maskMove1135)]⟩,
     ⟨(blockIndex 102), (blockIndex 183), mark102, mark183, template348, [
       (EN.Certificate.SharedKeys.v32300, maskMove385), (EN.Certificate.SharedKeys.v38863,
       maskMove1135)]⟩,
     ⟨(blockIndex 102), (blockIndex 184), mark102, mark184, template348, [
       (EN.Certificate.SharedKeys.v32299, maskMove385), (EN.Certificate.SharedKeys.v38837,
       maskMove1136)]⟩,
     ⟨(blockIndex 102), (blockIndex 185), mark102, mark185, template348, [
       (EN.Certificate.SharedKeys.v32295, maskMove385), (EN.Certificate.SharedKeys.v38869,
       maskMove1136)]⟩,
     ⟨(blockIndex 102), (blockIndex 186), mark102, mark186, template348, [
       (EN.Certificate.SharedKeys.v32268, maskMove385), (EN.Certificate.SharedKeys.v38867,
       maskMove1136)]⟩,
     ⟨(blockIndex 102), (blockIndex 187), mark102, mark187, template348, [
       (EN.Certificate.SharedKeys.v32287, maskMove385), (EN.Certificate.SharedKeys.v38846,
       maskMove1136)]⟩,
     ⟨(blockIndex 102), (blockIndex 188), mark102, mark188, template348, [
       (EN.Certificate.SharedKeys.v32297, maskMove385), (EN.Certificate.SharedKeys.v38871,
       maskMove1136)]⟩,
     ⟨(blockIndex 102), (blockIndex 189), mark102, mark189, template348, [
       (EN.Certificate.SharedKeys.v32302, maskMove385), (EN.Certificate.SharedKeys.v38862,
       maskMove1136)]⟩,
     ⟨(blockIndex 102), (blockIndex 190), mark102, mark190, template349, [
       (EN.Certificate.SharedKeys.v32218, maskMove420), (EN.Certificate.SharedKeys.v39157,
       maskMove1159)]⟩,
     ⟨(blockIndex 102), (blockIndex 191), mark102, mark191, template349, [
       (EN.Certificate.SharedKeys.v32212, maskMove420), (EN.Certificate.SharedKeys.v39164,
       maskMove1159)]⟩,
     ⟨(blockIndex 102), (blockIndex 192), mark102, mark192, template349, [
       (EN.Certificate.SharedKeys.v32214, maskMove420), (EN.Certificate.SharedKeys.v39170,
       maskMove1159)]⟩,
     ⟨(blockIndex 102), (blockIndex 193), mark102, mark193, template349, [
       (EN.Certificate.SharedKeys.v32210, maskMove420), (EN.Certificate.SharedKeys.v39179,
       maskMove1159)]⟩,
     ⟨(blockIndex 102), (blockIndex 194), mark102, mark194, template349, [
       (EN.Certificate.SharedKeys.v32216, maskMove420), (EN.Certificate.SharedKeys.v39175,
       maskMove1159)]⟩,
     ⟨(blockIndex 102), (blockIndex 195), mark102, mark195, template349, [
       (EN.Certificate.SharedKeys.v32211, maskMove420), (EN.Certificate.SharedKeys.v39181,
       maskMove1159)]⟩,
     ⟨(blockIndex 102), (blockIndex 196), mark102, mark196, template349, [
       (EN.Certificate.SharedKeys.v32213, maskMove420), (EN.Certificate.SharedKeys.v39130,
       maskMove1159)]⟩,
     ⟨(blockIndex 102), (blockIndex 197), mark102, mark197, template349, [
       (EN.Certificate.SharedKeys.v32215, maskMove420), (EN.Certificate.SharedKeys.v39149,
       maskMove1159)]⟩,
     ⟨(blockIndex 102), (blockIndex 198), mark102, mark198, template350, [
       (EN.Certificate.SharedKeys.v38158, maskMove424), (EN.Certificate.SharedKeys.v39235,
       maskMove1162)]⟩,
     ⟨(blockIndex 102), (blockIndex 199), mark102, mark199, template350, [
       (EN.Certificate.SharedKeys.v38166, maskMove424), (EN.Certificate.SharedKeys.v39242,
       maskMove1162)]⟩,
     ⟨(blockIndex 102), (blockIndex 200), mark102, mark200, template350, [
       (EN.Certificate.SharedKeys.v38167, maskMove424), (EN.Certificate.SharedKeys.v39248,
       maskMove1162)]⟩,
     ⟨(blockIndex 102), (blockIndex 201), mark102, mark201, template350, [
       (EN.Certificate.SharedKeys.v38153, maskMove423), (EN.Certificate.SharedKeys.v39197,
       maskMove1162)]⟩,
     ⟨(blockIndex 102), (blockIndex 202), mark102, mark202, template350, [
       (EN.Certificate.SharedKeys.v38162, maskMove424), (EN.Certificate.SharedKeys.v39257,
       maskMove1162)]⟩,
     ⟨(blockIndex 102), (blockIndex 203), mark102, mark203, template350, [
       (EN.Certificate.SharedKeys.v38148, maskMove424), (EN.Certificate.SharedKeys.v39253,
       maskMove1162)]⟩,
     ⟨(blockIndex 102), (blockIndex 204), mark102, mark204, template350, [
       (EN.Certificate.SharedKeys.v38164, maskMove424), (EN.Certificate.SharedKeys.v39259,
       maskMove1162)]⟩] (by checked_rfl)

end Representatives13760

namespace Representatives13792


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0010

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 102), (blockIndex 205), mark102, mark205, template350, [
      (EN.Certificate.SharedKeys.v38168, maskMove424), (EN.Certificate.SharedKeys.v39208,
      maskMove1162)]⟩,
     ⟨(blockIndex 102), (blockIndex 206), mark102, mark206, template350, [
       (EN.Certificate.SharedKeys.v38169, maskMove424), (EN.Certificate.SharedKeys.v39227,
       maskMove1162)]⟩,
     ⟨(blockIndex 102), (blockIndex 207), mark102, mark207, template351, [
       (EN.Certificate.SharedKeys.v35006, maskMove437), (EN.Certificate.SharedKeys.v39313,
       maskMove1179)]⟩,
     ⟨(blockIndex 102), (blockIndex 208), mark102, mark208, template351, [
       (EN.Certificate.SharedKeys.v35008, maskMove437), (EN.Certificate.SharedKeys.v39320,
       maskMove1179)]⟩,
     ⟨(blockIndex 102), (blockIndex 209), mark102, mark209, template351, [
       (EN.Certificate.SharedKeys.v35009, maskMove437), (EN.Certificate.SharedKeys.v39326,
       maskMove1179)]⟩,
     ⟨(blockIndex 102), (blockIndex 210), mark102, mark210, template351, [
       (EN.Certificate.SharedKeys.v35003, maskMove437), (EN.Certificate.SharedKeys.v39335,
       maskMove1179)]⟩,
     ⟨(blockIndex 102), (blockIndex 211), mark102, mark211, template351, [
       (EN.Certificate.SharedKeys.v35004, maskMove437), (EN.Certificate.SharedKeys.v39331,
       maskMove1179)]⟩,
     ⟨(blockIndex 102), (blockIndex 212), mark102, mark212, template351, [
       (EN.Certificate.SharedKeys.v35006, maskMove438), (EN.Certificate.SharedKeys.v39275,
       maskMove1179)]⟩,
     ⟨(blockIndex 102), (blockIndex 213), mark102, mark213, template351, [
       (EN.Certificate.SharedKeys.v35007, maskMove437), (EN.Certificate.SharedKeys.v39337,
       maskMove1179)]⟩,
     ⟨(blockIndex 102), (blockIndex 214), mark102, mark214, template351, [
       (EN.Certificate.SharedKeys.v35008, maskMove438), (EN.Certificate.SharedKeys.v39286,
       maskMove1179)]⟩,
     ⟨(blockIndex 102), (blockIndex 215), mark102, mark215, template351, [
       (EN.Certificate.SharedKeys.v35009, maskMove438), (EN.Certificate.SharedKeys.v39305,
       maskMove1179)]⟩,
     ⟨(blockIndex 102), (blockIndex 216), mark102, mark216, template352, [
       (EN.Certificate.SharedKeys.v38193, maskMove440), (EN.Certificate.SharedKeys.v39404,
       maskMove1184)]⟩,
     ⟨(blockIndex 102), (blockIndex 217), mark102, mark217, template352, [
       (EN.Certificate.SharedKeys.v38207, maskMove440), (EN.Certificate.SharedKeys.v39411,
       maskMove1184)]⟩,
     ⟨(blockIndex 102), (blockIndex 218), mark102, mark218, template352, [
       (EN.Certificate.SharedKeys.v38208, maskMove440), (EN.Certificate.SharedKeys.v39417,
       maskMove1184)]⟩,
     ⟨(blockIndex 102), (blockIndex 219), mark102, mark219, template352, [
       (EN.Certificate.SharedKeys.v38206, maskMove440), (EN.Certificate.SharedKeys.v39354,
       maskMove1184)]⟩,
     ⟨(blockIndex 102), (blockIndex 220), mark102, mark220, template352, [
       (EN.Certificate.SharedKeys.v38202, maskMove440), (EN.Certificate.SharedKeys.v39426,
       maskMove1184)]⟩,
     ⟨(blockIndex 102), (blockIndex 221), mark102, mark221, template352, [
       (EN.Certificate.SharedKeys.v38184, maskMove440), (EN.Certificate.SharedKeys.v39422,
       maskMove1184)]⟩,
     ⟨(blockIndex 102), (blockIndex 222), mark102, mark222, template352, [
       (EN.Certificate.SharedKeys.v38193, maskMove441), (EN.Certificate.SharedKeys.v39366,
       maskMove1184)]⟩,
     ⟨(blockIndex 102), (blockIndex 223), mark102, mark223, template352, [
       (EN.Certificate.SharedKeys.v38204, maskMove440), (EN.Certificate.SharedKeys.v39428,
       maskMove1184)]⟩,
     ⟨(blockIndex 102), (blockIndex 224), mark102, mark224, template352, [
       (EN.Certificate.SharedKeys.v38207, maskMove441), (EN.Certificate.SharedKeys.v39377,
       maskMove1184)]⟩,
     ⟨(blockIndex 102), (blockIndex 225), mark102, mark225, template352, [
       (EN.Certificate.SharedKeys.v38208, maskMove441), (EN.Certificate.SharedKeys.v39396,
       maskMove1184)]⟩,
     ⟨(blockIndex 102), (blockIndex 226), mark102, mark226, template353, [
       (EN.Certificate.SharedKeys.v28513, maskMove538), (EN.Certificate.SharedKeys.v38885,
       maskMove1304)]⟩,
     ⟨(blockIndex 102), (blockIndex 227), mark102, mark227, template353, [
       (EN.Certificate.SharedKeys.v28522, maskMove538), (EN.Certificate.SharedKeys.v38894,
       maskMove1304)]⟩,
     ⟨(blockIndex 102), (blockIndex 228), mark102, mark228, template353, [
       (EN.Certificate.SharedKeys.v28520, maskMove538), (EN.Certificate.SharedKeys.v38901,
       maskMove1304)]⟩,
     ⟨(blockIndex 102), (blockIndex 229), mark102, mark229, template353, [
       (EN.Certificate.SharedKeys.v28518, maskMove538), (EN.Certificate.SharedKeys.v38905,
       maskMove1305)]⟩,
     ⟨(blockIndex 102), (blockIndex 230), mark102, mark230, template353, [
       (EN.Certificate.SharedKeys.v28483, maskMove538), (EN.Certificate.SharedKeys.v38903,
       maskMove1305)]⟩,
     ⟨(blockIndex 102), (blockIndex 231), mark102, mark231, template353, [
       (EN.Certificate.SharedKeys.v28492, maskMove538), (EN.Certificate.SharedKeys.v38907,
       maskMove1305)]⟩,
     ⟨(blockIndex 102), (blockIndex 232), mark102, mark232, template353, [
       (EN.Certificate.SharedKeys.v28500, maskMove538), (EN.Certificate.SharedKeys.v38882,
       maskMove1305)]⟩,
     ⟨(blockIndex 102), (blockIndex 233), mark102, mark233, template353, [
       (EN.Certificate.SharedKeys.v28521, maskMove538), (EN.Certificate.SharedKeys.v38898,
       maskMove1305)]⟩,
     ⟨(blockIndex 102), (blockIndex 234), mark102, mark234, template354, [
       (EN.Certificate.SharedKeys.v32681, maskMove543), (EN.Certificate.SharedKeys.v38928,
       maskMove1307)]⟩,
     ⟨(blockIndex 102), (blockIndex 235), mark102, mark235, template354, [
       (EN.Certificate.SharedKeys.v32691, maskMove543), (EN.Certificate.SharedKeys.v38937,
       maskMove1307)]⟩,
     ⟨(blockIndex 102), (blockIndex 236), mark102, mark236, template354, [
       (EN.Certificate.SharedKeys.v32690, maskMove543), (EN.Certificate.SharedKeys.v38944,
       maskMove1307)]⟩] (by checked_rfl)

end Representatives13792

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives13824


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
    [⟨(blockIndex 102), (blockIndex 237), mark102, mark237, template354, [
      (EN.Certificate.SharedKeys.v32689, maskMove543), (EN.Certificate.SharedKeys.v38916,
      maskMove1308)]⟩,
     ⟨(blockIndex 102), (blockIndex 238), mark102, mark238, template354, [
       (EN.Certificate.SharedKeys.v32687, maskMove543), (EN.Certificate.SharedKeys.v38948,
       maskMove1308)]⟩,
     ⟨(blockIndex 102), (blockIndex 239), mark102, mark239, template354, [
       (EN.Certificate.SharedKeys.v32647, maskMove543), (EN.Certificate.SharedKeys.v38946,
       maskMove1308)]⟩,
     ⟨(blockIndex 102), (blockIndex 240), mark102, mark240, template354, [
       (EN.Certificate.SharedKeys.v32666, maskMove543), (EN.Certificate.SharedKeys.v38950,
       maskMove1308)]⟩,
     ⟨(blockIndex 102), (blockIndex 241), mark102, mark241, template354, [
       (EN.Certificate.SharedKeys.v32657, maskMove543), (EN.Certificate.SharedKeys.v38925,
       maskMove1308)]⟩,
     ⟨(blockIndex 102), (blockIndex 242), mark102, mark242, template354, [
       (EN.Certificate.SharedKeys.v32692, maskMove543), (EN.Certificate.SharedKeys.v38941,
       maskMove1308)]⟩,
     ⟨(blockIndex 102), (blockIndex 243), mark102, mark243, template355, [
       (EN.Certificate.SharedKeys.v29767, maskMove550), (EN.Certificate.SharedKeys.v39000,
       maskMove1315)]⟩,
     ⟨(blockIndex 102), (blockIndex 244), mark102, mark244, template355, [
       (EN.Certificate.SharedKeys.v29790, maskMove550), (EN.Certificate.SharedKeys.v39007,
       maskMove1315)]⟩,
     ⟨(blockIndex 102), (blockIndex 245), mark102, mark245, template355, [
       (EN.Certificate.SharedKeys.v29789, maskMove550), (EN.Certificate.SharedKeys.v39013,
       maskMove1315)]⟩,
     ⟨(blockIndex 102), (blockIndex 246), mark102, mark246, template355, [
       (EN.Certificate.SharedKeys.v29784, maskMove550), (EN.Certificate.SharedKeys.v39022,
       maskMove1315)]⟩,
     ⟨(blockIndex 102), (blockIndex 247), mark102, mark247, template355, [
       (EN.Certificate.SharedKeys.v29757, maskMove550), (EN.Certificate.SharedKeys.v39018,
       maskMove1315)]⟩,
     ⟨(blockIndex 102), (blockIndex 248), mark102, mark248, template355, [
       (EN.Certificate.SharedKeys.v29776, maskMove550), (EN.Certificate.SharedKeys.v38962,
       maskMove1315)]⟩,
     ⟨(blockIndex 102), (blockIndex 249), mark102, mark249, template355, [
       (EN.Certificate.SharedKeys.v29787, maskMove550), (EN.Certificate.SharedKeys.v39024,
       maskMove1315)]⟩,
     ⟨(blockIndex 102), (blockIndex 250), mark102, mark250, template355, [
       (EN.Certificate.SharedKeys.v29786, maskMove550), (EN.Certificate.SharedKeys.v38973,
       maskMove1315)]⟩,
     ⟨(blockIndex 102), (blockIndex 251), mark102, mark251, template355, [
       (EN.Certificate.SharedKeys.v29791, maskMove550), (EN.Certificate.SharedKeys.v38992,
       maskMove1315)]⟩,
     ⟨(blockIndex 102), (blockIndex 252), mark102, mark252, template356, [
       (EN.Certificate.SharedKeys.v33241, maskMove553), (EN.Certificate.SharedKeys.v39091,
       maskMove1317)]⟩,
     ⟨(blockIndex 102), (blockIndex 253), mark102, mark253, template356, [
       (EN.Certificate.SharedKeys.v33267, maskMove553), (EN.Certificate.SharedKeys.v39098,
       maskMove1317)]⟩,
     ⟨(blockIndex 102), (blockIndex 254), mark102, mark254, template356, [
       (EN.Certificate.SharedKeys.v33266, maskMove553), (EN.Certificate.SharedKeys.v39104,
       maskMove1317)]⟩,
     ⟨(blockIndex 102), (blockIndex 255), mark102, mark255, template356, [
       (EN.Certificate.SharedKeys.v33265, maskMove553), (EN.Certificate.SharedKeys.v39041,
       maskMove1317)]⟩,
     ⟨(blockIndex 102), (blockIndex 256), mark102, mark256, template356, [
       (EN.Certificate.SharedKeys.v33260, maskMove553), (EN.Certificate.SharedKeys.v39113,
       maskMove1317)]⟩,
     ⟨(blockIndex 102), (blockIndex 257), mark102, mark257, template356, [
       (EN.Certificate.SharedKeys.v33230, maskMove553), (EN.Certificate.SharedKeys.v39109,
       maskMove1317)]⟩,
     ⟨(blockIndex 102), (blockIndex 258), mark102, mark258, template356, [
       (EN.Certificate.SharedKeys.v33251, maskMove553), (EN.Certificate.SharedKeys.v39053,
       maskMove1317)]⟩,
     ⟨(blockIndex 102), (blockIndex 259), mark102, mark259, template356, [
       (EN.Certificate.SharedKeys.v33263, maskMove553), (EN.Certificate.SharedKeys.v39115,
       maskMove1317)]⟩,
     ⟨(blockIndex 102), (blockIndex 260), mark102, mark260, template356, [
       (EN.Certificate.SharedKeys.v33262, maskMove553), (EN.Certificate.SharedKeys.v39064,
       maskMove1317)]⟩,
     ⟨(blockIndex 102), (blockIndex 261), mark102, mark261, template356, [
       (EN.Certificate.SharedKeys.v33268, maskMove553), (EN.Certificate.SharedKeys.v39083,
       maskMove1317)]⟩,
     ⟨(blockIndex 102), (blockIndex 262), mark102, mark262, template357, [
       (EN.Certificate.SharedKeys.v37062, maskMove585), (EN.Certificate.SharedKeys.v39482,
       maskMove1352)]⟩,
     ⟨(blockIndex 102), (blockIndex 263), mark102, mark263, template357, [
       (EN.Certificate.SharedKeys.v37077, maskMove585), (EN.Certificate.SharedKeys.v39489,
       maskMove1352)]⟩,
     ⟨(blockIndex 102), (blockIndex 264), mark102, mark264, template357, [
       (EN.Certificate.SharedKeys.v37078, maskMove585), (EN.Certificate.SharedKeys.v39495,
       maskMove1352)]⟩,
     ⟨(blockIndex 102), (blockIndex 265), mark102, mark265, template357, [
       (EN.Certificate.SharedKeys.v37071, maskMove585), (EN.Certificate.SharedKeys.v39504,
       maskMove1352)]⟩,
     ⟨(blockIndex 102), (blockIndex 266), mark102, mark266, template357, [
       (EN.Certificate.SharedKeys.v37057, maskMove585), (EN.Certificate.SharedKeys.v39500,
       maskMove1352)]⟩,
     ⟨(blockIndex 102), (blockIndex 267), mark102, mark267, template357, [
       (EN.Certificate.SharedKeys.v37073, maskMove585), (EN.Certificate.SharedKeys.v39506,
       maskMove1352)]⟩,
     ⟨(blockIndex 102), (blockIndex 268), mark102, mark268, template357, [
       (EN.Certificate.SharedKeys.v37075, maskMove585), (EN.Certificate.SharedKeys.v39455,
       maskMove1352)]⟩] (by checked_rfl)

end Representatives13824

namespace Representatives13856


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
    [⟨(blockIndex 102), (blockIndex 269), mark102, mark269, template357, [
      (EN.Certificate.SharedKeys.v37065, maskMove584), (EN.Certificate.SharedKeys.v39444,
      maskMove1352)]⟩,
     ⟨(blockIndex 102), (blockIndex 270), mark102, mark270, template357, [
       (EN.Certificate.SharedKeys.v37076, maskMove585), (EN.Certificate.SharedKeys.v39474,
       maskMove1352)]⟩,
     ⟨(blockIndex 102), (blockIndex 271), mark102, mark271, template358, [
       (EN.Certificate.SharedKeys.v38730, maskMove590), (EN.Certificate.SharedKeys.v39573,
       maskMove1357)]⟩,
     ⟨(blockIndex 102), (blockIndex 272), mark102, mark272, template358, [
       (EN.Certificate.SharedKeys.v38741, maskMove590), (EN.Certificate.SharedKeys.v39580,
       maskMove1357)]⟩,
     ⟨(blockIndex 102), (blockIndex 273), mark102, mark273, template358, [
       (EN.Certificate.SharedKeys.v38742, maskMove590), (EN.Certificate.SharedKeys.v39586,
       maskMove1357)]⟩,
     ⟨(blockIndex 102), (blockIndex 274), mark102, mark274, template358, [
       (EN.Certificate.SharedKeys.v38727, maskMove588), (EN.Certificate.SharedKeys.v39523,
       maskMove1357)]⟩,
     ⟨(blockIndex 102), (blockIndex 275), mark102, mark275, template358, [
       (EN.Certificate.SharedKeys.v38735, maskMove590), (EN.Certificate.SharedKeys.v39595,
       maskMove1357)]⟩,
     ⟨(blockIndex 102), (blockIndex 276), mark102, mark276, template358, [
       (EN.Certificate.SharedKeys.v38724, maskMove590), (EN.Certificate.SharedKeys.v39591,
       maskMove1357)]⟩,
     ⟨(blockIndex 102), (blockIndex 277), mark102, mark277, template358, [
       (EN.Certificate.SharedKeys.v38737, maskMove589), (EN.Certificate.SharedKeys.v39597,
       maskMove1357)]⟩,
     ⟨(blockIndex 102), (blockIndex 278), mark102, mark278, template358, [
       (EN.Certificate.SharedKeys.v38739, maskMove590), (EN.Certificate.SharedKeys.v39546,
       maskMove1357)]⟩,
     ⟨(blockIndex 102), (blockIndex 279), mark102, mark279, template358, [
       (EN.Certificate.SharedKeys.v38733, maskMove589), (EN.Certificate.SharedKeys.v39535,
       maskMove1357)]⟩,
     ⟨(blockIndex 102), (blockIndex 280), mark102, mark280, template358, [
       (EN.Certificate.SharedKeys.v38740, maskMove590), (EN.Certificate.SharedKeys.v39565,
       maskMove1357)]⟩,
     ⟨(blockIndex 102), (blockIndex 281), mark102, mark281, template359, [
       (EN.Certificate.SharedKeys.v37151, maskMove601), (EN.Certificate.SharedKeys.v39664,
       maskMove1372)]⟩,
     ⟨(blockIndex 102), (blockIndex 282), mark102, mark282, template359, [
       (EN.Certificate.SharedKeys.v37167, maskMove601), (EN.Certificate.SharedKeys.v39671,
       maskMove1372)]⟩,
     ⟨(blockIndex 102), (blockIndex 283), mark102, mark283, template359, [
       (EN.Certificate.SharedKeys.v37168, maskMove601), (EN.Certificate.SharedKeys.v39677,
       maskMove1372)]⟩,
     ⟨(blockIndex 102), (blockIndex 284), mark102, mark284, template359, [
       (EN.Certificate.SharedKeys.v37160, maskMove601), (EN.Certificate.SharedKeys.v39686,
       maskMove1372)]⟩,
     ⟨(blockIndex 102), (blockIndex 285), mark102, mark285, template359, [
       (EN.Certificate.SharedKeys.v37130, maskMove601), (EN.Certificate.SharedKeys.v39682,
       maskMove1372)]⟩,
     ⟨(blockIndex 102), (blockIndex 286), mark102, mark286, template359, [
       (EN.Certificate.SharedKeys.v37141, maskMove601), (EN.Certificate.SharedKeys.v39614,
       maskMove1372)]⟩,
     ⟨(blockIndex 102), (blockIndex 287), mark102, mark287, template359, [
       (EN.Certificate.SharedKeys.v37163, maskMove601), (EN.Certificate.SharedKeys.v39688,
       maskMove1372)]⟩,
     ⟨(blockIndex 102), (blockIndex 288), mark102, mark288, template359, [
       (EN.Certificate.SharedKeys.v37165, maskMove601), (EN.Certificate.SharedKeys.v39637,
       maskMove1372)]⟩,
     ⟨(blockIndex 102), (blockIndex 289), mark102, mark289, template359, [
       (EN.Certificate.SharedKeys.v37162, maskMove601), (EN.Certificate.SharedKeys.v39626,
       maskMove1372)]⟩,
     ⟨(blockIndex 102), (blockIndex 290), mark102, mark290, template359, [
       (EN.Certificate.SharedKeys.v37166, maskMove601), (EN.Certificate.SharedKeys.v39656,
       maskMove1372)]⟩,
     ⟨(blockIndex 102), (blockIndex 291), mark102, mark291, template360, [
       (EN.Certificate.SharedKeys.v38767, maskMove604), (EN.Certificate.SharedKeys.v39769,
       maskMove1375)]⟩,
     ⟨(blockIndex 102), (blockIndex 292), mark102, mark292, template360, [
       (EN.Certificate.SharedKeys.v38782, maskMove604), (EN.Certificate.SharedKeys.v39776,
       maskMove1375)]⟩,
     ⟨(blockIndex 102), (blockIndex 293), mark102, mark293, template360, [
       (EN.Certificate.SharedKeys.v38783, maskMove604), (EN.Certificate.SharedKeys.v39782,
       maskMove1375)]⟩,
     ⟨(blockIndex 102), (blockIndex 294), mark102, mark294, template360, [
       (EN.Certificate.SharedKeys.v38756, maskMove603), (EN.Certificate.SharedKeys.v39706,
       maskMove1375)]⟩,
     ⟨(blockIndex 102), (blockIndex 295), mark102, mark295, template360, [
       (EN.Certificate.SharedKeys.v38776, maskMove604), (EN.Certificate.SharedKeys.v39791,
       maskMove1375)]⟩,
     ⟨(blockIndex 102), (blockIndex 296), mark102, mark296, template360, [
       (EN.Certificate.SharedKeys.v38750, maskMove604), (EN.Certificate.SharedKeys.v39787,
       maskMove1375)]⟩,
     ⟨(blockIndex 102), (blockIndex 297), mark102, mark297, template360, [
       (EN.Certificate.SharedKeys.v38762, maskMove604), (EN.Certificate.SharedKeys.v39719,
       maskMove1375)]⟩,
     ⟨(blockIndex 102), (blockIndex 298), mark102, mark298, template360, [
       (EN.Certificate.SharedKeys.v38778, maskMove604), (EN.Certificate.SharedKeys.v39793,
       maskMove1375)]⟩,
     ⟨(blockIndex 102), (blockIndex 299), mark102, mark299, template360, [
       (EN.Certificate.SharedKeys.v38780, maskMove603), (EN.Certificate.SharedKeys.v39742,
       maskMove1375)]⟩,
     ⟨(blockIndex 102), (blockIndex 300), mark102, mark300, template360, [
       (EN.Certificate.SharedKeys.v38772, maskMove603), (EN.Certificate.SharedKeys.v39731,
       maskMove1375)]⟩] (by checked_rfl)

end Representatives13856

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives13888


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0010

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 102), (blockIndex 301), mark102, mark301, template360, [
      (EN.Certificate.SharedKeys.v38781, maskMove604), (EN.Certificate.SharedKeys.v39761,
      maskMove1375)]⟩,
     ⟨(blockIndex 103), (blockIndex 103), mark103, mark103, template338, [
       (EN.Certificate.SharedKeys.v20064, maskMove226), (EN.Certificate.SharedKeys.v30915,
       maskMove963)]⟩,
     ⟨(blockIndex 103), (blockIndex 104), mark103, mark104, template338, [
       (EN.Certificate.SharedKeys.v20067, maskMove227), (EN.Certificate.SharedKeys.v30916,
       maskMove964)]⟩,
     ⟨(blockIndex 103), (blockIndex 105), mark103, mark105, template338, [
       (EN.Certificate.SharedKeys.v20068, maskMove226), (EN.Certificate.SharedKeys.v30919,
       maskMove963)]⟩,
     ⟨(blockIndex 103), (blockIndex 106), mark103, mark106, template338, [
       (EN.Certificate.SharedKeys.v20069, maskMove227), (EN.Certificate.SharedKeys.v30918,
       maskMove964)]⟩,
     ⟨(blockIndex 103), (blockIndex 107), mark103, mark107, template339, [
       (EN.Certificate.SharedKeys.v20956, maskMove228), (EN.Certificate.SharedKeys.v31021,
       maskMove965)]⟩,
     ⟨(blockIndex 103), (blockIndex 108), mark103, mark108, template339, [
       (EN.Certificate.SharedKeys.v20964, maskMove228), (EN.Certificate.SharedKeys.v31042,
       maskMove965)]⟩,
     ⟨(blockIndex 103), (blockIndex 109), mark103, mark109, template339, [
       (EN.Certificate.SharedKeys.v20972, maskMove228), (EN.Certificate.SharedKeys.v31051,
       maskMove965)]⟩,
     ⟨(blockIndex 103), (blockIndex 110), mark103, mark110, template339, [
       (EN.Certificate.SharedKeys.v20964, maskMove229), (EN.Certificate.SharedKeys.v31032,
       maskMove965)]⟩,
     ⟨(blockIndex 103), (blockIndex 111), mark103, mark111, template339, [
       (EN.Certificate.SharedKeys.v20978, maskMove228), (EN.Certificate.SharedKeys.v31062,
       maskMove965)]⟩,
     ⟨(blockIndex 103), (blockIndex 112), mark103, mark112, template339, [
       (EN.Certificate.SharedKeys.v20977, maskMove228), (EN.Certificate.SharedKeys.v31059,
       maskMove965)]⟩,
     ⟨(blockIndex 103), (blockIndex 113), mark103, mark113, template339, [
       (EN.Certificate.SharedKeys.v20978, maskMove229), (EN.Certificate.SharedKeys.v31060,
       maskMove965)]⟩,
     ⟨(blockIndex 103), (blockIndex 114), mark103, mark114, template339, [
       (EN.Certificate.SharedKeys.v20980, maskMove228), (EN.Certificate.SharedKeys.v31065,
       maskMove965)]⟩,
     ⟨(blockIndex 103), (blockIndex 115), mark103, mark115, template339, [
       (EN.Certificate.SharedKeys.v20980, maskMove229), (EN.Certificate.SharedKeys.v31063,
       maskMove965)]⟩,
     ⟨(blockIndex 103), (blockIndex 120), mark103, mark120, template340, [
       (EN.Certificate.SharedKeys.v26443, maskMove243), (EN.Certificate.SharedKeys.v36796,
       maskMove973)]⟩,
     ⟨(blockIndex 103), (blockIndex 121), mark103, mark121, template340, [
       (EN.Certificate.SharedKeys.v26444, maskMove243), (EN.Certificate.SharedKeys.v36798,
       maskMove973)]⟩,
     ⟨(blockIndex 103), (blockIndex 122), mark103, mark122, template340, [
       (EN.Certificate.SharedKeys.v26449, maskMove243), (EN.Certificate.SharedKeys.v36802,
       maskMove973)]⟩,
     ⟨(blockIndex 103), (blockIndex 123), mark103, mark123, template340, [
       (EN.Certificate.SharedKeys.v26445, maskMove243), (EN.Certificate.SharedKeys.v36797,
       maskMove973)]⟩,
     ⟨(blockIndex 103), (blockIndex 124), mark103, mark124, template341, [
       (EN.Certificate.SharedKeys.v26843, maskMove245), (EN.Certificate.SharedKeys.v36867,
       maskMove975)]⟩,
     ⟨(blockIndex 103), (blockIndex 125), mark103, mark125, template341, [
       (EN.Certificate.SharedKeys.v26853, maskMove245), (EN.Certificate.SharedKeys.v36877,
       maskMove975)]⟩,
     ⟨(blockIndex 103), (blockIndex 126), mark103, mark126, template341, [
       (EN.Certificate.SharedKeys.v26870, maskMove245), (EN.Certificate.SharedKeys.v36883,
       maskMove975)]⟩,
     ⟨(blockIndex 103), (blockIndex 127), mark103, mark127, template341, [
       (EN.Certificate.SharedKeys.v26862, maskMove245), (EN.Certificate.SharedKeys.v36868,
       maskMove976)]⟩,
     ⟨(blockIndex 103), (blockIndex 128), mark103, mark128, template341, [
       (EN.Certificate.SharedKeys.v26881, maskMove245), (EN.Certificate.SharedKeys.v36892,
       maskMove975)]⟩,
     ⟨(blockIndex 103), (blockIndex 129), mark103, mark129, template341, [
       (EN.Certificate.SharedKeys.v26877, maskMove245), (EN.Certificate.SharedKeys.v36888,
       maskMove975)]⟩,
     ⟨(blockIndex 103), (blockIndex 130), mark103, mark130, template341, [
       (EN.Certificate.SharedKeys.v26878, maskMove245), (EN.Certificate.SharedKeys.v36890,
       maskMove975)]⟩,
     ⟨(blockIndex 103), (blockIndex 131), mark103, mark131, template341, [
       (EN.Certificate.SharedKeys.v26883, maskMove245), (EN.Certificate.SharedKeys.v36894,
       maskMove975)]⟩,
     ⟨(blockIndex 103), (blockIndex 132), mark103, mark132, template341, [
       (EN.Certificate.SharedKeys.v26879, maskMove245), (EN.Certificate.SharedKeys.v36889,
       maskMove975)]⟩,
     ⟨(blockIndex 103), (blockIndex 133), mark103, mark133, template342, [
       (EN.Certificate.SharedKeys.v28191, maskMove263), (EN.Certificate.SharedKeys.v37876,
       maskMove995)]⟩,
     ⟨(blockIndex 103), (blockIndex 134), mark103, mark134, template342, [
       (EN.Certificate.SharedKeys.v28198, maskMove263), (EN.Certificate.SharedKeys.v37884,
       maskMove995)]⟩,
     ⟨(blockIndex 103), (blockIndex 135), mark103, mark135, template342, [
       (EN.Certificate.SharedKeys.v28199, maskMove263), (EN.Certificate.SharedKeys.v37891,
       maskMove995)]⟩,
     ⟨(blockIndex 103), (blockIndex 136), mark103, mark136, template342, [
       (EN.Certificate.SharedKeys.v28192, maskMove263), (EN.Certificate.SharedKeys.v37899,
       maskMove995)]⟩,
     ⟨(blockIndex 103), (blockIndex 137), mark103, mark137, template342, [
       (EN.Certificate.SharedKeys.v28190, maskMove263), (EN.Certificate.SharedKeys.v37897,
       maskMove995)]⟩] (by checked_rfl)

end Representatives13888

namespace Representatives13920


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0010

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 103), (blockIndex 138), mark103, mark138, template342, [
      (EN.Certificate.SharedKeys.v28193, maskMove263), (EN.Certificate.SharedKeys.v37898,
      maskMove995)]⟩,
     ⟨(blockIndex 103), (blockIndex 139), mark103, mark139, template342, [
       (EN.Certificate.SharedKeys.v28195, maskMove263), (EN.Certificate.SharedKeys.v37902,
       maskMove995)]⟩,
     ⟨(blockIndex 103), (blockIndex 140), mark103, mark140, template342, [
       (EN.Certificate.SharedKeys.v28200, maskMove263), (EN.Certificate.SharedKeys.v37904,
       maskMove995)]⟩,
     ⟨(blockIndex 103), (blockIndex 141), mark103, mark141, template342, [
       (EN.Certificate.SharedKeys.v28196, maskMove263), (EN.Certificate.SharedKeys.v37901,
       maskMove995)]⟩,
     ⟨(blockIndex 103), (blockIndex 142), mark103, mark142, template343, [
       (EN.Certificate.SharedKeys.v30779, maskMove265), (EN.Certificate.SharedKeys.v37929,
       maskMove1001)]⟩,
     ⟨(blockIndex 103), (blockIndex 143), mark103, mark143, template343, [
       (EN.Certificate.SharedKeys.v30788, maskMove265), (EN.Certificate.SharedKeys.v37940,
       maskMove1001)]⟩,
     ⟨(blockIndex 103), (blockIndex 144), mark103, mark144, template343, [
       (EN.Certificate.SharedKeys.v30797, maskMove265), (EN.Certificate.SharedKeys.v37947,
       maskMove1001)]⟩,
     ⟨(blockIndex 103), (blockIndex 145), mark103, mark145, template343, [
       (EN.Certificate.SharedKeys.v30788, maskMove266), (EN.Certificate.SharedKeys.v37932,
       maskMove1002)]⟩,
     ⟨(blockIndex 103), (blockIndex 146), mark103, mark146, template343, [
       (EN.Certificate.SharedKeys.v30804, maskMove265), (EN.Certificate.SharedKeys.v37959,
       maskMove1001)]⟩,
     ⟨(blockIndex 103), (blockIndex 147), mark103, mark147, template343, [
       (EN.Certificate.SharedKeys.v30803, maskMove265), (EN.Certificate.SharedKeys.v37958,
       maskMove1001)]⟩,
     ⟨(blockIndex 103), (blockIndex 148), mark103, mark148, template343, [
       (EN.Certificate.SharedKeys.v30804, maskMove266), (EN.Certificate.SharedKeys.v37953,
       maskMove1001)]⟩,
     ⟨(blockIndex 103), (blockIndex 149), mark103, mark149, template343, [
       (EN.Certificate.SharedKeys.v30806, maskMove265), (EN.Certificate.SharedKeys.v37964,
       maskMove1001)]⟩,
     ⟨(blockIndex 103), (blockIndex 150), mark103, mark150, template343, [
       (EN.Certificate.SharedKeys.v30808, maskMove265), (EN.Certificate.SharedKeys.v37962,
       maskMove1001)]⟩,
     ⟨(blockIndex 103), (blockIndex 151), mark103, mark151, template343, [
       (EN.Certificate.SharedKeys.v30806, maskMove266), (EN.Certificate.SharedKeys.v37961,
       maskMove1001)]⟩,
     ⟨(blockIndex 103), (blockIndex 152), mark103, mark152, template344, [
       (EN.Certificate.SharedKeys.v08678, maskMove22)]⟩,
     ⟨(blockIndex 103), (blockIndex 153), mark103, mark153, template345, [
       (EN.Certificate.SharedKeys.v26516, maskMove369), (EN.Certificate.SharedKeys.v38261,
       maskMove1121)]⟩,
     ⟨(blockIndex 103), (blockIndex 154), mark103, mark154, template344, [
       (EN.Certificate.SharedKeys.v08727, maskMove22)]⟩,
     ⟨(blockIndex 103), (blockIndex 155), mark103, mark155, template345, [
       (EN.Certificate.SharedKeys.v26520, maskMove369), (EN.Certificate.SharedKeys.v38270,
       maskMove1121)]⟩,
     ⟨(blockIndex 103), (blockIndex 156), mark103, mark156, template344, [
       (EN.Certificate.SharedKeys.v08769, maskMove22)]⟩,
     ⟨(blockIndex 103), (blockIndex 157), mark103, mark157, template345, [
       (EN.Certificate.SharedKeys.v26499, maskMove369), (EN.Certificate.SharedKeys.v38277,
       maskMove1121)]⟩,
     ⟨(blockIndex 103), (blockIndex 158), mark103, mark158, template344, [
       (EN.Certificate.SharedKeys.v08811, maskMove22)]⟩,
     ⟨(blockIndex 103), (blockIndex 159), mark103, mark159, template345, [
       (EN.Certificate.SharedKeys.v26515, maskMove369), (EN.Certificate.SharedKeys.v38284,
       maskMove1122)]⟩,
     ⟨(blockIndex 103), (blockIndex 160), mark103, mark160, template344, [
       (EN.Certificate.SharedKeys.v08804, maskMove22)]⟩,
     ⟨(blockIndex 103), (blockIndex 161), mark103, mark161, template345, [
       (EN.Certificate.SharedKeys.v26514, maskMove369), (EN.Certificate.SharedKeys.v38283,
       maskMove1121)]⟩,
     ⟨(blockIndex 103), (blockIndex 162), mark103, mark162, template344, [
       (EN.Certificate.SharedKeys.v08825, maskMove22)]⟩,
     ⟨(blockIndex 103), (blockIndex 163), mark103, mark163, template345, [
       (EN.Certificate.SharedKeys.v26518, maskMove369), (EN.Certificate.SharedKeys.v38285,
       maskMove1121)]⟩,
     ⟨(blockIndex 103), (blockIndex 164), mark103, mark164, template345, [
       (EN.Certificate.SharedKeys.v26507, maskMove369), (EN.Certificate.SharedKeys.v38281,
       maskMove1121)]⟩,
     ⟨(blockIndex 103), (blockIndex 165), mark103, mark165, template346, [
       (EN.Certificate.SharedKeys.v32083, maskMove372), (EN.Certificate.SharedKeys.v38303,
       maskMove1125)]⟩,
     ⟨(blockIndex 103), (blockIndex 166), mark103, mark166, template346, [
       (EN.Certificate.SharedKeys.v32089, maskMove372), (EN.Certificate.SharedKeys.v38312,
       maskMove1125)]⟩,
     ⟨(blockIndex 103), (blockIndex 167), mark103, mark167, template346, [
       (EN.Certificate.SharedKeys.v32088, maskMove372), (EN.Certificate.SharedKeys.v38320,
       maskMove1125)]⟩,
     ⟨(blockIndex 103), (blockIndex 168), mark103, mark168, template346, [
       (EN.Certificate.SharedKeys.v32088, maskMove373), (EN.Certificate.SharedKeys.v38293,
       maskMove1125)]⟩,
     ⟨(blockIndex 103), (blockIndex 169), mark103, mark169, template346, [
       (EN.Certificate.SharedKeys.v32084, maskMove372), (EN.Certificate.SharedKeys.v38340,
       maskMove1125)]⟩] (by checked_rfl)

end Representatives13920

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives13952


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0010

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 103), (blockIndex 170), mark103, mark170, template346, [
      (EN.Certificate.SharedKeys.v32082, maskMove372), (EN.Certificate.SharedKeys.v38338,
      maskMove1125)]⟩,
     ⟨(blockIndex 103), (blockIndex 171), mark103, mark171, template346, [
       (EN.Certificate.SharedKeys.v32086, maskMove372), (EN.Certificate.SharedKeys.v38342,
       maskMove1125)]⟩,
     ⟨(blockIndex 103), (blockIndex 172), mark103, mark172, template346, [
       (EN.Certificate.SharedKeys.v32090, maskMove372), (EN.Certificate.SharedKeys.v38333,
       maskMove1125)]⟩,
     ⟨(blockIndex 103), (blockIndex 173), mark103, mark173, template347, [
       (EN.Certificate.SharedKeys.v27636, maskMove382), (EN.Certificate.SharedKeys.v38802,
       maskMove1132)]⟩,
     ⟨(blockIndex 103), (blockIndex 174), mark103, mark174, template347, [
       (EN.Certificate.SharedKeys.v27644, maskMove382), (EN.Certificate.SharedKeys.v38811,
       maskMove1132)]⟩,
     ⟨(blockIndex 103), (blockIndex 175), mark103, mark175, template347, [
       (EN.Certificate.SharedKeys.v27642, maskMove382), (EN.Certificate.SharedKeys.v38818,
       maskMove1132)]⟩,
     ⟨(blockIndex 103), (blockIndex 176), mark103, mark176, template347, [
       (EN.Certificate.SharedKeys.v27637, maskMove382), (EN.Certificate.SharedKeys.v38824,
       maskMove1133)]⟩,
     ⟨(blockIndex 103), (blockIndex 177), mark103, mark177, template347, [
       (EN.Certificate.SharedKeys.v27635, maskMove382), (EN.Certificate.SharedKeys.v38823,
       maskMove1132)]⟩,
     ⟨(blockIndex 103), (blockIndex 178), mark103, mark178, template347, [
       (EN.Certificate.SharedKeys.v27638, maskMove382), (EN.Certificate.SharedKeys.v38802,
       maskMove1133)]⟩,
     ⟨(blockIndex 103), (blockIndex 179), mark103, mark179, template347, [
       (EN.Certificate.SharedKeys.v27640, maskMove382), (EN.Certificate.SharedKeys.v38825,
       maskMove1133)]⟩,
     ⟨(blockIndex 103), (blockIndex 180), mark103, mark180, template347, [
       (EN.Certificate.SharedKeys.v27643, maskMove382), (EN.Certificate.SharedKeys.v38818,
       maskMove1133)]⟩,
     ⟨(blockIndex 103), (blockIndex 181), mark103, mark181, template348, [
       (EN.Certificate.SharedKeys.v32266, maskMove385), (EN.Certificate.SharedKeys.v38845,
       maskMove1135)]⟩,
     ⟨(blockIndex 103), (blockIndex 182), mark103, mark182, template348, [
       (EN.Certificate.SharedKeys.v32274, maskMove385), (EN.Certificate.SharedKeys.v38854,
       maskMove1135)]⟩,
     ⟨(blockIndex 103), (blockIndex 183), mark103, mark183, template348, [
       (EN.Certificate.SharedKeys.v32273, maskMove385), (EN.Certificate.SharedKeys.v38861,
       maskMove1135)]⟩,
     ⟨(blockIndex 103), (blockIndex 184), mark103, mark184, template348, [
       (EN.Certificate.SharedKeys.v32272, maskMove385), (EN.Certificate.SharedKeys.v38836,
       maskMove1135)]⟩,
     ⟨(blockIndex 103), (blockIndex 185), mark103, mark185, template348, [
       (EN.Certificate.SharedKeys.v32268, maskMove385), (EN.Certificate.SharedKeys.v38867,
       maskMove1136)]⟩,
     ⟨(blockIndex 103), (blockIndex 186), mark103, mark186, template348, [
       (EN.Certificate.SharedKeys.v32265, maskMove385), (EN.Certificate.SharedKeys.v38866,
       maskMove1135)]⟩,
     ⟨(blockIndex 103), (blockIndex 187), mark103, mark187, template348, [
       (EN.Certificate.SharedKeys.v32267, maskMove385), (EN.Certificate.SharedKeys.v38845,
       maskMove1136)]⟩,
     ⟨(blockIndex 103), (blockIndex 188), mark103, mark188, template348, [
       (EN.Certificate.SharedKeys.v32270, maskMove385), (EN.Certificate.SharedKeys.v38868,
       maskMove1136)]⟩,
     ⟨(blockIndex 103), (blockIndex 189), mark103, mark189, template348, [
       (EN.Certificate.SharedKeys.v32275, maskMove385), (EN.Certificate.SharedKeys.v38861,
       maskMove1136)]⟩,
     ⟨(blockIndex 103), (blockIndex 190), mark103, mark190, template349, [
       (EN.Certificate.SharedKeys.v32257, maskMove420), (EN.Certificate.SharedKeys.v39156,
       maskMove1159)]⟩,
     ⟨(blockIndex 103), (blockIndex 191), mark103, mark191, template349, [
       (EN.Certificate.SharedKeys.v32233, maskMove420), (EN.Certificate.SharedKeys.v39163,
       maskMove1159)]⟩,
     ⟨(blockIndex 103), (blockIndex 192), mark103, mark192, template349, [
       (EN.Certificate.SharedKeys.v32246, maskMove420), (EN.Certificate.SharedKeys.v39169,
       maskMove1159)]⟩,
     ⟨(blockIndex 103), (blockIndex 193), mark103, mark193, template349, [
       (EN.Certificate.SharedKeys.v32216, maskMove420), (EN.Certificate.SharedKeys.v39175,
       maskMove1159)]⟩,
     ⟨(blockIndex 103), (blockIndex 194), mark103, mark194, template349, [
       (EN.Certificate.SharedKeys.v32255, maskMove420), (EN.Certificate.SharedKeys.v39174,
       maskMove1159)]⟩,
     ⟨(blockIndex 103), (blockIndex 195), mark103, mark195, template349, [
       (EN.Certificate.SharedKeys.v32225, maskMove420), (EN.Certificate.SharedKeys.v39177,
       maskMove1159)]⟩,
     ⟨(blockIndex 103), (blockIndex 196), mark103, mark196, template349, [
       (EN.Certificate.SharedKeys.v32240, maskMove420), (EN.Certificate.SharedKeys.v39129,
       maskMove1159)]⟩,
     ⟨(blockIndex 103), (blockIndex 197), mark103, mark197, template349, [
       (EN.Certificate.SharedKeys.v32251, maskMove420), (EN.Certificate.SharedKeys.v39148,
       maskMove1159)]⟩,
     ⟨(blockIndex 103), (blockIndex 198), mark103, mark198, template350, [
       (EN.Certificate.SharedKeys.v38147, maskMove424), (EN.Certificate.SharedKeys.v39234,
       maskMove1162)]⟩,
     ⟨(blockIndex 103), (blockIndex 199), mark103, mark199, template350, [
       (EN.Certificate.SharedKeys.v38153, maskMove424), (EN.Certificate.SharedKeys.v39241,
       maskMove1162)]⟩,
     ⟨(blockIndex 103), (blockIndex 200), mark103, mark200, template350, [
       (EN.Certificate.SharedKeys.v38154, maskMove424), (EN.Certificate.SharedKeys.v39247,
       maskMove1162)]⟩,
     ⟨(blockIndex 103), (blockIndex 201), mark103, mark201, template350, [
       (EN.Certificate.SharedKeys.v38152, maskMove424), (EN.Certificate.SharedKeys.v39196,
       maskMove1162)]⟩] (by checked_rfl)

end Representatives13952

namespace Representatives13984


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0010

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 103), (blockIndex 202), mark103, mark202, template350, [
      (EN.Certificate.SharedKeys.v38148, maskMove424), (EN.Certificate.SharedKeys.v39253,
      maskMove1162)]⟩,
     ⟨(blockIndex 103), (blockIndex 203), mark103, mark203, template350, [
       (EN.Certificate.SharedKeys.v38146, maskMove424), (EN.Certificate.SharedKeys.v39252,
       maskMove1162)]⟩,
     ⟨(blockIndex 103), (blockIndex 204), mark103, mark204, template350, [
       (EN.Certificate.SharedKeys.v38150, maskMove424), (EN.Certificate.SharedKeys.v39255,
       maskMove1162)]⟩,
     ⟨(blockIndex 103), (blockIndex 205), mark103, mark205, template350, [
       (EN.Certificate.SharedKeys.v38155, maskMove424), (EN.Certificate.SharedKeys.v39207,
       maskMove1162)]⟩,
     ⟨(blockIndex 103), (blockIndex 206), mark103, mark206, template350, [
       (EN.Certificate.SharedKeys.v38156, maskMove424), (EN.Certificate.SharedKeys.v39226,
       maskMove1162)]⟩,
     ⟨(blockIndex 103), (blockIndex 207), mark103, mark207, template351, [
       (EN.Certificate.SharedKeys.v35013, maskMove437), (EN.Certificate.SharedKeys.v39312,
       maskMove1179)]⟩,
     ⟨(blockIndex 103), (blockIndex 208), mark103, mark208, template351, [
       (EN.Certificate.SharedKeys.v35015, maskMove437), (EN.Certificate.SharedKeys.v39319,
       maskMove1179)]⟩,
     ⟨(blockIndex 103), (blockIndex 209), mark103, mark209, template351, [
       (EN.Certificate.SharedKeys.v35016, maskMove437), (EN.Certificate.SharedKeys.v39325,
       maskMove1179)]⟩,
     ⟨(blockIndex 103), (blockIndex 210), mark103, mark210, template351, [
       (EN.Certificate.SharedKeys.v35004, maskMove437), (EN.Certificate.SharedKeys.v39331,
       maskMove1179)]⟩,
     ⟨(blockIndex 103), (blockIndex 211), mark103, mark211, template351, [
       (EN.Certificate.SharedKeys.v35011, maskMove437), (EN.Certificate.SharedKeys.v39330,
       maskMove1179)]⟩,
     ⟨(blockIndex 103), (blockIndex 212), mark103, mark212, template351, [
       (EN.Certificate.SharedKeys.v35013, maskMove438), (EN.Certificate.SharedKeys.v39274,
       maskMove1179)]⟩,
     ⟨(blockIndex 103), (blockIndex 213), mark103, mark213, template351, [
       (EN.Certificate.SharedKeys.v35014, maskMove437), (EN.Certificate.SharedKeys.v39333,
       maskMove1179)]⟩,
     ⟨(blockIndex 103), (blockIndex 214), mark103, mark214, template351, [
       (EN.Certificate.SharedKeys.v35015, maskMove438), (EN.Certificate.SharedKeys.v39285,
       maskMove1179)]⟩,
     ⟨(blockIndex 103), (blockIndex 215), mark103, mark215, template351, [
       (EN.Certificate.SharedKeys.v35016, maskMove438), (EN.Certificate.SharedKeys.v39304,
       maskMove1179)]⟩,
     ⟨(blockIndex 103), (blockIndex 216), mark103, mark216, template352, [
       (EN.Certificate.SharedKeys.v38183, maskMove440), (EN.Certificate.SharedKeys.v39403,
       maskMove1184)]⟩,
     ⟨(blockIndex 103), (blockIndex 217), mark103, mark217, template352, [
       (EN.Certificate.SharedKeys.v38189, maskMove440), (EN.Certificate.SharedKeys.v39410,
       maskMove1184)]⟩,
     ⟨(blockIndex 103), (blockIndex 218), mark103, mark218, template352, [
       (EN.Certificate.SharedKeys.v38190, maskMove440), (EN.Certificate.SharedKeys.v39416,
       maskMove1184)]⟩,
     ⟨(blockIndex 103), (blockIndex 219), mark103, mark219, template352, [
       (EN.Certificate.SharedKeys.v38188, maskMove440), (EN.Certificate.SharedKeys.v39353,
       maskMove1184)]⟩,
     ⟨(blockIndex 103), (blockIndex 220), mark103, mark220, template352, [
       (EN.Certificate.SharedKeys.v38184, maskMove440), (EN.Certificate.SharedKeys.v39422,
       maskMove1184)]⟩,
     ⟨(blockIndex 103), (blockIndex 221), mark103, mark221, template352, [
       (EN.Certificate.SharedKeys.v38182, maskMove440), (EN.Certificate.SharedKeys.v39421,
       maskMove1184)]⟩,
     ⟨(blockIndex 103), (blockIndex 222), mark103, mark222, template352, [
       (EN.Certificate.SharedKeys.v38183, maskMove441), (EN.Certificate.SharedKeys.v39365,
       maskMove1184)]⟩,
     ⟨(blockIndex 103), (blockIndex 223), mark103, mark223, template352, [
       (EN.Certificate.SharedKeys.v38186, maskMove440), (EN.Certificate.SharedKeys.v39424,
       maskMove1184)]⟩,
     ⟨(blockIndex 103), (blockIndex 224), mark103, mark224, template352, [
       (EN.Certificate.SharedKeys.v38189, maskMove441), (EN.Certificate.SharedKeys.v39376,
       maskMove1184)]⟩,
     ⟨(blockIndex 103), (blockIndex 225), mark103, mark225, template352, [
       (EN.Certificate.SharedKeys.v38190, maskMove441), (EN.Certificate.SharedKeys.v39395,
       maskMove1184)]⟩,
     ⟨(blockIndex 103), (blockIndex 226), mark103, mark226, template353, [
       (EN.Certificate.SharedKeys.v28482, maskMove538), (EN.Certificate.SharedKeys.v38881,
       maskMove1304)]⟩,
     ⟨(blockIndex 103), (blockIndex 227), mark103, mark227, template353, [
       (EN.Certificate.SharedKeys.v28487, maskMove538), (EN.Certificate.SharedKeys.v38890,
       maskMove1304)]⟩,
     ⟨(blockIndex 103), (blockIndex 228), mark103, mark228, template353, [
       (EN.Certificate.SharedKeys.v28485, maskMove538), (EN.Certificate.SharedKeys.v38897,
       maskMove1304)]⟩,
     ⟨(blockIndex 103), (blockIndex 229), mark103, mark229, template353, [
       (EN.Certificate.SharedKeys.v28483, maskMove538), (EN.Certificate.SharedKeys.v38903,
       maskMove1305)]⟩,
     ⟨(blockIndex 103), (blockIndex 230), mark103, mark230, template353, [
       (EN.Certificate.SharedKeys.v28478, maskMove538), (EN.Certificate.SharedKeys.v38902,
       maskMove1304)]⟩,
     ⟨(blockIndex 103), (blockIndex 231), mark103, mark231, template353, [
       (EN.Certificate.SharedKeys.v28479, maskMove538), (EN.Certificate.SharedKeys.v38904,
       maskMove1304)]⟩,
     ⟨(blockIndex 103), (blockIndex 232), mark103, mark232, template353, [
       (EN.Certificate.SharedKeys.v28480, maskMove538), (EN.Certificate.SharedKeys.v38881,
       maskMove1305)]⟩,
     ⟨(blockIndex 103), (blockIndex 233), mark103, mark233, template353, [
       (EN.Certificate.SharedKeys.v28486, maskMove538), (EN.Certificate.SharedKeys.v38897,
       maskMove1305)]⟩] (by checked_rfl)

end Representatives13984

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives14016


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
    [⟨(blockIndex 103), (blockIndex 234), mark103, mark234, template354, [
      (EN.Certificate.SharedKeys.v32646, maskMove543), (EN.Certificate.SharedKeys.v38924,
      maskMove1307)]⟩,
     ⟨(blockIndex 103), (blockIndex 235), mark103, mark235, template354, [
       (EN.Certificate.SharedKeys.v32651, maskMove543), (EN.Certificate.SharedKeys.v38933,
       maskMove1307)]⟩,
     ⟨(blockIndex 103), (blockIndex 236), mark103, mark236, template354, [
       (EN.Certificate.SharedKeys.v32650, maskMove543), (EN.Certificate.SharedKeys.v38940,
       maskMove1307)]⟩,
     ⟨(blockIndex 103), (blockIndex 237), mark103, mark237, template354, [
       (EN.Certificate.SharedKeys.v32649, maskMove543), (EN.Certificate.SharedKeys.v38915,
       maskMove1307)]⟩,
     ⟨(blockIndex 103), (blockIndex 238), mark103, mark238, template354, [
       (EN.Certificate.SharedKeys.v32647, maskMove543), (EN.Certificate.SharedKeys.v38946,
       maskMove1308)]⟩,
     ⟨(blockIndex 103), (blockIndex 239), mark103, mark239, template354, [
       (EN.Certificate.SharedKeys.v32642, maskMove543), (EN.Certificate.SharedKeys.v38945,
       maskMove1307)]⟩,
     ⟨(blockIndex 103), (blockIndex 240), mark103, mark240, template354, [
       (EN.Certificate.SharedKeys.v32644, maskMove543), (EN.Certificate.SharedKeys.v38947,
       maskMove1307)]⟩,
     ⟨(blockIndex 103), (blockIndex 241), mark103, mark241, template354, [
       (EN.Certificate.SharedKeys.v32643, maskMove543), (EN.Certificate.SharedKeys.v38924,
       maskMove1308)]⟩,
     ⟨(blockIndex 103), (blockIndex 242), mark103, mark242, template354, [
       (EN.Certificate.SharedKeys.v32652, maskMove543), (EN.Certificate.SharedKeys.v38940,
       maskMove1308)]⟩,
     ⟨(blockIndex 103), (blockIndex 243), mark103, mark243, template355, [
       (EN.Certificate.SharedKeys.v29755, maskMove550), (EN.Certificate.SharedKeys.v38999,
       maskMove1315)]⟩,
     ⟨(blockIndex 103), (blockIndex 244), mark103, mark244, template355, [
       (EN.Certificate.SharedKeys.v29763, maskMove550), (EN.Certificate.SharedKeys.v39006,
       maskMove1315)]⟩,
     ⟨(blockIndex 103), (blockIndex 245), mark103, mark245, template355, [
       (EN.Certificate.SharedKeys.v29762, maskMove550), (EN.Certificate.SharedKeys.v39012,
       maskMove1315)]⟩,
     ⟨(blockIndex 103), (blockIndex 246), mark103, mark246, template355, [
       (EN.Certificate.SharedKeys.v29757, maskMove550), (EN.Certificate.SharedKeys.v39018,
       maskMove1315)]⟩,
     ⟨(blockIndex 103), (blockIndex 247), mark103, mark247, template355, [
       (EN.Certificate.SharedKeys.v29754, maskMove550), (EN.Certificate.SharedKeys.v39017,
       maskMove1315)]⟩,
     ⟨(blockIndex 103), (blockIndex 248), mark103, mark248, template355, [
       (EN.Certificate.SharedKeys.v29756, maskMove550), (EN.Certificate.SharedKeys.v38961,
       maskMove1315)]⟩,
     ⟨(blockIndex 103), (blockIndex 249), mark103, mark249, template355, [
       (EN.Certificate.SharedKeys.v29760, maskMove550), (EN.Certificate.SharedKeys.v39020,
       maskMove1315)]⟩,
     ⟨(blockIndex 103), (blockIndex 250), mark103, mark250, template355, [
       (EN.Certificate.SharedKeys.v29759, maskMove550), (EN.Certificate.SharedKeys.v38972,
       maskMove1315)]⟩,
     ⟨(blockIndex 103), (blockIndex 251), mark103, mark251, template355, [
       (EN.Certificate.SharedKeys.v29764, maskMove550), (EN.Certificate.SharedKeys.v38991,
       maskMove1315)]⟩,
     ⟨(blockIndex 103), (blockIndex 252), mark103, mark252, template356, [
       (EN.Certificate.SharedKeys.v33228, maskMove553), (EN.Certificate.SharedKeys.v39090,
       maskMove1317)]⟩,
     ⟨(blockIndex 103), (blockIndex 253), mark103, mark253, template356, [
       (EN.Certificate.SharedKeys.v33237, maskMove553), (EN.Certificate.SharedKeys.v39097,
       maskMove1317)]⟩,
     ⟨(blockIndex 103), (blockIndex 254), mark103, mark254, template356, [
       (EN.Certificate.SharedKeys.v33236, maskMove553), (EN.Certificate.SharedKeys.v39103,
       maskMove1317)]⟩,
     ⟨(blockIndex 103), (blockIndex 255), mark103, mark255, template356, [
       (EN.Certificate.SharedKeys.v33235, maskMove553), (EN.Certificate.SharedKeys.v39040,
       maskMove1317)]⟩,
     ⟨(blockIndex 103), (blockIndex 256), mark103, mark256, template356, [
       (EN.Certificate.SharedKeys.v33230, maskMove553), (EN.Certificate.SharedKeys.v39109,
       maskMove1317)]⟩,
     ⟨(blockIndex 103), (blockIndex 257), mark103, mark257, template356, [
       (EN.Certificate.SharedKeys.v33227, maskMove553), (EN.Certificate.SharedKeys.v39108,
       maskMove1317)]⟩,
     ⟨(blockIndex 103), (blockIndex 258), mark103, mark258, template356, [
       (EN.Certificate.SharedKeys.v33229, maskMove553), (EN.Certificate.SharedKeys.v39052,
       maskMove1317)]⟩,
     ⟨(blockIndex 103), (blockIndex 259), mark103, mark259, template356, [
       (EN.Certificate.SharedKeys.v33233, maskMove553), (EN.Certificate.SharedKeys.v39111,
       maskMove1317)]⟩,
     ⟨(blockIndex 103), (blockIndex 260), mark103, mark260, template356, [
       (EN.Certificate.SharedKeys.v33232, maskMove553), (EN.Certificate.SharedKeys.v39063,
       maskMove1317)]⟩,
     ⟨(blockIndex 103), (blockIndex 261), mark103, mark261, template356, [
       (EN.Certificate.SharedKeys.v33238, maskMove553), (EN.Certificate.SharedKeys.v39082,
       maskMove1317)]⟩,
     ⟨(blockIndex 103), (blockIndex 262), mark103, mark262, template357, [
       (EN.Certificate.SharedKeys.v37056, maskMove585), (EN.Certificate.SharedKeys.v39481,
       maskMove1352)]⟩,
     ⟨(blockIndex 103), (blockIndex 263), mark103, mark263, template357, [
       (EN.Certificate.SharedKeys.v37059, maskMove584), (EN.Certificate.SharedKeys.v39488,
       maskMove1352)]⟩,
     ⟨(blockIndex 103), (blockIndex 264), mark103, mark264, template357, [
       (EN.Certificate.SharedKeys.v37060, maskMove584), (EN.Certificate.SharedKeys.v39494,
       maskMove1352)]⟩,
     ⟨(blockIndex 103), (blockIndex 265), mark103, mark265, template357, [
       (EN.Certificate.SharedKeys.v37057, maskMove585), (EN.Certificate.SharedKeys.v39500,
       maskMove1352)]⟩] (by checked_rfl)

end Representatives14016

namespace Representatives14048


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
    [⟨(blockIndex 103), (blockIndex 266), mark103, mark266, template357, [
      (EN.Certificate.SharedKeys.v37055, maskMove585), (EN.Certificate.SharedKeys.v39499,
      maskMove1352)]⟩,
     ⟨(blockIndex 103), (blockIndex 267), mark103, mark267, template357, [
       (EN.Certificate.SharedKeys.v37057, maskMove584), (EN.Certificate.SharedKeys.v39502,
       maskMove1352)]⟩,
     ⟨(blockIndex 103), (blockIndex 268), mark103, mark268, template357, [
       (EN.Certificate.SharedKeys.v37059, maskMove585), (EN.Certificate.SharedKeys.v39454,
       maskMove1352)]⟩,
     ⟨(blockIndex 103), (blockIndex 269), mark103, mark269, template357, [
       (EN.Certificate.SharedKeys.v37056, maskMove584), (EN.Certificate.SharedKeys.v39443,
       maskMove1352)]⟩,
     ⟨(blockIndex 103), (blockIndex 270), mark103, mark270, template357, [
       (EN.Certificate.SharedKeys.v37060, maskMove585), (EN.Certificate.SharedKeys.v39473,
       maskMove1352)]⟩,
     ⟨(blockIndex 103), (blockIndex 271), mark103, mark271, template358, [
       (EN.Certificate.SharedKeys.v38723, maskMove590), (EN.Certificate.SharedKeys.v39572,
       maskMove1357)]⟩,
     ⟨(blockIndex 103), (blockIndex 272), mark103, mark272, template358, [
       (EN.Certificate.SharedKeys.v38727, maskMove589), (EN.Certificate.SharedKeys.v39579,
       maskMove1357)]⟩,
     ⟨(blockIndex 103), (blockIndex 273), mark103, mark273, template358, [
       (EN.Certificate.SharedKeys.v38728, maskMove589), (EN.Certificate.SharedKeys.v39585,
       maskMove1357)]⟩,
     ⟨(blockIndex 103), (blockIndex 274), mark103, mark274, template358, [
       (EN.Certificate.SharedKeys.v38726, maskMove589), (EN.Certificate.SharedKeys.v39522,
       maskMove1357)]⟩,
     ⟨(blockIndex 103), (blockIndex 275), mark103, mark275, template358, [
       (EN.Certificate.SharedKeys.v38724, maskMove590), (EN.Certificate.SharedKeys.v39591,
       maskMove1357)]⟩,
     ⟨(blockIndex 103), (blockIndex 276), mark103, mark276, template358, [
       (EN.Certificate.SharedKeys.v38722, maskMove589), (EN.Certificate.SharedKeys.v39590,
       maskMove1357)]⟩,
     ⟨(blockIndex 103), (blockIndex 277), mark103, mark277, template358, [
       (EN.Certificate.SharedKeys.v38724, maskMove589), (EN.Certificate.SharedKeys.v39593,
       maskMove1357)]⟩,
     ⟨(blockIndex 103), (blockIndex 278), mark103, mark278, template358, [
       (EN.Certificate.SharedKeys.v38727, maskMove590), (EN.Certificate.SharedKeys.v39545,
       maskMove1357)]⟩,
     ⟨(blockIndex 103), (blockIndex 279), mark103, mark279, template358, [
       (EN.Certificate.SharedKeys.v38723, maskMove589), (EN.Certificate.SharedKeys.v39534,
       maskMove1357)]⟩,
     ⟨(blockIndex 103), (blockIndex 280), mark103, mark280, template358, [
       (EN.Certificate.SharedKeys.v38728, maskMove590), (EN.Certificate.SharedKeys.v39564,
       maskMove1357)]⟩,
     ⟨(blockIndex 103), (blockIndex 281), mark103, mark281, template359, [
       (EN.Certificate.SharedKeys.v37129, maskMove601), (EN.Certificate.SharedKeys.v39663,
       maskMove1372)]⟩,
     ⟨(blockIndex 103), (blockIndex 282), mark103, mark282, template359, [
       (EN.Certificate.SharedKeys.v37137, maskMove601), (EN.Certificate.SharedKeys.v39670,
       maskMove1372)]⟩,
     ⟨(blockIndex 103), (blockIndex 283), mark103, mark283, template359, [
       (EN.Certificate.SharedKeys.v37138, maskMove601), (EN.Certificate.SharedKeys.v39676,
       maskMove1372)]⟩,
     ⟨(blockIndex 103), (blockIndex 284), mark103, mark284, template359, [
       (EN.Certificate.SharedKeys.v37130, maskMove601), (EN.Certificate.SharedKeys.v39682,
       maskMove1372)]⟩,
     ⟨(blockIndex 103), (blockIndex 285), mark103, mark285, template359, [
       (EN.Certificate.SharedKeys.v37127, maskMove601), (EN.Certificate.SharedKeys.v39681,
       maskMove1372)]⟩,
     ⟨(blockIndex 103), (blockIndex 286), mark103, mark286, template359, [
       (EN.Certificate.SharedKeys.v37128, maskMove601), (EN.Certificate.SharedKeys.v39613,
       maskMove1372)]⟩,
     ⟨(blockIndex 103), (blockIndex 287), mark103, mark287, template359, [
       (EN.Certificate.SharedKeys.v37133, maskMove601), (EN.Certificate.SharedKeys.v39684,
       maskMove1372)]⟩,
     ⟨(blockIndex 103), (blockIndex 288), mark103, mark288, template359, [
       (EN.Certificate.SharedKeys.v37135, maskMove601), (EN.Certificate.SharedKeys.v39636,
       maskMove1372)]⟩,
     ⟨(blockIndex 103), (blockIndex 289), mark103, mark289, template359, [
       (EN.Certificate.SharedKeys.v37132, maskMove601), (EN.Certificate.SharedKeys.v39625,
       maskMove1372)]⟩,
     ⟨(blockIndex 103), (blockIndex 290), mark103, mark290, template359, [
       (EN.Certificate.SharedKeys.v37136, maskMove601), (EN.Certificate.SharedKeys.v39655,
       maskMove1372)]⟩,
     ⟨(blockIndex 103), (blockIndex 291), mark103, mark291, template360, [
       (EN.Certificate.SharedKeys.v38749, maskMove604), (EN.Certificate.SharedKeys.v39768,
       maskMove1375)]⟩,
     ⟨(blockIndex 103), (blockIndex 292), mark103, mark292, template360, [
       (EN.Certificate.SharedKeys.v38758, maskMove604), (EN.Certificate.SharedKeys.v39775,
       maskMove1375)]⟩,
     ⟨(blockIndex 103), (blockIndex 293), mark103, mark293, template360, [
       (EN.Certificate.SharedKeys.v38759, maskMove604), (EN.Certificate.SharedKeys.v39781,
       maskMove1375)]⟩,
     ⟨(blockIndex 103), (blockIndex 294), mark103, mark294, template360, [
       (EN.Certificate.SharedKeys.v38755, maskMove603), (EN.Certificate.SharedKeys.v39705,
       maskMove1375)]⟩,
     ⟨(blockIndex 103), (blockIndex 295), mark103, mark295, template360, [
       (EN.Certificate.SharedKeys.v38750, maskMove604), (EN.Certificate.SharedKeys.v39787,
       maskMove1375)]⟩,
     ⟨(blockIndex 103), (blockIndex 296), mark103, mark296, template360, [
       (EN.Certificate.SharedKeys.v38747, maskMove604), (EN.Certificate.SharedKeys.v39786,
       maskMove1375)]⟩,
     ⟨(blockIndex 103), (blockIndex 297), mark103, mark297, template360, [
       (EN.Certificate.SharedKeys.v38748, maskMove604), (EN.Certificate.SharedKeys.v39718,
       maskMove1375)]⟩] (by checked_rfl)

end Representatives14048

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives1408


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
    [⟨(blockIndex 7), (blockIndex 159), mark7, mark159, template93, [
      (EN.Certificate.SharedKeys.v21653, maskMove276), (EN.Certificate.SharedKeys.v23530,
      maskMove1034)]⟩,
     ⟨(blockIndex 7), (blockIndex 160), mark7, mark160, template92, [
       (EN.Certificate.SharedKeys.v04585, maskMove3)]⟩,
     ⟨(blockIndex 7), (blockIndex 161), mark7, mark161, template93, [
       (EN.Certificate.SharedKeys.v21654, maskMove276), (EN.Certificate.SharedKeys.v23531,
       maskMove1034)]⟩,
     ⟨(blockIndex 7), (blockIndex 162), mark7, mark162, template92, [
       (EN.Certificate.SharedKeys.v04591, maskMove3)]⟩,
     ⟨(blockIndex 7), (blockIndex 163), mark7, mark163, template93, [
       (EN.Certificate.SharedKeys.v21655, maskMove276), (EN.Certificate.SharedKeys.v23532,
       maskMove1034)]⟩,
     ⟨(blockIndex 7), (blockIndex 164), mark7, mark164, template93, [
       (EN.Certificate.SharedKeys.v21652, maskMove276), (EN.Certificate.SharedKeys.v23529,
       maskMove1034)]⟩,
     ⟨(blockIndex 7), (blockIndex 165), mark7, mark165, template94, [
       (EN.Certificate.SharedKeys.v21715, maskMove278), (EN.Certificate.SharedKeys.v23553,
       maskMove1037)]⟩,
     ⟨(blockIndex 7), (blockIndex 166), mark7, mark166, template94, [
       (EN.Certificate.SharedKeys.v21716, maskMove278), (EN.Certificate.SharedKeys.v23554,
       maskMove1037)]⟩,
     ⟨(blockIndex 7), (blockIndex 167), mark7, mark167, template94, [
       (EN.Certificate.SharedKeys.v21709, maskMove278), (EN.Certificate.SharedKeys.v23555,
       maskMove1037)]⟩,
     ⟨(blockIndex 7), (blockIndex 168), mark7, mark168, template94, [
       (EN.Certificate.SharedKeys.v21709, maskMove279), (EN.Certificate.SharedKeys.v23548,
       maskMove1037)]⟩,
     ⟨(blockIndex 7), (blockIndex 169), mark7, mark169, template94, [
       (EN.Certificate.SharedKeys.v21719, maskMove278), (EN.Certificate.SharedKeys.v23557,
       maskMove1037)]⟩,
     ⟨(blockIndex 7), (blockIndex 170), mark7, mark170, template94, [
       (EN.Certificate.SharedKeys.v21720, maskMove278), (EN.Certificate.SharedKeys.v23558,
       maskMove1037)]⟩,
     ⟨(blockIndex 7), (blockIndex 171), mark7, mark171, template94, [
       (EN.Certificate.SharedKeys.v21721, maskMove278), (EN.Certificate.SharedKeys.v23559,
       maskMove1037)]⟩,
     ⟨(blockIndex 7), (blockIndex 172), mark7, mark172, template94, [
       (EN.Certificate.SharedKeys.v21718, maskMove278), (EN.Certificate.SharedKeys.v23556,
       maskMove1037)]⟩,
     ⟨(blockIndex 7), (blockIndex 173), mark7, mark173, template95, [
       (EN.Certificate.SharedKeys.v22226, maskMove287), (EN.Certificate.SharedKeys.v23689,
       maskMove1044)]⟩,
     ⟨(blockIndex 7), (blockIndex 174), mark7, mark174, template95, [
       (EN.Certificate.SharedKeys.v22227, maskMove287), (EN.Certificate.SharedKeys.v23690,
       maskMove1044)]⟩,
     ⟨(blockIndex 7), (blockIndex 175), mark7, mark175, template95, [
       (EN.Certificate.SharedKeys.v22228, maskMove287), (EN.Certificate.SharedKeys.v23691,
       maskMove1044)]⟩,
     ⟨(blockIndex 7), (blockIndex 176), mark7, mark176, template95, [
       (EN.Certificate.SharedKeys.v22232, maskMove287), (EN.Certificate.SharedKeys.v23694,
       maskMove1044)]⟩,
     ⟨(blockIndex 7), (blockIndex 177), mark7, mark177, template95, [
       (EN.Certificate.SharedKeys.v22233, maskMove287), (EN.Certificate.SharedKeys.v23695,
       maskMove1044)]⟩,
     ⟨(blockIndex 7), (blockIndex 178), mark7, mark178, template95, [
       (EN.Certificate.SharedKeys.v22230, maskMove287), (EN.Certificate.SharedKeys.v23692,
       maskMove1044)]⟩,
     ⟨(blockIndex 7), (blockIndex 179), mark7, mark179, template95, [
       (EN.Certificate.SharedKeys.v22234, maskMove287), (EN.Certificate.SharedKeys.v23696,
       maskMove1044)]⟩,
     ⟨(blockIndex 7), (blockIndex 180), mark7, mark180, template95, [
       (EN.Certificate.SharedKeys.v22231, maskMove287), (EN.Certificate.SharedKeys.v23693,
       maskMove1044)]⟩,
     ⟨(blockIndex 7), (blockIndex 181), mark7, mark181, template96, [
       (EN.Certificate.SharedKeys.v22281, maskMove288), (EN.Certificate.SharedKeys.v23737,
       maskMove1046)]⟩,
     ⟨(blockIndex 7), (blockIndex 182), mark7, mark182, template96, [
       (EN.Certificate.SharedKeys.v22282, maskMove288), (EN.Certificate.SharedKeys.v23738,
       maskMove1046)]⟩,
     ⟨(blockIndex 7), (blockIndex 183), mark7, mark183, template96, [
       (EN.Certificate.SharedKeys.v22283, maskMove288), (EN.Certificate.SharedKeys.v23739,
       maskMove1046)]⟩,
     ⟨(blockIndex 7), (blockIndex 184), mark7, mark184, template96, [
       (EN.Certificate.SharedKeys.v22272, maskMove288), (EN.Certificate.SharedKeys.v23729,
       maskMove1046)]⟩,
     ⟨(blockIndex 7), (blockIndex 185), mark7, mark185, template96, [
       (EN.Certificate.SharedKeys.v22287, maskMove288), (EN.Certificate.SharedKeys.v23742,
       maskMove1046)]⟩,
     ⟨(blockIndex 7), (blockIndex 186), mark7, mark186, template96, [
       (EN.Certificate.SharedKeys.v22288, maskMove288), (EN.Certificate.SharedKeys.v23743,
       maskMove1046)]⟩,
     ⟨(blockIndex 7), (blockIndex 187), mark7, mark187, template96, [
       (EN.Certificate.SharedKeys.v22285, maskMove288), (EN.Certificate.SharedKeys.v23740,
       maskMove1046)]⟩,
     ⟨(blockIndex 7), (blockIndex 188), mark7, mark188, template96, [
       (EN.Certificate.SharedKeys.v22289, maskMove288), (EN.Certificate.SharedKeys.v23744,
       maskMove1046)]⟩,
     ⟨(blockIndex 7), (blockIndex 189), mark7, mark189, template96, [
       (EN.Certificate.SharedKeys.v22286, maskMove288), (EN.Certificate.SharedKeys.v23741,
       maskMove1046)]⟩,
     ⟨(blockIndex 7), (blockIndex 190), mark7, mark190, template97, [
       (EN.Certificate.SharedKeys.v22235, maskMove315), (EN.Certificate.SharedKeys.v23697,
       maskMove1067)]⟩] (by checked_rfl)

end Representatives1408

namespace Representatives1440


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part000

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0003

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 7), (blockIndex 191), mark7, mark191, template97, [
      (EN.Certificate.SharedKeys.v22227, maskMove315), (EN.Certificate.SharedKeys.v23690,
      maskMove1067)]⟩,
     ⟨(blockIndex 7), (blockIndex 192), mark7, mark192, template97, [
       (EN.Certificate.SharedKeys.v22236, maskMove315), (EN.Certificate.SharedKeys.v23698,
       maskMove1067)]⟩,
     ⟨(blockIndex 7), (blockIndex 193), mark7, mark193, template97, [
       (EN.Certificate.SharedKeys.v22240, maskMove315), (EN.Certificate.SharedKeys.v23701,
       maskMove1067)]⟩,
     ⟨(blockIndex 7), (blockIndex 194), mark7, mark194, template97, [
       (EN.Certificate.SharedKeys.v22242, maskMove315), (EN.Certificate.SharedKeys.v23703,
       maskMove1067)]⟩,
     ⟨(blockIndex 7), (blockIndex 195), mark7, mark195, template97, [
       (EN.Certificate.SharedKeys.v22241, maskMove315), (EN.Certificate.SharedKeys.v23702,
       maskMove1067)]⟩,
     ⟨(blockIndex 7), (blockIndex 196), mark7, mark196, template97, [
       (EN.Certificate.SharedKeys.v22238, maskMove315), (EN.Certificate.SharedKeys.v23699,
       maskMove1067)]⟩,
     ⟨(blockIndex 7), (blockIndex 197), mark7, mark197, template97, [
       (EN.Certificate.SharedKeys.v22239, maskMove315), (EN.Certificate.SharedKeys.v23700,
       maskMove1067)]⟩,
     ⟨(blockIndex 7), (blockIndex 198), mark7, mark198, template98, [
       (EN.Certificate.SharedKeys.v22290, maskMove316), (EN.Certificate.SharedKeys.v23745,
       maskMove1068)]⟩,
     ⟨(blockIndex 7), (blockIndex 199), mark7, mark199, template98, [
       (EN.Certificate.SharedKeys.v22282, maskMove316), (EN.Certificate.SharedKeys.v23738,
       maskMove1068)]⟩,
     ⟨(blockIndex 7), (blockIndex 200), mark7, mark200, template98, [
       (EN.Certificate.SharedKeys.v22291, maskMove316), (EN.Certificate.SharedKeys.v23746,
       maskMove1068)]⟩,
     ⟨(blockIndex 7), (blockIndex 201), mark7, mark201, template98, [
       (EN.Certificate.SharedKeys.v22273, maskMove316), (EN.Certificate.SharedKeys.v23730,
       maskMove1068)]⟩,
     ⟨(blockIndex 7), (blockIndex 202), mark7, mark202, template98, [
       (EN.Certificate.SharedKeys.v22295, maskMove316), (EN.Certificate.SharedKeys.v23749,
       maskMove1068)]⟩,
     ⟨(blockIndex 7), (blockIndex 203), mark7, mark203, template98, [
       (EN.Certificate.SharedKeys.v22297, maskMove316), (EN.Certificate.SharedKeys.v23751,
       maskMove1068)]⟩,
     ⟨(blockIndex 7), (blockIndex 204), mark7, mark204, template98, [
       (EN.Certificate.SharedKeys.v22296, maskMove316), (EN.Certificate.SharedKeys.v23750,
       maskMove1068)]⟩,
     ⟨(blockIndex 7), (blockIndex 205), mark7, mark205, template98, [
       (EN.Certificate.SharedKeys.v22293, maskMove316), (EN.Certificate.SharedKeys.v23747,
       maskMove1068)]⟩,
     ⟨(blockIndex 7), (blockIndex 206), mark7, mark206, template98, [
       (EN.Certificate.SharedKeys.v22294, maskMove316), (EN.Certificate.SharedKeys.v23748,
       maskMove1068)]⟩,
     ⟨(blockIndex 7), (blockIndex 207), mark7, mark207, template99, [
       (EN.Certificate.SharedKeys.v22809, maskMove322), (EN.Certificate.SharedKeys.v23913,
       maskMove1074)]⟩,
     ⟨(blockIndex 7), (blockIndex 208), mark7, mark208, template99, [
       (EN.Certificate.SharedKeys.v22810, maskMove322), (EN.Certificate.SharedKeys.v23914,
       maskMove1074)]⟩,
     ⟨(blockIndex 7), (blockIndex 209), mark7, mark209, template99, [
       (EN.Certificate.SharedKeys.v22811, maskMove322), (EN.Certificate.SharedKeys.v23915,
       maskMove1074)]⟩,
     ⟨(blockIndex 7), (blockIndex 210), mark7, mark210, template99, [
       (EN.Certificate.SharedKeys.v22816, maskMove322), (EN.Certificate.SharedKeys.v23919,
       maskMove1074)]⟩,
     ⟨(blockIndex 7), (blockIndex 211), mark7, mark211, template99, [
       (EN.Certificate.SharedKeys.v22817, maskMove322), (EN.Certificate.SharedKeys.v23920,
       maskMove1074)]⟩,
     ⟨(blockIndex 7), (blockIndex 212), mark7, mark212, template99, [
       (EN.Certificate.SharedKeys.v22813, maskMove322), (EN.Certificate.SharedKeys.v23916,
       maskMove1074)]⟩,
     ⟨(blockIndex 7), (blockIndex 213), mark7, mark213, template99, [
       (EN.Certificate.SharedKeys.v22818, maskMove322), (EN.Certificate.SharedKeys.v23921,
       maskMove1074)]⟩,
     ⟨(blockIndex 7), (blockIndex 214), mark7, mark214, template99, [
       (EN.Certificate.SharedKeys.v22814, maskMove322), (EN.Certificate.SharedKeys.v23917,
       maskMove1074)]⟩,
     ⟨(blockIndex 7), (blockIndex 215), mark7, mark215, template99, [
       (EN.Certificate.SharedKeys.v22815, maskMove322), (EN.Certificate.SharedKeys.v23918,
       maskMove1074)]⟩,
     ⟨(blockIndex 7), (blockIndex 216), mark7, mark216, template100, [
       (EN.Certificate.SharedKeys.v22851, maskMove324), (EN.Certificate.SharedKeys.v23937,
       maskMove1080)]⟩,
     ⟨(blockIndex 7), (blockIndex 217), mark7, mark217, template100, [
       (EN.Certificate.SharedKeys.v22852, maskMove324), (EN.Certificate.SharedKeys.v23938,
       maskMove1080)]⟩,
     ⟨(blockIndex 7), (blockIndex 218), mark7, mark218, template100, [
       (EN.Certificate.SharedKeys.v22853, maskMove324), (EN.Certificate.SharedKeys.v23939,
       maskMove1080)]⟩,
     ⟨(blockIndex 7), (blockIndex 219), mark7, mark219, template100, [
       (EN.Certificate.SharedKeys.v22844, maskMove324), (EN.Certificate.SharedKeys.v23933,
       maskMove1080)]⟩,
     ⟨(blockIndex 7), (blockIndex 220), mark7, mark220, template100, [
       (EN.Certificate.SharedKeys.v22858, maskMove324), (EN.Certificate.SharedKeys.v23943,
       maskMove1080)]⟩,
     ⟨(blockIndex 7), (blockIndex 221), mark7, mark221, template100, [
       (EN.Certificate.SharedKeys.v22859, maskMove324), (EN.Certificate.SharedKeys.v23944,
       maskMove1080)]⟩,
     ⟨(blockIndex 7), (blockIndex 222), mark7, mark222, template100, [
       (EN.Certificate.SharedKeys.v22855, maskMove324), (EN.Certificate.SharedKeys.v23940,
       maskMove1080)]⟩] (by checked_rfl)

end Representatives1440

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives14080


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0010

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 103), (blockIndex 298), mark103, mark298, template360, [
      (EN.Certificate.SharedKeys.v38753, maskMove604), (EN.Certificate.SharedKeys.v39789,
      maskMove1375)]⟩,
     ⟨(blockIndex 103), (blockIndex 299), mark103, mark299, template360, [
       (EN.Certificate.SharedKeys.v38756, maskMove604), (EN.Certificate.SharedKeys.v39741,
       maskMove1375)]⟩,
     ⟨(blockIndex 103), (blockIndex 300), mark103, mark300, template360, [
       (EN.Certificate.SharedKeys.v38752, maskMove604), (EN.Certificate.SharedKeys.v39730,
       maskMove1375)]⟩,
     ⟨(blockIndex 103), (blockIndex 301), mark103, mark301, template360, [
       (EN.Certificate.SharedKeys.v38757, maskMove604), (EN.Certificate.SharedKeys.v39760,
       maskMove1375)]⟩,
     ⟨(blockIndex 104), (blockIndex 104), mark104, mark104, template338, [
       (EN.Certificate.SharedKeys.v20086, maskMove226), (EN.Certificate.SharedKeys.v30922,
       maskMove963)]⟩,
     ⟨(blockIndex 104), (blockIndex 105), mark104, mark105, template338, [
       (EN.Certificate.SharedKeys.v20087, maskMove226), (EN.Certificate.SharedKeys.v30926,
       maskMove963)]⟩,
     ⟨(blockIndex 104), (blockIndex 106), mark104, mark106, template338, [
       (EN.Certificate.SharedKeys.v20089, maskMove226), (EN.Certificate.SharedKeys.v30925,
       maskMove963)]⟩,
     ⟨(blockIndex 104), (blockIndex 107), mark104, mark107, template339, [
       (EN.Certificate.SharedKeys.v20958, maskMove228), (EN.Certificate.SharedKeys.v31023,
       maskMove965)]⟩,
     ⟨(blockIndex 104), (blockIndex 108), mark104, mark108, template339, [
       (EN.Certificate.SharedKeys.v20967, maskMove228), (EN.Certificate.SharedKeys.v31044,
       maskMove965)]⟩,
     ⟨(blockIndex 104), (blockIndex 109), mark104, mark109, template339, [
       (EN.Certificate.SharedKeys.v20974, maskMove228), (EN.Certificate.SharedKeys.v31053,
       maskMove965)]⟩,
     ⟨(blockIndex 104), (blockIndex 110), mark104, mark110, template339, [
       (EN.Certificate.SharedKeys.v20967, maskMove229), (EN.Certificate.SharedKeys.v31034,
       maskMove965)]⟩,
     ⟨(blockIndex 104), (blockIndex 111), mark104, mark111, template339, [
       (EN.Certificate.SharedKeys.v20984, maskMove228), (EN.Certificate.SharedKeys.v31075,
       maskMove965)]⟩,
     ⟨(blockIndex 104), (blockIndex 112), mark104, mark112, template339, [
       (EN.Certificate.SharedKeys.v20979, maskMove228), (EN.Certificate.SharedKeys.v31061,
       maskMove965)]⟩,
     ⟨(blockIndex 104), (blockIndex 113), mark104, mark113, template339, [
       (EN.Certificate.SharedKeys.v20984, maskMove229), (EN.Certificate.SharedKeys.v31068,
       maskMove965)]⟩,
     ⟨(blockIndex 104), (blockIndex 114), mark104, mark114, template339, [
       (EN.Certificate.SharedKeys.v20989, maskMove228), (EN.Certificate.SharedKeys.v31078,
       maskMove965)]⟩,
     ⟨(blockIndex 104), (blockIndex 115), mark104, mark115, template339, [
       (EN.Certificate.SharedKeys.v20989, maskMove229), (EN.Certificate.SharedKeys.v31076,
       maskMove965)]⟩,
     ⟨(blockIndex 104), (blockIndex 120), mark104, mark120, template340, [
       (EN.Certificate.SharedKeys.v26448, maskMove243), (EN.Certificate.SharedKeys.v36801,
       maskMove973)]⟩,
     ⟨(blockIndex 104), (blockIndex 122), mark104, mark122, template340, [
       (EN.Certificate.SharedKeys.v26458, maskMove243), (EN.Certificate.SharedKeys.v36814,
       maskMove973)]⟩,
     ⟨(blockIndex 104), (blockIndex 123), mark104, mark123, template340, [
       (EN.Certificate.SharedKeys.v26453, maskMove243), (EN.Certificate.SharedKeys.v36807,
       maskMove973)]⟩,
     ⟨(blockIndex 104), (blockIndex 124), mark104, mark124, template341, [
       (EN.Certificate.SharedKeys.v26848, maskMove245), (EN.Certificate.SharedKeys.v36872,
       maskMove975)]⟩,
     ⟨(blockIndex 104), (blockIndex 125), mark104, mark125, template341, [
       (EN.Certificate.SharedKeys.v26858, maskMove245), (EN.Certificate.SharedKeys.v36881,
       maskMove975)]⟩,
     ⟨(blockIndex 104), (blockIndex 126), mark104, mark126, template341, [
       (EN.Certificate.SharedKeys.v26875, maskMove245), (EN.Certificate.SharedKeys.v36887,
       maskMove975)]⟩,
     ⟨(blockIndex 104), (blockIndex 127), mark104, mark127, template341, [
       (EN.Certificate.SharedKeys.v26867, maskMove245), (EN.Certificate.SharedKeys.v36874,
       maskMove976)]⟩,
     ⟨(blockIndex 104), (blockIndex 128), mark104, mark128, template341, [
       (EN.Certificate.SharedKeys.v26900, maskMove245), (EN.Certificate.SharedKeys.v36904,
       maskMove975)]⟩,
     ⟨(blockIndex 104), (blockIndex 129), mark104, mark129, template341, [
       (EN.Certificate.SharedKeys.v26882, maskMove245), (EN.Certificate.SharedKeys.v36893,
       maskMove975)]⟩,
     ⟨(blockIndex 104), (blockIndex 130), mark104, mark130, template341, [
       (EN.Certificate.SharedKeys.v26888, maskMove245), (EN.Certificate.SharedKeys.v36899,
       maskMove975)]⟩,
     ⟨(blockIndex 104), (blockIndex 131), mark104, mark131, template341, [
       (EN.Certificate.SharedKeys.v26903, maskMove245), (EN.Certificate.SharedKeys.v36906,
       maskMove976)]⟩,
     ⟨(blockIndex 104), (blockIndex 132), mark104, mark132, template341, [
       (EN.Certificate.SharedKeys.v26893, maskMove245), (EN.Certificate.SharedKeys.v36895,
       maskMove976)]⟩,
     ⟨(blockIndex 104), (blockIndex 133), mark104, mark133, template342, [
       (EN.Certificate.SharedKeys.v28204, maskMove263), (EN.Certificate.SharedKeys.v37878,
       maskMove995)]⟩,
     ⟨(blockIndex 104), (blockIndex 134), mark104, mark134, template342, [
       (EN.Certificate.SharedKeys.v28232, maskMove263), (EN.Certificate.SharedKeys.v37886,
       maskMove995)]⟩,
     ⟨(blockIndex 104), (blockIndex 135), mark104, mark135, template342, [
       (EN.Certificate.SharedKeys.v28233, maskMove263), (EN.Certificate.SharedKeys.v37893,
       maskMove995)]⟩,
     ⟨(blockIndex 104), (blockIndex 136), mark104, mark136, template342, [
       (EN.Certificate.SharedKeys.v28213, maskMove263), (EN.Certificate.SharedKeys.v37907,
       maskMove995)]⟩] (by checked_rfl)

end Representatives14080

namespace Representatives14112


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0010

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 104), (blockIndex 137), mark104, mark137, template342, [
      (EN.Certificate.SharedKeys.v28194, maskMove263), (EN.Certificate.SharedKeys.v37900,
      maskMove995)]⟩,
     ⟨(blockIndex 104), (blockIndex 138), mark104, mark138, template342, [
       (EN.Certificate.SharedKeys.v28221, maskMove263), (EN.Certificate.SharedKeys.v37900,
       maskMove996)]⟩,
     ⟨(blockIndex 104), (blockIndex 139), mark104, mark139, template342, [
       (EN.Certificate.SharedKeys.v28229, maskMove263), (EN.Certificate.SharedKeys.v37913,
       maskMove995)]⟩,
     ⟨(blockIndex 104), (blockIndex 140), mark104, mark140, template342, [
       (EN.Certificate.SharedKeys.v28234, maskMove263), (EN.Certificate.SharedKeys.v37913,
       maskMove996)]⟩,
     ⟨(blockIndex 104), (blockIndex 141), mark104, mark141, template342, [
       (EN.Certificate.SharedKeys.v28230, maskMove263), (EN.Certificate.SharedKeys.v37912,
       maskMove995)]⟩,
     ⟨(blockIndex 104), (blockIndex 142), mark104, mark142, template343, [
       (EN.Certificate.SharedKeys.v30781, maskMove265), (EN.Certificate.SharedKeys.v37931,
       maskMove1001)]⟩,
     ⟨(blockIndex 104), (blockIndex 143), mark104, mark143, template343, [
       (EN.Certificate.SharedKeys.v30791, maskMove265), (EN.Certificate.SharedKeys.v37942,
       maskMove1001)]⟩,
     ⟨(blockIndex 104), (blockIndex 144), mark104, mark144, template343, [
       (EN.Certificate.SharedKeys.v30799, maskMove265), (EN.Certificate.SharedKeys.v37949,
       maskMove1001)]⟩,
     ⟨(blockIndex 104), (blockIndex 145), mark104, mark145, template343, [
       (EN.Certificate.SharedKeys.v30791, maskMove266), (EN.Certificate.SharedKeys.v37934,
       maskMove1002)]⟩,
     ⟨(blockIndex 104), (blockIndex 146), mark104, mark146, template343, [
       (EN.Certificate.SharedKeys.v30811, maskMove265), (EN.Certificate.SharedKeys.v37967,
       maskMove1001)]⟩,
     ⟨(blockIndex 104), (blockIndex 147), mark104, mark147, template343, [
       (EN.Certificate.SharedKeys.v30805, maskMove265), (EN.Certificate.SharedKeys.v37960,
       maskMove1001)]⟩,
     ⟨(blockIndex 104), (blockIndex 148), mark104, mark148, template343, [
       (EN.Certificate.SharedKeys.v30811, maskMove266), (EN.Certificate.SharedKeys.v37955,
       maskMove1001)]⟩,
     ⟨(blockIndex 104), (blockIndex 149), mark104, mark149, template343, [
       (EN.Certificate.SharedKeys.v30817, maskMove265), (EN.Certificate.SharedKeys.v37974,
       maskMove1001)]⟩,
     ⟨(blockIndex 104), (blockIndex 150), mark104, mark150, template343, [
       (EN.Certificate.SharedKeys.v30819, maskMove265), (EN.Certificate.SharedKeys.v37969,
       maskMove1002)]⟩,
     ⟨(blockIndex 104), (blockIndex 151), mark104, mark151, template343, [
       (EN.Certificate.SharedKeys.v30817, maskMove266), (EN.Certificate.SharedKeys.v37963,
       maskMove1002)]⟩,
     ⟨(blockIndex 104), (blockIndex 152), mark104, mark152, template344, [
       (EN.Certificate.SharedKeys.v08692, maskMove22)]⟩,
     ⟨(blockIndex 104), (blockIndex 153), mark104, mark153, template345, [
       (EN.Certificate.SharedKeys.v26528, maskMove369), (EN.Certificate.SharedKeys.v38262,
       maskMove1122)]⟩,
     ⟨(blockIndex 104), (blockIndex 154), mark104, mark154, template344, [
       (EN.Certificate.SharedKeys.v08741, maskMove22)]⟩,
     ⟨(blockIndex 104), (blockIndex 155), mark104, mark155, template345, [
       (EN.Certificate.SharedKeys.v26535, maskMove369), (EN.Certificate.SharedKeys.v38264,
       maskMove1122)]⟩,
     ⟨(blockIndex 104), (blockIndex 156), mark104, mark156, template344, [
       (EN.Certificate.SharedKeys.v08783, maskMove22)]⟩,
     ⟨(blockIndex 104), (blockIndex 157), mark104, mark157, template345, [
       (EN.Certificate.SharedKeys.v26502, maskMove369), (EN.Certificate.SharedKeys.v38259,
       maskMove1122)]⟩,
     ⟨(blockIndex 104), (blockIndex 158), mark104, mark158, template344, [
       (EN.Certificate.SharedKeys.v08846, maskMove22)]⟩,
     ⟨(blockIndex 104), (blockIndex 159), mark104, mark159, template345, [
       (EN.Certificate.SharedKeys.v26523, maskMove369), (EN.Certificate.SharedKeys.v38261,
       maskMove1122)]⟩,
     ⟨(blockIndex 104), (blockIndex 160), mark104, mark160, template344, [
       (EN.Certificate.SharedKeys.v08818, maskMove22)]⟩,
     ⟨(blockIndex 104), (blockIndex 161), mark104, mark161, template345, [
       (EN.Certificate.SharedKeys.v26517, maskMove369), (EN.Certificate.SharedKeys.v38263,
       maskMove1122)]⟩,
     ⟨(blockIndex 104), (blockIndex 162), mark104, mark162, template344, [
       (EN.Certificate.SharedKeys.v08874, maskMove22)]⟩,
     ⟨(blockIndex 104), (blockIndex 163), mark104, mark163, template345, [
       (EN.Certificate.SharedKeys.v26533, maskMove369), (EN.Certificate.SharedKeys.v38265,
       maskMove1122)]⟩,
     ⟨(blockIndex 104), (blockIndex 164), mark104, mark164, template345, [
       (EN.Certificate.SharedKeys.v26510, maskMove369), (EN.Certificate.SharedKeys.v38260,
       maskMove1122)]⟩,
     ⟨(blockIndex 104), (blockIndex 165), mark104, mark165, template346, [
       (EN.Certificate.SharedKeys.v32093, maskMove372), (EN.Certificate.SharedKeys.v38304,
       maskMove1125)]⟩,
     ⟨(blockIndex 104), (blockIndex 166), mark104, mark166, template346, [
       (EN.Certificate.SharedKeys.v32110, maskMove372), (EN.Certificate.SharedKeys.v38313,
       maskMove1125)]⟩,
     ⟨(blockIndex 104), (blockIndex 167), mark104, mark167, template346, [
       (EN.Certificate.SharedKeys.v32109, maskMove372), (EN.Certificate.SharedKeys.v38321,
       maskMove1125)]⟩,
     ⟨(blockIndex 104), (blockIndex 168), mark104, mark168, template346, [
       (EN.Certificate.SharedKeys.v32109, maskMove373), (EN.Certificate.SharedKeys.v38294,
       maskMove1125)]⟩] (by checked_rfl)

end Representatives14112

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives14144


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0010

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 104), (blockIndex 169), mark104, mark169, template346, [
      (EN.Certificate.SharedKeys.v32100, maskMove372), (EN.Certificate.SharedKeys.v38344,
      maskMove1125)]⟩,
     ⟨(blockIndex 104), (blockIndex 170), mark104, mark170, template346, [
       (EN.Certificate.SharedKeys.v32085, maskMove372), (EN.Certificate.SharedKeys.v38339,
       maskMove1125)]⟩,
     ⟨(blockIndex 104), (blockIndex 171), mark104, mark171, template346, [
       (EN.Certificate.SharedKeys.v32107, maskMove372), (EN.Certificate.SharedKeys.v38346,
       maskMove1125)]⟩,
     ⟨(blockIndex 104), (blockIndex 172), mark104, mark172, template346, [
       (EN.Certificate.SharedKeys.v32111, maskMove372), (EN.Certificate.SharedKeys.v38334,
       maskMove1125)]⟩,
     ⟨(blockIndex 104), (blockIndex 173), mark104, mark173, template347, [
       (EN.Certificate.SharedKeys.v27648, maskMove382), (EN.Certificate.SharedKeys.v38803,
       maskMove1132)]⟩,
     ⟨(blockIndex 104), (blockIndex 174), mark104, mark174, template347, [
       (EN.Certificate.SharedKeys.v27674, maskMove382), (EN.Certificate.SharedKeys.v38812,
       maskMove1132)]⟩,
     ⟨(blockIndex 104), (blockIndex 175), mark104, mark175, template347, [
       (EN.Certificate.SharedKeys.v27672, maskMove382), (EN.Certificate.SharedKeys.v38819,
       maskMove1132)]⟩,
     ⟨(blockIndex 104), (blockIndex 176), mark104, mark176, template347, [
       (EN.Certificate.SharedKeys.v27656, maskMove382), (EN.Certificate.SharedKeys.v38827,
       maskMove1132)]⟩,
     ⟨(blockIndex 104), (blockIndex 177), mark104, mark177, template347, [
       (EN.Certificate.SharedKeys.v27639, maskMove382), (EN.Certificate.SharedKeys.v38824,
       maskMove1132)]⟩,
     ⟨(blockIndex 104), (blockIndex 178), mark104, mark178, template347, [
       (EN.Certificate.SharedKeys.v27663, maskMove382), (EN.Certificate.SharedKeys.v38804,
       maskMove1133)]⟩,
     ⟨(blockIndex 104), (blockIndex 179), mark104, mark179, template347, [
       (EN.Certificate.SharedKeys.v27670, maskMove382), (EN.Certificate.SharedKeys.v38829,
       maskMove1132)]⟩,
     ⟨(blockIndex 104), (blockIndex 180), mark104, mark180, template347, [
       (EN.Certificate.SharedKeys.v27673, maskMove382), (EN.Certificate.SharedKeys.v38820,
       maskMove1133)]⟩,
     ⟨(blockIndex 104), (blockIndex 181), mark104, mark181, template348, [
       (EN.Certificate.SharedKeys.v32279, maskMove385), (EN.Certificate.SharedKeys.v38846,
       maskMove1135)]⟩,
     ⟨(blockIndex 104), (blockIndex 182), mark104, mark182, template348, [
       (EN.Certificate.SharedKeys.v32308, maskMove385), (EN.Certificate.SharedKeys.v38855,
       maskMove1135)]⟩,
     ⟨(blockIndex 104), (blockIndex 183), mark104, mark183, template348, [
       (EN.Certificate.SharedKeys.v32307, maskMove385), (EN.Certificate.SharedKeys.v38862,
       maskMove1135)]⟩,
     ⟨(blockIndex 104), (blockIndex 184), mark104, mark184, template348, [
       (EN.Certificate.SharedKeys.v32306, maskMove385), (EN.Certificate.SharedKeys.v38837,
       maskMove1135)]⟩,
     ⟨(blockIndex 104), (blockIndex 185), mark104, mark185, template348, [
       (EN.Certificate.SharedKeys.v32296, maskMove385), (EN.Certificate.SharedKeys.v38870,
       maskMove1135)]⟩,
     ⟨(blockIndex 104), (blockIndex 186), mark104, mark186, template348, [
       (EN.Certificate.SharedKeys.v32269, maskMove385), (EN.Certificate.SharedKeys.v38867,
       maskMove1135)]⟩,
     ⟨(blockIndex 104), (blockIndex 187), mark104, mark187, template348, [
       (EN.Certificate.SharedKeys.v32288, maskMove385), (EN.Certificate.SharedKeys.v38847,
       maskMove1136)]⟩,
     ⟨(blockIndex 104), (blockIndex 188), mark104, mark188, template348, [
       (EN.Certificate.SharedKeys.v32304, maskMove385), (EN.Certificate.SharedKeys.v38872,
       maskMove1135)]⟩,
     ⟨(blockIndex 104), (blockIndex 189), mark104, mark189, template348, [
       (EN.Certificate.SharedKeys.v32309, maskMove385), (EN.Certificate.SharedKeys.v38863,
       maskMove1136)]⟩,
     ⟨(blockIndex 104), (blockIndex 190), mark104, mark190, template349, [
       (EN.Certificate.SharedKeys.v32260, maskMove420), (EN.Certificate.SharedKeys.v39158,
       maskMove1159)]⟩,
     ⟨(blockIndex 104), (blockIndex 191), mark104, mark191, template349, [
       (EN.Certificate.SharedKeys.v32234, maskMove420), (EN.Certificate.SharedKeys.v39165,
       maskMove1159)]⟩,
     ⟨(blockIndex 104), (blockIndex 192), mark104, mark192, template349, [
       (EN.Certificate.SharedKeys.v32247, maskMove420), (EN.Certificate.SharedKeys.v39171,
       maskMove1159)]⟩,
     ⟨(blockIndex 104), (blockIndex 193), mark104, mark193, template349, [
       (EN.Certificate.SharedKeys.v32217, maskMove420), (EN.Certificate.SharedKeys.v39180,
       maskMove1159)]⟩,
     ⟨(blockIndex 104), (blockIndex 194), mark104, mark194, template349, [
       (EN.Certificate.SharedKeys.v32256, maskMove420), (EN.Certificate.SharedKeys.v39176,
       maskMove1159)]⟩,
     ⟨(blockIndex 104), (blockIndex 195), mark104, mark195, template349, [
       (EN.Certificate.SharedKeys.v32226, maskMove420), (EN.Certificate.SharedKeys.v39184,
       maskMove1159)]⟩,
     ⟨(blockIndex 104), (blockIndex 196), mark104, mark196, template349, [
       (EN.Certificate.SharedKeys.v32241, maskMove420), (EN.Certificate.SharedKeys.v39131,
       maskMove1159)]⟩,
     ⟨(blockIndex 104), (blockIndex 197), mark104, mark197, template349, [
       (EN.Certificate.SharedKeys.v32252, maskMove420), (EN.Certificate.SharedKeys.v39150,
       maskMove1159)]⟩,
     ⟨(blockIndex 104), (blockIndex 198), mark104, mark198, template350, [
       (EN.Certificate.SharedKeys.v38159, maskMove424), (EN.Certificate.SharedKeys.v39236,
       maskMove1162)]⟩,
     ⟨(blockIndex 104), (blockIndex 199), mark104, mark199, template350, [
       (EN.Certificate.SharedKeys.v38167, maskMove423), (EN.Certificate.SharedKeys.v39243,
       maskMove1162)]⟩,
     ⟨(blockIndex 104), (blockIndex 200), mark104, mark200, template350, [
       (EN.Certificate.SharedKeys.v38173, maskMove424), (EN.Certificate.SharedKeys.v39249,
       maskMove1162)]⟩] (by checked_rfl)

end Representatives14144

namespace Representatives14176


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0010

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 104), (blockIndex 201), mark104, mark201, template350, [
      (EN.Certificate.SharedKeys.v38154, maskMove423), (EN.Certificate.SharedKeys.v39198,
      maskMove1162)]⟩,
     ⟨(blockIndex 104), (blockIndex 202), mark104, mark202, template350, [
       (EN.Certificate.SharedKeys.v38163, maskMove424), (EN.Certificate.SharedKeys.v39258,
       maskMove1162)]⟩,
     ⟨(blockIndex 104), (blockIndex 203), mark104, mark203, template350, [
       (EN.Certificate.SharedKeys.v38149, maskMove424), (EN.Certificate.SharedKeys.v39254,
       maskMove1162)]⟩,
     ⟨(blockIndex 104), (blockIndex 204), mark104, mark204, template350, [
       (EN.Certificate.SharedKeys.v38171, maskMove424), (EN.Certificate.SharedKeys.v39262,
       maskMove1162)]⟩,
     ⟨(blockIndex 104), (blockIndex 205), mark104, mark205, template350, [
       (EN.Certificate.SharedKeys.v38174, maskMove424), (EN.Certificate.SharedKeys.v39209,
       maskMove1162)]⟩,
     ⟨(blockIndex 104), (blockIndex 206), mark104, mark206, template350, [
       (EN.Certificate.SharedKeys.v38175, maskMove424), (EN.Certificate.SharedKeys.v39228,
       maskMove1162)]⟩,
     ⟨(blockIndex 104), (blockIndex 207), mark104, mark207, template351, [
       (EN.Certificate.SharedKeys.v35019, maskMove437), (EN.Certificate.SharedKeys.v39314,
       maskMove1179)]⟩,
     ⟨(blockIndex 104), (blockIndex 208), mark104, mark208, template351, [
       (EN.Certificate.SharedKeys.v35021, maskMove437), (EN.Certificate.SharedKeys.v39321,
       maskMove1179)]⟩,
     ⟨(blockIndex 104), (blockIndex 209), mark104, mark209, template351, [
       (EN.Certificate.SharedKeys.v35022, maskMove437), (EN.Certificate.SharedKeys.v39327,
       maskMove1179)]⟩,
     ⟨(blockIndex 104), (blockIndex 210), mark104, mark210, template351, [
       (EN.Certificate.SharedKeys.v35005, maskMove437), (EN.Certificate.SharedKeys.v39336,
       maskMove1179)]⟩,
     ⟨(blockIndex 104), (blockIndex 211), mark104, mark211, template351, [
       (EN.Certificate.SharedKeys.v35012, maskMove437), (EN.Certificate.SharedKeys.v39332,
       maskMove1179)]⟩,
     ⟨(blockIndex 104), (blockIndex 212), mark104, mark212, template351, [
       (EN.Certificate.SharedKeys.v35019, maskMove438), (EN.Certificate.SharedKeys.v39276,
       maskMove1179)]⟩,
     ⟨(blockIndex 104), (blockIndex 213), mark104, mark213, template351, [
       (EN.Certificate.SharedKeys.v35020, maskMove437), (EN.Certificate.SharedKeys.v39340,
       maskMove1179)]⟩,
     ⟨(blockIndex 104), (blockIndex 214), mark104, mark214, template351, [
       (EN.Certificate.SharedKeys.v35021, maskMove438), (EN.Certificate.SharedKeys.v39287,
       maskMove1179)]⟩,
     ⟨(blockIndex 104), (blockIndex 215), mark104, mark215, template351, [
       (EN.Certificate.SharedKeys.v35022, maskMove438), (EN.Certificate.SharedKeys.v39306,
       maskMove1179)]⟩,
     ⟨(blockIndex 104), (blockIndex 216), mark104, mark216, template352, [
       (EN.Certificate.SharedKeys.v38194, maskMove440), (EN.Certificate.SharedKeys.v39405,
       maskMove1184)]⟩,
     ⟨(blockIndex 104), (blockIndex 217), mark104, mark217, template352, [
       (EN.Certificate.SharedKeys.v38213, maskMove440), (EN.Certificate.SharedKeys.v39412,
       maskMove1184)]⟩,
     ⟨(blockIndex 104), (blockIndex 218), mark104, mark218, template352, [
       (EN.Certificate.SharedKeys.v38214, maskMove440), (EN.Certificate.SharedKeys.v39418,
       maskMove1184)]⟩,
     ⟨(blockIndex 104), (blockIndex 219), mark104, mark219, template352, [
       (EN.Certificate.SharedKeys.v38212, maskMove440), (EN.Certificate.SharedKeys.v39355,
       maskMove1184)]⟩,
     ⟨(blockIndex 104), (blockIndex 220), mark104, mark220, template352, [
       (EN.Certificate.SharedKeys.v38203, maskMove440), (EN.Certificate.SharedKeys.v39427,
       maskMove1184)]⟩,
     ⟨(blockIndex 104), (blockIndex 221), mark104, mark221, template352, [
       (EN.Certificate.SharedKeys.v38185, maskMove440), (EN.Certificate.SharedKeys.v39423,
       maskMove1184)]⟩,
     ⟨(blockIndex 104), (blockIndex 222), mark104, mark222, template352, [
       (EN.Certificate.SharedKeys.v38194, maskMove441), (EN.Certificate.SharedKeys.v39367,
       maskMove1184)]⟩,
     ⟨(blockIndex 104), (blockIndex 223), mark104, mark223, template352, [
       (EN.Certificate.SharedKeys.v38210, maskMove440), (EN.Certificate.SharedKeys.v39431,
       maskMove1184)]⟩,
     ⟨(blockIndex 104), (blockIndex 224), mark104, mark224, template352, [
       (EN.Certificate.SharedKeys.v38213, maskMove441), (EN.Certificate.SharedKeys.v39378,
       maskMove1184)]⟩,
     ⟨(blockIndex 104), (blockIndex 225), mark104, mark225, template352, [
       (EN.Certificate.SharedKeys.v38214, maskMove441), (EN.Certificate.SharedKeys.v39397,
       maskMove1184)]⟩,
     ⟨(blockIndex 104), (blockIndex 226), mark104, mark226, template353, [
       (EN.Certificate.SharedKeys.v28514, maskMove538), (EN.Certificate.SharedKeys.v38884,
       maskMove1304)]⟩,
     ⟨(blockIndex 104), (blockIndex 227), mark104, mark227, template353, [
       (EN.Certificate.SharedKeys.v28526, maskMove538), (EN.Certificate.SharedKeys.v38893,
       maskMove1304)]⟩,
     ⟨(blockIndex 104), (blockIndex 228), mark104, mark228, template353, [
       (EN.Certificate.SharedKeys.v28524, maskMove538), (EN.Certificate.SharedKeys.v38900,
       maskMove1304)]⟩,
     ⟨(blockIndex 104), (blockIndex 229), mark104, mark229, template353, [
       (EN.Certificate.SharedKeys.v28519, maskMove538), (EN.Certificate.SharedKeys.v38906,
       maskMove1305)]⟩,
     ⟨(blockIndex 104), (blockIndex 230), mark104, mark230, template353, [
       (EN.Certificate.SharedKeys.v28484, maskMove538), (EN.Certificate.SharedKeys.v38904,
       maskMove1305)]⟩,
     ⟨(blockIndex 104), (blockIndex 231), mark104, mark231, template353, [
       (EN.Certificate.SharedKeys.v28493, maskMove538), (EN.Certificate.SharedKeys.v38910,
       maskMove1304)]⟩,
     ⟨(blockIndex 104), (blockIndex 232), mark104, mark232, template353, [
       (EN.Certificate.SharedKeys.v28501, maskMove538), (EN.Certificate.SharedKeys.v38883,
       maskMove1305)]⟩] (by checked_rfl)

end Representatives14176

end EN.Certificate.ReplayFlagActions.Block339
end
end
end

section
noncomputable section

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives14208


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
    [⟨(blockIndex 104), (blockIndex 233), mark104, mark233, template353, [
      (EN.Certificate.SharedKeys.v28525, maskMove538), (EN.Certificate.SharedKeys.v38899,
      maskMove1305)]⟩,
     ⟨(blockIndex 104), (blockIndex 234), mark104, mark234, template354, [
       (EN.Certificate.SharedKeys.v32682, maskMove543), (EN.Certificate.SharedKeys.v38927,
       maskMove1307)]⟩,
     ⟨(blockIndex 104), (blockIndex 235), mark104, mark235, template354, [
       (EN.Certificate.SharedKeys.v32696, maskMove543), (EN.Certificate.SharedKeys.v38936,
       maskMove1307)]⟩,
     ⟨(blockIndex 104), (blockIndex 236), mark104, mark236, template354, [
       (EN.Certificate.SharedKeys.v32695, maskMove543), (EN.Certificate.SharedKeys.v38943,
       maskMove1307)]⟩,
     ⟨(blockIndex 104), (blockIndex 237), mark104, mark237, template354, [
       (EN.Certificate.SharedKeys.v32694, maskMove543), (EN.Certificate.SharedKeys.v38917,
       maskMove1308)]⟩,
     ⟨(blockIndex 104), (blockIndex 238), mark104, mark238, template354, [
       (EN.Certificate.SharedKeys.v32688, maskMove543), (EN.Certificate.SharedKeys.v38949,
       maskMove1308)]⟩,
     ⟨(blockIndex 104), (blockIndex 239), mark104, mark239, template354, [
       (EN.Certificate.SharedKeys.v32648, maskMove543), (EN.Certificate.SharedKeys.v38947,
       maskMove1308)]⟩,
     ⟨(blockIndex 104), (blockIndex 240), mark104, mark240, template354, [
       (EN.Certificate.SharedKeys.v32667, maskMove543), (EN.Certificate.SharedKeys.v38953,
       maskMove1307)]⟩,
     ⟨(blockIndex 104), (blockIndex 241), mark104, mark241, template354, [
       (EN.Certificate.SharedKeys.v32658, maskMove543), (EN.Certificate.SharedKeys.v38926,
       maskMove1308)]⟩,
     ⟨(blockIndex 104), (blockIndex 242), mark104, mark242, template354, [
       (EN.Certificate.SharedKeys.v32697, maskMove543), (EN.Certificate.SharedKeys.v38942,
       maskMove1308)]⟩,
     ⟨(blockIndex 104), (blockIndex 243), mark104, mark243, template355, [
       (EN.Certificate.SharedKeys.v29768, maskMove550), (EN.Certificate.SharedKeys.v39001,
       maskMove1315)]⟩,
     ⟨(blockIndex 104), (blockIndex 244), mark104, mark244, template355, [
       (EN.Certificate.SharedKeys.v29797, maskMove550), (EN.Certificate.SharedKeys.v39008,
       maskMove1315)]⟩,
     ⟨(blockIndex 104), (blockIndex 245), mark104, mark245, template355, [
       (EN.Certificate.SharedKeys.v29796, maskMove550), (EN.Certificate.SharedKeys.v39014,
       maskMove1315)]⟩,
     ⟨(blockIndex 104), (blockIndex 246), mark104, mark246, template355, [
       (EN.Certificate.SharedKeys.v29785, maskMove550), (EN.Certificate.SharedKeys.v39023,
       maskMove1315)]⟩,
     ⟨(blockIndex 104), (blockIndex 247), mark104, mark247, template355, [
       (EN.Certificate.SharedKeys.v29758, maskMove550), (EN.Certificate.SharedKeys.v39019,
       maskMove1315)]⟩,
     ⟨(blockIndex 104), (blockIndex 248), mark104, mark248, template355, [
       (EN.Certificate.SharedKeys.v29777, maskMove550), (EN.Certificate.SharedKeys.v38963,
       maskMove1315)]⟩,
     ⟨(blockIndex 104), (blockIndex 249), mark104, mark249, template355, [
       (EN.Certificate.SharedKeys.v29794, maskMove550), (EN.Certificate.SharedKeys.v39027,
       maskMove1315)]⟩,
     ⟨(blockIndex 104), (blockIndex 250), mark104, mark250, template355, [
       (EN.Certificate.SharedKeys.v29793, maskMove550), (EN.Certificate.SharedKeys.v38974,
       maskMove1315)]⟩,
     ⟨(blockIndex 104), (blockIndex 251), mark104, mark251, template355, [
       (EN.Certificate.SharedKeys.v29798, maskMove550), (EN.Certificate.SharedKeys.v38993,
       maskMove1315)]⟩,
     ⟨(blockIndex 104), (blockIndex 252), mark104, mark252, template356, [
       (EN.Certificate.SharedKeys.v33242, maskMove553), (EN.Certificate.SharedKeys.v39092,
       maskMove1317)]⟩,
     ⟨(blockIndex 104), (blockIndex 253), mark104, mark253, template356, [
       (EN.Certificate.SharedKeys.v33275, maskMove553), (EN.Certificate.SharedKeys.v39099,
       maskMove1317)]⟩,
     ⟨(blockIndex 104), (blockIndex 254), mark104, mark254, template356, [
       (EN.Certificate.SharedKeys.v33274, maskMove553), (EN.Certificate.SharedKeys.v39105,
       maskMove1317)]⟩,
     ⟨(blockIndex 104), (blockIndex 255), mark104, mark255, template356, [
       (EN.Certificate.SharedKeys.v33273, maskMove553), (EN.Certificate.SharedKeys.v39042,
       maskMove1317)]⟩,
     ⟨(blockIndex 104), (blockIndex 256), mark104, mark256, template356, [
       (EN.Certificate.SharedKeys.v33261, maskMove553), (EN.Certificate.SharedKeys.v39114,
       maskMove1317)]⟩,
     ⟨(blockIndex 104), (blockIndex 257), mark104, mark257, template356, [
       (EN.Certificate.SharedKeys.v33231, maskMove553), (EN.Certificate.SharedKeys.v39110,
       maskMove1317)]⟩,
     ⟨(blockIndex 104), (blockIndex 258), mark104, mark258, template356, [
       (EN.Certificate.SharedKeys.v33252, maskMove553), (EN.Certificate.SharedKeys.v39054,
       maskMove1317)]⟩,
     ⟨(blockIndex 104), (blockIndex 259), mark104, mark259, template356, [
       (EN.Certificate.SharedKeys.v33271, maskMove553), (EN.Certificate.SharedKeys.v39118,
       maskMove1317)]⟩,
     ⟨(blockIndex 104), (blockIndex 260), mark104, mark260, template356, [
       (EN.Certificate.SharedKeys.v33270, maskMove553), (EN.Certificate.SharedKeys.v39065,
       maskMove1317)]⟩,
     ⟨(blockIndex 104), (blockIndex 261), mark104, mark261, template356, [
       (EN.Certificate.SharedKeys.v33276, maskMove553), (EN.Certificate.SharedKeys.v39084,
       maskMove1317)]⟩,
     ⟨(blockIndex 104), (blockIndex 262), mark104, mark262, template357, [
       (EN.Certificate.SharedKeys.v37063, maskMove585), (EN.Certificate.SharedKeys.v39483,
       maskMove1352)]⟩,
     ⟨(blockIndex 104), (blockIndex 263), mark104, mark263, template357, [
       (EN.Certificate.SharedKeys.v37083, maskMove585), (EN.Certificate.SharedKeys.v39490,
       maskMove1352)]⟩,
     ⟨(blockIndex 104), (blockIndex 264), mark104, mark264, template357, [
       (EN.Certificate.SharedKeys.v37084, maskMove585), (EN.Certificate.SharedKeys.v39496,
       maskMove1352)]⟩] (by checked_rfl)

end Representatives14208

namespace Representatives14240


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
    [⟨(blockIndex 104), (blockIndex 265), mark104, mark265, template357, [
      (EN.Certificate.SharedKeys.v37072, maskMove585), (EN.Certificate.SharedKeys.v39505,
      maskMove1352)]⟩,
     ⟨(blockIndex 104), (blockIndex 266), mark104, mark266, template357, [
       (EN.Certificate.SharedKeys.v37058, maskMove585), (EN.Certificate.SharedKeys.v39501,
       maskMove1352)]⟩,
     ⟨(blockIndex 104), (blockIndex 267), mark104, mark267, template357, [
       (EN.Certificate.SharedKeys.v37074, maskMove584), (EN.Certificate.SharedKeys.v39509,
       maskMove1352)]⟩,
     ⟨(blockIndex 104), (blockIndex 268), mark104, mark268, template357, [
       (EN.Certificate.SharedKeys.v37081, maskMove585), (EN.Certificate.SharedKeys.v39456,
       maskMove1352)]⟩,
     ⟨(blockIndex 104), (blockIndex 269), mark104, mark269, template357, [
       (EN.Certificate.SharedKeys.v37066, maskMove584), (EN.Certificate.SharedKeys.v39445,
       maskMove1352)]⟩,
     ⟨(blockIndex 104), (blockIndex 270), mark104, mark270, template357, [
       (EN.Certificate.SharedKeys.v37082, maskMove585), (EN.Certificate.SharedKeys.v39475,
       maskMove1352)]⟩,
     ⟨(blockIndex 104), (blockIndex 271), mark104, mark271, template358, [
       (EN.Certificate.SharedKeys.v38731, maskMove590), (EN.Certificate.SharedKeys.v39574,
       maskMove1357)]⟩,
     ⟨(blockIndex 104), (blockIndex 272), mark104, mark272, template358, [
       (EN.Certificate.SharedKeys.v38742, maskMove587), (EN.Certificate.SharedKeys.v39581,
       maskMove1357)]⟩,
     ⟨(blockIndex 104), (blockIndex 273), mark104, mark273, template358, [
       (EN.Certificate.SharedKeys.v38746, maskMove590), (EN.Certificate.SharedKeys.v39587,
       maskMove1357)]⟩,
     ⟨(blockIndex 104), (blockIndex 274), mark104, mark274, template358, [
       (EN.Certificate.SharedKeys.v38728, maskMove588), (EN.Certificate.SharedKeys.v39524,
       maskMove1357)]⟩,
     ⟨(blockIndex 104), (blockIndex 275), mark104, mark275, template358, [
       (EN.Certificate.SharedKeys.v38736, maskMove590), (EN.Certificate.SharedKeys.v39596,
       maskMove1357)]⟩,
     ⟨(blockIndex 104), (blockIndex 276), mark104, mark276, template358, [
       (EN.Certificate.SharedKeys.v38725, maskMove590), (EN.Certificate.SharedKeys.v39592,
       maskMove1357)]⟩,
     ⟨(blockIndex 104), (blockIndex 277), mark104, mark277, template358, [
       (EN.Certificate.SharedKeys.v38738, maskMove589), (EN.Certificate.SharedKeys.v39600,
       maskMove1357)]⟩,
     ⟨(blockIndex 104), (blockIndex 278), mark104, mark278, template358, [
       (EN.Certificate.SharedKeys.v38740, maskMove588), (EN.Certificate.SharedKeys.v39547,
       maskMove1357)]⟩,
     ⟨(blockIndex 104), (blockIndex 279), mark104, mark279, template358, [
       (EN.Certificate.SharedKeys.v38734, maskMove589), (EN.Certificate.SharedKeys.v39536,
       maskMove1357)]⟩,
     ⟨(blockIndex 104), (blockIndex 280), mark104, mark280, template358, [
       (EN.Certificate.SharedKeys.v38745, maskMove590), (EN.Certificate.SharedKeys.v39566,
       maskMove1357)]⟩,
     ⟨(blockIndex 104), (blockIndex 281), mark104, mark281, template359, [
       (EN.Certificate.SharedKeys.v37152, maskMove601), (EN.Certificate.SharedKeys.v39665,
       maskMove1372)]⟩,
     ⟨(blockIndex 104), (blockIndex 282), mark104, mark282, template359, [
       (EN.Certificate.SharedKeys.v37175, maskMove601), (EN.Certificate.SharedKeys.v39672,
       maskMove1372)]⟩,
     ⟨(blockIndex 104), (blockIndex 283), mark104, mark283, template359, [
       (EN.Certificate.SharedKeys.v37176, maskMove601), (EN.Certificate.SharedKeys.v39678,
       maskMove1372)]⟩,
     ⟨(blockIndex 104), (blockIndex 284), mark104, mark284, template359, [
       (EN.Certificate.SharedKeys.v37161, maskMove601), (EN.Certificate.SharedKeys.v39687,
       maskMove1372)]⟩,
     ⟨(blockIndex 104), (blockIndex 285), mark104, mark285, template359, [
       (EN.Certificate.SharedKeys.v37131, maskMove601), (EN.Certificate.SharedKeys.v39683,
       maskMove1372)]⟩,
     ⟨(blockIndex 104), (blockIndex 286), mark104, mark286, template359, [
       (EN.Certificate.SharedKeys.v37142, maskMove601), (EN.Certificate.SharedKeys.v39615,
       maskMove1372)]⟩,
     ⟨(blockIndex 104), (blockIndex 287), mark104, mark287, template359, [
       (EN.Certificate.SharedKeys.v37171, maskMove601), (EN.Certificate.SharedKeys.v39691,
       maskMove1372)]⟩,
     ⟨(blockIndex 104), (blockIndex 288), mark104, mark288, template359, [
       (EN.Certificate.SharedKeys.v37173, maskMove601), (EN.Certificate.SharedKeys.v39638,
       maskMove1372)]⟩,
     ⟨(blockIndex 104), (blockIndex 289), mark104, mark289, template359, [
       (EN.Certificate.SharedKeys.v37170, maskMove601), (EN.Certificate.SharedKeys.v39627,
       maskMove1372)]⟩,
     ⟨(blockIndex 104), (blockIndex 290), mark104, mark290, template359, [
       (EN.Certificate.SharedKeys.v37174, maskMove601), (EN.Certificate.SharedKeys.v39657,
       maskMove1372)]⟩,
     ⟨(blockIndex 104), (blockIndex 291), mark104, mark291, template360, [
       (EN.Certificate.SharedKeys.v38768, maskMove604), (EN.Certificate.SharedKeys.v39770,
       maskMove1375)]⟩,
     ⟨(blockIndex 104), (blockIndex 292), mark104, mark292, template360, [
       (EN.Certificate.SharedKeys.v38788, maskMove604), (EN.Certificate.SharedKeys.v39777,
       maskMove1375)]⟩,
     ⟨(blockIndex 104), (blockIndex 293), mark104, mark293, template360, [
       (EN.Certificate.SharedKeys.v38789, maskMove604), (EN.Certificate.SharedKeys.v39783,
       maskMove1375)]⟩,
     ⟨(blockIndex 104), (blockIndex 294), mark104, mark294, template360, [
       (EN.Certificate.SharedKeys.v38757, maskMove603), (EN.Certificate.SharedKeys.v39707,
       maskMove1375)]⟩,
     ⟨(blockIndex 104), (blockIndex 295), mark104, mark295, template360, [
       (EN.Certificate.SharedKeys.v38777, maskMove604), (EN.Certificate.SharedKeys.v39792,
       maskMove1375)]⟩,
     ⟨(blockIndex 104), (blockIndex 296), mark104, mark296, template360, [
       (EN.Certificate.SharedKeys.v38751, maskMove604), (EN.Certificate.SharedKeys.v39788,
       maskMove1375)]⟩] (by checked_rfl)

end Representatives14240

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives14272


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0010

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 104), (blockIndex 297), mark104, mark297, template360, [
      (EN.Certificate.SharedKeys.v38763, maskMove604), (EN.Certificate.SharedKeys.v39720,
      maskMove1375)]⟩,
     ⟨(blockIndex 104), (blockIndex 298), mark104, mark298, template360, [
       (EN.Certificate.SharedKeys.v38785, maskMove604), (EN.Certificate.SharedKeys.v39796,
       maskMove1375)]⟩,
     ⟨(blockIndex 104), (blockIndex 299), mark104, mark299, template360, [
       (EN.Certificate.SharedKeys.v38781, maskMove603), (EN.Certificate.SharedKeys.v39743,
       maskMove1375)]⟩,
     ⟨(blockIndex 104), (blockIndex 300), mark104, mark300, template360, [
       (EN.Certificate.SharedKeys.v38773, maskMove603), (EN.Certificate.SharedKeys.v39732,
       maskMove1375)]⟩,
     ⟨(blockIndex 104), (blockIndex 301), mark104, mark301, template360, [
       (EN.Certificate.SharedKeys.v38787, maskMove603), (EN.Certificate.SharedKeys.v39762,
       maskMove1375)]⟩,
     ⟨(blockIndex 105), (blockIndex 105), mark105, mark105, template338, [
       (EN.Certificate.SharedKeys.v20092, maskMove226), (EN.Certificate.SharedKeys.v30936,
       maskMove963)]⟩,
     ⟨(blockIndex 105), (blockIndex 106), mark105, mark106, template338, [
       (EN.Certificate.SharedKeys.v20093, maskMove227), (EN.Certificate.SharedKeys.v30934,
       maskMove964)]⟩,
     ⟨(blockIndex 105), (blockIndex 107), mark105, mark107, template339, [
       (EN.Certificate.SharedKeys.v20959, maskMove228), (EN.Certificate.SharedKeys.v31027,
       maskMove965)]⟩,
     ⟨(blockIndex 105), (blockIndex 108), mark105, mark108, template339, [
       (EN.Certificate.SharedKeys.v20968, maskMove228), (EN.Certificate.SharedKeys.v31048,
       maskMove965)]⟩,
     ⟨(blockIndex 105), (blockIndex 109), mark105, mark109, template339, [
       (EN.Certificate.SharedKeys.v20975, maskMove228), (EN.Certificate.SharedKeys.v31057,
       maskMove965)]⟩,
     ⟨(blockIndex 105), (blockIndex 110), mark105, mark110, template339, [
       (EN.Certificate.SharedKeys.v20969, maskMove229), (EN.Certificate.SharedKeys.v31038,
       maskMove965)]⟩,
     ⟨(blockIndex 105), (blockIndex 111), mark105, mark111, template339, [
       (EN.Certificate.SharedKeys.v20985, maskMove228), (EN.Certificate.SharedKeys.v31083,
       maskMove965)]⟩,
     ⟨(blockIndex 105), (blockIndex 112), mark105, mark112, template339, [
       (EN.Certificate.SharedKeys.v20980, maskMove228), (EN.Certificate.SharedKeys.v31065,
       maskMove965)]⟩,
     ⟨(blockIndex 105), (blockIndex 113), mark105, mark113, template339, [
       (EN.Certificate.SharedKeys.v20986, maskMove229), (EN.Certificate.SharedKeys.v31072,
       maskMove965)]⟩,
     ⟨(blockIndex 105), (blockIndex 114), mark105, mark114, template339, [
       (EN.Certificate.SharedKeys.v20991, maskMove228), (EN.Certificate.SharedKeys.v31092,
       maskMove965)]⟩,
     ⟨(blockIndex 105), (blockIndex 115), mark105, mark115, template339, [
       (EN.Certificate.SharedKeys.v20992, maskMove228), (EN.Certificate.SharedKeys.v31087,
       maskMove965)]⟩,
     ⟨(blockIndex 105), (blockIndex 120), mark105, mark120, template340, [
       (EN.Certificate.SharedKeys.v26444, maskMove243), (EN.Certificate.SharedKeys.v36798,
       maskMove973)]⟩,
     ⟨(blockIndex 105), (blockIndex 123), mark105, mark123, template340, [
       (EN.Certificate.SharedKeys.v26446, maskMove244), (EN.Certificate.SharedKeys.v36799,
       maskMove974)]⟩,
     ⟨(blockIndex 105), (blockIndex 124), mark105, mark124, template341, [
       (EN.Certificate.SharedKeys.v26844, maskMove245), (EN.Certificate.SharedKeys.v36869,
       maskMove975)]⟩,
     ⟨(blockIndex 105), (blockIndex 125), mark105, mark125, template341, [
       (EN.Certificate.SharedKeys.v26854, maskMove245), (EN.Certificate.SharedKeys.v36878,
       maskMove975)]⟩,
     ⟨(blockIndex 105), (blockIndex 126), mark105, mark126, template341, [
       (EN.Certificate.SharedKeys.v26871, maskMove245), (EN.Certificate.SharedKeys.v36884,
       maskMove975)]⟩,
     ⟨(blockIndex 105), (blockIndex 127), mark105, mark127, template341, [
       (EN.Certificate.SharedKeys.v26863, maskMove245), (EN.Certificate.SharedKeys.v36869,
       maskMove976)]⟩,
     ⟨(blockIndex 105), (blockIndex 128), mark105, mark128, template341, [
       (EN.Certificate.SharedKeys.v26887, maskMove245), (EN.Certificate.SharedKeys.v36898,
       maskMove975)]⟩,
     ⟨(blockIndex 105), (blockIndex 129), mark105, mark129, template341, [
       (EN.Certificate.SharedKeys.v26878, maskMove245), (EN.Certificate.SharedKeys.v36890,
       maskMove975)]⟩,
     ⟨(blockIndex 105), (blockIndex 130), mark105, mark130, template341, [
       (EN.Certificate.SharedKeys.v26884, maskMove245), (EN.Certificate.SharedKeys.v36896,
       maskMove975)]⟩,
     ⟨(blockIndex 105), (blockIndex 131), mark105, mark131, template341, [
       (EN.Certificate.SharedKeys.v26889, maskMove245), (EN.Certificate.SharedKeys.v36898,
       maskMove976)]⟩,
     ⟨(blockIndex 105), (blockIndex 132), mark105, mark132, template341, [
       (EN.Certificate.SharedKeys.v26885, maskMove245), (EN.Certificate.SharedKeys.v36890,
       maskMove976)]⟩,
     ⟨(blockIndex 105), (blockIndex 133), mark105, mark133, template342, [
       (EN.Certificate.SharedKeys.v28205, maskMove263), (EN.Certificate.SharedKeys.v37880,
       maskMove995)]⟩,
     ⟨(blockIndex 105), (blockIndex 134), mark105, mark134, template342, [
       (EN.Certificate.SharedKeys.v28238, maskMove263), (EN.Certificate.SharedKeys.v37888,
       maskMove995)]⟩,
     ⟨(blockIndex 105), (blockIndex 135), mark105, mark135, template342, [
       (EN.Certificate.SharedKeys.v28239, maskMove263), (EN.Certificate.SharedKeys.v37895,
       maskMove995)]⟩,
     ⟨(blockIndex 105), (blockIndex 136), mark105, mark136, template342, [
       (EN.Certificate.SharedKeys.v28214, maskMove263), (EN.Certificate.SharedKeys.v37909,
       maskMove995)]⟩,
     ⟨(blockIndex 105), (blockIndex 137), mark105, mark137, template342, [
       (EN.Certificate.SharedKeys.v28195, maskMove263), (EN.Certificate.SharedKeys.v37902,
       maskMove995)]⟩] (by checked_rfl)

end Representatives14272

namespace Representatives14304


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0010

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 105), (blockIndex 138), mark105, mark138, template342, [
      (EN.Certificate.SharedKeys.v28222, maskMove263), (EN.Certificate.SharedKeys.v37904,
      maskMove996)]⟩,
     ⟨(blockIndex 105), (blockIndex 139), mark105, mark139, template342, [
       (EN.Certificate.SharedKeys.v28235, maskMove263), (EN.Certificate.SharedKeys.v37918,
       maskMove995)]⟩,
     ⟨(blockIndex 105), (blockIndex 140), mark105, mark140, template342, [
       (EN.Certificate.SharedKeys.v28240, maskMove263), (EN.Certificate.SharedKeys.v37920,
       maskMove995)]⟩,
     ⟨(blockIndex 105), (blockIndex 141), mark105, mark141, template342, [
       (EN.Certificate.SharedKeys.v28236, maskMove263), (EN.Certificate.SharedKeys.v37916,
       maskMove995)]⟩,
     ⟨(blockIndex 105), (blockIndex 142), mark105, mark142, template343, [
       (EN.Certificate.SharedKeys.v30782, maskMove265), (EN.Certificate.SharedKeys.v37935,
       maskMove1001)]⟩,
     ⟨(blockIndex 105), (blockIndex 143), mark105, mark143, template343, [
       (EN.Certificate.SharedKeys.v30792, maskMove265), (EN.Certificate.SharedKeys.v37943,
       maskMove1001)]⟩,
     ⟨(blockIndex 105), (blockIndex 144), mark105, mark144, template343, [
       (EN.Certificate.SharedKeys.v30800, maskMove265), (EN.Certificate.SharedKeys.v37950,
       maskMove1001)]⟩,
     ⟨(blockIndex 105), (blockIndex 145), mark105, mark145, template343, [
       (EN.Certificate.SharedKeys.v30793, maskMove266), (EN.Certificate.SharedKeys.v37935,
       maskMove1002)]⟩,
     ⟨(blockIndex 105), (blockIndex 146), mark105, mark146, template343, [
       (EN.Certificate.SharedKeys.v30812, maskMove265), (EN.Certificate.SharedKeys.v37970,
       maskMove1001)]⟩,
     ⟨(blockIndex 105), (blockIndex 147), mark105, mark147, template343, [
       (EN.Certificate.SharedKeys.v30806, maskMove265), (EN.Certificate.SharedKeys.v37964,
       maskMove1001)]⟩,
     ⟨(blockIndex 105), (blockIndex 148), mark105, mark148, template343, [
       (EN.Certificate.SharedKeys.v30813, maskMove266), (EN.Certificate.SharedKeys.v37956,
       maskMove1001)]⟩,
     ⟨(blockIndex 105), (blockIndex 149), mark105, mark149, template343, [
       (EN.Certificate.SharedKeys.v30820, maskMove265), (EN.Certificate.SharedKeys.v37976,
       maskMove1001)]⟩,
     ⟨(blockIndex 105), (blockIndex 150), mark105, mark150, template343, [
       (EN.Certificate.SharedKeys.v30823, maskMove265), (EN.Certificate.SharedKeys.v37970,
       maskMove1002)]⟩,
     ⟨(blockIndex 105), (blockIndex 151), mark105, mark151, template343, [
       (EN.Certificate.SharedKeys.v30821, maskMove265), (EN.Certificate.SharedKeys.v37964,
       maskMove1002)]⟩,
     ⟨(blockIndex 105), (blockIndex 152), mark105, mark152, template344, [
       (EN.Certificate.SharedKeys.v08699, maskMove22)]⟩,
     ⟨(blockIndex 105), (blockIndex 153), mark105, mark153, template345, [
       (EN.Certificate.SharedKeys.v26529, maskMove369), (EN.Certificate.SharedKeys.v38265,
       maskMove1121)]⟩,
     ⟨(blockIndex 105), (blockIndex 154), mark105, mark154, template344, [
       (EN.Certificate.SharedKeys.v08748, maskMove22)]⟩,
     ⟨(blockIndex 105), (blockIndex 155), mark105, mark155, template345, [
       (EN.Certificate.SharedKeys.v26538, maskMove369), (EN.Certificate.SharedKeys.v38273,
       maskMove1121)]⟩,
     ⟨(blockIndex 105), (blockIndex 156), mark105, mark156, template344, [
       (EN.Certificate.SharedKeys.v08790, maskMove22)]⟩,
     ⟨(blockIndex 105), (blockIndex 157), mark105, mark157, template345, [
       (EN.Certificate.SharedKeys.v26503, maskMove369), (EN.Certificate.SharedKeys.v38279,
       maskMove1121)]⟩,
     ⟨(blockIndex 105), (blockIndex 158), mark105, mark158, template344, [
       (EN.Certificate.SharedKeys.v08853, maskMove22)]⟩,
     ⟨(blockIndex 105), (blockIndex 159), mark105, mark159, template345, [
       (EN.Certificate.SharedKeys.v26524, maskMove369), (EN.Certificate.SharedKeys.v38285,
       maskMove1122)]⟩,
     ⟨(blockIndex 105), (blockIndex 160), mark105, mark160, template344, [
       (EN.Certificate.SharedKeys.v08825, maskMove22)]⟩,
     ⟨(blockIndex 105), (blockIndex 161), mark105, mark161, template345, [
       (EN.Certificate.SharedKeys.v26518, maskMove369), (EN.Certificate.SharedKeys.v38285,
       maskMove1121)]⟩,
     ⟨(blockIndex 105), (blockIndex 162), mark105, mark162, template344, [
       (EN.Certificate.SharedKeys.v08888, maskMove22)]⟩,
     ⟨(blockIndex 105), (blockIndex 163), mark105, mark163, template345, [
       (EN.Certificate.SharedKeys.v26536, maskMove369), (EN.Certificate.SharedKeys.v38286,
       maskMove1122)]⟩,
     ⟨(blockIndex 105), (blockIndex 164), mark105, mark164, template345, [
       (EN.Certificate.SharedKeys.v26511, maskMove369), (EN.Certificate.SharedKeys.v38282,
       maskMove1122)]⟩,
     ⟨(blockIndex 105), (blockIndex 165), mark105, mark165, template346, [
       (EN.Certificate.SharedKeys.v32094, maskMove372), (EN.Certificate.SharedKeys.v38307,
       maskMove1125)]⟩,
     ⟨(blockIndex 105), (blockIndex 166), mark105, mark166, template346, [
       (EN.Certificate.SharedKeys.v32115, maskMove372), (EN.Certificate.SharedKeys.v38316,
       maskMove1125)]⟩,
     ⟨(blockIndex 105), (blockIndex 167), mark105, mark167, template346, [
       (EN.Certificate.SharedKeys.v32114, maskMove372), (EN.Certificate.SharedKeys.v38324,
       maskMove1125)]⟩,
     ⟨(blockIndex 105), (blockIndex 168), mark105, mark168, template346, [
       (EN.Certificate.SharedKeys.v32114, maskMove373), (EN.Certificate.SharedKeys.v38297,
       maskMove1125)]⟩,
     ⟨(blockIndex 105), (blockIndex 169), mark105, mark169, template346, [
       (EN.Certificate.SharedKeys.v32101, maskMove372), (EN.Certificate.SharedKeys.v38349,
       maskMove1125)]⟩] (by checked_rfl)

end Representatives14304

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives14336


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0010

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 105), (blockIndex 170), mark105, mark170, template346, [
      (EN.Certificate.SharedKeys.v32086, maskMove372), (EN.Certificate.SharedKeys.v38342,
      maskMove1125)]⟩,
     ⟨(blockIndex 105), (blockIndex 171), mark105, mark171, template346, [
       (EN.Certificate.SharedKeys.v32112, maskMove372), (EN.Certificate.SharedKeys.v38352,
       maskMove1125)]⟩,
     ⟨(blockIndex 105), (blockIndex 172), mark105, mark172, template346, [
       (EN.Certificate.SharedKeys.v32116, maskMove372), (EN.Certificate.SharedKeys.v38337,
       maskMove1125)]⟩,
     ⟨(blockIndex 105), (blockIndex 173), mark105, mark173, template347, [
       (EN.Certificate.SharedKeys.v27649, maskMove382), (EN.Certificate.SharedKeys.v38806,
       maskMove1132)]⟩,
     ⟨(blockIndex 105), (blockIndex 174), mark105, mark174, template347, [
       (EN.Certificate.SharedKeys.v27679, maskMove382), (EN.Certificate.SharedKeys.v38815,
       maskMove1132)]⟩,
     ⟨(blockIndex 105), (blockIndex 175), mark105, mark175, template347, [
       (EN.Certificate.SharedKeys.v27677, maskMove382), (EN.Certificate.SharedKeys.v38822,
       maskMove1132)]⟩,
     ⟨(blockIndex 105), (blockIndex 176), mark105, mark176, template347, [
       (EN.Certificate.SharedKeys.v27657, maskMove382), (EN.Certificate.SharedKeys.v38828,
       maskMove1133)]⟩,
     ⟨(blockIndex 105), (blockIndex 177), mark105, mark177, template347, [
       (EN.Certificate.SharedKeys.v27640, maskMove382), (EN.Certificate.SharedKeys.v38825,
       maskMove1133)]⟩,
     ⟨(blockIndex 105), (blockIndex 178), mark105, mark178, template347, [
       (EN.Certificate.SharedKeys.v27664, maskMove382), (EN.Certificate.SharedKeys.v38805,
       maskMove1133)]⟩,
     ⟨(blockIndex 105), (blockIndex 179), mark105, mark179, template347, [
       (EN.Certificate.SharedKeys.v27675, maskMove382), (EN.Certificate.SharedKeys.v38830,
       maskMove1133)]⟩,
     ⟨(blockIndex 105), (blockIndex 180), mark105, mark180, template347, [
       (EN.Certificate.SharedKeys.v27678, maskMove382), (EN.Certificate.SharedKeys.v38821,
       maskMove1133)]⟩,
     ⟨(blockIndex 105), (blockIndex 181), mark105, mark181, template348, [
       (EN.Certificate.SharedKeys.v32280, maskMove385), (EN.Certificate.SharedKeys.v38849,
       maskMove1135)]⟩,
     ⟨(blockIndex 105), (blockIndex 182), mark105, mark182, template348, [
       (EN.Certificate.SharedKeys.v32314, maskMove385), (EN.Certificate.SharedKeys.v38858,
       maskMove1135)]⟩,
     ⟨(blockIndex 105), (blockIndex 183), mark105, mark183, template348, [
       (EN.Certificate.SharedKeys.v32313, maskMove385), (EN.Certificate.SharedKeys.v38865,
       maskMove1135)]⟩,
     ⟨(blockIndex 105), (blockIndex 184), mark105, mark184, template348, [
       (EN.Certificate.SharedKeys.v32312, maskMove385), (EN.Certificate.SharedKeys.v38838,
       maskMove1136)]⟩,
     ⟨(blockIndex 105), (blockIndex 185), mark105, mark185, template348, [
       (EN.Certificate.SharedKeys.v32297, maskMove385), (EN.Certificate.SharedKeys.v38871,
       maskMove1136)]⟩,
     ⟨(blockIndex 105), (blockIndex 186), mark105, mark186, template348, [
       (EN.Certificate.SharedKeys.v32270, maskMove385), (EN.Certificate.SharedKeys.v38868,
       maskMove1136)]⟩,
     ⟨(blockIndex 105), (blockIndex 187), mark105, mark187, template348, [
       (EN.Certificate.SharedKeys.v32289, maskMove385), (EN.Certificate.SharedKeys.v38848,
       maskMove1136)]⟩,
     ⟨(blockIndex 105), (blockIndex 188), mark105, mark188, template348, [
       (EN.Certificate.SharedKeys.v32310, maskMove385), (EN.Certificate.SharedKeys.v38873,
       maskMove1136)]⟩,
     ⟨(blockIndex 105), (blockIndex 189), mark105, mark189, template348, [
       (EN.Certificate.SharedKeys.v32315, maskMove385), (EN.Certificate.SharedKeys.v38864,
       maskMove1136)]⟩,
     ⟨(blockIndex 105), (blockIndex 190), mark105, mark190, template349, [
       (EN.Certificate.SharedKeys.v32227, maskMove420), (EN.Certificate.SharedKeys.v39159,
       maskMove1159)]⟩,
     ⟨(blockIndex 105), (blockIndex 191), mark105, mark191, template349, [
       (EN.Certificate.SharedKeys.v32221, maskMove420), (EN.Certificate.SharedKeys.v39166,
       maskMove1159)]⟩,
     ⟨(blockIndex 105), (blockIndex 192), mark105, mark192, template349, [
       (EN.Certificate.SharedKeys.v32223, maskMove420), (EN.Certificate.SharedKeys.v39172,
       maskMove1159)]⟩,
     ⟨(blockIndex 105), (blockIndex 193), mark105, mark193, template349, [
       (EN.Certificate.SharedKeys.v32211, maskMove420), (EN.Certificate.SharedKeys.v39181,
       maskMove1159)]⟩,
     ⟨(blockIndex 105), (blockIndex 194), mark105, mark194, template349, [
       (EN.Certificate.SharedKeys.v32225, maskMove420), (EN.Certificate.SharedKeys.v39177,
       maskMove1159)]⟩,
     ⟨(blockIndex 105), (blockIndex 195), mark105, mark195, template349, [
       (EN.Certificate.SharedKeys.v32220, maskMove420), (EN.Certificate.SharedKeys.v39186,
       maskMove1159)]⟩,
     ⟨(blockIndex 105), (blockIndex 196), mark105, mark196, template349, [
       (EN.Certificate.SharedKeys.v32222, maskMove420), (EN.Certificate.SharedKeys.v39132,
       maskMove1159)]⟩,
     ⟨(blockIndex 105), (blockIndex 197), mark105, mark197, template349, [
       (EN.Certificate.SharedKeys.v32224, maskMove420), (EN.Certificate.SharedKeys.v39151,
       maskMove1159)]⟩,
     ⟨(blockIndex 105), (blockIndex 198), mark105, mark198, template350, [
       (EN.Certificate.SharedKeys.v38160, maskMove424), (EN.Certificate.SharedKeys.v39237,
       maskMove1162)]⟩,
     ⟨(blockIndex 105), (blockIndex 199), mark105, mark199, template350, [
       (EN.Certificate.SharedKeys.v38168, maskMove423), (EN.Certificate.SharedKeys.v39244,
       maskMove1162)]⟩,
     ⟨(blockIndex 105), (blockIndex 200), mark105, mark200, template350, [
       (EN.Certificate.SharedKeys.v38174, maskMove423), (EN.Certificate.SharedKeys.v39250,
       maskMove1162)]⟩,
     ⟨(blockIndex 105), (blockIndex 201), mark105, mark201, template350, [
       (EN.Certificate.SharedKeys.v38155, maskMove423), (EN.Certificate.SharedKeys.v39199,
       maskMove1162)]⟩] (by checked_rfl)

end Representatives14336

namespace Representatives14368


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0010

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 105), (blockIndex 202), mark105, mark202, template350, [
      (EN.Certificate.SharedKeys.v38164, maskMove424), (EN.Certificate.SharedKeys.v39259,
      maskMove1162)]⟩,
     ⟨(blockIndex 105), (blockIndex 203), mark105, mark203, template350, [
       (EN.Certificate.SharedKeys.v38150, maskMove424), (EN.Certificate.SharedKeys.v39255,
       maskMove1162)]⟩,
     ⟨(blockIndex 105), (blockIndex 204), mark105, mark204, template350, [
       (EN.Certificate.SharedKeys.v38176, maskMove424), (EN.Certificate.SharedKeys.v39264,
       maskMove1162)]⟩,
     ⟨(blockIndex 105), (blockIndex 205), mark105, mark205, template350, [
       (EN.Certificate.SharedKeys.v38178, maskMove424), (EN.Certificate.SharedKeys.v39210,
       maskMove1162)]⟩,
     ⟨(blockIndex 105), (blockIndex 206), mark105, mark206, template350, [
       (EN.Certificate.SharedKeys.v38179, maskMove424), (EN.Certificate.SharedKeys.v39229,
       maskMove1162)]⟩,
     ⟨(blockIndex 105), (blockIndex 207), mark105, mark207, template351, [
       (EN.Certificate.SharedKeys.v35026, maskMove437), (EN.Certificate.SharedKeys.v39315,
       maskMove1179)]⟩,
     ⟨(blockIndex 105), (blockIndex 208), mark105, mark208, template351, [
       (EN.Certificate.SharedKeys.v35033, maskMove437), (EN.Certificate.SharedKeys.v39322,
       maskMove1179)]⟩,
     ⟨(blockIndex 105), (blockIndex 209), mark105, mark209, template351, [
       (EN.Certificate.SharedKeys.v35034, maskMove437), (EN.Certificate.SharedKeys.v39328,
       maskMove1179)]⟩,
     ⟨(blockIndex 105), (blockIndex 210), mark105, mark210, template351, [
       (EN.Certificate.SharedKeys.v35007, maskMove437), (EN.Certificate.SharedKeys.v39337,
       maskMove1179)]⟩,
     ⟨(blockIndex 105), (blockIndex 211), mark105, mark211, template351, [
       (EN.Certificate.SharedKeys.v35014, maskMove437), (EN.Certificate.SharedKeys.v39333,
       maskMove1179)]⟩,
     ⟨(blockIndex 105), (blockIndex 212), mark105, mark212, template351, [
       (EN.Certificate.SharedKeys.v35026, maskMove438), (EN.Certificate.SharedKeys.v39277,
       maskMove1179)]⟩,
     ⟨(blockIndex 105), (blockIndex 213), mark105, mark213, template351, [
       (EN.Certificate.SharedKeys.v35032, maskMove437), (EN.Certificate.SharedKeys.v39342,
       maskMove1179)]⟩,
     ⟨(blockIndex 105), (blockIndex 214), mark105, mark214, template351, [
       (EN.Certificate.SharedKeys.v35033, maskMove438), (EN.Certificate.SharedKeys.v39288,
       maskMove1179)]⟩,
     ⟨(blockIndex 105), (blockIndex 215), mark105, mark215, template351, [
       (EN.Certificate.SharedKeys.v35034, maskMove438), (EN.Certificate.SharedKeys.v39307,
       maskMove1179)]⟩,
     ⟨(blockIndex 105), (blockIndex 216), mark105, mark216, template352, [
       (EN.Certificate.SharedKeys.v38195, maskMove440), (EN.Certificate.SharedKeys.v39406,
       maskMove1184)]⟩,
     ⟨(blockIndex 105), (blockIndex 217), mark105, mark217, template352, [
       (EN.Certificate.SharedKeys.v38218, maskMove440), (EN.Certificate.SharedKeys.v39413,
       maskMove1184)]⟩,
     ⟨(blockIndex 105), (blockIndex 218), mark105, mark218, template352, [
       (EN.Certificate.SharedKeys.v38219, maskMove440), (EN.Certificate.SharedKeys.v39419,
       maskMove1184)]⟩,
     ⟨(blockIndex 105), (blockIndex 219), mark105, mark219, template352, [
       (EN.Certificate.SharedKeys.v38217, maskMove440), (EN.Certificate.SharedKeys.v39356,
       maskMove1184)]⟩,
     ⟨(blockIndex 105), (blockIndex 220), mark105, mark220, template352, [
       (EN.Certificate.SharedKeys.v38204, maskMove440), (EN.Certificate.SharedKeys.v39428,
       maskMove1184)]⟩,
     ⟨(blockIndex 105), (blockIndex 221), mark105, mark221, template352, [
       (EN.Certificate.SharedKeys.v38186, maskMove440), (EN.Certificate.SharedKeys.v39424,
       maskMove1184)]⟩,
     ⟨(blockIndex 105), (blockIndex 222), mark105, mark222, template352, [
       (EN.Certificate.SharedKeys.v38195, maskMove441), (EN.Certificate.SharedKeys.v39368,
       maskMove1184)]⟩,
     ⟨(blockIndex 105), (blockIndex 223), mark105, mark223, template352, [
       (EN.Certificate.SharedKeys.v38215, maskMove440), (EN.Certificate.SharedKeys.v39433,
       maskMove1184)]⟩,
     ⟨(blockIndex 105), (blockIndex 224), mark105, mark224, template352, [
       (EN.Certificate.SharedKeys.v38218, maskMove441), (EN.Certificate.SharedKeys.v39379,
       maskMove1184)]⟩,
     ⟨(blockIndex 105), (blockIndex 225), mark105, mark225, template352, [
       (EN.Certificate.SharedKeys.v38219, maskMove441), (EN.Certificate.SharedKeys.v39398,
       maskMove1184)]⟩,
     ⟨(blockIndex 105), (blockIndex 226), mark105, mark226, template353, [
       (EN.Certificate.SharedKeys.v28491, maskMove538), (EN.Certificate.SharedKeys.v38883,
       maskMove1304)]⟩,
     ⟨(blockIndex 105), (blockIndex 227), mark105, mark227, template353, [
       (EN.Certificate.SharedKeys.v28496, maskMove538), (EN.Certificate.SharedKeys.v38892,
       maskMove1304)]⟩,
     ⟨(blockIndex 105), (blockIndex 228), mark105, mark228, template353, [
       (EN.Certificate.SharedKeys.v28494, maskMove538), (EN.Certificate.SharedKeys.v38899,
       maskMove1304)]⟩,
     ⟨(blockIndex 105), (blockIndex 229), mark105, mark229, template353, [
       (EN.Certificate.SharedKeys.v28492, maskMove538), (EN.Certificate.SharedKeys.v38907,
       maskMove1305)]⟩,
     ⟨(blockIndex 105), (blockIndex 230), mark105, mark230, template353, [
       (EN.Certificate.SharedKeys.v28479, maskMove538), (EN.Certificate.SharedKeys.v38904,
       maskMove1304)]⟩,
     ⟨(blockIndex 105), (blockIndex 231), mark105, mark231, template353, [
       (EN.Certificate.SharedKeys.v28488, maskMove538), (EN.Certificate.SharedKeys.v38909,
       maskMove1304)]⟩,
     ⟨(blockIndex 105), (blockIndex 232), mark105, mark232, template353, [
       (EN.Certificate.SharedKeys.v28489, maskMove538), (EN.Certificate.SharedKeys.v38884,
       maskMove1305)]⟩,
     ⟨(blockIndex 105), (blockIndex 233), mark105, mark233, template353, [
       (EN.Certificate.SharedKeys.v28495, maskMove538), (EN.Certificate.SharedKeys.v38900,
       maskMove1305)]⟩] (by checked_rfl)

end Representatives14368

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives14400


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
    [⟨(blockIndex 105), (blockIndex 234), mark105, mark234, template354, [
      (EN.Certificate.SharedKeys.v32665, maskMove543), (EN.Certificate.SharedKeys.v38926,
      maskMove1307)]⟩,
     ⟨(blockIndex 105), (blockIndex 235), mark105, mark235, template354, [
       (EN.Certificate.SharedKeys.v32670, maskMove543), (EN.Certificate.SharedKeys.v38935,
       maskMove1307)]⟩,
     ⟨(blockIndex 105), (blockIndex 236), mark105, mark236, template354, [
       (EN.Certificate.SharedKeys.v32669, maskMove543), (EN.Certificate.SharedKeys.v38942,
       maskMove1307)]⟩,
     ⟨(blockIndex 105), (blockIndex 237), mark105, mark237, template354, [
       (EN.Certificate.SharedKeys.v32668, maskMove543), (EN.Certificate.SharedKeys.v38917,
       maskMove1307)]⟩,
     ⟨(blockIndex 105), (blockIndex 238), mark105, mark238, template354, [
       (EN.Certificate.SharedKeys.v32666, maskMove543), (EN.Certificate.SharedKeys.v38950,
       maskMove1308)]⟩,
     ⟨(blockIndex 105), (blockIndex 239), mark105, mark239, template354, [
       (EN.Certificate.SharedKeys.v32644, maskMove543), (EN.Certificate.SharedKeys.v38947,
       maskMove1307)]⟩,
     ⟨(blockIndex 105), (blockIndex 240), mark105, mark240, template354, [
       (EN.Certificate.SharedKeys.v32663, maskMove543), (EN.Certificate.SharedKeys.v38952,
       maskMove1307)]⟩,
     ⟨(blockIndex 105), (blockIndex 241), mark105, mark241, template354, [
       (EN.Certificate.SharedKeys.v32654, maskMove543), (EN.Certificate.SharedKeys.v38927,
       maskMove1308)]⟩,
     ⟨(blockIndex 105), (blockIndex 242), mark105, mark242, template354, [
       (EN.Certificate.SharedKeys.v32671, maskMove543), (EN.Certificate.SharedKeys.v38943,
       maskMove1308)]⟩,
     ⟨(blockIndex 105), (blockIndex 243), mark105, mark243, template355, [
       (EN.Certificate.SharedKeys.v29770, maskMove550), (EN.Certificate.SharedKeys.v39002,
       maskMove1315)]⟩,
     ⟨(blockIndex 105), (blockIndex 244), mark105, mark244, template355, [
       (EN.Certificate.SharedKeys.v29808, maskMove550), (EN.Certificate.SharedKeys.v39009,
       maskMove1315)]⟩,
     ⟨(blockIndex 105), (blockIndex 245), mark105, mark245, template355, [
       (EN.Certificate.SharedKeys.v29807, maskMove550), (EN.Certificate.SharedKeys.v39015,
       maskMove1315)]⟩,
     ⟨(blockIndex 105), (blockIndex 246), mark105, mark246, template355, [
       (EN.Certificate.SharedKeys.v29787, maskMove550), (EN.Certificate.SharedKeys.v39024,
       maskMove1315)]⟩,
     ⟨(blockIndex 105), (blockIndex 247), mark105, mark247, template355, [
       (EN.Certificate.SharedKeys.v29760, maskMove550), (EN.Certificate.SharedKeys.v39020,
       maskMove1315)]⟩,
     ⟨(blockIndex 105), (blockIndex 248), mark105, mark248, template355, [
       (EN.Certificate.SharedKeys.v29779, maskMove550), (EN.Certificate.SharedKeys.v38964,
       maskMove1315)]⟩,
     ⟨(blockIndex 105), (blockIndex 249), mark105, mark249, template355, [
       (EN.Certificate.SharedKeys.v29805, maskMove550), (EN.Certificate.SharedKeys.v39029,
       maskMove1315)]⟩,
     ⟨(blockIndex 105), (blockIndex 250), mark105, mark250, template355, [
       (EN.Certificate.SharedKeys.v29800, maskMove550), (EN.Certificate.SharedKeys.v38975,
       maskMove1315)]⟩,
     ⟨(blockIndex 105), (blockIndex 251), mark105, mark251, template355, [
       (EN.Certificate.SharedKeys.v29809, maskMove550), (EN.Certificate.SharedKeys.v38994,
       maskMove1315)]⟩,
     ⟨(blockIndex 105), (blockIndex 252), mark105, mark252, template356, [
       (EN.Certificate.SharedKeys.v33244, maskMove553), (EN.Certificate.SharedKeys.v39093,
       maskMove1317)]⟩,
     ⟨(blockIndex 105), (blockIndex 253), mark105, mark253, template356, [
       (EN.Certificate.SharedKeys.v33288, maskMove553), (EN.Certificate.SharedKeys.v39100,
       maskMove1317)]⟩,
     ⟨(blockIndex 105), (blockIndex 254), mark105, mark254, template356, [
       (EN.Certificate.SharedKeys.v33287, maskMove553), (EN.Certificate.SharedKeys.v39106,
       maskMove1317)]⟩,
     ⟨(blockIndex 105), (blockIndex 255), mark105, mark255, template356, [
       (EN.Certificate.SharedKeys.v33286, maskMove553), (EN.Certificate.SharedKeys.v39043,
       maskMove1317)]⟩,
     ⟨(blockIndex 105), (blockIndex 256), mark105, mark256, template356, [
       (EN.Certificate.SharedKeys.v33263, maskMove553), (EN.Certificate.SharedKeys.v39115,
       maskMove1317)]⟩,
     ⟨(blockIndex 105), (blockIndex 257), mark105, mark257, template356, [
       (EN.Certificate.SharedKeys.v33233, maskMove553), (EN.Certificate.SharedKeys.v39111,
       maskMove1317)]⟩,
     ⟨(blockIndex 105), (blockIndex 258), mark105, mark258, template356, [
       (EN.Certificate.SharedKeys.v33254, maskMove553), (EN.Certificate.SharedKeys.v39055,
       maskMove1317)]⟩,
     ⟨(blockIndex 105), (blockIndex 259), mark105, mark259, template356, [
       (EN.Certificate.SharedKeys.v33284, maskMove553), (EN.Certificate.SharedKeys.v39120,
       maskMove1317)]⟩,
     ⟨(blockIndex 105), (blockIndex 260), mark105, mark260, template356, [
       (EN.Certificate.SharedKeys.v33278, maskMove553), (EN.Certificate.SharedKeys.v39066,
       maskMove1317)]⟩,
     ⟨(blockIndex 105), (blockIndex 261), mark105, mark261, template356, [
       (EN.Certificate.SharedKeys.v33289, maskMove553), (EN.Certificate.SharedKeys.v39085,
       maskMove1317)]⟩,
     ⟨(blockIndex 105), (blockIndex 262), mark105, mark262, template357, [
       (EN.Certificate.SharedKeys.v37065, maskMove585), (EN.Certificate.SharedKeys.v39484,
       maskMove1352)]⟩,
     ⟨(blockIndex 105), (blockIndex 263), mark105, mark263, template357, [
       (EN.Certificate.SharedKeys.v37075, maskMove584), (EN.Certificate.SharedKeys.v39491,
       maskMove1352)]⟩,
     ⟨(blockIndex 105), (blockIndex 264), mark105, mark264, template357, [
       (EN.Certificate.SharedKeys.v37076, maskMove584), (EN.Certificate.SharedKeys.v39497,
       maskMove1352)]⟩,
     ⟨(blockIndex 105), (blockIndex 265), mark105, mark265, template357, [
       (EN.Certificate.SharedKeys.v37073, maskMove585), (EN.Certificate.SharedKeys.v39506,
       maskMove1352)]⟩] (by checked_rfl)

end Representatives14400

namespace Representatives14432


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
    [⟨(blockIndex 105), (blockIndex 266), mark105, mark266, template357, [
      (EN.Certificate.SharedKeys.v37057, maskMove584), (EN.Certificate.SharedKeys.v39502,
      maskMove1352)]⟩,
     ⟨(blockIndex 105), (blockIndex 267), mark105, mark267, template357, [
       (EN.Certificate.SharedKeys.v37071, maskMove584), (EN.Certificate.SharedKeys.v39511,
       maskMove1352)]⟩,
     ⟨(blockIndex 105), (blockIndex 268), mark105, mark268, template357, [
       (EN.Certificate.SharedKeys.v37077, maskMove584), (EN.Certificate.SharedKeys.v39457,
       maskMove1352)]⟩,
     ⟨(blockIndex 105), (blockIndex 269), mark105, mark269, template357, [
       (EN.Certificate.SharedKeys.v37062, maskMove584), (EN.Certificate.SharedKeys.v39446,
       maskMove1352)]⟩,
     ⟨(blockIndex 105), (blockIndex 270), mark105, mark270, template357, [
       (EN.Certificate.SharedKeys.v37078, maskMove584), (EN.Certificate.SharedKeys.v39476,
       maskMove1352)]⟩,
     ⟨(blockIndex 105), (blockIndex 271), mark105, mark271, template358, [
       (EN.Certificate.SharedKeys.v38733, maskMove590), (EN.Certificate.SharedKeys.v39575,
       maskMove1357)]⟩,
     ⟨(blockIndex 105), (blockIndex 272), mark105, mark272, template358, [
       (EN.Certificate.SharedKeys.v38739, maskMove589), (EN.Certificate.SharedKeys.v39582,
       maskMove1357)]⟩,
     ⟨(blockIndex 105), (blockIndex 273), mark105, mark273, template358, [
       (EN.Certificate.SharedKeys.v38740, maskMove589), (EN.Certificate.SharedKeys.v39588,
       maskMove1357)]⟩,
     ⟨(blockIndex 105), (blockIndex 274), mark105, mark274, template358, [
       (EN.Certificate.SharedKeys.v38727, maskMove587), (EN.Certificate.SharedKeys.v39525,
       maskMove1357)]⟩,
     ⟨(blockIndex 105), (blockIndex 275), mark105, mark275, template358, [
       (EN.Certificate.SharedKeys.v38737, maskMove589), (EN.Certificate.SharedKeys.v39597,
       maskMove1357)]⟩,
     ⟨(blockIndex 105), (blockIndex 276), mark105, mark276, template358, [
       (EN.Certificate.SharedKeys.v38724, maskMove589), (EN.Certificate.SharedKeys.v39593,
       maskMove1357)]⟩,
     ⟨(blockIndex 105), (blockIndex 277), mark105, mark277, template358, [
       (EN.Certificate.SharedKeys.v38735, maskMove589), (EN.Certificate.SharedKeys.v39602,
       maskMove1357)]⟩,
     ⟨(blockIndex 105), (blockIndex 278), mark105, mark278, template358, [
       (EN.Certificate.SharedKeys.v38741, maskMove589), (EN.Certificate.SharedKeys.v39548,
       maskMove1357)]⟩,
     ⟨(blockIndex 105), (blockIndex 279), mark105, mark279, template358, [
       (EN.Certificate.SharedKeys.v38730, maskMove589), (EN.Certificate.SharedKeys.v39537,
       maskMove1357)]⟩,
     ⟨(blockIndex 105), (blockIndex 280), mark105, mark280, template358, [
       (EN.Certificate.SharedKeys.v38742, maskMove589), (EN.Certificate.SharedKeys.v39567,
       maskMove1357)]⟩,
     ⟨(blockIndex 105), (blockIndex 281), mark105, mark281, template359, [
       (EN.Certificate.SharedKeys.v37154, maskMove601), (EN.Certificate.SharedKeys.v39666,
       maskMove1372)]⟩,
     ⟨(blockIndex 105), (blockIndex 282), mark105, mark282, template359, [
       (EN.Certificate.SharedKeys.v37188, maskMove601), (EN.Certificate.SharedKeys.v39673,
       maskMove1372)]⟩,
     ⟨(blockIndex 105), (blockIndex 283), mark105, mark283, template359, [
       (EN.Certificate.SharedKeys.v37189, maskMove601), (EN.Certificate.SharedKeys.v39679,
       maskMove1372)]⟩,
     ⟨(blockIndex 105), (blockIndex 284), mark105, mark284, template359, [
       (EN.Certificate.SharedKeys.v37163, maskMove601), (EN.Certificate.SharedKeys.v39688,
       maskMove1372)]⟩,
     ⟨(blockIndex 105), (blockIndex 285), mark105, mark285, template359, [
       (EN.Certificate.SharedKeys.v37133, maskMove601), (EN.Certificate.SharedKeys.v39684,
       maskMove1372)]⟩,
     ⟨(blockIndex 105), (blockIndex 286), mark105, mark286, template359, [
       (EN.Certificate.SharedKeys.v37144, maskMove601), (EN.Certificate.SharedKeys.v39616,
       maskMove1372)]⟩,
     ⟨(blockIndex 105), (blockIndex 287), mark105, mark287, template359, [
       (EN.Certificate.SharedKeys.v37184, maskMove601), (EN.Certificate.SharedKeys.v39693,
       maskMove1372)]⟩,
     ⟨(blockIndex 105), (blockIndex 288), mark105, mark288, template359, [
       (EN.Certificate.SharedKeys.v37186, maskMove601), (EN.Certificate.SharedKeys.v39639,
       maskMove1372)]⟩,
     ⟨(blockIndex 105), (blockIndex 289), mark105, mark289, template359, [
       (EN.Certificate.SharedKeys.v37178, maskMove601), (EN.Certificate.SharedKeys.v39628,
       maskMove1372)]⟩,
     ⟨(blockIndex 105), (blockIndex 290), mark105, mark290, template359, [
       (EN.Certificate.SharedKeys.v37187, maskMove601), (EN.Certificate.SharedKeys.v39658,
       maskMove1372)]⟩,
     ⟨(blockIndex 105), (blockIndex 291), mark105, mark291, template360, [
       (EN.Certificate.SharedKeys.v38770, maskMove604), (EN.Certificate.SharedKeys.v39771,
       maskMove1375)]⟩,
     ⟨(blockIndex 105), (blockIndex 292), mark105, mark292, template360, [
       (EN.Certificate.SharedKeys.v38792, maskMove603), (EN.Certificate.SharedKeys.v39778,
       maskMove1375)]⟩,
     ⟨(blockIndex 105), (blockIndex 293), mark105, mark293, template360, [
       (EN.Certificate.SharedKeys.v38793, maskMove604), (EN.Certificate.SharedKeys.v39784,
       maskMove1375)]⟩,
     ⟨(blockIndex 105), (blockIndex 294), mark105, mark294, template360, [
       (EN.Certificate.SharedKeys.v38758, maskMove603), (EN.Certificate.SharedKeys.v39708,
       maskMove1375)]⟩,
     ⟨(blockIndex 105), (blockIndex 295), mark105, mark295, template360, [
       (EN.Certificate.SharedKeys.v38778, maskMove604), (EN.Certificate.SharedKeys.v39793,
       maskMove1375)]⟩,
     ⟨(blockIndex 105), (blockIndex 296), mark105, mark296, template360, [
       (EN.Certificate.SharedKeys.v38753, maskMove604), (EN.Certificate.SharedKeys.v39789,
       maskMove1375)]⟩,
     ⟨(blockIndex 105), (blockIndex 297), mark105, mark297, template360, [
       (EN.Certificate.SharedKeys.v38764, maskMove604), (EN.Certificate.SharedKeys.v39721,
       maskMove1375)]⟩] (by checked_rfl)

end Representatives14432

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives14464


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part012

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0001

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0010

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 105), (blockIndex 298), mark105, mark298, template360, [
      (EN.Certificate.SharedKeys.v38790, maskMove604), (EN.Certificate.SharedKeys.v39798,
      maskMove1375)]⟩,
     ⟨(blockIndex 105), (blockIndex 299), mark105, mark299, template360, [
       (EN.Certificate.SharedKeys.v38782, maskMove603), (EN.Certificate.SharedKeys.v39744,
       maskMove1375)]⟩,
     ⟨(blockIndex 105), (blockIndex 300), mark105, mark300, template360, [
       (EN.Certificate.SharedKeys.v38774, maskMove603), (EN.Certificate.SharedKeys.v39733,
       maskMove1375)]⟩,
     ⟨(blockIndex 105), (blockIndex 301), mark105, mark301, template360, [
       (EN.Certificate.SharedKeys.v38788, maskMove603), (EN.Certificate.SharedKeys.v39763,
       maskMove1375)]⟩,
     ⟨(blockIndex 106), (blockIndex 106), mark106, mark106, template338, [
       (EN.Certificate.SharedKeys.v20097, maskMove226), (EN.Certificate.SharedKeys.v30933,
       maskMove963)]⟩,
     ⟨(blockIndex 106), (blockIndex 107), mark106, mark107, template339, [
       (EN.Certificate.SharedKeys.v20960, maskMove228), (EN.Certificate.SharedKeys.v31026,
       maskMove965)]⟩,
     ⟨(blockIndex 106), (blockIndex 108), mark106, mark108, template339, [
       (EN.Certificate.SharedKeys.v20970, maskMove228), (EN.Certificate.SharedKeys.v31047,
       maskMove965)]⟩,
     ⟨(blockIndex 106), (blockIndex 109), mark106, mark109, template339, [
       (EN.Certificate.SharedKeys.v20976, maskMove228), (EN.Certificate.SharedKeys.v31056,
       maskMove965)]⟩,
     ⟨(blockIndex 106), (blockIndex 110), mark106, mark110, template339, [
       (EN.Certificate.SharedKeys.v20970, maskMove229), (EN.Certificate.SharedKeys.v31037,
       maskMove965)]⟩,
     ⟨(blockIndex 106), (blockIndex 111), mark106, mark111, template339, [
       (EN.Certificate.SharedKeys.v20987, maskMove228), (EN.Certificate.SharedKeys.v31082,
       maskMove965)]⟩,
     ⟨(blockIndex 106), (blockIndex 112), mark106, mark112, template339, [
       (EN.Certificate.SharedKeys.v20981, maskMove228), (EN.Certificate.SharedKeys.v31064,
       maskMove965)]⟩,
     ⟨(blockIndex 106), (blockIndex 113), mark106, mark113, template339, [
       (EN.Certificate.SharedKeys.v20987, maskMove229), (EN.Certificate.SharedKeys.v31071,
       maskMove965)]⟩,
     ⟨(blockIndex 106), (blockIndex 114), mark106, mark114, template339, [
       (EN.Certificate.SharedKeys.v20993, maskMove228), (EN.Certificate.SharedKeys.v31090,
       maskMove965)]⟩,
     ⟨(blockIndex 106), (blockIndex 115), mark106, mark115, template339, [
       (EN.Certificate.SharedKeys.v20993, maskMove229), (EN.Certificate.SharedKeys.v31086,
       maskMove965)]⟩,
     ⟨(blockIndex 106), (blockIndex 123), mark106, mark123, template340, [
       (EN.Certificate.SharedKeys.v26451, maskMove243), (EN.Certificate.SharedKeys.v36805,
       maskMove973)]⟩,
     ⟨(blockIndex 106), (blockIndex 124), mark106, mark124, template341, [
       (EN.Certificate.SharedKeys.v26846, maskMove245), (EN.Certificate.SharedKeys.v36870,
       maskMove975)]⟩,
     ⟨(blockIndex 106), (blockIndex 125), mark106, mark125, template341, [
       (EN.Certificate.SharedKeys.v26856, maskMove245), (EN.Certificate.SharedKeys.v36879,
       maskMove975)]⟩,
     ⟨(blockIndex 106), (blockIndex 126), mark106, mark126, template341, [
       (EN.Certificate.SharedKeys.v26873, maskMove245), (EN.Certificate.SharedKeys.v36885,
       maskMove975)]⟩,
     ⟨(blockIndex 106), (blockIndex 127), mark106, mark127, template341, [
       (EN.Certificate.SharedKeys.v26865, maskMove245), (EN.Certificate.SharedKeys.v36870,
       maskMove976)]⟩,
     ⟨(blockIndex 106), (blockIndex 128), mark106, mark128, template341, [
       (EN.Certificate.SharedKeys.v26896, maskMove245), (EN.Certificate.SharedKeys.v36901,
       maskMove975)]⟩,
     ⟨(blockIndex 106), (blockIndex 129), mark106, mark129, template341, [
       (EN.Certificate.SharedKeys.v26880, maskMove245), (EN.Certificate.SharedKeys.v36891,
       maskMove975)]⟩,
     ⟨(blockIndex 106), (blockIndex 130), mark106, mark130, template341, [
       (EN.Certificate.SharedKeys.v26886, maskMove245), (EN.Certificate.SharedKeys.v36897,
       maskMove975)]⟩,
     ⟨(blockIndex 106), (blockIndex 131), mark106, mark131, template341, [
       (EN.Certificate.SharedKeys.v26898, maskMove245), (EN.Certificate.SharedKeys.v36901,
       maskMove976)]⟩,
     ⟨(blockIndex 106), (blockIndex 132), mark106, mark132, template341, [
       (EN.Certificate.SharedKeys.v26891, maskMove245), (EN.Certificate.SharedKeys.v36891,
       maskMove976)]⟩,
     ⟨(blockIndex 106), (blockIndex 133), mark106, mark133, template342, [
       (EN.Certificate.SharedKeys.v28207, maskMove263), (EN.Certificate.SharedKeys.v37881,
       maskMove995)]⟩,
     ⟨(blockIndex 106), (blockIndex 134), mark106, mark134, template342, [
       (EN.Certificate.SharedKeys.v28247, maskMove263), (EN.Certificate.SharedKeys.v37889,
       maskMove995)]⟩,
     ⟨(blockIndex 106), (blockIndex 135), mark106, mark135, template342, [
       (EN.Certificate.SharedKeys.v28248, maskMove263), (EN.Certificate.SharedKeys.v37896,
       maskMove995)]⟩,
     ⟨(blockIndex 106), (blockIndex 136), mark106, mark136, template342, [
       (EN.Certificate.SharedKeys.v28216, maskMove263), (EN.Certificate.SharedKeys.v37910,
       maskMove995)]⟩,
     ⟨(blockIndex 106), (blockIndex 137), mark106, mark137, template342, [
       (EN.Certificate.SharedKeys.v28197, maskMove263), (EN.Certificate.SharedKeys.v37903,
       maskMove995)]⟩,
     ⟨(blockIndex 106), (blockIndex 138), mark106, mark138, template342, [
       (EN.Certificate.SharedKeys.v28224, maskMove263), (EN.Certificate.SharedKeys.v37905,
       maskMove996)]⟩,
     ⟨(blockIndex 106), (blockIndex 139), mark106, mark139, template342, [
       (EN.Certificate.SharedKeys.v28237, maskMove263), (EN.Certificate.SharedKeys.v37919,
       maskMove995)]⟩,
     ⟨(blockIndex 106), (blockIndex 140), mark106, mark140, template342, [
       (EN.Certificate.SharedKeys.v28249, maskMove263), (EN.Certificate.SharedKeys.v37921,
       maskMove996)]⟩] (by checked_rfl)

end Representatives14464

namespace Representatives14496


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part006

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0000

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0007

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0010

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 106), (blockIndex 141), mark106, mark141, template342, [
      (EN.Certificate.SharedKeys.v28242, maskMove263), (EN.Certificate.SharedKeys.v37917,
      maskMove995)]⟩,
     ⟨(blockIndex 106), (blockIndex 142), mark106, mark142, template343, [
       (EN.Certificate.SharedKeys.v30783, maskMove265), (EN.Certificate.SharedKeys.v37936,
       maskMove1001)]⟩,
     ⟨(blockIndex 106), (blockIndex 143), mark106, mark143, template343, [
       (EN.Certificate.SharedKeys.v30794, maskMove265), (EN.Certificate.SharedKeys.v37944,
       maskMove1001)]⟩,
     ⟨(blockIndex 106), (blockIndex 144), mark106, mark144, template343, [
       (EN.Certificate.SharedKeys.v30801, maskMove265), (EN.Certificate.SharedKeys.v37951,
       maskMove1001)]⟩,
     ⟨(blockIndex 106), (blockIndex 145), mark106, mark145, template343, [
       (EN.Certificate.SharedKeys.v30794, maskMove266), (EN.Certificate.SharedKeys.v37936,
       maskMove1002)]⟩,
     ⟨(blockIndex 106), (blockIndex 146), mark106, mark146, template343, [
       (EN.Certificate.SharedKeys.v30814, maskMove265), (EN.Certificate.SharedKeys.v37971,
       maskMove1001)]⟩,
     ⟨(blockIndex 106), (blockIndex 147), mark106, mark147, template343, [
       (EN.Certificate.SharedKeys.v30807, maskMove265), (EN.Certificate.SharedKeys.v37965,
       maskMove1001)]⟩,
     ⟨(blockIndex 106), (blockIndex 148), mark106, mark148, template343, [
       (EN.Certificate.SharedKeys.v30814, maskMove266), (EN.Certificate.SharedKeys.v37957,
       maskMove1001)]⟩,
     ⟨(blockIndex 106), (blockIndex 149), mark106, mark149, template343, [
       (EN.Certificate.SharedKeys.v30822, maskMove265), (EN.Certificate.SharedKeys.v37977,
       maskMove1001)]⟩,
     ⟨(blockIndex 106), (blockIndex 150), mark106, mark150, template343, [
       (EN.Certificate.SharedKeys.v30825, maskMove265), (EN.Certificate.SharedKeys.v37971,
       maskMove1002)]⟩,
     ⟨(blockIndex 106), (blockIndex 151), mark106, mark151, template343, [
       (EN.Certificate.SharedKeys.v30822, maskMove266), (EN.Certificate.SharedKeys.v37965,
       maskMove1002)]⟩,
     ⟨(blockIndex 106), (blockIndex 152), mark106, mark152, template344, [
       (EN.Certificate.SharedKeys.v08706, maskMove22)]⟩,
     ⟨(blockIndex 106), (blockIndex 153), mark106, mark153, template345, [
       (EN.Certificate.SharedKeys.v26530, maskMove369), (EN.Certificate.SharedKeys.v38264,
       maskMove1121)]⟩,
     ⟨(blockIndex 106), (blockIndex 154), mark106, mark154, template344, [
       (EN.Certificate.SharedKeys.v08755, maskMove22)]⟩,
     ⟨(blockIndex 106), (blockIndex 155), mark106, mark155, template345, [
       (EN.Certificate.SharedKeys.v26540, maskMove369), (EN.Certificate.SharedKeys.v38272,
       maskMove1122)]⟩,
     ⟨(blockIndex 106), (blockIndex 156), mark106, mark156, template344, [
       (EN.Certificate.SharedKeys.v08797, maskMove22)]⟩,
     ⟨(blockIndex 106), (blockIndex 157), mark106, mark157, template345, [
       (EN.Certificate.SharedKeys.v26504, maskMove369), (EN.Certificate.SharedKeys.v38268,
       maskMove1122)]⟩,
     ⟨(blockIndex 106), (blockIndex 158), mark106, mark158, template344, [
       (EN.Certificate.SharedKeys.v08860, maskMove22)]⟩,
     ⟨(blockIndex 106), (blockIndex 159), mark106, mark159, template345, [
       (EN.Certificate.SharedKeys.v26525, maskMove369), (EN.Certificate.SharedKeys.v38270,
       maskMove1122)]⟩,
     ⟨(blockIndex 106), (blockIndex 160), mark106, mark160, template344, [
       (EN.Certificate.SharedKeys.v08832, maskMove22)]⟩,
     ⟨(blockIndex 106), (blockIndex 161), mark106, mark161, template345, [
       (EN.Certificate.SharedKeys.v26519, maskMove369), (EN.Certificate.SharedKeys.v38271,
       maskMove1122)]⟩,
     ⟨(blockIndex 106), (blockIndex 162), mark106, mark162, template344, [
       (EN.Certificate.SharedKeys.v08895, maskMove22)]⟩,
     ⟨(blockIndex 106), (blockIndex 163), mark106, mark163, template345, [
       (EN.Certificate.SharedKeys.v26537, maskMove369), (EN.Certificate.SharedKeys.v38273,
       maskMove1122)]⟩,
     ⟨(blockIndex 106), (blockIndex 164), mark106, mark164, template345, [
       (EN.Certificate.SharedKeys.v26512, maskMove369), (EN.Certificate.SharedKeys.v38269,
       maskMove1122)]⟩,
     ⟨(blockIndex 106), (blockIndex 165), mark106, mark165, template346, [
       (EN.Certificate.SharedKeys.v32095, maskMove372), (EN.Certificate.SharedKeys.v38306,
       maskMove1125)]⟩,
     ⟨(blockIndex 106), (blockIndex 166), mark106, mark166, template346, [
       (EN.Certificate.SharedKeys.v32119, maskMove372), (EN.Certificate.SharedKeys.v38315,
       maskMove1125)]⟩,
     ⟨(blockIndex 106), (blockIndex 167), mark106, mark167, template346, [
       (EN.Certificate.SharedKeys.v32118, maskMove372), (EN.Certificate.SharedKeys.v38323,
       maskMove1125)]⟩,
     ⟨(blockIndex 106), (blockIndex 168), mark106, mark168, template346, [
       (EN.Certificate.SharedKeys.v32118, maskMove373), (EN.Certificate.SharedKeys.v38296,
       maskMove1125)]⟩,
     ⟨(blockIndex 106), (blockIndex 169), mark106, mark169, template346, [
       (EN.Certificate.SharedKeys.v32102, maskMove372), (EN.Certificate.SharedKeys.v38348,
       maskMove1125)]⟩,
     ⟨(blockIndex 106), (blockIndex 170), mark106, mark170, template346, [
       (EN.Certificate.SharedKeys.v32087, maskMove372), (EN.Certificate.SharedKeys.v38341,
       maskMove1125)]⟩,
     ⟨(blockIndex 106), (blockIndex 171), mark106, mark171, template346, [
       (EN.Certificate.SharedKeys.v32113, maskMove372), (EN.Certificate.SharedKeys.v38351,
       maskMove1125)]⟩,
     ⟨(blockIndex 106), (blockIndex 172), mark106, mark172, template346, [
       (EN.Certificate.SharedKeys.v32120, maskMove372), (EN.Certificate.SharedKeys.v38336,
       maskMove1125)]⟩] (by checked_rfl)

end Representatives14496

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives14528


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part007

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0002

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0008

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0010

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 106), (blockIndex 173), mark106, mark173, template347, [
      (EN.Certificate.SharedKeys.v27650, maskMove382), (EN.Certificate.SharedKeys.v38805,
      maskMove1132)]⟩,
     ⟨(blockIndex 106), (blockIndex 174), mark106, mark174, template347, [
       (EN.Certificate.SharedKeys.v27683, maskMove382), (EN.Certificate.SharedKeys.v38814,
       maskMove1132)]⟩,
     ⟨(blockIndex 106), (blockIndex 175), mark106, mark175, template347, [
       (EN.Certificate.SharedKeys.v27681, maskMove382), (EN.Certificate.SharedKeys.v38821,
       maskMove1132)]⟩,
     ⟨(blockIndex 106), (blockIndex 176), mark106, mark176, template347, [
       (EN.Certificate.SharedKeys.v27658, maskMove382), (EN.Certificate.SharedKeys.v38829,
       maskMove1133)]⟩,
     ⟨(blockIndex 106), (blockIndex 177), mark106, mark177, template347, [
       (EN.Certificate.SharedKeys.v27641, maskMove382), (EN.Certificate.SharedKeys.v38825,
       maskMove1132)]⟩,
     ⟨(blockIndex 106), (blockIndex 178), mark106, mark178, template347, [
       (EN.Certificate.SharedKeys.v27665, maskMove382), (EN.Certificate.SharedKeys.v38806,
       maskMove1133)]⟩,
     ⟨(blockIndex 106), (blockIndex 179), mark106, mark179, template347, [
       (EN.Certificate.SharedKeys.v27676, maskMove382), (EN.Certificate.SharedKeys.v38831,
       maskMove1132)]⟩,
     ⟨(blockIndex 106), (blockIndex 180), mark106, mark180, template347, [
       (EN.Certificate.SharedKeys.v27682, maskMove382), (EN.Certificate.SharedKeys.v38822,
       maskMove1133)]⟩,
     ⟨(blockIndex 106), (blockIndex 181), mark106, mark181, template348, [
       (EN.Certificate.SharedKeys.v32281, maskMove385), (EN.Certificate.SharedKeys.v38848,
       maskMove1135)]⟩,
     ⟨(blockIndex 106), (blockIndex 182), mark106, mark182, template348, [
       (EN.Certificate.SharedKeys.v32319, maskMove385), (EN.Certificate.SharedKeys.v38857,
       maskMove1135)]⟩,
     ⟨(blockIndex 106), (blockIndex 183), mark106, mark183, template348, [
       (EN.Certificate.SharedKeys.v32318, maskMove385), (EN.Certificate.SharedKeys.v38864,
       maskMove1135)]⟩,
     ⟨(blockIndex 106), (blockIndex 184), mark106, mark184, template348, [
       (EN.Certificate.SharedKeys.v32317, maskMove385), (EN.Certificate.SharedKeys.v38838,
       maskMove1135)]⟩,
     ⟨(blockIndex 106), (blockIndex 185), mark106, mark185, template348, [
       (EN.Certificate.SharedKeys.v32298, maskMove385), (EN.Certificate.SharedKeys.v38872,
       maskMove1136)]⟩,
     ⟨(blockIndex 106), (blockIndex 186), mark106, mark186, template348, [
       (EN.Certificate.SharedKeys.v32271, maskMove385), (EN.Certificate.SharedKeys.v38868,
       maskMove1135)]⟩,
     ⟨(blockIndex 106), (blockIndex 187), mark106, mark187, template348, [
       (EN.Certificate.SharedKeys.v32290, maskMove385), (EN.Certificate.SharedKeys.v38849,
       maskMove1136)]⟩,
     ⟨(blockIndex 106), (blockIndex 188), mark106, mark188, template348, [
       (EN.Certificate.SharedKeys.v32311, maskMove385), (EN.Certificate.SharedKeys.v38874,
       maskMove1135)]⟩,
     ⟨(blockIndex 106), (blockIndex 189), mark106, mark189, template348, [
       (EN.Certificate.SharedKeys.v32320, maskMove385), (EN.Certificate.SharedKeys.v38865,
       maskMove1136)]⟩,
     ⟨(blockIndex 106), (blockIndex 190), mark106, mark190, template349, [
       (EN.Certificate.SharedKeys.v32263, maskMove420), (EN.Certificate.SharedKeys.v39160,
       maskMove1159)]⟩,
     ⟨(blockIndex 106), (blockIndex 191), mark106, mark191, template349, [
       (EN.Certificate.SharedKeys.v32236, maskMove420), (EN.Certificate.SharedKeys.v39167,
       maskMove1159)]⟩,
     ⟨(blockIndex 106), (blockIndex 192), mark106, mark192, template349, [
       (EN.Certificate.SharedKeys.v32249, maskMove420), (EN.Certificate.SharedKeys.v39173,
       maskMove1159)]⟩,
     ⟨(blockIndex 106), (blockIndex 193), mark106, mark193, template349, [
       (EN.Certificate.SharedKeys.v32219, maskMove420), (EN.Certificate.SharedKeys.v39182,
       maskMove1159)]⟩,
     ⟨(blockIndex 106), (blockIndex 194), mark106, mark194, template349, [
       (EN.Certificate.SharedKeys.v32258, maskMove420), (EN.Certificate.SharedKeys.v39178,
       maskMove1159)]⟩,
     ⟨(blockIndex 106), (blockIndex 195), mark106, mark195, template349, [
       (EN.Certificate.SharedKeys.v32228, maskMove420), (EN.Certificate.SharedKeys.v39187,
       maskMove1159)]⟩,
     ⟨(blockIndex 106), (blockIndex 196), mark106, mark196, template349, [
       (EN.Certificate.SharedKeys.v32243, maskMove420), (EN.Certificate.SharedKeys.v39133,
       maskMove1159)]⟩,
     ⟨(blockIndex 106), (blockIndex 197), mark106, mark197, template349, [
       (EN.Certificate.SharedKeys.v32254, maskMove420), (EN.Certificate.SharedKeys.v39152,
       maskMove1159)]⟩,
     ⟨(blockIndex 106), (blockIndex 198), mark106, mark198, template350, [
       (EN.Certificate.SharedKeys.v38161, maskMove424), (EN.Certificate.SharedKeys.v39238,
       maskMove1162)]⟩,
     ⟨(blockIndex 106), (blockIndex 199), mark106, mark199, template350, [
       (EN.Certificate.SharedKeys.v38169, maskMove423), (EN.Certificate.SharedKeys.v39245,
       maskMove1162)]⟩,
     ⟨(blockIndex 106), (blockIndex 200), mark106, mark200, template350, [
       (EN.Certificate.SharedKeys.v38175, maskMove423), (EN.Certificate.SharedKeys.v39251,
       maskMove1162)]⟩,
     ⟨(blockIndex 106), (blockIndex 201), mark106, mark201, template350, [
       (EN.Certificate.SharedKeys.v38156, maskMove423), (EN.Certificate.SharedKeys.v39200,
       maskMove1162)]⟩,
     ⟨(blockIndex 106), (blockIndex 202), mark106, mark202, template350, [
       (EN.Certificate.SharedKeys.v38165, maskMove424), (EN.Certificate.SharedKeys.v39260,
       maskMove1162)]⟩,
     ⟨(blockIndex 106), (blockIndex 203), mark106, mark203, template350, [
       (EN.Certificate.SharedKeys.v38151, maskMove424), (EN.Certificate.SharedKeys.v39256,
       maskMove1162)]⟩,
     ⟨(blockIndex 106), (blockIndex 204), mark106, mark204, template350, [
       (EN.Certificate.SharedKeys.v38177, maskMove424), (EN.Certificate.SharedKeys.v39265,
       maskMove1162)]⟩] (by checked_rfl)

end Representatives14528

namespace Representatives14560


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part008

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part009

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0003

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0004

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0009

open EN.Certificate.ReplayFlagActions.Block339.MaskMoves.Part0010

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0010

open EN.Certificate.ReplayFlagActions.Block339.Templates.Part0011

/-- A contiguous part of the checked flag-pair orbit representatives. -/
noncomputable def representativesPart :
    Array (VerifiedFlagAction.Representative block root flagsPresent) :=
  ShapePage338345.assemble block root rootTree flagsPresent
    [⟨(blockIndex 106), (blockIndex 205), mark106, mark205, template350, [
      (EN.Certificate.SharedKeys.v38179, maskMove423), (EN.Certificate.SharedKeys.v39211,
      maskMove1162)]⟩,
     ⟨(blockIndex 106), (blockIndex 206), mark106, mark206, template350, [
       (EN.Certificate.SharedKeys.v38181, maskMove424), (EN.Certificate.SharedKeys.v39230,
       maskMove1162)]⟩,
     ⟨(blockIndex 106), (blockIndex 207), mark106, mark207, template351, [
       (EN.Certificate.SharedKeys.v35031, maskMove437), (EN.Certificate.SharedKeys.v39316,
       maskMove1179)]⟩,
     ⟨(blockIndex 106), (blockIndex 208), mark106, mark208, template351, [
       (EN.Certificate.SharedKeys.v35040, maskMove437), (EN.Certificate.SharedKeys.v39323,
       maskMove1179)]⟩,
     ⟨(blockIndex 106), (blockIndex 209), mark106, mark209, template351, [
       (EN.Certificate.SharedKeys.v35043, maskMove437), (EN.Certificate.SharedKeys.v39329,
       maskMove1179)]⟩,
     ⟨(blockIndex 106), (blockIndex 210), mark106, mark210, template351, [
       (EN.Certificate.SharedKeys.v35010, maskMove437), (EN.Certificate.SharedKeys.v39338,
       maskMove1179)]⟩,
     ⟨(blockIndex 106), (blockIndex 211), mark106, mark211, template351, [
       (EN.Certificate.SharedKeys.v35017, maskMove437), (EN.Certificate.SharedKeys.v39334,
       maskMove1179)]⟩,
     ⟨(blockIndex 106), (blockIndex 212), mark106, mark212, template351, [
       (EN.Certificate.SharedKeys.v35031, maskMove438), (EN.Certificate.SharedKeys.v39278,
       maskMove1179)]⟩,
     ⟨(blockIndex 106), (blockIndex 213), mark106, mark213, template351, [
       (EN.Certificate.SharedKeys.v35035, maskMove437), (EN.Certificate.SharedKeys.v39343,
       maskMove1179)]⟩,
     ⟨(blockIndex 106), (blockIndex 214), mark106, mark214, template351, [
       (EN.Certificate.SharedKeys.v35040, maskMove438), (EN.Certificate.SharedKeys.v39289,
       maskMove1179)]⟩,
     ⟨(blockIndex 106), (blockIndex 215), mark106, mark215, template351, [
       (EN.Certificate.SharedKeys.v35043, maskMove438), (EN.Certificate.SharedKeys.v39308,
       maskMove1179)]⟩,
     ⟨(blockIndex 106), (blockIndex 216), mark106, mark216, template352, [
       (EN.Certificate.SharedKeys.v38196, maskMove440), (EN.Certificate.SharedKeys.v39407,
       maskMove1184)]⟩,
     ⟨(blockIndex 106), (blockIndex 217), mark106, mark217, template352, [
       (EN.Certificate.SharedKeys.v38222, maskMove440), (EN.Certificate.SharedKeys.v39414,
       maskMove1184)]⟩,
     ⟨(blockIndex 106), (blockIndex 218), mark106, mark218, template352, [
       (EN.Certificate.SharedKeys.v38223, maskMove440), (EN.Certificate.SharedKeys.v39420,
       maskMove1184)]⟩,
     ⟨(blockIndex 106), (blockIndex 219), mark106, mark219, template352, [
       (EN.Certificate.SharedKeys.v38221, maskMove440), (EN.Certificate.SharedKeys.v39357,
       maskMove1184)]⟩,
     ⟨(blockIndex 106), (blockIndex 220), mark106, mark220, template352, [
       (EN.Certificate.SharedKeys.v38205, maskMove440), (EN.Certificate.SharedKeys.v39429,
       maskMove1184)]⟩,
     ⟨(blockIndex 106), (blockIndex 221), mark106, mark221, template352, [
       (EN.Certificate.SharedKeys.v38187, maskMove440), (EN.Certificate.SharedKeys.v39425,
       maskMove1184)]⟩,
     ⟨(blockIndex 106), (blockIndex 222), mark106, mark222, template352, [
       (EN.Certificate.SharedKeys.v38196, maskMove441), (EN.Certificate.SharedKeys.v39369,
       maskMove1184)]⟩,
     ⟨(blockIndex 106), (blockIndex 223), mark106, mark223, template352, [
       (EN.Certificate.SharedKeys.v38216, maskMove440), (EN.Certificate.SharedKeys.v39434,
       maskMove1184)]⟩,
     ⟨(blockIndex 106), (blockIndex 224), mark106, mark224, template352, [
       (EN.Certificate.SharedKeys.v38222, maskMove441), (EN.Certificate.SharedKeys.v39380,
       maskMove1184)]⟩,
     ⟨(blockIndex 106), (blockIndex 225), mark106, mark225, template352, [
       (EN.Certificate.SharedKeys.v38223, maskMove441), (EN.Certificate.SharedKeys.v39399,
       maskMove1184)]⟩,
     ⟨(blockIndex 106), (blockIndex 226), mark106, mark226, template353, [
       (EN.Certificate.SharedKeys.v28506, maskMove538), (EN.Certificate.SharedKeys.v38882,
       maskMove1304)]⟩,
     ⟨(blockIndex 106), (blockIndex 227), mark106, mark227, template353, [
       (EN.Certificate.SharedKeys.v28511, maskMove538), (EN.Certificate.SharedKeys.v38891,
       maskMove1304)]⟩,
     ⟨(blockIndex 106), (blockIndex 228), mark106, mark228, template353, [
       (EN.Certificate.SharedKeys.v28509, maskMove538), (EN.Certificate.SharedKeys.v38898,
       maskMove1304)]⟩,
     ⟨(blockIndex 106), (blockIndex 229), mark106, mark229, template353, [
       (EN.Certificate.SharedKeys.v28507, maskMove538), (EN.Certificate.SharedKeys.v38908,
       maskMove1304)]⟩,
     ⟨(blockIndex 106), (blockIndex 230), mark106, mark230, template353, [
       (EN.Certificate.SharedKeys.v28481, maskMove538), (EN.Certificate.SharedKeys.v38903,
       maskMove1304)]⟩,
     ⟨(blockIndex 106), (blockIndex 231), mark106, mark231, template353, [
       (EN.Certificate.SharedKeys.v28490, maskMove538), (EN.Certificate.SharedKeys.v38906,
       maskMove1304)]⟩,
     ⟨(blockIndex 106), (blockIndex 232), mark106, mark232, template353, [
       (EN.Certificate.SharedKeys.v28498, maskMove538), (EN.Certificate.SharedKeys.v38885,
       maskMove1305)]⟩,
     ⟨(blockIndex 106), (blockIndex 233), mark106, mark233, template353, [
       (EN.Certificate.SharedKeys.v28510, maskMove538), (EN.Certificate.SharedKeys.v38901,
       maskMove1305)]⟩,
     ⟨(blockIndex 106), (blockIndex 234), mark106, mark234, template354, [
       (EN.Certificate.SharedKeys.v32673, maskMove543), (EN.Certificate.SharedKeys.v38925,
       maskMove1307)]⟩,
     ⟨(blockIndex 106), (blockIndex 235), mark106, mark235, template354, [
       (EN.Certificate.SharedKeys.v32678, maskMove543), (EN.Certificate.SharedKeys.v38934,
       maskMove1307)]⟩,
     ⟨(blockIndex 106), (blockIndex 236), mark106, mark236, template354, [
       (EN.Certificate.SharedKeys.v32677, maskMove543), (EN.Certificate.SharedKeys.v38941,
       maskMove1307)]⟩] (by checked_rfl)

end Representatives14560

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives14592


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
    [⟨(blockIndex 106), (blockIndex 237), mark106, mark237, template354, [
      (EN.Certificate.SharedKeys.v32676, maskMove543), (EN.Certificate.SharedKeys.v38916,
      maskMove1307)]⟩,
     ⟨(blockIndex 106), (blockIndex 238), mark106, mark238, template354, [
       (EN.Certificate.SharedKeys.v32674, maskMove543), (EN.Certificate.SharedKeys.v38951,
       maskMove1307)]⟩,
     ⟨(blockIndex 106), (blockIndex 239), mark106, mark239, template354, [
       (EN.Certificate.SharedKeys.v32645, maskMove543), (EN.Certificate.SharedKeys.v38946,
       maskMove1307)]⟩,
     ⟨(blockIndex 106), (blockIndex 240), mark106, mark240, template354, [
       (EN.Certificate.SharedKeys.v32664, maskMove543), (EN.Certificate.SharedKeys.v38949,
       maskMove1307)]⟩,
     ⟨(blockIndex 106), (blockIndex 241), mark106, mark241, template354, [
       (EN.Certificate.SharedKeys.v32655, maskMove543), (EN.Certificate.SharedKeys.v38928,
       maskMove1308)]⟩,
     ⟨(blockIndex 106), (blockIndex 242), mark106, mark242, template354, [
       (EN.Certificate.SharedKeys.v32679, maskMove543), (EN.Certificate.SharedKeys.v38944,
       maskMove1308)]⟩,
     ⟨(blockIndex 106), (blockIndex 243), mark106, mark243, template355, [
       (EN.Certificate.SharedKeys.v29771, maskMove550), (EN.Certificate.SharedKeys.v39003,
       maskMove1315)]⟩,
     ⟨(blockIndex 106), (blockIndex 244), mark106, mark244, template355, [
       (EN.Certificate.SharedKeys.v29812, maskMove550), (EN.Certificate.SharedKeys.v39010,
       maskMove1315)]⟩,
     ⟨(blockIndex 106), (blockIndex 245), mark106, mark245, template355, [
       (EN.Certificate.SharedKeys.v29811, maskMove550), (EN.Certificate.SharedKeys.v39016,
       maskMove1315)]⟩,
     ⟨(blockIndex 106), (blockIndex 246), mark106, mark246, template355, [
       (EN.Certificate.SharedKeys.v29788, maskMove550), (EN.Certificate.SharedKeys.v39025,
       maskMove1315)]⟩,
     ⟨(blockIndex 106), (blockIndex 247), mark106, mark247, template355, [
       (EN.Certificate.SharedKeys.v29761, maskMove550), (EN.Certificate.SharedKeys.v39021,
       maskMove1315)]⟩,
     ⟨(blockIndex 106), (blockIndex 248), mark106, mark248, template355, [
       (EN.Certificate.SharedKeys.v29780, maskMove550), (EN.Certificate.SharedKeys.v38965,
       maskMove1315)]⟩,
     ⟨(blockIndex 106), (blockIndex 249), mark106, mark249, template355, [
       (EN.Certificate.SharedKeys.v29806, maskMove550), (EN.Certificate.SharedKeys.v39030,
       maskMove1315)]⟩,
     ⟨(blockIndex 106), (blockIndex 250), mark106, mark250, template355, [
       (EN.Certificate.SharedKeys.v29801, maskMove550), (EN.Certificate.SharedKeys.v38976,
       maskMove1315)]⟩,
     ⟨(blockIndex 106), (blockIndex 251), mark106, mark251, template355, [
       (EN.Certificate.SharedKeys.v29813, maskMove550), (EN.Certificate.SharedKeys.v38995,
       maskMove1315)]⟩,
     ⟨(blockIndex 106), (blockIndex 252), mark106, mark252, template356, [
       (EN.Certificate.SharedKeys.v33245, maskMove553), (EN.Certificate.SharedKeys.v39094,
       maskMove1317)]⟩,
     ⟨(blockIndex 106), (blockIndex 253), mark106, mark253, template356, [
       (EN.Certificate.SharedKeys.v33293, maskMove553), (EN.Certificate.SharedKeys.v39101,
       maskMove1317)]⟩,
     ⟨(blockIndex 106), (blockIndex 254), mark106, mark254, template356, [
       (EN.Certificate.SharedKeys.v33292, maskMove553), (EN.Certificate.SharedKeys.v39107,
       maskMove1317)]⟩,
     ⟨(blockIndex 106), (blockIndex 255), mark106, mark255, template356, [
       (EN.Certificate.SharedKeys.v33291, maskMove553), (EN.Certificate.SharedKeys.v39044,
       maskMove1317)]⟩,
     ⟨(blockIndex 106), (blockIndex 256), mark106, mark256, template356, [
       (EN.Certificate.SharedKeys.v33264, maskMove553), (EN.Certificate.SharedKeys.v39116,
       maskMove1317)]⟩,
     ⟨(blockIndex 106), (blockIndex 257), mark106, mark257, template356, [
       (EN.Certificate.SharedKeys.v33234, maskMove553), (EN.Certificate.SharedKeys.v39112,
       maskMove1317)]⟩,
     ⟨(blockIndex 106), (blockIndex 258), mark106, mark258, template356, [
       (EN.Certificate.SharedKeys.v33255, maskMove553), (EN.Certificate.SharedKeys.v39056,
       maskMove1317)]⟩,
     ⟨(blockIndex 106), (blockIndex 259), mark106, mark259, template356, [
       (EN.Certificate.SharedKeys.v33285, maskMove553), (EN.Certificate.SharedKeys.v39121,
       maskMove1317)]⟩,
     ⟨(blockIndex 106), (blockIndex 260), mark106, mark260, template356, [
       (EN.Certificate.SharedKeys.v33279, maskMove553), (EN.Certificate.SharedKeys.v39067,
       maskMove1317)]⟩,
     ⟨(blockIndex 106), (blockIndex 261), mark106, mark261, template356, [
       (EN.Certificate.SharedKeys.v33294, maskMove553), (EN.Certificate.SharedKeys.v39086,
       maskMove1317)]⟩,
     ⟨(blockIndex 106), (blockIndex 262), mark106, mark262, template357, [
       (EN.Certificate.SharedKeys.v37066, maskMove585), (EN.Certificate.SharedKeys.v39485,
       maskMove1352)]⟩,
     ⟨(blockIndex 106), (blockIndex 263), mark106, mark263, template357, [
       (EN.Certificate.SharedKeys.v37081, maskMove584), (EN.Certificate.SharedKeys.v39492,
       maskMove1352)]⟩,
     ⟨(blockIndex 106), (blockIndex 264), mark106, mark264, template357, [
       (EN.Certificate.SharedKeys.v37082, maskMove584), (EN.Certificate.SharedKeys.v39498,
       maskMove1352)]⟩,
     ⟨(blockIndex 106), (blockIndex 265), mark106, mark265, template357, [
       (EN.Certificate.SharedKeys.v37074, maskMove585), (EN.Certificate.SharedKeys.v39507,
       maskMove1352)]⟩,
     ⟨(blockIndex 106), (blockIndex 266), mark106, mark266, template357, [
       (EN.Certificate.SharedKeys.v37058, maskMove584), (EN.Certificate.SharedKeys.v39503,
       maskMove1352)]⟩,
     ⟨(blockIndex 106), (blockIndex 267), mark106, mark267, template357, [
       (EN.Certificate.SharedKeys.v37072, maskMove584), (EN.Certificate.SharedKeys.v39512,
       maskMove1352)]⟩,
     ⟨(blockIndex 106), (blockIndex 268), mark106, mark268, template357, [
       (EN.Certificate.SharedKeys.v37083, maskMove584), (EN.Certificate.SharedKeys.v39458,
       maskMove1352)]⟩] (by checked_rfl)

end Representatives14592

namespace Representatives14624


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
    [⟨(blockIndex 106), (blockIndex 269), mark106, mark269, template357, [
      (EN.Certificate.SharedKeys.v37063, maskMove584), (EN.Certificate.SharedKeys.v39447,
      maskMove1352)]⟩,
     ⟨(blockIndex 106), (blockIndex 270), mark106, mark270, template357, [
       (EN.Certificate.SharedKeys.v37084, maskMove584), (EN.Certificate.SharedKeys.v39477,
       maskMove1352)]⟩,
     ⟨(blockIndex 106), (blockIndex 271), mark106, mark271, template358, [
       (EN.Certificate.SharedKeys.v38734, maskMove590), (EN.Certificate.SharedKeys.v39576,
       maskMove1357)]⟩,
     ⟨(blockIndex 106), (blockIndex 272), mark106, mark272, template358, [
       (EN.Certificate.SharedKeys.v38740, maskMove587), (EN.Certificate.SharedKeys.v39583,
       maskMove1357)]⟩,
     ⟨(blockIndex 106), (blockIndex 273), mark106, mark273, template358, [
       (EN.Certificate.SharedKeys.v38745, maskMove589), (EN.Certificate.SharedKeys.v39589,
       maskMove1357)]⟩,
     ⟨(blockIndex 106), (blockIndex 274), mark106, mark274, template358, [
       (EN.Certificate.SharedKeys.v38728, maskMove587), (EN.Certificate.SharedKeys.v39526,
       maskMove1357)]⟩,
     ⟨(blockIndex 106), (blockIndex 275), mark106, mark275, template358, [
       (EN.Certificate.SharedKeys.v38738, maskMove590), (EN.Certificate.SharedKeys.v39598,
       maskMove1357)]⟩,
     ⟨(blockIndex 106), (blockIndex 276), mark106, mark276, template358, [
       (EN.Certificate.SharedKeys.v38725, maskMove589), (EN.Certificate.SharedKeys.v39594,
       maskMove1357)]⟩,
     ⟨(blockIndex 106), (blockIndex 277), mark106, mark277, template358, [
       (EN.Certificate.SharedKeys.v38736, maskMove589), (EN.Certificate.SharedKeys.v39603,
       maskMove1357)]⟩,
     ⟨(blockIndex 106), (blockIndex 278), mark106, mark278, template358, [
       (EN.Certificate.SharedKeys.v38742, maskMove588), (EN.Certificate.SharedKeys.v39549,
       maskMove1357)]⟩,
     ⟨(blockIndex 106), (blockIndex 279), mark106, mark279, template358, [
       (EN.Certificate.SharedKeys.v38731, maskMove589), (EN.Certificate.SharedKeys.v39538,
       maskMove1357)]⟩,
     ⟨(blockIndex 106), (blockIndex 280), mark106, mark280, template358, [
       (EN.Certificate.SharedKeys.v38746, maskMove589), (EN.Certificate.SharedKeys.v39568,
       maskMove1357)]⟩,
     ⟨(blockIndex 106), (blockIndex 281), mark106, mark281, template359, [
       (EN.Certificate.SharedKeys.v37155, maskMove601), (EN.Certificate.SharedKeys.v39667,
       maskMove1372)]⟩,
     ⟨(blockIndex 106), (blockIndex 282), mark106, mark282, template359, [
       (EN.Certificate.SharedKeys.v37193, maskMove601), (EN.Certificate.SharedKeys.v39674,
       maskMove1372)]⟩,
     ⟨(blockIndex 106), (blockIndex 283), mark106, mark283, template359, [
       (EN.Certificate.SharedKeys.v37194, maskMove601), (EN.Certificate.SharedKeys.v39680,
       maskMove1372)]⟩,
     ⟨(blockIndex 106), (blockIndex 284), mark106, mark284, template359, [
       (EN.Certificate.SharedKeys.v37164, maskMove601), (EN.Certificate.SharedKeys.v39689,
       maskMove1372)]⟩,
     ⟨(blockIndex 106), (blockIndex 285), mark106, mark285, template359, [
       (EN.Certificate.SharedKeys.v37134, maskMove601), (EN.Certificate.SharedKeys.v39685,
       maskMove1372)]⟩,
     ⟨(blockIndex 106), (blockIndex 286), mark106, mark286, template359, [
       (EN.Certificate.SharedKeys.v37145, maskMove601), (EN.Certificate.SharedKeys.v39617,
       maskMove1372)]⟩,
     ⟨(blockIndex 106), (blockIndex 287), mark106, mark287, template359, [
       (EN.Certificate.SharedKeys.v37185, maskMove601), (EN.Certificate.SharedKeys.v39694,
       maskMove1372)]⟩,
     ⟨(blockIndex 106), (blockIndex 288), mark106, mark288, template359, [
       (EN.Certificate.SharedKeys.v37191, maskMove601), (EN.Certificate.SharedKeys.v39640,
       maskMove1372)]⟩,
     ⟨(blockIndex 106), (blockIndex 289), mark106, mark289, template359, [
       (EN.Certificate.SharedKeys.v37179, maskMove601), (EN.Certificate.SharedKeys.v39629,
       maskMove1372)]⟩,
     ⟨(blockIndex 106), (blockIndex 290), mark106, mark290, template359, [
       (EN.Certificate.SharedKeys.v37192, maskMove601), (EN.Certificate.SharedKeys.v39659,
       maskMove1372)]⟩,
     ⟨(blockIndex 106), (blockIndex 291), mark106, mark291, template360, [
       (EN.Certificate.SharedKeys.v38771, maskMove604), (EN.Certificate.SharedKeys.v39772,
       maskMove1375)]⟩,
     ⟨(blockIndex 106), (blockIndex 292), mark106, mark292, template360, [
       (EN.Certificate.SharedKeys.v38793, maskMove603), (EN.Certificate.SharedKeys.v39779,
       maskMove1375)]⟩,
     ⟨(blockIndex 106), (blockIndex 293), mark106, mark293, template360, [
       (EN.Certificate.SharedKeys.v38795, maskMove603), (EN.Certificate.SharedKeys.v39785,
       maskMove1375)]⟩,
     ⟨(blockIndex 106), (blockIndex 294), mark106, mark294, template360, [
       (EN.Certificate.SharedKeys.v38759, maskMove603), (EN.Certificate.SharedKeys.v39709,
       maskMove1375)]⟩,
     ⟨(blockIndex 106), (blockIndex 295), mark106, mark295, template360, [
       (EN.Certificate.SharedKeys.v38779, maskMove604), (EN.Certificate.SharedKeys.v39794,
       maskMove1375)]⟩,
     ⟨(blockIndex 106), (blockIndex 296), mark106, mark296, template360, [
       (EN.Certificate.SharedKeys.v38754, maskMove604), (EN.Certificate.SharedKeys.v39790,
       maskMove1375)]⟩,
     ⟨(blockIndex 106), (blockIndex 297), mark106, mark297, template360, [
       (EN.Certificate.SharedKeys.v38765, maskMove604), (EN.Certificate.SharedKeys.v39722,
       maskMove1375)]⟩,
     ⟨(blockIndex 106), (blockIndex 298), mark106, mark298, template360, [
       (EN.Certificate.SharedKeys.v38791, maskMove604), (EN.Certificate.SharedKeys.v39799,
       maskMove1375)]⟩,
     ⟨(blockIndex 106), (blockIndex 299), mark106, mark299, template360, [
       (EN.Certificate.SharedKeys.v38783, maskMove603), (EN.Certificate.SharedKeys.v39745,
       maskMove1375)]⟩,
     ⟨(blockIndex 106), (blockIndex 300), mark106, mark300, template360, [
       (EN.Certificate.SharedKeys.v38775, maskMove603), (EN.Certificate.SharedKeys.v39734,
       maskMove1375)]⟩] (by checked_rfl)

end Representatives14624

end EN.Certificate.ReplayFlagActions.Block339
end

section
namespace EN.Certificate.ReplayFlagActions.Block339

namespace Representatives14656


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part004

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part005

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part006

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
    [⟨(blockIndex 106), (blockIndex 301), mark106, mark301, template360, [
      (EN.Certificate.SharedKeys.v38789, maskMove603), (EN.Certificate.SharedKeys.v39764,
      maskMove1375)]⟩,
     ⟨(blockIndex 107), (blockIndex 107), mark107, mark107, template361, [
       (EN.Certificate.SharedKeys.v21041, maskMove230), (EN.Certificate.SharedKeys.v31185,
       maskMove966)]⟩,
     ⟨(blockIndex 107), (blockIndex 108), mark107, mark108, template361, [
       (EN.Certificate.SharedKeys.v21042, maskMove230), (EN.Certificate.SharedKeys.v31187,
       maskMove966)]⟩,
     ⟨(blockIndex 107), (blockIndex 109), mark107, mark109, template361, [
       (EN.Certificate.SharedKeys.v21043, maskMove230), (EN.Certificate.SharedKeys.v31188,
       maskMove966)]⟩,
     ⟨(blockIndex 107), (blockIndex 110), mark107, mark110, template361, [
       (EN.Certificate.SharedKeys.v21042, maskMove233), (EN.Certificate.SharedKeys.v31186,
       maskMove967)]⟩,
     ⟨(blockIndex 107), (blockIndex 111), mark107, mark111, template361, [
       (EN.Certificate.SharedKeys.v21045, maskMove230), (EN.Certificate.SharedKeys.v31191,
       maskMove966)]⟩,
     ⟨(blockIndex 107), (blockIndex 112), mark107, mark112, template361, [
       (EN.Certificate.SharedKeys.v21044, maskMove230), (EN.Certificate.SharedKeys.v31189,
       maskMove966)]⟩,
     ⟨(blockIndex 107), (blockIndex 113), mark107, mark113, template361, [
       (EN.Certificate.SharedKeys.v21045, maskMove233), (EN.Certificate.SharedKeys.v31190,
       maskMove967)]⟩,
     ⟨(blockIndex 107), (blockIndex 114), mark107, mark114, template361, [
       (EN.Certificate.SharedKeys.v21046, maskMove230), (EN.Certificate.SharedKeys.v31193,
       maskMove966)]⟩,
     ⟨(blockIndex 107), (blockIndex 115), mark107, mark115, template361, [
       (EN.Certificate.SharedKeys.v21046, maskMove233), (EN.Certificate.SharedKeys.v31192,
       maskMove967)]⟩,
     ⟨(blockIndex 107), (blockIndex 124), mark107, mark124, template362, [
       (EN.Certificate.SharedKeys.v27196, maskMove246), (EN.Certificate.SharedKeys.v36964,
       maskMove977)]⟩,
     ⟨(blockIndex 107), (blockIndex 125), mark107, mark125, template362, [
       (EN.Certificate.SharedKeys.v27197, maskMove246), (EN.Certificate.SharedKeys.v36966,
       maskMove981)]⟩,
     ⟨(blockIndex 107), (blockIndex 126), mark107, mark126, template362, [
       (EN.Certificate.SharedKeys.v27200, maskMove246), (EN.Certificate.SharedKeys.v36967,
       maskMove977)]⟩,
     ⟨(blockIndex 107), (blockIndex 127), mark107, mark127, template362, [
       (EN.Certificate.SharedKeys.v27198, maskMove246), (EN.Certificate.SharedKeys.v36965,
       maskMove977)]⟩,
     ⟨(blockIndex 107), (blockIndex 128), mark107, mark128, template362, [
       (EN.Certificate.SharedKeys.v27205, maskMove246), (EN.Certificate.SharedKeys.v36971,
       maskMove977)]⟩,
     ⟨(blockIndex 107), (blockIndex 129), mark107, mark129, template362, [
       (EN.Certificate.SharedKeys.v27201, maskMove246), (EN.Certificate.SharedKeys.v36968,
       maskMove977)]⟩,
     ⟨(blockIndex 107), (blockIndex 130), mark107, mark130, template362, [
       (EN.Certificate.SharedKeys.v27202, maskMove246), (EN.Certificate.SharedKeys.v36970,
       maskMove977)]⟩,
     ⟨(blockIndex 107), (blockIndex 131), mark107, mark131, template362, [
       (EN.Certificate.SharedKeys.v27207, maskMove246), (EN.Certificate.SharedKeys.v36972,
       maskMove977)]⟩,
     ⟨(blockIndex 107), (blockIndex 132), mark107, mark132, template362, [
       (EN.Certificate.SharedKeys.v27203, maskMove246), (EN.Certificate.SharedKeys.v36969,
       maskMove977)]⟩,
     ⟨(blockIndex 107), (blockIndex 133), mark107, mark133, template363, [
       (EN.Certificate.SharedKeys.v31017, maskMove264), (EN.Certificate.SharedKeys.v38027,
       maskMove997)]⟩,
     ⟨(blockIndex 107), (blockIndex 134), mark107, mark134, template363, [
       (EN.Certificate.SharedKeys.v31018, maskMove264), (EN.Certificate.SharedKeys.v38028,
       maskMove997)]⟩,
     ⟨(blockIndex 107), (blockIndex 135), mark107, mark135, template363, [
       (EN.Certificate.SharedKeys.v31020, maskMove264), (EN.Certificate.SharedKeys.v38029,
       maskMove997)]⟩,
     ⟨(blockIndex 107), (blockIndex 136), mark107, mark136, template363, [
       (EN.Certificate.SharedKeys.v31022, maskMove264), (EN.Certificate.SharedKeys.v38031,
       maskMove997)]⟩,
     ⟨(blockIndex 107), (blockIndex 137), mark107, mark137, template363, [
       (EN.Certificate.SharedKeys.v31021, maskMove264), (EN.Certificate.SharedKeys.v38030,
       maskMove997)]⟩,
     ⟨(blockIndex 107), (blockIndex 138), mark107, mark138, template363, [
       (EN.Certificate.SharedKeys.v31023, maskMove264), (EN.Certificate.SharedKeys.v38030,
       maskMove998)]⟩,
     ⟨(blockIndex 107), (blockIndex 139), mark107, mark139, template363, [
       (EN.Certificate.SharedKeys.v31025, maskMove264), (EN.Certificate.SharedKeys.v38033,
       maskMove997)]⟩,
     ⟨(blockIndex 107), (blockIndex 140), mark107, mark140, template363, [
       (EN.Certificate.SharedKeys.v31028, maskMove264), (EN.Certificate.SharedKeys.v38033,
       maskMove998)]⟩,
     ⟨(blockIndex 107), (blockIndex 141), mark107, mark141, template363, [
       (EN.Certificate.SharedKeys.v31026, maskMove264), (EN.Certificate.SharedKeys.v38032,
       maskMove997)]⟩,
     ⟨(blockIndex 107), (blockIndex 142), mark107, mark142, template364, [
       (EN.Certificate.SharedKeys.v31185, maskMove267), (EN.Certificate.SharedKeys.v38065,
       maskMove1003)]⟩,
     ⟨(blockIndex 107), (blockIndex 143), mark107, mark143, template364, [
       (EN.Certificate.SharedKeys.v31186, maskMove267), (EN.Certificate.SharedKeys.v38067,
       maskMove1003)]⟩,
     ⟨(blockIndex 107), (blockIndex 144), mark107, mark144, template364, [
       (EN.Certificate.SharedKeys.v31188, maskMove267), (EN.Certificate.SharedKeys.v38068,
       maskMove1003)]⟩,
     ⟨(blockIndex 107), (blockIndex 145), mark107, mark145, template364, [
       (EN.Certificate.SharedKeys.v31186, maskMove268), (EN.Certificate.SharedKeys.v38066,
       maskMove1003)]⟩] (by checked_rfl)

end Representatives14656

namespace Representatives14688


open EN.Certificate.ReplayGluingRows.Block339

open EN.Certificate.ReplayFlagActions.Block339.FlagMarks.Part004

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
    [⟨(blockIndex 107), (blockIndex 146), mark107, mark146, template364, [
      (EN.Certificate.SharedKeys.v31190, maskMove267), (EN.Certificate.SharedKeys.v38071,
      maskMove1003)]⟩,
     ⟨(blockIndex 107), (blockIndex 147), mark107, mark147, template364, [
       (EN.Certificate.SharedKeys.v31189, maskMove267), (EN.Certificate.SharedKeys.v38070,
       maskMove1003)]⟩,
     ⟨(blockIndex 107), (blockIndex 148), mark107, mark148, template364, [
       (EN.Certificate.SharedKeys.v31190, maskMove268), (EN.Certificate.SharedKeys.v38069,
       maskMove1003)]⟩,
     ⟨(blockIndex 107), (blockIndex 149), mark107, mark149, template364, [
       (EN.Certificate.SharedKeys.v31192, maskMove267), (EN.Certificate.SharedKeys.v38074,
       maskMove1003)]⟩,
     ⟨(blockIndex 107), (blockIndex 150), mark107, mark150, template364, [
       (EN.Certificate.SharedKeys.v31194, maskMove267), (EN.Certificate.SharedKeys.v38073,
       maskMove1003)]⟩,
     ⟨(blockIndex 107), (blockIndex 151), mark107, mark151, template364, [
       (EN.Certificate.SharedKeys.v31192, maskMove268), (EN.Certificate.SharedKeys.v38072,
       maskMove1003)]⟩,
     ⟨(blockIndex 107), (blockIndex 152), mark107, mark152, template365, [
       (EN.Certificate.SharedKeys.v09179, maskMove23)]⟩,
     ⟨(blockIndex 107), (blockIndex 153), mark107, mark153, template366, [
       (EN.Certificate.SharedKeys.v34716, maskMove370), (EN.Certificate.SharedKeys.v38494,
       maskMove1123)]⟩,
     ⟨(blockIndex 107), (blockIndex 154), mark107, mark154, template365, [
       (EN.Certificate.SharedKeys.v09185, maskMove23)]⟩,
     ⟨(blockIndex 107), (blockIndex 155), mark107, mark155, template366, [
       (EN.Certificate.SharedKeys.v34718, maskMove370), (EN.Certificate.SharedKeys.v38496,
       maskMove1123)]⟩,
     ⟨(blockIndex 107), (blockIndex 156), mark107, mark156, template365, [
       (EN.Certificate.SharedKeys.v09192, maskMove23)]⟩,
     ⟨(blockIndex 107), (blockIndex 157), mark107, mark157, template366, [
       (EN.Certificate.SharedKeys.v34717, maskMove370), (EN.Certificate.SharedKeys.v38497,
       maskMove1123)]⟩,
     ⟨(blockIndex 107), (blockIndex 158), mark107, mark158, template365, [
       (EN.Certificate.SharedKeys.v09204, maskMove23)]⟩,
     ⟨(blockIndex 107), (blockIndex 159), mark107, mark159, template366, [
       (EN.Certificate.SharedKeys.v34720, maskMove370), (EN.Certificate.SharedKeys.v38502,
       maskMove1123)]⟩,
     ⟨(blockIndex 107), (blockIndex 160), mark107, mark160, template365, [
       (EN.Certificate.SharedKeys.v09198, maskMove23)]⟩,
     ⟨(blockIndex 107), (blockIndex 161), mark107, mark161, template366, [
       (EN.Certificate.SharedKeys.v34719, maskMove370), (EN.Certificate.SharedKeys.v38500,
       maskMove1123)]⟩,
     ⟨(blockIndex 107), (blockIndex 162), mark107, mark162, template365, [
       (EN.Certificate.SharedKeys.v09211, maskMove23)]⟩,
     ⟨(blockIndex 107), (blockIndex 163), mark107, mark163, template366, [
       (EN.Certificate.SharedKeys.v34721, maskMove370), (EN.Certificate.SharedKeys.v38504,
       maskMove1123)]⟩,
     ⟨(blockIndex 107), (blockIndex 164), mark107, mark164, template366, [
       (EN.Certificate.SharedKeys.v34722, maskMove370), (EN.Certificate.SharedKeys.v38499,
       maskMove1123)]⟩,
     ⟨(blockIndex 107), (blockIndex 165), mark107, mark165, template367, [
       (EN.Certificate.SharedKeys.v34799, maskMove374), (EN.Certificate.SharedKeys.v38544,
       maskMove1126)]⟩,
     ⟨(blockIndex 107), (blockIndex 166), mark107, mark166, template367, [
       (EN.Certificate.SharedKeys.v34801, maskMove374), (EN.Certificate.SharedKeys.v38546,
       maskMove1126)]⟩,
     ⟨(blockIndex 107), (blockIndex 167), mark107, mark167, template367, [
       (EN.Certificate.SharedKeys.v34800, maskMove374), (EN.Certificate.SharedKeys.v38547,
       maskMove1126)]⟩,
     ⟨(blockIndex 107), (blockIndex 168), mark107, mark168, template367, [
       (EN.Certificate.SharedKeys.v34800, maskMove375), (EN.Certificate.SharedKeys.v38533,
       maskMove1126)]⟩,
     ⟨(blockIndex 107), (blockIndex 169), mark107, mark169, template367, [
       (EN.Certificate.SharedKeys.v34803, maskMove374), (EN.Certificate.SharedKeys.v38552,
       maskMove1126)]⟩,
     ⟨(blockIndex 107), (blockIndex 170), mark107, mark170, template367, [
       (EN.Certificate.SharedKeys.v34802, maskMove374), (EN.Certificate.SharedKeys.v38550,
       maskMove1126)]⟩,
     ⟨(blockIndex 107), (blockIndex 171), mark107, mark171, template367, [
       (EN.Certificate.SharedKeys.v34804, maskMove374), (EN.Certificate.SharedKeys.v38554,
       maskMove1126)]⟩,
     ⟨(blockIndex 107), (blockIndex 172), mark107, mark172, template367, [
       (EN.Certificate.SharedKeys.v34805, maskMove374), (EN.Certificate.SharedKeys.v38549,
       maskMove1126)]⟩,
     ⟨(blockIndex 107), (blockIndex 173), mark107, mark173, template368, [
       (EN.Certificate.SharedKeys.v34961, maskMove383), (EN.Certificate.SharedKeys.v39267,
       maskMove1134)]⟩,
     ⟨(blockIndex 107), (blockIndex 174), mark107, mark174, template368, [
       (EN.Certificate.SharedKeys.v34966, maskMove383), (EN.Certificate.SharedKeys.v39269,
       maskMove1134)]⟩,
     ⟨(blockIndex 107), (blockIndex 175), mark107, mark175, template368, [
       (EN.Certificate.SharedKeys.v34965, maskMove383), (EN.Certificate.SharedKeys.v39270,
       maskMove1134)]⟩,
     ⟨(blockIndex 107), (blockIndex 176), mark107, mark176, template368, [
       (EN.Certificate.SharedKeys.v34964, maskMove383), (EN.Certificate.SharedKeys.v39276,
       maskMove1134)]⟩,
     ⟨(blockIndex 107), (blockIndex 177), mark107, mark177, template368, [
       (EN.Certificate.SharedKeys.v34962, maskMove383), (EN.Certificate.SharedKeys.v39274,
       maskMove1134)]⟩] (by checked_rfl)

end Representatives14688

end EN.Certificate.ReplayFlagActions.Block339
end
end
end
end
